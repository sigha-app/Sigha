//! Compiled Android XML: the binary form a package carries its manifest in.
//!
//! An application package does not hold a manifest a person can read. It holds
//! the same document as a flat sequence of chunks: a string pool that every
//! other chunk refers to by number, a table of the platform attribute numbers
//! those strings stand for, then the elements themselves as start and end
//! markers. The system reads it with a pull parser and never looks at text, so
//! the file has to be built in that shape rather than converted from a
//! document.
//!
//! Three things in here are easy to get wrong and expensive when wrong. The
//! string pool stores each string twice over: its length in characters, then
//! its length in bytes, then the bytes. An attribute is only recognised as a
//! platform attribute when its name string is in the resource table with the
//! platform's own number, so a wrong number is not a wrong label, it is an
//! attribute the system silently ignores. And every chunk's size includes its
//! own header, which is why the sizes are computed as they are written instead
//! of being filled in afterwards.

use std::collections::HashMap;

/// The longest string the pool can state: a length prefix is two bytes with the
/// top bit of the first taken by the flag that says "two bytes", so the number
/// it can carry is 15 bits. A longer string would be written as its low 15 bits
/// and the file would name a length it does not have, with nothing failing.
pub const MAX_STRING: usize = 0x7fff;

/// The most attributes one element can state: the count field is a `u16`.
pub const MAX_ATTRIBUTES: usize = u16::MAX as usize;

/// The largest document the size field in the header can state: a `u32`.
pub const MAX_DOCUMENT: usize = u32::MAX as usize;

/// Why a document was not written. Every one of these is a number that does not
/// fit the field the format gives it, refused before a byte is written rather
/// than truncated into a file that states something the caller did not mean.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Error {
    /// A string longer than the length prefix holds.
    String { chars: usize, bytes: usize, limit: usize },
    /// One element with more attributes than the count field holds.
    Attributes { element: String, count: usize, limit: usize },
    /// A document larger than the header's size field holds.
    Document { bytes: usize, limit: usize },
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Error::String { chars, bytes, limit } => write!(
                f,
                "a string of {chars} characters and {bytes} bytes does not fit the pool's length prefix, which holds {limit}"
            ),
            Error::Attributes { element, count, limit } => write!(
                f,
                "the element `{element}` states {count} attributes, more than the count field's {limit}"
            ),
            Error::Document { bytes, limit } => write!(
                f,
                "a document of {bytes} bytes is past the {limit} the header's size field holds"
            ),
        }
    }
}

/// The one namespace a package manifest needs. An attribute in it is a
/// platform attribute; an attribute outside it is a plain one, and the system
/// reads it as text.
pub const ANDROID_NS: &str = "http://schemas.android.com/apk/res/android";

/// The platform attributes this build writes.
///
/// The numbers are the platform's public resource numbers, which are frozen:
/// they are how an installed package's manifest is understood by a system that
/// has no idea what wrote it. They are named here so no call site carries a
/// bare hex number that nobody can check.
pub mod attr {
    pub const LABEL: u32 = 0x0101_0001;
    pub const NAME: u32 = 0x0101_0003;
    pub const HAS_CODE: u32 = 0x0101_000c;
    pub const EXPORTED: u32 = 0x0101_0010;
    pub const CONFIG_CHANGES: u32 = 0x0101_001f;
    pub const VALUE: u32 = 0x0101_0024;
    pub const MIN_SDK_VERSION: u32 = 0x0101_020c;
    pub const VERSION_CODE: u32 = 0x0101_021b;
    pub const VERSION_NAME: u32 = 0x0101_021c;
    pub const TARGET_SDK_VERSION: u32 = 0x0101_0270;
}

const TYPE_XML: u16 = 0x0003;
const TYPE_STRING_POOL: u16 = 0x0001;
const TYPE_RESOURCE_MAP: u16 = 0x0180;
const TYPE_START_NAMESPACE: u16 = 0x0100;
const TYPE_END_NAMESPACE: u16 = 0x0101;
const TYPE_START_ELEMENT: u16 = 0x0102;
const TYPE_END_ELEMENT: u16 = 0x0103;

/// Where a chunk has no comment, no namespace, or no raw text for a value.
const NONE: u32 = 0xffff_ffff;

/// The types a value can carry. The numbers are the platform's own, and they
/// are not a choice: the system switches on them.
const DATA_STRING: u8 = 0x03;
const DATA_INT_DEC: u8 = 0x10;
const DATA_INT_HEX: u8 = 0x11;
const DATA_INT_BOOLEAN: u8 = 0x12;

/// What an attribute carries.
#[derive(Clone, Debug, PartialEq)]
pub enum Value {
    /// Text, which is also kept as the raw value so a reader that only shows
    /// the file still shows what it said.
    Text(String),
    Bool(bool),
    Int(i32),
    /// A number written in hex, which is how a set of flags is read.
    Hex(u32),
}

/// One attribute of an element.
#[derive(Clone, Debug, PartialEq)]
pub struct Attr {
    /// In the platform's namespace. A plain attribute, such as the package
    /// name, is written with this false and no namespace at all.
    pub android: bool,
    pub name: String,
    pub value: Value,
    /// The platform's number for this attribute, or zero when it has none.
    pub id: u32,
}

/// One element and what is inside it.
#[derive(Clone, Debug, PartialEq)]
pub struct Node {
    pub name: String,
    pub attrs: Vec<Attr>,
    pub children: Vec<Node>,
}

impl Node {
    pub fn new(name: impl Into<String>) -> Node {
        Node { name: name.into(), attrs: Vec::new(), children: Vec::new() }
    }

    pub fn attr(mut self, name: impl Into<String>, id: u32, value: Value) -> Node {
        self.attrs.push(Attr { android: true, name: name.into(), value, id });
        self
    }

    /// An attribute outside the platform's namespace, which the system reads as
    /// text rather than as something it acts on.
    pub fn plain(mut self, name: impl Into<String>, value: Value) -> Node {
        self.attrs.push(Attr { android: false, name: name.into(), value, id: 0 });
        self
    }

    pub fn child(mut self, node: Node) -> Node {
        self.children.push(node);
        self
    }
}

/// The strings a document uses, each stored once and referred to by number.
struct Pool {
    strings: Vec<String>,
    seen: HashMap<String, u32>,
}

impl Pool {
    fn new() -> Pool {
        Pool { strings: Vec::new(), seen: HashMap::new() }
    }

    fn intern(&mut self, text: &str) -> u32 {
        if let Some(at) = self.seen.get(text) {
            return *at;
        }
        let at = self.strings.len() as u32;
        // copy at the boundary: the pool keeps the text once in order and once
        // as a key, and a key cannot borrow from the vector it indexes
        self.strings.push(String::from(text));
        self.seen.insert(String::from(text), at);
        at
    }

    fn index_of(&self, text: &str) -> Option<u32> {
        self.seen.get(text).copied()
    }

    fn len(&self) -> usize {
        self.strings.len()
    }

    /// The pool as the file holds it: a header, an offset per string, then the
    /// strings themselves, each with its length in characters and in bytes.
    fn bytes(&self) -> Result<Vec<u8>, Error> {
        let header_size = 0x1c;
        let strings_start = header_size + 4 * self.strings.len();
        let mut data: Vec<u8> = Vec::new();
        let mut offsets: Vec<u32> = Vec::new();
        for text in &self.strings {
            let chars = text.chars().count();
            // Both numbers go into a prefix of their own, so both have to fit it.
            if chars > MAX_STRING || text.len() > MAX_STRING {
                return Err(Error::String { chars, bytes: text.len(), limit: MAX_STRING });
            }
            offsets.push(data.len() as u32);
            put_length(&mut data, chars);
            put_length(&mut data, text.len());
            data.extend_from_slice(text.as_bytes());
            data.push(0);
        }
        while !data.len().is_multiple_of(4) {
            data.push(0);
        }
        let total = strings_start + data.len();
        let mut out = Vec::with_capacity(total);
        put_u16(&mut out, TYPE_STRING_POOL);
        put_u16(&mut out, header_size as u16);
        put_u32(&mut out, total as u32);
        put_u32(&mut out, self.strings.len() as u32);
        put_u32(&mut out, 0);
        // The pool is not sorted, so nothing may binary-search it.
        put_u32(&mut out, 0x100);
        put_u32(&mut out, strings_start as u32);
        put_u32(&mut out, 0);
        for at in &offsets {
            put_u32(&mut out, *at);
        }
        out.extend_from_slice(&data);
        Ok(out)
    }
}

/// A string's length, one byte while it fits and two when it does not, with the
/// top bit of the first byte saying which.
///
/// The two-byte form holds 15 bits, so this is exact only for a length at or
/// below `MAX_STRING`: `Pool::bytes` refuses anything longer before this is
/// called, which is what makes both shifts here keep every bit they are given.
fn put_length(out: &mut Vec<u8>, len: usize) {
    if len > 0x7f {
        out.push(0x80 | ((len >> 8) as u8 & 0x7f));
        out.push((len & 0xff) as u8);
    } else {
        out.push(len as u8);
    }
}

fn put_u16(out: &mut Vec<u8>, v: u16) {
    out.extend_from_slice(&v.to_le_bytes());
}

fn put_u32(out: &mut Vec<u8>, v: u32) {
    out.extend_from_slice(&v.to_le_bytes());
}

/// Every element in the order they are written, so the strings can be gathered
/// before anything that refers to them is built.
fn walk<'a>(node: &'a Node, out: &mut Vec<&'a Node>) {
    out.push(node);
    for child in &node.children {
        walk(child, out);
    }
}

/// The document as the file holds it, or the reason it cannot be stated.
pub fn encode(root: &Node) -> Result<Vec<u8>, Error> {
    let mut nodes: Vec<&Node> = Vec::new();
    walk(root, &mut nodes);
    // The attribute count of every element is written into a `u16`, so the
    // document is refused before the first chunk rather than at the element that
    // would state a count the file cannot hold.
    for node in &nodes {
        if node.attrs.len() > MAX_ATTRIBUTES {
            return Err(Error::Attributes {
                element: String::from(node.name.as_str()),
                count: node.attrs.len(),
                limit: MAX_ATTRIBUTES,
            });
        }
    }

    let mut pool = Pool::new();
    let mut uri_at = NONE;
    let mut prefix_at = NONE;
    let uses_android = nodes.iter().any(|n| n.attrs.iter().any(|a| a.android));
    if uses_android {
        uri_at = pool.intern(ANDROID_NS);
        prefix_at = pool.intern("android");
    }

    // Attribute names first, so the table of platform numbers is a short run at
    // the front of the pool and does not carry a zero for every other string.
    let mut attr_ids: Vec<(u32, u32)> = Vec::new();
    for node in &nodes {
        for a in &node.attrs {
            let at = pool.intern(&a.name);
            // A name can be used twice: once as a platform attribute and once as a
            // plain one. The table is per string and not per attribute, so the platform
            // number is the one that has to be there - a name that arrives plain first
            // and platform second used to keep the zero, and the system then read the
            // platform attribute as text and ignored it.
            match attr_ids.iter_mut().find(|(i, _)| *i == at) {
                Some(slot) => {
                    if slot.1 == 0 {
                        slot.1 = a.id;
                    }
                }
                None => attr_ids.push((at, a.id)),
            }
        }
    }
    let names_end = pool.len();

    for node in &nodes {
        pool.intern(&node.name);
        for a in &node.attrs {
            if let Value::Text(t) = &a.value {
                pool.intern(t);
            }
        }
    }

    let mut out: Vec<u8> = Vec::new();
    put_u16(&mut out, TYPE_XML);
    put_u16(&mut out, 0x0008);
    put_u32(&mut out, 0);

    out.extend_from_slice(&pool.bytes()?);

    // The platform numbers, one for each string up to the last attribute name.
    // A reader looks a name's number up by the name's index, so the run has to
    // reach that index even where the entries in between are zero.
    let map_len = names_end;
    let mut table: Vec<u32> = vec![0; map_len];
    for (at, id) in &attr_ids {
        if let Some(slot) = table.get_mut(*at as usize) {
            *slot = *id;
        }
    }
    put_u16(&mut out, TYPE_RESOURCE_MAP);
    put_u16(&mut out, 0x0008);
    put_u32(&mut out, (8 + 4 * table.len()) as u32);
    for id in &table {
        put_u32(&mut out, *id);
    }

    let mut line = 1u32;
    if uses_android {
        put_u16(&mut out, TYPE_START_NAMESPACE);
        put_u16(&mut out, 0x0010);
        put_u32(&mut out, 0x0018);
        put_u32(&mut out, line);
        put_u32(&mut out, NONE);
        put_u32(&mut out, prefix_at);
        put_u32(&mut out, uri_at);
    }

    write_element(&mut out, root, &pool, &mut line);

    if uses_android {
        put_u16(&mut out, TYPE_END_NAMESPACE);
        put_u16(&mut out, 0x0010);
        put_u32(&mut out, 0x0018);
        put_u32(&mut out, line);
        put_u32(&mut out, NONE);
        put_u32(&mut out, prefix_at);
        put_u32(&mut out, uri_at);
    }

    if out.len() > MAX_DOCUMENT {
        return Err(Error::Document { bytes: out.len(), limit: MAX_DOCUMENT });
    }
    let total = out.len() as u32;
    if let Some(field) = out.get_mut(4..8) {
        field.copy_from_slice(&total.to_le_bytes());
    }
    Ok(out)
}

fn write_element(out: &mut Vec<u8>, node: &Node, pool: &Pool, line: &mut u32) {
    let here = *line;
    *line += 1;
    let size = 0x0010 + 0x0014 + 0x0014 * node.attrs.len();

    put_u16(out, TYPE_START_ELEMENT);
    put_u16(out, 0x0010);
    put_u32(out, size as u32);
    put_u32(out, here);
    put_u32(out, NONE);
    put_u32(out, NONE);
    put_u32(out, pool.index_of(&node.name).unwrap_or(NONE));
    put_u16(out, 0x0014);
    put_u16(out, 0x0014);
    put_u16(out, node.attrs.len() as u16);
    put_u16(out, 0);
    put_u16(out, 0);
    put_u16(out, 0);

    for a in &node.attrs {
        let ns = if a.android { pool.index_of(ANDROID_NS).unwrap_or(NONE) } else { NONE };
        let name = pool.index_of(&a.name).unwrap_or(NONE);
        let (raw, kind, data) = match &a.value {
            Value::Text(t) => {
                let at = pool.index_of(t).unwrap_or(NONE);
                (at, DATA_STRING, at)
            }
            Value::Bool(b) => (NONE, DATA_INT_BOOLEAN, if *b { NONE } else { 0 }),
            Value::Int(v) => (NONE, DATA_INT_DEC, *v as u32),
            Value::Hex(v) => (NONE, DATA_INT_HEX, *v),
        };
        put_u32(out, ns);
        put_u32(out, name);
        put_u32(out, raw);
        put_u16(out, 8);
        out.push(0);
        out.push(kind);
        put_u32(out, data);
    }

    for child in &node.children {
        write_element(out, child, pool, line);
    }

    put_u16(out, TYPE_END_ELEMENT);
    put_u16(out, 0x0010);
    put_u32(out, 0x0018);
    put_u32(out, *line);
    put_u32(out, NONE);
    put_u32(out, NONE);
    put_u32(out, pool.index_of(&node.name).unwrap_or(NONE));
}

/// What a package manifest has to say for a program that draws with no toolkit
/// under it to be started by the system.
pub struct Manifest<'a> {
    /// The package name, which is the identity the system installs under.
    pub package: &'a str,
    /// What the launcher shows.
    pub label: &'a str,
    /// The name of the library inside the package, without its prefix.
    pub lib: &'a str,
    pub version_code: u32,
    pub version_name: &'a str,
    pub min_sdk: u32,
    pub target_sdk: u32,
}

/// The manifest as a compiled document.
///
/// The activity is the system's own native one: it loads the library named in
/// the metadata and calls into it, so a package needs no class of its own and
/// no compiler to produce one.
pub fn manifest(m: &Manifest<'_>) -> Result<Vec<u8>, Error> {
    let activity = Node::new("activity")
        .attr("name", attr::NAME, Value::Text(String::from("android.app.NativeActivity")))
        .attr("exported", attr::EXPORTED, Value::Bool(true))
        .attr(
            "configChanges",
            attr::CONFIG_CHANGES,
            Value::Hex(0x0000_04b0),
        )
        .child(
            Node::new("meta-data")
                .attr("name", attr::NAME, Value::Text(String::from("android.app.lib_name")))
                .attr("value", attr::VALUE, Value::Text(String::from(m.lib))),
        )
        .child(
            Node::new("intent-filter")
                .child(
                    Node::new("action")
                        .attr("name", attr::NAME, Value::Text(String::from("android.intent.action.MAIN"))),
                )
                .child(
                    Node::new("category").attr(
                        "name",
                        attr::NAME,
                        Value::Text(String::from("android.intent.category.LAUNCHER")),
                    ),
                ),
        );

    let application = Node::new("application")
        .attr("label", attr::LABEL, Value::Text(String::from(m.label)))
        .attr("hasCode", attr::HAS_CODE, Value::Bool(false))
        .child(activity);

    let root = Node::new("manifest")
        .plain("package", Value::Text(String::from(m.package)))
        .attr("versionCode", attr::VERSION_CODE, Value::Int(m.version_code as i32))
        .attr("versionName", attr::VERSION_NAME, Value::Text(String::from(m.version_name)))
        .child(
            Node::new("uses-sdk")
                .attr("minSdkVersion", attr::MIN_SDK_VERSION, Value::Int(m.min_sdk as i32))
                .attr("targetSdkVersion", attr::TARGET_SDK_VERSION, Value::Int(m.target_sdk as i32)),
        )
        .child(application);

    encode(&root)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The longest string the prefix holds is written, and one character more is
    /// refused: a truncating write would put a length in the file that the string
    /// beside it does not have.
    #[test]
    fn the_longest_string_the_prefix_holds_is_written_and_one_more_is_refused() {
        let longest = Node::new("a").plain("s", Value::Text("x".repeat(MAX_STRING)));
        assert!(encode(&longest).is_ok(), "the longest string the prefix holds is written");
        if let Ok(doc) = encode(&longest) {
            assert!(doc.len() > MAX_STRING, "the string is in the document, not dropped");
        }

        let longer = Node::new("a").plain("s", Value::Text("x".repeat(MAX_STRING + 1)));
        if let Err(Error::String { chars, limit, .. }) = encode(&longer) {
            assert_eq!(chars, MAX_STRING + 1);
            assert_eq!(limit, MAX_STRING);
        } else {
            assert!(encode(&longer).is_err(), "a string past the prefix is refused");
        }
    }

    /// The count field is a `u16`: an element at the maximum is written, and one
    /// more attribute is refused rather than stating zero.
    #[test]
    fn the_most_attributes_the_count_field_holds_are_written_and_one_more_is_refused() {
        let build = |n: usize| {
            let mut node = Node::new("a");
            for i in 0..n {
                node = node.plain("x", Value::Int(i as i32));
            }
            node
        };
        assert!(encode(&build(MAX_ATTRIBUTES)).is_ok(), "the count field's maximum is written");
        if let Ok(doc) = encode(&build(MAX_ATTRIBUTES)) {
            assert!(doc.len() > MAX_ATTRIBUTES, "the attributes are in the document, not dropped");
        }

        if let Err(Error::Attributes { count, limit, .. }) = encode(&build(MAX_ATTRIBUTES + 1)) {
            assert_eq!(count, MAX_ATTRIBUTES + 1);
            assert_eq!(limit, MAX_ATTRIBUTES);
        } else {
            assert!(
                encode(&build(MAX_ATTRIBUTES + 1)).is_err(),
                "one more attribute than the count field holds is refused"
            );
        }
    }
}
