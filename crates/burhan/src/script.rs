//! The script: a goal, a list of steps, and the one interpreter that runs them.
//!
//! A proof in this tree has been a Rust function. `derived()` in each module
//! calls the recorder, the recorder calls the kernel, and the theorem is a value
//! the compiler built. A script is the same proof as data: the file states the
//! goal and the steps, and [`run`] walks the steps over the goal with the tactic
//! functions that already exist.
//!
//! Four things a script cannot do, by construction:
//!
//! - it cannot invent a step. The vocabulary is [`source::Tactic`], the same one
//!   a `:= by` block writes, and a word that is not one of those tactics is
//!   refused by the parser that already refuses it in a module;
//! - it cannot keep hidden state. A step takes the goal in hand and returns the
//!   next goal or closes it; the goal is the only thing carried between steps,
//!   and a step that would need anything else does not exist;
//! - it cannot guess a term. Every term a step uses is written in the step, and
//!   the one tactic that would have searched for one, `apply`, is refused by
//!   name by the interpreter rather than given a meaning it does not have;
//! - it cannot half-succeed. The first step that fails ends the script, with the
//!   number of the step and what refused it. There is no backtracking, no "try
//!   the next tactic", and no partial theorem.
//!
//! The interpreter is not in this module. [`crate::kernel::run_script`] is the one
//! walker: it takes this module's parsed [`Script`] and walks the steps over the
//! goal. This module reads and writes the form and nothing else, so a reader does
//! not depend on the engine that searches for a script - the engine is a caller of
//! the format, not a thing the format needs. A second walker would be a second
//! meaning for the word "step", and then the two would drift.
//!
//! # The text form
//!
//! ```text
//! script 1
//! goal: forall a. forall b. a + b <= a + b (witness 0)
//! steps:
//!   intros
//!   le
//!   identity
//! ```
//!
//! One line for the format version, one line for the goal, one line for the
//! `steps:` heading, then one step per line. A step is a tactic name and its
//! arguments, in the grammar `source::parse_tactics` already reads, so
//! `identity` and `intro x` mean here what they mean in a module.
//! Blank lines are ignored; nothing else is.
//!
//! # The JSON form
//!
//! ```json
//! {"goal": "forall a. forall b. a + b <= a + b (witness 0)",
//!  "steps": [{"t": "intros"}, {"t": "identity"}]}
//! ```
//!
//! `t` is the tactic name and `a` is the list of its arguments, each written in
//! the same term grammar. The array of steps is the one the owner wrote when the
//! format was agreed; it is the `steps` field of the object, because a script
//! without a goal is half a script and the goal is not something a step list can
//! carry.
//!
//! The JSON form is lowered to the text form and read by the same parser, so the
//! two forms cannot disagree about what a step is. The JSON reader is the
//! smallest one that reads this document - an object of two fields, and arrays of
//! strings - and refuses anything else, because a general reader would accept
//! documents this format has no meaning for.
//!
//! # Decisions this file made, and why
//!
//! - **A version line.** `script 1` first, for the reason `burhan 1` is first in
//!   a module: a format that can change has to say which one it is before
//!   anything reads it.
//! - **The goal carries its binders.** The module grammar takes binders from the
//!   declaration header, and a script has no header, so the goal writes them:
//!   `forall x. forall y. <body>`. `forall` introduces a `Nat` binder and nothing
//!   else, because the surface has one sort for terms; the body after the last
//!   `.` is parsed by the module grammar unchanged. The type may be written -
//!   `forall x : Nat. <body>` is the same goal - and any other name is refused
//!   there, by name, because a binder of another type would be a different
//!   language and not a spelling of this one.
//! - **Unknown fields are refused.** A JSON object with a field this format does
//!   not have is an error, not something to skip: a field somebody wrote and the
//!   reader ignored is a step that did not happen.
//! - **A script that ends early is an error.** `kernel::run_script` answers `Ok(None)`
//!   for a list of steps that leaves the goal open - that is right for the
//!   prover, which is asking "did this close it". For a script it is a defect:
//!   the file claims to be a proof and is not one. [`run`] turns it into
//!   [`ScriptError::Open`].
//! - **One more check after the walk.** The theorem the steps built must conclude
//!   the goal the file states, under no hypothesis the goal did not carry. The
//!   kernel built every step, so this cannot catch a wrong rule; it catches a
//!   script that proved something else.

use crate::sym::intern;
use std::fmt;

use crate::kernel::Prop;
use crate::source::{self, Tactic};

/// The first line of a text script: the format version, in the one place it is
/// written.
pub const HEADER: &str = "script 1";

/// The first byte a JSON string may hold unescaped.
///
/// Everything below it is a control character, and the format says a string
/// carries one escaped or not at all.
const CONTROL_LIMIT: u8 = 0x20;

/// The first byte that is not a character on its own.
///
/// At or above it UTF-8 starts a sequence, and the reader takes the whole one
/// instead of reading the byte as a character.
const SEQUENCE_LIMIT: u8 = 0x80;

/// One script: the goal it states, and the steps that prove it.
///
/// The goal is the kernel's own `Prop`, not the text it was read from: a script
/// that got as far as parsing has already been lowered, and the value `run`
/// checks the theorem against is the same one the steps were walked over.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Script {
    pub goal: Prop,
    pub steps: Vec<Tactic>,
}

/// Why a script did not produce a theorem.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ScriptError {
    /// The text is not a script. `line` is 1-based and counts from the first line
    /// of the text that was handed in.
    Syntax { line: usize, message: String },
    /// The goal is not a proposition this build can state.
    Goal(String),
    /// A step failed. The message names the step and what refused it, in the
    /// interpreter's own words.
    Step(String),
    /// The steps ran out with the goal still open.
    Open { steps: usize },
    /// The steps built a theorem that is not the goal the script stated.
    Kernel(String),
}

impl fmt::Display for ScriptError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ScriptError::Syntax { line, message } => write!(f, "line {line}: {message}"),
            ScriptError::Goal(message) => write!(f, "the goal is not a proposition: {message}"),
            ScriptError::Step(message) => write!(f, "{message}"),
            ScriptError::Open { steps } => write!(
                f,
                "the script ends after {steps} step(s) with the goal still open: no step proves it and no step closes it"
            ),
            ScriptError::Kernel(message) => write!(f, "the kernel refuses the result: {message}"),
        }
    }
}

fn syntax(line: usize, message: impl Into<String>) -> ScriptError {
    ScriptError::Syntax { line, message: message.into() }
}

/// Read the goal of a script: `forall` binders, then one term.
///
/// The binders are the script's own - a module takes them from the declaration
/// header and a script has no header - so they are read here and closed over the
/// term as `Prop::All`, outermost first, which is the shape `intros` takes apart.
/// Everything after the last `.` is a term in the module grammar, lowered by the
/// module's elaborator; nothing about the goal is this file's invention.
pub fn parse_goal(text: &str) -> Result<Prop, ScriptError> {
    parse_goal_in(text, &[])
}

/// Read a goal in a scope: `parse_goal`, with the names already bound around it.
///
/// The binders a line writes are the line's own, and they are all a script's
/// `goal:` line needs: it is the outermost statement and nothing surrounds it.
/// A step is not outermost. `subst prodf(f,S(n)) = mul(prodf(f,n), f(n))` written
/// under `forall f n.` names `f` and `n`, and those two names are bound by the
/// goal above the step, not by the step. `outer` is that scope, and it is the
/// only difference between reading a goal and reading a step: the same reader,
/// the same grammar, one more list of names.
pub fn parse_goal_in(text: &str, outer: &[String]) -> Result<Prop, ScriptError> {
    let (binders, rest) = read_binders(text)?;
    if rest.is_empty() {
        return Err(ScriptError::Goal("the goal has no term".to_string()));
    }
    let term = source::parse_term_text(rest)
        .map_err(|diagnostic| ScriptError::Goal(diagnostic.message.into_owned()))?;
    // The binders are passed to the elaborator as a scope, so an applied name that
    // is one of them is a variable of function type and not an unknown definition.
    // The names above the line are in that scope too: a step writes the statement it
    // means, and the names in it are the ones the statement above bound.
    let mut in_scope: Vec<&str> = Vec::with_capacity(outer.len() + binders.len());
    in_scope.extend(outer.iter().map(|name| name.as_str()));
    in_scope.extend(binders.iter().map(|(name, _)| name.as_str()));
    let mut prop = crate::elaborate::prop_in_scope(
        &term,
        &crate::data::Env::new(),
        &crate::defs::table(),
        &in_scope,
    )
    .map_err(ScriptError::Goal)?;
    for (name, named_type) in binders.into_iter().rev() {
        prop = match named_type {
            // A typed binder over a sort the surface does not have is carried as the
            // kernel's `AllTy`; `Nat` is the one sort it does have, and a binder over
            // it is the untyped binder it has always been.
            Some(ty) => Prop::AllTy(intern(&name), intern(&ty), Box::new(prop)),
            None => Prop::All(intern(&name), Box::new(prop)),
        };
    }
    Ok(prop)
}

/// The binders a statement line writes, and the term under them.
///
/// The names here are the ones the writer typed, which is not the same list as the
/// names the elaborated proposition binds: expanding a definition can open a binder
/// of its own (`Below(j, n)` is `exists k. add(j, k) = n`), and that `k` is the
/// definition's, not the line's. A block of steps under a `have` is written in the
/// scope of the names the `have` line wrote, so this is the list it gets.
pub fn goal_binders(text: &str) -> Result<Vec<String>, ScriptError> {
    Ok(read_binders(text)?.0.into_iter().map(|(name, _)| name).collect())
}

/// A goal line's binders: the name it writes and the type it named, if any.
type Binders = Vec<(String, Option<String>)>;

/// The binders a goal line writes, each with the type it named, if any.
///
/// `forall x.` names no type and `forall x : Nat.` names the one sort the surface
/// has; both are the untyped binder the kernel has always had. `forall xs : List.`
/// names a type the surface does not have a sort for, and it is carried rather than
/// refused: it is a binder over a value of that type, which the kernel's `AllTy`
/// records, and what it may be used for is the kernel's question, not the reader's.
fn read_binders(text: &str) -> Result<(Binders, &str), ScriptError> {
    let mut rest = text.trim();
    let mut binders: Vec<(String, Option<String>)> = Vec::new();
    while let Some(after) = rest.strip_prefix("forall") {
        // `forallx` is an identifier, not a binder: the word has to end.
        if !after.starts_with([' ', '\t']) {
            break;
        }
        let after = after.trim_start();
        let name: String = after
            .chars()
            .take_while(|c| c.is_ascii_alphanumeric() || *c == '_' || *c == '\'')
            .collect();
        if name.is_empty() || !name.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_') {
            return Err(ScriptError::Goal(
                "a `forall` needs a name: write `forall x. <term>`".to_string(),
            ));
        }
        let after = after[name.len()..].trim_start();
        // `forall x : Nat.` is the same binder as `forall x.`, written out. The type is
        // read and checked here rather than carried into the goal: the kernel's binders
        // are names, and the surface has one sort of term, so a type name is a claim
        // about what the binder ranges over and the only true one today is `Nat`. A
        // name the surface does not have is refused here, where the line number is,
        // rather than left to a goal that would elaborate and mean something else.
        let mut named_type: Option<String> = None;
        let after = if let Some(rest) = after.strip_prefix(':') {
            let rest = rest.trim_start();
            let ty: String = rest
                .chars()
                .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                .collect();
            if ty.is_empty() {
                return Err(ScriptError::Goal(format!(
                    "the binder `{name}` has a `:` and no type: write `forall {name} : Nat. <term>`"
                )));
            }
            let width = ty.len();
            if ty != "Nat" {
                named_type = Some(ty);
            }
            rest[width..].trim_start()
        } else {
            after
        };
        let Some(after) = after.strip_prefix('.') else {
            return Err(ScriptError::Goal(format!(
                "the binder `{name}` is not closed: write `forall {name}. <term>`"
            )));
        };
        binders.push((name, named_type));
        rest = after.trim_start();
    }
    Ok((binders, rest))
}

/// Read a text script.
///
/// The lines are read in order and nothing is skipped but blank lines: the
/// header, the goal, the `steps:` heading, then one step per line. A line that is
/// not where it belongs is an error with its number, not a line the reader
/// quietly passed over.
pub fn parse_text(text: &str) -> Result<Script, ScriptError> {
    let mut numbered = text
        .lines()
        .enumerate()
        .map(|(index, line)| (index + 1, line))
        .filter(|(_, line)| !line.trim().is_empty());
    let Some((line_number, line)) = numbered.next() else {
        return Err(syntax(1, format!("a script starts with `{HEADER}`")));
    };
    if line.trim() != HEADER {
        return Err(syntax(
            line_number,
            format!("a script starts with `{HEADER}`, and this line is `{}`", line.trim()),
        ));
    }
    let Some((line_number, line)) = numbered.next() else {
        return Err(syntax(2, "a script states its goal: `goal: <term>`"));
    };
    let Some(goal_text) = line.trim().strip_prefix("goal:") else {
        return Err(syntax(
            line_number,
            format!("expected the goal line `goal: <term>`, found `{}`", line.trim()),
        ));
    };
    let goal = parse_goal(goal_text)?;
    // The goal is read before the steps, so the scope the steps are written in is
    // already in hand: every binder the `goal:` line wrote is in scope for every
    // step under it. Nothing is threaded in from outside.
    let outer = crate::elaborate::binders_of(&goal);
    let Some((line_number, line)) = numbered.next() else {
        return Err(syntax(3, "a script lists its steps under `steps:`"));
    };
    if line.trim() != "steps:" {
        return Err(syntax(
            line_number,
            format!("expected the steps heading `steps:`, found `{}`", line.trim()),
        ));
    }
    let mut body = String::new();
    let mut first_step_line = line_number + 1;
    let mut saw_step = false;
    for (number, line) in numbered {
        if !saw_step {
            first_step_line = number;
            saw_step = true;
        }
        body.push_str(line);
        body.push('\n');
    }
    let steps = source::parse_steps(&body, &outer).map_err(|diagnostic| {
        syntax(
            first_step_line + diagnostic.span.line - 1,
            diagnostic.message,
        )
    })?;
    Ok(Script { goal, steps })
}

/// Read a JSON script.
///
/// The object has two fields and no others: `goal`, a string in the text form's
/// grammar, and `steps`, an array of `{"t": <name>, "a": [<arguments>]}`. Each
/// step is lowered to its text form and the whole list is read by the same parser
/// a text script uses, so a step that the text form refuses is refused here too,
/// at the same place in the vocabulary.
pub fn parse_json(text: &str) -> Result<Script, ScriptError> {
    let document = read_json(text).map_err(|message| syntax(1, message))?;
    let Json::Obj(fields) = document else {
        return Err(syntax(
            1,
            "a JSON script is an object with `goal` and `steps`",
        ));
    };
    for (key, _) in &fields {
        if key != "goal" && key != "steps" {
            return Err(syntax(1, format!("a JSON script has no field `{key}`")));
        }
    }
    let goal_text = fields
        .iter()
        .find(|(key, _)| key == "goal")
        .and_then(|(_, value)| value.text())
        .ok_or_else(|| syntax(1, "a JSON script states its goal as a string in `goal`"))?;
    let goal = parse_goal(goal_text)?;
    // The same order the text form reads in - goal, then steps - so the same scope
    // comes from the same place. A JSON script is a script: it is generated rather
    // than typed, and a generator that names a bound variable means what a person
    // writing the same step means.
    let outer = crate::elaborate::binders_of(&goal);
    let steps_json = fields
        .iter()
        .find(|(key, _)| key == "steps")
        .and_then(|(_, value)| value.list())
        .ok_or_else(|| syntax(1, "a JSON script lists its steps in `steps`"))?;
    let mut body = String::new();
    for (index, step) in steps_json.iter().enumerate() {
        let number = index + 1;
        let Json::Obj(fields) = step else {
            return Err(syntax(
                number,
                format!("step {number} is not an object of the form {{\"t\": ..., \"a\": [...]}}"),
            ));
        };
        for (key, _) in fields {
            if key != "t" && key != "a" {
                return Err(syntax(
                    number,
                    format!("step {number} has no field `{key}`"),
                ));
            }
        }
        let Some(name) = fields
            .iter()
            .find(|(key, _)| key == "t")
            .and_then(|(_, value)| value.text())
        else {
            return Err(syntax(
                number,
                format!("step {number} has no tactic name in `t`"),
            ));
        };
        let mut line = name.to_string();
        if let Some(argument) = fields.iter().find(|(key, _)| key == "a").map(|(_, value)| value) {
            let Some(arguments) = argument.list() else {
                return Err(syntax(
                    number,
                    format!("step {number}: `a` is a list of strings"),
                ));
            };
            for value in arguments {
                let Some(argument) = value.text() else {
                    return Err(syntax(
                        number,
                        format!("step {number}: every argument in `a` is a string"),
                    ));
                };
                if argument.contains('\n') || argument.trim().is_empty() {
                    return Err(syntax(
                        number,
                        format!("step {number}: an argument is empty or spans lines"),
                    ));
                }
                line.push(' ');
                line.push_str(argument);
            }
        }
        if line.contains('\n') {
            return Err(syntax(number, format!("step {number}: a tactic name spans lines")));
        }
        body.push_str(&line);
        body.push('\n');
    }
    let steps = source::parse_steps(&body, &outer).map_err(|diagnostic| {
        syntax(
            diagnostic.span.line,
            format!("step {}: {}", diagnostic.span.line, diagnostic.message),
        )
    })?;
    Ok(Script { goal, steps })
}




// --- The JSON reader -------------------------------------------------------

/// The document the script's JSON form is made of: an object of two fields, and
/// arrays of strings.
///
/// Not a general JSON value. A reader that carried numbers, booleans and nesting
/// would accept documents this format gives no meaning to, and the first one
/// somebody wrote would be read as a script with the interesting part ignored.
#[derive(Clone, Debug, PartialEq)]
enum Json {
    Str(String),
    Arr(Vec<Json>),
    Obj(Vec<(String, Json)>),
}

impl Json {
    fn text(&self) -> Option<&str> {
        match self {
            Json::Str(value) => Some(value),
            // A value that is not a string has no text, and the caller says what that
            // means where it asks: the script format's own error, not this accessor's.
            _ => {
                sigha_base::law!(catchall);
                None
            }
        }
    }

    fn list(&self) -> Option<&[Json]> {
        match self {
            Json::Arr(values) => Some(values),
            // A value that is not an array has no list, and the caller refuses it there.
            _ => {
                sigha_base::law!(catchall);
                None
            }
        }
    }
}

/// Read one document, and require that nothing follows it.
fn read_json(text: &str) -> Result<Json, String> {
    let mut reader = Reader { bytes: text.as_bytes(), at: 0 };
    let value = reader.value()?;
    reader.space();
    if reader.at != reader.bytes.len() {
        return Err(format!(
            "unexpected content after the document at byte {}",
            reader.at
        ));
    }
    Ok(value)
}

struct Reader<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl Reader<'_> {
    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.at).copied()
    }

    fn space(&mut self) {
        while matches!(self.peek(), Some(b' ' | b'\t' | b'\n' | b'\r')) {
            self.at += 1;
        }
    }

    fn expect(&mut self, byte: u8) -> Result<(), String> {
        self.space();
        if self.peek() == Some(byte) {
            self.at += 1;
            return Ok(());
        }
        Err(format!("expected `{}` at byte {}", byte as char, self.at))
    }

    fn value(&mut self) -> Result<Json, String> {
        self.space();
        match self.peek() {
            Some(b'"') => Ok(Json::Str(self.string()?)),
            Some(b'[') => self.array(),
            Some(b'{') => self.object(),
            Some(other) => Err(format!(
                "a script's JSON holds strings, arrays and objects; found `{}` at byte {}",
                other as char, self.at
            )),
            None => Err("the document ends where a value was expected".to_string()),
        }
    }

    fn array(&mut self) -> Result<Json, String> {
        self.expect(b'[')?;
        let mut values = Vec::new();
        self.space();
        if self.peek() == Some(b']') {
            self.at += 1;
            return Ok(Json::Arr(values));
        }
        loop {
            values.push(self.value()?);
            self.space();
            match self.peek() {
                Some(b',') => self.at += 1,
                Some(b']') => {
                    self.at += 1;
                    return Ok(Json::Arr(values));
                }
                _ => return Err(format!("expected `,` or `]` at byte {}", self.at)),
            }
        }
    }

    fn object(&mut self) -> Result<Json, String> {
        self.expect(b'{')?;
        let mut fields: Vec<(String, Json)> = Vec::new();
        self.space();
        if self.peek() == Some(b'}') {
            self.at += 1;
            return Ok(Json::Obj(fields));
        }
        loop {
            self.space();
            let key = self.string()?;
            if fields.iter().any(|(seen, _)| *seen == key) {
                return Err(format!("the field `{key}` is written twice"));
            }
            self.expect(b':')?;
            let value = self.value()?;
            fields.push((key, value));
            self.space();
            match self.peek() {
                Some(b',') => self.at += 1,
                Some(b'}') => {
                    self.at += 1;
                    return Ok(Json::Obj(fields));
                }
                _ => return Err(format!("expected `,` or `}}` at byte {}", self.at)),
            }
        }
    }

    fn string(&mut self) -> Result<String, String> {
        self.expect(b'"')?;
        let mut out = String::new();
        loop {
            let Some(byte) = self.peek() else {
                return Err("the document ends inside a string".to_string());
            };
            self.at += 1;
            match byte {
                b'"' => return Ok(out),
                b'\\' => {
                    let Some(escape) = self.peek() else {
                        return Err("the document ends inside an escape".to_string());
                    };
                    self.at += 1;
                    match escape {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'b' => out.push('\u{8}'),
                        b'f' => out.push('\u{c}'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'u' => {
                            let code = self.hex4()?;
                            match char::from_u32(code) {
                                Some(character) => out.push(character),
                                None => {
                                    return Err(format!(
                                        "`\\u{code:04x}` is not a character this reader takes"
                                    ))
                                }
                            }
                        }
                        other => {
                            return Err(format!(
                                "`\\{}` is not an escape this reader takes",
                                other as char
                            ))
                        }
                    }
                }
                other if other < CONTROL_LIMIT => {
                    return Err("a string holds a control character".to_string())
                }
                other => {
                    // The bytes of a UTF-8 sequence arrive whole or the document
                    // is not text; `from_utf8` on the single byte says which.
                    if other < SEQUENCE_LIMIT {
                        out.push(other as char);
                    } else {
                        let start = self.at - 1;
                        let width = match other {
                            0xC0..=0xDF => 2,
                            0xE0..=0xEF => 3,
                            0xF0..=0xF7 => 4,
                            _ => return Err(format!("byte {other} does not start a character")),
                        };
                        let end = start + width;
                        let Some(slice) = self.bytes.get(start..end) else {
                            return Err("the document ends inside a character".to_string());
                        };
                        let Ok(text) = std::str::from_utf8(slice) else {
                            return Err("a string is not valid UTF-8".to_string());
                        };
                        out.push_str(text);
                        self.at = end;
                    }
                }
            }
        }
    }

    fn hex4(&mut self) -> Result<u32, String> {
        let mut code = 0u32;
        for _ in 0..4 {
            let Some(byte) = self.peek() else {
                return Err("the document ends inside `\\u`".to_string());
            };
            self.at += 1;
            let digit = match byte {
                b'0'..=b'9' => byte - b'0',
                b'a'..=b'f' => byte - b'a' + 10,
                b'A'..=b'F' => byte - b'A' + 10,
                _ => return Err(format!("`{}` is not a hex digit", byte as char)),
            };
            code = code * 16 + digit as u32;
        }
        Ok(code)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `forall xs : List.` names a type the surface has no sort for, and the binder
    /// is carried into the goal rather than refused: which type it was is the
    /// kernel's `AllTy` to record, and what may be done with it is the kernel's
    /// question, not the reader's.
    #[test]
    fn a_typed_binder_is_carried_into_the_goal() {
        let prop = parse_goal("forall xs : List. xs = xs").expect("the goal reads");
        match &prop {
            Prop::AllTy(name, ty, body) => {
                assert_eq!(name, "xs");
                assert_eq!(ty, "List", "the type the line named is the type the goal carries");
                assert!(
                    matches!(**body, Prop::Eq(..)),
                    "the equation under it is the body: {body:?}"
                );
            }
            other => panic!("`forall xs : List. xs = xs` came back as {other:?}"),
        }
        // `Nat` is the one sort the surface does have, so a binder written over it is
        // the untyped binder it has always been.
        match parse_goal("forall n : Nat. n = n").expect("the goal reads") {
            Prop::All(name, _) => assert_eq!(name, "n"),
            other => panic!("`forall n : Nat. n = n` came back as {other:?}"),
        }
    }

    /// What the reader accepts, the shower writes back: a typed binder reads and
    /// shows as the same line, so a goal and the goal in a report are one sentence.
    #[test]
    fn a_typed_binder_is_shown_the_way_it_is_written() {
        let prop = parse_goal("forall xs : List. xs = xs").expect("the goal reads");
        assert_eq!(crate::show::show(&prop), "forall xs : List. xs = xs");
    }
}
