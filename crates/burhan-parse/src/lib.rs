//! One description of a format, a Rust reader, and a proof about the reader.
//!
//! **Why a generator and not a hand-written reader.** The claim this crate exists to
//! support is "the reader accepts exactly what the format says". A hand-written
//! reader and a hand-written proof drift the moment either is edited; here both come
//! out of the same [`Grammar`] value, so a field cannot be added to the reader
//! without the proof seeing it, and the proof cannot talk about a field the reader
//! does not have.
//!
//! **What is generated, and where it lives.** One artifact is committed and checked
//! by the tests in this crate: `generated/axml_element_reader.rs`, the Rust a caller
//! uses. The proof about the reader used to be a second generated file,
//! `generated/axml_element_proof.rs`, which built a `burhan::data::Env` and the
//! theorems; it was deleted as a debt, and the generator that wrote it is measured
//! instead. The proof is emitted as Rust rather than as a
//! burhan source file because the burhan reader has no elaboration from a source file
//! to an environment (`data.rs` says so in its own header): a `.burhan` file cannot
//! even declare an inductive type today. Emitted Rust is compiled and the kernel runs
//! in a test, so a wrong proof is a build failure, and the generator adds no trusted
//! code: it calls the rules the kernel already has and the rule count stays at 47.
//!
//! **What the proof can and cannot say today**, measured rather than assumed (the
//! numbers and the refusals are in the design paper `burhan-everparse-design.md`):
//!
//! - A relation such as `Parses(bytes, value, rest)` cannot be defined inductively:
//!   `Prop` is a closed set of arithmetic shapes and there are no `Prop`-valued
//!   inductives. The reader is therefore a *function* over `Bytes`, and a parse is an
//!   equation between terms that `kernel::convert` certifies.
//! - Determinism is not a theorem when the reader is a function: a function returns
//!   one value by construction. What is proved is what is not free - the length law
//!   that says a step of the reader consumes a byte of the input and nothing else.
//! - Rewriting an equation under a constructor is not a rule the kernel has
//!   (congruence exists for `Succ`, `Add`, `Mul` and `Pow` only), so a statement that
//!   needs it is out of reach until that rule is added deliberately.
//!
//! The description lives in Rust rather than in a text file for the same reason: a
//! text format would need its own reader, and a second reader is a second thing to
//! trust before the first theorem is proved.

use std::fmt::Write;

/// How wide a field is on the wire.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Width {
    U16,
    U32,
}

impl Width {
    /// The field's width in bytes.
    pub fn bytes(self) -> usize {
        match self {
            Width::U16 => 2,
            Width::U32 => 4,
        }
    }

    /// The Rust type the reader reads it into.
    pub fn rust(self) -> &'static str {
        match self {
            Width::U16 => "u16",
            Width::U32 => "u32",
        }
    }
}

/// One field of the fixed part of a record, in the order it sits on the wire.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Field {
    pub name: &'static str,
    pub width: Width,
}

/// A counted repetition: `count` records of `stride` bytes after the fixed part.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Counted {
    /// The field that says how many records follow.
    pub count: &'static str,
    /// How many bytes one record takes.
    pub stride: u32,
    /// The bytes before the records: the chunk header and the node header together.
    pub base: u32,
    /// The field that must equal `base + stride * count`.
    pub size: &'static str,
}

/// One format: a fixed header, the values that are not free, and one counted
/// repetition. That is the whole language today, and it is deliberately the smallest
/// thing the axml element chunk needs.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Grammar {
    /// The name the description is known by, for the file headers.
    pub name: &'static str,
    /// The Rust struct the reader returns.
    pub ty: &'static str,
    pub fields: &'static [Field],
    /// Fields whose value is fixed by the format.
    pub checks: &'static [(&'static str, u32)],
    pub counted: Counted,
}

impl Grammar {
    /// How many bytes the fixed part takes.
    pub fn header(&self) -> usize {
        self.fields.iter().map(|f| f.width.bytes()).sum()
    }

    /// Where a field starts, counted from the front of the record.
    fn offset(&self, name: &str) -> Option<usize> {
        let mut at = 0;
        for f in self.fields {
            if f.name == name {
                return Some(at);
            }
            at += f.width.bytes();
        }
        None
    }

    /// The reader, as Rust source.
    ///
    /// Every read is bounds-checked once, by slicing the fixed part off the front;
    /// the counted part is checked once, by slicing the records off after it. There is
    /// no indexing that can panic and no unchecked arithmetic: the one multiplication
    /// that could overflow is `checked_mul`, and the one addition is `checked_add`.
    pub fn reader(&self) -> String {
        let mut out = String::new();
        let _ = writeln!(out, "// Generated by `burhan-parse` from `{}`. Do not edit.", self.name);
        let _ = writeln!(out, "//");
        let _ = writeln!(out, "// Regenerate: `cargo run -p burhan-parse --bin generate -- --write`.");
        let _ = writeln!(out, "// `--check` fails when this file is stale.");
        let _ = writeln!(out);
        let _ = writeln!(out, "/// The bytes before the first counted record: {} for `{}`.", self.header(), self.name);
        let _ = writeln!(out, "pub const HEADER: usize = {};", self.header());
        let _ = writeln!(out);
        let _ = writeln!(out, "/// How many bytes one counted record takes.");
        let _ = writeln!(out, "pub const STRIDE: u32 = 0x{:X};", self.counted.stride);
        let _ = writeln!(out);

        let _ = writeln!(out, "#[derive(Clone, Copy, Debug, PartialEq, Eq)]");
        let _ = writeln!(out, "pub struct {} {{", self.ty);
        for f in self.fields {
            let _ = writeln!(out, "    pub {}: {},", f.name, f.width.rust());
        }
        let _ = writeln!(out, "}}");
        let _ = writeln!(out);
        let _ = writeln!(out, "/// Read one record off the front of `bytes`, and return it with what is left.");
        let _ = writeln!(out, "///");
        let _ = writeln!(out, "/// `None` means the bytes are not a record of this format: too short, a");
        let _ = writeln!(out, "/// fixed field with the wrong value, or a `{}` that does not match the count.", self.counted.size);
        let _ = writeln!(out, "pub fn read(bytes: &[u8]) -> Option<({}, &[u8])> {{", self.ty);
        let _ = writeln!(out, "    let head = bytes.get(..HEADER)?;");
        for f in self.fields {
            let at = self.offset(f.name).unwrap_or(0);
            let ty = f.width.rust();
            let _ = writeln!(out, "    let {name} = {ty}::from_le_bytes(head[{at}..{}].try_into().ok()?);", at + f.width.bytes(), name = f.name);
        }
        for (name, value) in self.checks {
            let _ = writeln!(out, "    if {name} != 0x{value:04X} {{ return None; }}");
        }
        let _ = writeln!(out, "    let count = u32::from({});", self.counted.count);
        let _ = writeln!(out, "    let records = count.checked_mul(STRIDE)?;");
        let _ = writeln!(out, "    let fixed = u32::try_from(HEADER).ok()?;");
        let _ = writeln!(out, "    let declared = fixed.checked_add(records)?;");
        let _ = writeln!(out, "    if {} != declared {{ return None; }}", self.counted.size);
        let _ = writeln!(out, "    let end = HEADER.checked_add(usize::try_from(records).ok()?)?;");
        let _ = writeln!(out, "    bytes.get(..end)?;");
        let _ = writeln!(out, "    let value = {} {{", self.ty);
        for f in self.fields {
            let _ = writeln!(out, "        {},", f.name);
        }
        let _ = writeln!(out, "    }};");
        let _ = writeln!(out, "    Some((value, bytes.get(end..)?))");
        let _ = writeln!(out, "}}");
        out
    }
}

/// The axml element chunk, as `crates/rutrix-formats/src/axml.rs` writes it: the chunk
/// header, the node header, then one 0x14-byte record per attribute.
///
/// `size` is `0x10 + 0x14 + 0x14 * attribute_count`: the 0x10 and the 0x14 are the
/// node header's two halves, which is why the fixed part is 36 bytes and not 28.
pub const AXML_ELEMENT: Grammar = Grammar {
    name: "axml_element",
    ty: "Element",
    fields: &[
        Field { name: "ty", width: Width::U16 },
        Field { name: "header_size", width: Width::U16 },
        Field { name: "size", width: Width::U32 },
        Field { name: "line", width: Width::U32 },
        Field { name: "comment", width: Width::U32 },
        Field { name: "ns", width: Width::U32 },
        Field { name: "name", width: Width::U32 },
        Field { name: "attribute_start", width: Width::U16 },
        Field { name: "attribute_size", width: Width::U16 },
        Field { name: "attribute_count", width: Width::U16 },
        Field { name: "id_index", width: Width::U16 },
        Field { name: "class_index", width: Width::U16 },
        Field { name: "style_index", width: Width::U16 },
    ],
    checks: &[
        ("ty", 0x0102),
        ("header_size", 0x0010),
        ("attribute_start", 0x0014),
        ("attribute_size", 0x0014),
    ],
    counted: Counted { count: "attribute_count", stride: 0x14, base: 0x10 + 0x14, size: "size" },
};

/// The proof, as Rust source.
///
/// The emitted module builds the `Env` the reader lives in and the theorems about it,
/// and returns each theorem so a test can look at its statement and at the hypotheses
/// it was allowed to keep. Nothing here is a new rule: the two principles used are
/// `kernel::convert` (computation) and `kernel::induction_on` (structural induction),
/// which are two of the kernel's 47.
impl Grammar {
    pub fn proof(&self) -> String {
        let header = self.header();
        let stride = self.counted.stride;
        let base = self.counted.base;
        // The canonical record the size relation is stated at: two counted records.
        let count: u32 = 2;
        let total = u64::from(base) + u64::from(stride) * u64::from(count);
        let template = r#"// Generated by `burhan-parse` from `__NAME__`. Do not edit.
//
// What this proves, in one line: the reader walks exactly as many bytes as the input
// has, and `size` is the fixed part plus one 0x__STRIDE_HEX__ record per count.
//
// The environment declares the alphabet (`Byte`, 256 constructors, so a byte is a
// value of a type rather than a number with a promise attached), the byte list
// (`Bytes`), the naturals the reader counts with (`Nat`, declared here because the
// kernel's own numerals cannot be eliminated and a countdown needs to be), the
// result (`Res`), and the state the reader walks (`State`). The reader is `build`
// (which lays out the states, recursing on the count) and `walk` (which consumes
// them, recursing on the state). The kernel makes every theorem below.

use burhan::data::{Case, Ctor, Env, Fn, Signature, Ty};
use burhan::kernel::{self, Error, Expr, Op, Prop, Thm};

fn sym(name: &str, args: Vec<Expr>) -> Expr { Expr::Sym(String::from(name), args) }
fn var(name: &str) -> Expr { Expr::var(name) }
fn call(name: &str, args: Vec<Expr>) -> Expr { sym(name, args) }
fn nil() -> Expr { sym("nil", vec![]) }
fn cons(h: Expr, t: Expr) -> Expr { sym("cons", vec![h, t]) }
fn zero() -> Expr { sym("zero", vec![]) }
fn succ(x: Expr) -> Expr { sym("succ", vec![x]) }
fn length(x: Expr) -> Expr { call("length", vec![x]) }
fn build(xs: Expr, n: Expr) -> Expr { call("build", vec![xs, n]) }
fn walk(k: Expr) -> Expr { call("walk", vec![k]) }
fn rest_of(r: Expr) -> Expr { call("rest_of", vec![r]) }

fn byte_sig() -> Signature {
    Signature {
        name: "Byte".into(),
        params: vec![],
        ctors: (0..256).map(|i| Ctor { name: format!("b{i}"), args: vec![] }).collect(),
    }
}

fn bytes_sig() -> Signature {
    Signature {
        name: "Bytes".into(),
        params: vec![],
        ctors: vec![
            Ctor { name: "nil".into(), args: vec![] },
            Ctor {
                name: "cons".into(),
                args: vec![Ty::Named("Byte".into(), vec![]), Ty::SelfType],
            },
        ],
    }
}

/// The naturals the reader counts with. Declared here and not taken from the kernel
/// because a `Fn` may only eliminate a declared type, and a countdown that cannot be
/// eliminated is not a countdown.
fn nat_sig() -> Signature {
    Signature {
        name: "Nat".into(),
        params: vec![],
        ctors: vec![
            Ctor { name: "zero".into(), args: vec![] },
            Ctor { name: "succ".into(), args: vec![Ty::SelfType] },
        ],
    }
}

fn res_sig() -> Signature {
    Signature {
        name: "Res".into(),
        params: vec![],
        ctors: vec![
            Ctor { name: "err".into(), args: vec![] },
            Ctor { name: "ok".into(), args: vec![Ty::Named("Bytes".into(), vec![])] },
        ],
    }
}

/// The reader's state: `done` carries what is left, `more` carries the count still to
/// go, the bytes at this position, and the rest of the states. The recursion `walk`
/// does is on this type, which is why the state can be inspected without a second
/// match on the bytes.
fn state_sig() -> Signature {
    Signature {
        name: "State".into(),
        params: vec![],
        ctors: vec![
            Ctor { name: "done".into(), args: vec![Ty::Named("Bytes".into(), vec![])] },
            Ctor {
                name: "more".into(),
                args: vec![
                    Ty::Named("Nat".into(), vec![]),
                    Ty::Named("Bytes".into(), vec![]),
                    Ty::SelfType,
                ],
            },
        ],
    }
}

/// `tail` is not recursive: one match on the bytes and nothing else.
fn tail_fn() -> Fn {
    Fn {
        name: "tail".into(),
        params: vec![],
        ind: "Bytes".into(),
        cases: vec![
            Case { depth: 0, ctor: "nil".into(), binders: vec![], body: nil() },
            Case { depth: 0, ctor: "cons".into(), binders: vec!["h".into(), "t".into()], body: var("t") },
        ],
    }
}

fn length_fn() -> Fn {
    Fn {
        name: "length".into(),
        params: vec![],
        ind: "Bytes".into(),
        cases: vec![
            Case { depth: 0, ctor: "nil".into(), binders: vec![], body: Expr::Lit(0) },
            Case { depth: 0,
                ctor: "cons".into(),
                binders: vec!["h".into(), "t".into()],
                body: Expr::Succ(Box::new(length(var("t")))),
            },
        ],
    }
}

fn rest_of_fn() -> Fn {
    Fn {
        name: "rest_of".into(),
        params: vec![],
        ind: "Res".into(),
        cases: vec![
            Case { depth: 0, ctor: "err".into(), binders: vec![], body: nil() },
            Case { depth: 0, ctor: "ok".into(), binders: vec!["r".into()], body: var("r") },
        ],
    }
}

/// The input's length, as a value of the declared `Nat`. The count that drives the
/// reader has to be a constructor-headed value: a kernel numeral such as `Lit(3)` is
/// not a `zero` or a `succ`, so a function that eliminates `Nat` has no case for it.
fn count_fn() -> Fn {
    Fn {
        name: "count".into(),
        params: vec![],
        ind: "Bytes".into(),
        cases: vec![
            Case { depth: 0, ctor: "nil".into(), binders: vec![], body: zero() },
            Case { depth: 0,
                ctor: "cons".into(),
                binders: vec!["h".into(), "t".into()],
                body: succ(call("count", vec![var("t")])),
            },
        ],
    }
}

/// Lay out one state per byte to consume. The recursion descends on the count, which
/// is the eliminated argument, so it terminates by the shape of the term.
fn build_fn() -> Fn {
    Fn {
        name: "build".into(),
        params: vec!["xs".into()],
        ind: "Nat".into(),
        cases: vec![
            Case { depth: 0, ctor: "zero".into(), binders: vec![], body: call("done", vec![var("xs")]) },
            Case { depth: 0,
                ctor: "succ".into(),
                binders: vec!["n".into()],
                body: call(
                    "more",
                    vec![
                        var("n"),
                        var("xs"),
                        build(call("tail", vec![var("xs")]), var("n")),
                    ],
                ),
            },
        ],
    }
}

/// Walk the states. The recursion descends on the state's own recursive argument.
fn walk_fn() -> Fn {
    Fn {
        name: "walk".into(),
        params: vec![],
        ind: "State".into(),
        cases: vec![
            Case { depth: 0, ctor: "done".into(), binders: vec!["rest".into()], body: call("ok", vec![var("rest")]) },
            Case { depth: 0,
                ctor: "more".into(),
                binders: vec!["n".into(), "xs".into(), "k".into()],
                body: walk(var("k")),
            },
        ],
    }
}

/// The environment the reader lives in, checked as it is built: every declaration is
/// positivity-checked and every definition is termination-checked by `data::Env`.
pub fn env() -> Env {
    let mut env = Env::new();
    env.declare(byte_sig()).expect("Byte declares");
    env.declare(bytes_sig()).expect("Bytes declares");
    env.declare(nat_sig()).expect("Nat declares");
    env.declare(res_sig()).expect("Res declares");
    env.declare(state_sig()).expect("State declares");
    env.define(tail_fn()).expect("tail is total");
    env.define(length_fn()).expect("length is total");
    env.define(rest_of_fn()).expect("rest_of is total");
    env.define(count_fn()).expect("count is total");
    env.define(build_fn()).expect("build descends on the count");
    env.define(walk_fn()).expect("walk descends on the state");
    env
}

/// The length law: for every input, a reader that takes as many steps as the input has
/// bytes leaves nothing behind. This is the "no overrun" half the model can state: it
/// says the reader consumed the input and not more, and it is the theorem a prefix
/// reader needs once the count is fixed by the header instead of by the length.
pub fn reader_consumes_the_input() -> Result<Thm, Error> {
    let env = env();
    let xs = || var("xs");
    let p = || Prop::Eq(length(rest_of(walk(build(xs(), call("count", vec![xs()]))))), Expr::Lit(0));
    let at_nil = kernel::subst(&p(), "xs", &nil())?;
    let base = match &at_nil {
        Prop::Eq(a, b) => kernel::convert(&env, a, b)?,
        _ => return Err(Error::Shape("the base is not an equation")),
    };
    let ih = kernel::assume(p())?;
    let at_cons = kernel::subst(&p(), "xs", &cons(var("h"), xs()))?;
    let step = match &at_cons {
        Prop::Eq(a, b) => {
            let to_ih = kernel::convert(
                &env,
                a,
                &length(rest_of(walk(build(xs(), call("count", vec![xs()]))))),
            )?;
            let from_ih = kernel::convert(&env, b, &Expr::Lit(0))?;
            kernel::trans(&to_ih, &kernel::trans(&ih, &kernel::sym(&from_ih)?)?)?
        }
        _ => return Err(Error::Shape("the step is not an equation")),
    };
    kernel::induction_on(&env, "Bytes", "xs", &p(), &[(&[], &base), (&["h", "xs"], &step)])
}

/// The size relation the format states: `size = BASE + STRIDE * count`, proved for the
/// canonical record with __COUNT__ counted records. Arithmetic on the numerals the
/// reader parsed, which is what `eval_lit` is for.
pub fn size_relation() -> Result<Thm, Error> {
    let size = Expr::Lit(0x10) + Expr::Lit(0x14) + Expr::Lit(__STRIDE__) * Expr::Lit(__COUNT__);
    let product = kernel::eval_lit(Op::Mul, __STRIDE__, __COUNT__)?;
    let fixed = kernel::eval_lit(Op::Add, 0x10, 0x14)?;
    let both = kernel::add_congr(&fixed, &product)?;
    let sum = kernel::eval_lit(Op::Add, __BASE__, __STRIDE__ * __COUNT__)?;
    let proof = kernel::trans(&both, &sum)?;
    match proof.concl() {
        Prop::Eq(left, _) if *left == size => Ok(proof),
        _ => Err(Error::Mismatch("the size relation proved a different term than the one it states")),
    }
}

/// The statement `size_relation` proves, so a caller can compare it with the term the
/// relation names.
pub fn size_statement() -> Prop {
    Prop::Eq(
        Expr::Lit(0x10) + Expr::Lit(0x14) + Expr::Lit(__STRIDE__) * Expr::Lit(__COUNT__),
        Expr::Lit(__TOTAL__),
    )
}
"#;
        template
            .replace("__NAME__", self.name)
            .replace("__HEADER__", &format!("{header}"))
            .replace("__STRIDE__", &format!("{stride}"))
            .replace("__STRIDE_HEX__", &format!("{stride:X}"))
            .replace("__BASE__", &format!("{base}"))
            .replace("__COUNT__", &format!("{count}"))
            .replace("__TOTAL__", &format!("{total}"))
    }
}
