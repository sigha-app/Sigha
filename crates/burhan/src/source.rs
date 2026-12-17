//! Phase A source syntax: public AST, parser, source spans, and diagnostics.
//!
//! This module deliberately does not elaborate terms or construct theorems.
//! It accepts the surface grammar and returns syntax only.

use std::fmt;

pub const FORMAT_VERSION: u16 = 1;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Span {
    pub start: usize,
    pub end: usize,
    pub line: usize,
    pub column: usize,
}

impl Span {
    fn point(start: usize, line: usize, column: usize) -> Span {
        Span { start, end: start, line, column }
    }

    fn to(self, end: usize) -> Span {
        Span { start: self.start, end, line: self.line, column: self.column }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diagnostic {
    pub span: Span,
    pub message: String,
}

impl fmt::Display for Diagnostic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}: {}", self.span.line, self.span.column, self.message)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Module {
    pub version: u16,
    pub declarations: Vec<Declaration>,
}

impl Module {
    /// Serialize the syntax tree to its canonical versioned source form.
    ///
    /// This preserves source syntax, not source locations or proof validity.
    pub fn encode(&self) -> Result<String, Diagnostic> {
        if self.version != FORMAT_VERSION {
            return Err(Diagnostic {
                span: Span::point(0, 1, 1),
                message: format!(
                    "cannot encode source version {}; this build writes version {}",
                    self.version, FORMAT_VERSION
                ),
            });
        }
        let mut out = format!("burhan {}\n", self.version);
        for (index, declaration) in self.declarations.iter().enumerate() {
            if index > 0 {
                out.push('\n');
            }
            out.push_str(&encode_declaration(declaration)?);
            out.push('\n');
        }
        Ok(out)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DeclarationKind {
    Theorem,
    Example,
    Definition,
    /// A declared inductive type: constructors and their arguments, no proof.
    Inductive,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Binder {
    pub names: Vec<String>,
    pub type_name: Option<String>,
    pub span: Span,
}

/// One constructor of an `inductive` declaration.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Constructor {
    pub name: String,
    /// The argument types, written as one arrow chain ending in the type itself.
    pub ty: Term,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Declaration {
    pub kind: DeclarationKind,
    pub name: Option<String>,
    pub binders: Vec<Binder>,
    pub type_expr: Option<Term>,
    /// The constructors, for an `inductive` declaration; empty otherwise.
    pub ctors: Vec<Constructor>,
    pub proof: Proof,
    pub span: Span,
}

/// One arm of a `match`: a constructor, the names it binds, and the body.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MatchCase {
    pub ctor: String,
    pub binders: Vec<String>,
    pub body: Term,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Term {
    NatLit(u128),
    Ident(String),
    Add(Box<Term>, Box<Term>),
    Mul(Box<Term>, Box<Term>),
    /// `a ^ b`. A power is a relation in the kernel - `Pow(a, b, c)` is
    /// `a ^ b = c` - so a `Pow` is only meaningful on one side of an `=`, and the
    /// prover refuses it anywhere else.
    Pow(Box<Term>, Box<Term>),
    /// `S(a)`, the successor. The kernel has no function symbol for it, so this
    /// is the only way a source file writes one.
    Succ(Box<Term>),
    Eq(Box<Term>, Box<Term>),
    Arrow(Box<Term>, Box<Term>),
    And(Box<Term>, Box<Term>),
    /// `a <= b (witness k)`: the kernel's `Le(a, b, k)`, which is `a + k = b`
    /// with the witness written down. The witness is not inferred: there is no
    /// rule that assumes an inequality, so a file says which term makes it true.
    Le(Box<Term>, Box<Term>, Box<Term>),
    /// `a - b = c - d`: the kernel's `ZEq(a, b, c, d)`, which is `a + d = c + b`.
    /// The pair is display: the equation between naturals is the whole meaning,
    /// and `z_intro`/`z_elim` are its two directions.
    ZEq(Box<Term>, Box<Term>, Box<Term>, Box<Term>),
    /// `match x with | c(a, b) => ...`: the one case form. It eliminates a value
    /// of a declared inductive type, and the elaborator turns it into a
    /// `data::Fn`, which is where the recursion is checked by construction.
    Match(Box<Term>, Vec<MatchCase>),
    /// `f(a, b)`: a name applied to arguments.
    ///
    /// The parser does not know what a name means. `f` may be a definition the
    /// file wrote, and it may be nothing at all; the elaborator is what tells
    /// them apart, because the meaning of a name is a fact about the file and
    /// not about its syntax.
    App(Box<Term>, Vec<Term>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Proof {
    Term(Term),
    Tactics(Vec<Tactic>),
    /// No proof: an `inductive` declaration states constructors, and the checker
    /// that reads them is the data environment, not a tactic script.
    None,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Tactic {
    Intro(Option<String>),
    Intros,
    Exact(Term),
    Apply(Term),
    Rfl,
    Constructor,
    Left,
    Right,
    Assumption,
    /// `exact_law <name>`: a law from the library, at the arguments the goal
    /// fixes. The name is a law's, not a hypothesis's.
    ExactLaw(String),
    /// `le`: a `Le(a, b, k)` goal becomes the equation `a + k = b`.
    ///
    /// The order's meaning is the equation behind it, and the witness is already
    /// written in the goal: the step states that equation and `le_intro` carries
    /// whatever proves it back. It names the tactic `tactics::Le` and adds
    /// nothing to it.
    Le,
    /// `zeq`: a `ZEq(a, b, c, d)` goal becomes the equation `a + d = c + b`.
    ///
    /// The integer's meaning is the equation behind it, and this is the step that
    /// says so: whatever proves the equation is the proof of the integer claim,
    /// by `z_intro`. Nothing is guessed and no rule is added.
    Zeq,
    /// `eval`: a goal between two closed numeral expressions, computed.
    Eval,
    /// `induction <x>`: the goal is `forall x. p`, the base case at zero is
    /// closed by computation, and the rest of the script proves the step, whose
    /// goal is `p -> p[x := S x]`.
    ///
    /// The step is an implication and not an assumption, because a flat script
    /// has one goal at a time: the hypothesis the induction gives has to arrive
    /// through `intros` like any other, and the rule that consumes it is the same
    /// one that would consume a premise.
    Induction(String),
    /// `simp`: both sides of the goal's equation are put in normal form. This is
    /// the step that lets the rest of the script talk about what computation
    /// made, and it is the one the arithmetic proofs need most.
    Simp,
    /// `rewrite`: the last hypothesis is an equation, and it is used left to
    /// right everywhere in the goal.
    Rewrite,
    /// `identity`: the goal's two sides are one polynomial in the names the
    /// environment declared as a ring, and the step is the kernel's `identity`
    /// rule. No chain, no middle term: the decision is on the difference.
    Identity,
    /// `convert`: the goal is an equation whose two sides have one normal form
    /// under the definitions in the environment. It is the step that reads
    /// computation, and on a kernel whose arithmetic is a definition it is the
    /// step most proofs end with.
    Convert,
    /// `auto`: hand the goal to the prover. The tactic itself proves nothing -
    /// `prove::check_source` reads this marker and searches - so a proof script
    /// that names it is a request, not a step.
    Auto,
}

#[derive(Clone, Copy, Debug)]
struct Cursor<'a> {
    text: &'a str,
    pos: usize,
    line: usize,
    column: usize,
}

impl<'a> Cursor<'a> {
    fn new(text: &'a str) -> Cursor<'a> {
        Cursor { text, pos: 0, line: 1, column: 1 }
    }

    fn peek(&self) -> Option<char> {
        self.text[self.pos..].chars().next()
    }

    fn start(&self) -> Span {
        Span::point(self.pos, self.line, self.column)
    }

    fn advance(&mut self) {
        if let Some(c) = self.peek() {
            self.pos += c.len_utf8();
            if c == '\n' {
                self.line += 1;
                self.column = 1;
            } else {
                self.column += 1;
            }
        }
    }

    fn skip_space(&mut self) {
        while let Some(c) = self.peek() {
            if c.is_whitespace() {
                self.advance();
            } else {
                break;
            }
        }
    }

    fn ident(&mut self) -> Result<(String, Span), Diagnostic> {
        self.skip_space();
        let start = self.start();
        let first = match self.peek() {
            Some(c) if c.is_alphabetic() || c == '_' => c,
            Some(_) => return Err(self.error("expected an identifier")),
            None => return Err(self.error("expected an identifier, found end of input")),
        };
        self.advance();
        while let Some(c) = self.peek() {
            if c.is_alphanumeric() || c == '_' || c == '\'' {
                self.advance();
            } else {
                break;
            }
        }
        let value = &self.text[start.start..self.pos];
        let _ = first;
        Ok((value.to_string(), start.to(self.pos)))
    }

    fn keyword(&mut self, word: &str) -> bool {
        self.skip_space();
        if self.text[self.pos..].starts_with(word) {
            let after = self.pos + word.len();
            let next = self.text[after..].chars().next();
            if next.is_none_or(|c| !c.is_alphanumeric() && c != '_') {
                let mut copy = *self;
                for _ in 0..word.chars().count() {
                    copy.advance();
                }
                *self = copy;
                return true;
            }
        }
        false
    }

    fn error(&self, message: impl Into<String>) -> Diagnostic {
        let text = message.into();
        Diagnostic { span: self.start(), message: text }
    }
}

pub fn parse(text: &str) -> Result<Module, Diagnostic> {
    let mut c = Cursor::new(text);
    c.skip_space();
    let header_start = c.start();
    let header_end = text[c.pos..].find('\n').map_or(text.len(), |offset| c.pos + offset);
    let header = text[c.pos..header_end].trim();
    let mut fields = header.split_whitespace();
    if fields.next() != Some("burhan") {
        return Err(Diagnostic {
            span: header_start.to(header_end),
            message: "expected version header `burhan 1`".into(),
        });
    }
    let version = fields
        .next()
        .and_then(|value| value.parse::<u16>().ok())
        .ok_or_else(|| Diagnostic {
            span: header_start.to(header_end),
            message: "source header needs a numeric format version".into(),
        })?;
    if fields.next().is_some() {
        return Err(Diagnostic {
            span: header_start.to(header_end),
            message: "unexpected content after source format version".into(),
        });
    }
    if version != FORMAT_VERSION {
        return Err(Diagnostic {
            span: header_start.to(header_end),
            message: format!(
                "unsupported source format version {}; this build supports {}",
                version, FORMAT_VERSION
            ),
        });
    }
    while c.pos < header_end {
        c.advance();
    }
    if c.peek() == Some('\n') {
        c.advance();
    }
    let mut declarations = Vec::new();
    while c.peek().is_some() {
        c.skip_space();
        if c.peek().is_none() {
            break;
        }
        declarations.push(parse_declaration(&mut c)?);
        c.skip_space();
    }
    Ok(Module { version, declarations })
}

/// Parse one term on its own: a goal with nothing around it.
///
/// A term's grammar is the grammar a declaration's type uses, and this entry
/// reads exactly that, with the requirement that nothing follows it. The one
/// caller is `script`, whose goal line is a term and has no declaration around
/// it - so the grammar is this module's and the reading is the same one a
/// theorem's statement goes through.
pub fn parse_term_text(text: &str) -> Result<Term, Diagnostic> {
    let mut c = Cursor::new(text);
    let term = parse_term(&mut c)?;
    c.skip_space();
    if c.peek().is_some() {
        return Err(c.error("unexpected content after the term"));
    }
    Ok(term)
}

/// Parse a block of steps: one tactic per line, the way `:= by` writes them.
///
/// The grammar is `parse_tactics` and nothing here adds to it, so a script's
/// steps and a module's steps are one list read by one reader: a word that is
/// not a tactic of this build is refused here, in the same words.
pub fn parse_steps(text: &str) -> Result<Vec<Tactic>, Diagnostic> {
    let mut c = Cursor::new(text);
    parse_tactics(&mut c)
}

fn encode_declaration(declaration: &Declaration) -> Result<String, Diagnostic> {
    let mut out = match (&declaration.kind, declaration.name.as_deref()) {
        (DeclarationKind::Theorem, Some(name)) => format!("theorem {name}"),
        (DeclarationKind::Example, None) => "example".to_string(),
        (DeclarationKind::Definition, Some(name)) => format!("def {name}"),
        (DeclarationKind::Inductive, Some(name)) => format!("inductive {name}"),
        (DeclarationKind::Example, Some(_)) => {
            return Err(Diagnostic {
                span: declaration.span,
                message: "an example cannot introduce a declaration name".into(),
            })
        }
        (_, None) => {
            return Err(Diagnostic {
                span: declaration.span,
                message: "a theorem, definition or inductive needs a declaration name".into(),
            })
        }
    };
    for binder in &declaration.binders {
        if binder.names.is_empty() {
            return Err(Diagnostic {
                span: binder.span,
                message: "a binder needs at least one name".into(),
            });
        }
        out.push_str(" (");
        out.push_str(&binder.names.join(" "));
        if let Some(type_name) = &binder.type_name {
            out.push_str(" : ");
            out.push_str(type_name);
        }
        out.push(')');
    }
    if let Some(type_expr) = &declaration.type_expr {
        out.push_str(" : ");
        out.push_str(&encode_term(type_expr));
    } else if declaration.kind != DeclarationKind::Definition {
        return Err(Diagnostic {
            span: declaration.span,
            message: "theorem and example declarations need a result type".into(),
        });
    }
    if declaration.kind == DeclarationKind::Inductive {
        out.push_str(" where");
        for ctor in &declaration.ctors {
            out.push_str(&format!("\n  | {} : {}", ctor.name, encode_term(&ctor.ty)));
        }
        return Ok(out);
    }
    out.push_str(" := ");
    match &declaration.proof {
        Proof::None => {
            return Err(Diagnostic {
                span: declaration.span,
                message: "only an inductive declaration has no proof".into(),
            })
        }
        Proof::Term(term) => out.push_str(&encode_term(term)),
        Proof::Tactics(tactics) => {
            if tactics.is_empty() {
                return Err(Diagnostic {
                    span: declaration.span,
                    message: "a tactic proof cannot be empty".into(),
                });
            }
            out.push_str("by\n");
            for tactic in tactics {
                out.push_str("  ");
                out.push_str(&encode_tactic(tactic));
                out.push('\n');
            }
            out.pop();
        }
    }
    Ok(out)
}

fn encode_term(term: &Term) -> String {
    match term {
        Term::NatLit(value) => value.to_string(),
        Term::Ident(name) => name.clone(),
        Term::Add(left, right) => format!("({} + {})", encode_term(left), encode_term(right)),
        Term::Mul(left, right) => format!("({} * {})", encode_term(left), encode_term(right)),
        Term::Pow(left, right) => format!("({} ^ {})", encode_term(left), encode_term(right)),
        Term::Succ(inner) => format!("S({})", encode_term(inner)),
        Term::Eq(left, right) => format!("({} = {})", encode_term(left), encode_term(right)),
        Term::Arrow(left, right) => format!("({} -> {})", encode_term(left), encode_term(right)),
        Term::And(left, right) => format!("({} /\\ {})", encode_term(left), encode_term(right)),
        Term::App(head, args) => format!(
            "{}({})",
            encode_term(head),
            args.iter().map(encode_term).collect::<Vec<_>>().join(", ")
        ),
        Term::Le(left, right, witness) => format!(
            "({} <= {} (witness {}))",
            encode_term(left),
            encode_term(right),
            encode_term(witness)
        ),
        Term::ZEq(a, b, c, d) => format!(
            "({} - {} = {} - {})",
            encode_term(a),
            encode_term(b),
            encode_term(c),
            encode_term(d)
        ),
        Term::Match(scrutinee, cases) => {
            let mut out = format!("match {} with", encode_term(scrutinee));
            for case in cases {
                out.push_str(&format!("\n  | {}", case.ctor));
                if !case.binders.is_empty() {
                    out.push_str(&format!("({})", case.binders.join(", ")));
                }
                out.push_str(&format!(" => {}", encode_term(&case.body)));
            }
            out
        }
    }
}

fn encode_tactic(tactic: &Tactic) -> String {
    match tactic {
        Tactic::Intro(Some(name)) => format!("intro {name}"),
        Tactic::Intro(None) => "intro".into(),
        Tactic::Intros => "intros".into(),
        Tactic::Exact(term) => format!("exact {}", encode_term(term)),
        Tactic::Apply(term) => format!("apply {}", encode_term(term)),
        Tactic::Rfl => "rfl".into(),
        Tactic::Convert => "convert".into(),
        Tactic::Induction(name) => format!("induction {name}"),
        Tactic::Simp => "simp".into(),
        Tactic::Identity => "identity".into(),
        Tactic::Rewrite => "rewrite".into(),
        Tactic::Constructor => "constructor".into(),
        Tactic::Left => "left".into(),
        Tactic::Right => "right".into(),
        Tactic::Assumption => "assumption".into(),
        Tactic::ExactLaw(name) => format!("exact_law {name}"),
        Tactic::Le => "le".into(),
        Tactic::Zeq => "zeq".into(),
        Tactic::Eval => "eval".into(),
        Tactic::Auto => "auto".into(),
    }
}

fn parse_declaration(c: &mut Cursor<'_>) -> Result<Declaration, Diagnostic> {
    let start = c.start();
    c.skip_space();
    let kind = if c.keyword("theorem") {
        DeclarationKind::Theorem
    } else if c.keyword("example") {
        DeclarationKind::Example
    } else if c.keyword("def") {
        DeclarationKind::Definition
    } else if c.keyword("inductive") {
        DeclarationKind::Inductive
    } else {
        return Err(c.error("expected `theorem`, `example`, `inductive`, or `def`"));
    };

    let name = if kind == DeclarationKind::Example {
        None
    } else {
        Some(c.ident()?.0)
    };

    let mut binders = Vec::new();
    c.skip_space();
    while c.peek() == Some('(') {
        binders.push(parse_binder(c)?);
        c.skip_space();
    }

    c.skip_space();
    let type_expr = if c.keyword(":") {
        Some(parse_term(c)?)
    } else if kind == DeclarationKind::Definition {
        None
    } else {
        return Err(c.error("theorem declarations need a result type after `:`"));
    };

    c.skip_space();
    if kind == DeclarationKind::Inductive {
        let mut ctors = Vec::new();
        if c.keyword("where") {
            ctors = parse_constructors(c)?;
        }
        let end = c.pos;
        return Ok(Declaration {
            kind,
            name,
            binders,
            type_expr,
            ctors,
            proof: Proof::None,
            span: start.to(end),
        });
    }
    if kind == DeclarationKind::Definition {
        if !c.keyword(":=") {
            return Err(c.error("expected `:=` in definition"));
        }
    } else if !c.keyword(":=") {
        return Err(c.error("expected `:=` in declaration"));
    }

    c.skip_space();
    let proof = if c.keyword("by") {
        c.skip_space();
        let tactics = parse_tactics(c)?;
        if tactics.is_empty() {
            return Err(c.error("a tactic proof needs at least one tactic"));
        }
        Proof::Tactics(tactics)
    } else {
        Proof::Term(parse_term(c)?)
    };

    let end = c.pos;
    Ok(Declaration { kind, name, binders, type_expr, ctors: Vec::new(), proof, span: start.to(end) })
}

/// The constructors of an `inductive` declaration: `| name : type`, repeated.
///
/// No `|` at all is an empty type, which is a type with no values and an
/// elimination principle with no cases; it is written, not refused.
fn parse_constructors(c: &mut Cursor<'_>) -> Result<Vec<Constructor>, Diagnostic> {
    let mut out = Vec::new();
    loop {
        c.skip_space();
        if c.peek() != Some('|') {
            break;
        }
        let start = c.start();
        c.advance();
        c.skip_space();
        let (name, _) = c.ident()?;
        c.skip_space();
        if !c.keyword(":") {
            return Err(c.error("a constructor needs `:` and the types of its arguments"));
        }
        let ty = parse_term(c)?;
        out.push(Constructor { name, ty, span: start.to(c.pos) });
    }
    Ok(out)
}

fn parse_binder(c: &mut Cursor<'_>) -> Result<Binder, Diagnostic> {
    c.skip_space();
    let start = c.start();
    if c.peek() != Some('(') {
        return Err(c.error("expected binder"));
    }
    c.advance();
    c.skip_space();
    let mut names = Vec::new();
    while let Some(ch) = c.peek() {
        if ch == ':' || ch == ')' {
            break;
        }
        names.push(c.ident()?.0);
        c.skip_space();
    }
    let type_name = if c.peek() == Some(':') {
        c.advance();
        c.skip_space();
        let (name, _) = c.ident()?;
        Some(name)
    } else {
        None
    };
    c.skip_space();
    if c.peek() != Some(')') {
        return Err(c.error("missing `)` after binder"));
    }
    c.advance();
    Ok(Binder { names, type_name, span: start.to(c.pos) })
}

fn parse_term(c: &mut Cursor<'_>) -> Result<Term, Diagnostic> {
    c.skip_space();
    parse_arrow(c)
}

fn parse_arrow(c: &mut Cursor<'_>) -> Result<Term, Diagnostic> {
    let left = parse_and(c)?;
    c.skip_space();
    if c.peek() == Some('-') && c.text[c.pos..].starts_with("->") {
        c.advance();
        c.advance();
        let right = parse_arrow(c)?;
        return Ok(Term::Arrow(Box::new(left), Box::new(right)));
    }
    Ok(left)
}

fn parse_and(c: &mut Cursor<'_>) -> Result<Term, Diagnostic> {
    let left = parse_eq(c)?;
    c.skip_space();
    if c.text[c.pos..].starts_with("/\\") {
        c.advance();
        c.advance();
        let right = parse_and(c)?;
        return Ok(Term::And(Box::new(left), Box::new(right)));
    }
    Ok(left)
}

fn parse_eq(c: &mut Cursor<'_>) -> Result<Term, Diagnostic> {
    let left = parse_sum(c)?;
    c.skip_space();
    if c.peek() == Some('=') {
        c.advance();
        let right = parse_sum(c)?;
        return Ok(Term::Eq(Box::new(left), Box::new(right)));
    }
    // `a - b = c - d` is one relation, not two subtractions: the grammar has no
    // subtraction, and this is the only place a `-` is written. A lone `-` that
    // is not followed by `>` starts it.
    if c.peek() == Some('-') && !c.text[c.pos..].starts_with("->") {
        c.advance();
        let second = parse_sum(c)?;
        c.skip_space();
        if c.peek() != Some('=') {
            return Err(c.error(
                "a difference is one side of an integer equality: write `a - b = c - d`",
            ));
        }
        c.advance();
        let third = parse_sum(c)?;
        c.skip_space();
        if c.peek() != Some('-') {
            return Err(c.error(
                "an integer equality needs two differences: write `a - b = c - d`",
            ));
        }
        c.advance();
        let fourth = parse_sum(c)?;
        return Ok(Term::ZEq(
            Box::new(left),
            Box::new(second),
            Box::new(third),
            Box::new(fourth),
        ));
    }
    if c.text[c.pos..].starts_with("<=") {
        c.advance();
        c.advance();
        let right = parse_sum(c)?;
        c.skip_space();
        if c.peek() != Some('(') {
            return Err(c.error(
                "an inequality needs its witness: write `a <= b (witness k)`, \
                 because the kernel's `a <= b` is the equation `a + k = b`",
            ));
        }
        c.advance();
        if !c.keyword("witness") {
            return Err(c.error("expected `witness` and the term that makes the inequality true"));
        }
        let witness = parse_term(c)?;
        c.skip_space();
        if c.peek() != Some(')') {
            return Err(c.error("missing `)` after the witness"));
        }
        c.advance();
        return Ok(Term::Le(Box::new(left), Box::new(right), Box::new(witness)));
    }
    Ok(left)
}

fn parse_sum(c: &mut Cursor<'_>) -> Result<Term, Diagnostic> {
    let mut left = parse_product(c)?;
    loop {
        c.skip_space();
        if c.peek() == Some('+') {
            c.advance();
            left = Term::Add(Box::new(left), Box::new(parse_product(c)?));
        } else {
            break;
        }
    }
    Ok(left)
}

fn parse_product(c: &mut Cursor<'_>) -> Result<Term, Diagnostic> {
    let mut left = parse_power(c)?;
    loop {
        c.skip_space();
        if c.peek() == Some('*') {
            c.advance();
            left = Term::Mul(Box::new(left), Box::new(parse_power(c)?));
        } else {
            break;
        }
    }
    Ok(left)
}

/// `a ^ b`, right associative, tighter than `*`.
fn parse_power(c: &mut Cursor<'_>) -> Result<Term, Diagnostic> {
    let base = parse_atom(c)?;
    c.skip_space();
    if c.peek() == Some('^') {
        c.advance();
        let exponent = parse_power(c)?;
        return Ok(Term::Pow(Box::new(base), Box::new(exponent)));
    }
    Ok(base)
}

fn parse_atom(c: &mut Cursor<'_>) -> Result<Term, Diagnostic> {
    c.skip_space();
    if c.keyword("match") {
        return parse_match(c);
    }
    match c.peek() {
        Some('(') => {
            c.advance();
            let term = parse_term(c)?;
            c.skip_space();
            if c.peek() != Some(')') {
                return Err(c.error("missing `)`"));
            }
            c.advance();
            Ok(term)
        }
        Some(ch) if ch.is_ascii_digit() => {
            let start = c.pos;
            while let Some(ch) = c.peek() {
                if !ch.is_ascii_digit() { break }
                c.advance();
            }
            let text = &c.text[start..c.pos];
            let value = text.parse::<u128>()
                .map_err(|_| c.error("numeral is larger than u128"))?;
            Ok(Term::NatLit(value))
        }
        Some(_) => {
            let (name, _) = c.ident()?;
            // `S(...)` is the successor; any other name is a variable.
            if name == "S" && c.peek() == Some('(') {
                c.advance();
                let inner = parse_term(c)?;
                c.skip_space();
                if c.peek() != Some(')') {
                    return Err(c.error("missing `)` after `S(`"));
                }
                c.advance();
                return Ok(Term::Succ(Box::new(inner)));
            }
            // `f(a, b)`: the same application syntax a definition file writes,
            // so a body in a source file and a row in `defs` read the same.
            if c.peek() == Some('(') {
                c.advance();
                let mut args = Vec::new();
                c.skip_space();
                if c.peek() == Some(')') {
                    c.advance();
                    return Ok(Term::App(Box::new(Term::Ident(name)), args));
                }
                loop {
                    args.push(parse_term(c)?);
                    c.skip_space();
                    match c.peek() {
                        Some(',') => c.advance(),
                        Some(')') => {
                            c.advance();
                            break;
                        }
                        _ => {
                            return Err(c.error(format!(
                                "expected `,` or `)` in the arguments of `{name}`"
                            )))
                        }
                    }
                }
                return Ok(Term::App(Box::new(Term::Ident(name)), args));
            }
            Ok(Term::Ident(name))
        }
        None => Err(c.error("expected a term")),
    }
}

/// `match x with | c(a, b) => body | d => body`.
///
/// The subject is a term, every case names a constructor and the names it binds,
/// and the arms run until there is no `|`. Nothing here knows which constructors
/// exist: that is the environment's question, and `data::Env::define` is what
/// asks it.
fn parse_match(c: &mut Cursor<'_>) -> Result<Term, Diagnostic> {
    let scrutinee = parse_sum(c)?;
    if !c.keyword("with") {
        return Err(c.error("expected `with` after the subject of a `match`"));
    }
    let mut cases = Vec::new();
    loop {
        c.skip_space();
        if c.peek() != Some('|') {
            break;
        }
        let start = c.start();
        c.advance();
        let (ctor, _) = c.ident()?;
        let mut binders = Vec::new();
        c.skip_space();
        if c.peek() == Some('(') {
            c.advance();
            loop {
                c.skip_space();
                if c.peek() == Some(')') {
                    c.advance();
                    break;
                }
                binders.push(c.ident()?.0);
                c.skip_space();
                if c.peek() == Some(',') {
                    c.advance();
                }
            }
        }
        if !c.keyword("=>") {
            return Err(c.error("expected `=>` after the constructor of a case"));
        }
        let body = parse_term(c)?;
        cases.push(MatchCase { ctor, binders, body, span: start.to(c.pos) });
    }
    if cases.is_empty() {
        return Err(c.error("a `match` needs at least one case"));
    }
    Ok(Term::Match(Box::new(scrutinee), cases))
}

fn parse_tactics(c: &mut Cursor<'_>) -> Result<Vec<Tactic>, Diagnostic> {
    let mut tactics = Vec::new();
    c.skip_space();
    while c.peek().is_some() {
        if c.peek() == Some(')') {
            break;
        }
        if c.column == 1
            && (c.text[c.pos..].starts_with("theorem ")
                || c.text[c.pos..].starts_with("example ")
                || c.text[c.pos..].starts_with("def ")) {
            break;
        }
        let line_start = c.line;
        let (name, _) = c.ident()?;
        match name.as_str() {
            "intro" => {
                c.skip_space();
                let intro = if c.line == line_start && c.peek().is_some() && c.peek() != Some('\n') {
                    if let Some(ch) = c.peek() {
                        if ch != ')' { Some(c.ident()?.0) } else { None }
                    } else { None }
                } else { None };
                tactics.push(Tactic::Intro(intro));
            }
            "intros" => tactics.push(Tactic::Intros),
            "exact" => tactics.push(Tactic::Exact(parse_term(c)?)),
            "apply" => tactics.push(Tactic::Apply(parse_term(c)?)),
            "rfl" => tactics.push(Tactic::Rfl),
            "convert" => tactics.push(Tactic::Convert),
            "simp" => tactics.push(Tactic::Simp),
            "identity" => tactics.push(Tactic::Identity),
            "rewrite" => tactics.push(Tactic::Rewrite),
            "induction" => {
                let (name, _) = c.ident()?;
                tactics.push(Tactic::Induction(name));
            }
            "constructor" => tactics.push(Tactic::Constructor),
            "left" => tactics.push(Tactic::Left),
            "right" => tactics.push(Tactic::Right),
            "assumption" => tactics.push(Tactic::Assumption),
            "exact_law" => {
                let (law, _) = c.ident()?;
                tactics.push(Tactic::ExactLaw(law));
            }
            "le" => tactics.push(Tactic::Le),
            "zeq" => tactics.push(Tactic::Zeq),
            "eval" => tactics.push(Tactic::Eval),
            "auto" => tactics.push(Tactic::Auto),
            other => return Err(c.error(format!("unknown tactic `{other}`"))),
        }
        c.skip_space();
        if c.peek() == Some('\n') {
            c.advance();
        }
    }
    Ok(tactics)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_theorem_ast() {
        let source = "burhan 1\ntheorem add_comm (a b : Nat) : a + b = b + a := by\n  intro h\n  exact h";
        let module = parse(source).expect("source parses");
        assert_eq!(module.version, FORMAT_VERSION);
        assert_eq!(module.declarations.len(), 1);
        let decl = &module.declarations[0];
        assert_eq!(decl.kind, DeclarationKind::Theorem);
        assert_eq!(decl.name.as_deref(), Some("add_comm"));
        assert_eq!(decl.binders.len(), 1);
        assert_eq!(decl.binders[0].names, vec!["a", "b"]);
        assert_eq!(decl.binders[0].type_name.as_deref(), Some("Nat"));
        match &decl.proof {
            Proof::Tactics(tactics) => {
                assert_eq!(tactics, &vec![Tactic::Intro(Some("h".into())), Tactic::Exact(Term::Ident("h".into()))]);
            }
            other => panic!("expected tactics, got {:?}", other),
        }
    }

    #[test]
    fn parses_definition_and_example() {
        let source = "burhan 1\ndef double (n : Nat) : Nat := n + n\n\
example (p q : Prop) : p /\\ q -> q /\\ p := by\n  intro h\n  exact h";
        let module = parse(source).expect("source parses");
        assert_eq!(module.declarations.len(), 2);
        assert_eq!(module.declarations[0].kind, DeclarationKind::Definition);
        assert_eq!(module.declarations[0].name.as_deref(), Some("double"));
        assert_eq!(module.declarations[1].kind, DeclarationKind::Example);
        assert!(module.declarations[1].name.is_none());
    }

    #[test]
    fn reports_missing_declaration_type() {
        let diagnostic = parse("burhan 1\ntheorem bad : Nat :=").expect_err("missing body is rejected");
        assert!(diagnostic.message.contains("result type") || diagnostic.message.contains("term"));
    }

    #[test]
    fn reports_unclosed_binder() {
        let diagnostic = parse("burhan 1\ntheorem bad (x : Nat : x = x := rfl")
            .expect_err("unclosed binder is rejected");
        assert!(diagnostic.message.contains(")"));
        assert_eq!(diagnostic.span.line, 2);
        assert!(diagnostic.span.column > 1);
    }

    #[test]
    fn canonical_source_encoding_is_versioned_and_stable() {
        let module = parse(
            "burhan 1\n\
             theorem identity (p : Prop) : p -> p := by\n\
               intro h\n\
               exact h\n\
             def double (n : Nat) : Nat := n + n",
        )
        .expect("source parses");

        let encoded = module.encode().expect("module encodes");
        assert!(encoded.starts_with("burhan 1\n"));
        let reparsed = parse(&encoded).expect("canonical source parses");
        assert_eq!(reparsed.encode().expect("re-encode"), encoded);
    }

    #[test]
    fn rejects_unsupported_source_versions() {
        let error = parse("burhan 2\n").expect_err("unknown source version refused");
        assert!(error.message.contains("unsupported source format version 2"));
    }

    #[test]
    fn rejects_empty_tactic_proof() {
        let error = parse("burhan 1\ntheorem unfinished : 1 = 1 := by\n")
            .expect_err("empty proof is not a source declaration");
        assert!(error.message.contains("needs at least one tactic"));
    }

    #[test]
    fn parses_an_inductive_declaration_and_encodes_it_back() {
        let text = "burhan 1\ninductive List (A : Type) : Type where\n  | nil : List\n  | cons : A -> List -> List\n";
        let module = parse(text).expect("source parses");
        let decl = &module.declarations[0];
        assert_eq!(decl.kind, DeclarationKind::Inductive);
        assert_eq!(decl.name.as_deref(), Some("List"));
        assert_eq!(decl.binders.len(), 1);
        assert_eq!(decl.binders[0].type_name.as_deref(), Some("Type"));
        assert_eq!(decl.ctors.len(), 2);
        assert_eq!(decl.ctors[0].name, "nil");
        assert_eq!(decl.ctors[1].name, "cons");
        assert_eq!(decl.proof, Proof::None);
        let encoded = module.encode().expect("encodes");
        let again = parse(&encoded).expect("the encoding parses");
        let (first, second) = (&module.declarations[0], &again.declarations[0]);
        assert_eq!(first.kind, second.kind);
        assert_eq!(first.name, second.name);
        assert_eq!(first.binders, second.binders);
        assert_eq!(first.type_expr, second.type_expr);
        let names = |d: &Declaration| -> Vec<(String, Term)> {
            d.ctors.iter().map(|c| (c.name.clone(), c.ty.clone())).collect()
        };
        assert_eq!(names(first), names(second));
        assert_eq!(first.proof, second.proof);
    }

    #[test]
    fn parses_an_inductive_type_with_no_constructors() {
        let module = parse("burhan 1\ninductive Empty : Type where\n").expect("source parses");
        assert_eq!(module.declarations[0].kind, DeclarationKind::Inductive);
        assert!(module.declarations[0].ctors.is_empty());
    }

    #[test]
    fn a_constructor_without_a_type_is_refused() {
        assert!(parse("burhan 1\ninductive Bool : Type where\n  | true\n").is_err());
    }
}
