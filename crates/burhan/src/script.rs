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
//!   `.` is parsed by the module grammar unchanged.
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

use std::fmt;

use crate::kernel::{Prop, Thm};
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
    let mut rest = text.trim();
    let mut binders: Vec<String> = Vec::new();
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
        let Some(after) = after.strip_prefix('.') else {
            return Err(ScriptError::Goal(format!(
                "the binder `{name}` is not closed: write `forall {name}. <term>`"
            )));
        };
        binders.push(name);
        rest = after.trim_start();
    }
    if rest.is_empty() {
        return Err(ScriptError::Goal("the goal has no term".to_string()));
    }
    let term = source::parse_term_text(rest)
        .map_err(|diagnostic| ScriptError::Goal(diagnostic.message))?;
    let mut prop = crate::elaborate::prop(&term).map_err(ScriptError::Goal)?;
    for name in binders.into_iter().rev() {
        prop = Prop::All(name, Box::new(prop));
    }
    Ok(prop)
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
    let steps = source::parse_steps(&body).map_err(|diagnostic| {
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
    let steps = source::parse_steps(&body).map_err(|diagnostic| {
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

    /// A step that does not apply ends the script, and the error names the step.
    #[test]
    fn a_step_that_does_not_apply_fails_the_script() {
        let text = "script 1\ngoal: forall a. forall b. a + b <= a + b (witness 0)\nsteps:\n  intros\n  rfl\n";
        let error = run_text(text).expect_err("`rfl` does not prove an order");
        let message = error.to_string();
        assert!(message.contains("step 2"), "{message}");
        assert!(message.contains("does not apply"), "{message}");
    }

    /// A script that stops before the goal is closed fails, and says how far it got.
    #[test]
    fn a_script_with_a_missing_step_fails() {
        let text = "script 1\ngoal: forall a. a + 0 = a\nsteps:\n  intros\n";
        let error = run_text(text).expect_err("one `intros` does not close the goal");
        assert_eq!(error, ScriptError::Open { steps: 1 });
        assert!(error.to_string().contains("still open"), "{error}");
    }

    /// `false_elim` closes a goal from a hypothesis that is `False`, and it is the
    /// first of the rules the checker applies that the language had no word for.
    #[test]
    fn false_elim_closes_the_goal_from_a_false_hypothesis() {
        let text = "script 1\ngoal: forall a. False -> (a = a)\nsteps:\n  intros\n  false_elim\n";
        let script = parse_text(text).expect("the script parses");
        assert_eq!(script.steps.len(), 2, "`intros` then `false_elim`");
        let theorem = crate::kernel::run_script(&crate::kernel::Env::nat(), text)
            .expect("`False` among the hypotheses closes any goal");
        assert!(
            theorem.hyps().is_empty(),
            "the `False` is discharged by the rule: {:?}",
            theorem.hyps()
        );
        assert!(theorem.steps() > 0, "the rule counted its applications");
    }

    /// And it refuses when there is no `False` to close from, naming the step.
    #[test]
    fn false_elim_without_a_false_hypothesis_is_refused() {
        let text = "script 1\ngoal: forall a. a = a\nsteps:\n  intros\n  false_elim\n";
        let error = crate::kernel::run_script(&crate::kernel::Env::nat(), text)
            .expect_err("nothing here is `False`");
        assert!(error.contains("step 2"), "{error}");
        assert!(error.contains("no hypothesis is `false`"), "{error}");
    }

    /// `imp_elim` closes a goal from a hypothesis that is an arrow into the goal and
    /// a hypothesis that states the arrow's premise. The second of the seven rules
    /// the checker applies that the language had no word for, and linear like the
    /// first: it closes rather than opening a second goal.
    #[test]
    fn imp_elim_closes_the_goal_from_an_arrow_and_its_premise() {
        let text = "script 1\ngoal: forall a. (a = a) -> ((a = a) -> (a = a)) -> (a = a)\n\
                    steps:\n  intros\n  imp_elim\n";
        let script = parse_text(text).expect("the script parses");
        assert_eq!(script.steps.len(), 2, "`intros` then `imp_elim`");
        let theorem = crate::kernel::run_script(&crate::kernel::Env::nat(), text)
            .expect("the arrow and its premise are both among the hypotheses");
        assert!(
            theorem.hyps().is_empty(),
            "both hypotheses are discharged by the steps above: {:?}",
            theorem.hyps()
        );
        assert_eq!(theorem.steps(), 6);
    }

    /// And the two ways it refuses, each naming the step and the part that is
    /// missing: an arrow into the goal that is not there is a different script from
    /// an arrow whose premise nobody states.
    #[test]
    fn imp_elim_without_an_arrow_or_its_premise_is_refused() {
        let no_arrow =
            "script 1\ngoal: forall a. (a = a) -> (a = a)\nsteps:\n  intros\n  imp_elim\n";
        let error = crate::kernel::run_script(&crate::kernel::Env::nat(), no_arrow)
            .expect_err("nothing here is an arrow into the goal");
        assert!(error.contains("step 2"), "{error}");
        assert!(
            error.contains("no hypothesis is an arrow into the goal"),
            "{error}"
        );
        let no_premise = "script 1\ngoal: forall a. ((a = a) -> (a = a)) -> (a = a)\n\
                          steps:\n  intros\n  imp_elim\n";
        let error = crate::kernel::run_script(&crate::kernel::Env::nat(), no_premise)
            .expect_err("the arrow's premise is not among the hypotheses");
        assert!(error.contains("step 2"), "{error}");
        assert!(
            error.contains("no hypothesis states the arrow's premise"),
            "{error}"
        );
    }

    /// `and_intro` is the first word that needs a second goal: the left conjunct
    /// becomes the goal, the right one waits on the interpreter's stack, and both
    /// branches close before the conjunction is built.
    #[test]
    fn and_intro_splits_the_goal_and_both_branches_close() {
        let text = "script 1\ngoal: forall a. (a = a) /\\ (a = a)\nsteps:\n  intros\n  and_intro\n  rfl\n  rfl\n";
        let script = parse_text(text).expect("the script parses");
        assert_eq!(script.steps.len(), 4, "`intros`, `and_intro`, `rfl`, `rfl`");
        let theorem = crate::kernel::run_script(&crate::kernel::Env::nat(), text)
            .expect("both conjuncts are the same equation, and `rfl` closes each");
        assert!(theorem.hyps().is_empty());
        assert_eq!(theorem.steps(), 4);
        assert!(
            theorem.rule_uses().iter().any(|(name, _)| *name == "and_intro"),
            "the conjunction was built by the rule: {:?}",
            theorem.rule_uses()
        );
    }

    /// And it refuses a goal that is not a conjunction, naming the step and the goal
    /// it saw rather than the word it wanted.
    #[test]
    fn and_intro_on_a_goal_that_is_not_a_conjunction_is_refused() {
        let text = "script 1\ngoal: forall a. a = a\nsteps:\n  intros\n  and_intro\n";
        let error = crate::kernel::run_script(&crate::kernel::Env::nat(), text)
            .expect_err("`a = a` is not a conjunction");
        assert!(error.contains("step 2"), "{error}");
        assert!(error.contains("the goal is not a conjunction"), "{error}");
    }

    /// `or_elim` proves the goal once from each side of a disjunction hypothesis,
    /// and both branches close.
    #[test]
    fn or_elim_closes_the_goal_from_both_branches() {
        let text = "script 1\ngoal: forall a. ((a = a) \\/ (a = a)) -> (a = a)\nsteps:\n  intros\n  or_elim\n  assumption\n  assumption\n";
        let theorem = crate::kernel::run_script(&crate::kernel::Env::nat(), text)
            .expect("each branch assumes the side it is proving from");
        assert!(theorem.hyps().is_empty());
        assert!(
            theorem.rule_uses().iter().any(|(name, _)| *name == "or_elim"),
            "{:?}",
            theorem.rule_uses()
        );
    }

    /// And a branch sees its own side and nothing else: the right branch here would
    /// close if the left branch's assumption had leaked into it, and it is refused by
    /// name instead. A hypothesis leak is invisible in a closing proof and obvious in
    /// this refusal, which is why the refusal is the test.
    #[test]
    fn or_elim_does_not_leak_one_branch_hypothesis_into_the_other() {
        let text = "script 1\ngoal: forall a. ((a = a) \\/ (S(a) = S(a))) -> (a = a)\nsteps:\n  intros\n  or_elim\n  assumption\n  assumption\n";
        let error = crate::kernel::run_script(&crate::kernel::Env::nat(), text)
            .expect_err("the right branch assumes `S(a) = S(a)` and the goal is `a = a`");
        assert!(error.contains("step 4"), "{error}");
        assert!(error.contains("no hypothesis states the goal"), "{error}");
    }

    /// `induction` closes a universal goal by strong induction, and the census says
    /// the rule that closed it: a row that closed some other way would pass a weaker
    /// test than this one.
    #[test]
    fn induction_closes_a_universal_goal_by_strong_induction() {
        let text = "script 1\ngoal: forall n. n = n\nsteps:\n  induction\n  rfl\n";
        let theorem = crate::kernel::run_script(&crate::kernel::Env::nat(), text)
            .expect("`n = n` at every smaller number is carried and `rfl` closes the goal");
        assert!(theorem.hyps().is_empty());
        assert!(
            theorem
                .rule_uses()
                .iter()
                .any(|(name, _)| *name == "nat_strong_ind"),
            "the goal was closed by the induction rule: {:?}",
            theorem.rule_uses()
        );
    }

    /// And it refuses a goal that has no variable to induct on.
    #[test]
    fn induction_on_a_goal_that_is_not_a_universal_is_refused() {
        let text = "script 1\ngoal: a = a\nsteps:\n  induction\n";
        let error = crate::kernel::run_script(&crate::kernel::Env::nat(), text)
            .expect_err("`a = a` has no binder");
        assert!(error.contains("step 1"), "{error}");
        assert!(error.contains("the goal is not a universal"), "{error}");
    }

    /// A step nobody has is a parse error naming the word, not a step ignored.
    #[test]
    fn a_step_that_does_not_exist_is_refused() {
        let text = "script 1\ngoal: forall a. a + 0 = a\nsteps:\n  intros\n  transpose\n";
        let error = run_text(text).expect_err("`transpose` is not a tactic");
        let message = error.to_string();
        assert!(message.contains("line 5"), "{message}");
        assert!(message.contains("unknown tactic `transpose`"), "{message}");
    }

    /// The JSON form refuses a field the format does not have.
    #[test]
    fn a_json_field_nobody_reads_is_refused() {
        let json = r#"{"goal": "forall a. a + 0 = a", "steps": [{"t": "intros"}], "sorry": "later"}"#;
        let error = parse_json(json).expect_err("`sorry` is not a field of this format");
        assert!(error.to_string().contains("no field `sorry`"), "{error}");
    }
}
