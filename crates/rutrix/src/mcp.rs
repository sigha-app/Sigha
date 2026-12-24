//! The tool server: JSON-RPC 2.0, one message a line, on stdin and stdout.
//!
//! A client writes one JSON object a line and reads one back. There is no length prefix and no
//! framing beyond the newline, which is what the protocol says and what a pipe can carry.
//!
//! # What it serves
//!
//! `initialize`, `tools/list` and `tools/call`, and `ping`. A message with no `id` is a
//! notification and gets no answer, which is the one rule a reader has to hold on to: answering a
//! notification is a second line the client did not ask for and cannot pair with a request.
//!
//! # The tools
//!
//! `generate` is the model in [`crate::model`]: a prompt, a number of steps and a temperature in,
//! the text out. `read_file` is a path and a byte cap. `fetch_url` is one HTTP GET.
//!
//! # Why curl and not a socket
//!
//! `fetch_url` runs `curl`, and the reason is TLS: `std` has no TLS, so a `TcpStream` reaches
//! `http://` and stops at `https://`, and the two paths would be two parsers with two sets of
//! bugs. One program that speaks both schemes, decodes chunked bodies and follows a redirect is
//! the smaller thing to trust. The cost is a host without `curl`: there the tool refuses and says
//! so, and nothing else in the server depends on it.
//!
//! # What a failure looks like
//!
//! A protocol failure is a JSON-RPC error with a code. A tool failure is a result with
//! `isError: true` and the reason as its text, because the call did happen and the model on the
//! other side needs to read why it did not work. Nothing here panics: a malformed line, a missing
//! argument and a file that is not there are all answers.

use std::io::{BufRead, Write};

use crate::model::{Model, Shape, generate};

/// The protocol version this server answers with.
pub const PROTOCOL: &str = "2024-11-05";

/// The name the server reports.
pub const NAME: &str = "rutrix";

/// The most a `read_file` call will return, whatever it asks for.
pub const READ_CAP: usize = 1024 * 1024;

/// The most a `generate` call will run, whatever it asks for.
pub const STEP_CAP: usize = 512;

/// A JSON value, the five kinds the protocol uses and nothing else.
#[derive(Clone, Debug, PartialEq)]
pub enum Json {
    Null,
    Bool(bool),
    Number(f64),
    String(String),
    Array(Vec<Json>),
    Object(Vec<(String, Json)>),
}

impl Json {
    /// The value under a key, when this is an object.
    pub fn get(&self, key: &str) -> Option<&Json> {
        match self {
            Json::Object(fields) => fields.iter().find(|(name, _)| name == key).map(|(_, value)| value),
            _ => None,
        }
    }

    /// The text of a string, and nothing for any other kind.
    pub fn as_str(&self) -> Option<&str> {
        match self {
            Json::String(text) => Some(text),
            _ => None,
        }
    }

    /// The value of a number, and nothing for any other kind.
    pub fn as_f64(&self) -> Option<f64> {
        match self {
            Json::Number(value) => Some(*value),
            _ => None,
        }
    }

    /// The items of an array, and nothing for any other kind.
    pub fn as_array(&self) -> Option<&[Json]> {
        match self {
            Json::Array(items) => Some(items),
            _ => None,
        }
    }

    /// The fields of an object, and nothing for any other kind.
    pub fn as_object(&self) -> Option<&[(String, Json)]> {
        match self {
            Json::Object(fields) => Some(fields),
            _ => None,
        }
    }
}

/// A string as a JSON string: the quotes, the escapes the format requires, and nothing invented.
pub fn quote(text: &str, out: &mut String) {
    out.push('"');
    for character in text.chars() {
        match character {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            control if (control as u32) < 0x20 => {
                out.push_str(&format!("\\u{:04x}", control as u32));
            }
            other => out.push(other),
        }
    }
    out.push('"');
}

/// One value, written as the protocol's own compact form.
pub fn write(value: &Json, out: &mut String) {
    match value {
        Json::Null => out.push_str("null"),
        Json::Bool(flag) => out.push_str(if *flag { "true" } else { "false" }),
        Json::Number(number) => {
            if number.is_finite() {
                if number.fract() == 0.0 && number.abs() < 1e15 {
                    out.push_str(&format!("{}", *number as i64));
                } else {
                    out.push_str(&format!("{number}"));
                }
            } else {
                out.push_str("null");
            }
        }
        Json::String(text) => quote(text, out),
        Json::Array(items) => {
            out.push('[');
            for (at, item) in items.iter().enumerate() {
                if at > 0 {
                    out.push(',');
                }
                write(item, out);
            }
            out.push(']');
        }
        Json::Object(fields) => {
            out.push('{');
            for (at, (name, item)) in fields.iter().enumerate() {
                if at > 0 {
                    out.push(',');
                }
                quote(name, out);
                out.push(':');
                write(item, out);
            }
            out.push('}');
        }
    }
}

/// A value read back out of a line.
pub fn parse(text: &str) -> Result<Json, String> {
    let bytes = text.as_bytes();
    let mut at = 0usize;
    let value = parse_value(bytes, &mut at)?;
    skip_space(bytes, &mut at);
    if at != bytes.len() {
        return Err(format!("{} bytes left after the value", bytes.len() - at));
    }
    Ok(value)
}

fn skip_space(bytes: &[u8], at: &mut usize) {
    while *at < bytes.len() && matches!(bytes[*at], b' ' | b'\t' | b'\n' | b'\r') {
        *at += 1;
    }
}

fn parse_value(bytes: &[u8], at: &mut usize) -> Result<Json, String> {
    skip_space(bytes, at);
    let Some(lead) = bytes.get(*at).copied() else {
        return Err("the line ended before a value".to_string());
    };
    match lead {
        b'n' => expect(bytes, at, "null").map(|()| Json::Null),
        b't' => expect(bytes, at, "true").map(|()| Json::Bool(true)),
        b'f' => expect(bytes, at, "false").map(|()| Json::Bool(false)),
        b'"' => parse_string(bytes, at).map(Json::String),
        b'[' => parse_array(bytes, at),
        b'{' => parse_object(bytes, at),
        b'-' | b'0'..=b'9' => parse_number(bytes, at),
        other => Err(format!("unexpected byte {}", other as char)),
    }
}

fn expect(bytes: &[u8], at: &mut usize, word: &str) -> Result<(), String> {
    if bytes[*at..].starts_with(word.as_bytes()) {
        *at += word.len();
        Ok(())
    } else {
        Err(format!("expected {word}"))
    }
}

fn parse_string(bytes: &[u8], at: &mut usize) -> Result<String, String> {
    *at += 1;
    let mut out = String::new();
    loop {
        let Some(byte) = bytes.get(*at).copied() else {
            return Err("the string was not closed".to_string());
        };
        *at += 1;
        match byte {
            b'"' => return Ok(out),
            b'\\' => {
                let Some(escape) = bytes.get(*at).copied() else {
                    return Err("the escape was not closed".to_string());
                };
                *at += 1;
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
                        let unit = hex4(bytes, at)?;
                        let character = if (0xd800..0xdc00).contains(&unit) {
                            // a high surrogate: the low one has to follow or the text is broken
                            if bytes.get(*at) != Some(&b'\\') || bytes.get(*at + 1) != Some(&b'u') {
                                return Err("a high surrogate with no low one".to_string());
                            }
                            *at += 2;
                            let low = hex4(bytes, at)?;
                            if !(0xdc00..0xe000).contains(&low) {
                                return Err("a high surrogate with a low one that is not".to_string());
                            }
                            let combined = 0x10000 + ((unit - 0xd800) << 10) + (low - 0xdc00);
                            char::from_u32(combined).ok_or_else(|| "a code point that is not".to_string())?
                        } else {
                            char::from_u32(unit).ok_or_else(|| "a code point that is not".to_string())?
                        };
                        out.push(character);
                    }
                    other => return Err(format!("an escape of {}", other as char)),
                }
            }
            _ => {
                // the byte is part of a UTF-8 sequence: take the whole character
                let start = *at - 1;
                let width = match byte {
                    0x00..=0x7f => 1,
                    0xc0..=0xdf => 2,
                    0xe0..=0xef => 3,
                    _ => 4,
                };
                let end = start + width;
                if end > bytes.len() {
                    return Err("a character that ended with the line".to_string());
                }
                let slice = std::str::from_utf8(&bytes[start..end]).map_err(|error| error.to_string())?;
                out.push_str(slice);
                *at = end;
            }
        }
    }
}

fn hex4(bytes: &[u8], at: &mut usize) -> Result<u32, String> {
    if *at + 4 > bytes.len() {
        return Err("a \\u escape shorter than four digits".to_string());
    }
    let slice = std::str::from_utf8(&bytes[*at..*at + 4]).map_err(|error| error.to_string())?;
    let value = u32::from_str_radix(slice, 16).map_err(|_| format!("{slice} is not four hex digits"))?;
    *at += 4;
    Ok(value)
}

fn parse_number(bytes: &[u8], at: &mut usize) -> Result<Json, String> {
    let start = *at;
    if bytes[*at] == b'-' {
        *at += 1;
    }
    while *at < bytes.len() && matches!(bytes[*at], b'0'..=b'9' | b'.' | b'e' | b'E' | b'+' | b'-') {
        *at += 1;
    }
    let slice = std::str::from_utf8(&bytes[start..*at]).map_err(|error| error.to_string())?;
    slice.parse::<f64>().map(Json::Number).map_err(|_| format!("{slice} is not a number"))
}

fn parse_array(bytes: &[u8], at: &mut usize) -> Result<Json, String> {
    *at += 1;
    let mut items = Vec::new();
    skip_space(bytes, at);
    if bytes.get(*at) == Some(&b']') {
        *at += 1;
        return Ok(Json::Array(items));
    }
    loop {
        items.push(parse_value(bytes, at)?);
        skip_space(bytes, at);
        match bytes.get(*at) {
            Some(b',') => *at += 1,
            Some(b']') => {
                *at += 1;
                return Ok(Json::Array(items));
            }
            _ => return Err("an array that was not closed".to_string()),
        }
    }
}

fn parse_object(bytes: &[u8], at: &mut usize) -> Result<Json, String> {
    *at += 1;
    let mut fields = Vec::new();
    skip_space(bytes, at);
    if bytes.get(*at) == Some(&b'}') {
        *at += 1;
        return Ok(Json::Object(fields));
    }
    loop {
        skip_space(bytes, at);
        if bytes.get(*at) != Some(&b'"') {
            return Err("a key that is not a string".to_string());
        }
        let name = parse_string(bytes, at)?;
        skip_space(bytes, at);
        if bytes.get(*at) != Some(&b':') {
            return Err("a key with no value".to_string());
        }
        *at += 1;
        let value = parse_value(bytes, at)?;
        fields.push((name, value));
        skip_space(bytes, at);
        match bytes.get(*at) {
            Some(b',') => *at += 1,
            Some(b'}') => {
                *at += 1;
                return Ok(Json::Object(fields));
            }
            _ => return Err("an object that was not closed".to_string()),
        }
    }
}

fn object(fields: Vec<(&str, Json)>) -> Json {
    Json::Object(fields.into_iter().map(|(name, value)| (name.to_string(), value)).collect())
}

fn text_content(text: &str) -> Json {
    Json::Array(vec![object(vec![("type", Json::String("text".to_string())), ("text", Json::String(text.to_string()))])])
}

fn error(id: Json, code: i64, message: &str) -> Json {
    object(vec![
        ("jsonrpc", Json::String("2.0".to_string())),
        ("id", id),
        ("error", object(vec![("code", Json::Number(code as f64)), ("message", Json::String(message.to_string()))])),
    ])
}

fn result(id: Json, value: Json) -> Json {
    object(vec![("jsonrpc", Json::String("2.0".to_string())), ("id", id), ("result", value)])
}

fn tool_result(text: &str, failed: bool) -> Json {
    object(vec![("content", text_content(text)), ("isError", Json::Bool(failed))])
}

/// The table the server offers, in the shape `tools/list` answers with.
pub fn tools() -> Json {
    let generate_schema = object(vec![
        ("type", Json::String("object".to_string())),
        (
            "properties",
            object(vec![
                ("prompt", object(vec![("type", Json::String("string".to_string()))])),
                ("steps", object(vec![("type", Json::String("number".to_string()))])),
                ("temperature", object(vec![("type", Json::String("number".to_string()))])),
                ("seed", object(vec![("type", Json::String("number".to_string()))])),
            ]),
        ),
        ("required", Json::Array(vec![Json::String("prompt".to_string())])),
    ]);
    let fetch_schema = object(vec![
        ("type", Json::String("object".to_string())),
        (
            "properties",
            object(vec![("url", object(vec![("type", Json::String("string".to_string()))]))]),
        ),
        ("required", Json::Array(vec![Json::String("url".to_string())])),
    ]);
    let read_schema = object(vec![
        ("type", Json::String("object".to_string())),
        (
            "properties",
            object(vec![
                ("path", object(vec![("type", Json::String("string".to_string()))])),
                ("limit", object(vec![("type", Json::String("number".to_string()))])),
            ]),
        ),
        ("required", Json::Array(vec![Json::String("path".to_string())])),
    ]);
    Json::Array(vec![
        object(vec![
            ("name", Json::String("generate".to_string())),
            (
                "description",
                Json::String("Write text with the model: a prompt, a number of steps and a temperature.".to_string()),
            ),
            ("inputSchema", generate_schema),
        ]),
        object(vec![
            ("name", Json::String("fetch_url".to_string())),
            (
                "description",
                Json::String("One HTTP GET, the body as text. https goes through curl, which is the only TLS here.".to_string()),
            ),
            ("inputSchema", fetch_schema),
        ]),
        object(vec![
            ("name", Json::String("read_file".to_string())),
            (
                "description",
                Json::String("The text of a file, up to a byte limit.".to_string()),
            ),
            ("inputSchema", read_schema),
        ]),
    ])
}

/// The server: one model, held for the life of the pipe, and the tools over it.
pub struct Server {
    model: Model,
    /// The seed the model was built with, so a fresh one is a number a report can name.
    pub seed: u64,
}

impl Default for Server {
    fn default() -> Self {
        Server::new()
    }
}

impl Server {
    /// A server over a model seeded at the same number the trainer starts from.
    pub fn new() -> Server {
        Server { model: Model::new(424242, Shape::from_env()), seed: 424242 }
    }

    /// A server over a checkpoint, and the shape it was trained in, or nothing when the file is
    /// not a dump this build can read.
    pub fn from_checkpoint(path: &str, shape: Shape) -> Option<Server> {
        let saved = crate::model::load(path)?;
        Some(Server { model: Model::restore(&saved, shape), seed: 424242 })
    }

    /// One tool call: the text it answers with, or the reason it did not.
    pub fn call(&mut self, name: &str, arguments: &Json) -> Result<String, String> {
        match name {
            "generate" => {
                let prompt = arguments.get("prompt").and_then(Json::as_str).ok_or("generate needs a prompt string")?;
                let steps = arguments.get("steps").and_then(Json::as_f64).unwrap_or(32.0);
                let steps = if steps.is_finite() && steps >= 0.0 { (steps as usize).min(STEP_CAP) } else { 0 };
                let temperature = arguments.get("temperature").and_then(Json::as_f64).unwrap_or(0.0);
                let seed = arguments.get("seed").and_then(Json::as_f64).map(|value| value as u64).unwrap_or(7);
                let text = generate(&self.model, prompt.as_bytes(), steps, temperature as f32, seed);
                Ok(String::from_utf8_lossy(&text).into_owned())
            }
            "read_file" => {
                let path = arguments.get("path").and_then(Json::as_str).ok_or("read_file needs a path string")?;
                let limit = arguments.get("limit").and_then(Json::as_f64).unwrap_or(65536.0);
                let limit = if limit.is_finite() && limit > 0.0 { (limit as usize).min(READ_CAP) } else { 65536 };
                let bytes = std::fs::read(path).map_err(|error| format!("{path}: {error}"))?;
                let kept = &bytes[..bytes.len().min(limit)];
                let mut text = String::from_utf8_lossy(kept).into_owned();
                if bytes.len() > limit {
                    text.push_str(&format!("\n[{} of {} bytes kept]", limit, bytes.len()));
                }
                Ok(text)
            }
            "fetch_url" => {
                let url = arguments.get("url").and_then(Json::as_str).ok_or("fetch_url needs a url string")?;
                fetch(url)
            }
            other => Err(format!("no tool named {other}")),
        }
    }
}

/// One HTTP GET through curl, which is the only thing on the machine that speaks TLS.
fn fetch(url: &str) -> Result<String, String> {
    if !url.starts_with("http://") && !url.starts_with("https://") {
        return Err(format!("{url} is not an http or https address"));
    }
    let output = std::process::Command::new("curl")
        .arg("--silent")
        .arg("--show-error")
        .arg("--location")
        .arg("--max-time")
        .arg("10")
        .arg(url)
        .output()
        .map_err(|error| format!("curl did not start: {error}"))?;
    if !output.status.success() {
        let reason = String::from_utf8_lossy(&output.stderr).trim().to_string();
        return Err(format!("curl exited {:?}: {reason}", output.status.code()));
    }
    let mut text = String::from_utf8_lossy(&output.stdout).into_owned();
    if text.len() > READ_CAP {
        text.truncate(READ_CAP);
        text.push_str("\n[cut at the cap]");
    }
    Ok(text)
}

/// One line in, one line out, until the reader ends.
pub fn serve<R: BufRead, W: Write>(reader: R, writer: &mut W) -> i32 {
    let mut server = Server::new();
    serve_with(&mut server, reader, writer)
}

/// The same loop over a server the caller already built, which is what a test uses.
pub fn serve_with<R: BufRead, W: Write>(server: &mut Server, reader: R, writer: &mut W) -> i32 {
    for line in reader.lines() {
        let line = match line {
            Ok(line) => line,
            Err(fault) => {
                let _ = writeln!(writer, "{}", line_of(&error(Json::Null, -32700, &format!("the pipe: {fault}"))));
                let _ = writer.flush();
                return 1;
            }
        };
        if line.trim().is_empty() {
            continue;
        }
        let Some(answer) = answer(server, &line) else {
            continue;
        };
        if writeln!(writer, "{}", line_of(&answer)).is_err() {
            return 1;
        }
        if writer.flush().is_err() {
            return 1;
        }
    }
    0
}

fn line_of(value: &Json) -> String {
    let mut out = String::new();
    write(value, &mut out);
    out
}

/// One request as one answer, or nothing when the message was a notification.
pub fn answer(server: &mut Server, line: &str) -> Option<Json> {
    let request = match parse(line) {
        Ok(value) => value,
        Err(reason) => return Some(error(Json::Null, -32700, &format!("parse error: {reason}"))),
    };
    let id = request.get("id").cloned();
    let Some(method) = request.get("method").and_then(Json::as_str) else {
        // a response from the client, or a line that is not a request: only an id earns an error
        return id.map(|id| error(id, -32600, "no method"));
    };
    let method = method.to_string();
    let params = request.get("params").cloned().unwrap_or(Json::Null);
    // a notification carries no id and gets no answer
    let id = id?;
    match method.as_str() {
        "initialize" => Some(result(
            id,
            object(vec![
                ("protocolVersion", Json::String(PROTOCOL.to_string())),
                ("capabilities", object(vec![("tools", object(vec![]))])),
                ("serverInfo", object(vec![("name", Json::String(NAME.to_string())), ("version", Json::String("0.1.0".to_string()))])),
            ]),
        )),
        "ping" => Some(result(id, object(vec![]))),
        "tools/list" => Some(result(id, object(vec![("tools", tools())]))),
        "tools/call" => {
            let name = params.get("name").and_then(Json::as_str).unwrap_or("");
            let arguments = params.get("arguments").cloned().unwrap_or(Json::Null);
            let answer = server.call(name, &arguments);
            Some(result(
                id,
                match answer {
                    Ok(text) => tool_result(&text, false),
                    Err(reason) => tool_result(&reason, true),
                },
            ))
        }
        other => Some(error(id, -32601, &format!("no method {other}"))),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The script: lines in, answers out, through the same reader and writer the binary uses.
    fn script(server: &mut Server, lines: &[&str]) -> Vec<Json> {
        let mut input = String::new();
        for line in lines {
            input.push_str(line);
            input.push('\n');
        }
        let mut out: Vec<u8> = Vec::new();
        let code = serve_with(server, input.as_bytes(), &mut out);
        assert_eq!(code, 0, "the loop ended cleanly");
        String::from_utf8(out)
            .expect("the answers are utf-8")
            .lines()
            .map(|line| parse(line).expect("every answer is one json object"))
            .collect()
    }

    #[test]
    fn initialize_says_what_it_is() {
        let mut server = Server::new();
        let answers = script(
            &mut server,
            &[r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}"#],
        );
        assert_eq!(answers.len(), 1);
        let result = answers[0].get("result").expect("a result");
        assert_eq!(result.get("protocolVersion").and_then(Json::as_str), Some(PROTOCOL));
        let info = result.get("serverInfo").expect("serverInfo");
        assert_eq!(info.get("name").and_then(Json::as_str), Some(NAME));
        assert_eq!(answers[0].get("id").and_then(Json::as_f64), Some(1.0));
    }

    #[test]
    fn the_list_holds_the_three_tools() {
        let mut server = Server::new();
        let answers = script(&mut server, &[r#"{"jsonrpc":"2.0","id":2,"method":"tools/list"}"#]);
        let tools = answers[0].get("result").and_then(|r| r.get("tools")).and_then(Json::as_array).expect("tools");
        let names: Vec<&str> = tools.iter().filter_map(|tool| tool.get("name").and_then(Json::as_str)).collect();
        assert_eq!(names, vec!["generate", "fetch_url", "read_file"]);
        for tool in tools {
            assert!(tool.get("inputSchema").is_some(), "every tool says what it takes");
        }
    }

    #[test]
    fn generate_answers_with_the_prompt_and_the_steps() {
        let mut server = Server::new();
        let answers = script(
            &mut server,
            &[r#"{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"generate","arguments":{"prompt":"abc","steps":4,"temperature":0}}}"#],
        );
        let result = answers[0].get("result").expect("a result");
        assert_eq!(result.get("isError"), Some(&Json::Bool(false)));
        let content = result.get("content").and_then(Json::as_array).expect("content");
        let text = content[0].get("text").and_then(Json::as_str).expect("text");
        assert_eq!(text.chars().count(), 7, "the prompt and the steps");
    }

    #[test]
    fn the_same_call_twice_is_the_same_text() {
        let line = r#"{"jsonrpc":"2.0","id":4,"method":"tools/call","params":{"name":"generate","arguments":{"prompt":"abc","steps":6,"temperature":0.8,"seed":11}}}"#;
        let mut server = Server::new();
        let answers = script(&mut server, &[line, line]);
        let text = |answer: &Json| -> String {
            answer
                .get("result")
                .and_then(|r| r.get("content"))
                .and_then(Json::as_array)
                .and_then(|items| items[0].get("text"))
                .and_then(Json::as_str)
                .unwrap_or_default()
                .to_string()
        };
        assert_eq!(text(&answers[0]), text(&answers[1]));
    }

    #[test]
    fn a_tool_that_fails_says_why_and_does_not_panic() {
        let mut server = Server::new();
        let answers = script(
            &mut server,
            &[
                r#"{"jsonrpc":"2.0","id":5,"method":"tools/call","params":{"name":"no_such_tool","arguments":{}}}"#,
                r#"{"jsonrpc":"2.0","id":6,"method":"tools/call","params":{"name":"generate","arguments":{}}}"#,
                r#"{"jsonrpc":"2.0","id":7,"method":"tools/call","params":{"name":"read_file","arguments":{"path":"/no/such/file/here"}}}"#,
                r#"{"jsonrpc":"2.0","id":8,"method":"tools/call","params":{"name":"fetch_url","arguments":{"url":"ftp://example.invalid/x"}}}"#,
            ],
        );
        assert_eq!(answers.len(), 4);
        for answer in &answers {
            let result = answer.get("result").expect("a result, not a panic");
            assert_eq!(result.get("isError"), Some(&Json::Bool(true)));
        }
    }

    #[test]
    fn read_file_returns_the_text_and_its_limit() {
        // the platform's temporary directory, and the backslashes a windows path carries are
        // escaped before they go into the json: a raw one is not a json string at all
        let path = std::env::temp_dir()
            .join(format!("rutrix-mcp-read-{}.txt", std::process::id()));
        let path = path.to_str().expect("the temporary directory is utf-8");
        let quoted = path.replace('\\', "\\\\");
        std::fs::write(path, "the line the tool reads").expect("the fixture");
        let mut server = Server::new();
        let line = format!(
            r#"{{"jsonrpc":"2.0","id":9,"method":"tools/call","params":{{"name":"read_file","arguments":{{"path":"{quoted}"}}}}}}"#
        );
        let answers = script(&mut server, &[line.as_str()]);
        let result = answers[0].get("result").expect("a result");
        assert_eq!(result.get("isError"), Some(&Json::Bool(false)));
        let text = result
            .get("content")
            .and_then(Json::as_array)
            .and_then(|items| items[0].get("text"))
            .and_then(Json::as_str)
            .expect("text");
        assert_eq!(text, "the line the tool reads");
        let _ = std::fs::remove_file(path);
    }

    #[test]
    fn a_broken_line_is_a_parse_error_and_not_a_stop() {
        let mut server = Server::new();
        let answers = script(
            &mut server,
            &["not json at all", r#"{"jsonrpc":"2.0","id":10,"method":"ping"}"#],
        );
        assert_eq!(answers.len(), 2, "the second line was still answered");
        let code = answers[0]
            .get("error")
            .and_then(|e| e.get("code"))
            .and_then(Json::as_f64);
        assert_eq!(code, Some(-32700.0));
        assert!(answers[1].get("result").is_some());
    }

    #[test]
    fn an_unknown_method_is_the_protocols_own_error() {
        let mut server = Server::new();
        let answers = script(&mut server, &[r#"{"jsonrpc":"2.0","id":11,"method":"no/such"}"#]);
        let code = answers[0].get("error").and_then(|e| e.get("code")).and_then(Json::as_f64);
        assert_eq!(code, Some(-32601.0));
    }

    #[test]
    fn a_notification_gets_no_answer() {
        let mut server = Server::new();
        let answers = script(
            &mut server,
            &[
                r#"{"jsonrpc":"2.0","method":"notifications/initialized"}"#,
                r#"{"jsonrpc":"2.0","id":12,"method":"ping"}"#,
            ],
        );
        assert_eq!(answers.len(), 1, "one line out for the one request");
        assert_eq!(answers[0].get("id").and_then(Json::as_f64), Some(12.0));
    }

    #[test]
    fn a_string_with_an_escape_survives_the_round_trip() {
        let text = "a \"quoted\" line\nand a tab\tand \u{1f600}";
        let mut out = String::new();
        quote(text, &mut out);
        let value = parse(&out).expect("what the writer wrote");
        assert_eq!(value.as_str(), Some(text));
    }
}
