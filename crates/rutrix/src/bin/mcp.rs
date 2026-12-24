//! The tool server as a program: the protocol on stdin and stdout and nothing else.
//!
//! Run: `cargo run --release --bin mcp` with a client on the other end of the pipe. The exit code
//! is zero when the client closed the pipe and one when a line could not be answered at all.

fn main() {
    let stdin = std::io::stdin();
    let mut stdout = std::io::stdout();
    let code = rutrix::mcp::serve(stdin.lock(), &mut stdout);
    std::process::exit(code);
}
