//! The RTF reader refuses an input past its ceiling before it parses a byte.

/// `rtf::read`, `if bytes.len() > MAX_INPUT {`
///
/// The ceiling is on the buffer the reader is handed, not on a file, so the test
/// costs the allocation and nothing else: a sparse file would not help here,
/// because the bytes are already in memory by the time the guard runs.
#[test]
fn an_input_past_the_ceiling_is_refused_before_it_is_parsed() {
    let past = vec![b' '; (32usize << 20) + 1];
    match rutrix_formats::rtf::read(&past, Default::default()) {
        Err(e) => {
            let said = format!("{e:?}");
            assert!(
                said.contains("RTF input bytes"),
                "the refusal names what it counted, and it said: {said}"
            );
        }
        Ok(_) => panic!("an input past 32 MiB must be refused"),
    }
    println!("rtf input = {} bytes refused", past.len());
}
