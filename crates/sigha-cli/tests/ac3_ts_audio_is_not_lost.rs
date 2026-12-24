//! A transport stream that advertises an AC-3 track must not convert to a file
//! with the sound silently gone.
//!
//! The defect this pins was measured on `d4126484`: a small synthetic TS with an
//! AC-3 track was converted, the program exited 0, and the output had no audio at
//! all. Exit 0 with the requested audio absent is the failure; anything else is a
//! truthful answer, and there are exactly three of those - the audio survives into
//! the output, a disclosed external fallback is used and named, or the program
//! refuses by name and writes nothing.
//!
//! The TS is built here rather than checked in: a PAT, a PMT with one H.264 video
//! stream (`0x1B` on PID `0x0100`) and one AC-3 stream (`0x81` on PID `0x0102`),
//! MPEG-2 CRCs over both sections, a minimal H.264 access unit (AUD, SPS, PPS,
//! IDR) so the video side opens, and one 1536-byte AC-3 frame with the `0x0B77`
//! sync word. The video side has to open for the audio question to be reached at
//! all: a stream with no readable video refuses for that reason and never gets to
//! the sound.

use std::path::Path;
use std::process::Command;

/// MPEG-2's CRC-32, the one the PSI sections carry.
fn crc32_mpeg2(data: &[u8]) -> u32 {
    let mut crc: u32 = 0xFFFF_FFFF;
    for b in data {
        crc ^= (*b as u32) << 24;
        for _ in 0..8 {
            crc = if crc & 0x8000_0000 != 0 {
                (crc << 1) ^ 0x04C1_1DB7
            } else {
                crc << 1
            };
        }
    }
    crc
}

/// A whole PSI section: table id, section length, the five bytes after it, the
/// body, and the CRC over everything from the table id.
fn section(table_id: u8, body: &[u8]) -> Vec<u8> {
    // The section length is twelve bits, and `try_from` is the conversion this tree
    // allows rather than a narrowing `as`.
    let length = u16::try_from(body.len() + 9).expect("a section is 4093 bytes at most");
    let [hi, lo] = length.to_be_bytes();
    let mut sec = vec![table_id, 0xB0 | (hi & 0x0F), lo, 0x00, 0x01, 0xC1, 0x00, 0x00];
    sec.extend_from_slice(body);
    let crc = crc32_mpeg2(&sec);
    sec.extend_from_slice(&crc.to_be_bytes());
    sec
}

/// One 188-byte packet carrying a PSI section, which starts after the pointer
/// field.
fn psi_packet(pid: u16, sec: &[u8], cc: u8) -> Vec<u8> {
    let mut payload = vec![0x00];
    payload.extend_from_slice(sec);
    payload.resize(184, 0xFF);
    let [hi, lo] = pid.to_be_bytes();
    let mut p = vec![0x47, 0x40 | (hi & 0x1F), lo, 0x10 | (cc & 0x0F)];
    p.extend_from_slice(&payload);
    p
}

/// A PES packet, split over as many packets as the payload needs.
fn pes(pid: u16, stream_id: u8, data: &[u8]) -> Vec<u8> {
    let mut body = vec![0x00, 0x00, 0x01, stream_id, 0x00, 0x00, 0x80, 0x00, 0x00];
    body.extend_from_slice(data);
    let mut out = Vec::new();
    let mut first = true;
    let mut cc = 0u8;
    while !body.is_empty() {
        let take = body.len().min(184);
        let mut chunk: Vec<u8> = body.drain(..take).collect();
        chunk.resize(184, 0xFF);
        let flags = if first { 0x40 } else { 0x00 };
        let [hi, lo] = pid.to_be_bytes();
        out.extend_from_slice(&[0x47, flags | (hi & 0x1F), lo, 0x10 | (cc & 0x0F)]);
        out.extend_from_slice(&chunk);
        first = false;
        cc = cc.wrapping_add(1);
    }
    out
}

/// The TS this test is about: one H.264 video stream and one AC-3 track.
fn a_transport_stream_with_an_ac3_track() -> Vec<u8> {
    let pat = section(0x00, &[0x00, 0x01, 0xE0 | 0x10, 0x00]);
    let pmt = section(
        0x02,
        &[
            0xE0 | 0x01, 0x00, 0xF0, 0x00, // PCR on the video PID, no program info
            0x1B, 0xE0 | 0x01, 0x00, 0xF0, 0x00, // H.264 on 0x0100
            0x81, 0xE0 | 0x01, 0x02, 0xF0, 0x00, // AC-3 on 0x0102
        ],
    );
    let aud = [0x00, 0x00, 0x00, 0x01, 0x09, 0x10];
    let sps = [0x00, 0x00, 0x00, 0x01, 0x67, 0x42, 0x00, 0x0A, 0xF8, 0x41, 0xA2];
    let pps = [0x00, 0x00, 0x00, 0x01, 0x68, 0xCE, 0x38, 0x80];
    let idr = [
        0x00, 0x00, 0x00, 0x01, 0x65, 0x88, 0x84, 0x00, 0x00, 0x03, 0x00, 0x00, 0x03, 0x00, 0x00,
        0x03, 0x00, 0x00, 0x03, 0x00,
    ];
    let mut video = Vec::new();
    video.extend_from_slice(&aud);
    video.extend_from_slice(&sps);
    video.extend_from_slice(&pps);
    video.extend_from_slice(&idr);
    // One AC-3 frame: the sync word and 1534 bytes of payload, which is the frame
    // size the format fixes.
    let mut ac3 = vec![0x0B, 0x77];
    ac3.resize(1536, 0x00);
    let mut ts = Vec::new();
    ts.extend_from_slice(&psi_packet(0x0000, &pat, 0));
    ts.extend_from_slice(&psi_packet(0x1000, &pmt, 0));
    ts.extend_from_slice(&pes(0x0100, 0xE0, &video));
    ts.extend_from_slice(&pes(0x0102, 0xBD, &ac3));
    ts
}

/// The output is an MP4, and an audio track in it has a `soun` handler in its
/// `hdlr` box. Reading that is enough to answer "is there sound at all" without
/// decoding anything.
fn the_output_carries_an_audio_track(path: &Path) -> bool {
    match std::fs::read(path) {
        Ok(bytes) => bytes.windows(4).any(|w| w == b"soun"),
        Err(_) => false,
    }
}

#[test]
fn an_ac3_ts_is_not_converted_to_silence() {
    let dir = std::env::temp_dir().join(format!("sigha-ac3-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a scratch directory");
    let input = dir.join("ac3.ts");
    let output = dir.join("ac3.mp4");
    let _ = std::fs::remove_file(&output);
    std::fs::write(&input, a_transport_stream_with_an_ac3_track()).expect("the TS is written");

    let run = Command::new(env!("CARGO_BIN_EXE_sigha"))
        .arg(&input)
        .arg(&output)
        .output()
        .expect("the binary runs");
    let stderr = String::from_utf8_lossy(&run.stderr).to_string();
    let stdout = String::from_utf8_lossy(&run.stdout).to_string();
    let said = format!("{stdout}{stderr}");
    let lower = said.to_lowercase();

    if run.status.success() {
        // Outcome one: the sound survived. Anything else with exit 0 is the defect
        // this test exists for.
        assert!(
            the_output_carries_an_audio_track(&output),
            "exit 0 and the output carries no audio track - this is the defect: the program \
             reported success and the sound is gone\n{said}"
        );
        return;
    }
    // A refusal. It is only a truthful one if it names what it could not do: the
    // format it found, or the fallback it would need.
    let names_ac3 = lower.contains("ac3") || lower.contains("ac-3");
    let names_fallback = lower.contains("ffmpeg") || lower.contains("external");
    assert!(
        names_ac3 || names_fallback,
        "the program refused without naming AC-3 or a fallback, so a reader cannot tell what \
         happened to the sound\n{said}"
    );
    assert!(
        !output.exists(),
        "the program refused and wrote a file anyway\n{said}"
    );
}
