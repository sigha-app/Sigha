//! The WAV writer refuses a stream whose size the RIFF field cannot describe.

use sigha_codecs::audio::{ChannelLayout, SampleFormat, StreamAudio};
use sigha_codecs::media::audio::{wav, Source};

/// A source that reports the frame count it was built with and hands out nothing:
/// the size guard runs on the format before the first block is asked for.
struct Huge(StreamAudio);

impl Source for Huge {
    fn format(&self) -> StreamAudio {
        self.0
    }
    fn read_block(&mut self, _out: &mut Vec<i32>, _max: usize) -> sigha_codecs::media::util::Result<usize> {
        Ok(0)
    }
}

/// `wav::write_to`, `tf.saturating_mul((nch * bytes) as u64) + 60 > u32::MAX as u64`
///
/// The ceiling is on the frame count the source reports, not on a file: the writer
/// never reaches the first block, so the fixture is a number and a two-method stub.
#[test]
fn a_frame_count_past_the_riff_field_is_refused() {
    let format = StreamAudio::new(SampleFormat::I16, ChannelLayout::stereo(), 44_100)
        .expect("a stream format")
        .with_total_frames(u64::MAX / 4);
    let mut sink = std::io::Cursor::new(Vec::new());
    match wav::write_to(&mut Huge(format), &mut sink) {
        Err(e) => {
            let said = format!("{e:?}");
            assert!(
                said.contains("data too large for plain WAV"),
                "the refusal names the ceiling, and it said: {said}"
            );
        }
        Ok(()) => panic!("a frame count past the RIFF field must be refused"),
    }
    println!("wav frames = {} refused before the first block", u64::MAX / 4);
}
