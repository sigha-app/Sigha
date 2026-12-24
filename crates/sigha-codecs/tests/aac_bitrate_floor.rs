//! The encoder's bitrate floor is the number the constructor refuses below.

use sigha_codecs::media::audio::aac_stream::{Config, Encoder};

fn cfg(bitrate: u32) -> Config {
    Config { sample_rate: 44_100, channels: 2, bitrate }
}

/// `aac_stream::Encoder::new`, `if cfg.bitrate < 8000 {`
#[test]
fn the_floor_bitrate_is_taken_and_one_bit_below_it_is_refused() {
    let at = Encoder::new(cfg(8000)).expect("8000 bit/s is the floor the encoder takes");
    drop(at);
    match Encoder::new(cfg(7999)) {
        Err(e) => {
            let said = format!("{e:?}");
            assert!(
                said.contains("7999"),
                "the refusal names the bitrate it was given, and it said: {said}"
            );
        }
        Ok(_) => panic!("7999 bit/s is below the floor and must be refused"),
    }
    println!("bitrate = 8000 taken, 7999 refused");
}
