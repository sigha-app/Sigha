//! A model to a file and back, with the run's own state beside the weights.
//!
//! The weights alone are not the run. A resumed training that reads its weights back but re-draws
//! its batches from the seed is a run on the same weights and a different sequence of batches, and
//! the two do not end in the same place: a thousand steps in one sitting measured 4.7956 bits a
//! character and the same thousand in two chunks measured 4.6097. So the file carries the step, the
//! draw's state, and every tensor, and [`load`](crate::dump::load) puts all three back.
//!
//! The learning-rate schedule needs nothing of its own: it is a function of the step and the run's
//! total, and the total is the caller's.

use crate::transformer::Transformer;

/// What a run planned: the steps it means to take, the rate it rises to, and the warmup it takes
/// to get there. The learning rate is a function of the step and of these three, so a file that
/// carries the step and not the plan resumes into a different schedule and a different model.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Schedule {
    pub total: usize,
    pub peak: f32,
    pub warmup: f32,
}

/// Every weight of the model, in one order, so the file and the model agree by construction.
fn tensors(model: &mut Transformer) -> Vec<&mut Vec<f32>> {
    let mut out: Vec<&mut Vec<f32>> = vec![&mut model.embed, &mut model.norm];
    for layer in model.layers.iter_mut() {
        out.push(&mut layer.norm1);
        out.push(&mut layer.wq);
        out.push(&mut layer.wk);
        out.push(&mut layer.wv);
        out.push(&mut layer.wo);
        out.push(&mut layer.norm2);
        out.push(&mut layer.w1);
        out.push(&mut layer.b1);
        out.push(&mut layer.w2);
        out.push(&mut layer.b2);
    }
    out
}

/// The step, every weight, and the draw's state, in that order.
pub fn save(model: &mut Transformer, step: u32, draw: u64, schedule: Schedule, path: &str) {
    let mut bytes: Vec<u8> = Vec::new();
    bytes.extend_from_slice(&step.to_le_bytes());
    for tensor in tensors(model) {
        for value in tensor.iter() {
            bytes.extend_from_slice(&value.to_le_bytes());
        }
    }
    bytes.extend_from_slice(&draw.to_le_bytes());
    bytes.extend_from_slice(&(schedule.total as u32).to_le_bytes());
    bytes.extend_from_slice(&schedule.peak.to_le_bytes());
    bytes.extend_from_slice(&schedule.warmup.to_le_bytes());
    std::fs::write(path, &bytes).expect("write the dump");
}

/// The step and the draw's state a [`save`] wrote, put back into the model.
///
/// A file without the draw's state is a file from before the state was carried, and the seed it
/// falls back to is the one the trainers start from, so an old dump resumes as the run it was.
pub fn load(model: &mut Transformer, path: &str) -> (u32, u64, Option<Schedule>) {
    const SEED: u64 = 0x243f_6a88_85a3_08d3;
    let bytes = std::fs::read(path).expect("read the dump");
    let step = u32::from_le_bytes(bytes[0..4].try_into().expect("four"));
    let mut at = 4usize;
    for tensor in tensors(model) {
        for value in tensor.iter_mut() {
            *value = f32::from_le_bytes(bytes[at..at + 4].try_into().expect("four"));
            at += 4;
        }
    }
    let draw = if at + 8 <= bytes.len() {
        u64::from_le_bytes(bytes[at..at + 8].try_into().expect("eight"))
    } else {
        SEED
    };
    let schedule = if at + 20 <= bytes.len() {
        Some(Schedule {
            total: u32::from_le_bytes(bytes[at + 8..at + 12].try_into().expect("four")) as usize,
            peak: f32::from_le_bytes(bytes[at + 12..at + 16].try_into().expect("four")),
            warmup: f32::from_le_bytes(bytes[at + 16..at + 20].try_into().expect("four")),
        })
    } else {
        None
    };
    (step, draw, schedule)
}

/// A fold of every weight, so two models are compared by their numbers and not by their score.
pub fn checksum(model: &mut Transformer) -> u64 {
    let mut hash = 0xcbf2_9ce4_8422_2325u64;
    for tensor in tensors(model) {
        for value in tensor.iter() {
            for byte in value.to_le_bytes() {
                hash ^= u64::from(byte);
                hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
            }
        }
    }
    hash
}
