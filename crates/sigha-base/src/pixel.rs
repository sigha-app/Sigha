use crate::refusal::{Refusal, Res};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct Rgb8 {
    pub r: u8,
    pub g: u8,
    pub b: u8,
}

impl Rgb8 {
    pub const fn new(r: u8, g: u8, b: u8) -> Self {
        Rgb8 { r, g, b }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct Rgba8 {
    pub r: u8,
    pub g: u8,
    pub b: u8,
    pub a: u8,
}

impl Rgba8 {
    pub const fn new(r: u8, g: u8, b: u8, a: u8) -> Self {
        Rgba8 { r, g, b, a }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct Gray8 {
    pub v: u8,
}

impl Gray8 {
    pub const fn new(v: u8) -> Self {
        Gray8 { v }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Default)]
pub struct RgbF32 {
    pub r: f32,
    pub g: f32,
    pub b: f32,
}

impl RgbF32 {
    pub const fn new(r: f32, g: f32, b: f32) -> Self {
        RgbF32 { r, g, b }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Default)]
pub struct RgbaF32 {
    pub r: f32,
    pub g: f32,
    pub b: f32,
    pub a: f32,
}

impl RgbaF32 {
    pub const fn new(r: f32, g: f32, b: f32, a: f32) -> Self {
        RgbaF32 { r, g, b, a }
    }
}

#[derive(Debug, Clone)]
pub struct Image<P> {
    width: u32,
    height: u32,
    data: Vec<P>,
}

/// The most pixels this program will hold in one image.
///
/// The guard this replaces could not fail on a 64-bit host: the largest product
/// of two u32 is 18_446_744_065_119_617_025 and usize::MAX is
/// 18_446_744_073_709_551_615, so `checked_mul` never returns None there. A
/// request for a four-billion-square image therefore went to the allocator and
/// died there, or panicked inside it, instead of being refused by name. The
/// number is the one src/util.rs already holds a decoded image to.
///
/// It is [`crate::pixels::MAX_PIXELS`], not a second copy of the same figure:
/// this guard and that one answer the same question, and two numbers that
/// drifted apart would let one path allocate what the other refuses.
pub use crate::pixels::MAX_PIXELS;

/// The pixel count of `width` by `height`, refused by name when it is past
/// what this program holds in one image.
fn checked_pixels(width: u32, height: u32) -> Res<usize> {
    let n = width as u64 * height as u64;
    if n > MAX_PIXELS {
        return Err(Refusal::from(format!(
            "image: {width}x{height} is {n} pixels, past the {MAX_PIXELS} this program holds in one image"
        )));
    }
    usize::try_from(n).map_err(|_| {
        Refusal::from(format!("image: {width}x{height} does not fit this host's address space"))
    })
}

impl<P: Copy> Image<P> {
    
    pub fn filled(width: u32, height: u32, fill: P) -> Res<Self> {
        let len = checked_pixels(width, height)?;
        Ok(Image {
            width,
            height,
            data: vec![fill; len],
        })
    }

    pub fn from_vec(width: u32, height: u32, data: Vec<P>) -> Res<Self> {
        let len = checked_pixels(width, height)?;
        if data.len() != len {
            return Err(Refusal::from(format!(
                "image: {} x {} wants {len} pixels, got {}",
                width,
                height,
                data.len()
            )));
        }
        Ok(Image { width, height, data })
    }

    pub fn width(&self) -> u32 {
        self.width
    }

    pub fn height(&self) -> u32 {
        self.height
    }

    fn index(&self, x: u32, y: u32) -> Option<usize> {
        if x >= self.width || y >= self.height {
            return None;
        }
        (y as usize)
            .checked_mul(self.width as usize)
            .and_then(|row| row.checked_add(x as usize))
    }

    pub fn get(&self, x: u32, y: u32) -> Option<&P> {
        self.index(x, y).and_then(|i| self.data.get(i))
    }

    pub fn set(&mut self, x: u32, y: u32, value: P) -> bool {
        match self.index(x, y) {
            Some(i) => {
                if let Some(slot) = self.data.get_mut(i) {
                    *slot = value;
                }
                true
            }
            None => false,
        }
    }

    pub fn row(&self, y: u32) -> Option<&[P]> {
        let start = (y < self.height)
            .then_some(y as usize)
            .and_then(|row| row.checked_mul(self.width as usize))?;
        self.data.get(start..start + self.width as usize)
    }

    pub fn as_slice(&self) -> &[P] {
        &self.data
    }

    pub fn view(&self) -> View<'_, P> {
        View {
            data: &self.data,
            width: self.width,
            height: self.height,
            stride: self.width as usize,
        }
    }
}

#[derive(Debug, Clone)]
pub struct View<'a, P> {
    data: &'a [P],
    width: u32,
    height: u32,
    stride: usize,
}

impl<'a, P: Copy> View<'a, P> {
    pub fn width(&self) -> u32 {
        self.width
    }

    pub fn height(&self) -> u32 {
        self.height
    }

    pub fn get(&self, x: u32, y: u32) -> Option<&P> {
        if x >= self.width || y >= self.height {
            return None;
        }
        let i = (y as usize)
            .checked_mul(self.stride)
            .and_then(|row| row.checked_add(x as usize))?;
        self.data.get(i)
    }

    pub fn sub(&self, x: u32, y: u32, width: u32, height: u32) -> Option<View<'a, P>> {
        let right = x.checked_add(width)?;
        let bottom = y.checked_add(height)?;
        if right > self.width || bottom > self.height {
            return None;
        }
        let start = (y as usize)
            .checked_mul(self.stride)
            .and_then(|row| row.checked_add(x as usize))?;
        let data = self.data.get(start..)?;
        Some(View {
            data,
            width,
            height,
            stride: self.stride,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// One limit, asked by two guards: the largest picture opens by both, and a
    /// row past it is refused by both. This is what a second copy of the number
    /// would have broken the day the two drifted apart.
    #[test]
    fn both_pixel_guards_stop_at_the_same_picture() {
        let (w, h) = (10_000u32, 8_000u32);
        assert_eq!(u64::from(w) * u64::from(h), MAX_PIXELS);
        assert!(checked_pixels(w, h).is_ok(), "the largest picture opens");
        assert!(crate::pixels::check_pixels("test", w, h).is_ok(), "and it opens by the other guard too");

        let (over_w, over_h) = (10_000u32, 8_001u32);
        assert!(checked_pixels(over_w, over_h).is_err(), "one row past it is refused");
        assert!(
            crate::pixels::check_pixels("test", over_w, over_h).is_err(),
            "and refused by the other guard too"
        );
    }
}
