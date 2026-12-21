//! What a raster is allowed to cost, in pixels and in bytes.
//!
//! Every decoder that turns a width and a height from a file into an allocation asks here
//! first. The numbers live in one place so the check and the allocation cannot drift apart,
//! and every multiplication is checked, because the values come from the file.

/// Most bytes one PDF page may be rendered into as RGB8.
///
/// 512 MiB draws an A0 sheet (841 by 1189 mm) at 300 dpi, which is 9933 by
/// 14043 pixels and 418 MB of RGB, and it is half of the gigabyte this used to
/// allow: a page is drawn at a size a person chose, so the number is what the
/// largest sheet anyone prints needs, not what the largest file did.
pub const MAX_RENDER_BYTES: u64 = 536_870_912; // 512 MiB

/// Bytes a `w` x `h` RGB8 render takes, `None` when the product does not fit
/// in `u64`.
pub fn render_rgb_bytes(w: u32, h: u32) -> Option<u64> {
    u64::from(w).checked_mul(u64::from(h))?.checked_mul(3)
}

/// Whether a `w` x `h` RGB8 render fits the bytes a page may draw.
pub fn rgb_fits_render_budget(w: u32, h: u32) -> bool {
    let bytes = render_rgb_bytes(w, h);
    if let Some(n) = bytes {
        rutrix_guardmax::note(rutrix_guardmax::PIXELS_RENDER_BUDGET, n);
    }
    matches!(bytes, Some(n) if n <= MAX_RENDER_BYTES)
}

/// Most pixels one conversion will open, counted from the RGBA bytes it would
/// hold. A decoder that reads a width and a height from a file asks here before
/// it allocates, so the number and the allocation cannot drift apart.
pub const MAX_PIXELS: u64 = 80_000_000;

