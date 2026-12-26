use fileconv::util::Res;
use sigha_draw::raster::draw::{Cmd, TexId};
use crate::text::GlyphRaster;
use crate::tree::TextSink;

/// The texture the glyph atlas lives in.
///
/// A drawing names a texture id and every backend has to put the same pixels
/// behind the same id, so this is stated once for all of them rather than once
/// a backend.
pub const ATLAS_ID: TexId = 1;

/// Where the atlas stops being the glyph cache and starts taking the pictures
/// a drawing hands it.
///
/// Both backends place the same glyph at the same offset into the same texture;
/// a start that differs between them is the same drawing landing in two places,
/// with nothing failing.
/// Where the next glyph goes in the atlas, and which picture sits where.
///
/// The CPU backend and the Vulkan backend each wrote this out in full: the same
/// four cursor fields, the same map, and the same four methods - including the
/// two UVs the white and the blank texel are sampled at, which only mean
/// anything beside the pixels those backends fill. A placement rule fixed in one
/// backend and not the other draws the same page two different ways depending
/// on which one the machine picked.
pub(crate) struct AtlasPlacement {
    pub(crate) size: u32,
    pub(crate) cursor_x: u32,
    pub(crate) cursor_y: u32,
    pub(crate) row_h: u32,
    pub(crate) map: std::collections::HashMap<u64, [f32; 4]>,
}

impl AtlasPlacement {
    /// The placement of an atlas `size` pixels square, starting at the border
    /// the white and blank texels sit in.
    ///
    /// The size is an argument and not a default: an atlas is a texture of some
    /// size, and a placement that assumed the starting one would name a texture
    /// that is not there the moment the atlas grows.
    pub(crate) fn new(size: u32) -> AtlasPlacement {
        AtlasPlacement {
            size,
            cursor_x: 2,
            cursor_y: 2,
            row_h: 0,
            map: std::collections::HashMap::new(),
        }
    }

    /// The placement of the atlas this one doubles into: the new size, and the
    /// cursors and the map back to their start, because nothing placed in the
    /// old texture is in the new one.
    pub(crate) fn grown(&self) -> AtlasPlacement {
        AtlasPlacement::new(self.size * 2)
    }

    /// The white texel's centre, in atlas coordinates.
    pub(crate) fn white_uv(&self) -> [f32; 4] {
        let u = 0.5 / self.size as f32;
        [u, u, u, u]
    }

    /// The transparent texel beside the white one. A picture that samples it
    /// draws nothing, which is what a glyph with no room in the atlas should
    /// do: the run still lays out, because an advance comes from the shape and
    /// not from the raster.
    pub(crate) fn blank_uv(&self) -> [f32; 4] {
        let u = 2.5 / self.size as f32;
        let v = 0.5 / self.size as f32;
        [u, v, u, v]
    }

    pub(crate) fn alloc(&mut self, w: u32, h: u32) -> Option<(u32, u32)> {
        let (pw, ph) = (w.saturating_add(2), h.saturating_add(2));
        if pw > self.size || ph > self.size {
            return None;
        }
        if self.cursor_x + pw > self.size {
            self.cursor_x = 0;
            self.cursor_y += self.row_h + 1;
            self.row_h = 0;
        }
        if self.cursor_y + ph > self.size {
            return None;
        }
        let pos = (self.cursor_x + 1, self.cursor_y + 1);
        self.cursor_x += pw;
        self.row_h = self.row_h.max(ph);
        Some(pos)
    }

    pub(crate) fn reset(&mut self) {
        self.cursor_x = 2;
        self.cursor_y = 2;
        self.row_h = 0;
        self.map.clear();
    }
}

pub const ATLAS_START: u32 = 1024;

/// The largest side the atlas texture can have.
pub const ATLAS_MAX: u32 = 4096;

/// How many pictures the backends keep resident at once.
pub const PICTURES_MAX: usize = 4;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PresentMode {
    
    Fifo,
    FifoRelaxed,
    
    Mailbox,
    
    Immediate,
    
    Shm,
}

impl PresentMode {
    
    pub fn is_non_blocking(self) -> bool {
        !matches!(self, PresentMode::Fifo | PresentMode::FifoRelaxed)
    }
    pub fn name(self) -> &'static str {
        match self {
            PresentMode::Fifo => "fifo",
            PresentMode::FifoRelaxed => "fifo-relaxed",
            PresentMode::Mailbox => "mailbox",
            PresentMode::Immediate => "immediate",
            PresentMode::Shm => "shm",
        }
    }
}

#[derive(Default, Clone, Copy, Debug)]
pub struct FrameStats {
    pub draws: u32,
    pub quads: u32,
    pub expand_ms: f32,
    pub submit_ms: f32,
    pub present_ms: f32,
    pub upload_ms: f32,
    
    pub acquire_ms: f32,
}

#[derive(Debug)]
pub enum RenderFail {
    
    NotReady,
    Broken(String),
}

impl std::fmt::Display for RenderFail {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            RenderFail::NotReady => write!(f, "not ready"),
            RenderFail::Broken(s) => write!(f, "{s}"),
        }
    }
}

pub trait Backend: TextSink {
    
    fn description(&self) -> &str;
    
    fn kind(&self) -> &'static str;
    fn resize(&mut self, width: u32, height: u32);
    fn physical_size(&self) -> (u32, u32);
    fn present_mode(&self) -> PresentMode;
    
    fn render(
        &mut self,
        cmds: &[Cmd],
        scale: f32,
        clear: [f64; 4],
        dirty: Option<(u32, u32, u32, u32)>,
    ) -> Result<FrameStats, RenderFail>;
    
    fn render_offscreen(&mut self, cmds: &[Cmd], scale: f32, clear: [f64; 4]) -> Res<Vec<u8>>;
    
    fn keeps_its_frame(&self) -> bool {
        false
    }
    
    fn scroll_blit(&mut self, _rect: (u32, u32, u32, u32), _dy: i32) -> bool {
        false
    }

    fn bench_vertex_layout(&mut self, _n: usize) {}
}

impl TextSink for Box<dyn Backend> {
    fn upload_glyph(&mut self, key: u64, raster: &GlyphRaster) -> (sigha_draw::raster::draw::TexId, [f32; 4], bool) {
        (**self).upload_glyph(key, raster)
    }
    fn upload_picture(&mut self, key: u64, w: u32, h: u32, rgba: &[u8]) -> Option<sigha_draw::raster::draw::TexId> {
        (**self).upload_picture(key, w, h, rgba)
    }
    fn upload_surface(&mut self, key: u64, w: u32, h: u32, rgba: &[u8]) -> Option<sigha_draw::raster::draw::TexId> {
        (**self).upload_surface(key, w, h, rgba)
    }
}

pub fn backend_ok(requested: Option<&str>, chosen: &str) -> Result<(), String> {
    match requested {
        Some(req) if req != chosen => Err(format!(
            "SIGHA_BACKEND={req} was asked for but {chosen} is drawing; \
             refusing to continue on a backend that was not requested"
        )),
        _ => Ok(()),
    }
}

pub fn init_failure(requested: &str, err: &str) -> String {
    format!(
        "SIGHA_BACKEND={requested} was asked for but {requested} could not start: {err}; \
         refusing to run on another backend - unset SIGHA_BACKEND to let the default chain choose"
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The atlas is one texture with two regions: the glyph cache, and the
    /// pictures a drawing hands over, which start at `ATLAS_START`. Every
    /// backend places its glyphs and pictures by these two numbers, so the one
    /// relation between them is that the second region starts inside the first
    /// one's texture.
    #[test]
    fn the_dynamic_part_of_the_atlas_starts_inside_it() {
        assert!(ATLAS_START < ATLAS_MAX, "the pictures start inside the atlas, not past it");
        assert!(ATLAS_START > 0, "the glyph cache is not empty, so the pictures start after it");
    }

    /// The placement rule, on the one struct both backends now place with: the
    /// first glyph clears the two-pixel border the white and blank texels sit
    /// in, the next one goes beside it, and a glyph wider than the atlas is
    /// refused rather than wrapped.
    #[test]
    fn the_placement_rule_is_written_once() {
        let mut place = AtlasPlacement::new(ATLAS_START);
        assert_eq!(place.alloc(10, 10), Some((3, 3)), "the first glyph clears the border");
        assert_eq!(place.alloc(10, 10), Some((15, 3)), "the next one goes beside it");
        assert_eq!(place.alloc(place.size + 1, 1), None, "a glyph wider than the atlas is refused");
    }

    /// A grown atlas is the size it was doubled to, and starts its placement
    /// over: the texture the old placements pointed into is gone.
    #[test]
    fn a_grown_placement_is_the_new_size_and_starts_over() {
        let mut place = AtlasPlacement::new(ATLAS_START);
        place.alloc(10, 10);
        let mut bigger = place.grown();
        assert_eq!(bigger.size, ATLAS_START * 2, "the placement follows the texture it names");
        assert_eq!(bigger.alloc(10, 10), Some((3, 3)), "and starts placing from the border again");
    }
}
