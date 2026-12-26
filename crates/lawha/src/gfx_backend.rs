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
}
