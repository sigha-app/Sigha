use std::path::{Path, PathBuf};

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Session {
    
    pub panel_width: Option<f32>,
    
    pub files: Vec<PathBuf>,
}

const HEADER: &str = "sigha-session 1";

impl Session {
    
    pub fn path() -> Option<PathBuf> {
        Some(super::config::dir()?.join("sigha").join("session"))
    }

    pub fn load(min: f32, max: f32) -> Session {
        match Self::path() {
            Some(p) => Self::load_at(&p, min, max),
            None => Session::default(),
        }
    }

    pub fn load_at(path: &Path, min: f32, max: f32) -> Session {
        match std::fs::read_to_string(path) {
            Ok(text) => Session::parse(&text, min, max),
            Err(_) => Session::default(),
        }
    }

    pub fn parse(text: &str, min: f32, max: f32) -> Session {
        let mut out = Session::default();
        for (key, value) in super::config::entries(text, HEADER) {
            match key {
                "width" => {
                    if let Ok(w) = value.trim().parse::<f32>()
                        && w.is_finite() {
                            out.panel_width = Some(w.clamp(min, max));
                        }
                }
                "file" => {
                    let path = unescape(value);
                    if !path.is_empty() {
                        out.files.push(PathBuf::from(path));
                    }
                }
                _ => {}
            }
        }
        out
    }

    pub fn render(&self) -> String {
        let mut s = String::with_capacity(64 + self.files.len() * 64);
        s.push_str(HEADER);
        s.push('\n');
        if let Some(w) = self.panel_width {
            s.push_str(&format!("width {w:.1}\n"));
        }
        for f in &self.files {
            s.push_str("file ");
            s.push_str(&escape(&f.to_string_lossy()));
            s.push('\n');
        }
        s
    }

    /// Write the session where the platform keeps it, and say whether the write happened.
    ///
    /// No path is not a failure: a platform that names no configuration directory has
    /// nothing to save to, and that is a fact about the platform rather than about the
    /// write. A path that cannot be created or written is the write's own error and it
    /// travels back to the caller, because a session that silently is not on disk is a
    /// window that reopens where the last one closed and a person who does not know why.
    pub fn save(&self) -> std::io::Result<()> {
        let Some(path) = Self::path() else { return Ok(()) };
        self.save_at(&path)
    }

    pub fn save_at(&self, path: &Path) -> std::io::Result<()> {
        if let Some(dir) = path.parent() {
            std::fs::create_dir_all(dir)?;
        }
        let tmp = path.with_extension("tmp");
        std::fs::write(&tmp, self.render())?;
        std::fs::rename(&tmp, path)
    }

    pub fn save_if_changed(&self, last: &Session) -> std::io::Result<()> {
        if self != last {
            return self.save();
        }
        Ok(())
    }
}

fn escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            _ => out.push(c),
        }
    }
    out
}

fn unescape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut chars = s.chars();
    while let Some(c) = chars.next() {
        if c != '\\' {
            out.push(c);
            continue;
        }
        match chars.next() {
            Some('n') => out.push('\n'),
            Some('r') => out.push('\r'),
            Some('\\') => out.push('\\'),
            
            Some(other) => {
                out.push('\\');
                out.push(other);
            }
            None => out.push('\\'),
        }
    }
    out
}
