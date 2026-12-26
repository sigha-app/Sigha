//! The config files sigha keeps: where they live, and what their first line
//! means.
//!
//! `settings` and `session` each worked this out for themselves - the same
//! `$XDG_CONFIG_HOME` rule with the same `$HOME/.config` fallback, and the same
//! first line followed by `key value` lines. Two copies of the first rule are
//! two answers to where a user's settings are, and the wrong one loses them
//! without saying anything.

use std::path::PathBuf;

/// The directory sigha keeps its files in: `$XDG_CONFIG_HOME`, or
/// `$HOME/.config` when that is unset or empty.
pub(crate) fn dir() -> Option<PathBuf> {
    match std::env::var_os("XDG_CONFIG_HOME") {
        Some(dir) if !dir.is_empty() => Some(PathBuf::from(dir)),
        _ => Some(PathBuf::from(std::env::var_os("HOME")?).join(".config")),
    }
}

/// The `key value` lines of one of sigha's files, or none at all when the first
/// line is not that file's header.
///
/// A file that names a different version, or is not one of ours, has nothing to
/// say to the caller: both files used to return their defaults on a bad header,
/// and that is what an empty iterator gives them.
pub(crate) fn entries<'a>(
    text: &'a str,
    header: &str,
) -> impl Iterator<Item = (&'a str, &'a str)> + 'a {
    let mut lines = text.lines();
    let ours = lines.next().map(str::trim) == Some(header);
    lines.filter(move |_| ours).filter_map(|line| line.split_once(' '))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A header of ours opens the file, and anything else says nothing.
    #[test]
    fn only_our_header_opens_the_file() {
        let text = "sigha-settings 1\nlang ar\nwidth 300\n";
        let pairs: Vec<(&str, &str)> = entries(text, "sigha-settings 1").collect();
        assert_eq!(pairs, vec![("lang", "ar"), ("width", "300")]);

        let wrong = "sigha-settings 2\nlang ar\n";
        assert_eq!(entries(wrong, "sigha-settings 1").count(), 0, "another version's file");
        assert_eq!(entries("", "sigha-settings 1").count(), 0, "an empty file");
        assert_eq!(entries("lang ar\n", "sigha-settings 1").count(), 0, "no header at all");
    }

    /// A file the old code wrote still loads, and to the same values.
    ///
    /// This is the test that matters for a change to where settings live: the
    /// two old parsers each had their own copy of this rule, and if they
    /// differed anywhere - the header, the split, what an empty line does - the
    /// difference shows up here rather than on someone whose settings vanished
    /// after an update. The bytes below are what the old writers produced:
    /// `Settings::save_at` wrote the header and a `lang` line, `Session::render`
    /// wrote the header, a `width` line and one `file` line per file.
    #[test]
    fn a_file_the_old_code_wrote_still_loads() {
        let settings = "sigha-settings 1\nlang ar\n";
        let loaded = crate::settings::Settings::parse(settings);
        assert_eq!(
            loaded.lang.map(|l| l.info().code),
            Some("ar"),
            "the language the old writer saved"
        );

        let session = "sigha-session 1\nwidth 320.0\nfile /tmp/a.txt\nfile /tmp/b c.txt\n";
        let loaded = crate::session::Session::parse(session, 80.0, 600.0);
        assert_eq!(loaded.panel_width, Some(320.0), "the width the old writer saved");
        assert_eq!(
            loaded.files,
            vec![
                std::path::PathBuf::from("/tmp/a.txt"),
                std::path::PathBuf::from("/tmp/b c.txt"),
            ],
            "the files the old writer saved, the one with a space included"
        );
    }

    /// A line with no value is not a pair, and a line with spaces in the value
    /// keeps all of it.
    #[test]
    fn a_line_is_a_key_and_everything_after_the_first_space() {
        let text = "sigha-session 1\nwidth\nfile a b c\n";
        let pairs: Vec<(&str, &str)> = entries(text, "sigha-session 1").collect();
        assert_eq!(pairs, vec![("file", "a b c")]);
    }
}
