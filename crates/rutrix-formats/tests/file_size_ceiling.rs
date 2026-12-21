//! The size a document may be is refused before a byte of it is read.

use std::fs::File;

/// `compat::load`, `if meta.len() > MAX_FILE {`: the metadata is asked first, so a
/// file past the ceiling is refused without being read into memory. The file here
/// is sparse - `set_len` writes no data - so the test costs nothing but the entry.
#[test]
fn a_file_past_the_ceiling_is_refused_by_its_size() {
    let dir = std::env::temp_dir().join(format!("rutrix-compat-size-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a temp directory");
    let path = dir.join("past-the-ceiling.docx");
    let f = File::create(&path).expect("the file is created");
    f.set_len((1u64 << 30) + 1).expect("a sparse file of that length");
    drop(f);
    let said = rutrix_formats::compat::read_part_warn(path.to_str().expect("a utf-8 path"), "word/document.xml")
        .expect_err("a file past the ceiling is refused");
    assert!(
        said.contains("larger than"),
        "the refusal says the file is too large, and it said: {said}"
    );
    std::fs::remove_file(&path).ok();
    std::fs::remove_dir(&dir).ok();
    println!("file size = {} bytes refused by metadata", (1u64 << 30) + 1);
}
