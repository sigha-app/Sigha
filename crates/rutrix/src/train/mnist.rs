//! MNIST IDX file reading (the uncompressed .ubyte files; see fetch_data.sh).

use std::io;

/// Where fetch_data.sh puts the IDX files, relative to the crate root.
pub const DIR: &str = "data/mnist";
/// Side of one image: every reader here only accepts the 28x28 files.
pub const SIDE: usize = 28;
/// Pixels per image; the training code indexes rows of this length.
pub const PIXELS: usize = SIDE * SIDE;

pub struct Mnist {
    pub train_x: Vec<u8>, // n * PIXELS
    pub train_y: Vec<u8>,
    pub test_x: Vec<u8>,
    pub test_y: Vec<u8>,
}

fn read_be_u32(buf: &[u8], at: usize) -> u32 {
    u32::from_be_bytes([buf[at], buf[at + 1], buf[at + 2], buf[at + 3]])
}

fn bad(path: &str, what: String) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, format!("{path}: {what}"))
}

/// Read an IDX image file: magic 2051, declared count, 28x28 rows, and exactly
/// `count * 28 * 28` image bytes. Returns the pixels and the declared count.
fn read_images(path: &str) -> io::Result<(Vec<u8>, usize)> {
    // Reads the whole file: the largest this takes is the 47 MB MNIST training images
    // (`./fetch_data.sh`, once).
    let buf = std::fs::read(path)?;
    if buf.len() < 16 || read_be_u32(&buf, 0) != 2051 {
        return Err(bad(path, "bad IDX magic".to_string()));
    }
    let n = read_be_u32(&buf, 4) as usize;
    let rows = read_be_u32(&buf, 8) as usize;
    let cols = read_be_u32(&buf, 12) as usize;
    if rows != SIDE || cols != SIDE {
        return Err(bad(path, format!("{rows}x{cols} images, expected {SIDE}x{SIDE}")));
    }
    // checked: `n * rows * cols` wraps in release builds otherwise, and a wrapped
    // size lets a crafted file pass the length check.
    let want = n
        .checked_mul(rows)
        .and_then(|v| v.checked_mul(cols))
        .ok_or_else(|| bad(path, format!("declared size {n}x{rows}x{cols} overflows usize")))?;
    let got = buf.len() - 16;
    if got != want {
        return Err(bad(path, format!("{got} image bytes, header declares {n} images ({want} bytes)")));
    }
    Ok((buf[16..].to_vec(), n))
}

/// Read an IDX label file: magic 2049, declared count, and exactly that many
/// bytes after the header, each one a digit 0..=9. Returns the labels and the
/// declared count.
fn read_labels(path: &str) -> io::Result<(Vec<u8>, usize)> {
    let buf = std::fs::read(path)?;
    if buf.len() < 8 || read_be_u32(&buf, 0) != 2049 {
        return Err(bad(path, "bad IDX magic".to_string()));
    }
    let n = read_be_u32(&buf, 4) as usize;
    let got = buf.len() - 8;
    if got != n {
        return Err(bad(path, format!("{got} labels, header declares {n}")));
    }
    let labels = buf[8..].to_vec();
    if let Some(&v) = labels.iter().find(|&&v| v > 9) {
        return Err(bad(path, format!("label value {v} outside 0..=9")));
    }
    Ok((labels, n))
}

pub fn load(dir: &str) -> io::Result<Mnist> {
    let (train_x, train_n) = read_images(&format!("{dir}/train-images-idx3-ubyte"))?;
    let (train_y, train_labels) = read_labels(&format!("{dir}/train-labels-idx1-ubyte"))?;
    let (test_x, test_n) = read_images(&format!("{dir}/t10k-images-idx3-ubyte"))?;
    let (test_y, test_labels) = read_labels(&format!("{dir}/t10k-labels-idx1-ubyte"))?;
    // The image and label files are separate: a mismatched pair has to be caught
    // here, or the training loop indexes past the end of `train_y` mid-run.
    if train_n != train_labels {
        return Err(bad(
            dir,
            format!("train: {train_n} images but {train_labels} labels"),
        ));
    }
    if test_n != test_labels {
        return Err(bad(
            dir,
            format!("test: {test_n} images but {test_labels} labels"),
        ));
    }
    Ok(Mnist { train_x, train_y, test_x, test_y })
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Tmp(std::path::PathBuf);

    impl Tmp {
        fn new(tag: &str) -> Tmp {
            let p = std::env::temp_dir().join(format!(
                "rutrix-mnist-{tag}-{}-{:?}",
                std::process::id(),
                std::thread::current().id()
            ));
            std::fs::create_dir_all(&p).unwrap();
            Tmp(p)
        }
        fn write(&self, name: &str, bytes: &[u8]) -> String {
            let p = self.0.join(name);
            std::fs::write(&p, bytes).unwrap();
            p.to_string_lossy().into_owned()
        }
    }

    impl Drop for Tmp {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    fn images_header(n: u32, rows: u32, cols: u32) -> Vec<u8> {
        let mut v = Vec::new();
        for x in [2051u32, n, rows, cols] {
            v.extend_from_slice(&x.to_be_bytes());
        }
        v
    }

    fn labels_file(labels: &[u8], declared: u32) -> Vec<u8> {
        let mut v = Vec::new();
        for x in [2049u32, declared] {
            v.extend_from_slice(&x.to_be_bytes());
        }
        v.extend_from_slice(labels);
        v
    }

    #[test]
    fn images_reject_a_truncated_file() {
        let t = Tmp::new("img-trunc");
        let mut bytes = images_header(2, 28, 28);
        bytes.extend_from_slice(&vec![0u8; PIXELS]); // one image, not two
        let p = t.write("train-images-idx3-ubyte", &bytes);
        let e = read_images(&p).unwrap_err().to_string();
        assert!(e.contains("header declares 2 images"), "{e}");
    }

    #[test]
    fn images_reject_a_non_28x28_file() {
        let t = Tmp::new("img-dims");
        let mut bytes = images_header(1, 20, 20);
        bytes.extend_from_slice(&vec![0u8; 400]);
        let p = t.write("train-images-idx3-ubyte", &bytes);
        let e = read_images(&p).unwrap_err().to_string();
        assert!(e.contains("20x20"), "{e}");
    }

    #[test]
    fn images_reject_a_wrapping_declared_size() {
        // n * 28 * 28 wraps to 0 for n = 2^64 / 784 on 64-bit; the file then has no
        // image bytes and the old unchecked multiply accepted it.
        let t = Tmp::new("img-wrap");
        let n = (usize::MAX / PIXELS + 1) as u32; // smallest count whose product wraps
        let bytes = images_header(n, 28, 28);
        let p = t.write("train-images-idx3-ubyte", &bytes);
        assert!(read_images(&p).is_err());
    }

    #[test]
    fn labels_reject_a_short_file_and_a_bad_digit() {
        let t = Tmp::new("labels");
        // declares 3 labels, carries 2
        let p = t.write("short-labels", &labels_file(&[1, 2], 3));
        let e = read_labels(&p).unwrap_err().to_string();
        assert!(e.contains("2 labels, header declares 3"), "{e}");
        // right count, but a label that is not a digit
        let p = t.write("bad-labels", &labels_file(&[1, 2, 200], 3));
        let e = read_labels(&p).unwrap_err().to_string();
        assert!(e.contains("label value 200"), "{e}");
        // the valid case still loads
        let p = t.write("ok-labels", &labels_file(&[1, 2, 3], 3));
        assert_eq!(read_labels(&p).unwrap(), (vec![1, 2, 3], 3));
    }

    #[test]
    fn load_rejects_mismatched_image_and_label_counts() {
        let t = Tmp::new("mismatch");
        let mut imgs = images_header(2, 28, 28);
        imgs.extend_from_slice(&vec![0u8; 2 * PIXELS]);
        t.write("train-images-idx3-ubyte", &imgs);
        t.write("train-labels-idx1-ubyte", &labels_file(&[1], 1)); // one label for two images
        let mut timgs = images_header(1, 28, 28);
        timgs.extend_from_slice(&vec![0u8; PIXELS]);
        t.write("t10k-images-idx3-ubyte", &timgs);
        t.write("t10k-labels-idx1-ubyte", &labels_file(&[1], 1));
        let e = match load(&t.0.to_string_lossy()) {
            Ok(_) => panic!("a mismatched image/label pair loaded"),
            Err(e) => e.to_string(),
        };
        assert!(e.contains("2 images but 1 labels"), "{e}");
    }
}
