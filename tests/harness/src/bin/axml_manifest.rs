use fileconv::formats::axml::{self, Manifest};

fn main() {
    let out = std::env::args().nth(1).unwrap_or_else(|| "/tmp/manifest.bin".to_string());
    let doc = axml::manifest(&Manifest {
        package: "com.example.sigha",
        label: "Sigha",
        lib: "sigha",
        version_code: 3,
        version_name: "0.3",
        min_sdk: 21,
        target_sdk: 34,
    })
    .expect("a manifest of these numbers fits every field the format has");
    std::fs::write(&out, &doc).expect("write");
    println!("{} bytes -> {}", doc.len(), out);
}
