//! `outside`: what this build writes, opened by a program that is not this build.
//!
//! Every other check in this tree reads what we write with the reader in this
//! tree. `cargo xtask fuzz` writes a file and reads it back, and a writer and a
//! reader that share one mistake pass together. `gates/fixtures/sources.tsv`
//! records the foreign *inputs* - a docx LibreOffice wrote, a wav ffmpeg wrote -
//! so the readers are held against bytes they did not produce. Nothing held the
//! writers the same way, and this is that.
//!
//! `gates/outside.tsv` names, one row per writer: the recipe that makes the
//! input, the program that opens our output, and the verdict that program gave
//! when the row was recorded. The verdict is what the program answered, not a
//! sentence of ours about it, so a reader that changes its answer turns this red.
//!
//! A writer with no program that can read its output gets a row with the status
//! `no-reference` and a reason, and this check prints it rather than inventing a
//! guard for it. That is the honest state of the mesh writers today: `file` reads
//! the magic and nothing else, and a magic number is not a model.
//!
//! The inputs are made here rather than stored, for the reason the owner gave on
//! 12 December: the repository is code, and a file a test needs from outside is
//! not code. The program that reads the output is the program that writes the
//! input, so both halves of a row are the same foreign implementation.

use std::path::{Path, PathBuf};
use std::process::Command;

const TABLE: &str = "gates/outside.tsv";
const LIB: &str = "src/lib.rs";

/// One row of `gates/outside.tsv`.
struct Row {
    writer: String,
    recipe: String,
    reader: String,
    verdict: String,
    status: String,
    reason: String,
}

/// no-claim: a text scan of one table and one constant, with no behaviour of its own beyond what the check below states.
fn parse(root: &Path) -> Result<Vec<Row>, Vec<String>> {
    let path = root.join(TABLE);
    let text = std::fs::read_to_string(&path)
        .map_err(|e| vec![format!("{TABLE}: {e}")])?;
    let mut rows = Vec::new();
    let mut bad = Vec::new();
    for (n, line) in text.lines().enumerate() {
        if line.starts_with('#') || line.trim().is_empty() {
            continue;
        }
        let cols: Vec<&str> = line.split('\t').collect();
        if cols.len() != 6 {
            bad.push(format!("{TABLE}:{}: {} column(s), and a row is six", n + 1, cols.len()));
            continue;
        }
        rows.push(Row {
            writer: cols[0].to_string(),
            recipe: cols[1].to_string(),
            reader: cols[2].to_string(),
            verdict: cols[3].to_string(),
            status: cols[4].to_string(),
            reason: cols[5].to_string(),
        });
    }
    if bad.is_empty() { Ok(rows) } else { Err(bad) }
}

/// The writers this build offers, read from `TARGET_EXTS` in `src/lib.rs`.
///
/// Read as text rather than through a parse: `syn` is not a dependency of this
/// workspace, which is the same reason `contracts` reads text. A line that is not
/// the shape expected fails loudly rather than returning an empty list, because an
/// empty list would make every row below an extra row and hide the writers that
/// have none.
/// no-claim: a scan of one constant's text, and the failure it reports is the whole of its behaviour.
fn writers(root: &Path) -> Result<Vec<String>, String> {
    let text = std::fs::read_to_string(root.join(LIB))
        .map_err(|e| format!("{LIB}: {e}"))?;
    let start = text
        .find("pub const TARGET_EXTS")
        .ok_or_else(|| format!("{LIB}: no `pub const TARGET_EXTS`, so the writer list cannot be read"))?;
    let rest = &text[start..];
    let decl = rest
        .find("= &[")
        .ok_or_else(|| format!("{LIB}: TARGET_EXTS is not written as `= &[...]`"))?;
    let open = decl + 3;
    let close = rest[open..]
        .find(']')
        .map(|c| c + open)
        .ok_or_else(|| format!("{LIB}: TARGET_EXTS has no `]` after its `[`"))?;
    if close < open {
        return Err(format!("{LIB}: TARGET_EXTS closes before it opens"));
    }
    let mut out = Vec::new();
    for raw in rest[open + 1..close].split(',') {
        let name = raw.trim().trim_matches('"').trim();
        if name.is_empty() || name.starts_with("//") {
            continue;
        }
        if !name.chars().all(|c| c.is_ascii_alphanumeric()) {
            return Err(format!("{LIB}: TARGET_EXTS holds `{name}`, which is not an extension"));
        }
        out.push(name.to_string());
    }
    if out.is_empty() {
        return Err(format!("{LIB}: TARGET_EXTS parsed to no writers"));
    }
    Ok(out)
}

pub fn run(args: &[String]) -> i32 {
    if args != ["--check"] {
        eprintln!("usage: cargo xtask outside --check");
        return 2;
    }
    match check() {
        Ok(summary) => {
            println!("{summary}");
            0
        }
        Err(failures) => {
            for f in &failures {
                println!("outside: {f}");
            }
            println!("outside: {} problem(s)", failures.len());
            1
        }
    }
}

/// no-claim: the orchestrator. It states its own result line by line and decides nothing a theorem could carry.
fn check() -> Result<String, Vec<String>> {
    let root = crate::repo_root().ok_or_else(|| vec!["not in a git repository".to_string()])?;
    let rows = parse(&root)?;
    let known = writers(&root).map_err(|e| vec![e])?;
    let mut bad: Vec<String> = Vec::new();

    for row in &rows {
        if !known.contains(&row.writer) {
            bad.push(format!(
                "{}: a row for a writer this build does not offer; TARGET_EXTS has no `{}`",
                row.writer, row.writer
            ));
        }
        if row.status == "no-reference" && row.reason.trim().is_empty() {
            bad.push(format!("{}: `no-reference` with no reason", row.writer));
        }
    }
    for w in &known {
        if !rows.iter().any(|r| &r.writer == w) {
            bad.push(format!("{w}: a writer with no row, so nothing outside this tree has opened what it writes"));
        }
    }
    if !bad.is_empty() {
        return Err(bad);
    }

    let dir = std::env::temp_dir().join(format!("sigha-outside-{}", std::process::id()));
    if let Err(e) = std::fs::create_dir_all(&dir) {
        return Err(vec![format!("{}: {e}", dir.display())]);
    }
    let mut checked = 0_usize;
    let mut skipped: Vec<String> = Vec::new();
    for row in &rows {
        if row.status != "checked" {
            skipped.push(format!("{}: {}", row.writer, row.reason));
            continue;
        }
        match one(row, &dir) {
            Ok(()) => checked += 1,
            Err(e) => bad.push(format!("{}: {e}", row.writer)),
        }
    }
    if !bad.is_empty() {
        return Err(bad);
    }
    let mut out = format!(
        "outside: {checked} writer(s) opened by a program that is not this build; {} row(s) name no such program and say why",
        skipped.len()
    );
    for s in &skipped {
        out.push_str(&format!("\noutside: not checked, {s}"));
    }
    Ok(out)
}

/// One row: make the input, write it with this build, and let the named program
/// read the result.
/// no-claim: three subprocess calls and a comparison; the comparison is the claim and it is stated here.
fn one(row: &Row, dir: &Path) -> Result<(), String> {
    let input = make_input(&row.recipe, dir)?;
    let out = dir.join(format!("out.{}", row.writer));
    let sigha = sigha_binary()?;
    let status = Command::new(&sigha)
        .arg(&input)
        .arg(&out)
        .output()
        .map_err(|e| format!("running {}: {e}", sigha.display()))?;
    if !status.status.success() {
        let why = String::from_utf8_lossy(&status.stderr);
        return Err(format!("this build refused to write it: {}", why.trim()));
    }
    if !out.exists() {
        return Err("this build said it wrote the file and there is no file".to_string());
    }
    let answer = read_with(&row.reader, &out)?;
    if answer.trim() != row.verdict.trim() {
        return Err(format!(
            "{} answered `{}` and the row records `{}`",
            row.reader,
            answer.trim(),
            row.verdict.trim()
        ));
    }
    Ok(())
}

/// The `sigha` binary beside this one, which is where `cargo run -p xtask` leaves
/// the rest of the build. A check that shelled out to `cargo run` would take the
/// target-dir lock the caller already holds.
/// no-claim: a path lookup. It either finds the binary or names the path it looked in.
fn sigha_binary() -> Result<PathBuf, String> {
    let me = std::env::current_exe().map_err(|e| format!("current_exe: {e}"))?;
    let dir = me.parent().ok_or_else(|| format!("{}: no parent directory", me.display()))?;
    let cand = dir.join("sigha");
    if cand.exists() {
        return Ok(cand);
    }
    Err(format!(
        "{}: no `sigha` beside it, so the writers cannot be run; build it first (cargo build -p sigha)",
        dir.display()
    ))
}

/// no-claim: a dispatch over the three recipes the table names, and an unknown name is an error rather than a default.
fn make_input(recipe: &str, dir: &Path) -> Result<PathBuf, String> {
    match recipe {
        "pillow-png" => {
            let p = dir.join("in.png");
            let py = "from PIL import Image\nim=Image.new('RGB',(16,12),(10,120,200))\nfor x in range(16):\n  for y in range(12):\n    im.putpixel((x,y),(x*15,y*20,90))\nim.save('%IN%')\n";
            run_python(&py.replace("%IN%", &p.to_string_lossy()), "writing the input png with Pillow")?;
            Ok(p)
        }
        "md" => {
            let p = dir.join("in.md");
            std::fs::write(&p, "# Outside\n\nA paragraph with a comma, a dash - and the number 42.\n")
                .map_err(|e| format!("{}: {e}", p.display()))?;
            Ok(p)
        }
        "libreoffice-docx" => {
            let txt = dir.join("in.txt");
            std::fs::write(&txt, "Sigha outside check\n\nA second paragraph with a comma, a dash - and a number 42.\n")
                .map_err(|e| format!("{}: {e}", txt.display()))?;
            let out = soffice_convert(&txt, "docx", dir)?;
            Ok(out)
        }
        "csv" => {
            let p = dir.join("in.csv");
            std::fs::write(&p, "a,b,c\n1,2,3\n4,5,6\n7,8,9\n").map_err(|e| format!("{}: {e}", p.display()))?;
            Ok(p)
        }
        "ffmpeg-avi" => {
            let p = dir.join("in.avi");
            let st = Command::new("ffmpeg")
                .args(["-hide_banner", "-loglevel", "error", "-f", "lavfi", "-i", "testsrc=size=64x48:rate=10:duration=0.3", "-c:v", "mpeg4", "-y"])
                .arg(&p)
                .output()
                .map_err(|e| format!("running ffmpeg: {e}"))?;
            if !st.status.success() {
                return Err(format!("ffmpeg refused to write the input avi: {}", String::from_utf8_lossy(&st.stderr).trim()));
            }
            Ok(p)
        }
        "ffmpeg-wav" => {
            let p = dir.join("in.wav");
            let st = Command::new("ffmpeg")
                .args(["-hide_banner", "-loglevel", "error", "-f", "lavfi", "-i", "sine=frequency=440:duration=0.25", "-c:a", "pcm_s16le", "-y"])
                .arg(&p)
                .output()
                .map_err(|e| format!("running ffmpeg: {e}"))?;
            if !st.status.success() {
                return Err(format!("ffmpeg refused to write the input wav: {}", String::from_utf8_lossy(&st.stderr).trim()));
            }
            Ok(p)
        }
        other => Err(format!("`{other}` is not a recipe this check knows")),
    }
}

/// no-claim: the reader half of a row, dispatched by name; an unknown name is an error, never a pass.
fn read_with(reader: &str, file: &Path) -> Result<String, String> {
    match reader {
        "pillow" => {
            let py = "import sys\nfrom PIL import Image\nim=Image.open(sys.argv[1]); im.load()\nprint('ok', im.format, str(im.size[0])+'x'+str(im.size[1]))\n";
            let out = Command::new("python3")
                .arg("-c")
                .arg(py)
                .arg(file)
                .output()
                .map_err(|e| format!("running python3: {e}"))?;
            if !out.status.success() {
                return Err(format!("Pillow refused it: {}", String::from_utf8_lossy(&out.stderr).trim()));
            }
            Ok(String::from_utf8_lossy(&out.stdout).trim().to_string())
        }
        "qpdf" => {
            let out = Command::new("qpdf").arg("--check").arg(file).output().map_err(|e| format!("running qpdf: {e}"))?;
            let text = String::from_utf8_lossy(&out.stdout).to_string();
            if !out.status.success() {
                return Err(format!("qpdf refused it: {}", String::from_utf8_lossy(&out.stderr).trim()));
            }
            if text.contains("No syntax or stream encoding errors found") {
                Ok("no syntax errors".to_string())
            } else {
                Ok("errors qpdf named".to_string())
            }
        }
        "soffice" => {
            let d = file.parent().ok_or_else(|| format!("{}: no parent", file.display()))?;
            let made = soffice_convert(file, "pdf", d)?;
            let size = std::fs::metadata(&made).map_err(|e| format!("{}: {e}", made.display()))?.len();
            if size == 0 {
                return Err("LibreOffice wrote an empty pdf".to_string());
            }
            Ok("pdf".to_string())
        }
        "ffprobe" => {
            let out = Command::new("ffprobe")
                .args(["-v", "error", "-show_entries", "format=format_name", "-of", "csv=p=0"])
                .arg(file)
                .output()
                .map_err(|e| format!("running ffprobe: {e}"))?;
            if !out.status.success() {
                return Err(format!("ffprobe refused it: {}", String::from_utf8_lossy(&out.stderr).trim()));
            }
            let answer = String::from_utf8_lossy(&out.stdout);
            Ok(answer.trim().trim_matches('"').to_string())
        }
        other => Err(format!("`{other}` is not a reader this check knows")),
    }
}

/// no-claim: a subprocess wrapper around one program, whose exit code is the answer.
fn run_python(script: &str, what: &str) -> Result<(), String> {
    let out = Command::new("python3").arg("-c").arg(script).output().map_err(|e| format!("running python3: {e}"))?;
    if out.status.success() {
        Ok(())
    } else {
        Err(format!("{what}: {}", String::from_utf8_lossy(&out.stderr).trim()))
    }
}

/// no-claim: a subprocess wrapper around LibreOffice, and the path it wrote is the answer.
fn soffice_convert(file: &Path, to: &str, dir: &Path) -> Result<PathBuf, String> {
    let profile = std::env::temp_dir().join("sigha-outside-lo-profile");
    let out = Command::new("soffice")
        .arg("--headless")
        .arg(format!("-env:UserInstallation=file://{}", profile.display()))
        .arg("--convert-to")
        .arg(to)
        .arg("--outdir")
        .arg(dir)
        .arg(file)
        .output()
        .map_err(|e| format!("running soffice: {e}"))?;
    if !out.status.success() {
        return Err(format!("LibreOffice refused it: {}", String::from_utf8_lossy(&out.stderr).trim()));
    }
    let stem = file.file_stem().ok_or_else(|| format!("{}: no stem", file.display()))?;
    let made = dir.join(format!("{}.{to}", stem.to_string_lossy()));
    if !made.exists() {
        return Err(format!("LibreOffice said it converted and {} is not there", made.display()));
    }
    Ok(made)
}
