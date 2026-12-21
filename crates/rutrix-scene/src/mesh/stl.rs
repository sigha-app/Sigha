//! STL: the binary and the text form of the format, read and written.
//!
//! The binary form keeps a triangle count in four bytes at offset 80. That header
//! is a claim, not a source of trust: nothing in the format makes a writer state
//! a count that matches the facets behind it, and files in the wild state one
//! that does not. What makes the number safe to act on is the reader, not the
//! file - `read` takes the binary path only when `84 + 50 * count == len`, so a
//! header that disagrees with the length of the file it is in is refused with the
//! count named, and the count the reader acts on is the one the length implies.
//! The measurement behind that sentence is in
//! `crates/rutrix-scene/tests/stl_declared_count.rs`, and the row it feeds is the
//! `described` one in `gates/contracts.tsv`.

use crate::mesh::loss::Kind;
use crate::mesh::*;
use std::collections::HashMap;

struct Builder {
    mesh: Mesh,
    weld: HashMap<[u64; 3], u32>,
    normals: Vec<[Vec3; 3]>,
    zero_normals: usize,
}

impl Builder {
    fn new(f: Format) -> Builder {
        Builder { mesh: Mesh::new(Convention::of(f)), weld: HashMap::new(), normals: vec![], zero_normals: 0 }
    }
    fn vertex(&mut self, p: Vec3) -> u32 {
        let positions = &mut self.mesh.positions;
        *self.weld.entry(key(p)).or_insert_with(|| {
            positions.push([p[0] + 0.0, p[1] + 0.0, p[2] + 0.0]);
            (positions.len() - 1) as u32
        })
    }
    fn facet(&mut self, n: Vec3, v: [Vec3; 3]) {
        let idx = [self.vertex(v[0]), self.vertex(v[1]), self.vertex(v[2])];
        self.mesh.triangles.push(idx);
        let n = match normalize(n) {
            Some(n) => n,
            None => {
                self.zero_normals += 1;
                normalize(cross(sub(v[1], v[0]), sub(v[2], v[0]))).unwrap_or([0.0; 3])
            }
        };
        self.normals.push([n, n, n]);
    }
    fn finish(mut self, mut report: Report, format: &'static str) -> Result<(Mesh, Report), Error> {
        if self.zero_normals > 0 {
            report.note("stl.zero_normals", format!("{} facets had a zero or missing normal; computed from winding", self.zero_normals));
        }
        self.mesh.corner_normals = Some(self.normals);
        finish(self.mesh, report, format)
    }
}

/// The little-endian triangle count a binary STL keeps at byte 80, or `None`
/// when the file does not reach that far.
///
/// The record for this one is a `described` row in `gates/contracts.tsv`: the
/// count stated here is measured against the count the reader produces, on every
/// STL the tree holds and on a header rewritten to a lie, by
/// `crates/rutrix-scene/tests/stl_declared_count.rs`.
fn declared_count(bytes: &[u8]) -> Option<u64> {
    let field = bytes.get(80..84)?;
    let four: [u8; 4] = field.try_into().ok()?;
    Some(u32::from_le_bytes(four) as u64)
}

pub fn read(bytes: &[u8]) -> Result<(Mesh, Report), Error> {
    if bytes.is_empty() {
        return Err(Error::malformed("STL", "byte 0", "empty file"));
    }
    let declared = declared_count(bytes);
    if let Some(count) = declared.filter(|&c| 84 + 50 * c == bytes.len() as u64) {
        return read_binary(bytes, count as usize);
    }
    let head = String::from_utf8_lossy(bytes.get(..512).unwrap_or(bytes)).trim_start_matches('\u{feff}').trim_start().to_ascii_lowercase();
    if head.starts_with("solid") {
        let text = String::from_utf8_lossy(bytes);
        let lc = text.to_ascii_lowercase();
        if lc.contains("facet") || lc.contains("endsolid") || bytes.len() < 84 {
            return read_ascii(&text);
        }
    }
    if let Some(count) = declared {
        return Err(Error::malformed(
            "STL binary",
            "byte 80",
            format!("header declares {} triangles = {} bytes, file is {} bytes (truncated or has trailing data)", count, 84 + 50 * count, bytes.len()),
        ));
    }
    Err(Error::malformed("STL", "byte 0", format!("{} bytes is too short for binary STL (84 minimum) and the content is not ASCII STL", bytes.len())))
}

fn f32_at(b: &[u8], o: usize) -> Option<f64> {
    rutrix_base::law!(limits, unclassified);
    let at: [u8; 4] = b.get(o..o.checked_add(4)?)?.try_into().ok()?;
    Some(f32::from_le_bytes(at) as f64)
}

fn read_binary(bytes: &[u8], count: usize) -> Result<(Mesh, Report), Error> {
    let mut b = Builder::new(Format::StlBinary);
    let mut report = Report::new(b.mesh.convention);
    let mut attr_facets = 0usize;
    for i in 0..count {
        let o = 84 + i * 50;
        let mut v = [0f64; 12];
        for (k, x) in v.iter_mut().enumerate() {
            let at = o + k * 4;
            *x = f32_at(bytes, at).ok_or_else(|| {
                Error::malformed("STL binary", format!("byte {}", at), "facet record is shorter than 50 bytes")
            })?;
            if !x.is_finite() {
                return Err(Error::NonFinite { format: "STL binary", location: format!("byte {}", at) });
            }
        }
        let attrs = bytes.get(o + 48..o + 50).ok_or_else(|| {
            Error::malformed("STL binary", format!("byte {}", o + 48), "facet record is shorter than 50 bytes")
        })?;
        if attrs.iter().any(|&x| x != 0) {
            attr_facets += 1;
        }
        b.facet([v[0], v[1], v[2]], [[v[3], v[4], v[5]], [v[6], v[7], v[8]], [v[9], v[10], v[11]]]);
    }
    if attr_facets > 0 {
        report.loss(
            "stl.attribute_bytes",
            Kind::FacetAttributeBytes,
            attr_facets * 2,
            "per-facet attribute bytes are non-zero (often vendor colour) and were ignored".into(),
        );
    }
    if count > 0 {
        
        let name = String::from_utf8_lossy(bytes.get(..80).unwrap_or(bytes)).trim_matches(|c: char| c == '\0' || c.is_whitespace()).to_string();
        b.mesh.parts.push(Part { name, first_triangle: 0, triangle_count: count });
    }
    b.finish(report, "STL binary")
}

fn num(tok: &str, line: usize) -> Result<f64, Error> {
    match tok.parse::<f64>() {
        Ok(x) if x.is_finite() => Ok(x),
        Ok(_) => Err(Error::NonFinite { format: "STL ASCII", location: format!("line {}", line) }),
        Err(_) => Err(Error::malformed("STL ASCII", format!("line {}", line), format!("expected a number, found '{}'", tok))),
    }
}

fn vec3(toks: &[&str], line: usize) -> Result<Vec3, Error> {
    if toks.len() != 3 {
        return Err(Error::malformed("STL ASCII", format!("line {}", line), format!("expected 3 numbers, found {}", toks.len())));
    }
    let [a, b, c] = toks else {
        return Err(Error::malformed("STL ASCII", format!("line {}", line), format!("expected 3 numbers, found {}", toks.len())));
    };
    Ok([num(a, line)?, num(b, line)?, num(c, line)?])
}

fn read_ascii(text: &str) -> Result<(Mesh, Report), Error> {
    let mut b = Builder::new(Format::StlAscii);
    let report = Report::new(b.mesh.convention);
    #[derive(PartialEq)]
    enum S {
        Out,
        Solid,
        Facet,
        Loop,
        Closed,
    }
    let mut st = S::Out;
    let (mut normal, mut verts) = ([0.0; 3], Vec::<Vec3>::new());
    let (mut name, mut first) = (String::new(), 0usize);
    for (ln, raw) in text.trim_start_matches('\u{feff}').lines().enumerate() {
        let ln = ln + 1;
        let l = raw.trim();
        if l.is_empty() {
            continue;
        }
        let toks: Vec<&str> = l.split_whitespace().collect();
        // The keyword and the rest of the line, with an empty line handled by
        // the absence of a keyword rather than by an index into nothing.
        let Some((kw, rest)) = toks.split_first() else {
            continue;
        };
        let kw = kw.to_ascii_lowercase();
        let bad = |exp: &str| Error::malformed("STL ASCII", format!("line {}", ln), format!("expected {}, found '{}'", exp, kw));
        match (&st, kw.as_str()) {
            (S::Out, "solid") => {
                name = l.get(5..).unwrap_or("").trim().to_string();
                first = b.mesh.triangles.len();
                st = S::Solid;
            }
            (S::Out, _) => return Err(bad("solid")),
            (S::Solid, "facet") => {
                let [_, second, args @ ..] = rest else {
                    return Err(bad("'facet normal'"));
                };
                if !second.eq_ignore_ascii_case("normal") {
                    return Err(bad("'facet normal'"));
                }
                normal = vec3(args, ln)?;
                verts.clear();
                st = S::Facet;
            }
            (S::Solid, "endsolid") => {
                let n = b.mesh.triangles.len() - first;
                b.mesh.parts.push(Part { name: name.clone(), first_triangle: first, triangle_count: n });
                st = S::Out;
            }
            (S::Solid, _) => return Err(bad("'facet' or 'endsolid'")),
            (S::Facet, "outer") => {
                let [_, second] = rest else {
                    return Err(bad("'outer loop'"));
                };
                if !second.eq_ignore_ascii_case("loop") {
                    return Err(bad("'outer loop'"));
                }
                st = S::Loop;
            }
            (S::Facet, _) => return Err(bad("'outer loop'")),
            (S::Loop, "vertex") => verts.push(vec3(rest, ln)?),
            (S::Loop, "endloop") => {
                // The three corners of the facet, taken as a pattern so a facet
                // that does not have exactly three is the error it always was.
                let [v0, v1, v2] = verts.as_slice() else {
                    return Err(Error::malformed("STL ASCII", format!("line {}", ln), format!("facet has {} vertices, expected 3", verts.len())));
                };
                b.facet(normal, [*v0, *v1, *v2]);
                verts.clear();
                st = S::Closed;
            }
            (S::Closed, "endfacet") => st = S::Solid,
            (S::Closed, _) => return Err(bad("'endfacet'")),
            (S::Loop, _) => return Err(bad("'vertex' or 'endloop'")),
        }
    }
    match st {
        S::Out => {}
        _ => return Err(Error::malformed("STL ASCII", "end of file", "expected 'endsolid'")),
    }
    if b.mesh.triangles.is_empty() && b.mesh.parts.is_empty() {
        return Err(Error::malformed("STL ASCII", "end of file", "no 'solid' found"));
    }
    b.finish(report, "STL ASCII")
}

fn facet_normals(mesh: &Mesh, report: &mut Report) -> Vec<Vec3> {
    let mut computed = 0usize;
    let mut averaged = 0usize;
    let out = (0..mesh.triangles.len())
        .map(|t| match mesh.corner_normals.as_ref().and_then(|n| n.get(t)) {
            Some(&c) => {
                if len(cross(c[0], c[1])) > 1e-9 || len(cross(c[0], c[2])) > 1e-9 {
                    averaged += 1;
                }
                normalize([c[0][0] + c[1][0] + c[2][0], c[0][1] + c[1][1] + c[2][1], c[0][2] + c[1][2] + c[2][2]]).unwrap_or([0.0; 3])
            }
            None => {
                computed += 1;
                mesh.winding_normal(t).unwrap_or([0.0; 3])
            }
        })
        .collect();
    if computed > 0 {
        report.note("stl.normals_computed", format!("input had no normals; {} facet normals computed from counter-clockwise winding", computed));
    }
    if averaged > 0 {
        report.loss(
            "stl.vertex_normals_averaged",
            Kind::PerCornerNormalsAveraged,
            averaged,
            "STL holds one normal per facet; differing per-vertex normals were averaged into facet normals".into(),
        );
    }
    out
}

fn header(mesh: &Mesh) -> String {
    let c = Convention::of(Format::StlBinary);
    let _ = mesh;
    format!("mesh_convert STL; {}", c.statement())
}

pub fn write_binary(mesh: &Mesh) -> Result<Written, Error> {
    mesh.validate("STL")?;
    let mut report = Report::new(Convention::of(Format::StlBinary));
    writer_convention_note(&mut report, mesh.convention, Format::StlBinary);
    // Parts without a name have no name to lose; the model decides which those
    // are, so both writers read one predicate rather than keeping a copy each.
    let named_parts = mesh.named_parts();
    if named_parts > 0 {
        report.loss(
            "stl.part_names",
            Kind::PartNames,
            named_parts,
            format!(
                "binary STL has no name field, so the {} part name(s) were dropped and the triangles are written as one flat list",
                named_parts
            ),
        );
    }
    let normals = facet_normals(mesh, &mut report);
    let mut out = Vec::with_capacity(84 + 50 * mesh.triangles.len());
    let mut h = header(mesh).into_bytes();
    h.resize(80, 0);
    out.extend_from_slice(&h);
    out.extend_from_slice(&(mesh.triangles.len() as u32).to_le_bytes());
    for (t, n) in normals.iter().enumerate() {
        for x in n {
            out.extend_from_slice(&(*x as f32).to_le_bytes());
        }
        for c in mesh.corners(t) {
            for x in c {
                out.extend_from_slice(&(x as f32).to_le_bytes());
            }
        }
        out.extend_from_slice(&[0, 0]);
    }
    report.loss(
        "stl.f32",
        Kind::Precision,
        mesh.triangles.len() * 9,
        "binary STL stores f32; coordinates were rounded to f32 (relative error about 6e-8)".into(),
    );
    Ok(Written { bytes: out, report })
}

fn sanitize(s: &str) -> String {
    s.chars().map(|c| if c.is_control() { ' ' } else { c }).collect::<String>().trim().to_string()
}

pub fn write_ascii(mesh: &Mesh) -> Result<Written, Error> {
    mesh.validate("STL")?;
    let mut report = Report::new(Convention::of(Format::StlAscii));
    writer_convention_note(&mut report, mesh.convention, Format::StlAscii);
    let normals = facet_normals(mesh, &mut report);
    let mut s = String::new();
    for p in mesh.effective_parts() {
        s.push_str(&format!("solid {}\n", sanitize(&p.name)));
        for t in p.first_triangle..p.first_triangle + p.triangle_count {
            let Some(&n) = normals.get(t) else { continue };
            s.push_str(&format!("facet normal {:e} {:e} {:e}\n outer loop\n", n[0], n[1], n[2]));
            for c in mesh.corners(t) {
                s.push_str(&format!("  vertex {:e} {:e} {:e}\n", c[0], c[1], c[2]));
            }
            s.push_str(" endloop\nendfacet\n");
        }
        s.push_str(&format!("endsolid {}\n", sanitize(&p.name)));
    }
    Ok(Written { bytes: s.into_bytes(), report })
}
