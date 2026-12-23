//! `cargo xtask library-page`: every entry in the library, on one page.
//!
//! The owner has asked for this page repeatedly: every theorem the library holds,
//! with the statement as the kernel prints it, the steps it costs, the note that
//! says where the statement came from, and the area it belongs to. One page, so a
//! reader can see the whole library at once instead of reading the proofs file.
//!
//! Two things the page must not do.
//!
//! It must not state a cost it did not measure. Every row is the entry run through
//! `kernel::run_script`, and the number in the row is that theorem's own
//! `kernel_steps`. The column is called `Thm::steps` on the page itself, in the
//! paragraph above the tables, because there is no counter for distinct steps in
//! this tree and a reader who ranks routes by distinct steps has to be told that
//! this number is not that one.
//!
//! And it must not go stale silently. `--check` runs every entry, refuses one that
//! does not build, refuses a step count that disagrees with the entry's own
//! `state:` line, and refuses an entry that no area claims - so a new entry that
//! nobody classified is red rather than filed under the wrong heading. That check
//! is in `cargo xtask tables`, which every pull request runs.
//!
//! The page itself is written to `target/docs/library.md` and not committed, for
//! the reason `gates/generated.tsv` gives: a file that is a function of the tree is
//! a file every branch rewrites, and every branch then conflicts on it.

use std::path::Path;

/// The areas, and the entry-name prefixes that belong to each.
///
/// First match wins, so a narrower prefix comes before a wider one that would also
/// catch it. There is no fallback: an entry no prefix claims fails `--check`,
/// because a heading that swallows everything is not a classification.
const AREAS: &[(&str, &[&str])] = &[
    (
        "The model's arithmetic",
        &[
            "lm_",
            "rope_",
            "rmsnorm_",
            "q4_",
            "rutrix_",
            "widening_",
            "signed_coordinate_",
            "least_of_three_norms_at_one",
            "sum_bias_add_at_128",
            "sum_common_denominator_at_32",
            "sum_composed_summand_step",
        ],
    ),
    (
        "Sums over a range",
        &[
            "sum_",
            "sumR_",
            "rsum_",
            "total_",
            "iterate_add",
            "division_by_a_successor",
            "p_index_comm",
        ],
    ),
    (
        "Doubling, the butterfly and the tail",
        &["dbl_", "butterfly_", "tail_", "periodic_point_of_repeat"],
    ),
    (
        "Logic",
        &["de_morgan_", "logic_gates_", "zhegalkin_", "comp_three_functions"],
    ),
    ("Pairing", &["pairing_"]),
    (
        "Dual numbers and jets",
        &["dual3_"],
    ),
    (
        "Determinants and the wedge",
        &["det_antisymmetry", "wedge_"],
    ),
    (
        "Covering and the hexagon",
        &["hex_", "four_mu_sq_"],
    ),
    (
        "Real",
        &["real_", "seq_"],
    ),
    (
        "Refutation",
        &["refute_", "no_cube_is_two"],
    ),
    ("Calculus", &["derivation_", "fundamental_theorem"]),
    ("Finite fields", &["gf2_", "gf7_"]),
    ("Tropical", &["tropical_"]),
    (
        "Eisenstein and Gaussian integers",
        &["eis_prime_", "eisenstein_", "gaussian_", "three_square_"],
    ),
    (
        "Number theory",
        &[
            "two_squares_",
            "circle_radius_",
            "circle_scale",
            "circle_ring_",
            "circle_gap_",
            "two_is_prime",
            "four_norm",
            "mixed_form_two_squares",
            "pythagoras_parametrisation",
            "power_unique_at_an_exponent",
            "divisors_of_four",
            "bezout_",
            "gcd_",
            "gcd_bezout_",
            "order_preserved_by_addition",
            "min_exists",
            "even_or_odd",
            "no_descending_divisors",
            "common_gap",
            "signed_residue_parts",
            "signed_pair_norm",
            "signed_pair_product",
            "signed_pair_norm_at_shift",
            "reduced_form_",
        ],
    ),
    (
        "Algebra",
        &["det2_", "det3_", "adj2_", "adj3_", "p1_"],
    ),
    (
        "Linear algebra",
        &[
            "kronecker_",
            "strassen_",
            "matrix_product_",
            "det_2x2",
            "plucker_",
            "gauss_reduction",
            "grassmann_",
            "clifford_",
            "exterior_",
            "elimination_two_equations",
            "elimination_three_equations",
            "tdet2_",
        ],
    ),
    (
        "Trigonometry",
        &["sine_addition", "tangent_addition", "circle_parametrisation"],
    ),
    (
        "Geometry",
        &[
            "area_",
            "shoelace_",
            "hexagon_",
            "corner_",
            "rotation_",
            "edge_",
            "covering_",
            "normz_",
            "region_",
            "rhombus_",
            "parallelogram_",
            "doubled_area_row",
            "doubled_by_strong_induction",
            "volume_",
            "pythagoras",
            "three_quarters_squares",
            "square_bound_pair",
            "square_pair_bound",
            "linear_bound",
            "proportionality_symmetry",
        ],
    ),
    (
        "Division",
        &["divmod_", "euclidean_division", "remainder_under_two", "div_neg", "signed_division", "signed_pair_norm_bound", "common_divisor_", "sqrt_", "remainder_product_bound"],
    ),
    (
        "Rationals",
        &["q_pos_", "q_signed_", "q_ord_"],
    ),
    (
        "Logic",
        &["and_intro", "or_elim", "case_split", "zero_or_succ", "induction", "archimedean"],
    ),
    (
        "Order and induction",
        &[
            "int_",
            "le_",
            "eq_of_",
            "descent_",
            "divides_",
            "triangle_",
            "square_zero",
            "sum_of_squares_zero",
            "am_gm_",
            "sum_two_zero",
            "cancel_common_sum",
            "sum_zero_",
            "prod_of_",
            "prodf_",
            "wilson_",
            "dimension_law_",
            "lagrange_",
            "gram_det_",
            "sum_of_",
            "fact_of_",
            "sum_pointwise",
            "in_",
            "three_candidates_",
            "bound_assumed_",
            "nat_trichotomy",
            "five_translates_",
            "rectangular_cover_",
            "four_norm_",
            "nine_fourths_",
            "add_monotone",
            "mul_monotone",
            "sharp_bound_attained",
            "gcd_step",
            "least_step2",
            "prime_of_least",
            "prime_divisor",
            "determination",
            "bezout_nat",
            "dvd_trans",
            "search",
            "dvd_sq_prime",
            "prime_dvd_one",
            "no_small_divisor",
            "no_multiple_below",
            "lt_mul_right",
            "remainder_below",
            "divides_of_",
            "euclid_",
            "dvd_dec",
            "composite_",
            "proper_divisor_",
            "not_prime_implies_composite_given_decision",
            "min_",
            "max2_",
            "min3_",
        ],
    ),
    (
        "Growth",
        &["bigo_", "littleo_"],
    ),
    (
        "Arithmetic",
        &[
            "01_", "02_", "03_", "06_", "07_", "09_", "10_", "11_", "12_", "14_", "15_", "16_", "17_",
            "18_", "19_", "20_", "171_", "172_", "173_", "174_", "175_", "176_", "177_", "178_", "179_", "180_", "181_", "182_", "add_", "mul_", "succ_", "zero_times", "pow_", "sub_", "z_", "two_",
            "r1_", "norm_", "distrib_right", "cancel_common_summand_right", "route_c", "rewrite_inside_a_product", "norm_witness",
        ],
    ),
];

/// One entry: its name, the proof text, the note it carries, and the steps its own
/// `state:` line claims.
struct Entry {
    name: String,
    body: String,
    source: Option<String>,
    stated_steps: Option<usize>,
    /// Whether the entry asked for the layer. An entry that did runs in
    /// `Env::nat_with_layer()`; every entry that did not runs in `Env::nat()`, which
    /// is the environment the twenty-four rules live in.
    layer: bool,
}

fn entries(text: &str) -> Vec<Entry> {
    let mut out: Vec<Entry> = Vec::new();
    let mut current: Option<Entry> = None;
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("=== ") {
            if let Some(entry) = current.take() {
                out.push(entry);
            }
            current = Some(Entry {
                name: rest.trim().to_string(),
                body: String::new(),
                source: None,
                stated_steps: None,
                layer: false,
            });
            continue;
        }
        let Some(entry) = current.as_mut() else { continue };
        if let Some(note) = line.strip_prefix("source: ") {
            entry.source = Some(note.trim().to_string());
            continue;
        }
        if let Some(state) = line.strip_prefix("state: ") {
            entry.stated_steps = state
                .split_whitespace()
                .find_map(|w| w.strip_prefix("steps="))
                .and_then(|v| v.parse().ok());
            continue;
        }
        if line.starts_with("why: ") {
            continue;
        }
        if line.trim() == "layer: on" {
            entry.layer = true;
            continue;
        }
        if burhan::library::is_header_line(line) {
            continue;
        }
        entry.body.push_str(line);
        entry.body.push('\n');
    }
    if let Some(entry) = current.take() {
        out.push(entry);
    }
    out
}

fn area_of(name: &str) -> Option<&'static str> {
    for (area, prefixes) in AREAS {
        for prefix in *prefixes {
            if name.starts_with(prefix) {
                return Some(area);
            }
        }
    }
    None
}

/// The entry count the proofs file states in its own header, so the page's first
/// line can be checked against the entries that are actually there.
fn header_count(text: &str) -> Option<usize> {
    for line in text.lines() {
        let Some(rest) = line.strip_prefix("# ") else { continue };
        let Some(rest) = rest.strip_suffix(" entries.") else { continue };
        if let Ok(n) = rest.parse() {
            return Some(n);
        }
    }
    None
}

fn cell(text: &str) -> String {
    text.replace('|', "\\|").replace('\n', " ")
}

/// The page, as text.
fn page(entries: &[Entry], rows: &[(String, String, usize, Option<String>)]) -> String {
    let mut out = String::new();
    out.push_str("# The library\n\n");
    out.push_str(&format!(
        "{} entries, generated by `cargo xtask library-page` from `crates/burhan/library.proofs`. \
         Each row is the entry run through the kernel: the statement is the goal the kernel \
         proves, and the number is `Thm::steps`, the kernel rule applications that proof cost.\n\n",
        entries.len()
    ));
    out.push_str(
        "`Thm::steps` is not a count of distinct steps. This tree has no counter for those, so \
         two rows that share a subderivation each pay for it in full, and the column cannot be \
         added up into a measure of how much of the library is shared work.\n",
    );
    for (area, _) in AREAS {
        let mut in_area: Vec<&(String, String, usize, Option<String>)> = rows
            .iter()
            .filter(|row| area_of(&row.0).map(|a| a == *area).unwrap_or(false))
            .collect();
        if in_area.is_empty() {
            continue;
        }
        in_area.sort_by(|a, b| a.0.cmp(&b.0));
        out.push_str(&format!(
            "\n## {area}\n\n| entry | statement | steps | where the statement came from |\n| --- | --- | --- | --- |\n"
        ));
        for (name, statement, steps, source) in in_area {
            let source = source.clone().unwrap_or_else(|| "-".to_string());
            out.push_str(&format!(
                "| `{}` | `{}` | {} | {} |\n",
                name,
                cell(statement),
                steps,
                cell(&source)
            ));
        }
    }
    out
}

pub fn run(args: &[String]) -> i32 {
    let mut check = false;
    for arg in args {
        match arg.as_str() {
            "--check" => check = true,
            "--help" | "-h" => {
                eprintln!("cargo xtask library-page [--check]   every entry, on one page");
                return 2;
            }
            other => {
                eprintln!("library-page: unknown argument `{other}`");
                return 2;
            }
        }
    }
    let Some(root) = crate::repo_root() else {
        eprintln!("library-page: not inside the repository");
        return 2;
    };
    let path = root.join("crates/burhan/library.proofs");
    let text = match std::fs::read_to_string(&path) {
        Ok(text) => text,
        Err(e) => {
            eprintln!("library-page: cannot read {}: {e}", path.display());
            return 2;
        }
    };
    let entries = entries(&text);
    if entries.is_empty() {
        eprintln!("library-page: {} holds no entries", path.display());
        return 2;
    }
    if let Some(stated) = header_count(&text) {
        if stated != entries.len() {
            eprintln!(
                "library-page: the file says {stated} entries and {} are there",
                entries.len()
            );
            return 1;
        }
    }
    let base = burhan::kernel::Env::nat();
    let layered = burhan::kernel::Env::nat_with_layer();
    let mut rows: Vec<(String, String, usize, Option<String>)> = Vec::new();
    let mut failures: Vec<String> = Vec::new();
    for entry in &entries {
        let Some(area) = area_of(&entry.name) else {
            failures.push(format!(
                "{}: no area claims this entry; add its prefix to AREAS in this file",
                entry.name
            ));
            continue;
        };
        let _ = area;
        let env = if entry.layer { &layered } else { &base };
        let theorem = match burhan::kernel::run_script(env, &entry.body) {
            Ok(theorem) => theorem,
            Err(e) => {
                failures.push(format!("{}: the steps do not build a theorem: {e}", entry.name));
                continue;
            }
        };
        let measured = theorem.measure_line();
        let steps: usize = measured
            .split_whitespace()
            .find_map(|w| w.strip_prefix("kernel_steps="))
            .and_then(|v| v.parse().ok())
            .unwrap_or(0);
        if let Some(stated) = entry.stated_steps {
            if stated != steps {
                failures.push(format!(
                    "{}: the entry says steps={stated} and the proof costs steps={steps}",
                    entry.name
                ));
            }
        }
        rows.push((
            entry.name.clone(),
            burhan::show::show(theorem.concl()),
            steps,
            entry.source.clone(),
        ));
    }
    if !failures.is_empty() {
        for failure in &failures {
            eprintln!("library-page: {failure}");
        }
        eprintln!("library-page: {} of {} entries red", failures.len(), entries.len());
        return 1;
    }
    let page = page(&entries, &rows);
    if check {
        println!(
            "library-page: {} entries, {} areas, every row measured and classified",
            rows.len(),
            AREAS
                .iter()
                .filter(|(area, _)| rows.iter().any(|r| area_of(&r.0) == Some(*area)))
                .count()
        );
        return 0;
    }
    let out = root.join("target/docs/library.md");
    if let Some(dir) = out.parent() {
        if let Err(e) = std::fs::create_dir_all(dir) {
            eprintln!("library-page: cannot make {}: {e}", dir.display());
            return 2;
        }
    }
    if let Err(e) = std::fs::write(&out, &page) {
        eprintln!("library-page: cannot write {}: {e}", out.display());
        return 2;
    }
    println!(
        "library-page: {} entries written to {}",
        rows.len(),
        out.display()
    );
    0
}

/// Kept out of the tests: the page is a document, and what has to hold is that
/// every entry is classified and every cost is measured, which `--check` answers.
#[allow(dead_code)]
fn unused(_: &Path) {}
