//! `growth`: how a function's cost moves when one named parameter grows.
//!
//! A budget says a run is too slow on this machine. It cannot say whether the
//! cost is linear, quadratic or worse, because a budget is one number and growth
//! is a shape. This command measures the shape: the same function at four sizes,
//! the ratio between consecutive sizes, and the slope of `log cost / log size`
//! where a ratio alone leaves room for doubt.
//!
//! What a row has to carry, and why each is a refusal rather than a default:
//!
//! - **A named parameter.** `sizes: 64,128,256,512` says nothing about what 64
//!   is. A row without the name of the thing that grows is a ratio nobody can
//!   act on, so a row with an empty parameter is refused before anything runs.
//! - **Four sizes at least.** Two points are a line through anything. Three can
//!   hide a bend. Four is the smallest number that shows the bend moving, and
//!   the check refuses a row with fewer.
//! - **A ratio, not a time.** The time is what the machine did; the ratio is what
//!   the algorithm does. Both are printed, and the verdict is read off the ratio.
//! - **A limit in the row.** `~2` is linear and `~4` is quadratic, and which one
//!   a row is allowed to be is a decision about that function, so the number is
//!   written beside the row and the check fails when the ratio passes it.
//! - **A verdict only from the last pair.** The cost of setting up a run is
//!   constant, so at small sizes it is most of the number: the same family can
//!   read 3.97 between the first two sizes and 2.25 between the last two. A slope
//!   read off the small end is the setup talking, and the row says so instead of
//!   calling a quadratic an exponential.
//! - **Steps for a proof, never time.** A kernel step count is the same on every
//!   machine and every run, so a proof's growth is a fact about the proof. A
//!   proof measured in milliseconds is a measurement of the box.
//!
//! usage:
//!   cargo xtask growth            measure every row and print it
//!   cargo xtask growth --check    fail a row whose ratio passes its limit
//!
//! It reads the binaries a row names from the tree's own `target/`, so
//! `CARGO_TARGET_DIR` does not move them: `cargo build -p burhan --bin burhan-prove`
//! with the variable unset before the check, as `casts` does for clippy.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

const ROWS: &str = "gates/growth/rows.tsv";

/// One row: a function, the parameter that grows, and what the row refuses.
#[derive(Debug, Clone)]
struct Row {
    function: String,
    parameter: String,
    kind: Kind,
    /// How the equation is arrived at: measured, derived from a recurrence, or
    /// proven in the tree.
    state: State,
    /// The recurrence for `derived`, the theorem for `proven`, `-` for `fitted`.
    extra: String,
    /// The sizes the equation is fitted to.
    sizes: Vec<u64>,
    /// The size the equation is checked at, and never fitted to.
    check: u64,
    repeats: usize,
    /// The slope the row refuses to pass: the limit is on the growth, not on the
    /// equation, because an equation describes and a slope refuses.
    limit_slope: f64,
    driver: String,
}

/// How a row's equation is arrived at. The three are different claims and the row
/// says which one it is making:
///
/// - `fitted`: a form from the library was fitted to the measurement, and it is a
///   description of the range and nothing more.
/// - `derived`: the row states a recurrence the code follows, the closed form
///   follows from it, and the measurement is what the derivation is checked
///   against. The equation is a consequence, not a curve drawn through points.
/// - `proven`: the equation is a theorem in the tree, proven by induction over
///   the numeral the parameter counts. A row that says `proven` and cannot find
///   its theorem fails, so a proof that is deleted takes the row with it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum State {
    Fitted,
    Derived,
    Proven,
}

impl State {
    fn word(self) -> &'static str {
        match self {
            State::Fitted => "fitted",
            State::Derived => "derived",
            State::Proven => "proven",
        }
    }
}

/// The shape a row's cost has, when a form from the library describes it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Form {
    Linear,
    Log,
    NLogN,
    Quadratic,
    Power,
}

/// The library, in the order a passing form is preferred: the simplest shape that
/// fits is the description, and a form is never chosen because it is the nearest
/// one. A form that does not pass both tests is not a description of the row.
const LIBRARY: [Form; 5] = [Form::Linear, Form::Log, Form::NLogN, Form::Quadratic, Form::Power];

/// How far the equation may be from a point it was fitted to, as a fraction of
/// the measurement. A form that cannot stay this close to its own data is not
/// describing it.
const RESIDUAL_TOLERANCE: f64 = 0.08;

impl Form {
    fn word(self) -> &'static str {
        match self {
            Form::Linear => "a*n+b",
            Form::Log => "a*ln(n)+b",
            Form::NLogN => "a*n*ln(n)+b",
            Form::Quadratic => "a*n^2+b*n+c",
            Form::Power => "a*n^p",
        }
    }
}

/// How far the equation may be off at the size it was not fitted to. A model is a
/// description of a range, so a size inside that range has to land near it; past
/// this, the model describes the sizes it was fitted to and nothing more.
const CHECK_TOLERANCE: f64 = 0.15;

/// What the row measures.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Kind {
    /// The kernel's step count: fixed, machine-independent.
    Steps,
    /// Wall time in milliseconds: the machine moves it, so it is repeated.
    Ms,
}

impl Kind {
    fn word(self) -> &'static str {
        match self {
            Kind::Steps => "steps",
            Kind::Ms => "ms",
        }
    }
}

/// What one size cost.
struct Point {
    size: u64,
    cost: f64,
}

pub fn run(args: &[String]) -> i32 {
    let mut is_check = false;
    for a in args {
        match a.as_str() {
            "--check" => is_check = true,
            other => {
                eprintln!("xtask growth: unknown argument `{other}`");
                return 2;
            }
        }
    }
    let root = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let rows = match read_rows(&root.join(ROWS)) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("growth: {e}");
            return 2;
        }
    };
    if rows.is_empty() {
        eprintln!("growth: {ROWS} has no rows, and a growth check with nothing in it measures nothing");
        return 2;
    }
    let mut failures: Vec<String> = Vec::new();
    for row in &rows {
        let (points, check) = match measure(&root, row) {
            Ok(p) => p,
            Err(e) => {
                failures.push(format!("{}: {e}", row.function));
                continue;
            }
        };
        let report = judge(&root, row, &points, &check);
        println!("{report}");
        if let Some(why) = report.failure(is_check) {
            failures.push(format!("{}: {why}", row.function));
        }
    }
    let (mut n_fit, mut n_der, mut n_pro) = (0usize, 0usize, 0usize);
    for row in &rows {
        match row.state {
            State::Fitted => n_fit += 1,
            State::Derived => n_der += 1,
            State::Proven => n_pro += 1,
        }
    }
    if failures.is_empty() {
        println!(
            "growth: {} rows (fitted {n_fit}, derived {n_der}, proven {n_pro}), 0 over their limit",
            rows.len()
        );
        if n_pro == 0 {
            println!(
                "growth: no proven row: no theorem for a kernel step count exists in the tree for these drivers, so there is nothing a proven row could point at. The proven path is held by the failure it produces when its theorem is gone, not by a row."
            );
        }
        return 0;
    }
    for f in &failures {
        eprintln!("growth: {f}");
    }
    eprintln!("growth: {} failure(s)", failures.len());
    1
}

/// One row's numbers, and the words the verdict is made of.
struct Report {
    function: String,
    parameter: String,
    kind: &'static str,
    state: &'static str,
    form: String,
    /// For a derived row, the recurrence and where the relation was read from.
    source: String,
    coefficients: String,
    sizes: String,
    costs: String,
    residuals: String,
    ratios: Vec<f64>,
    slopes: Vec<f64>,
    check: String,
    check_off: f64,
    limit: f64,
    verdict: &'static str,
    note: String,
}

impl Report {
    /// Whether this report is a failure, given whether the run is a check.
    fn failure(&self, check: bool) -> Option<String> {
        // No form is a failure, not a gap. A row that could not be described is
        // exactly the row a person must look at, and the nearest form is not a
        // description - so `none` is refused here and never falls through to the
        // slope check with a made-up equation.
        if self.form.contains("none") || self.form.contains("missing") || self.form.contains("unreadable") {
            return Some(self.note.clone());
        }
        if self.check_off > CHECK_TOLERANCE {
            return Some(format!(
                "the equation {} is off by {:.0}% at {} - the size it was not fitted to - so it describes the sizes it was fitted to and not this range",
                self.coefficients,
                self.check_off * 100.0,
                self.check
            ));
        }
        let last_slope = self.slopes.last().copied().unwrap_or(f64::NAN);
        if last_slope > self.limit {
            return Some(format!(
                "the slope between the last two sizes is {last_slope:.2} and the row's limit is {:.2} ({} at {}), so the cost grows faster than this row allows",
                self.limit, self.verdict, self.parameter
            ));
        }
        if check && self.verdict == "no verdict" {
            return Some(format!(
                "no verdict: {} - a row that cannot be judged is a row that cannot fail",
                self.note
            ));
        }
        None
    }
}

impl std::fmt::Display for Report {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "growth {} [{} {}]: state {} form {} coef {} fit {} costs {} resid {} check {} ({} ) ratios {} slopes {} verdict {} limit slope {}{}",
            self.function,
            self.kind,
            self.parameter,
            self.state,
            self.form,
            self.coefficients,
            self.sizes,
            self.costs,
            self.residuals,
            self.check,
            if self.form.contains("none") || self.form.contains("missing") || self.form.contains("unreadable") {
                "no form".to_string()
            } else {
                format!("{:+.1}", self.check_off * 100.0)
            },
            self.ratios.iter().map(|r| format!("{r:.2}")).collect::<Vec<_>>().join(","),
            self.slopes.iter().map(|s| format!("{s:.2}")).collect::<Vec<_>>().join(","),
            self.verdict,
            self.limit,
            if self.source.is_empty() { String::new() } else { format!(" source {}", self.source) }
        )
    }
}

/// An equation fitted to the measured points, and how far it is from each.
struct Fit {
    /// `a`, then `b`, then `c`, in the order the form names them.
    coefficients: Vec<f64>,
    form: Form,
}

impl Fit {
    /// The cost the equation predicts at `n`.
    fn predict(&self, n: f64) -> f64 {
        let c = &self.coefficients;
        match self.form {
            Form::Linear => c[0] * n + c[1],
            Form::Log => c[0] * n.ln() + c[1],
            Form::NLogN => c[0] * n * n.ln() + c[1],
            Form::Quadratic => c[0] * n * n + c[1] * n + c[2],
            Form::Power => c[0] * n.powf(c[1]),
        }
    }

    fn words(&self) -> String {
        match self.form {
            Form::Linear => format!("{:.4}*n+{:.4}", self.coefficients[0], self.coefficients[1]),
            Form::Log => format!("{:.4}*ln(n)+{:.4}", self.coefficients[0], self.coefficients[1]),
            Form::NLogN => format!("{:.4}*n*ln(n)+{:.4}", self.coefficients[0], self.coefficients[1]),
            Form::Quadratic => format!(
                "{:.6}*n^2+{:.4}*n+{:.4}",
                self.coefficients[0], self.coefficients[1], self.coefficients[2]
            ),
            Form::Power => format!("{:.4}*n^{:.3}", self.coefficients[0], self.coefficients[1]),
        }
    }
}

/// Least squares for the three forms, solved by Gaussian elimination on the
/// normal equations: three unknowns at most, so the elimination is exact enough
/// and a matrix library would be a dependency for nine multiplications.
fn fit(form: Form, points: &[Point]) -> Result<Fit, String> {
    let n = points.len();
    let (rows, cols) = match form {
        Form::Linear | Form::Log | Form::NLogN => (2, 2),
        Form::Quadratic => (3, 3),
        Form::Power => (0, 0),
    };
    if form == Form::Power {
        // `a*n^p`: a straight line through `log cost` against `log n`, which is
        // what a power law is. A point at zero has no logarithm and cannot be in
        // this fit, so it is refused rather than skipped.
        if points.iter().any(|p| p.size == 0 || p.cost <= 0.0) {
            return Err("a power law needs sizes and costs above zero".to_string());
        }
        let xs: Vec<f64> = points.iter().map(|p| (p.size as f64).ln()).collect();
        let ys: Vec<f64> = points.iter().map(|p| p.cost.ln()).collect();
        let mx = xs.iter().sum::<f64>() / n as f64;
        let my = ys.iter().sum::<f64>() / n as f64;
        let num: f64 = xs.iter().zip(&ys).map(|(x, y)| (x - mx) * (y - my)).sum();
        let den: f64 = xs.iter().map(|x| (x - mx) * (x - mx)).sum();
        if den == 0.0 {
            return Err("a power law needs two different sizes".to_string());
        }
        let p = num / den;
        let a = (my - p * mx).exp();
        return Ok(Fit { coefficients: vec![a, p], form });
    }
    let mut m = vec![vec![0.0f64; cols + 1]; rows];
    for (row, line) in m.iter_mut().enumerate() {
        for (col, cell) in line.iter_mut().enumerate().take(cols) {
            *cell = points
                .iter()
                .map(|p| basis(form, p.size as f64, row) * basis(form, p.size as f64, col))
                .sum();
        }
        line[cols] = points
            .iter()
            .map(|p| basis(form, p.size as f64, row) * p.cost)
            .sum();
    }
    for col in 0..cols {
        let mut pivot = col;
        for r in col + 1..rows {
            if m[r][col].abs() > m[pivot][col].abs() {
                pivot = r;
            }
        }
        if m[pivot][col].abs() < 1e-12 {
            return Err(format!(
                "the sizes given do not determine a {}: the fit is degenerate",
                form.word()
            ));
        }
        m.swap(col, pivot);
        let d = m[col][col];
        for c in m[col][col..=cols].iter_mut() {
            *c /= d;
        }
        for r in 0..rows {
            if r == col {
                continue;
            }
            let factor = m[r][col];
            for c in col..=cols {
                m[r][c] -= factor * m[col][c];
            }
        }
    }
    Ok(Fit { coefficients: (0..rows).map(|r| m[r][cols]).collect(), form })
}

/// The `k`th basis function of a form at `n`: `n` and `1` for a line, `n^2`, `n`
/// and `1` for a quadratic.
fn basis(form: Form, n: f64, k: usize) -> f64 {
    match (form, k) {
        (Form::Linear, 0) => n,
        (Form::Linear, _) => 1.0,
        (Form::Log, 0) => n.ln(),
        (Form::Log, _) => 1.0,
        (Form::NLogN, 0) => n * n.ln(),
        (Form::NLogN, _) => 1.0,
        (Form::Quadratic, 0) => n * n,
        (Form::Quadratic, 1) => n,
        (Form::Quadratic, _) => 1.0,
        (Form::Power, _) => 0.0,
    }
}

/// The equation, the error at every point, the check point, and the verdict.
///
/// The verdict comes from the last fitted pair only. Below it the fixed cost of
/// setting the run up is most of the number, which is why a family that ends at a
/// slope of 2.25 reads 3.97 across its first two sizes; calling that exponential
/// would be reading the setup and not the algorithm. The equation is a
/// description of the range it was fitted to and the check point is what says
/// whether the description holds there - neither is a proof.
fn judge(root: &Path, row: &Row, points: &[Point], check: &Point) -> Report {
    let costs: Vec<f64> = points.iter().map(|p| p.cost).collect();
    let mut ratios = Vec::new();
    let mut slopes = Vec::new();
    for i in 1..points.len() {
        let size_ratio = points[i].size as f64 / points[i - 1].size as f64;
        let cost_ratio = if points[i - 1].cost > 0.0 { points[i].cost / points[i - 1].cost } else { f64::NAN };
        ratios.push(cost_ratio);
        slopes.push(cost_ratio.ln() / size_ratio.ln());
    }
    let last = ratios.last().copied().unwrap_or(f64::NAN);
    let last_slope = slopes.last().copied().unwrap_or(f64::NAN);
    let (verdict, note) = if !last.is_finite() {
        ("no verdict", "the measurement produced no usable cost".to_string())
    } else if last < 1.15 {
        (
            "flat",
            "the last two sizes cost the same, so the cost does not grow with this parameter at these sizes".to_string(),
        )
    } else if last_slope < 1.3 {
        ("linear", format!("slope {last_slope:.2} is a cost proportional to the parameter"))
    } else if last_slope < 2.6 {
        ("quadratic", format!("slope {last_slope:.2} is a cost proportional to the square"))
    } else {
        (
            "super-quadratic",
            format!("slope {last_slope:.2} is past the square, and only more sizes tell an exponent from a bend"),
        )
    };
    let mut source_word = String::new();
    let (form_word, coefficients, residuals, check_off, note2) = match row.state {
        State::Fitted => {
            let (chosen, also, _worst, off, why) = select(points, check);
            match chosen {
                Some(f) => {
                    let mut note = String::new();
                    if !also.is_empty() {
                        note = format!(
                            "; {} also pass, and the simplest is printed",
                            also.iter().map(|f| f.word()).collect::<Vec<_>>().join(", ")
                        );
                    }
                    (f.form.word().to_string(), f.words(), residuals_of(&f, points), off, note)
                }
                None => ("none".to_string(), "-".to_string(), "-".to_string(), f64::NAN, why),
            }
        }
        State::Derived => match derive(&row.extra, points, check) {
            Ok((shape, a, residuals, off, source)) => {
                let rec = row.extra.split("<-").next().unwrap_or("").trim().to_string();
                source_word = format!("{rec} <- {source}");
                (format!("derived {rec}"), format!("{a:.4}*{shape}"), residuals, off, String::new())
            }
            Err(e) => ("derived unreadable".to_string(), "-".to_string(), "-".to_string(), f64::NAN, e),
        },
        State::Proven => {
            let theorem = row.extra.split("::").last().unwrap_or("").to_string();
            match theorem_line(root, &row.extra) {
                Some(text) => (
                    format!("proven {theorem}"),
                    text,
                    points.iter().map(|p| format!("{:.1}", p.cost)).collect::<Vec<_>>().join(","),
                    0.0,
                    String::new(),
                ),
                None => (
                    format!("proven {theorem} missing"),
                    "-".to_string(),
                    "-".to_string(),
                    f64::NAN,
                    format!(
                        "`{}` names no theorem in the tree: a proven row is its proof or it is nothing",
                        row.extra
                    ),
                ),
            }
        }
    };
    Report {
        function: row.function.clone(),
        parameter: row.parameter.clone(),
        kind: row.kind.word(),
        state: row.state.word(),
        form: form_word.clone(),
        coefficients,
        sizes: row.sizes.iter().map(|s| s.to_string()).collect::<Vec<_>>().join(","),
        costs: costs.iter().map(|c| format!("{c:.1}")).collect::<Vec<_>>().join(","),
        residuals,
        ratios,
        slopes,
        check: format!("{}={:.1}", check.size, check.cost),
        check_off,
        limit: row.limit_slope,
        verdict,
        source: source_word,
        note: format!("{note} / {note2}"),
    }
}

/// Every form in the library, fitted and held to two tests: the largest relative
/// error over the fitted points, and the error at the check point.
///
/// The simplest form that passes both is the description and the others that pass
/// are printed beside it. If none passes there is no equation and the row fails:
/// choosing the nearest form is how a wrong model is produced with confidence, and
/// a row that cannot say "no form describes this" is a row that will say anything.
fn select(points: &[Point], check: &Point) -> (Option<Fit>, Vec<Form>, f64, f64, String) {
    let mut passing: Vec<(Form, Fit)> = Vec::new();
    let mut closest = (f64::NAN, String::new());
    for form in LIBRARY {
        let Ok(f) = fit(form, points) else { continue };
        let worst = points
            .iter()
            .map(|p| {
                let predicted = f.predict(p.size as f64);
                if p.cost > 0.0 { ((predicted - p.cost) / p.cost).abs() } else { f64::NAN }
            })
            .fold(0.0f64, f64::max);
        let predicted = f.predict(check.size as f64);
        let off = if check.cost > 0.0 { (predicted - check.cost).abs() / check.cost } else { f64::NAN };
        if worst.is_finite() && off.is_finite() && worst <= RESIDUAL_TOLERANCE && off <= CHECK_TOLERANCE {
            passing.push((form, f));
        } else if closest.0.is_nan() || (off.is_finite() && off < closest.0) {
            closest = (off, form.word().to_string());
        }
    }
    if passing.is_empty() {
        return (
            None,
            Vec::new(),
            f64::NAN,
            f64::NAN,
            format!(
                "no form in the library describes these points: the closest was {} at {:.0}% off the check point, and the nearest form is not a description",
                closest.1,
                closest.0 * 100.0
            ),
        );
    }
    let (_form, f) = passing.remove(0);
    let off = {
        let predicted = f.predict(check.size as f64);
        if check.cost > 0.0 { (predicted - check.cost).abs() / check.cost } else { f64::NAN }
    };
    (Some(f), passing.into_iter().map(|(f, _)| f).collect(), 0.0, off, String::new())
}

/// The residuals of one fit, as the report prints them.
fn residuals_of(f: &Fit, points: &[Point]) -> String {
    points
        .iter()
        .map(|p| format!("{:+.1}", f.predict(p.size as f64) - p.cost))
        .collect::<Vec<_>>()
        .join(",")
}

/// A closed form that follows from the recurrence rather than a curve drawn
/// through points: the shape comes from the recurrence, and the one constant is
/// measured, because a constant is not what a recurrence decides.
fn derive(extra: &str, points: &[Point], check: &Point) -> Result<(String, f64, String, f64, String), String> {
    // A recurrence is a reading of the code, not a measurement. The row has to
    // name that reading (`<- measured at ...` or `<- read from the code at
    // file:line`), or `derived` is a fit wearing a derivation's clothes.
    let (rec, source) = match extra.split_once("<-") {
        Some((r, s)) => (r.trim(), s.trim().to_string()),
        None => (extra.trim(), String::new()),
    };
    if source.is_empty() {
        return Err(format!(
            "`{rec}` is a relation with no source: a derived row says where the relation came from - measured, or read from the code at file:line - and a relation nobody sourced is a guess"
        ));
    }
    let bare = rec.replace(' ', "");
    let (shape, name): (fn(f64) -> f64, &str) = match bare.as_str() {
        "T(n)=T(n/2)+n" | "T(n)=2T(n/2)+n" => (|n: f64| n * n.log2(), "n*log2(n)"),
        "T(n)=T(n-1)+c" => (|n: f64| n, "n"),
        other => {
            return Err(format!(
                "`{other}` is not a recurrence this command derives; the three are T(n)=T(n/2)+n, T(n)=2T(n/2)+n and T(n)=T(n-1)+c"
            ));
        }
    };
    let num: f64 = points.iter().map(|p| p.cost * shape(p.size as f64)).sum();
    let den: f64 = points.iter().map(|p| shape(p.size as f64).powi(2)).sum();
    if den == 0.0 {
        return Err("the recurrence's shape is zero at every size measured".to_string());
    }
    let a = num / den;
    let residuals = points
        .iter()
        .map(|p| format!("{:+.1}", a * shape(p.size as f64) - p.cost))
        .collect::<Vec<_>>()
        .join(",");
    let predicted = a * shape(check.size as f64);
    let off = if check.cost > 0.0 { (predicted - check.cost).abs() / check.cost } else { f64::NAN };
    Ok((name.to_string(), a, residuals, off, source))
}

/// The statement line of a theorem the row names, if the tree still has it.
fn theorem_line(root: &Path, at: &str) -> Option<String> {
    let (file, name) = at.split_once("::")?;
    let text = std::fs::read_to_string(root.join(file)).ok()?;
    for line in text.lines() {
        let t = line.trim_start();
        if t.starts_with(&format!("theorem {name} ")) || t.starts_with(&format!("theorem {name}(")) {
            return Some(t.to_string());
        }
    }
    None
}

/// Run one row at every size it names.
fn measure(root: &Path, row: &Row) -> Result<(Vec<Point>, Point), String> {
    let mut out = Vec::new();
    for size in &row.sizes {
        out.push(point_at(root, row, *size)?);
    }
    let check = point_at(root, row, row.check)?;
    Ok((out, check))
}

/// One size, measured the way the row's kind is measured.
fn point_at(root: &Path, row: &Row, size: u64) -> Result<Point, String> {
    let cost = match row.kind {
        Kind::Steps => steps_at(root, &row.driver, size)?,
        Kind::Ms => ms_at(&row.driver, size, row.repeats)?,
    };
    Ok(Point { size, cost })
}

/// The kernel's step count for one size, from the prover's own line.
///
/// A proof's cost is a fact about the proof and not about the machine, so it is
/// read as a count of steps the kernel took. The prover prints it; nothing here
/// times anything.
fn steps_at(root: &Path, driver: &str, size: u64) -> Result<f64, String> {
    if driver != "prover-reversal" {
        return Err(format!("`{driver}` is not a driver this command knows"));
    }
    let dir = root.join("target/growth");
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let file = dir.join(format!("reversal-{size}.burhan"));
    let terms: Vec<String> = (1..=size).map(|i| format!("x{i}")).collect();
    let lhs = terms.join(" + ");
    let rhs = terms.iter().rev().cloned().collect::<Vec<_>>().join(" + ");
    let params = terms.join(" ");
    std::fs::write(
        &file,
        format!("burhan 1\n\ntheorem reversal_{size} ({params} : Nat) : {lhs} = {rhs} := by auto\n"),
    )
    .map_err(|e| format!("{}: {e}", file.display()))?;
    let prover = root.join("target/debug/burhan-prove");
    let out = Command::new(&prover)
        .arg(&file)
        .output()
        .map_err(|e| format!("{}: {e} (build it with `cargo build -p burhan --bin burhan-prove`)", prover.display()))?;
    let text = String::from_utf8_lossy(&out.stdout).to_string();
    for line in text.lines() {
        if let Some(rest) = line.split("kernel_steps=").nth(1) {
            let n: f64 = rest
                .split_whitespace()
                .next()
                .unwrap_or("")
                .parse()
                .map_err(|_| format!("`{line}` has a step count that is not a number"))?;
            return Ok(n);
        }
    }
    Err(format!("the prover printed no `kernel_steps=` for {size} terms: {text}"))
}

/// The median of `repeats` runs, in milliseconds.
fn ms_at(driver: &str, size: u64, repeats: usize) -> Result<f64, String> {
    if driver != "walk-files" {
        return Err(format!("`{driver}` is not a driver this command knows"));
    }
    let mut times = Vec::new();
    for _ in 0..repeats.max(1) {
        let files = synthetic_tree(size)?;
        let started = Instant::now();
        let sites = crate::laws::limit_sites(&files);
        times.push(started.elapsed().as_secs_f64() * 1000.0);
        if sites.is_empty() && size > 0 {
            return Err("the walk found no sites in the files it was given".to_string());
        }
    }
    times.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
    Ok(times[times.len() / 2])
}

/// `size` source files of the shape the walk is asked about.
fn synthetic_tree(size: u64) -> Result<Vec<(String, String)>, String> {
    let mut out = Vec::new();
    for i in 0..size {
        let body = format!(
            "pub fn f{i}(n: u32) -> u32 {{\n    if n > 4096 {{ return 0; }}\n    n as u32\n}}\n"
        );
        out.push((format!("src/f{i}.rs"), body));
    }
    Ok(out)
}

/// The rows, read and refused field by field.
fn read_rows(path: &Path) -> Result<Vec<Row>, String> {
    let text = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut out = Vec::new();
    for (n, line) in text.lines().enumerate() {
        let line = line.trim_end();
        if line.trim().is_empty() || line.starts_with('#') {
            continue;
        }
        let at = format!("{}:{}", path.display(), n + 1);
        if line.starts_with("function\t") {
            continue;
        }
        let f: Vec<&str> = line.split('\t').collect();
        if f.len() != 10 {
            return Err(format!(
                "{at}: a row is function, parameter, kind, state, fit sizes, check size, repeats, limit slope, driver, extra; this has {} fields",
                f.len()
            ));
        }
        if f[1].trim().is_empty() {
            return Err(format!(
                "{at}: `{}` names no parameter, and a ratio with no named axis is a number nobody can act on",
                f[0]
            ));
        }
        let kind = match f[2] {
            "steps" => Kind::Steps,
            "ms" => Kind::Ms,
            other => return Err(format!("{at}: `{other}` is not a kind; the two are steps and ms")),
        };
        let state = match f[3] {
            "fitted" => State::Fitted,
            "derived" => State::Derived,
            "proven" => State::Proven,
            other => {
                return Err(format!(
                    "{at}: `{other}` is not a state; the three are fitted (measured), derived (from a recurrence) and proven (a theorem in the tree)"
                ));
            }
        };
        let mut sizes = Vec::new();
        for s in f[4].split(',') {
            let v: u64 = s.trim().parse().map_err(|_| format!("{at}: `{s}` is not a size"))?;
            sizes.push(v);
        }
        if sizes.len() < 4 {
            return Err(format!(
                "{at}: {} sizes; two points are a line through anything and four is the fewest that shows the bend",
                sizes.len()
            ));
        }
        if sizes.windows(2).any(|w| w[0] >= w[1]) {
            return Err(format!("{at}: the sizes are not increasing"));
        }
        let check: u64 = f[5].trim().parse().map_err(|_| format!("{at}: `{}` is not a size", f[5]))?;
        if sizes.contains(&check) {
            return Err(format!(
                "{at}: the check size {check} is one of the fitted sizes, so it is a fitted point wearing the name of a check"
            ));
        }
        if check <= sizes[0] || check >= *sizes.last().unwrap_or(&check) {
            return Err(format!(
                "{at}: the check size {check} is outside {}..{}: an equation describes the range it was fitted to, and a point outside it measures extrapolation, which no row here claims",
                sizes[0],
                sizes.last().copied().unwrap_or(0)
            ));
        }
        let repeats: usize = f[6].trim().parse().map_err(|_| format!("{at}: `{}` is not a count", f[6]))?;
        if state != State::Fitted && f[9].trim() == "-" {
            return Err(format!(
                "{at}: a `{}` row says what its equation is arrived from: a recurrence for `derived`, a theorem `file::name` for `proven`",
                state.word()
            ));
        }
        if kind == Kind::Ms && repeats < 3 {
            return Err(format!(
                "{at}: {repeats} repeats on a wall-clock row; the machine moves, so a time needs at least three"
            ));
        }
        let limit_slope: f64 = f[7].trim().parse().map_err(|_| format!("{at}: `{}` is not a slope", f[7]))?;
        if limit_slope.is_nan() || limit_slope <= 1.0 {
            return Err(format!(
                "{at}: a slope limit of {limit_slope} refuses nothing, and a row whose limit refuses nothing is a row that cannot fail"
            ));
        }
        out.push(Row {
            function: f[0].to_string(),
            parameter: f[1].to_string(),
            kind,
            state,
            extra: f[9].trim().to_string(),
            sizes,
            check,
            repeats,
            limit_slope,
            driver: f[8].to_string(),
        });
    }
    Ok(out)
}
