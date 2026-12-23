//! `step!`: a step declared once, and the checker measures the number it declares.
//!
//!     burhan-step --check        run every declared step, compare the counts
//!     burhan-step --emit NAME    print the library entry and the probes row
//!     burhan-step --all          print every entry and every probes row
//!
//! WHY THIS EXISTS: an entry's step count is typed by hand today, and a number typed
//! by hand is a claim nothing measures. `step!` takes the four things a step has - the
//! goal, the witnesses, the entries it cites and the count - renders the entry, runs it
//! through `kernel::run_script` and refuses when the measured pair is not the declared
//! pair. The count is still a claim; the difference is that it is now checked on every
//! run instead of on the run that wrote it.
//!
//! WHAT IT CAN AND CANNOT EXPRESS. The body is `intros`, one `exists` per witness, one
//! `cite` per cited entry, then a `tail` of tactic lines. That covers a step that cites
//! three entries and needs a closer or an `elim` after them - `am_gm_equality` (37
//! steps, 2 aux, two cites and three `elim` arguments) is expressible, and so is
//! `covering_norm_bound_succ` (51/3, three cites). It does NOT cover a step that needs
//! a `have` block between two cites; a step with interior structure is a proof and not
//! a step, and forcing it through one macro is how a framework starts lying about what
//! it can write. A step that needs an interior block writes its entry by hand and its
//! count is still measured by `xtask probes --check`.

use burhan::kernel::{run_script, Env};

/// One step, as the four things it has.
struct Step {
    /// The entry's name, which is the name the library and `gates/probes.tsv` share.
    name: &'static str,
    /// The statement, in the surface's own spelling.
    goal: &'static str,
    /// The witnesses the goal needs, in the order `exists` takes them.
    witnesses: &'static [&'static str],
    /// The variable the step cases on, or `""` for a step that does not split. `cases`
    /// takes the variable and not the binder position: `induction` is nullary in this
    /// surface and refuses once `intros` has taken the binders, while `cases n` is the
    /// idiom every induction in this library uses (`sum_of_constant`, `pow_add`).
    cases_on: &'static str,
    /// The body: one string per line, and a `have` block is one string whose lines are
    /// separated by `\n` and indented by two spaces relative to the `have`.
    body: &'static [&'static str],
    /// The steps the kernel will spend, as declared.
    steps: usize,
    /// The aux vars the kernel will introduce, as declared.
    aux: usize,
    /// The witness vars the kernel will introduce, as declared. Zero unless the
    /// step writes `witness:` beside `aux:`.
    witness: usize,
}

/// Declare one step. The fields are the ones `Step` carries and nothing else.
macro_rules! step {
    (
        name: $name:literal,
        goal: $goal:literal,
        witnesses: [$($witness:literal),* $(,)?],
        cases_on: $cases:literal,
        body: [$($line:literal),* $(,)?],
        steps: $steps:literal,
        aux: $aux:literal $(, witness: $wv:literal)? $(,)?
    ) => {
        Step {
            name: $name,
            goal: $goal,
            witnesses: &[$($witness),*],
            cases_on: $cases,
            body: &[$($line),*],
            steps: $steps,
            aux: $aux,
            witness: 0 $(+ $wv)?,
        }
    };
}

impl Step {
    /// The script this step is: the goal, then the body the macro composes.
    fn script(&self) -> String {
        let mut out = String::from("script 1\n");
        out.push_str(&format!("goal: {}\n", self.goal));
        out.push_str("steps:\n  intros\n");
        for w in self.witnesses {
            out.push_str(&format!("  exists {w}\n"));
        }
        if !self.cases_on.is_empty() {
            out.push_str(&format!("  cases {}\n", self.cases_on));
        }
        for item in self.body {
            for line in item.split('\n') {
                out.push_str("  ");
                out.push_str(line);
                out.push('\n');
            }
        }
        out
    }

    /// The library entry, without a source note: the note is prose and this is not.
    fn entry(&self) -> String {
        format!(
            "=== {}\nstate: closed steps={} aux_vars={} witness_vars={}\n{}",
            self.name,
            self.steps,
            self.aux,
            self.witness,
            self.script()
        )
    }

    /// The `gates/probes.tsv` row, with the numbers the entry declares.
    fn probes_row(&self) -> String {
        format!(
            "{}\tscript\t{}\t{}\tclosed\t\t",
            self.name, self.name, self.steps
        )
    }

    /// What the kernel actually spends on this step.
    fn measure(&self) -> Result<(usize, usize, usize), String> {
        let env = Env::nat();
        let thm = run_script(&env, &self.script())?;
        Ok((thm.steps(), thm.aux_vars(), thm.witness_vars()))
    }
}

const STEPS: &[Step] = &[
    // THE SHAPE A CHEAP STEP TAKES: a composite summand and one unfolding. No witness,
    // no citation, four steps and three aux, which is what the clause costs at a plain
    // summand too.
    step! {
        name: "sum_composed_summand_step",
        goal: "forall f. forall g. forall n. sum(\\i. f(g(i)), S(n)) = f(g(n)) + sum(\\i. f(g(i)), n)",
        witnesses: [],
        cases_on: "",
        body: ["identity"],
        steps: 4,
        aux: 3
    },
    // THE RMSNORM DIVISOR, as the one statement that joins the root to the division:
    // `sqrt_exists_bound` hands back `k` with `k*k + r = n`, and `q_pos_mul_inverse`
    // needs `k` to be a successor before the scale is a rational. That `k` is zero or a
    // successor is `zero_or_succ`, and it is the step nothing in the library stated.
    step! {
        name: "rmsnorm_divisor_is_zero_or_succ",
        goal: "forall n. forall k. forall r. (k*k + r = S(n)) -> ((k = 0) \\/ (exists j. k = S(j)))",
        witnesses: [],
        cases_on: "",
        body: ["cite zero_or_succ", "elim k"],
        steps: 9,
        aux: 3
    },

    // THE THREE-CITE STEP, and the reason the macro needed a `have` field: two blocks
    // sit between its citations. The body is one string per line, and a block is one
    // string with its lines separated by a newline and indented two spaces.
    step! {
        name: "covering_norm_bound_succ",
        goal: "forall N. forall u. forall v. (Le(S(u), S(N))) -> (Le(S(v), S(N))) -> exists m. exists n. exists qnorm. (((((m = u) /\\ (n = v)) \\/ ((m + u = N + v) /\\ (u + n = N)) \\/ ((m + v = N + u) /\\ (v + n = N)) \\/ ((m + u = N) /\\ (v + n = N)) \\/ ((m + v = N) /\\ (u + n = N)))) /\\ (qnorm + m*n = m*m + n*n) /\\ (Le(3*qnorm, N*N)))",
        witnesses: [],
        cases_on: "",
        body: [
            "have p1 : (Le(u, N))\n  cite le_of_succ_le\n  elim u N",
            "have p2 : (Le(v, N))\n  cite le_of_succ_le\n  elim v N",
            "cite covering_norm_bound",
            "all_elim N",
            "all_elim u",
            "all_elim v",
            "have n1 : ((exists k. v + k = N) -> exists m. exists n. exists qnorm. (((((m = u) /\\ (n = v)) \\/ ((m + u = N + v) /\\ (u + n = N)) \\/ ((m + v = N + u) /\\ (v + n = N)) \\/ ((m + u = N) /\\ (v + n = N)) \\/ ((m + v = N) /\\ (u + n = N)))) /\\ (qnorm + m*n = m*m + n*n) /\\ (Le(3*qnorm, N*N))))\n  imp_elim",
            "have n2 : (exists m. exists n. exists qnorm. (((((m = u) /\\ (n = v)) \\/ ((m + u = N + v) /\\ (u + n = N)) \\/ ((m + v = N + u) /\\ (v + n = N)) \\/ ((m + u = N) /\\ (v + n = N)) \\/ ((m + v = N) /\\ (u + n = N)))) /\\ (qnorm + m*n = m*m + n*n) /\\ (Le(3*qnorm, N*N))))\n  imp_elim",
            "assumption",
        ],
        steps: 51,
        aux: 3
    },

    // STEP 3 OF THE MAP, AT THE SIZE THE MODEL ACTUALLY HAS. The model's width is fixed,
    // so no law about every `n` is needed: at a numeral the defining clause applies
    // finitely many times and `identity` decides the result. Three steps and two aux at
    // 128, which is fewer steps than the induction's 16 and no induction at all; the
    // repetition is paid in reductions (3200 at 128) and not in steps.
    step! {
        name: "sum_bias_add_at_128",
        goal: "forall f. forall b. sum(\\i. f(i) + b, 128) = sum(f, 128) + b*128",
        witnesses: [],
        cases_on: "",
        body: ["identity"],
        steps: 3,
        aux: 2
    },
    // STEP 7 OF THE MAP, AT THE HEAD DIMENSION. The weights are `f(i)/d` with the
    // division read as a multiplication by an inverse, so "they sum to one"
    // cross-multiplied is that the common denominator factors out of the sum - at 32,
    // the head, by the same finite repetition and the same 3 steps and 2 aux.
    step! {
        name: "sum_common_denominator_at_32",
        goal: "forall f. forall d. sum(\\i. f(i)*d, 32) = sum(f, 32)*d",
        witnesses: [],
        cases_on: "",
        body: ["identity"],
        steps: 3,
        aux: 2
    },
    // COMPOSITION OF THREE, which `sum_composed_summand_step`'s note said was not
    // written: the summand is `\i. h(g(f(i)))`, one level deeper than `f(g(i))`, and
    // the defining clause of `sum` at it is the statement. THE FIRST VERSION OF THIS
    // STEP WAS `h(g(f(i))) = h(g(f(i)))` AND THAT WAS A TAUTOLOGY: the same text on both
    // sides, five steps that measured the binder count and nothing about composition.
    // The shape here is the entry next to it with one more function applied, and the two
    // sides differ.
    step! {
        name: "comp_three_functions",
        goal: "forall f. forall g. forall h. forall n. sum(\\i. h(g(f(i))), S(n)) = h(g(f(n))) + sum(\\i. h(g(f(i))), n)",
        witnesses: [],
        cases_on: "",
        body: ["identity"],
        steps: 5,
        aux: 4
    },
];

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().map(|s| s.as_str()) {
        Some("--check") => {
            let mut failed = 0;
            for step in STEPS {
                match step.measure() {
                    Ok((steps, aux, witness)) => {
                        let ok = steps == step.steps
                            && aux == step.aux
                            && witness == step.witness;
                        println!(
                            "{}  {}  declared {}/{}, measured {}/{}",
                            if ok { "PASS" } else { "FAIL" },
                            step.name,
                            step.steps,
                            step.aux,
                            steps,
                            aux
                        );
                        if !ok {
                            failed += 1;
                        }
                    }
                    Err(error) => {
                        println!("FAIL  {}  refused: {error}", step.name);
                        failed += 1;
                    }
                }
            }
            println!("\n{} steps, {} passed, {} failed", STEPS.len(), STEPS.len() - failed, failed);
            if failed > 0 {
                std::process::exit(1);
            }
        }
        Some("--emit") => {
            let name = args.get(1).map(|s| s.as_str()).unwrap_or("");
            match STEPS.iter().find(|s| s.name == name) {
                Some(step) => {
                    print!("{}", step.entry());
                    println!("{}", step.probes_row());
                }
                None => {
                    eprintln!("no step named `{name}`");
                    std::process::exit(2);
                }
            }
        }
        Some("--all") => {
            for step in STEPS {
                print!("{}", step.entry());
                println!("{}", step.probes_row());
                println!();
            }
        }
        // `--write-probes`: the rows of `gates/probes.tsv` that a `step!` declaration
        // states, rewritten from the declaration. Every other row in that file is a
        // person's, and it stays where it is: the ones that are not generated are marked
        // `hand:` in their reason column so a reader can tell which is which.
        Some("--write-probes") => {
            const PROBES: &str = "gates/probes.tsv";
            let text = match std::fs::read_to_string(PROBES) {
                Ok(t) => t,
                Err(e) => {
                    eprintln!("burhan-step: cannot read {PROBES}: {e}");
                    std::process::exit(1);
                }
            };
            let mut lines: Vec<String> = text.lines().map(|l| l.to_string()).collect();
            let mut written = 0usize;
            let mut missing: Vec<&str> = Vec::new();
            for step in STEPS {
                let row = step.probes_row();
                let name = row.split('\t').next().unwrap_or("").to_string();
                let mut found = false;
                for line in lines.iter_mut() {
                    if line.starts_with(&format!("{name}\t")) {
                        // The declaration owns the name, the kind, the file, the steps and
                        // the outcome. The statement is a sentence somebody wrote about
                        // why the row is there, and a generated row has none: taking the
                        // generated row whole would empty that column on every row it
                        // touched.
                        let mut fields: Vec<String> = row.split('\t').map(|f| f.to_string()).collect();
                        let old: Vec<&str> = line.split('\t').collect();
                        for at in fields.len()..old.len() {
                            fields.push(old[at].to_string());
                        }
                        for at in 6..fields.len().min(old.len()) {
                            if fields[at].is_empty() {
                                fields[at] = old[at].to_string();
                            }
                        }
                        let merged = fields.join("\t");
                        if *line != merged {
                            *line = merged;
                            written += 1;
                        }
                        found = true;
                        break;
                    }
                }
                if !found {
                    missing.push(step.name);
                }
            }
            if !missing.is_empty() {
                eprintln!(
                    "burhan-step: {} declaration(s) have no row in {PROBES}: {}",
                    missing.len(),
                    missing.join(", ")
                );
            }
            if written > 0 {
                if let Err(e) = std::fs::write(PROBES, lines.join("\n") + "\n") {
                    eprintln!("burhan-step: cannot write {PROBES}: {e}");
                    std::process::exit(1);
                }
            }
            println!("burhan-step: {written} row(s) rewritten in {PROBES} from {} declaration(s)", STEPS.len());
            if !missing.is_empty() {
                std::process::exit(1);
            }
        }
        _ => {
            eprintln!("usage: burhan-step --check | --emit NAME | --all | --write-probes");
            std::process::exit(2);
        }
    }
}
