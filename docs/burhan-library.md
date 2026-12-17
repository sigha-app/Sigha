# The burhan library

59 entries, 375 kernel steps and 90 auxiliary variables over all of them.

Every proof in this tree is a script in `crates/burhan/library.proofs`, and this
page is that file rendered: nothing here is written by hand, and `cargo xtask
library --check` fails when the two disagree. The statement is the one the entry
writes; `cargo xtask probes --check` runs the entry and compares that statement
with the theorem the kernel builds, and the `state:` line with what it cost.

| entry | state | statement | kernel steps | auxiliary variables | source |
| --- | --- | --- | --- | --- | --- |
| `01_comm_add` | `closed steps=3 aux_vars=2` | `forall p. forall q. p + q = q + p` | 3 | 2 | `crates/burhan/probes/01_comm_add.script` |
| `02_assoc_add` | `closed steps=4 aux_vars=3` | `forall p. forall q. forall r. (p+q)+r = p+(q+r)` | 4 | 3 | `crates/burhan/probes/02_assoc_add.script` |
| `03_distrib` | `closed steps=4 aux_vars=3` | `forall p. forall q. forall r. p*(q+r) = p*q + p*r` | 4 | 3 | `crates/burhan/probes/03_distrib.script` |
| `06_comm_mul` | `closed steps=3 aux_vars=2` | `forall p. forall q. p*q = q*p` | 3 | 2 | `crates/burhan/probes/06_comm_mul.script` |
| `07_assoc_mul` | `closed steps=4 aux_vars=3` | `forall p. forall q. forall r. p*(q*r) = (p*q)*r` | 4 | 3 | `crates/burhan/probes/07_assoc_mul.script` |
| `09_binomial` | `closed steps=3 aux_vars=2` | `forall p. forall q. (p+q)*(p+q) = p*p + 2*(p*q) + q*q` | 3 | 2 | `crates/burhan/probes/09_binomial.script` |
| `10_two_distrib` | `closed steps=3 aux_vars=2` | `forall p. forall q. 2*(p+q) = 2*p + 2*q` | 3 | 2 | `crates/burhan/probes/10_two_distrib.script` |
| `11_mul_succ_right` | `closed steps=3 aux_vars=2` | `forall p. forall q. p*(q+1) = p*q + p` | 3 | 2 | `crates/burhan/probes/11_mul_succ_right.script` |
| `12_succ_succ` | `closed steps=3 aux_vars=2` | `forall p. forall q. (p+1)*(q+1) = p*q + p + q + 1` | 3 | 2 | `crates/burhan/probes/12_succ_succ.script` |
| `14_zero_left_mul` | `closed steps=3 aux_vars=2` | `forall p. forall q. (0+p)*q = p*q` | 3 | 2 | `crates/burhan/probes/14_zero_left_mul.script` |
| `15_four_vars` | `closed steps=5 aux_vars=4` | `forall a. forall b. forall c. forall d. (a+b)*(c+d) = a*c + a*d + b*c + b*d` | 5 | 4 | `crates/burhan/probes/15_four_vars.script` |
| `16_zero_add` | `closed steps=2 aux_vars=1` | `forall n. 0 + n = n` | 2 | 1 | `crates/burhan/probes/16_zero_add.script` |
| `17_mul_one` | `closed steps=2 aux_vars=1` | `forall n. n * 1 = n` | 2 | 1 | `crates/burhan/probes/17_mul_one.script` |
| `18_mul_zero` | `closed steps=2 aux_vars=1` | `forall n. n * 0 = 0` | 2 | 1 | `crates/burhan/probes/18_mul_zero.script` |
| `19_two_n` | `closed steps=2 aux_vars=1` | `forall n. n + n = 2 * n` | 2 | 1 | `crates/burhan/probes/19_two_n.script` |
| `20_le_self_add` | `closed steps=4 aux_vars=2` | `forall p. forall q. p <= p + q (witness q)` | 4 | 2 | `crates/burhan/probes/20_le_self_add.script` |
| `21_mul_eq_zero` | `refused: step 2: Refused("identity: the two sides are not one polynomial. Left: 1*(var p). Right: 0` | `forall p. forall q. p * q = 0 -> p = 0` | not counted | not counted | `crates/burhan/probes/21_mul_eq_zero.script` |
| `22_add_eq_zero` | `refused: step 2: Refused("identity: the two sides are not one polynomial. Left: 1*(var p). Right: 0` | `forall p. forall q. p + q = 0 -> p = 0` | not counted | not counted | `crates/burhan/probes/22_add_eq_zero.script` |
| `23_antisym` | `refused: step 2: Refused("identity: the two sides are not one polynomial. Left: 1*(var p). Right: 1` | `forall p. forall q. p <= q (witness j) -> q <= p (witness k) -> p = q` | not counted | not counted | `crates/burhan/probes/23_antisym.script` |
| `add_zero` | `closed steps=2 aux_vars=1` | `forall a. a + 0 = a` | 2 | 1 | `crates/burhan/proofs/add_zero.script` |
| `and_intro` | `closed steps=4 aux_vars=1` | `forall a. (a = a) /\ (a = a)` | 4 | 1 | `crates/burhan/proofs/and_intro.script` |
| `area_identity` | `closed steps=3 aux_vars=2` | `forall xr. forall xi. xr*xr + 0*0 + xi*xi - (xr*xi + 0*xi + xi*0) = xr*xr + xi*xi - xr*xi` | 3 | 2 | `crates/burhan/proofs/area_identity.script` |
| `assoc_rewrite` | `refused: step 2 (`rewrite`): the hypothesis does not occur in the goal` | `forall a. forall b. forall k. forall N. (a+b) + k = N -> a + (b + k) = N` | not counted | not counted | `crates/burhan/proofs/assoc_rewrite.script` |
| `case_split` | `closed steps=8 aux_vars=2` | `forall n. n = 0 \/ exists j. n = S(j)` | 8 | 2 | `crates/burhan/proofs/case_split.script` |
| `double` | `refused: Syntax { line: 1, message: "a script starts with `script 1`, and this line is `burhan 1`"` | - | not counted | not counted | `crates/burhan/proofs/double.burhan` |
| `eisenstein_pilot` | `refused: Syntax { line: 1, message: "a script starts with `script 1`, and this line is `burhan 1`"` | - | not counted | not counted | `crates/burhan/proofs/eisenstein_pilot.burhan` |
| `even_or_odd` | `closed steps=27 aux_vars=2` | `forall n. ((exists k. n = k + k) \/ (exists k. n = S(k + k)))` | 27 | 2 | `crates/burhan/proofs/even_or_odd.script` |
| `induction` | `closed steps=2 aux_vars=1` | `forall n. n = n` | 2 | 1 | `crates/burhan/proofs/induction.script` |
| `le_refl` | `closed steps=3 aux_vars=1` | `forall a. exists k. a + k = a` | 3 | 1 | `crates/burhan/proofs/le_refl.script` |
| `lit_le` | `refused: Syntax { line: 4, message: "unknown tactic `le`" }` | `7 <= 9 (witness 2)` | not counted | not counted | `crates/burhan/proofs/lit_le.script` |
| `norm_identity` | `closed steps=4 aux_vars=3` | `forall a. forall b. forall k. a*a + a*b + b*b + (a*b + k*((a+b)+k+(a+b))) = ((a+b)+k)*((a+b)+k)` | 4 | 3 | `crates/burhan/proofs/norm_identity.script` |
| `norm_witness` | `refused: step 5: Refused("identity: the two sides are not one polynomial. Left: 1*(var N)*(var k) +` | `forall a. forall b. forall N. (exists k. (a+b) + k = N) -> (exists t. (a*a + a*b + b*b) + t = N*N)` | not counted | not counted | `crates/burhan/proofs/norm_witness.script` |
| `norm_witness_collapsed` | `refused: step 4: Refused("identity: the two sides are not one polynomial. Left: 1*(var N)*(var k) +` | `forall a. forall b. forall N. (exists k. (a+b) + k = N) -> (exists t. (a*a + a*b + b*b) + t = N*N)` | not counted | not counted | `crates/burhan/proofs/norm_witness_collapsed.script` |
| `norm_witness_short` | `refused: the script ran out of steps with the goal open` | `forall a. forall b. forall N. (exists k. (a+b) + k = N) -> (exists t. (a*a + a*b + b*b) + t = N*N)` | not counted | not counted | `crates/burhan/proofs/norm_witness_short.script` |
| `norm_witness_two_rewrites` | `refused: step 5 (`rewrite`): the hypothesis does not occur in the goal` | `forall a. forall b. forall N. (exists k. (a+b) + k = N) -> (exists t. (a*a + a*b + b*b) + t = N*N)` | not counted | not counted | `crates/burhan/proofs/norm_witness_two_rewrites.script` |
| `or_elim` | `closed steps=8 aux_vars=1` | `forall a. ((a = a) \/ (a = a)) -> (a = a)` | 8 | 1 | `crates/burhan/proofs/or_elim.script` |
| `or_elim_leak` | `refused: step 4 (`assumption`): no hypothesis states the goal: Eq(Var("a"), Var("a"))` | `forall a. ((a = a) \/ (S(a) = S(a))) -> (a = a)` | not counted | not counted | `crates/burhan/proofs/or_elim_leak.script` |
| `power_unique_at_an_exponent` | `closed steps=10 aux_vars=3` | `forall b. forall c. forall d. 2 ^ b = c -> 2 ^ b = d -> c = d` | 10 | 3 | `crates/burhan/proofs/power_unique_at_an_exponent.script` |
| `refute_eight_is_nine` | `closed steps=3 aux_vars=0` | `8 = 9 -> False` | 3 | 0 | `crates/burhan/proofs/refute_eight_is_nine.script` |
| `refute_pow_zero_is_two` | `closed steps=7 aux_vars=0` | `2 ^ 0 = 2 -> False` | 7 | 0 | `crates/burhan/proofs/refute_pow_zero_is_two.script` |
| `succ_in_sum` | `closed steps=3 aux_vars=2` | `forall a. forall b. a + S(b) = a + b + 1` | 3 | 2 | `crates/burhan/proofs/succ_in_sum.script` |
| `succ_one` | `closed steps=2 aux_vars=1` | `forall p. p + 1 = 1 + p` | 2 | 1 | `crates/burhan/proofs/succ_one.script` |
| `succ_plus_one` | `closed steps=2 aux_vars=1` | `forall a. S(a) = a + 1` | 2 | 1 | `crates/burhan/proofs/succ_plus_one.script` |
| `succ_product` | `closed steps=3 aux_vars=2` | `forall a. forall b. S(a) * S(b) = a*b + a + b + 1` | 3 | 2 | `crates/burhan/proofs/succ_product.script` |
| `z_le_refl` | `refused: Syntax { line: 5, message: "unknown tactic `le`" }` | `forall a. forall b. a + b <= a + b (witness 0)` | not counted | not counted | `crates/burhan/proofs/z_le_refl.script` |
| `z_pilot` | `refused: Syntax { line: 1, message: "a script starts with `script 1`, and this line is `burhan 1`"` | - | not counted | not counted | `crates/burhan/proofs/z_pilot.burhan` |
| `z_refl` | `refused: Syntax { line: 5, message: "unknown tactic `zeq`" }` | `forall a. forall b. a - b = a - b` | not counted | not counted | `crates/burhan/proofs/z_refl.script` |
| `zero_le` | `refused: Syntax { line: 5, message: "unknown tactic `le`" }` | `forall n. 0 <= n (witness n)` | not counted | not counted | `crates/burhan/proofs/zero_le.script` |
| `zero_times` | `closed steps=2 aux_vars=1` | `forall a. 0 * a = 0` | 2 | 1 | `crates/burhan/proofs/zero_times.script` |
| `three_quarters_squares` | `closed steps=5 aux_vars=4` | `forall r1. forall r1p. forall r2. forall r2p. 2*(r1*r1 + r1*r2 + r2*r2 + r1p*r1p + r1p*r2p + r2p*r2p) + (2*(r1*r1p) + 2*(r2*r2p) + 2*((r1+r2)*(r1p+r2p))) = (r1*r1 + r1p*r1p + r2*r2 + r2p*r2p + (r1+r2)*(r1+r2) + (r1p+r2p)*(r1p+r2p)) + 2*(2*(r1*r1p) + r1*r2p + r1p*r2 + 2*(r2*r2p))` | 5 | 4 | `crates/burhan/proofs/three_quarters_squares.script` |
| `square_bound_pair` | `closed steps=7 aux_vars=4` | `forall r. forall rp. forall M. forall k. (r*r + rp*rp + k = M*M + 2*(r*rp)) -> exists k2. ((r*r + rp*rp) + k2 = M*M + 2*(r*rp))` | 7 | 4 | `crates/burhan/proofs/square_bound_pair.script` |
| `linear_bound` | `closed steps=35 aux_vars=5` | `forall R1. forall R2. forall D. forall k1. forall k2. (2*R1 + k1 = D) -> (2*R2 + k2 = D) -> exists k. (2*(R1 + R2) + k = 2*D)` | 35 | 5 | `linear_bound (the two halves of the diameter, summed)` |
| `route_c` | `closed steps=104 aux_vars=5` | `forall k0. forall a. exists q. exists r. exists w. ((a = q*(k0 + 1) + r) /\ (r + 1 + w = k0 + 1))` | 104 | 5 | `route_c (the critic's division script, whole)` |
| `doubled_by_strong_induction` | `closed steps=2 aux_vars=1` | `forall n. 2*n = n + n` | 2 | 1 | `strong_from_weak (the statement the deleted test proved)` |
| `rewrite_inside_a_product` | `closed steps=19 aux_vars=3` | `forall a. forall b. forall c. (a + b = c) -> a*(a + b) = a*c` | 19 | 3 | `the part-as-subterm fallback in `sub_polynomial_rewrite`` |
| `bezout_successor` | `closed steps=9 aux_vars=1` | `forall a. (exists k. a = k + 1) -> (exists x. exists y. a * x = (a + 1) * y + 1)` | 9 | 1 | `a Bézout instance from the proposer: `a = k + 1` gives x = a, y = k, and `a*a = (a+1)*k + 1` is one polynomial identity` |
| `add_congruence` | `closed steps=35 aux_vars=4` | `forall a. forall b. forall c. forall d. a = b -> c = d -> a + c = b + d` | 35 | 4 | `the combination step the region bridge needs: two equations, added` |
| `add_congruence_cited` | `closed steps=7 aux_vars=4` | `forall p. forall q. forall r. forall s. p = q -> r = s -> p + r = q + s` | 7 | 4 | `the same law by citation: one word instead of re-deriving it, which is what the surface could not say before `exact_law`` |
| `all_elim_at_a_hypothesis` | `closed steps=9 aux_vars=2` | `forall a. forall b. (forall d. d + a = b -> d = 0) -> (1 + a = b -> 1 = 0)` | 9 | 2 | `the proof the forall-in-hypothesis change made writable: a universal assumption, instantiated at a term` |
