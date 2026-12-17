# The burhan library

61 entries, 694 kernel steps and 153 auxiliary variables over all of them.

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
| `add_zero` | `closed steps=2 aux_vars=1` | `forall a. a + 0 = a` | 2 | 1 | `crates/burhan/proofs/add_zero.script` |
| `and_intro` | `closed steps=4 aux_vars=1` | `forall a. (a = a) /\ (a = a)` | 4 | 1 | `crates/burhan/proofs/and_intro.script` |
| `area_identity` | `closed steps=3 aux_vars=2` | `forall xr. forall xi. xr*xr + 0*0 + xi*xi - (xr*xi + 0*xi + xi*0) = xr*xr + xi*xi - xr*xi` | 3 | 2 | `crates/burhan/proofs/area_identity.script` |
| `case_split` | `closed steps=8 aux_vars=2` | `forall n. n = 0 \/ exists j. n = S(j)` | 8 | 2 | `crates/burhan/proofs/case_split.script` |
| `even_or_odd` | `closed steps=27 aux_vars=2` | `forall n. ((exists k. n = k + k) \/ (exists k. n = S(k + k)))` | 27 | 2 | `crates/burhan/proofs/even_or_odd.script` |
| `induction` | `closed steps=2 aux_vars=1` | `forall n. n = n` | 2 | 1 | `crates/burhan/proofs/induction.script` |
| `le_refl` | `closed steps=3 aux_vars=1` | `forall a. exists k. a + k = a` | 3 | 1 | `crates/burhan/proofs/le_refl.script` |
| `norm_identity` | `closed steps=4 aux_vars=3` | `forall a. forall b. forall k. a*a + a*b + b*b + (a*b + k*((a+b)+k+(a+b))) = ((a+b)+k)*((a+b)+k)` | 4 | 3 | `crates/burhan/proofs/norm_identity.script` |
| `or_elim` | `closed steps=8 aux_vars=1` | `forall a. ((a = a) \/ (a = a)) -> (a = a)` | 8 | 1 | `crates/burhan/proofs/or_elim.script` |
| `power_unique_at_an_exponent` | `closed steps=10 aux_vars=3` | `forall b. forall c. forall d. 2 ^ b = c -> 2 ^ b = d -> c = d` | 10 | 3 | `crates/burhan/proofs/power_unique_at_an_exponent.script` |
| `refute_eight_is_nine` | `closed steps=3 aux_vars=0` | `8 = 9 -> False` | 3 | 0 | `crates/burhan/proofs/refute_eight_is_nine.script` |
| `refute_pow_zero_is_two` | `closed steps=7 aux_vars=0` | `2 ^ 0 = 2 -> False` | 7 | 0 | `crates/burhan/proofs/refute_pow_zero_is_two.script` |
| `succ_in_sum` | `closed steps=3 aux_vars=2` | `forall a. forall b. a + S(b) = a + b + 1` | 3 | 2 | `crates/burhan/proofs/succ_in_sum.script` |
| `succ_one` | `closed steps=2 aux_vars=1` | `forall p. p + 1 = 1 + p` | 2 | 1 | `crates/burhan/proofs/succ_one.script` |
| `succ_plus_one` | `closed steps=2 aux_vars=1` | `forall a. S(a) = a + 1` | 2 | 1 | `crates/burhan/proofs/succ_plus_one.script` |
| `succ_product` | `closed steps=3 aux_vars=2` | `forall a. forall b. S(a) * S(b) = a*b + a + b + 1` | 3 | 2 | `crates/burhan/proofs/succ_product.script` |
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
| `norm_witness` | `closed steps=44 aux_vars=3` | `forall a. forall b. forall N. (exists k. (a+b) + k = N) -> (exists t. (a*a + a*b + b*b) + t = N*N)` | 44 | 3 | `the statement this entry was refused for, closed: the witness polynomial it was missing is `a*b + 2*(k*(a+b)) + k*k`. It is the two-premise form, and it is the measurement that says the triangle condition is the one that binds - with `imp_intro` discharging a premise the proof never used, a statement's hypotheses are no longer a claim about what it needs, so this form is the one that carries that information` |
| `corner_mixed` | `closed steps=44 aux_vars=3` | `forall d. forall b. forall N. (2*d + b <= N (witness k)) -> ((d*d + d*b + b*b) <= N*N (witness t))` | 44 | 3 | `the same bound at the mixed corner's shape: the premise is `2*d + b <= N`, the conclusion is `d*d + d*b + b*b <= N*N`, and the witness is the same polynomial with `d` in the place of `a`` |
| `corner_region` | `closed steps=46 aux_vars=3` | `forall a. forall b. forall N. (2*a <= b + N (witness j)) -> (2*b <= a + N (witness i)) -> (a + b <= N (witness k)) -> ((a*a + a*b + b*b) <= N*N (witness t))` | 46 | 3 | `the region exactly as the bridge will state it: the two triangle conditions and `a + b <= N`, and the bound. This is the entry for the corner; `norm_witness` states the same conclusion from the triangle condition alone and is the measurement of which premise binds` |
| `corner_region_holds` | `closed steps=5 aux_vars=0` | `(2*1 <= 1 + 1 (witness w)) /\ (2*1 <= 1 + 1 (witness w2))` | 5 | 0 | `half of the refutation of the two-premise region form: `(1,1,1)` is in the region, both triangle conditions hold with witness zero, and this is the kernel's word for it` |
| `corner_region_is_false` | `closed steps=9 aux_vars=0` | `(exists t. (1*1 + 1*1 + 1*1) + t = 1*1) -> False` | 9 | 0 | `the other half: at `(1,1,1)` the conclusion `a*a + a*b + b*b <= N*N` is `3 <= 1`, and this proves `3 + t = 1` has no solution. With `corner_region_holds` it is the pair that says the region form without `a + b <= N` is false` |
| `divmod_named` | `closed steps=7 aux_vars=5` | `forall a. forall k. forall q. forall r. forall w. DivMod(a, k, q, r, w) -> DivMod(a, k, q, r, w)` | 7 | 5 | `the same statement as `divmod_expanded`, written with the table's name: `DivMod(a, k, q, r, w)` and not the conjunction. Seven kernel steps and five aux vars, the same numbers as the expanded form, which is what says the table's row and the builder agree` |
| `divmod_expanded` | `closed steps=7 aux_vars=5` | `forall a. forall k. forall q. forall r. forall w. (a = q*k + r) /\ (S(r) + w = k) -> (a = q*k + r) /\ (S(r) + w = k)` | 7 | 5 | `the same statement with the definition written out, and the same seven steps: the pair is the measurement that the name costs nothing` |
| `area_right_triangle` | `closed steps=4 aux_vars=2` | `forall b. forall h. exists A2. (A2 + (0*h + b*0 + 0*0) = (0*0 + b*h + 0*0))` | 4 | 2 | `the shoelace sum at a triangle whose third vertex is the origin: the doubled area is `b*h`, and the two sums carry the zero terms the general form has` |
| `shoelace_symmetric_identity` | `closed steps=7 aux_vars=6` | `forall x1. forall y1. forall x2. forall y2. forall x3. forall y3. (x1*y2 + x2*y3 + x3*y1) + (x1*y3 + x2*y1 + x3*y2) + (x1*y1 + x2*y2 + x3*y3) = (x1 + x2 + x3)*(y1 + y2 + y3)` | 7 | 6 | `the shoelace sums and the corner sums are one identity: the two alternating sums plus the matching sum are the product of the coordinate sums. This is what makes the doubled area a difference of the two branches and not a search` |
| `area_branch_ccw` | `closed steps=25 aux_vars=6` | `forall x1. forall y1. forall x2. forall y2. forall x3. forall y3. ((x1*y3 + x2*y1 + x3*y2) <= (x1*y2 + x2*y3 + x3*y1) (witness k)) -> exists A2. A2 + (x1*y3 + x2*y1 + x3*y2) = (x1*y2 + x2*y3 + x3*y1)` | 25 | 6 | `one branch of the doubled area: when the counter-clockwise sum is the larger, the doubled area is their difference, and the witness is the difference itself. The content is the branch - `area_branch_cw` is this statement with the two sums swapped` |
| `area_branch_cw` | `closed steps=25 aux_vars=6` | `forall x1. forall y1. forall x2. forall y2. forall x3. forall y3. (((x1*y2 + x2*y3 + x3*y1) <= (x1*y3 + x2*y1 + x3*y2) (witness k))) -> exists A2. A2 + (x1*y2 + x2*y3 + x3*y1) = (x1*y3 + x2*y1 + x3*y2)` | 25 | 6 | `the mirror of `area_branch_ccw`: the same statement with the two shoelace sums swapped, which is the other orientation of the triangle` |
| `doubled_area_row` | `closed steps=4 aux_vars=2` | `forall b. forall h. exists A2. DoubledArea(b, h, A2)` | 4 | 2 | `the table's `DoubledArea` row, used: `exists A2. DoubledArea(b, h, A2)` is the doubled area of a right triangle with the zero terms collapsed, and it closes on the same witness the general form gives` |
| `z_refl` | `closed steps=3 aux_vars=2` | `forall a. forall b. a - b = a - b` | 3 | 2 | `the integer equality is reflexive, and the surface says it with `identity`: the entry that was refused for this statement used a `zeq` tactic the surface does not have` |
| `mul_congr` | `closed steps=19 aux_vars=3` | `forall a. forall b. forall c. a = b -> a*c = b*c` | 19 | 3 | `an equation transports through a product on the right: the step the matrix's `mul/transport` cell needs, and the same rewrite the add congruence does one operation over` |
| `le_congr_left` | `closed steps=25 aux_vars=3` | `forall a. forall b. forall c. a = b -> (exists k. a + k = c) -> (exists t. b + t = c)` | 25 | 3 | `the left side of an inequality moves along an equation: `a = b` turns `a + k = c` into `b + k = c`, and `assumption` takes it. The rewrite goes on the goal, which is the only place the surface can spend an equation` |
| `le_congr_right` | `closed steps=27 aux_vars=3` | `forall a. forall b. forall c. a = b -> (exists k. c + k = a) -> (exists t. c + t = b)` | 27 | 3 | `the right side of an inequality moves along an equation, and it is the same script with the sum's arguments the other way round` |
| `r1_named` | `closed steps=6 aux_vars=4` | `forall A. forall N. forall cx. forall r1. R1(A, N, cx, r1) -> R1(A, N, cx, r1)` | 6 | 4 | `the table's `R1` row, written with the name: the real coordinate of the remainder after the corner `cx` is taken at the denominator `N`. Six steps and four aux vars, the same numbers as the expanded form` |
| `r1_expanded` | `closed steps=6 aux_vars=4` | `forall A. forall N. forall cx. forall r1. (r1 + N*cx = A) -> (r1 + N*cx = A)` | 6 | 4 | `the same statement with the definition written out: the pair is the measurement that the row and the builder agree` |
| `remainder_under_two` | `closed steps=15 aux_vars=5` | `forall a. forall k. forall q. forall r. forall w. DivMod(a, k, q, r, w) -> (S(r) + w = k)` | 15 | 5 | `the second conjunct of `DivMod`, taken out of the hypothesis: `cases` is the word that opens a conjunction, so the remainder is under the divisor and no new step was needed` |
