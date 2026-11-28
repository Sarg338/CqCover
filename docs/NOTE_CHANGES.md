<!-- Copy of the working log ZENODO_BACKPORT.md as of 28 Nov 2026 (tag v1.0). Rows refer to the notes of the Zenodo record doi 10.5281/zenodo.24517782. -->

# Changes to carry back to the Zenodo record (from the Lean formalization)

Record: doi 10.5281/zenodo.24517782, v1.0, published 24 Nov 2026. Its files are fixed, so anything
here goes into a new version (v1.1), which is the user's action. Sources of the record:
`zenodo_family/lower_bounds/Cq_family_general_m.md`, `zenodo_family/README.md`, `Hm_all_m.md`, ...

Started 27 Nov 2026. Every entry comes from a Lean proof that compiles with the three standard
axioms (project `CqCover`, ledger `CqCover/LEAN_STATUS.md`); the Lean file is named so the exact
argument can be read there. Nothing below is an error in the published text: the entries are
(S) simplifications, (E) steps the note leaves implicit and that deserve a sentence, and
(G) generalizations. Entries are added as later stages are formalized.

## Summary line for a v1.1 description

"The Theorem, the Proposition ((H_m) for all m ≥ 3 and all q) and the Corollary are machine-checked
in Lean 4 with Mathlib (no hypothesis, standard axioms only); no error was found. The proofs of
Lemmas 5, 7 and 8 and of §9 are shortened as found during the formalization, the assumption that
the blocks are different is removed, and the computation for q = 3, m = 3 is replaced by a hand
proof."
(Status 28 Nov 2026: the specification file is audited and locked and `check.sh` passes, so this
sentence is now true as written. Still not read by a mathematician.)

## Part 1 of `Cq_family_general_m.md`

| # | Where | Kind | What to change | Lean file |
|---|---|---|---|---|
| 1 | Opening of Part 1 ("a set of blocks (no repetitions)", "a smaller cover can be enlarged to exactly b* − 1 different blocks") | G, S | The whole argument holds for a family of b* − 1 blocks with repetitions allowed. Then a smaller cover is padded by repeating one block, and the remark about enlarging by new subspaces (which silently needs enough (2m−1)-spaces to exist) can go. | `Setup.lean`, `Padding.lean` |
| 2 | Lemma 3(c) | S, G | Replace the partner count by one identity valid for every block B' (also B' = B and repeated copies): θ(dim(B ∩ B')) = θ_(m−2) + q^(m−1)·#{hyperplanes ⊇ B + B'} (θ(dim) = number of points). Summing over all blocks gives e(B) = e_0 + q^(m−1) m_B directly. The side remark "the weights of its partners add up to N_B = q^m − 1 + m_B" is then only needed in §7, and not even there (see 5). | `Lemma3.lean`, `Lemma3Aux.lean` (`mOf_eq`, `excOn_eq`) |
| 3 | Lemma 3(d) | E | Say that a hyperplane not containing Z meets it in dimension dim Z − 1, and that the last step divides by q^(m−2). | `Lemma3.lean` (`mOf_small`), `sum_mOf_points` |
| 4 | Lemma 3(e) | E | The note says no hyperplane contains two of the B_i and that the counts agree. Add the conclusion: each hyperplane through Z contains at most one, the incidences number (q^m+1)θ_(m−1) = θ_(2m−1) = number of hyperplanes through Z, hence exactly one each. | `Lemma3.lean` (`sum_mOf_blocks`) |
| 5 | Lemma 5, second stage (e = q−1) | S | Shorter double count: sum δ(K) only over the hyperplanes K of Q that do not contain π, where δ(K) = θ_(m−3) − 1. Every point of Q lies in at least θ_(3m−4) − θ_(2m−2) = q^(2m−1) θ_(m−3) of them (the hyperplanes through the point, minus those through π), there are θ_(3m−3) − θ_(2m−2) = q^(2m−1) θ_(m−2) of them in all, and δ ≥ 0, which gives δ_tot · q^(2m−1) θ_(m−3) ≤ q^(2m−1) θ_(m−2) (θ_(m−3) − 1), i.e. θ_(m−2) ≤ θ_(m−3), false. No need for a = δ(π) or for dim(A + L). Also: "τ = 0" need not be stated, only δ(K) ≤ θ_(m−3) − 1. | `Lemma5.lean`, `Lemma5Aux.lean` (`l5_final`, `l5_card_hyps_line`) |
| 6 | Lemma 5 | E | Two facts used silently: ε ≥ 0 everywhere (the cover property; used three times) and q ≥ 2 (for θ_(m−2) < q^(m−1)). | `Lemma5Aux.lean` |
| 7 | Lemma 6 | none | Went through as written. Only wording: the last step is "e ≤ q−1 would give e θ_(m−2) ≤ q^(m−1) − 1". | `Lemma6.lean` |
| 8 | Lemma 7, main count | S, G | Replace the two bullet cases, the 2m-spaces G, the set D and the chain "E ≥ e_0 + q\|D\| ≥ E + q^(m+1) Ω" by one exact identity. For every block B_j put w_j = #{hyperplanes ⊇ B + B_j} (so w = θ_i for a partner of index i, w = θ_(m−1) for B itself or a repeated copy, w = 0 if B + B_j = V). For a point y outside B, T_y = Σ_{j: y in B_j} w_j, because (B + y) + B_j = B + B_j; and B_j has q^(m−1)(θ_(m−1) − w_j) points outside B. Hence, if m_B = 0: Σ_{y∉B} (e(y) + q T_y − q) = −q^m Σ_{j≠B} w_j (w_j − 1). Every term on the left is ≥ 0 (Lemma 6: T_y = 0 forces e(y) ≥ q), the right side is ≤ 0, so both are 0: every other block has w ≤ 1 (the note's Ω = 0; this also excludes repeated copies of B), and e(y) + q T_y = q at every point outside B. | `Lemma7Aux.lean` (`l7_w`, `l7_pairCount_sup`, `l7_identity`, `l7_equality`) |
| 9 | Lemma 7, first line | S | "m_B = 0 ⇒ every hyperplane through B has t_H = q" is not needed; only Σ_j w_j = q θ_(m−1) (from m_B = 0) and e(B) = e_0 (Lemma 3(c)). | `Lemma7Aux.lean` (`l7_sum_w`) |
| 10 | Lemma 7, closing step | E | Spell out: (i) a heavy point y outside B on a partner would have T_y ≥ 1 and e(y) > 0, against e(y) + q T_y = q; (ii) e(A) = e(B') because the heavy points of B' lie in A; (iii) e(A) = e(B) forces the heavy points of B into A; (iv) every partner meets B in A by (1a) and equality of dimensions; (v) the contradiction is q θ_(m−1) ≤ e(A) ≤ e(B) = q² θ_(m−2) − 1 < q θ_(m−1). | `Lemma7Aux.lean` (`l7_heavy_le`, `l7_final`) |
| 11 | Lemma 8(a) | S | "At most one block contains both Z and Z'": two different blocks containing both would meet exactly in Z and exactly in Z' by (1b), so Z = Z'. (No need for Z + Z'.) | `Lemma8.lean` (`full_disjoint`) |
| 12 | Lemma 8(b) | E | The rounding: if e(Z) ≤ q^(m−1) − q − 1 then q(q+1+e(Z)) ≤ q^m < q^m + 1. | `Lemma8.lean` (`l8_excess_arith`) |
| 13 | §9 | E | "At most θ_(m−2) − 1 light points" needs its reason: e(Z) ≥ q^(m−1) − q > 0 (m ≥ 3, q ≥ 2), so Z has a heavy point. | `Section9.lean` (`s9_light_in_full`) |
| 14 | §9 | S | No divisions and no count of full subspaces: (q−1)·#light(Z) ≤ (q−1)(θ_(m−2) − 1) = q^(m−1) − q ≤ e(Z) for each full Z; sum over the full subspaces; Σ e(Z) ≤ E by disjointness. With #heavy ≤ E this gives (q−1) θ_(3m−2) ≤ q E. | `Section9.lean` (`config_false_of_pos`) |
| 15 | §9, last two lines | S | No split m ≥ 4 / m = 3: multiplying by q − 1 and using (q−1) θ_j = q^(j+1) − 1 reduces the inequality to q³ + q² − q ≤ 1 after q^(3m−1) ≥ q^(2m+2), false for q ≥ 2. (For m = 2 the inequality holds, so m ≥ 3 is really used here.) | `Section9.lean` (`s9_arith`) |

Entry 5, exact form of the count, to copy when rewriting: a point y of Q lies in θ_(3m−4)
hyperplanes of Q, of which at most θ_(2m−2) contain π; the Lean lemma `l5_card_hyps_line` states
"hyperplanes through the line ≤ those not containing A + hyperplanes through A". The numbers in
entry 5 were checked numerically for q = 2..5, m = 3..6 (at m = 3 the right side is 0 and the left
side is positive).

## The construction (`README.md`, section "Upper bound")

| # | Where | Kind | What to change | Lean file |
|---|---|---|---|---|
| 16 | Choice of S | S | The trace form is not needed. Take any F_q-hyperplane S containing one of the K-hyperplanes B_0. No other B lies in S, because B + B_0 = V has dimension 3m > 3m − 1. | `ConstructionAux.lean` (`con_core`) |
| 17 | The family | S | No coordinates: the family is "all K-subspaces of K-dimension 2 of K³"; their number is θ_2 over F_(q^m). Two of them meet in F_q-dimension m. | `ConstructionAux2.lean` (`con_spread`) |
| 18 | The count | E | The Proposition only needs "at most", so this is not a gap; but if the text says the cover has exactly q^(2m)+q^m+q²+q+1 members, add: a section B ∩ S has dimension 2m − 1 > m, so it lies in no other member of the family; hence the sections are different from each other and from the subspaces inside B_0. | `ConstructionAux.lean` |

## Lemmas that needed no change

Lemma 1 (and remark that repeated blocks need no special treatment), remarks (1a), (1b), Lemma 2,
Lemma 3(a), (b), Lemma 4 (also at m = 3, where θ_(m−4) = θ_(−1) = 0), Lemma 6.

## Part A of `C2_8_5_2_equals_79.md` (C_2(7,4,2) ≥ 85), formalized 27 Nov 2026

No step is wrong and no gap was found. Part A is not itself in the family record's main note, but
the record cites it for (H_3) at q = 2, so these belong to the same new version.

| # | Where | Kind | What to change | Lean file |
|---|---|---|---|---|
| 19 | Lemma A2 | S | Shorter end of the argument. With Y the point of V/x of multiplicity 8 and W_9, W_10 the two planes not through Y: Z + Y lies in W_10 for every point Z of W_9, as in the note. Then for two different points Z_1, Z_2 of W_9: Y = (Z_1 + Y) + (Z_2 + Y) − (Z_1 + Z_2 + Y) lies in W_10, a contradiction. The steps "W_10 = {Z + Y}" and "Z_1 + Z_2 has μ ≥ 2" are not needed. | `TheoremAAux3.lean` (`ta_A2_mu_le`) |
| 20 | Lemma A3, Case 1 | S | "Eleven different lines" (distinctness in the double quotient) is not needed: a pair of blocks meeting in dimension k shares θ(k−2) = 0, 0, 1 planes through Y for k = 1, 2, 3, and the count Σ_Q (a(Q) − 1) = 2 gives u ≤ 3 directly. | `TheoremAAux3.lean` (`ta_A3_case1`), `TheoremAAux2.lean` (`ta_star_pairs`) |
| 21 | Lemma A3, Case 2 | E | The convexity step deserves its two lines: if all t ≤ 5 then Σ t(t+1) ≤ 6·14 = 84; otherwise one t_1 in [6, 9] and the rest sum to r = 14 − t_1, contributing at most r(r+1); t_1(t_1+1) + r(r+1) ≤ 120 for t_1 = 6, 7, 8, 9. | `TheoremAAux1.lean` (`ta_convex`) |
| 22 | Lemma A3, case split | E | The split is "some line through x has μ ≥ 11" (then it lies in all eleven blocks) against "all μ ≤ 10". | `TheoremAAux3.lean` (`ta_A3`) |
| 23 | Theorem A | S | Everything can be stated with cleared denominators: the local bound (2) times 42 is 14p + 18s + 4959 ≤ 21 d(d−1) + 383 d (d = deg, tight at d = 9 and d = 11); summed over the 127 points it gives 629793 ≤ 21 b(b−1) + 5745 b directly. E, Σe² and identity (1) need not appear. | `TheoremAAux3.lean` (`ta_local_bound`), `TheoremAAux4.lean` (`ta_global`) |
| 24 | General | E | C_q(n,k,2) is only meaningful because a cover exists (all k-spaces); the Lean statement needs this because the minimum of an empty set of sizes is 0 by convention. One sentence in the definitions suffices. | `TheoremAAux4.lean` (`ta_coverSizes_nonempty`) |

Consequence, machine-checked: `C2_8_5_2 : coveringNumber (ZMod 2) 8 5 = 79` with no hypothesis
(`CqCover/C2.lean`; via the general Part 1 at m = 3, q = 2, NOT via Part B of the 79 note, whose
enumeration Lemma B6 is therefore not needed for this result).

## `Hm_all_m.md` (the hypothesis (H_m) for m ≥ 4), formalized 27-28 Nov 2026

Machine-checked: `hypothesisH_of_four_le` (files `CqCover/H*.lean`, about 2,700 lines). Every step
formalized as written; nothing wrong and nothing suspected. The five certified inequalities are
checked by Lean itself (numerators taken from `Hm_certificate.py`, then `field_simp; ring` for
N/Δ, `ring` for the shifted form, `positivity`), so the Python certificate is no longer the only
evidence for them.

| # | Where | Kind | What to change | Lean file |
|---|---|---|---|---|
| 25 | Section 1 ("a set of b different blocks", "V has more than b different (2m−2)-spaces") | G, S | As in Part 1: everything holds for a family with repetitions (pairs of different blocks become pairs of different indices, dim(B ∩ B') up to 2m−2), so padding repeats a block and the remark about the number of (2m−2)-spaces can go. A repeated pair lies on θ_(2m−3) points with weight 1/θ_(2m−3) each, spans a (2m−2)-space in θ_(m−1) hyperplanes, and (L5) only needs t = 0, 1 or ≥ q+1. | `HSetup.lean`, `HPairs.lean`, `HLocal1.lean`, `HLocal5.lean` |
| 26 | (L5) | E | If M(x) is summed over all pairs including j = m−2 (where ω = 0, t = 0), the chord bound f(t) ≤ λ + μ t is also used at t = 0, which needs λ ≥ 0. The note states λ > 0 but does not say where it is used. | `HLocal5.lean` (`hF_le_chord`, `hMsum_le_chord`) |
| 27 | (L1) | S | Subtraction-free slice formulas: ε(Q) = X θ_(m−4) + e θ_(2m−4) and ε(K) = X θ_(m−4) + e θ_(2m−5) + (τ−1) q^(2m−4); equal to the note's forms by (I1). | `HLocal1.lean` (`hSlice_total`, `hSlice_hyp`) |
| 28 | Ranges (c), (c') | G | Range (c) (constant C) and the bound with C_4 hold for every q; only C_3 needs q = 2. | `HRanges.lean` |
| 29 | Proof of Theorem H | S | E' > 0 is not needed for the contradiction: R' ≤ c·E' for c the largest constant, and c·E' < R' for each of the constants. "ω_j < 1" is used only as ≤ 1. | `HMain.lean` (`hConfig_false_of_ineq`) |
| 30 | Remarks, the one on m = 3 | G | The geometric part ((L1)-(L5), identity (1), the ranges) is machine-checked for m ≥ 3; only X ≥ q^4 in the certified inequalities needs m ≥ 4. The remark "the inequality for C fails for q = 2 and q = 3" is true but C is not used for q = 2. At X = q^3: A and B hold for every q ≥ 3, C for every q ≥ 4 (machine-checked, rows 31-32); for q = 2 the inequalities with C_3, C_4 hold numerically (A·E' = 1092, B·E' ≈ 4122.9, C_3·E' ≈ 3318.7, C_4·E' = 4095, all below R' = 4161; NOT formalized, Lean uses Part A for q = 2). So the note could say: the same argument proves (H_3) for q ≥ 4, and for q = 3 after splitting one range. | `HMain.lean` (`hConfig_false_of_ineq`, valid for m ≥ 3) |

## (H_3) for q ≥ 3 (`dim7_H_all_q.md`, Part 2 of `Cq_8_5_2_general.md`), formalized 28 Nov 2026

Machine-checked: `hypothesisH_three_of_three_le` (`CqCover/H3.lean`, `H3Aux.lean`). Nothing wrong
was found in the two notes; the Lean proof does not follow them but reuses the ranges of
`Hm_all_m.md` at m = 3.

| # | Where | Kind | What to change | Lean file |
|---|---|---|---|---|
| 31 | `dim7_H_all_q.md` (q ≥ 4) | S | A separate hand proof is not needed: the ranges (a), (b), (c) of `Hm_all_m.md` with the constants A, B, C at X = q^3 give A·E' < R', B·E' < R', C·E' < R' for every q ≥ 4. Each is a polynomial inequality in q; after multiplying by the denominator and putting q = 4 + r all coefficients are positive (constant terms 17767125, 38105555, 1112400). E' and R' agree with the note's E and R. The note's own proof (ranges e ≤ q−1, q ≤ e ≤ 2q, e ≥ 2q with ρ_0) stays correct. | `H3Aux.lean` (`h3_ineq_A/B/C`), `H3.lean` (`h3_config_false_of_four_le`) |
| 32 | q = 3 (Part 2 of `Cq_8_5_2_general.md`; remark in `dim7_H_all_q.md`; the Proposition's "m = 3: the files cited in Part 2") | S, important | **The computer maximisation (`dim7_floor_general_q.py`) can be replaced by a hand proof.** X = 27, θ_2 = 13, E' = 1076, R' = 259016 (R'/E' ≈ 240.72). With the constant 240 (240·E' = 258240 < R'): e = 0: M ≤ 0; e = 1, 2: range (a), A = 1287/8 = 160.875; e = 3: range (b), B = 5985/26 ≈ 230.19; e = 4: 3 ∤ 4, so T ≤ θ_2 = 13, P ≤ 3·32·13 + 5·13 = 1313, D_4 = 992, M ≤ (9/13)·992 + (3/52)·1313, so (M − 16)/4 ≤ 38819/208 ≈ 186.63; e ≥ 5: M ≤ D_e, (D_e − e²)/e = 55 + 756/e ≤ 206.2. Only e = 4 needs more than the three ranges (there M ≤ D_e gives exactly C = 244). So Σ(M − e²) ≤ 240·E' < R', contradiction. | `H3.lean` (`h3_local_three`, `h3_config_false_three`), `H3Aux.lean` |
| 33 | q = 3, "the computation has nothing to spare (240.72 against 234.87)" | E | The margin is larger with the (L3)/(L4) bound of `Hm_all_m.md`: at e = 3 it gives P ≤ 966 and the constant 230.19, where Part 2's bound (B) gives P ≤ 1209 and 234.87. | `H3Aux.lean` (`h3_constB_three`) |
| 34 | The Proposition of `Cq_family_general_m.md` and of the README | S | Its proof can be stated uniformly: `Hm_all_m.md` for m ≥ 4; for m = 3 the same local estimates with q ≥ 4 (row 31), q = 3 (row 32), q = 2 (Part A). No computation remains anywhere in the proof of the Corollary; the scripts become cross-checks only. | `Corollary.lean` (`hypothesisHolds`, `familyCorollary`) |

## Nothing further pending

All notes behind the Corollary are formalized (28 Nov 2026). `bash check.sh` in `CqCover` passes:
`familyCorollary : FamilyCorollary` (every finite field, every m ≥ 3, no hypothesis) depends only
on `propext`, `Classical.choice`, `Quot.sound`. A v1.1 of the record could (a) state that the
Corollary is machine-checked and cite the Lean project, (b) apply rows 1-34, (c) include the Lean
sources (49 files) or a link to them. Publishing is the user's action.
