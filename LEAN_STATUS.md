# Lean 4 formalization of the family theorem: status

Started 27 Nov 2026. Source being formalized: version 1.0 of the Zenodo record
(doi 10.5281/zenodo.24517782): `Cq_family_general_m.md` (the Theorem, Part 1 and the construction),
then the notes that prove the hypothesis (H_m).

Since tag v1.0 (the verified state) only documentation has changed: `docs/NOTE_CHANGES.md` is now the
corrected list published with version 1.1 of the record, `docs/check_output_2026-11-28.txt` is added,
and this file and the README were brought up to date. No Lean file and not `check.sh`.

## Where it stands (28 Nov 2026, 00:40): COMPLETE, no hypothesis

**The Corollary is proved in Lean with no hypothesis:**

    for every finite field K and every m ≥ 3:
    C_q(3m-1, 2m-1, 2) = q^(2m) + q^m + q^2 + q + 1      (q = |K|)

`bash check.sh` ends with "RESULT: COMPLETE": specification unchanged (hash-locked after the author's
audit on 27 Nov), build ok, 49 files in the proof (about 7,600 lines), no `sorry` / `axiom` /
`native_decide`, and each of these depends only on `propext`, `Classical.choice`, `Quot.sound`:

| Lean name | Proposition of `Spec.lean` / statement | File |
|---|---|---|
| `familyTheorem` | `FamilyTheorem`: if (H_m) then C_q(3m-1,2m-1,2) = b* | `Main.lean` |
| `hypothesisHolds` | `HypothesisHolds`: (H_m) for every finite field and m ≥ 3 | `Corollary.lean` |
| `familyCorollary` | `FamilyCorollary`: C_q(3m-1,2m-1,2) = b*, no hypothesis | `Corollary.lean` |
| `C2_8_5_2` | `coveringNumber (ZMod 2) 8 5 = 79` | `C2.lean` |
| `hypothesisH_of_four_le` | (H_m) for m ≥ 4 (`Hm_all_m.md`) | `HMain.lean` (+ `H*.lean`) |
| `hypothesisH_two_three` | (H_3) for q = 2, i.e. C_2(7,4,2) ≥ 85 (Part A of the 79 note) | `TheoremA.lean` (+ `TheoremAAux1-4`) |
| `hypothesisH_three_of_three_le` | (H_3) for q ≥ 3 | `H3.lean`, `H3Aux.lean` |

What this does and does not mean: the kernel of Lean has checked every step against the statements
in `Spec.lean`, which the author read and approved. It has not been read by a mathematician, and the
novelty of the result (literature check of 22 Nov) is a separate question that Lean does not touch.
By-products that are also machine-checked: C_q(3m-2, 2m-2, 2) ≥ q^(2m)+q^m+q^3+q^2+1 for all m ≥ 3
and q (for example C_2(10,6,2) ≥ 285 and C_2(7,4,2) ≥ 85).

The (H_3) cases did not follow the route of the notes: q ≥ 4 uses the ranges of `Hm_all_m.md` at
X = q^3, and q = 3 uses the same local estimates with one range split (constant 240 against
R'/E' ≈ 240.72), so the computer maximisation the notes relied on for q = 3 is not needed.

Build note: `HCert.lean` (the five certified inequalities) takes about 6 minutes and 6.5 GB of RAM
when it has to be rebuilt; it imports only Mathlib, so that happens only if it is edited itself.

What was learned about the mathematics while formalizing Part 1 (the full list, row by row with
the place in the note, is `docs/NOTE_CHANGES.md`; version 1.1 of the Zenodo record takes it into
account):
- No step of Part 1 was found wrong and no statement had to be changed.
- The note takes a set of different blocks. The Lean proof takes an indexed family, repetitions
  allowed, and every lemma holds in that generality (Lemma 3(c), Lemma 7 and Lemma 8 are proved by
  per-index identities; in Lemma 7 a repeated copy of a block is excluded by the same equality case
  that excludes partners of higher index).
- Lemma 7's chain of inequalities became one exact identity
  Σ_{y∉B} (e(y) + q·T_y − q) = −q^m Σ_{j≠i} w_j (w_j − 1); the two bullet cases of §7 are not needed.
- Lemma 5, second stage: proved by a shorter double count (only over the hyperplanes through the
  point that do not contain A).
- The construction is proved without the trace form: any K-hyperplane through one of the
  F_{q^m}-hyperplanes works, and the count is exact because a section of dimension 2m−1 > m cannot
  lie in two of them.
- The final inequality of §9 is handled for all m ≥ 3 at once.

## Verified from scratch (28 Nov 2026, tag v1.0)

`lake clean CqCover` followed by one run of `bash check.sh` (2 compilers at a time): RESULT:
COMPLETE, 49 files, 18 minutes. Three earlier from-scratch attempts the same morning failed with
`failed to read file ...olean` for prebuilt Mathlib files. Cause, from the Windows System log
(event 2004, "low virtual memory condition", at the times of the failures): each compiler commits
7 to 8 GB when it loads Mathlib and `HCert.lean` up to about 12 GB, and with 4 or more at once the
machine's commit limit (48 GB RAM + 4 GB page file, about 24 GB of it in use by other programs) was
reached. Not a proof error; incremental builds never ran that many compilers at once. During the
passing run the lowest free virtual memory was 10 GB and Windows logged no such event.
A bare `lake clean` must not be used: it also deletes Mathlib's prebuilt files.

## Setup

- Lean 4.36.0 through elan (`%USERPROFILE%\.elan\bin`), Mathlib v4.36.0 with its prebuilt cache
  (`.lake`, about 7 GB).
- Build: in Git Bash `export PATH="$HOME/.elan/bin:$PATH"`, then `lake build` in the project folder
  (about 20-30 s per changed file). Never run `lake update` or `lake clean` (they would rebuild Mathlib).
- The completeness test: `bash check.sh` in the project folder.
- Installer kept in `..\lean_setup` (from github.com/leanprover/elan, official release).

## Decisions

1. **Kiermaier-Kurz is not passed in as a hypothesis, and no theory of divisible codes is built.**
   Nothing in the notes imports their theorem: every slice / divisibility step is proved directly
   (Lemma 4, Lemma 5, and step (L3) of `Hm_all_m.md`, which is a four-line complement count).
2. **(H_m) is an explicit hypothesis of `FamilyTheorem`**, exactly as in the published Theorem.
   Discharging it is the next stages.
3. **Blocks as an indexed family in the lower bound** (repetitions allowed), so that a cover with
   fewer than b* - 1 blocks is padded by repeating a block (`Padding.lean`).
4. Index convention: `theta q j` = number of points of a `j`-dimensional space = the note's θ_(j-1).
5. Nothing is done in quotient spaces: the points of V/x are the lines of V through x (`linesIn`).

## Rules of the repository (adopted 27 Nov 2026)

1. **The specification is one small file, `CqCover/Spec.lean`** (definitions and the three target
   propositions, no proofs). It is audited by the author and then locked: its SHA-256 goes into
   `SPEC.sha256`, and `check.sh` fails if the file changes. A proof difficulty is never a reason to
   edit it.
2. **`bash check.sh` decides what is proved.** It passes only with an unchanged spec, a clean build,
   no `sorry` / `admit` / `axiom` declaration / `native_decide` / `implemented_by` in any file the
   root file `CqCover.lean` imports (directly or indirectly), and every `#print axioms` line of
   `Audit.lean` (nine theorems, among them `familyTheorem`, `hypothesisHolds`, `familyCorollary` and
   `C2_8_5_2`) listing exactly `propext`, `Classical.choice`, `Quot.sound`. Files of later
   stages are not scanned until they are added to `CqCover.lean`.
3. **Stuck on Lean or broken mathematics?** A helper that cannot prove a statement reports the goal
   it is stuck on; it does not change the statement. Statements are written and compiled first, each
   helper proves one file, and every reported proof is rebuilt first-hand before it counts.
4. **No truncated subtraction.** Identities are stated without subtraction or after substituting
   m = 3 + r; θ_(m-4) is `theta q (m - 3)`, which is 0 at m = 3 as it must be.

## Files of the proved Theorem (all rebuilt first-hand on 27 Nov, standard axioms only)

| File | Content |
|---|---|
| `CqCover/Spec.lean` | THE SPECIFICATION: `IsLineCover`, `coverSizes`, `coveringNumber`, `bStar`, `HypothesisH`, and the propositions `FamilyTheorem`, `HypothesisHolds`, `FamilyCorollary` |
| `CqCover/Theta.lean` | `theta`, identities (I1) `theta_add`, (I2) `theta_sq`, (I3) `theta_cross`, monotonicity |
| `CqCover/Count.lean` | points of a subspace, subspaces between two subspaces, hyperplanes through a subspace |
| `CqCover/Setup.lean`, `Part1Defs.lean` | `Config` (indexed family of b* - 1 blocks), `deg`; `points`, `hyperplanes`, `exc`, `excOn`, `tIn`, `uOf`, `mOf` (sums in ℤ) |
| `Lemma1.lean`, `Lemma1Aux.lean` | Lemma 1: `deg_ge`, `light_point` |
| `Excess.lean`, `ExcessAux.lean` | `exc_nonneg`, `excOn_top` (E), remarks (1a) `heavy_of_inf`, (1b) `light_blocks` |
| `Lemma2.lean`, `Lemma2Aux.lean` | Lemma 2: `tIn_ge` (the only place where (H_m) enters), `uOf_nonneg` |
| `Lemma3.lean`, `Lemma3Aux.lean`, `Lemma3b.lean` | Lemma 3 (a)-(e); `exc_le` (e ≤ q^2+q-1) |
| `Lemma4.lean` | `linesIn`, `eps`; the slice formula `slice_total`, `slice_hyperplane` |
| `Lemma5.lean`, `Lemma5Aux.lean` | Lemma 5: `exc_ge_of_mspace` |
| `Lemma6.lean` | `pairCount`; Lemma 6: `slice_2m`, `exc_ge_of_pairCount_zero` |
| `Lemma7.lean`, `Lemma7Aux.lean` | Lemma 7: `mOf_block_pos` |
| `Lemma8.lean` | `IsFull`, `exists_full`; Lemma 8: `full_disjoint`, `full_excess` |
| `Section9.lean` | §9: `config_false_of_pos` |
| `Padding.lean` | `lower_bound_of_no_config` (from indexed families to covers given as finite sets) |
| `Conclusion.lean` | `config_false`, `lower_bound_of_config` |
| `Construction.lean`, `ConstructionAux.lean`, `ConstructionAux2.lean` | the one-section construction: `construction` (b* ∈ coverSizes), with `FiniteField.Extension` |
| `Main.lean`, `Audit.lean` | `lower_bound`, `upper_bound`, `familyTheorem`; the axioms print-out |

About 3,600 lines of Lean in these files.

## The hypothesis (H_m): how each case is proved

| Piece | Source | Lean |
|---|---|---|
| m ≥ 4, all q | `Hm_all_m.md`: pair count, (L1)-(L5), three ranges, five certified inequalities (checked by Lean itself) | `HSetup`, `HDegree`, `HPairs`, `HLocal1/3/4/5`, `HRanges`, `HCert`, `HIneq`, `HMain`; the geometric part is stated for m ≥ 3 |
| m = 3, q = 2 | Part A of `C2_8_5_2_equals_79.md` (by hand, no computation) | `TheoremA.lean`, `TheoremAAux1-4.lean` |
| m = 3, q ≥ 4 | ranges (a), (b), (c) of `Hm_all_m.md` at X = q^3; three polynomial inequalities in q | `H3Aux.lean`, `H3.lean` |
| m = 3, q = 3 | same local estimates, range e ≥ 4 split into e = 4 (chord bound) and e ≥ 5; constant 240 | `H3.lean` |

Possible later work (not needed for the result), to be done together in one release with its own
from-scratch check, because each item changes a verified file: bring the comments in the Lean files
from version 1.0 of the notes to the current wording and section numbers; the two stale comments in
`check.sh` ("the final theorem", "about 10 GB" for `HCert.lean`); a fallback for systems without
`sha256sum`; linter clean-up; removing the per-file `#print axioms` lines.

## How to check what is really proved

`bash check.sh`. Lines 2-4 must say ok and list exactly `[propext,Classical.choice,Quot.sound]`;
line 1 says whether the specification is the audited one.
