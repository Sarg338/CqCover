# CqCover: a Lean 4 proof of C_q(3m−1, 2m−1, 2) = q^(2m) + q^m + q² + q + 1

C_q(n, k, 2) is the smallest number of k-dimensional subspaces of F_q^n such that every
2-dimensional subspace lies in at least one of them. This repository contains a complete Lean 4
proof (with Mathlib) of

> **Corollary.** For every finite field with q elements and every m ≥ 3,
> C_q(3m−1, 2m−1, 2) = q^(2m) + q^m + q² + q + 1.

For example C_2(8,5,2) = 79, C_3(8,5,2) = 769, C_2(11,7,2) = 279.

The mathematics is the record "C_q(3m−1, 2m−1, 2) = q^(2m)+q^m+q²+q+1 for every m ≥ 3 and every q"
on Zenodo, doi [10.5281/zenodo.24517781](https://doi.org/10.5281/zenodo.24517781) (this DOI stands
for all versions of the record). The formalization was made from version 1.0 of its notes
(doi 10.5281/zenodo.24517782), and no error was found in them. `docs/NOTE_CHANGES.md` lists the
places where the formal proof is shorter, more general or more explicit than the written proofs of
version 1.0; later versions of the record revise the written proofs to follow the Lean proofs.

## What is proved

The file `CqCover/Spec.lean` (54 lines, no proofs) contains all definitions and the three target
propositions. It is the only file that has to be read to know what the result says.

| Proposition in `Spec.lean` | Meaning | Proof |
|---|---|---|
| `FamilyTheorem` | if (H_m) holds then C_q(3m−1, 2m−1, 2) = q^(2m)+q^m+q²+q+1 | `familyTheorem` in `CqCover/Main.lean` |
| `HypothesisHolds` | (H_m): C_q(3m−2, 2m−2, 2) ≥ q^(2m)+q^m+q³+q²+1, for every finite field and m ≥ 3 | `hypothesisHolds` in `CqCover/Corollary.lean` |
| `FamilyCorollary` | the Corollary above, with no hypothesis | `familyCorollary` in `CqCover/Corollary.lean` |

Also proved: `C2_8_5_2 : coveringNumber (ZMod 2) 8 5 = 79` (`CqCover/C2.lean`).

A finite field is a type `K` with `Field K` and `Fintype K` instances, so q runs over all prime
powers. `coveringNumber K n k` is the least cardinality of a finite set of k-dimensional subspaces
of `Fin n → K` that contains every 2-dimensional subspace in one of its members.

## How to check it

Requirements: [elan](https://github.com/leanprover/elan) (it installs the Lean version named in
`lean-toolchain`, 4.36.0), Git, a POSIX shell (Git Bash on Windows), about 8 GB of free RAM and
7 GB of disk for Mathlib.

    lake exe cache get      # downloads prebuilt Mathlib (v4.36.0); do this once
    bash check.sh

`check.sh` passes only if all of the following hold:

1. `CqCover/Spec.lean` is byte-identical to the audited version (SHA-256 in `SPEC.sha256`);
2. the whole project builds without errors;
3. no file used by the proof contains `sorry`, `admit`, an `axiom` declaration, `native_decide`
   or `implemented_by`;
4. `#print axioms` of each final theorem (listed in `CqCover/Audit.lean`) shows exactly
   `propext`, `Classical.choice`, `Quot.sound`, the three standard axioms of Lean with Mathlib.

Expected last line: `RESULT: COMPLETE`.

A full build of this project from scratch took 18 minutes with the default of 2 compilers at a time
(8-core, 16-thread machine). Most files take
20 to 30 seconds; `CqCover/HCert.lean` (five polynomial inequalities with up to 410 terms) takes
about 6 minutes and 6.5 GB of RAM.

Memory: on Windows every compiler process that imports Mathlib commits about 7 to 8 GB of virtual
memory, and `HCert.lean` up to about 12 GB. `check.sh` therefore runs at most 2 compilers at a time
(`CHECK_JOBS=n bash check.sh` changes that). With too many at once the build fails with
`failed to read file ...olean` for prebuilt Mathlib files, and Windows records "low virtual memory
condition" (System log, event 2004). That is the machine's commit limit (RAM plus page file), not a
proof error: lower `CHECK_JOBS`, or enlarge the page file.

To rebuild this project from scratch without deleting Mathlib, use `lake clean CqCover`. A bare
`lake clean` also deletes the prebuilt Mathlib files.

## Record of the verification

`docs/check_output_2026-11-28.txt` is the output of the from-scratch check of tag `v1.0`
(`lake clean CqCover`, then `bash check.sh`, 28 November 2026, 18 minutes, `RESULT: COMPLETE`).
The Lean files and `check.sh` have not changed since that tag; later commits touch documentation and
the CI configuration only.

Two things inside the verified files are older than this README and are left as they are, because
changing them would mean a new verification: the header of `CqCover/Spec.lean` cites the DOI of
version 1.0 of the record and says its hash is recorded in `LEAN_STATUS.md` (it is in `SPEC.sha256`),
and the comments in the Lean files quote version 1.0 of the notes (its wording and section numbers).

## What the check does and does not establish

It establishes that the statements in `Spec.lean` follow from the axioms above, as checked by the
Lean kernel. It does not establish that `Spec.lean` says what a reader thinks it says: read that
file. It says nothing about whether the result is new. The proof has not been read by a
mathematician.

## Layout

| Files | Content |
|---|---|
| `Spec.lean` | the specification |
| `Theta.lean`, `Count.lean` | numbers of points and subspaces, identities |
| `Setup.lean`, `Part1Defs.lean`, `Lemma1` … `Lemma8`, `Excess`, `Section9`, `Padding`, `Conclusion` | Part 1 of the note: the lower bound, assuming (H_m) |
| `Construction*.lean` | the upper bound (one hyperplane section of the cover of F_{q^m}³ by its hyperplanes) |
| `Main.lean` | `familyTheorem` |
| `H*.lean` | (H_m) for m ≥ 4: pair count, local estimates, certified inequalities (`HCert.lean`) |
| `H3.lean`, `H3Aux.lean` | (H_3) for q ≥ 3 |
| `TheoremA*.lean` | (H_3) for q = 2, that is, C_2(7,4,2) ≥ 85 |
| `Corollary.lean`, `C2.lean`, `Audit.lean` | the final statements and the axiom print-out |

`LEAN_STATUS.md` is the working ledger of the formalization (decisions, conventions, history).
Conventions worth knowing before reading the proofs: `theta q j` is the number of points of a
j-dimensional space (the note's θ_(j−1)); the blocks of a cover are an indexed family, repetitions
allowed; nothing is done in quotient spaces (the points of V/x are the lines of V through x).

## Licence

The Lean sources and scripts in this repository are released under the Apache License 2.0; see
`LICENSE`. (The mathematical notes on Zenodo have their own licence, CC BY 4.0.) Mathlib, on which
the proof depends, is also under Apache 2.0.

## How it was made

The statements were written first and compiled; the proofs were then written file by file with an
AI assistant (Claude), each file rebuilt and checked before it was accepted. The specification was
read and approved by the author of the notes and then locked by its hash.
