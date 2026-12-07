# Lean formalization of the adaptive oracle argument

Companion to the paper [Probabilistic Computation and Linear Time Revisited](../bpp-linear-time-oracle.pdf) and to the proof draft it was written from, `docs/draft-v2.md`. Lean 4 with Mathlib
(toolchain and Mathlib `v4.36.0`). About 4250 lines in 18 files.

**Status: the combinatorial theorem is fully machine-checked.** `BPP.main` in `BPP/Concrete.lean`
proves `MainStatement M` for every machine family `M`, with no `sorry`, and
`lake env lean Axioms.lean` reports that it depends only on `propext`, `Classical.choice` and
`Quot.sound`.

Build: `lake exe cache get && lake build`, then `lake env lean Axioms.lean`.
The files import `BPP/Prelude.lean`, a short list of Mathlib modules, rather than all of Mathlib.

## What the theorem says

`BPP/Statement.lean` (49 lines, with `BPP/DTree.lean` for the definitions) is all one has to read
to know what was proved.

* An entry is a triple `(i, x, u)` with `u` one of `8^|x|` values. A colouring is a map from entries
  to bits.
* A `MachineFamily` gives, for each machine index `i` and input `x`, a finite type of equiprobable
  paths and for each path a decision tree over the entries, of depth at most `|x|²`, querying only
  entries of length at most `|x|²`. Nothing else is assumed; in particular the trees for different
  inputs are unrelated, so the family is non-uniform.
* `Accepts` and `Rejects` mean more than 2/3, respectively fewer than 1/3, of the paths accept;
  `Valued` is their disjunction.
* `MainStatement M`: there is a colouring `c` such that for every `i`, either some input `x` has no
  value under `c`, or for all sufficiently long `x` the computation has a value `b` and at most a
  quarter of the entries `(i, x, u)` differ from `b`.

So relative to `c`, a machine that is a Monte Carlo machine on all inputs is decided, on long
inputs, by reading one random entry of the row of its input, with error at most 1/4.

## What is not formalized

Turing machines do not appear. The step from `MainStatement` to "there is an oracle A with
BPP^A = BPTIME^A(n)" is section 1 of the draft and is not in Lean: the encoding of entries as
strings `1^i 0 x u`, the fact that a machine with clock `n²` yields such trees, sampling a row in
linear time, hard-wiring the short inputs, and padding from `n²` to `n^k`. This is routine, but it
is where a mismatch between the statement here and the theorem one wants would hide, so it deserves
a careful reading.

## Layout

| File | Content | Draft |
|---|---|---|
| `DTree.lean` | decision trees, runs, `Accepts/Rejects/Valued` | 1 |
| `Statement.lean` | `MachineFamily`, `MainStatement` | 1 |
| `LemmaA.lean` | heavy sets, the double counting, `lemmaA_abstract` (Lemma A with the hybrid as a hypothesis) | 2, 4 |
| `Force.lean` | `force_rounds_le`: the round bound behind Force | 5.2 |
| `Params.lean` | size functions `gb`, `vb`, `hb`, `Cb`, tolerances `eta`; `exists_thr`, `numeric` | 8 |
| `Sys.lean` | all definitions: abstract system, stage data, members, closures, Force, the two passes, (S1)-(S4), the level statements | 2, 3, 5, 6 |
| `Basic.lean` | positions, members, tolerances | 2 |
| `Process.lean` | the generic pass: frozen set, rewriting, output | 5.1 |
| `Closure.lean` | Facts 1 and 2, size bounds, the counts of long-claimed and frozen entries | 2, 8 |
| `Conflict.lean` | conflict lemma at every position; existence of Force certificates | 5.2 |
| `Pass.lean` | Lemma P: (P1), (P2), (P3) | 5.3 |
| `LemmaAt.lean` | Lemma A at every position | 4 |
| `Levels.lean` | the induction over positions tying the three together | 4, 5 |
| `Norm.lean` | Lemma N | 6 |
| `Grow.lean` | Grow and Lemma G | 7 |
| `Stage.lean` | initial data, adding a survivor, the stage step, the sequence, the limit colouring, `main_sys` | 7 |
| `Concrete.lean` | the system of a machine family; `main` | 1 |

`docs/BLUEPRINT.md` is the dictionary between the draft and the Lean definitions, with the proof
of each module in terms of those definitions.

## Where the Lean proof differs from the draft

The kernel checks `main`; it does not check that the Lean proof is the proof in the draft. The
route is the same, with these changes, all made to simplify the formalization:

* Rows of equal length are processed in one step of a pass (long entries of all their certificate
  sets are frozen first, then the rows are rewritten). The draft processes rows one at a time.
* Force is specified, not computed: `forceZ` is any small set on which all members of the class
  agree about the row, and its existence is proved from the round bound and the conflict lemma.
* Lemma A and the conflict lemma are stated only for obligated rows.
* (S3) carries an explicit family of source sets; (S4) includes the quarter bound for rows inside
  the prefix.
* `Cb l = l * 2^(2l + 2 + l/8)` is a closed form, and thresholds are chosen so that
  `hb(i, L)² ≤ 2^(L/16)` beyond them (`exists_thr`).
* The limit colouring is never shown to be a member of a class. Each row is verified at a finite
  stage, using the normalized member of that stage, which agrees with the limit on every entry the
  row can query.
* The first stage starts with the prefix `m = 40`.

Since the definitions were adjusted until the proofs went through, an error in the draft could in
principle have been repaired silently in Lean. The two reviews of the draft and this formalization
are therefore evidence for the theorem, and somewhat weaker evidence for each sentence of the
draft.
