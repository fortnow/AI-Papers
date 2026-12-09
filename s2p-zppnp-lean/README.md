# Lean formalization of Theorem A (S2P vs ZPP^NP)

Companion to the paper [*A Relativized World Where ZPP^NP Is Not Contained in S2P*](../s2p-zppnp-oracle.pdf) by Lance
Fortnow (December 2026), which constructs an oracle relative to which AM ∩ coAM ⊄ S2P. This
project formalizes the paper's query lower bound for symmetric decision tree protocols
(Theorem 4 of the paper, called Theorem A below). Lean 4.36.0 with Mathlib v4.36.0, one file of about 720 lines, `S2P/TheoremA.lean`.

**Status: Theorem A is machine-checked.** `S2P.no_S2_protocol` has no `sorry`, and
`lake env lean Axioms.lean` reports that it depends only on `propext`, `Classical.choice`
and `Quot.sound`.

Build: `lake exe cache get && lake build`, then `lake env lean Axioms.lean`.

## What the theorem says

* `DTree ι`: Boolean decision trees over variables `ι`, with `eval`, `path`, `depth`.
* A cell is `(b, r, c)`: matrix `b`, row `r : R`, column `c : C`. An input is a map from
  cells to bits.
* `IsSide m b₀ x`: matrix `!b₀` has a 1 in every row and matrix `b₀` has at least `m`
  all-zero rows. Yes-inputs are side `false`, no-inputs are side `true`.
* `Correct m T` for `T : Y → Z → DTree (Cell R C)`: every yes-input has a `y` with
  `T y z` accepting for all `z`; every no-input has a `z` with `T y z` rejecting for all `y`.
* `no_S2_protocol`: if `|Y|, |Z| ≤ 2^q`, every tree has depth at most `k`,
  `1 ≤ m ≤ |R|`, and
  `2^(q(q+1)+1) * ((q+1)k)^(|R|-m+1) < |C|^(|R|-m+1)`, then `¬ Correct m T`.

`Axioms.lean` also contains a concrete instance of the theorem (2 x 8 matrices, one-bit
certificates, depth 1) and an example showing `Correct` is satisfiable (1 x 1 matrices).

## What is not formalized

The oracle construction (Section 5 of the paper): the diagonalization, the AM and coAM
protocols for L(A), and the step from "polynomial-time predicate with the rest of the
oracle fixed" to a family of decision trees. Nothing about Turing machines is in Lean.

## Where the Lean proof differs from the paper

* Lemma 1 is used through its conclusion: "evades" asks that the erased input and the base
  get the same value from the relevant trees, not that the probed rows avoid S.
* Certificates are arbitrary finite types of size at most `2^q`.
* The hypothesis is multiplicative, so no logarithm appears.
* `Y(x)` and `Z(x)` are any valid certificate, chosen classically, not the least one.
* Lemma 3 is `card_caught_le`, an induction on the number of hints, in place of an explicit
  encoding.
