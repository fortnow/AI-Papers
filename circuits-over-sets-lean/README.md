# Lean formalization: MC(∪,∩,¯,+,×) is undecidable

Lean 4 / Mathlib formalization of the reduction in the draft *The membership problem for
circuits over sets of natural numbers is undecidable* (Lance Fortnow with Claude, version 4,
December 11, 2026), which answers the question of McKenzie and Wagner from Fortnow's 2003
blog post [Circuits over sets of natural numbers](https://blog.computationalcomplexity.org/2003/01/circuits-over-sets-of-natural-numbers.html).
Toolchain `leanprover/lean4:v4.36.0`, Mathlib `v4.36.0`. Statement numbers below refer to
version 4 of the draft.

## What is machine-checked

Everything in the draft from Fact 3 to the reduction of Theorem 1, with **one hypothesis**:
the statement of Ayoub's three-primes theorem (Theorem 11). The final theorems are

```lean
theorem Circ.main_reduction (h : ThreePrimesInAP) (D : List DEq) :
    (eval (reduce D)).Nonempty ↔ DSolvable D

theorem Circ.main_membership (h : ThreePrimesInAP) (D : List DEq) :
    0 ∈ eval (.mul (.const 0) (reduce D)) ↔ DSolvable D

theorem Circ.main_nonmembership (h : ThreePrimesInAP) (D : List DEq) :
    0 ∈ eval (.inter (.const 0) (.compl (.mul (.const 0) (reduce D)))) ↔ ¬ DSolvable D

theorem Circ.main_reduction01 (h : ThreePrimesInAP) (D : List DEq) :
    Std01 (reduce01 D) ∧ ((eval (reduce01 D)).Nonempty ↔ DSolvable D)
```

Here

* `Formula` is the syntax of formulas over `{n}`, `∪`, `∩`, complement, `+`, `×`, and
  `Formula.eval : Formula → Set ℕ` is the McKenzie–Wagner semantics (Mathlib's pointwise
  `+` and `*` on sets);
* `D : List DEq` is a system of equations `y_i = 1`, `y_i = y_j + y_k`, `y_i = y_j · y_k`, and
  `DSolvable D` says it has a solution in ℕ;
* `reduce : List DEq → Formula` is the formula `F_D` of the draft. It is an ordinary
  computable `def` (no `noncomputable`, no choice), so the reduction is a program; `Axioms.lean`
  runs it on small systems;
* `reduce01 D` is `reduce D` with every constant replaced by a formula over `{0}`, `{1}`;
  `Std01` says that all input gates are `{0}` or `{1}`;
* `ThreePrimesInAP` is the *statement* of Ayoub's theorem: for `k ≥ 1` and `b₁,b₂,b₃` coprime
  to `k`, every sufficiently large odd `N ≡ b₁+b₂+b₃ (mod k)` is `p₁+p₂+p₃` with primes
  `p_i ≡ b_i (mod k)`.

The direction "`F_D` nonempty ⇒ `D` solvable" needs no hypothesis:

```lean
theorem Circ.reduce_sound (D : List DEq) : (eval (reduce D)).Nonempty → DSolvable D
```

`Circ.reduce_correct` is the same equivalence under the weaker hypothesis that is actually used
(Corollary 12 for the moduli `2^m`, `m ≥ 6`, and the residues 5 and 7):

```lean
def SixPrimes (M r : ℕ) : Prop :=
  ∀ v, ∃ p : ℕ → ℕ, (∀ s < 6, (p s).Prime ∧ p s % M = r) ∧ p 0 + p 1 + p 2 = p 3 + p 4 + p 5 + M * v

theorem Circ.reduce_correct (h5 : ∀ m, 6 ≤ m → SixPrimes (2 ^ m) 5)
    (h7 : ∀ m, 6 ≤ m → SixPrimes (2 ^ m) 7) (D : List DEq) :
    (eval (reduce D)).Nonempty ↔ DSolvable D
```

There is no `sorry` and no added axiom: `Axioms.lean` prints, for each main theorem,
`[propext, Classical.choice, Quot.sound]`.

## What is not formalized

1. **Ayoub's theorem** itself (a hypothesis, as above). Mathlib has neither Vinogradov's
   theorem nor Siegel–Walfisz.
2. **MRDP.** The theorems say that `reduce` is a correct many-one reduction from solvability of
   systems `D` to non-emptiness (and to membership of 0). That solvability of such systems is
   undecidable, and the passage from one polynomial equation to such a system, are not
   formalized; so the word "undecidable" does not appear in a Lean statement.
3. **Polynomial time and size.** `reduce` is a program, and `mOf D` is defined as the least
   `m ≥ 6` with `2^m ≥` the number of tags, as in the draft, but no bound on
   `(reduce D).size` or on running time is proved.
4. **Corollary 2** (completeness for `R_tt(Σ₁)`): the upper bound is from Barth et al. and the
   truth-table argument is not formalized. The remark on division is not formalized.
5. Circuits. Only formulas (trees) are formalized; a formula is a circuit, so hardness for
   formulas is the stronger statement.

## Correspondence with the draft

| Draft | Lean | File |
|---|---|---|
| Fact 3 (`2^x+1 ∣ 2^y+1`) | `d_dvd_d_iff` | `NumberTheory.lean` |
| Lemma 4 (POW, P_τ, PF, EP, OM, Q) | `mem_fPow`, `mem_fP`, `mem_fPF`, `mem_fEP`, `mem_fOM`, `mem_fQ` | `Formula.lean` |
| Proposition 5, arithmetic form | `gadget` | `Gadget.lean` |
| Proposition 5, for the formula MUL | `mem_fMUL` | `Mul.lean` |
| `enc`, OneBit, uniqueness of `x` | `enc`, `mem_fOneBit`, `enc_inj` | `Tags.lean` |
| Lemma 7 (restriction) | `restriction` | `Tags.lean` |
| Definition 8 | `Constraint`, `Constraint.WF`, `Constraint.Sat`, `System` | `Tags.lean` |
| Lemma 9 (patterns) | `Constraint.mem_pat` | `Tags.lean` |
| Proposition 10 | `System.mem_formula`, `System.nonempty_iff` | `Tags.lean` |
| Theorem 11 (Ayoub) | `ThreePrimesInAP` (statement only) | `Main.lean` |
| Corollary 12 | `SixPrimes`, `sixPrimes_of_threePrimes` | `Dioph.lean`, `Main.lean` |
| Proposition 13, signed-sum identity | `signed_sum` | `Dioph.lean` |
| Proposition 13, abstract constraints | `compile_sound`, `compile_complete` | `Dioph.lean` |
| Proposition 13, tags | `tag_sound`, `tag_complete`, `tag_wf`, `sysOf_wf`, `sysOf_sol` | `Reduce.lean` |
| Theorem 1 | `main_reduction`, `main_membership`, `main_nonmembership` | `Main.lean` |
| "inputs {0},{1} suffice" | `eval_numeral`, `main_reduction01` | `Inputs01.lean` |

## Where the Lean construction differs from the draft

The mathematics is the same; the bookkeeping was chosen to be easy to verify.

* Every abstract constraint gets a block of 48 fresh tags (the draft gives 4 tags to an
  addition and none to `u = 1`), and `T` is the set of all tags below the first unused one,
  whether or not a constraint mentions them. Unused tags are free coordinates and do no harm.
* Each product equation gets `90 + m` fresh variables: `A_s`, `B_t`, `Z_st`, the partial sums
  of the two linear equations and of the two sides of the product equation, and `m` doublings
  for `M·y_i`. The draft only says "auxiliary variables for the partial sums".
* Corollary 12 is derived from the three-primes statement alone. The draft takes a large prime
  `p ≡ r (mod M)` from Dirichlet's theorem; the Lean proof gets it from a first application of
  the three-primes statement.
* Sections 2–4 are proved for every modulus `M ≥ 48` (`M ≥ 8` for the gadget), not only powers
  of two. Powers of two are used only for the doublings in Section 5.

No statement of the draft had to be changed.

## Review of the formalization

The formalization was written by Claude and then reviewed separately by Claude
(December 11, 2026). The review:

* rebuilt the project from a clean checkout against the official Mathlib `v4.36.0` release
  (`lake-manifest.json` pins `leanprover-community/mathlib4` at that tag);
* printed (`#print`) every definition that occurs in the final statements (`Formula`,
  `Formula.eval`, `DEq`, `DEq.Holds`, `DSolvable`, `ThreePrimesInAP`, `SixPrimes`, `Std01`,
  `reduce`) and compared them with the paper;
* confirmed that the sources contain no `sorry`, `admit`, `axiom`, `native_decide`,
  `set_option`, `unsafe` or `implemented_by`, and that `#print axioms` gives only
  `propext`, `Classical.choice`, `Quot.sound`;
* since a false hypothesis would make `main_reduction` vacuous, checked `ThreePrimesInAP`
  numerically for the moduli 16, 64, 256 and the residues 5, 7 used by the reduction. Up to
  3·10⁶, every odd `N ≡ 3r (mod k)` beyond 10,255 is a sum of three primes `≡ r (mod k)`;
* added `reduce_sound` and an example in `Axioms.lean` showing that the unsolvable system
  `y₀ = 1, y₀ = y₀ + y₀` gives an empty `F_D`, with no hypothesis.

## Building

```
lake exe cache get     # fetch Mathlib's compiled files
lake build
lake env lean Axioms.lean
```

`Axioms.lean` prints the axioms of the main theorems and evaluates the reduction on two tiny
systems. Expected output of the evaluations: for `y₀ = 1`, `m = 8`, `F_D` has 9674 nodes
(547766 after expanding the constants to `{0}`, `{1}`); for `y₀ = y₁·y₂`, `m = 13`
(`M = 8192`), 4618 tags and 376 tagged constraints.

## Files

| File | Lines | Content |
|---|---|---|
| `NumberTheory.lean` | 141 | divisibility among the numbers `2^e+1` |
| `Gadget.lean` | 200 | the five conditions characterise `(2^a+1)(2^b+1)(2^{ab}+1)` |
| `Formula.lean` | 368 | syntax, semantics, the basic definable sets |
| `Mul.lean` | 160 | the formula MUL |
| `Tags.lean` | 354 | tagged systems and the formula `F_S` |
| `Dioph.lean` | 629 | Diophantine systems → abstract constraints |
| `Reduce.lean` | 272 | abstract constraints → tagged system; `reduce` |
| `Main.lean` | 108 | Ayoub's statement, Corollary 12, main theorems |
| `Inputs01.lean` | 115 | constants from `{0}` and `{1}` |
