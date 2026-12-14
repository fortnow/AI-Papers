# Lean formalization: MC(∪,∩,¯,+,×) is undecidable

Lean 4 / Mathlib formalization of the reduction in the draft *The membership problem for
circuits over sets of natural numbers is undecidable* (Lance Fortnow with Claude, version 5,
December 14, 2026). The draft answers the question of McKenzie and Wagner from Fortnow's 2003
blog post [Circuits over sets of natural numbers](https://blog.computationalcomplexity.org/2003/01/circuits-over-sets-of-natural-numbers.html).
Toolchain `leanprover/lean4:v4.36.0`, Mathlib `v4.36.0`. Statement numbers below refer to
version 5 of the draft.

Version 5 uses the fixed-modulus construction: the gadget works with the numbers
`2^(L·e)+1` for `L = 2^k`, `k ≥ 3`, so the primes in it only need to be taken modulo 16. As a
result the number theory needed is two fixed instances of Ayoub's three-primes theorem,
not the theorem for infinitely many moduli as in version 4.

## What is machine-checked

Everything in the draft from Fact 3 to the reduction of Theorem 1, with **two hypotheses**:
the instances of Ayoub's three-primes theorem for the modulus 16 and the residues 5 and 7.
The final theorems are

```lean
def ThreePrimesMod16 (r : ℕ) : Prop :=
  ∃ N₀, ∀ N, N₀ ≤ N → N % 16 = 3 * r % 16 →
    ∃ p₁ p₂ p₃, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧
      p₁ % 16 = r ∧ p₂ % 16 = r ∧ p₃ % 16 = r ∧ N = p₁ + p₂ + p₃

theorem Circ.main_reduction (h5 : ThreePrimesMod16 5) (h7 : ThreePrimesMod16 7)
    (D : List DEq) : (eval (reduce D)).Nonempty ↔ DSolvable D

theorem Circ.main_membership (h5 : ThreePrimesMod16 5) (h7 : ThreePrimesMod16 7)
    (D : List DEq) : 0 ∈ eval (.mul (.const 0) (reduce D)) ↔ DSolvable D

theorem Circ.main_nonmembership (h5 : ThreePrimesMod16 5) (h7 : ThreePrimesMod16 7)
    (D : List DEq) :
    0 ∈ eval (.inter (.const 0) (.compl (.mul (.const 0) (reduce D)))) ↔ ¬ DSolvable D

theorem Circ.main_reduction01 (h5 : ThreePrimesMod16 5) (h7 : ThreePrimesMod16 7)
    (D : List DEq) : Std01 (reduce01 D) ∧ ((eval (reduce01 D)).Nonempty ↔ DSolvable D)

theorem Circ.main_reduction_of_ayoub (h : ThreePrimesInAP) (D : List DEq) :
    (eval (reduce D)).Nonempty ↔ DSolvable D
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
* `ThreePrimesInAP` is the full statement of Ayoub's theorem: for `k ≥ 1` and `b₁,b₂,b₃`
  coprime to `k`, every sufficiently large odd `N ≡ b₁+b₂+b₃ (mod k)` is `p₁+p₂+p₃` with primes
  `p_i ≡ b_i (mod k)`. `threePrimesMod16_of_ayoub` derives the two instances from it.

The direction "`F_D` nonempty ⇒ `D` solvable" needs no hypothesis:

```lean
theorem Circ.reduce_sound (D : List DEq) : (eval (reduce D)).Nonempty → DSolvable D
```

There is no `sorry` and no added axiom: `Axioms.lean` prints, for each main theorem,
`[propext, Classical.choice, Quot.sound]`.

## What is not formalized

1. **Ayoub's theorem**, even the two instances used (hypotheses, as above). Mathlib has
   neither Vinogradov's theorem nor Siegel–Walfisz. Numerically, up to 3·10⁶ every
   `N ≡ 15 (mod 16)` other than 31 is a sum of three primes `≡ 5 (mod 16)`, and every
   `N ≡ 5 (mod 16)` other than 5 is a sum of three primes `≡ 7 (mod 16)`.
2. **MRDP.** The theorems say that `reduce` is a correct many-one reduction from solvability of
   systems `D` to non-emptiness (and to membership of 0). That solvability of such systems is
   undecidable, and the passage from one polynomial equation to such a system, are not
   formalized; so the word "undecidable" does not appear in a Lean statement.
3. **Polynomial time and size.** `reduce` is a program, and `kOf D` is defined as the least
   `k ≥ 3` with `2^k ≥` the number of columns, as in the draft, but no bound on
   `(reduce D).size` or on running time is proved. The formula is not optimized: every tag
   below `M = 16·2^k` is a coordinate, so `OneBit(T)` has `M` summands.
4. **Corollary 2** (completeness for `R_tt(Σ₁)`): the upper bound is from Barth et al. and the
   truth-table argument is not formalized. The remark on division is not formalized.
5. Circuits. Only formulas (trees) are formalized; a formula is a circuit, so hardness for
   formulas is the stronger statement.

## Correspondence with the draft

| Draft | Lean | File |
|---|---|---|
| Fact 3(a) (`2^x+1 ∣ 2^y+1`), scaled form | `d_dvd_d_iff`, `dL_dvd_iff`, `q_dvd` | `NumberTheory.lean` |
| Fact 3(b) (quotient `≡ u mod 2^L+1`; order `2u`) | `quot_modEq`, `quot_coprime`, `dvd_of_prime_dvd_dL` | `NumberTheory.lean` |
| Fact 3(d) (prime divisors of `2^L+1` are `≡ 1 mod 16`) | `prime_dvd_fermat_mod16`, `coprime_fermat` | `NumberTheory.lean` |
| Lemma 4 (POW_L, PF_L, EP_L, OM_L, Q) | `mem_fPowL`, `mem_fPFL`, `mem_fEPL`, `mem_fOML`, `mem_fQ`, `dL_mul_dL_mem_fQ` | `Formula.lean` |
| Proposition 5, arithmetic form (any `L`, any admissible classes) | `gadget` | `Gadget.lean` |
| Proposition 5, for the formula MUL_L | `mem_fMUL` | `Mul.lean` |
| `enc`, OneBit, uniqueness of `x` | `enc`, `mem_fOneBit`, `enc_inj` | `Tags.lean` |
| Lemma 7 (restriction) | `restriction` | `Tags.lean` |
| Definition 8 | `Constraint`, `Constraint.WF`, `Constraint.Sat`, `System` | `Tags.lean` |
| Lemma 9 (patterns) | `Constraint.mem_pat` | `Tags.lean` |
| Proposition 10 | `System.mem_formula`, `System.nonempty_iff` | `Tags.lean` |
| Theorem 11 (Ayoub) | `ThreePrimesInAP`, `ThreePrimesMod16` (statements only) | `Main.lean` |
| Corollary 12 | `SixPrimes`, `sixPrimes_of_mod16` | `Dioph.lean`, `Main.lean` |
| Proposition 13, signed-sum identity | `signed_sum` | `Dioph.lean` |
| Proposition 13, abstract constraints | `compile_sound`, `compile_complete` | `Dioph.lean` |
| Proposition 13, tags (column layout) | `block`, `tagged`, `sysOf_wf`, `tag_sound`, `tag_complete`, `sysOf_sol` | `Reduce.lean` |
| Theorem 1 | `main_reduction`, `main_membership`, `main_nonmembership` | `Main.lean` |
| "inputs {0},{1} suffice" | `eval_numeral`, `main_reduction01` | `Inputs01.lean` |

## Where the Lean construction differs from the draft

The mathematics and the tag layout are the draft's; the differences are in generality and
bookkeeping.

* Fact 3(b,c) and Proposition 5 are proved for every `L ≥ 1` and any two disjoint classes of
  odd primes coprime to `2^L+1` (`Classes`); Fact 3(d) supplies this for the classes 5 and 7
  modulo 16 when `L = 2^k`, `k ≥ 3`.
* Each product equation gets `94` fresh variables: `A_s`, `B_t`, `Z_st`, the partial sums
  of the two linear equations and of the two sides of the product equation, and four
  doublings for `16·y_i`.
* `compile_sound` (abstract constraints ⇒ solution of `D`) is proved for every modulus
  `2^m`; only completeness uses `m = 4`.
* Corollary 12 is derived from the three-primes statement alone: the large prime `p ≡ r`
  comes from a first application of it, not from Dirichlet's theorem.

## Review of the formalization

The formalization was written by Claude and then reviewed separately by Claude. The review
was first done for version 4 (December 11, 2026) and repeated for this version
(December 14, 2026). It:

* rebuilt the project from a clean checkout against the official Mathlib `v4.36.0` release
  (`lake-manifest.json` pins `leanprover-community/mathlib4` at that tag);
* printed (`#print`) every definition that occurs in the final statements (`Formula`,
  `Formula.eval`, `DEq`, `DEq.Holds`, `DSolvable`, `ThreePrimesMod16`, `ThreePrimesInAP`,
  `SixPrimes`, `Std01`, `reduce`) and compared them with the paper;
* confirmed that the sources contain no `sorry`, `admit`, `axiom`, `native_decide`,
  `set_option`, `unsafe` or `implemented_by`, and that `#print axioms` gives only
  `propext`, `Classical.choice`, `Quot.sound` (`sixPrimes_of_mod16` does not even use
  `Classical.choice`);
* since a false hypothesis would make `main_reduction` vacuous, checked `ThreePrimesMod16 5`
  and `ThreePrimesMod16 7` numerically up to 3·10⁶ (exceptions 31 and 5 only);
* includes an example in `Axioms.lean` showing that the unsolvable system
  `y₀ = 1, y₀ = y₀ + y₀` gives an empty `F_D`, with no hypothesis.

## Building

```
lake exe cache get     # fetch Mathlib's compiled files
lake build
lake env lean Axioms.lean
```

`Axioms.lean` prints the axioms of the main theorems and evaluates the reduction on two tiny
systems (about a minute). Expected output of the evaluations: for `y₀ = 1`, `k = 7`
(`L = 128`, tag modulus 2048), 1 tagged constraint, and `F_D` has 135140 nodes (67248096
after expanding the constants to `{0}`, `{1}`); for `y₀ = y₁·y₂`, `k = 8`, 340 tagged
constraints and 46145232 nodes.

## Files

| File | Lines | Content |
|---|---|---|
| `NumberTheory.lean` | 230 | the numbers `2^(Le)+1`: divisibility, the quotient mod `2^L+1`, orders |
| `Gadget.lean` | 221 | the five conditions characterise `D(a)·D(b)·D(ab)` |
| `Formula.lean` | 384 | syntax, semantics, the basic definable sets, scaled by `L` |
| `Mul.lean` | 178 | the formula MUL_L, classes mod 16 |
| `Tags.lean` | 357 | tagged systems and the formula `F_S` |
| `Dioph.lean` | 636 | Diophantine systems → abstract constraints |
| `Reduce.lean` | 224 | abstract constraints → tagged system (column layout); `reduce` |
| `Main.lean` | 116 | the three-primes statements, Corollary 12, main theorems |
| `Inputs01.lean` | 115 | constants from `{0}` and `{1}` |
