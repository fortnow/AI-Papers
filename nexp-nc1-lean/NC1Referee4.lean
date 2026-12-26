import NC1Elementary
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum

/-!
# Section 4 of `NC1-elementary.tex`: a referee and a team

Line numbers refer to `NC1-elementary.tex`. The paper numbers its items Definition 4.1,
Lemma 4.2 (`lem:short`), Lemma 4.3 (`lem:reducing`), Lemma 4.4 (`lem:divide`) and
Lemma 4.5 (`lem:referee`); to avoid confusion the labels are used below.

## Fully proved

* Definition 4.1 (`Vis`, `Low`, `Exposing`, `Reducing`) and the remarks after it:
  `Exposing.linear`, `Exposing.mono_gamma`, `Reducing.mono_g`, `Exposing.append`,
  `Exposing.restrict`, `Reducing.append`, `Reducing.restrict`, and the substitution principle
  (`substitution`, `Exposing.subst`, `Reducing.subst`).
* `lem:reducing` (line 648): `Exposing.reducing`, every `γ`-exposing map is `32γ`-reducing,
  from `Decoder.identity`, with the existence of the code (`gv`, `code_exists`: a
  Gilbert–Varshamov bound by the greedy argument) and all numeric claims.
* `lem:divide` (line 677): `divide`, with the induction `term_mem` and case (3) `step3`.
* `divide_products`: the two lemmas combined for the maps listing all products, with no
  hypothesis left open (shows that the hypotheses are satisfiable).

## Proved conditionally

* `lem:referee` (line 722): `referee_of_short` derives the referee identity, with explicit
  parameters, from the conclusion of `lem:short` taken as a hypothesis. The asymptotic
  statements (`n^{o(1)}`) are not formalized.

## Ingredients of `lem:short` (line 529); the lemma itself is not proved

* equation (eq:leib): `leibniz` (abstract), `leibniz_poly` (polynomial rings), with
  `pderivDeriv` showing that partial derivatives satisfy the laws used, incl. `∂_i² = 0`;
* sections in one variable: `section_one`;
* good functions: `Good`, `GoodPoly`, `good_output`, `exposing_of_good`, closure properties;
* Step 2: the algebra `step2_poly`, `step2_poly_zero` (the hypotheses of Step 1 follow from
  (i) and (ii)); claim (ii) `parity`, `odd_count`, `family_parity`; the Chernoff bound for one
  pair as a count `chernoff_pairs`; the parameter claims `step2_params`, `pairs_count`;
* Step 3: `step3_derivs`, the iteration `step3_iterate`, `grow_reach`, `dstep_iter`;
* conclusion and output count: `d_closed`, `gamma_log`, `small_subsets`, `tuples_count`.

Step 1 (the determinant) has its algebraic identity in `NC1.Referee.determinant` (file
`NC1.lean`); its use for good functions, the existence of the families `𝓕_a` of Step 2, the
passage from derivatives to sections in Step 3 and the final induction are not formalized.

## The model

`Bit = ZMod 2`. A *function* is a map `Ω → Bit`; these form a commutative ring and a
`Bit`-module. A *space* is a `Submodule Bit (Ω → Bit)`.

* `Det α` is the paper's `𝒟(α)`: the functions `ω ↦ f (α ω)`.
* `mono y S` is the monomial `y^S = ∏_{i ∈ S} y_i`.
* `Poly C y d` is the product `C · 𝒫_d(y)`: the span of the `φ · y^S` with `φ ∈ C`, `|S| ≤ d`.
* A real degree bound `(1 - 1/g)·s` is modelled by its integer part `((g - 1) * s) / g`
  (a monomial has degree at most a real number iff at most its integer part).
* Definition 4.1 is stated on the free space `(I → Bit) × (J → Bit) × (O → Bit)`.
* A bilinear map is a function `B` with coefficients `b` such that
  `B x y o = ∑ i, ∑ j, b o i j * x i * y j`.
* Functions with values in the polynomial ring `𝓡` are polynomials over the ring of functions.

No finiteness of `Ω` is needed anywhere.
-/
noncomputable section
namespace NC1
open Finset

namespace Referee4

/-! ## Function spaces -/

variable {Ω Ω₀ A A' J : Type}

theorem bit01 (b : Bit) : b = 0 ∨ b = 1 := by revert b; decide

/-- A product of bits is `1` exactly when all factors are `1`. -/
theorem prod_bit (S : Finset J) (b : J → Bit) :
    (∏ j ∈ S, b j) = if ∀ j ∈ S, b j = 1 then 1 else 0 := by
  split_ifs with h
  · exact prod_eq_one h
  · push Not at h
    obtain ⟨j, hj, ne⟩ := h
    exact prod_eq_zero hj ((bit01 _).resolve_right ne)

/-- The paper's `𝒟(α)`: the ring of functions determined by the value of `α`. -/
def Det (α : Ω → A) : Submodule Bit (Ω → Bit) where
  carrier := {φ | ∃ f : A → Bit, ∀ ω, φ ω = f (α ω)}
  add_mem' := by
    rintro φ φ' ⟨f, hf⟩ ⟨f', hf'⟩
    exact ⟨fun a => f a + f' a, fun ω => by simp [hf ω, hf' ω]⟩
  zero_mem' := ⟨fun _ => 0, fun _ => rfl⟩
  smul_mem' := by
    rintro c φ ⟨f, hf⟩
    exact ⟨fun a => c * f a, fun ω => by simp [hf ω]⟩

theorem Det.of {α : Ω → A} (f : A → Bit) : (fun ω => f (α ω)) ∈ Det α := ⟨f, fun _ => rfl⟩

theorem Det.mul {α : Ω → A} {φ φ' : Ω → Bit} (h : φ ∈ Det α) (h' : φ' ∈ Det α) :
    φ * φ' ∈ Det α := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨f', hf'⟩ := h'
  exact ⟨fun a => f a * f' a, fun ω => by simp [hf ω, hf' ω]⟩

theorem Det.one {α : Ω → A} : (1 : Ω → Bit) ∈ Det α := ⟨fun _ => 1, fun _ => rfl⟩

theorem Det.prod {ι : Type} {α : Ω → A} (s : Finset ι) (φ : ι → Ω → Bit)
    (h : ∀ i ∈ s, φ i ∈ Det α) : ∏ i ∈ s, φ i ∈ Det α :=
  prod_induction _ (· ∈ Det α) (fun _ _ => Det.mul) Det.one h

/-- If `α` is a function of `β` then `𝒟(α) ⊆ 𝒟(β)`. -/
theorem Det.mono {α : Ω → A} {β : Ω → A'} (r : A' → A) (h : ∀ ω, α ω = r (β ω)) :
    Det α ≤ Det β := by
  rintro φ ⟨f, hf⟩
  exact ⟨fun b => f (r b), fun ω => by rw [hf, h]⟩

/-- Substitution: `φ ↦ φ ∘ π` maps `𝒟(α)` into `𝒟(α ∘ π)`. -/
theorem Det.comp (π : Ω → Ω₀) {α : Ω₀ → A} {φ : Ω₀ → Bit} (h : φ ∈ Det α) :
    φ ∘ π ∈ Det (α ∘ π) := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, fun ω => hf (π ω)⟩

/-- The monomial `y^S`. -/
def mono (y : Ω → J → Bit) (S : Finset J) : Ω → Bit := fun ω => ∏ j ∈ S, y ω j

theorem mono_empty (y : Ω → J → Bit) : mono y ∅ = 1 := by
  funext ω; simp [mono]

/-- `y^S · y^{S'} = y^{S ∪ S'}`, because `φ² = φ`. -/
theorem mono_union [DecidableEq J] (y : Ω → J → Bit) (S S' : Finset J) :
    mono y S * mono y S' = mono y (S ∪ S') := by
  funext ω
  simp only [mono, Pi.mul_apply, prod_bit, forall_mem_union]
  split_ifs <;> simp_all

theorem mono_biUnion [DecidableEq J] {ι : Type} (y : Ω → J → Bit) (s : Finset ι)
    (P : ι → Finset J) : ∏ κ ∈ s, mono y (P κ) = mono y (s.biUnion P) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mono_empty]
  | insert a s ha ih => rw [prod_insert ha, ih, mono_union, biUnion_insert]

theorem mono_mem_Det (y : Ω → J → Bit) (S : Finset J) : mono y S ∈ Det y :=
  ⟨fun v => ∏ j ∈ S, v j, fun _ => rfl⟩

/-- The paper's product `C · 𝒫_d(y)`: the span of the `φ · y^S`, `φ ∈ C`, `|S| ≤ d`. -/
def Poly (C : Submodule Bit (Ω → Bit)) (y : Ω → J → Bit) (d : ℕ) : Submodule Bit (Ω → Bit) :=
  Submodule.span Bit {ψ | ∃ φ ∈ C, ∃ S : Finset J, S.card ≤ d ∧ ψ = φ * mono y S}

theorem Poly.gen {C : Submodule Bit (Ω → Bit)} {y : Ω → J → Bit} {d : ℕ} {φ : Ω → Bit}
    {S : Finset J} (hφ : φ ∈ C) (hS : S.card ≤ d) : φ * mono y S ∈ Poly C y d :=
  Submodule.subset_span ⟨φ, hφ, S, hS, rfl⟩

theorem Poly.mono_deg {C : Submodule Bit (Ω → Bit)} {y : Ω → J → Bit} {d d' : ℕ}
    (h : d ≤ d') : Poly C y d ≤ Poly C y d' :=
  Submodule.span_mono (by rintro ψ ⟨φ, hφ, S, hS, rfl⟩; exact ⟨φ, hφ, S, hS.trans h, rfl⟩)

/-- Multiplication by a fixed function maps a span into a space if it does so on generators. -/
theorem span_mul {gens : Set (Ω → Bit)} {N : Submodule Bit (Ω → Bit)} (q : Ω → Bit)
    (h : ∀ p ∈ gens, p * q ∈ N) {p : Ω → Bit} (hp : p ∈ Submodule.span Bit gens) :
    p * q ∈ N := by
  induction hp using Submodule.span_induction with
  | mem p hp => exact h p hp
  | zero => rw [zero_mul]; exact N.zero_mem
  | add a b _ _ ha hb => rw [add_mul]; exact N.add_mem ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact N.smul_mem c ha

/-- `C𝒫_d(y) · C𝒫_{d'}(y) ⊆ C𝒫_{d+d'}(y)` when `C` is closed under products. -/
theorem Poly.mul [DecidableEq J] {C : Submodule Bit (Ω → Bit)} {y : Ω → J → Bit} {d d' : ℕ}
    (hC : ∀ a ∈ C, ∀ b ∈ C, a * b ∈ C) {p p' : Ω → Bit}
    (hp : p ∈ Poly C y d) (hp' : p' ∈ Poly C y d') : p * p' ∈ Poly C y (d + d') := by
  refine span_mul p' (fun a ha => ?_) hp
  rw [mul_comm]
  refine span_mul a (fun b hb => ?_) hp'
  obtain ⟨φ, hφ, S, hS, rfl⟩ := ha
  obtain ⟨φ', hφ', S', hS', rfl⟩ := hb
  have e : φ' * mono y S' * (φ * mono y S) = (φ' * φ) * mono y (S' ∪ S) := by
    rw [← mono_union]; ring
  rw [e]
  exact Poly.gen (hC _ hφ' _ hφ) ((card_union_le _ _).trans (by omega))

theorem Poly.coef {C : Submodule Bit (Ω → Bit)} {y : Ω → J → Bit} {c : Ω → Bit} (hc : c ∈ C) :
    c ∈ Poly C y 0 := by
  have := Poly.gen (y := y) (d := 0) (S := ∅) hc (by simp)
  rwa [mono_empty, mul_one] at this

theorem Poly.prod [DecidableEq J] {ι : Type} {C : Submodule Bit (Ω → Bit)} {y : Ω → J → Bit}
    {d : ℕ} (hC : ∀ a ∈ C, ∀ b ∈ C, a * b ∈ C) (h1 : (1 : Ω → Bit) ∈ C) (s : Finset ι)
    (p : ι → Ω → Bit) (hp : ∀ κ ∈ s, p κ ∈ Poly C y d) :
    ∏ κ ∈ s, p κ ∈ Poly C y (s.card * d) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Poly.coef h1
  | insert a s ha ih =>
    rw [prod_insert ha, card_insert_of_notMem ha]
    have := Poly.mul hC (hp a (mem_insert_self _ _)) (ih fun κ hκ => hp κ (mem_insert_of_mem hκ))
    exact Poly.mono_deg (by rw [Nat.add_mul]; omega) this

/-- Substitution for `C · 𝒫_d(y)`. -/
theorem Poly.comp (π : Ω → Ω₀) {C : Submodule Bit (Ω₀ → Bit)} {C' : Submodule Bit (Ω → Bit)}
    (hC : ∀ c ∈ C, c ∘ π ∈ C') {y : Ω₀ → J → Bit} {d : ℕ} {p : Ω₀ → Bit}
    (hp : p ∈ Poly C y d) : p ∘ π ∈ Poly C' (y ∘ π) d := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨φ, hφ, S, hS, rfl⟩ := hp
    exact Poly.gen (hC φ hφ) hS
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul c a _ ha => exact Submodule.smul_mem _ c ha

/-! ## A linear code (Gilbert–Varshamov), used in `lem:reducing` -/

/-- The Hamming ball of radius `r` around zero in `μ → Bit`. -/
def ball (μ : Type) [Fintype μ] [DecidableEq μ] (r : ℕ) : Finset (μ → Bit) :=
  univ.filter fun v => hammingNorm v ≤ r

/-- The exponential-moment bound of the paper, `E 4^{-ω} = (5/8)^μ`, in integer form:
`4^{μ-r} · |ball r| ≤ 5^μ`. -/
theorem ball_bound (μ : Type) [Fintype μ] [DecidableEq μ] (r : ℕ) :
    4 ^ (Fintype.card μ - r) * (ball μ r).card ≤ 5 ^ Fintype.card μ := by
  have total : ∑ v : μ → Bit, ∏ κ : μ, (if v κ = 0 then 4 else 1 : ℕ) = 5 ^ Fintype.card μ := by
    have := prod_univ_sum (fun _ : μ => (univ : Finset Bit)) (fun _ b => (if b = 0 then 4 else 1 : ℕ))
    rw [Fintype.piFinset_univ] at this
    rw [← this]
    have five : ∑ b : Bit, (if b = 0 then 4 else 1 : ℕ) = 5 := by decide
    simp [five]
  rw [← total, mul_comm, ← smul_eq_mul, ← sum_const]
  refine (sum_le_sum fun v hv => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _)
  have hv' : hammingNorm v ≤ r := by unfold ball at hv; exact (mem_filter.mp hv).2
  rw [prod_ite, prod_const, prod_const_one, mul_one]
  apply Nat.pow_le_pow_right (by norm_num)
  have := card_filter_add_card_filter_not (s := (univ : Finset μ)) (fun κ => v κ = 0)
  have hn : hammingNorm v = (univ.filter fun κ => ¬ v κ = 0).card := rfl
  rw [card_univ] at this
  omega

/-- The arithmetic behind `(5/8)^μ ≤ 2^{-5(|T|+e)}` for `μ ≥ 8(|T|+e)`. -/
theorem code_arith (t e m : ℕ) (h : 8 * (t + e) ≤ m) : 2 ^ t * 16 ^ e * 5 ^ m ≤ 8 ^ m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  have h1 : 2 ^ t * 16 ^ e ≤ 32 ^ (t + e) := by
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) _) (Nat.pow_le_pow_left (by norm_num) _)
  have h2 : 32 ^ (t + e) * 5 ^ (8 * (t + e)) ≤ 8 ^ (8 * (t + e)) := by
    rw [pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (by norm_num) _
  have h3 : 5 ^ r ≤ 8 ^ r := Nat.pow_le_pow_left (by norm_num) _
  calc 2 ^ t * 16 ^ e * 5 ^ (8 * (t + e) + r)
      = (2 ^ t * 16 ^ e) * 5 ^ (8 * (t + e)) * 5 ^ r := by rw [pow_add]; ring
    _ ≤ 32 ^ (t + e) * 5 ^ (8 * (t + e)) * 5 ^ r :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
    _ ≤ 8 ^ (8 * (t + e)) * 8 ^ r := Nat.mul_le_mul h2 h3
    _ = 8 ^ (8 * (t + e) + r) := by rw [pow_add]

/-- Volume bound: for `μ ≥ 8(t+e)` the ball of radius `2e` has at most `2^{μ-t}` points. -/
theorem ball_small (μ : Type) [Fintype μ] [DecidableEq μ] (t e : ℕ)
    (h : 8 * (t + e) ≤ Fintype.card μ) :
    2 ^ t * (ball μ (2 * e)).card ≤ 2 ^ Fintype.card μ := by
  set m := Fintype.card μ
  have b := ball_bound μ (2 * e)
  have a := code_arith t e m h
  have pos : 0 < 4 ^ (m - 2 * e) := by positivity
  refine Nat.le_of_mul_le_mul_left ?_ pos
  have e16 : 4 ^ (m - 2 * e) * 16 ^ e = 4 ^ m := by
    rw [show (16 : ℕ) = 4 ^ 2 by norm_num, ← pow_mul, ← pow_add]
    congr 1; omega
  have e8 : (8 : ℕ) ^ m = 2 ^ m * 4 ^ m := by rw [← mul_pow]; norm_num
  have pos16 : 0 < 16 ^ e := by positivity
  refine Nat.le_of_mul_le_mul_left ?_ pos16
  calc 16 ^ e * (4 ^ (m - 2 * e) * (2 ^ t * (ball μ (2 * e)).card))
      = 2 ^ t * 16 ^ e * (4 ^ (m - 2 * e) * (ball μ (2 * e)).card) := by ring
    _ ≤ 2 ^ t * 16 ^ e * 5 ^ m := Nat.mul_le_mul_left _ b
    _ ≤ 8 ^ m := a
    _ = 16 ^ e * (4 ^ (m - 2 * e) * 2 ^ m) := by rw [e8, ← e16]; ring

/-- **Gilbert–Varshamov bound for generator matrices**, by the greedy argument: if
`2^{|T|} · |ball 2e| ≤ 2^μ`, there are vectors `M t ∈ F^μ` such that every nonempty
subset sum over `T` has weight greater than `2e`. -/
theorem gv {ι μ : Type} [DecidableEq ι] [Fintype μ] [DecidableEq μ] (e : ℕ) (T : Finset ι)
    (h : 2 ^ T.card * (ball μ (2 * e)).card ≤ 2 ^ Fintype.card μ) :
    ∃ M : ι → μ → Bit, ∀ A ⊆ T, A.Nonempty → 2 * e < hammingNorm (∑ t ∈ A, M t) := by
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨0, fun A hA ne => by
      rw [subset_empty] at hA; subst hA; exact absurd ne (by simp)⟩
  | insert a T ha ih =>
    rw [card_insert_of_notMem ha, pow_succ] at h
    have Vpos : 0 < (ball μ (2 * e)).card :=
      card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ _, by rw [hammingNorm_zero]; omega⟩⟩
    have dbl : 2 ^ T.card * 2 * (ball μ (2 * e)).card =
        2 ^ T.card * (ball μ (2 * e)).card + 2 ^ T.card * (ball μ (2 * e)).card := by ring
    have ppos : 0 < 2 ^ T.card * (ball μ (2 * e)).card := Nat.mul_pos (by positivity) Vpos
    obtain ⟨M, hM⟩ := ih (by omega)
    let C : Finset (μ → Bit) := T.powerset.image fun B => ∑ t ∈ B, M t
    let Bad : Finset (μ → Bit) :=
      C.biUnion fun c => univ.filter fun v => hammingNorm (v + c) ≤ 2 * e
    have hC : C.card ≤ 2 ^ T.card := card_image_le.trans (by rw [card_powerset])
    have hBad : Bad.card < (univ : Finset (μ → Bit)).card := by
      have one (c : μ → Bit) :
          (univ.filter fun v : μ → Bit => hammingNorm (v + c) ≤ 2 * e).card ≤
            (ball μ (2 * e)).card :=
        card_le_card_of_injOn (fun v => v + c)
          (fun v hv => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩)
          (fun v _ v' _ eq => add_right_cancel eq)
      have : Bad.card ≤ C.card * (ball μ (2 * e)).card :=
        card_biUnion_le_card_mul _ _ _ fun c _ => one c
      have univ_card : (univ : Finset (μ → Bit)).card = 2 ^ Fintype.card μ := by
        rw [card_univ, Fintype.card_fun, ZMod.card]
      rw [univ_card]
      calc Bad.card ≤ C.card * (ball μ (2 * e)).card := this
        _ ≤ 2 ^ T.card * (ball μ (2 * e)).card := Nat.mul_le_mul_right _ hC
        _ < 2 ^ T.card * 2 * (ball μ (2 * e)).card := by omega
        _ ≤ _ := h
    obtain ⟨v, -, hv⟩ := exists_mem_notMem_of_card_lt_card hBad
    refine ⟨Function.update M a v, fun A hA ne => ?_⟩
    by_cases haA : a ∈ A
    · have sub : A.erase a ⊆ T := by
        intro t ht
        rcases mem_insert.mp (hA (mem_of_mem_erase ht)) with r | r
        · exact absurd r (ne_of_mem_erase ht)
        · exact r
      rw [← add_sum_erase A _ haA, Function.update_self]
      have same : ∑ t ∈ A.erase a, Function.update M a v t = ∑ t ∈ A.erase a, M t :=
        sum_congr rfl fun t ht => Function.update_of_ne (ne_of_mem_erase ht) _ _
      rw [same]
      by_contra far
      apply hv
      exact mem_biUnion.mpr ⟨_, mem_image.mpr ⟨A.erase a, mem_powerset.mpr sub, rfl⟩,
        mem_filter.mpr ⟨mem_univ _, not_lt.mp far⟩⟩
    · have sub : A ⊆ T := (subset_insert_iff_of_notMem haA).mp hA
      have same : ∑ t ∈ A, Function.update M a v t = ∑ t ∈ A, M t :=
        sum_congr rfl fun t ht => Function.update_of_ne (by intro e; rw [e] at ht; exact haA ht) _ _
      rw [same]
      exact hM A sub ne

/-- The code of `lem:reducing`: for a finite message index type `τ` and `μ ≥ 8(|τ|+e)`, a
linear map `η ↦ ∑_t η_t • M_t` from `F^τ` to `F^μ` whose codewords are pairwise more than
`2e` apart. -/
theorem code_exists (τ μ : Type) [Fintype τ] [DecidableEq τ] [Fintype μ] [DecidableEq μ]
    (e : ℕ) (h : 8 * (Fintype.card τ + e) ≤ Fintype.card μ) :
    ∃ M : τ → μ → Bit,
      Decoder.Separated (fun (η : τ → Bit) (κ : μ) => ∑ t, η t * M t κ) e := by
  obtain ⟨M, hM⟩ := gv (μ := μ) e (univ : Finset τ) (ball_small μ _ e h)
  refine ⟨M, fun η η' ne => ?_⟩
  have A_ne : (univ.filter fun t => η t ≠ η' t).Nonempty := by
    by_contra hA
    apply ne
    funext t
    by_contra h'
    exact hA ⟨t, by simp [h']⟩
  have := hM _ (subset_univ _) A_ne
  have eq : -(fun κ => ∑ t, η t * M t κ) + (fun κ => ∑ t, η' t * M t κ) =
      ∑ t ∈ univ.filter (fun t => η t ≠ η' t), M t := by
    funext κ
    simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_apply, sum_filter]
    rw [← sum_neg_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro t _
    rcases bit01 (η t) with a | a <;> rcases bit01 (η' t) with b | b <;> simp [a, b, cancelBit]
  rw [hammingDist_eq_hammingNorm]
  show 2 * e < hammingNorm (-(fun κ => ∑ t, η t * M t κ) + (fun κ => ∑ t, η' t * M t κ))
  rw [eq]
  exact this

/-- A set with at least `m·γ` elements contains `m` disjoint subsets of `γ` elements. -/
theorem partition [DecidableEq J] (γ : ℕ) : ∀ (m : ℕ) (S : Finset J), m * γ ≤ S.card →
    ∃ P : ℕ → Finset J, (∀ κ < m, P κ ⊆ S ∧ (P κ).card = γ) ∧
      ∀ κ < m, ∀ κ' < m, κ ≠ κ' → Disjoint (P κ) (P κ')
  | 0, _, _ => ⟨fun _ => ∅, by simp, by simp⟩
  | m + 1, S, h => by
    have hγ : γ ≤ S.card := by nlinarith
    obtain ⟨S', hS', hc⟩ := exists_subset_card_eq hγ
    have rest : m * γ ≤ (S \ S').card := by
      rw [card_sdiff_of_subset hS', hc]
      have : (m + 1) * γ = m * γ + γ := by ring
      omega
    obtain ⟨P, hP, hd⟩ := partition γ m (S \ S') rest
    refine ⟨fun κ => if κ = m then S' else P κ, fun κ hκ => ?_, fun κ hκ κ' hκ' ne => ?_⟩
    · by_cases e : κ = m
      · simp [e, hS', hc]
      · simp only [e, if_false]
        exact ⟨(hP κ (by omega)).1.trans sdiff_subset, (hP κ (by omega)).2⟩
    · by_cases e : κ = m <;> by_cases e' : κ' = m
      · omega
      · simp only [e, e', if_true, if_false]
        exact (disjoint_of_subset_left (hP κ' (by omega)).1 sdiff_disjoint).symm
      · simp only [e, e', if_true, if_false]
        exact disjoint_of_subset_left (hP κ (by omega)).1 sdiff_disjoint
      · simp only [e, e', if_false]
        exact hd κ (by omega) κ' (by omega) ne

/-! ## Definition 4.1: exposing and reducing maps -/

section Exposing
variable {I O : Type}

/-- The set of all triples `(x, y, w) ∈ F^I × F^J × F^O` of Definition 4.1. -/
abbrev Free (I J O : Type) := (I → Bit) × (J → Bit) × (O → Bit)

/-- The coordinate `x` on the free space. -/
abbrev fX : Free I J O → I → Bit := fun ω => ω.1
/-- The coordinate `y` on the free space. -/
abbrev fY : Free I J O → J → Bit := fun ω => ω.2.1
/-- The coordinate `w` on the free space. -/
abbrev fW : Free I J O → O → Bit := fun ω => ω.2.2

/-- `Vis = 𝒟(y, w + B(x,y))`. -/
abbrev Vis (B : (I → Bit) → (J → Bit) → O → Bit) : Submodule Bit (Free I J O → Bit) :=
  Det fun ω : Free I J O => (fY ω, fW ω + B (fX ω) (fY ω))

/-- `Low_d = 𝒟(x,w) 𝒫_d(y)`. -/
abbrev Low (I J O : Type) (d : ℕ) : Submodule Bit (Free I J O → Bit) :=
  Poly (Det fun ω : Free I J O => (fX ω, fW ω)) fY d

/-- Definition 4.1: `B` is `γ`-exposing if `x_i y^S ∈ Vis + Low_{γ-1}` for all `i` and
all `|S| = γ`. (The definition only uses `B` as a function; bilinearity is a separate
hypothesis where it is needed.) -/
def Exposing (B : (I → Bit) → (J → Bit) → O → Bit) (γ : ℕ) : Prop :=
  ∀ (i : I) (S : Finset J), S.card = γ →
    (fun ω : Free I J O => ω.1 i) * mono fY S ∈ Vis B ⊔ Low I J O (γ - 1)

/-- Definition 4.1: `B` is `g`-reducing if `x^T y^S ∈ Vis + Low_{(1-1/g)|S|}` whenever
`|S| ≥ g|T|`. The real bound `(1-1/g)|S|` is replaced by its integer part. -/
def Reducing (B : (I → Bit) → (J → Bit) → O → Bit) (g : ℕ) : Prop :=
  ∀ (T : Finset I) (S : Finset J), g * T.card ≤ S.card →
    mono fX T * mono fY S ∈ Vis B ⊔ Low I J O (((g - 1) * S.card) / g)

/-- "In the definition `x_i` may be replaced by any linear form in `x`" (line 527). -/
theorem Exposing.linear {B : (I → Bit) → (J → Bit) → O → Bit} {γ : ℕ} (h : Exposing B γ)
    {τ : Type} (s : Finset τ) (c : τ → Bit) (idx : τ → I) (S : Finset J) (hS : S.card = γ) :
    (fun ω : Free I J O => ∑ t ∈ s, c t * ω.1 (idx t)) * mono fY S ∈
      Vis B ⊔ Low I J O (γ - 1) := by
  have e : (fun ω : Free I J O => ∑ t ∈ s, c t * ω.1 (idx t)) * mono fY S =
      ∑ t ∈ s, c t • ((fun ω : Free I J O => ω.1 (idx t)) * mono fY S) := by
    funext ω
    simp [Finset.sum_mul, mul_assoc]
  rw [e]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (h _ S hS)

/-- The `κ`th factor of the decoder polynomial, on bits. -/
theorem factor_bit : ∀ a c x ε : Bit,
    (c * a + ε) + a * (x + 1) = ε + a * (if x = c then 1 else 0) := by decide

/-- `⌊(1 - 1/G) s⌋ ≥ s - a` when `s ≤ a G`. -/
theorem red_bound (s a G : ℕ) (hG : 0 < G) (h : s ≤ a * G) : s - a ≤ ((G - 1) * s) / G := by
  rw [Nat.le_div_iff_mul_le hG]
  obtain ⟨n, rfl⟩ : ∃ n, G = n + 1 := ⟨G - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rcases le_total s a with h1 | h1
  · rw [Nat.sub_eq_zero_of_le h1]; simp
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h1
    simp only [Nat.add_sub_cancel_left]
    nlinarith

/-- The degree count of `lem:reducing`: `|A|(γ-1) + (μ-|A|)γ + |Z| = s - |A|`. -/
theorem degree_count (a m γ s : ℕ) (ha : a ≤ m) (hγ : 1 ≤ γ) (hm : m * γ ≤ s) :
    a * (γ - 1) + ((m - a) * γ + (s - m * γ)) = s - a := by
  obtain ⟨g, rfl⟩ : ∃ g, γ = g + 1 := ⟨γ - 1, by omega⟩
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le ha
  simp only [Nat.add_sub_cancel, Nat.add_sub_cancel_left]
  have e : (a + c) * (g + 1) = a * g + c * (g + 1) + a := by ring
  rw [e] at hm ⊢
  generalize a * g = p at *
  generalize c * (g + 1) = q at *
  omega

/-- **Lemma `lem:reducing` (line 648): every `γ`-exposing map is `32γ`-reducing.**
The hypothesis `1 ≤ γ` is the convention of the source note (`γ, g ≥ 1`); it is implicit
in the paper since `Low_{γ-1}` is used. Bilinearity of `B` is not needed. -/
theorem Exposing.reducing [DecidableEq I] [DecidableEq J]
    {B : (I → Bit) → (J → Bit) → O → Bit} {γ : ℕ} (hγ : 1 ≤ γ) (h : Exposing B γ) :
    Reducing B (32 * γ) := by
  intro T S hS
  obtain ⟨s, hs⟩ : ∃ s, s = S.card := ⟨_, rfl⟩
  obtain ⟨m, hm_def⟩ : ∃ m, m = s / γ := ⟨_, rfl⟩
  obtain ⟨e, he_def⟩ : ∃ e, e = m / 32 := ⟨_, rfl⟩
  rw [← hs] at hS ⊢
  -- the numeric claims of the first two lines of the proof
  have hm : 32 * T.card ≤ m := by
    rw [hm_def, Nat.le_div_iff_mul_le hγ]
    calc 32 * T.card * γ = 32 * γ * T.card := by ring
      _ ≤ s := hS
  have hmγ : m * γ ≤ s := by rw [hm_def]; exact Nat.div_mul_le_self s γ
  have hsm : s < γ * (m + 1) := by rw [hm_def]; exact Nat.lt_mul_div_succ s hγ
  have hme : 8 * (T.card + e) ≤ m := by omega
  have hes : s < (e + 1) * (32 * γ) := by
    have : m + 1 ≤ 32 * (e + 1) := by omega
    calc s < γ * (m + 1) := hsm
      _ ≤ γ * (32 * (e + 1)) := Nat.mul_le_mul_left _ this
      _ = (e + 1) * (32 * γ) := by ring
  -- the code and the partition of `S`
  obtain ⟨M, sep⟩ := code_exists (↥T) (Fin m) e
    (by rw [Fintype.card_coe, Fintype.card_fin]; exact hme)
  obtain ⟨P, hP, hd⟩ : ∃ P : Fin m → Finset J, (∀ κ, P κ ⊆ S ∧ (P κ).card = γ) ∧
      ∀ κ κ', κ ≠ κ' → Disjoint (P κ) (P κ') := by
    obtain ⟨P, hP, hd⟩ := partition γ m S (by rw [← hs]; exact hmγ)
    exact ⟨fun κ => P κ, fun κ => hP κ κ.2,
      fun κ κ' ne => hd κ κ.2 κ' κ'.2 (fun e => ne (Fin.ext e))⟩
  let code : (↥T → Bit) → Fin m → Bit := fun η κ => ∑ t, η t * M t κ
  let φ : (↥T → Bit) → Bit := fun η => ∏ t, η t
  let Y : Free I J O → J → Bit := fY
  let xT : Free I J O → (↥T → Bit) := fun ω t => ω.1 t
  let U : Finset J := univ.biUnion P
  let Z : Finset J := S \ U
  have hU : U ⊆ S := biUnion_subset.mpr fun κ _ => (hP κ).1
  have hUcard : U.card = m * γ := by
    show ((univ : Finset (Fin m)).biUnion P).card = m * γ
    rw [card_biUnion (s := (univ : Finset (Fin m))) (t := P) fun κ _ κ' _ ne => hd κ κ' ne]
    rw [sum_congr rfl fun κ _ => (hP κ).2]
    simp
  have hZcard : Z.card = s - m * γ := by rw [card_sdiff_of_subset hU, hUcard, hs]
  -- masked linear forms
  have lin (κ : Fin m) := h.linear (univ : Finset ↥T) (fun t => M t κ) (fun t => (t : I))
    (P κ) (hP κ).2
  choose ν hν ε hε hνε using fun κ => Submodule.mem_sup.mp (lin κ)
  -- the visible function `Θ`
  let Θ : Free I J O → Bit := mono Y Z * ∑ ξ : Fin m → Bit,
    Decoder.hat code φ e ξ • ∏ κ, (ν κ + mono Y (P κ) * (fun _ => ξ κ + 1))
  have Yvis (S' : Finset J) : mono Y S' ∈ Vis B := ⟨fun p => ∏ j ∈ S', p.1 j, fun _ => rfl⟩
  have Θvis : Θ ∈ Vis B :=
    Det.mul (Yvis Z) (Submodule.sum_mem _ fun ξ _ => Submodule.smul_mem _ _
      (Det.prod _ _ fun κ _ => Submodule.add_mem _ (hν κ)
        (Det.mul (Yvis _) ⟨fun _ => ξ κ + 1, fun _ => rfl⟩)))
  -- the error terms
  let R : Free I J O → Bit := ∑ A ∈ (univ : Finset (Finset (Fin m))) with e < A.card,
    (fun ω => Decoder.psi code φ e A (xT ω)) *
      ((∏ κ ∈ A, ε κ) * ((∏ κ ∈ univ \ A, mono Y (P κ)) * mono Y Z))
  have key : mono fX T * mono Y S = Θ + R := by
    funext ω
    have fac (ξ : Fin m → Bit) (κ : Fin m) : ν κ ω + mono Y (P κ) ω * (ξ κ + 1) =
        ε κ ω + mono Y (P κ) ω * (if ξ κ = code (xT ω) κ then 1 else 0) := by
      have h1 := congrFun (hνε κ) ω
      simp only [Pi.add_apply, Pi.mul_apply] at h1
      have h2 : ν κ ω = (ν κ ω + ε κ ω) + ε κ ω := by rw [add_assoc, cancelBit, add_zero]
      have h3 : code (xT ω) κ = ∑ t : ↥T, M t κ * ω.1 t := sum_congr rfl fun t _ => mul_comm _ _
      rw [h2, h1, ← h3]
      exact factor_bit _ _ _ _
    have dec := Decoder.identity sep φ (xT ω) (fun κ => mono Y (P κ) ω) (fun κ => ε κ ω)
    have Θω : Θ ω = mono Y Z ω * ∑ ξ : Fin m → Bit, Decoder.hat code φ e ξ *
        ∏ κ, (ε κ ω + mono Y (P κ) ω * (if ξ κ = code (xT ω) κ then 1 else 0)) := by
      simp only [Θ, Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, Finset.prod_apply,
        Pi.add_apply, smul_eq_mul, fac]
    have hφ : φ (xT ω) = mono fX T ω := prod_coe_sort T (fun i => ω.1 i)
    have hS' : (∏ κ, mono Y (P κ) ω) * mono Y Z ω = mono Y S ω := by
      have := congrFun (show (∏ κ : Fin m, mono Y (P κ)) * mono Y Z = mono Y S by
        rw [mono_biUnion, mono_union, union_sdiff_of_subset hU]) ω
      simpa only [Pi.mul_apply, Finset.prod_apply] using this
    rw [Pi.add_apply, Θω, dec]
    simp only [R, Finset.sum_apply, Pi.mul_apply, Finset.prod_apply]
    rw [hφ, mul_add, ← hS', add_assoc, mul_sum, ← sum_add_distrib, sum_eq_zero, add_zero]
    · ring
    · intro A _
      rw [show ∀ p q r z : Bit, z * (p * (q * r)) + p * (q * (r * z)) =
        (z * (p * (q * r))) + (z * (p * (q * r))) from fun p q r z => by ring, cancelBit]
  have CD : ∀ a ∈ Det (fun ω : Free I J O => (fX ω, fW ω)),
      ∀ b ∈ Det (fun ω : Free I J O => (fX ω, fW ω)),
      a * b ∈ Det (fun ω : Free I J O => (fX ω, fW ω)) := fun a ha b hb => Det.mul ha hb
  have Rlow : R ∈ Low I J O (((32 * γ - 1) * s) / (32 * γ)) := by
    refine Submodule.sum_mem _ fun A hA => ?_
    have hA' : e < A.card := (mem_filter.mp hA).2
    have hAm : A.card ≤ m := by simpa using card_le_univ A
    have c1 : (fun ω => Decoder.psi code φ e A (xT ω)) ∈ Low I J O 0 :=
      Poly.coef ⟨fun p => Decoder.psi code φ e A (fun t => p.1 t), fun _ => rfl⟩
    have c2 : ∏ κ ∈ A, ε κ ∈ Low I J O (A.card * (γ - 1)) :=
      Poly.prod CD Det.one A ε fun κ _ => hε κ
    have c3 : (∏ κ ∈ univ \ A, mono Y (P κ)) * mono Y Z ∈
        Low I J O ((m - A.card) * γ + (s - m * γ)) := by
      rw [mono_biUnion, mono_union]
      have cardle : (((univ \ A).biUnion P) ∪ Z).card ≤
          (m - A.card) * γ + (s - m * γ) := by
        refine (card_union_le _ _).trans ?_
        rw [hZcard]
        have := card_biUnion_le_card_mul (univ \ A) P γ
          fun κ _ => (hP κ).2.le
        rw [card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin] at this
        omega
      have := Poly.gen (C := Det fun ω : Free I J O => (fX ω, fW ω)) (y := Y) Det.one cardle
      rwa [one_mul] at this
    have all := Poly.mul CD c1 (Poly.mul CD c2 c3)
    refine Poly.mono_deg ?_ all
    rw [zero_add, degree_count _ _ _ _ hAm hγ hmγ]
    refine red_bound s A.card (32 * γ) (by omega) (hes.le.trans ?_)
    exact Nat.mul_le_mul_right _ hA'
  have := Submodule.add_mem_sup Θvis Rlow
  rw [← key] at this
  exact this

end Exposing

/-! ## Substitution, and functions of bits as polynomials -/

/-- The substitution principle of Section 4 applied to a reducing map: the inclusion of
Definition 4.1, proved for free bits, holds for arbitrary tuples of functions. -/
theorem Reducing.subst {I O : Type} {B : (I → Bit) → (J → Bit) → O → Bit} {g : ℕ}
    (h : Reducing B g) (x : Ω → I → Bit) (y : Ω → J → Bit) (w : Ω → O → Bit)
    (T : Finset I) (S : Finset J) (hS : g * T.card ≤ S.card) :
    mono x T * mono y S ∈ Det (fun ω => (y ω, w ω + B (x ω) (y ω))) ⊔
      Poly (Det fun ω => (x ω, w ω)) y (((g - 1) * S.card) / g) := by
  obtain ⟨v, hv, r, hr, e⟩ := Submodule.mem_sup.mp (h T S hS)
  let π : Ω → Free I J O := fun ω => (x ω, y ω, w ω)
  have e' : mono x T * mono y S = v ∘ π + r ∘ π := by
    funext ω
    exact (congrFun e (π ω)).symm
  have hv' : v ∘ π ∈ Det (fun ω => (y ω, w ω + B (x ω) (y ω))) := Det.comp π hv
  have hc : ∀ c ∈ Det (fun ω : Free I J O => (fX ω, fW ω)), c ∘ π ∈ Det fun ω => (x ω, w ω) :=
    fun c hc => Det.comp π hc
  have hr0 := Poly.comp π hc hr
  have hr' : r ∘ π ∈ Poly (Det fun ω => (x ω, w ω)) y (((g - 1) * S.card) / g) := hr0
  rw [e']
  exact Submodule.add_mem_sup hv' hr'

theorem bit_eq : ∀ a c : Bit, a + (c + 1) = 1 → a = c := by decide

/-- Every function of a tuple of bits is a multilinear polynomial in them:
`𝒟(y)` is spanned by the monomials `y^S`. -/
theorem Det_le_span_mono [Fintype J] [DecidableEq J] (y : Ω → J → Bit) :
    Det y ≤ Submodule.span Bit (Set.range (mono y)) := by
  rintro φ ⟨f, hf⟩
  have mul_mem : ∀ a ∈ Submodule.span Bit (Set.range (mono y)),
      ∀ b ∈ Submodule.span Bit (Set.range (mono y)),
      a * b ∈ Submodule.span Bit (Set.range (mono y)) := by
    intro a ha b hb
    refine span_mul b (fun p hp => ?_) ha
    rw [mul_comm]
    refine span_mul p (fun q hq => ?_) hb
    obtain ⟨S, rfl⟩ := hp
    obtain ⟨S', rfl⟩ := hq
    rw [mono_union]
    exact Submodule.subset_span ⟨_, rfl⟩
  have one_mem : (1 : Ω → Bit) ∈ Submodule.span Bit (Set.range (mono y)) :=
    Submodule.subset_span ⟨∅, mono_empty y⟩
  have ind (c : J → Bit) : (fun ω => if y ω = c then (1 : Bit) else 0) ∈
      Submodule.span Bit (Set.range (mono y)) := by
    have e : (fun ω => if y ω = c then (1 : Bit) else 0) =
        ∏ j, ((fun ω => y ω j) + (fun _ => c j + 1)) := by
      funext ω
      rw [Finset.prod_apply, prod_bit]
      have iff : (y ω = c) ↔ ∀ j ∈ (univ : Finset J),
          ((fun ω => y ω j) + (fun _ => c j + 1) : Ω → Bit) ω = 1 :=
        ⟨fun h j _ => by
          show y ω j + (c j + 1) = 1
          rw [h, ← add_assoc, cancelBit, zero_add],
         fun h => funext fun j => bit_eq _ _ (h j (mem_univ _))⟩
      by_cases h : y ω = c
      · rw [if_pos h, if_pos (iff.mp h)]
      · rw [if_neg h, if_neg (mt iff.mpr h)]
    rw [e]
    refine prod_induction _ (· ∈ Submodule.span Bit (Set.range (mono y)))
      (fun a b ha hb => mul_mem a ha b hb) one_mem fun j _ => Submodule.add_mem _ ?_ ?_
    · exact Submodule.subset_span ⟨{j}, by funext ω; simp [mono]⟩
    · have : (fun _ : Ω => c j + 1) = (c j + 1) • (1 : Ω → Bit) := by funext ω; simp
      rw [this]
      exact Submodule.smul_mem _ _ one_mem
  have e : φ = ∑ c : J → Bit, f c • (fun ω => if y ω = c then (1 : Bit) else 0) := by
    funext ω
    rw [hf, Finset.sum_apply]
    simp
  rw [e]
  exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (ind c)

/-- `𝒟(α, y) = 𝒟(α) 𝒟(y) ⊆ 𝒟(α) 𝒫_{|J|}(y)`. -/
theorem Det_pair_le [Fintype J] [DecidableEq J] (α : Ω → A) (y : Ω → J → Bit) :
    Det (fun ω => (α ω, y ω)) ≤ Poly (Det α) y (Fintype.card J) := by
  rintro φ ⟨f, hf⟩
  have e : φ = ∑ c : J → Bit,
      (fun ω => f (α ω, c)) * (fun ω => if y ω = c then (1 : Bit) else 0) := by
    funext ω
    rw [hf, Finset.sum_apply]
    simp
  rw [e]
  refine Submodule.sum_mem _ fun c _ => ?_
  rw [mul_comm]
  refine span_mul _ (fun p hp => ?_)
    (Det_le_span_mono y ⟨fun v => if v = c then 1 else 0, fun _ => rfl⟩)
  obtain ⟨S, rfl⟩ := hp
  rw [mul_comm]
  exact Poly.gen ⟨fun a => f (a, c), fun _ => rfl⟩ (card_le_univ S)

/-! ## Arithmetic of the induction in `lem:divide` -/

theorem bern_aux (n : ℕ) : ∀ k, n ^ (k + 1) + (k + 1) * n ^ k ≤ (n + 1) ^ (k + 1)
  | 0 => by simp
  | k + 1 => by
    have ih := bern_aux n k
    have e : (n ^ (k + 1) + (k + 1) * n ^ k) * (n + 1) =
        n ^ (k + 1 + 1) + (k + 1 + 1) * n ^ (k + 1) + (k + 1) * n ^ k := by ring
    calc n ^ (k + 1 + 1) + (k + 1 + 1) * n ^ (k + 1)
        ≤ (n ^ (k + 1) + (k + 1) * n ^ k) * (n + 1) := by rw [e]; exact Nat.le_add_right _ _
      _ ≤ (n + 1) ^ (k + 1) * (n + 1) := Nat.mul_le_mul_right _ ih
      _ = (n + 1) ^ (k + 1 + 1) := by ring

/-- `(1 - 1/G)^G ≤ 1/2`. -/
theorem bern (G : ℕ) (hG : 1 ≤ G) : 2 * (G - 1) ^ G ≤ G ^ G := by
  obtain ⟨n, rfl⟩ : ∃ n, G = n + 1 := ⟨G - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h := bern_aux n n
  have h' : n ^ (n + 1) ≤ (n + 1) * n ^ n := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.le_succ n)
  linarith

/-- The claim `(1 - 1/G)^{Gl} ≤ 2^{-l}` of line 716. -/
theorem pow_bound (G l a : ℕ) (hG : 1 ≤ G) (ha : G * l ≤ a) : (G - 1) ^ a * 2 ^ l ≤ G ^ a := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le ha
  calc (G - 1) ^ (G * l + r) * 2 ^ l = (2 * (G - 1) ^ G) ^ l * (G - 1) ^ r := by
        rw [pow_add, pow_mul, mul_pow]; ring
    _ ≤ (G ^ G) ^ l * G ^ r :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (bern G hG) l) (Nat.pow_le_pow_left (Nat.sub_le _ _) r)
    _ = G ^ (G * l + r) := by rw [pow_add, pow_mul]

/-- After `Gl` reductions by the factor `1 - 1/G`, a degree below `2^l` is zero. -/
theorem deg_zero {G l a s : ℕ} (hG : 1 ≤ G) (ha : G * l ≤ a)
    (h : G ^ a * s ≤ (G - 1) ^ a * (2 ^ l - 1)) : s = 0 := by
  by_contra hs
  have pb := pow_bound G l a hG ha
  have pos : 0 < G ^ a := by positivity
  have two : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have h1 : G ^ a ≤ G ^ a * s := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hs)
  have h2 : (G - 1) ^ a * 2 ^ l = (G - 1) ^ a * (2 ^ l - 1) + (G - 1) ^ a := by
    obtain ⟨t, ht⟩ : ∃ t, 2 ^ l = t + 1 := ⟨2 ^ l - 1, by omega⟩
    rw [ht, Nat.add_sub_cancel]; ring
  have h3 : (G - 1) ^ a = 0 := by omega
  rw [h3, zero_mul] at h
  omega

/-- One reduction step for the degree invariant. -/
theorem step_deg {G a s s' D : ℕ} (h : G ^ a * s ≤ (G - 1) ^ a * D)
    (h' : G * s' ≤ (G - 1) * s) : G ^ (a + 1) * s' ≤ (G - 1) ^ (a + 1) * D := by
  calc G ^ (a + 1) * s' = G ^ a * (G * s') := by ring
    _ ≤ G ^ a * ((G - 1) * s) := Nat.mul_le_mul_left _ h'
    _ = (G - 1) * (G ^ a * s) := by ring
    _ ≤ (G - 1) * ((G - 1) ^ a * D) := Nat.mul_le_mul_left _ h
    _ = (G - 1) ^ (a + 1) * D := by ring

/-- The degree count of case (3): `(1-1/g)|S'| + |E| ≤ (1-1/G)|S|` with `G = 3g`. -/
theorem step3_arith {g e s' s t : ℕ} (hg : 1 ≤ g) (h3 : s' + e ≤ s + t) (he : e ≤ t)
    (hs : 3 * g * t ≤ s) : e + ((g - 1) * s') / g ≤ ((3 * g - 1) * s) / (3 * g) := by
  rw [Nat.le_div_iff_mul_le (by omega)]
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
  have hq : ((n + 1 - 1) * s') / (n + 1) * (n + 1) ≤ (n + 1 - 1) * s' := Nat.div_mul_le_self _ _
  simp only [Nat.add_sub_cancel] at hq ⊢
  generalize (n * s') / (n + 1) = q at hq ⊢
  have e2 : 3 * (n + 1) - 1 = 3 * n + 2 := by omega
  rw [e2]
  have A := Nat.mul_le_mul_left n h3
  nlinarith

/-- The degree count of case (4): `(1-1/g)|T| ≤ (1-1/G)|T|` with `G = 3g`. -/
theorem step4_arith {g t' t : ℕ} (hg : 1 ≤ g) (h : t' ≤ ((g - 1) * t) / g) :
    3 * g * t' ≤ (3 * g - 1) * t := by
  have h1 := (Nat.le_div_iff_mul_le (by omega)).mp h
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h1
  have e2 : 3 * (n + 1) - 1 = 3 * n + 2 := by omega
  rw [e2]
  nlinarith

/-! ## Case (3) of `lem:divide`: substituting `w = ζ + B(x,y)` -/

section Step3
variable {I O : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [DecidableEq O]

/-- "This writes `y^S υ^T` as a sum of products `ζ^E x^{T'} y^{S'}` with `|E|,|T'| ≤ |T|`
and `|S| ≤ |S'| ≤ |S|+|T|`" (line 700), where `υ^T = x^{T₁} w^{T₂}` and `ζ = w + B(x,y)`.
The counts proved are slightly sharper: `|T'|+|E| ≤ |T|` and `|S'|+|E| ≤ |S|+|T₂|`. -/
theorem step3_expand {B : (I → Bit) → (J → Bit) → O → Bit} (b : O → I → J → Bit)
    (hB : ∀ x y o, B x y o = ∑ i, ∑ j, b o i j * x i * y j)
    (x : Ω → I → Bit) (y : Ω → J → Bit) (w : Ω → O → Bit) (T2 : Finset O) :
    ∀ (T1 : Finset I) (S : Finset J),
      mono x T1 * mono y S * mono w T2 ∈ Submodule.span Bit
        {ψ | ∃ (E : Finset O) (T' : Finset I) (S' : Finset J),
          T'.card + E.card ≤ T1.card + T2.card ∧ S.card ≤ S'.card ∧
          S'.card + E.card ≤ S.card + T2.card ∧
          ψ = mono (fun ω => w ω + B (x ω) (y ω)) E * (mono x T' * mono y S')} := by
  induction T2 using Finset.induction_on with
  | empty =>
    intro T1 S
    rw [mono_empty, mul_one]
    exact Submodule.subset_span ⟨∅, T1, S, by simp, le_rfl, by simp, by rw [mono_empty, one_mul]⟩
  | insert o T2 ho ih =>
    intro T1 S
    have hw : mono w (insert o T2) =
        (mono (fun ω => w ω + B (x ω) (y ω)) {o} +
          ∑ i, ∑ j, b o i j • (mono x {i} * mono y {j})) * mono w T2 := by
      funext ω
      simp only [mono, prod_insert ho, prod_singleton, Pi.mul_apply, Pi.add_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hB]
      congr 1
      rw [add_assoc]
      have cancel : ∀ a c c' : Bit, c = c' → a = a + (c + c') := by
        intro a c c' h; rw [h, cancelBit, add_zero]
      apply cancel
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    have dist : mono x T1 * mono y S *
        ((mono (fun ω => w ω + B (x ω) (y ω)) {o} +
          ∑ i, ∑ j, b o i j • (mono x {i} * mono y {j})) * mono w T2) =
        mono (fun ω => w ω + B (x ω) (y ω)) {o} * (mono x T1 * mono y S * mono w T2) +
        ∑ i, ∑ j, b o i j • (mono x (T1 ∪ {i}) * mono y (S ∪ {j}) * mono w T2) := by
      rw [add_mul, mul_add, sum_mul, mul_sum]
      congr 1
      · ring
      · refine sum_congr rfl fun i _ => ?_
        rw [sum_mul, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [smul_mul_assoc, mul_smul_comm, ← mono_union, ← mono_union]
        congr 1
        ring
    rw [hw, dist]
    refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ ?_)
    · rw [mul_comm]
      refine span_mul _ (fun p hp => ?_) (ih T1 S)
      obtain ⟨E, T', S', h1, h2, h3, rfl⟩ := hp
      have cE : (E ∪ {o}).card ≤ E.card + 1 := (card_union_le _ _).trans (by simp)
      refine Submodule.subset_span ⟨E ∪ {o}, T', S', ?_, h2, ?_, ?_⟩
      · rw [card_insert_of_notMem ho]; omega
      · rw [card_insert_of_notMem ho]; omega
      · rw [← mono_union]; ring
    · have cT : (T1 ∪ {i}).card ≤ T1.card + 1 := (card_union_le _ _).trans (by simp)
      have cS : (S ∪ {j}).card ≤ S.card + 1 := (card_union_le _ _).trans (by simp)
      have cS' : S.card ≤ (S ∪ {j}).card := card_le_card subset_union_left
      refine Submodule.span_mono ?_ (ih (T1 ∪ {i}) (S ∪ {j}))
      rintro p ⟨E, T', S', h1, h2, h3, rfl⟩
      refine ⟨E, T', S', ?_, ?_, ?_, rfl⟩
      · rw [card_insert_of_notMem ho]; omega
      · omega
      · rw [card_insert_of_notMem ho]; omega

/-- **Case (3) of `lem:divide`** (lines 699–705), for arbitrary tuples of functions:
if `B` is bilinear and `g`-reducing and `|S| ≥ 3g|T|`, then
`y^S υ^T ∈ 𝒟(y,ζ) + 𝒟(υ) 𝒫_{(1-1/3g)|S|}(y)`, where `υ^T = x^{T₁} w^{T₂}`. -/
theorem step3 {B : (I → Bit) → (J → Bit) → O → Bit} (b : O → I → J → Bit)
    (hB : ∀ x y o, B x y o = ∑ i, ∑ j, b o i j * x i * y j) {g : ℕ} (hg : 1 ≤ g)
    (hred : Reducing B g) (x : Ω → I → Bit) (y : Ω → J → Bit) (w : Ω → O → Bit)
    (T1 : Finset I) (T2 : Finset O) (S : Finset J)
    (hS : 3 * g * (T1.card + T2.card) ≤ S.card) :
    mono x T1 * mono y S * mono w T2 ∈ Det (fun ω => (y ω, w ω + B (x ω) (y ω))) ⊔
      Poly (Det fun ω => (x ω, w ω)) y (((3 * g - 1) * S.card) / (3 * g)) := by
  have CD : ∀ a ∈ Det (fun ω => (x ω, w ω)), ∀ b ∈ Det (fun ω => (x ω, w ω)),
      a * b ∈ Det (fun ω => (x ω, w ω)) := fun a ha b hb => Det.mul ha hb
  refine (Submodule.span_le.mpr ?_) (step3_expand b hB x y w T2 T1 S)
  rintro p ⟨E, T', S', h1, h2, h3, rfl⟩
  have hT'S' : g * T'.card ≤ S'.card := by
    have : g * T'.card ≤ g * (T1.card + T2.card) := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  obtain ⟨v, hv, r, hr, e⟩ := Submodule.mem_sup.mp (hred.subst x y w T' S' hT'S')
  show mono (fun ω => w ω + B (x ω) (y ω)) E * (mono x T' * mono y S') ∈ _
  rw [← e, mul_add]
  refine Submodule.add_mem_sup ?_ ?_
  · exact Det.mul ⟨fun p => ∏ o ∈ E, p.2 o, fun _ => rfl⟩ hv
  · have ζo (o : O) : (fun ω => w ω o + B (x ω) (y ω) o) ∈
        Poly (Det fun ω => (x ω, w ω)) y 1 := by
      have e1 : (fun ω => w ω o + B (x ω) (y ω) o) = (fun ω => w ω o) +
          ∑ i, ∑ j, b o i j • ((fun ω => x ω i) * mono y {j}) := by
        funext ω
        simp only [mono, prod_singleton, Pi.mul_apply, Pi.add_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, hB]
        congr 1
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      rw [e1]
      refine Submodule.add_mem _ (Poly.mono_deg (Nat.zero_le 1)
        (Poly.coef ⟨fun p => p.2 o, fun _ => rfl⟩))
        (Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ _ (Poly.gen ⟨fun p => p.1 i, fun _ => rfl⟩ (by simp)))
    have ζE : mono (fun ω => w ω + B (x ω) (y ω)) E ∈
        Poly (Det fun ω => (x ω, w ω)) y (E.card * 1) := by
      have e2 : mono (fun ω => w ω + B (x ω) (y ω)) E =
          ∏ o ∈ E, (fun ω => w ω o + B (x ω) (y ω) o) := by
        funext ω; simp [mono]
      rw [e2]
      exact Poly.prod CD Det.one E _ fun o _ => ζo o
    refine Poly.mono_deg ?_ (Poly.mul CD ζE hr)
    rw [mul_one]
    exact step3_arith hg (by omega) (by omega) hS

end Step3

/-! ## Lemma `lem:divide`: dividing a function (line 677) -/

section Divide
variable {I O O' K : Type}

/-- `υ = (x, w)`, a tuple indexed by `I ⊔ O`. -/
def ups (x : Ω → I → Bit) (w : Ω → O → Bit) : Ω → (I ⊕ O) → Bit :=
  fun ω => Sum.elim (x ω) (w ω)

/-- `y = (y_1,…,y_k)` read as one tuple indexed by `K × J` (`K` is the set of players). -/
def flat (y : Ω → K → J → Bit) : Ω → (K × J) → Bit := fun ω p => y ω p.1 p.2

theorem mono_ups (x : Ω → I → Bit) (w : Ω → O → Bit) (T : Finset (I ⊕ O)) :
    mono (ups x w) T = mono x T.toLeft * mono w T.toRight := by
  funext ω
  show (∏ p ∈ T, Sum.elim (x ω) (w ω) p) = (∏ i ∈ T.toLeft, x ω i) * ∏ o ∈ T.toRight, w ω o
  rw [prod_sum_eq_prod_toLeft_mul_prod_toRight]
  rfl

variable (B : (I → Bit) → (K × J → Bit) → O → Bit)
  (B' : (J → Bit) → (I ⊕ O → Bit) → O' → Bit)
  (x : Ω → I → Bit) (y : Ω → K → J → Bit) (w : Ω → O → Bit) (ws : Ω → K → O' → Bit)

/-- `ζ = w + B(x, y)`. -/
def zeta : Ω → O → Bit := fun ω => w ω + B (x ω) (flat y ω)

/-- `ζ_i = w_i + B'(y_i, (x, w))`. -/
def zetas : Ω → K → O' → Bit := fun ω i => ws ω i + B' (y ω i) (ups x w ω)

/-- The referee's ring `H_0 = 𝒟(y, ζ, ζ_*)`. -/
def Hreferee : Submodule Bit (Ω → Bit) :=
  Det fun ω => (y ω, zeta B x y w ω, zetas B' x y w ws ω)

/-- Player `i`'s ring `H_i = 𝒟(x, w, w_*, y_{-i})`. -/
def Hplayer (i : K) : Submodule Bit (Ω → Bit) :=
  Det fun ω => (x ω, w ω, ws ω, fun j : {j : K // j ≠ i} => y ω j)

/-- The right-hand side of the referee inclusion: `H_0 + ∑_i H_i`. -/
def Hall : Submodule Bit (Ω → Bit) := Hreferee B B' x y w ws ⊔ ⨆ i, Hplayer x y w ws i

/-- The ring `𝒟((y_i, ζ_i)_{i ∈ 𝓘})` of the factors `ψ` of a term with used players `𝓘`. -/
def Used (𝓘 : Finset K) : Submodule Bit (Ω → Bit) :=
  Det fun ω => fun i : ↥𝓘 => (y ω i, zetas B' x y w ws ω i)

/-- "Then `ψ ∈ H_0`" (line 694). -/
theorem used_le_referee (𝓘 : Finset K) : Used B' x y w ws 𝓘 ≤ Hreferee B B' x y w ws :=
  Det.mono (fun q i => (q.1 i, q.2.2 i)) fun _ => rfl

/-- "and `ψ ∈ H_i` for `i ∉ 𝓘`" (line 694). -/
theorem used_le_player [DecidableEq K] {𝓘 : Finset K} {i : K} (hi : i ∉ 𝓘) :
    Used B' x y w ws 𝓘 ≤ Hplayer x y w ws i := by
  refine Det.mono (fun q (i' : ↥𝓘) => if h : (i' : K) = i then (0, 0) else
    (q.2.2.2 ⟨i', h⟩, q.2.2.1 i' + B' (q.2.2.2 ⟨i', h⟩) (Sum.elim q.1 q.2.1))) fun ω => ?_
  funext i'
  have ne : (i' : K) ≠ i := fun e => hi (e ▸ i'.2)
  dsimp only
  rw [dif_neg ne]
  rfl

theorem used_mono {𝓘 𝓘' : Finset K} (h : 𝓘 ⊆ 𝓘') :
    Used B' x y w ws 𝓘 ≤ Used B' x y w ws 𝓘' :=
  Det.mono (fun q (i : ↥𝓘) => q ⟨i, h i.2⟩) fun _ => rfl

theorem pair_le_used {𝓘 : Finset K} {i : K} (hi : i ∈ 𝓘) :
    Det (fun ω => (y ω i, zetas B' x y w ws ω i)) ≤ Used B' x y w ws 𝓘 :=
  Det.mono (fun q => q ⟨i, hi⟩) fun _ => rfl

theorem player_le_all (i : K) : Hplayer x y w ws i ≤ Hall B B' x y w ws :=
  le_sup_of_le_right (le_iSup (fun i => Hplayer x y w ws i) i)

theorem referee_le_all : Hreferee B B' x y w ws ≤ Hall B B' x y w ws := le_sup_left

/-- **The induction of `lem:divide`.** A *term* `ψ y^S υ^T` with used players `𝓘`,
`ψ ∈ 𝒟((y_i,ζ_i)_{i∈𝓘})`, lies in `H_0 + ∑ H_i`. Here `G = 3g`, `a` counts the applications
of (3) so far and `c` the applications of (4) since the last (3); the invariants are
`|S| ≤ (1-1/G)^a (2^l - 1)`, `|T| ≤ (1-1/G)^c (2^l - 1)` and `|𝓘| ≤ a·Gl + c`. -/
theorem term_mem [Fintype I] [Fintype J] [Fintype O] [Fintype K] [DecidableEq I]
    [DecidableEq J] [DecidableEq O] [DecidableEq K]
    (b : O → I → K × J → Bit) (hB : ∀ x y o, B x y o = ∑ i, ∑ p, b o i p * x i * y p)
    {g l : ℕ} (hg : 1 ≤ g) (hl : 1 ≤ l) (hred : Reducing B g) (hred' : Reducing B' g)
    (hk : 18 * g ^ 2 * l ^ 2 ≤ Fintype.card K)
    (hIO : Fintype.card I + Fintype.card O < 2 ^ l) :
    ∀ n a, a ≤ 3 * g * l → 3 * g * l ≤ a + n → ∀ m c, c ≤ 3 * g * l → 3 * g * l ≤ c + m →
    ∀ (𝓘 : Finset K) (ψ : Ω → Bit) (S : Finset (K × J)) (T : Finset (I ⊕ O)),
      ψ ∈ Used B' x y w ws 𝓘 →
      (3 * g) ^ a * S.card ≤ (3 * g - 1) ^ a * (2 ^ l - 1) →
      (3 * g) ^ c * T.card ≤ (3 * g - 1) ^ c * (2 ^ l - 1) →
      𝓘.card ≤ a * (3 * g * l) + c →
      ψ * mono (flat y) S * mono (ups x w) T ∈ Hall B B' x y w ws := by
  have hG : 1 ≤ 3 * g := by omega
  obtain ⟨L, hL⟩ : ∃ L, L = 3 * g * l := ⟨_, rfl⟩
  rw [← hL]
  have L3 : 3 ≤ L := by
    rw [hL]
    calc 3 = 3 * 1 * 1 := by norm_num
      _ ≤ 3 * g * l := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hg) hl
  have LL : 3 * L ≤ L * L := Nat.mul_le_mul_right L L3
  have GG : 3 * g * (3 * g) ≤ L * L := by
    rw [hL]
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ hl) (Nat.le_mul_of_pos_right _ hl)
  have hk' : 2 * (L * L) ≤ Fintype.card K := by
    rw [hL]
    calc 2 * (3 * g * l * (3 * g * l)) = 18 * g ^ 2 * l ^ 2 := by ring
      _ ≤ _ := hk
  -- with at most `a·L + c ≤ L² + L` used players, some player is unused
  have unused : ∀ (𝓘 : Finset K) (a c : ℕ), a ≤ L → c ≤ L → 𝓘.card ≤ a * L + c →
      ∃ i, i ∉ 𝓘 := by
    intro 𝓘 a c ha hc h
    by_contra hall
    push Not at hall
    have h1 : Fintype.card K ≤ 𝓘.card := by
      rw [← card_univ]; exact card_le_card fun i _ => hall i
    have h2 : a * L ≤ L * L := Nat.mul_le_mul_right L ha
    omega
  -- case (1): `S = ∅`
  have case1 : ∀ (𝓘 : Finset K) (ψ : Ω → Bit) (T : Finset (I ⊕ O)) (i : K), i ∉ 𝓘 →
      ψ ∈ Used B' x y w ws 𝓘 →
      ψ * mono (flat y) ∅ * mono (ups x w) T ∈ Hall B B' x y w ws := by
    intro 𝓘 ψ T i hi hψ
    rw [mono_empty, mul_one]
    exact player_le_all B B' x y w ws i (Det.mul (used_le_player B' x y w ws hi hψ)
      ⟨fun q => ∏ p ∈ T, Sum.elim q.1 q.2.1 p, fun _ => rfl⟩)
  -- case (2): `T = ∅`
  have case2 : ∀ (𝓘 : Finset K) (ψ : Ω → Bit) (S : Finset (K × J)),
      ψ ∈ Used B' x y w ws 𝓘 →
      ψ * mono (flat y) S * mono (ups x w) ∅ ∈ Hall B B' x y w ws := by
    intro 𝓘 ψ S hψ
    rw [mono_empty, mul_one]
    exact referee_le_all B B' x y w ws (Det.mul (used_le_referee B B' x y w ws 𝓘 hψ)
      ⟨fun q => ∏ p ∈ S, q.1 p.1 p.2, fun _ => rfl⟩)
  intro n
  induction n with
  | zero =>
    intro a ha han m c hc _ 𝓘 ψ S T hψ hS _ h𝓘
    have S0 : S.card = 0 := deg_zero hG (by rw [← hL]; omega) hS
    obtain ⟨i, hi⟩ := unused 𝓘 a c ha hc h𝓘
    rw [card_eq_zero.mp S0]
    exact case1 𝓘 ψ T i hi hψ
  | succ n ihn =>
    intro a ha han m
    induction m with
    | zero =>
      intro c hc hcm 𝓘 ψ S T hψ _ hT _
      have T0 : T.card = 0 := deg_zero hG (by rw [← hL]; omega) hT
      rw [card_eq_zero.mp T0]
      exact case2 𝓘 ψ S hψ
    | succ m ihm =>
      intro c hc hcm 𝓘 ψ S T hψ hS hT h𝓘
      by_cases S0 : S = ∅
      · obtain ⟨i, hi⟩ := unused 𝓘 a c ha hc h𝓘
        rw [S0]
        exact case1 𝓘 ψ T i hi hψ
      by_cases T0 : T = ∅
      · rw [T0]
        exact case2 𝓘 ψ S hψ
      have aL : a < L := by
        by_contra h
        exact S0 (card_eq_zero.mp (deg_zero hG (by rw [← hL]; omega) hS))
      have cL : c < L := by
        by_contra h
        exact T0 (card_eq_zero.mp (deg_zero hG (by rw [← hL]; omega) hT))
      by_cases big : 3 * g * T.card ≤ S.card
      · -- case (3): `|S| ≥ G|T| > 0`
        have hTc : T.toLeft.card + T.toRight.card = T.card := card_toLeft_add_card_toRight
        have s3 := step3 b hB hg hred x (flat y) w T.toLeft T.toRight S (by rw [hTc]; exact big)
        obtain ⟨v, hv, r, hr, e⟩ := Submodule.mem_sup.mp s3
        have re : ψ * mono (flat y) S * mono (ups x w) T =
            ψ * (mono x T.toLeft * mono (flat y) S * mono w T.toRight) := by
          rw [mono_ups]; ring
        rw [re, ← e, mul_add]
        refine Submodule.add_mem _ ?_ ?_
        · exact referee_le_all B B' x y w ws (Det.mul (used_le_referee B B' x y w ws 𝓘 hψ)
            (Det.mono (β := fun ω => (y ω, zeta B x y w ω, zetas B' x y w ws ω))
              (fun q : (K → J → Bit) × (O → Bit) × (K → O' → Bit) =>
                ((fun p : K × J => q.1 p.1 p.2), q.2.1)) (fun _ => rfl) hv))
        · rw [mul_comm]
          refine span_mul ψ (fun p hp => ?_) hr
          obtain ⟨φ, hφ, S'', hS'', rfl⟩ := hp
          have hφ' : φ ∈ Submodule.span Bit (Set.range (mono (ups x w))) :=
            Det_le_span_mono _ (Det.mono (β := ups x w)
              (fun v => (fun i => v (Sum.inl i), fun o => v (Sum.inr o))) (fun _ => rfl) hφ)
          rw [mul_assoc]
          refine span_mul _ (fun q hq => ?_) hφ'
          obtain ⟨T'', rfl⟩ := hq
          have re2 : mono (ups x w) T'' * (mono (flat y) S'' * ψ) =
              ψ * mono (flat y) S'' * mono (ups x w) T'' := by ring
          rw [re2]
          refine ihn (a + 1) (by omega) (by omega) L 0 (by omega) (by omega) 𝓘 ψ S'' T'' hψ
            (step_deg hS ?_) ?_ ?_
          · have := (Nat.le_div_iff_mul_le (by omega : 0 < 3 * g)).mp hS''
            rw [mul_comm]
            exact this
          · rw [pow_zero, pow_zero, one_mul, one_mul]
            have := card_le_univ T''
            rw [Fintype.card_sum] at this
            omega
          · rw [Nat.succ_mul]
            omega
      · -- case (4): `0 < |S| < G|T|`
        have big' : S.card < 3 * g * T.card := not_le.mp big
        let U : Finset K := univ \ 𝓘
        have hUcard : 3 * g * (3 * g) ≤ U.card := by
          rw [card_sdiff_of_subset (subset_univ _), card_univ]
          have h1 : a * L ≤ (L - 1) * L := Nat.mul_le_mul_right L (by omega)
          have h2 : (L - 1) * L + L = L * L := by
            obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
            simp only [Nat.add_sub_cancel]
            ring
          omega
        have Une : U.Nonempty := card_pos.mp (by have := Nat.mul_pos hG hG; omega)
        obtain ⟨i, hiU, hmin⟩ :=
          exists_min_image U (fun i => (S.filter fun p => p.1 = i).card) Une
        have hi : i ∉ 𝓘 := (mem_sdiff.mp hiU).2
        let Si : Finset (K × J) := S.filter fun p => p.1 = i
        let Sr : Finset (K × J) := S.filter fun p => ¬ p.1 = i
        have hsum : U.card * Si.card ≤ S.card := by
          calc U.card * Si.card = ∑ _j ∈ U, Si.card := by rw [sum_const, smul_eq_mul]
            _ ≤ ∑ j ∈ U, (S.filter fun p => p.1 = j).card := sum_le_sum fun j hj => hmin j hj
            _ = (U.biUnion fun j => S.filter fun p => p.1 = j).card :=
                (card_biUnion fun j _ j' _ ne =>
                  disjoint_filter.mpr fun p _ h1 h2 => ne (h1.symm.trans h2)).symm
            _ ≤ S.card := card_le_card (biUnion_subset.mpr fun j _ => filter_subset _ _)
        have hSi : g * Si.card ≤ T.card := by
          have h1 : 3 * g * (3 * g) * Si.card ≤ S.card :=
            (Nat.mul_le_mul_right _ hUcard).trans hsum
          have h2 : 3 * g * (3 * g * Si.card) < 3 * g * T.card := by rw [← mul_assoc]; omega
          have h3 := Nat.lt_of_mul_lt_mul_left h2
          have e3 : 3 * g * Si.card = 3 * (g * Si.card) := by ring
          omega
        let Si' : Finset J := Si.image Prod.snd
        have hSi' : g * Si'.card ≤ T.card := (Nat.mul_le_mul_left _ card_image_le).trans hSi
        have monoSi : mono (flat y) Si = mono (fun ω => y ω i) Si' := by
          funext ω
          show ∏ p ∈ Si, y ω p.1 p.2 = ∏ j ∈ Si.image Prod.snd, y ω i j
          rw [prod_image]
          · exact prod_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
          · intro p hp q hq h
            exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) h
        have splitS : mono (flat y) S = mono (flat y) Si * mono (flat y) Sr := by
          rw [mono_union, filter_union_filter_not_eq]
        have s4 := hred'.subst (fun ω => y ω i) (ups x w) (fun ω => zetas B' x y w ws ω i)
          Si' T hSi'
        obtain ⟨v, hv, r, hr, e⟩ := Submodule.mem_sup.mp s4
        have split : ψ * mono (flat y) S * mono (ups x w) T =
            (ψ * mono (flat y) Sr) * v + (ψ * mono (flat y) Sr) * r := by
          rw [← mul_add, e, splitS, monoSi]; ring
        rw [split]
        have hψi : ψ ∈ Hplayer x y w ws i := used_le_player B' x y w ws hi hψ
        have hSr : mono (flat y) Sr ∈ Hplayer x y w ws i := by
          refine ⟨fun q => ∏ p ∈ Sr, if h : p.1 = i then 1 else q.2.2.2 ⟨p.1, h⟩ p.2, fun ω => ?_⟩
          show ∏ p ∈ Sr, y ω p.1 p.2 = ∏ p ∈ Sr, if h : p.1 = i then 1 else y ω p.1 p.2
          exact prod_congr rfl fun p hp => by rw [dif_neg (mem_filter.mp hp).2]
        have hv' : v ∈ Hplayer x y w ws i := by
          refine Det.mono (β := fun ω => (x ω, w ω, ws ω, fun j : {j : K // j ≠ i} => y ω j))
            (fun q => (Sum.elim q.1 q.2.1, q.2.2.1 i)) (fun ω => ?_) hv
          refine Prod.ext rfl ?_
          funext o
          show ws ω i o + B' (y ω i) (ups x w ω) o + B' (y ω i) (ups x w ω) o = ws ω i o
          rw [add_assoc, cancelBit, add_zero]
        refine Submodule.add_mem _
          (player_le_all B B' x y w ws i (Det.mul (Det.mul hψi hSr) hv')) ?_
        rw [mul_comm]
        refine span_mul _ (fun p hp => ?_) hr
        obtain ⟨ψ', hψ', T', hT', rfl⟩ := hp
        have re : ψ' * mono (ups x w) T' * (ψ * mono (flat y) Sr) =
            (ψ * ψ') * mono (flat y) Sr * mono (ups x w) T' := by ring
        rw [re]
        refine ihm (c + 1) (by omega) (by omega) (insert i 𝓘) (ψ * ψ') Sr T' ?_ ?_
          (step_deg hT (step4_arith hg hT')) ?_
        · exact Det.mul (used_mono B' x y w ws (subset_insert i 𝓘) hψ)
            (pair_le_used B' x y w ws (mem_insert_self i 𝓘) hψ')
        · exact (Nat.mul_le_mul_left _ (card_filter_le _ _)).trans hS
        · have := card_insert_le i 𝓘
          omega

/-- **Lemma `lem:divide` (Dividing a function), line 677 of the paper.**
Let `B : F^I × (F^J)^k → F^O` be bilinear and `g`-reducing and
`B' : F^J × (F^I × F^O) → F^{O'}` be `g`-reducing, `l ≥ 1`, `k ≥ 18 g² l²`, and
`k|J|, |I|+|O| < 2^l`. For arbitrary tuples of functions `x, y, w, w_*` on any `Ω`,
`𝒟(x,y) ⊆ 𝒟(y,ζ,ζ_*) + ∑_{i∈[k]} 𝒟(x,w,w_*,y_{-i})`.

`K` is the set of the `k` players. Differences from the paper: `1 ≤ g` is explicit (it is the
convention `g ≥ 1` of the source note), and `B'` need not be bilinear. -/
theorem divide [Fintype I] [Fintype J] [Fintype O] [Fintype K] [DecidableEq I]
    [DecidableEq J] [DecidableEq O] [DecidableEq K]
    (b : O → I → K × J → Bit) (hB : ∀ x y o, B x y o = ∑ i, ∑ p, b o i p * x i * y p)
    {g l : ℕ} (hg : 1 ≤ g) (hl : 1 ≤ l) (hred : Reducing B g) (hred' : Reducing B' g)
    (hk : 18 * g ^ 2 * l ^ 2 ≤ Fintype.card K)
    (hJ : Fintype.card K * Fintype.card J < 2 ^ l)
    (hIO : Fintype.card I + Fintype.card O < 2 ^ l) :
    Det (fun ω => (x ω, y ω)) ≤
      Det (fun ω => (y ω, zeta B x y w ω, zetas B' x y w ws ω)) ⊔
        ⨆ i : K, Det fun ω => (x ω, w ω, ws ω, fun j : {j : K // j ≠ i} => y ω j) := by
  intro φ hφ
  have h1 : φ ∈ Det (fun ω => (x ω, flat y ω)) :=
    Det.mono (β := fun ω => (x ω, flat y ω)) (fun q => (q.1, fun i j => q.2 (i, j)))
      (fun _ => rfl) hφ
  have h2 := Det_pair_le x (flat y) h1
  show φ ∈ Hall B B' x y w ws
  refine (Submodule.span_le.mpr ?_) h2
  rintro p ⟨c, hc, S, -, rfl⟩
  have hc' : c ∈ Submodule.span Bit (Set.range (mono (ups x w))) :=
    Det_le_span_mono _ (Det.mono (β := ups x w) (fun v i => v (Sum.inl i)) (fun _ => rfl) hc)
  show c * mono (flat y) S ∈ Hall B B' x y w ws
  refine span_mul _ (fun q hq => ?_) hc'
  obtain ⟨T, rfl⟩ := hq
  have re : mono (ups x w) T * mono (flat y) S = 1 * mono (flat y) S * mono (ups x w) T := by
    ring
  rw [re]
  refine term_mem B B' x y w ws b hB hg hl hred hred' hk hIO (3 * g * l) 0 (Nat.zero_le _)
    (by omega) (3 * g * l) 0 (Nat.zero_le _) (by omega) ∅ 1 S T Det.one ?_ ?_ (by simp)
  · rw [pow_zero, pow_zero, one_mul, one_mul]
    have := card_le_univ S
    rw [Fintype.card_prod] at this
    omega
  · rw [pow_zero, pow_zero, one_mul, one_mul]
    have := card_le_univ T
    rw [Fintype.card_sum] at this
    omega

end Divide

/-! ## Remarks after Definition 4.1 (lines 525–527) -/

section Remarks
variable {I O : Type}

/-- Sanity check of Definition 4.1 (remark in the source note): the map that lists all
products `x_i y_j` is `1`-exposing, since `x_i y_j = (w_{ij} + x_i y_j) + w_{ij}`. -/
theorem products_exposing :
    Exposing (fun (x : I → Bit) (y : J → Bit) (p : I × J) => x p.1 * y p.2) 1 := by
  intro i S hS
  obtain ⟨j, rfl⟩ := card_eq_one.mp hS
  have e : (fun ω : Free I J (I × J) => ω.1 i) * mono fY {j} =
      (fun ω : Free I J (I × J) => ω.2.2 (i, j) + ω.1 i * ω.2.1 j) +
        (fun ω => ω.2.2 (i, j)) := by
    funext ω
    simp only [mono, prod_singleton, Pi.mul_apply, Pi.add_apply]
    rw [add_comm (ω.2.2 (i, j)), add_assoc, cancelBit, add_zero]
  rw [e]
  exact Submodule.add_mem_sup ⟨fun q => q.2 (i, j), fun _ => rfl⟩
    (Poly.coef ⟨fun q => q.2 (i, j), fun _ => rfl⟩)

/-- "A `γ`-exposing map is `γ'`-exposing for `γ' ≥ γ`" (line 526; needs `γ ≥ 1`). -/
theorem Exposing.mono_gamma [DecidableEq J] {B : (I → Bit) → (J → Bit) → O → Bit}
    {γ γ' : ℕ} (hγ : 1 ≤ γ) (h : Exposing B γ) (le : γ ≤ γ') : Exposing B γ' := by
  intro i S hS
  obtain ⟨S0, hS0, hc⟩ := exists_subset_card_eq (le.trans hS.ge)
  obtain ⟨v, hv, r, hr, e⟩ := Submodule.mem_sup.mp (h i S0 hc)
  have split : mono fY S = mono (fY (I := I) (O := O)) S0 * mono fY (S \ S0) := by
    rw [mono_union, union_sdiff_of_subset hS0]
  have e' : (fun ω : Free I J O => ω.1 i) * mono fY S =
      v * mono fY (S \ S0) + r * mono fY (S \ S0) := by
    rw [split, ← add_mul, e, mul_assoc]
  rw [e']
  refine Submodule.add_mem_sup (Det.mul hv ⟨fun q => ∏ j ∈ S \ S0, q.1 j, fun _ => rfl⟩) ?_
  have hrest : mono fY (S \ S0) ∈ Low I J O (S \ S0).card := by
    have := Poly.gen (C := Det fun ω : Free I J O => (fX ω, fW ω)) (y := fY) (S := S \ S0)
      Det.one le_rfl
    rwa [one_mul] at this
  refine Poly.mono_deg ?_ (Poly.mul (fun a ha b hb => Det.mul ha hb) hr hrest)
  rw [card_sdiff_of_subset hS0, hc, hS]
  omega

end Remarks

/-! ## Lemma `lem:short`, Step 2: the Leibniz identity and the parity argument -/

section Leibniz
variable {R ι : Type} [CommRing R] [CharP R 2] [DecidableEq ι]

/-- **Equation (eq:leib), line 547**: `(∂^c u) v = ∑_{A ⊆ c} ∂^A (u ∂^{c∖A} v)` in
characteristic two. Stated abstractly: `D i` are additive maps satisfying the product rule,
and `P T` (the paper's `∂^T`) satisfies `P ∅ = id`, `P (T ∪ {i}) = D i ∘ P T` for `i ∉ T`,
and commutes with every `D i`. Partial derivatives of polynomials are an instance. -/
theorem leibniz (D : ι → R →+ R) (P : Finset ι → R →+ R)
    (leib : ∀ i a b, D i (a * b) = D i a * b + a * D i b)
    (P_empty : ∀ a, P ∅ a = a)
    (P_insert : ∀ i T a, i ∉ T → P (insert i T) a = D i (P T a))
    (comm : ∀ i T a, D i (P T a) = P T (D i a)) (c : Finset ι) :
    ∀ u v : R, P c u * v = ∑ A ∈ c.powerset, P A (u * P (c \ A) v) := by
  induction c using Finset.induction_on with
  | empty => intro u v; simp [P_empty]
  | insert i c hi ih =>
    intro u v
    have move : ∀ a b : R, D i a * b = D i (a * b) + a * D i b := by
      intro a b
      rw [leib, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    rw [P_insert i c u hi, move, ih u v, ih u (D i v), map_sum, sum_powerset_insert hi,
      add_comm]
    congr 1
    · refine sum_congr rfl fun A hA => ?_
      have hiA : i ∉ A := fun h => hi (mem_powerset.mp hA h)
      rw [insert_sdiff_of_notMem _ hiA, P_insert i (c \ A) v (fun h => hi (mem_sdiff.mp h).1),
        comm]
    · refine sum_congr rfl fun A hA => ?_
      have hiA : i ∉ A := fun h => hi (mem_powerset.mp hA h)
      rw [P_insert i A _ hiA, insert_sdiff_insert, sdiff_insert_of_notMem hi]

end Leibniz

section Parity
variable {κ τ : Type} [Fintype κ] [DecidableEq κ]

/-- **Claim (ii) of Step 2, second half (lines 616–619)**: for an additive map
`Λ : F^κ → F^T` and a set `A` with `0 < |A| < κ`, the number of `χ ≠ 0` whose image
`Λχ` has support containing `A` is even ("fewer than `κ` inhomogeneous linear equations in
`κ` unknowns"). Stated as a sum in `ZMod 2`. -/
theorem parity (Λ : (κ → Bit) →+ (τ → Bit)) (A : Finset τ) (hA : A.Nonempty)
    (small : A.card < Fintype.card κ) :
    (∑ χ ∈ (univ : Finset (κ → Bit)).erase 0,
      if ∀ t ∈ A, Λ χ t = 1 then (1 : Bit) else 0) = 0 := by
  classical
  obtain ⟨t0, ht0⟩ := hA
  have zero_out : (if ∀ t ∈ A, Λ 0 t = 1 then (1 : Bit) else 0) = 0 := by
    rw [if_neg]
    intro h
    have := h t0 ht0
    rw [map_zero] at this
    exact zero_ne_one this
  rw [sum_erase (f := fun χ => if ∀ t ∈ A, Λ χ t = 1 then (1 : Bit) else 0) _ zero_out]
  -- two different `χ` agree on `A`
  have lt : Fintype.card (↥A → Bit) < Fintype.card (κ → Bit) := by
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_coe]
    exact Nat.pow_lt_pow_right (by norm_num) small
  obtain ⟨χ1, χ2, ne, eq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun (χ : κ → Bit) (t : ↥A) => Λ χ t) lt
  have hz : ∀ t ∈ A, Λ (χ1 + χ2) t = 0 := by
    intro t ht
    have := congrFun eq ⟨t, ht⟩
    simp only at this
    rw [map_add, Pi.add_apply, this, cancelBit]
  have zne : χ1 + χ2 ≠ 0 := by
    intro h
    apply ne
    funext k
    exact CharTwo.add_eq_zero.mp (congrFun h k)
  apply sum_involution (fun χ _ => χ + (χ1 + χ2))
  · intro χ _
    have same : (∀ t ∈ A, Λ (χ + (χ1 + χ2)) t = 1) ↔ (∀ t ∈ A, Λ χ t = 1) :=
      forall₂_congr fun t ht => by rw [map_add, Pi.add_apply, hz t ht, add_zero]
    simp only [same]
    split_ifs
    · exact cancelBit _
    · exact add_zero _
  · intro χ _ _ eq
    exact zne (add_left_cancel (a := χ) (by rw [eq, add_zero]))
  · intro χ _
    exact mem_univ _
  · intro χ _
    funext k
    simp only [Pi.add_apply]
    rw [add_assoc, cancelBit, add_zero]

/-- **Claim (ii) of Step 2, first half**: `|𝓕_a| = 2^κ - 1` is odd (given that the sets
`c(a,χ)`, `χ ≠ 0`, are distinct). Stated as a sum in `ZMod 2`. -/
theorem odd_count [Nonempty κ] : (∑ _χ ∈ (univ : Finset (κ → Bit)).erase 0, (1 : Bit)) = 1 := by
  have all : (∑ _χ : κ → Bit, (1 : Bit)) = 0 := by
    rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul, mul_one]
    obtain ⟨n, hn⟩ : ∃ n, Fintype.card κ = n + 1 := ⟨Fintype.card κ - 1, by
      have := Fintype.card_pos (α := κ); omega⟩
    rw [hn, pow_succ, Nat.cast_mul]
    have : ((2 : ℕ) : Bit) = 0 := by decide
    rw [this, mul_zero]
  have := add_sum_erase (univ : Finset (κ → Bit)) (fun _ => (1 : Bit)) (mem_univ 0)
  rw [all] at this
  exact (CharTwo.add_eq_zero.mp this).symm

end Parity

/-! ## Lemma `lem:short`: the numeric claims of Steps 2, 3 and of the conclusion -/

section Numerics

/-- Parameters of Step 2 (lines 603 and 611–613): for `h ≥ h₀ = 64(b+1)`, `κ = ⌊h/64⌋` and
`|T| > h` we have `κ ≥ b+1`, `2N = 2·2^b ≤ 2^κ` and `4κ ≤ |T|/16`. -/
theorem step2_params {b h κ t : ℕ} (hh : 64 * (b + 1) ≤ h) (hκ : κ = h / 64) (ht : h < t) :
    b + 1 ≤ κ ∧ 2 * 2 ^ b ≤ 2 ^ κ ∧ 4 * κ ≤ t / 16 := by
  refine ⟨by omega, ?_, by omega⟩
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- "There are fewer than `2^{4κ}` ordered pairs because `2N ≤ 2^κ`" (line 612): there are
`(2N-1)(2^κ-1)` indices `(a,χ)`. -/
theorem pairs_count {N κ : ℕ} (h : 2 * N ≤ 2 ^ κ) :
    ((2 * N - 1) * (2 ^ κ - 1)) ^ 2 < 2 ^ (4 * κ) := by
  have pos : 1 ≤ 2 ^ κ := Nat.one_le_two_pow
  have h1 : (2 * N - 1) * (2 ^ κ - 1) < 2 ^ κ * 2 ^ κ :=
    calc (2 * N - 1) * (2 ^ κ - 1) ≤ 2 ^ κ * (2 ^ κ - 1) := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ κ * 2 ^ κ := (Nat.mul_lt_mul_left (by omega : 0 < 2 ^ κ)).mpr (by omega)
  calc ((2 * N - 1) * (2 ^ κ - 1)) ^ 2 < (2 ^ κ * 2 ^ κ) ^ 2 :=
        Nat.pow_lt_pow_left h1 (by norm_num)
    _ = 2 ^ (4 * κ) := by
        rw [← pow_add, ← pow_mul]
        congr 1
        omega

/-- One application of Step 2 replaces `h` by `h + κ`, `κ = ⌊h/64⌋`. -/
def grow (h : ℕ) : ℕ := h + h / 64

/-- "Each application of Step 2 multiplies `h` by at least `1 + 1/128`" (line 636). -/
theorem grow_ge {h : ℕ} (hh : 64 ≤ h) : 129 * h ≤ 128 * grow h := by unfold grow; omega

theorem grow_ge64 {h : ℕ} (hh : 64 ≤ h) : 64 ≤ grow h := by unfold grow; omega

theorem grow_iter {h : ℕ} (hh : 64 ≤ h) :
    ∀ t, 64 ≤ grow^[t] h ∧ 129 ^ t * h ≤ 128 ^ t * grow^[t] h
  | 0 => ⟨hh, by simp⟩
  | t + 1 => by
    obtain ⟨h1, h2⟩ := grow_iter hh t
    rw [Function.iterate_succ_apply']
    refine ⟨grow_ge64 h1, ?_⟩
    calc 129 ^ (t + 1) * h = 129 * (129 ^ t * h) := by ring
      _ ≤ 129 * (128 ^ t * grow^[t] h) := Nat.mul_le_mul_left _ h2
      _ = 128 ^ t * (129 * grow^[t] h) := by ring
      _ ≤ 128 ^ t * (128 * grow (grow^[t] h)) := Nat.mul_le_mul_left _ (grow_ge h1)
      _ = 128 ^ (t + 1) * grow (grow^[t] h) := by ring

/-- `(1 + 1/128)^128 ≥ 2`. -/
theorem two_le : 2 * 128 ^ 128 ≤ 129 ^ 128 := by
  have h := bern_aux 128 127
  have e : (127 + 1) * 128 ^ 127 = 128 ^ (127 + 1) := by rw [pow_succ]; ring
  rw [e] at h
  omega

/-- `128` applications of Step 2 double `h`. -/
theorem grow_double {h : ℕ} (hh : 64 ≤ h) (r : ℕ) : 2 ^ r * h ≤ grow^[128 * r] h := by
  have h2 := (grow_iter hh (128 * r)).2
  have p : 2 ^ r * 128 ^ (128 * r) ≤ 129 ^ (128 * r) := by
    rw [pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left two_le r
  have pos : 0 < 128 ^ (128 * r) := by positivity
  refine Nat.le_of_mul_le_mul_left ?_ pos
  calc 128 ^ (128 * r) * (2 ^ r * h) = 2 ^ r * 128 ^ (128 * r) * h := by ring
    _ ≤ 129 ^ (128 * r) * h := Nat.mul_le_mul_right _ p
    _ ≤ _ := h2

/-- "After `128⌈log q⌉` applications `h ≥ q`" (line 636); `r` stands for `⌈log q⌉`. -/
theorem grow_reach {h q r : ℕ} (hh : 64 ≤ h) (hq : q ≤ 2 ^ r) : q ≤ grow^[128 * r] h :=
  hq.trans ((Nat.le_mul_of_pos_right _ (by omega)).trans (grow_double hh r))

/-- "Each application of Step 2 multiplies `d+1` by at most `2N`" (line 635): after `t`
applications of `d ↦ 2Nd+1`, `d+1` has grown by at most `(2N)^t`. -/
theorem dstep_iter (N : ℕ) (hN : 1 ≤ N) (d : ℕ) :
    ∀ t, (fun d => 2 * N * d + 1)^[t] d + 1 ≤ (2 * N) ^ t * (d + 1)
  | 0 => by simp
  | t + 1 => by
    have ih := dstep_iter N hN d t
    rw [Function.iterate_succ_apply']
    have two : 2 ≤ 2 * N * 1 := by omega
    calc 2 * N * ((fun d => 2 * N * d + 1)^[t] d) + 1 + 1
        ≤ 2 * N * ((fun d => 2 * N * d + 1)^[t] d + 1) := by rw [Nat.mul_add]; omega
      _ ≤ 2 * N * ((2 * N) ^ t * (d + 1)) := Nat.mul_le_mul_left _ ih
      _ = (2 * N) ^ (t + 1) * (d + 1) := by ring

/-- The exponent in the conclusion (line 645): with `N = 2^b` and `γ = (2N)^{128 b r}`,
`log γ = 128 b (b+1) r`, where `r = ⌈log q⌉`. -/
theorem gamma_log (b r : ℕ) : (2 * 2 ^ b) ^ (128 * b * r) = 2 ^ (128 * b * (b + 1) * r) := by
  rw [← pow_succ', ← pow_mul]
  congr 1
  ring

/-- The induction of the conclusion (line 643): `d_j + 1 = (2N)^{128 j r}`. -/
theorem d_closed (N r j : ℕ) :
    (2 * N) ^ (128 * r) * (2 * N) ^ (128 * j * r) = (2 * N) ^ (128 * (j + 1) * r) := by
  rw [← pow_add]
  congr 1
  ring

end Numerics

/-! ## Lemma `lem:referee` (referee identity, line 722), non-asymptotic form -/

section RefereeIdentity

/-- **Lemma `lem:referee` from the preceding lemmas, without the asymptotics.**
Hypothesis `H` stands for the first sentence of the paper's proof (lines 730–735), which
rests on `lem:short` (not formalized here), `lem:reducing` and the padding remarks: for every
`N < 2^l` and all index sets of at most `N` elements there is a bilinear `g`-reducing map with
at most `δ N` outputs. Then with `k = 18 g² l²` players and strings of `λ` bits, if
`kλ < 2^l` and `λ(1 + δk) < 2^l`, the inclusion (eq:ref) holds for suitable bilinear maps with
`|O| ≤ δ k λ` and `|O'| ≤ δ λ (1 + δ k)`, for all tuples of functions on every `Ω`.
(In the paper `2^l ≥ n⁴`, `g, δ = n^{o(1)}`; these asymptotic statements are not formalized.) -/
theorem referee_identity (g δ l lam : ℕ) (hg : 1 ≤ g) (hl : 1 ≤ l)
    (H : ∀ (N : ℕ), N < 2 ^ l → ∀ (I J : Type) [Fintype I] [Fintype J],
      Fintype.card I ≤ N → Fintype.card J ≤ N →
      ∃ (O : Type) (_ : Fintype O) (B : (I → Bit) → (J → Bit) → O → Bit) (b : O → I → J → Bit),
        (∀ x y o, B x y o = ∑ i, ∑ j, b o i j * x i * y j) ∧ Reducing B g ∧
        Fintype.card O ≤ δ * N)
    (h1 : 18 * g ^ 2 * l ^ 2 * lam < 2 ^ l)
    (h2 : lam * (1 + δ * (18 * g ^ 2 * l ^ 2)) < 2 ^ l) :
    ∃ (O O' : Type) (_ : Fintype O) (_ : Fintype O')
      (B : (Fin lam → Bit) → (Fin (18 * g ^ 2 * l ^ 2) × Fin lam → Bit) → O → Bit)
      (B' : (Fin lam → Bit) → (Fin lam ⊕ O → Bit) → O' → Bit),
      Fintype.card O ≤ δ * (18 * g ^ 2 * l ^ 2 * lam) ∧
      Fintype.card O' ≤ δ * (lam * (1 + δ * (18 * g ^ 2 * l ^ 2))) ∧
      ∀ (Ω : Type) (x : Ω → Fin lam → Bit) (y : Ω → Fin (18 * g ^ 2 * l ^ 2) → Fin lam → Bit)
        (w : Ω → O → Bit) (ws : Ω → Fin (18 * g ^ 2 * l ^ 2) → O' → Bit),
        Det (fun ω => (x ω, y ω)) ≤
          Det (fun ω => (y ω, zeta B x y w ω, zetas B' x y w ws ω)) ⊔
            ⨆ i : Fin (18 * g ^ 2 * l ^ 2),
              Det fun ω => (x ω, w ω, ws ω,
                fun j : {j : Fin (18 * g ^ 2 * l ^ 2) // j ≠ i} => y ω j) := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, k = 18 * g ^ 2 * l ^ 2 := ⟨_, rfl⟩
  rw [← hk] at h1 h2 ⊢
  have k1 : 1 ≤ k := by
    rw [hk]
    have : 0 < g ^ 2 * l ^ 2 := by positivity
    nlinarith
  have lamk : lam ≤ k * lam := Nat.le_mul_of_pos_left _ k1
  obtain ⟨O, fO, B, b, hB, hred, hO⟩ := H (k * lam) h1 (Fin lam) (Fin k × Fin lam)
    (by rw [Fintype.card_fin]; exact lamk) (by rw [Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin])
  have e2 : lam * (1 + δ * k) = lam + δ * (k * lam) := by ring
  have hcard2 : Fintype.card (Fin lam ⊕ O) ≤ lam * (1 + δ * k) := by
    rw [Fintype.card_sum, Fintype.card_fin, e2]
    omega
  obtain ⟨O', fO', B', -, -, hred', hO'⟩ := H (lam * (1 + δ * k)) h2 (Fin lam) (Fin lam ⊕ O)
    (by rw [Fintype.card_fin, e2]; omega) hcard2
  refine ⟨O, O', fO, fO', B, B', hO, hO', fun Ω x y w ws => ?_⟩
  refine divide B B' x y w ws b hB hg hl hred hred' ?_ ?_ ?_
  · rw [Fintype.card_fin, hk]
  · rw [Fintype.card_fin, Fintype.card_fin]; exact h1
  · rw [Fintype.card_fin]
    omega

end RefereeIdentity

/-! ## Lemma `lem:short`, Step 2: the algebra (lines 620–628) -/

section Step2

/-- The derivatives of the paper in abstract form: additive maps `D i` (the paper's `∂_i`)
and `P T` (the paper's `∂^T`) on a commutative ring, with the product rule, `P ∅ = id`,
`P (T ∪ {i}) = D i ∘ P T`, commutation, and `∂_i² = 0` in the form
`P X ∘ P Y = P (X ∪ Y)` for disjoint `X, Y` and `P X ∘ P Y = 0` otherwise. The partial
derivatives of `F₂[Y_1,…,Y_q]` satisfy these laws; that instance is not constructed here. -/
structure Deriv (R ι : Type) [CommRing R] [DecidableEq ι] where
  /-- the derivative `∂_i` -/
  D : ι → R →+ R
  /-- the iterated derivative `∂^T` -/
  P : Finset ι → R →+ R
  leib : ∀ i a b, D i (a * b) = D i a * b + a * D i b
  P_empty : ∀ a, P ∅ a = a
  P_insert : ∀ i T a, i ∉ T → P (insert i T) a = D i (P T a)
  comm : ∀ i T a, D i (P T a) = P T (D i a)
  P_union : ∀ X Y a, Disjoint X Y → P X (P Y a) = P (X ∪ Y) a
  P_sq : ∀ X Y a, ¬ Disjoint X Y → P X (P Y a) = 0

variable {R ι : Type} [CommRing R] [CharP R 2] [DecidableEq ι]

theorem even_nsmul {n : ℕ} (h : Even n) (r : R) : n • r = 0 := by
  obtain ⟨m, rfl⟩ := h
  rw [add_nsmul, CharTwo.add_self_eq_zero]

theorem odd_nsmul {n : ℕ} (h : Odd n) (r : R) : n • r = r := by
  obtain ⟨m, rfl⟩ := h
  rw [add_nsmul, one_nsmul, even_nsmul (even_two_mul m), zero_add]

variable (δ : Deriv R ι) (𝒢 : AddSubgroup R) (T : Finset ι) (κ : ℕ) (u v : R)

/-- Step 2, the terms with `c ≠ c'` (lines 622–624): if `|c' ∖ c| ≥ κ` then
`∂^c u · ∂^{T∖c'} v` is good. Here `𝒢` is the group of `d`-good functions, and `good` says that
`∂^A(u ∂^{T'} v) ∈ 𝒢` whenever `T' ⊆ T` misses at least `κ` elements of `T`. -/
theorem step2_offdiag
    (good : ∀ A T' : Finset ι, T' ⊆ T → κ ≤ (T \ T').card → δ.P A (u * δ.P T' v) ∈ 𝒢)
    {c c' : Finset ι} (hc : c ⊆ T) (hc' : c' ⊆ T) (far : κ ≤ (c' \ c).card) :
    δ.P c u * δ.P (T \ c') v ∈ 𝒢 := by
  rw [leibniz δ.D δ.P δ.leib δ.P_empty δ.P_insert δ.comm c u (δ.P (T \ c') v)]
  refine 𝒢.sum_mem fun A _ => ?_
  by_cases dis : Disjoint (c \ A) (T \ c')
  · rw [δ.P_union _ _ _ dis]
    refine good A _ (union_subset (sdiff_subset.trans hc) sdiff_subset)
      (le_trans far (card_le_card ?_))
    intro t ht
    obtain ⟨h1, h2⟩ := mem_sdiff.mp ht
    refine mem_sdiff.mpr ⟨hc' h1, fun h => ?_⟩
    rcases mem_union.mp h with h | h
    · exact h2 (mem_sdiff.mp h).1
    · exact (mem_sdiff.mp h).2 h1
  · rw [δ.P_sq _ _ _ dis, mul_zero, map_zero]
    exact 𝒢.zero_mem

/-- Step 2, the terms with `c = c'` (lines 624–627): summed over a family `𝓕` of subsets of
`T` with `|𝓕|` odd in which every `A` with `0 < |A| < κ` lies in an even number of members,
they give `μ = u ∂^T v` plus a good function. -/
theorem step2_diag
    (good : ∀ A T' : Finset ι, T' ⊆ T → κ ≤ (T \ T').card → δ.P A (u * δ.P T' v) ∈ 𝒢)
    (ℱ : Finset (Finset ι)) (sub : ∀ c ∈ ℱ, c ⊆ T) (odd : Odd ℱ.card)
    (even : ∀ A : Finset ι, A.Nonempty → A.card < κ → Even (ℱ.filter fun c => A ⊆ c).card) :
    (∑ c ∈ ℱ, δ.P c u * δ.P (T \ c) v) + u * δ.P T v ∈ 𝒢 := by
  have diag : ∀ c ∈ ℱ, δ.P c u * δ.P (T \ c) v =
      ∑ A ∈ T.powerset, if A ⊆ c then δ.P A (u * δ.P (T \ A) v) else 0 := by
    intro c hc
    rw [leibniz δ.D δ.P δ.leib δ.P_empty δ.P_insert δ.comm c u (δ.P (T \ c) v), ← sum_filter]
    have e : T.powerset.filter (fun A => A ⊆ c) = c.powerset := by
      ext A
      simp only [mem_filter, mem_powerset]
      exact ⟨fun h => h.2, fun h => ⟨h.trans (sub c hc), h⟩⟩
    rw [e]
    refine sum_congr rfl fun A hA => ?_
    have hA' := mem_powerset.mp hA
    have dis : Disjoint (c \ A) (T \ c) :=
      disjoint_left.mpr fun t h1 h2 => (mem_sdiff.mp h2).2 (mem_sdiff.mp h1).1
    have un : (c \ A) ∪ (T \ c) = T \ A := by
      ext t
      simp only [mem_union, mem_sdiff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨sub c hc h1, h2⟩
        · exact ⟨h1, fun h => h2 (hA' h)⟩
      · rintro ⟨h1, h2⟩
        by_cases h : t ∈ c
        · exact Or.inl ⟨h, h2⟩
        · exact Or.inr ⟨h1, h⟩
    rw [δ.P_union _ _ _ dis, un]
  rw [sum_congr rfl diag, sum_comm]
  have count : ∀ A ∈ T.powerset, (∑ c ∈ ℱ, if A ⊆ c then δ.P A (u * δ.P (T \ A) v) else 0) =
      (ℱ.filter fun c => A ⊆ c).card • δ.P A (u * δ.P (T \ A) v) := by
    intro A _
    rw [← sum_filter, sum_const]
  rw [sum_congr rfl count, ← add_sum_erase _ _ (mem_powerset.mpr (empty_subset T))]
  have all : (ℱ.filter fun c => (∅ : Finset ι) ⊆ c) = ℱ := filter_true_of_mem fun c _ => empty_subset c
  rw [all, odd_nsmul odd, δ.P_empty, sdiff_empty]
  have rest : (∑ A ∈ T.powerset.erase ∅,
      (ℱ.filter fun c => A ⊆ c).card • δ.P A (u * δ.P (T \ A) v)) ∈ 𝒢 := by
    refine 𝒢.sum_mem fun A hA => ?_
    obtain ⟨ne, hA'⟩ := mem_erase.mp hA
    have hAT := mem_powerset.mp hA'
    by_cases small : A.card < κ
    · rw [even_nsmul (even A (nonempty_iff_ne_empty.mpr ne) small)]
      exact 𝒢.zero_mem
    · exact 𝒢.nsmul_mem (good A (T \ A) sdiff_subset
        (by rw [Finset.sdiff_sdiff_eq_self hAT]; omega)) _
  rw [add_comm (u * δ.P T v), add_assoc, CharTwo.add_self_eq_zero, add_zero]
  exact rest

/-- **Step 2, conclusion for `a ≠ a'`** (line 624): `u_a v_{a'}` is good, where
`u_a = ∑_{c∈𝓕_a} ∂^c u` and `v_{a'} = ∑_{c'∈𝓕_{a'}} ∂^{T∖c'} v`. -/
theorem step2_cross
    (good : ∀ A T' : Finset ι, T' ⊆ T → κ ≤ (T \ T').card → δ.P A (u * δ.P T' v) ∈ 𝒢)
    (ℱ ℱ' : Finset (Finset ι)) (sub : ∀ c ∈ ℱ, c ⊆ T) (sub' : ∀ c ∈ ℱ', c ⊆ T)
    (far : ∀ c ∈ ℱ, ∀ c' ∈ ℱ', κ ≤ (c' \ c).card) :
    (∑ c ∈ ℱ, δ.P c u) * (∑ c' ∈ ℱ', δ.P (T \ c') v) ∈ 𝒢 := by
  rw [sum_mul_sum]
  exact 𝒢.sum_mem fun c hc => 𝒢.sum_mem fun c' hc' =>
    step2_offdiag δ 𝒢 T κ u v good (sub c hc) (sub' c' hc') (far c hc c' hc')

/-- **Step 2, conclusion for `a = a'`** (lines 624–627): `u_a v_a + μ` is good, given
(i) `|c' ∖ c| ≥ κ` for distinct `c, c' ∈ 𝓕_a` and (ii) the parity conditions. -/
theorem step2_same
    (good : ∀ A T' : Finset ι, T' ⊆ T → κ ≤ (T \ T').card → δ.P A (u * δ.P T' v) ∈ 𝒢)
    (ℱ : Finset (Finset ι)) (sub : ∀ c ∈ ℱ, c ⊆ T)
    (far : ∀ c ∈ ℱ, ∀ c' ∈ ℱ, c ≠ c' → κ ≤ (c' \ c).card) (odd : Odd ℱ.card)
    (even : ∀ A : Finset ι, A.Nonempty → A.card < κ → Even (ℱ.filter fun c => A ⊆ c).card) :
    (∑ c ∈ ℱ, δ.P c u) * (∑ c' ∈ ℱ, δ.P (T \ c') v) + u * δ.P T v ∈ 𝒢 := by
  rw [sum_mul_sum]
  have split : ∀ c ∈ ℱ, ∑ c' ∈ ℱ, δ.P c u * δ.P (T \ c') v =
      δ.P c u * δ.P (T \ c) v + ∑ c' ∈ ℱ.erase c, δ.P c u * δ.P (T \ c') v :=
    fun c hc => (add_sum_erase ℱ _ hc).symm
  rw [sum_congr rfl split, sum_add_distrib, add_right_comm]
  refine 𝒢.add_mem (step2_diag δ 𝒢 T κ u v good ℱ sub odd even) ?_
  exact 𝒢.sum_mem fun c hc => 𝒢.sum_mem fun c' hc' =>
    step2_offdiag δ 𝒢 T κ u v good (sub c hc) (sub c' (mem_of_mem_erase hc'))
      (far c hc c' (mem_of_mem_erase hc') (ne_of_mem_erase hc').symm)

end Step2

/-! ## "Both properties survive restricting `I, J` to subsets and appending outputs" (line 525) -/

section Padding
variable {I O : Type}

/-- Appending outputs to a `g`-reducing map keeps it `g`-reducing (line 525). -/
theorem Reducing.append {O2 : Type} {B : (I → Bit) → (J → Bit) → O → Bit} {g : ℕ}
    (h : Reducing B g) (B2 : (I → Bit) → (J → Bit) → O2 → Bit) :
    Reducing (fun x y => (Sum.elim (B x y) (B2 x y) : O ⊕ O2 → Bit)) g := by
  intro T S hS
  let x' : Free I J (O ⊕ O2) → I → Bit := fun ω => ω.1
  let y' : Free I J (O ⊕ O2) → J → Bit := fun ω => ω.2.1
  let w' : Free I J (O ⊕ O2) → O → Bit := fun ω o => ω.2.2 (Sum.inl o)
  obtain ⟨v, hv, r, hr, e⟩ := Submodule.mem_sup.mp (h.subst x' y' w' T S hS)
  have hv' : v ∈ Det (fun ω : Free I J (O ⊕ O2) =>
      (ω.2.1, ω.2.2 + Sum.elim (B ω.1 ω.2.1) (B2 ω.1 ω.2.1))) := by
    obtain ⟨f, hf⟩ := hv
    exact ⟨fun q => f (q.1, fun o => q.2 (Sum.inl o)), fun ω => hf ω⟩
  have hC : ∀ φ ∈ Det (fun ω => (x' ω, w' ω)),
      φ ∈ Det (fun ω : Free I J (O ⊕ O2) => (ω.1, ω.2.2)) := by
    rintro φ ⟨f, hf⟩
    exact ⟨fun q => f (q.1, fun o => q.2 (Sum.inl o)), fun ω => hf ω⟩
  have hr' : r ∈ Poly (Det (fun ω : Free I J (O ⊕ O2) => (ω.1, ω.2.2))) y'
      (((g - 1) * S.card) / g) :=
    Submodule.span_mono (by
      rintro p ⟨φ, hφ, S', hS', rfl⟩
      exact ⟨φ, hC φ hφ, S', hS', rfl⟩) hr
  have := Submodule.add_mem_sup hv' hr'
  rw [e] at this
  exact this

/-- Restricting the inputs of a `g`-reducing map to subsets of `I` and `J` (the other bits
are set to `0`) keeps it `g`-reducing (line 525). The subsets are given by embeddings. -/
theorem Reducing.restrict {I₀ J₀ : Type} {B : (I → Bit) → (J → Bit) → O → Bit} {g : ℕ}
    (h : Reducing B g) (eI : I₀ ↪ I) (eJ : J₀ ↪ J) :
    Reducing (fun (x : I₀ → Bit) (y : J₀ → Bit) =>
      B (Function.extend eI x 0) (Function.extend eJ y 0)) g := by
  classical
  intro T S hS
  let x' : Free I₀ J₀ O → I → Bit := fun ω => Function.extend eI ω.1 0
  let y' : Free I₀ J₀ O → J → Bit := fun ω => Function.extend eJ ω.2.1 0
  let w' : Free I₀ J₀ O → O → Bit := fun ω => ω.2.2
  obtain ⟨v, hv, r, hr, e⟩ := Submodule.mem_sup.mp
    (h.subst x' y' w' (T.map eI) (S.map eJ) (by rw [card_map, card_map]; exact hS))
  have eT : mono x' (T.map eI) = mono (fX (J := J₀) (O := O)) T := by
    funext ω
    show ∏ i ∈ T.map eI, Function.extend eI ω.1 0 i = ∏ i ∈ T, ω.1 i
    rw [prod_map]
    exact prod_congr rfl fun i _ => eI.injective.extend_apply _ _ _
  have eS : mono y' (S.map eJ) = mono (fY (I := I₀) (O := O)) S := by
    funext ω
    show ∏ j ∈ S.map eJ, Function.extend eJ ω.2.1 0 j = ∏ j ∈ S, ω.2.1 j
    rw [prod_map]
    exact prod_congr rfl fun i _ => eJ.injective.extend_apply _ _ _
  rw [eT, eS] at e
  have hv' : v ∈ Det (fun ω : Free I₀ J₀ O =>
      (ω.2.1, ω.2.2 + B (Function.extend eI ω.1 0) (Function.extend eJ ω.2.1 0))) := by
    obtain ⟨f, hf⟩ := hv
    exact ⟨fun q => f (Function.extend eJ q.1 0, q.2), fun ω => hf ω⟩
  have hC : ∀ φ ∈ Det (fun ω => (x' ω, w' ω)),
      φ ∈ Det (fun ω : Free I₀ J₀ O => (ω.1, ω.2.2)) := by
    rintro φ ⟨f, hf⟩
    exact ⟨fun q => f (Function.extend eI q.1 0, q.2), fun ω => hf ω⟩
  have hr' : r ∈ Poly (Det (fun ω : Free I₀ J₀ O => (ω.1, ω.2.2)))
      (fY (I := I₀) (J := J₀) (O := O)) (((g - 1) * (S.map eJ).card) / g) := by
    refine (Submodule.span_le.mpr ?_) hr
    rintro p ⟨φ, hφ, S', hS', rfl⟩
    by_cases all : ∀ j ∈ S', ∃ j₀, eJ j₀ = j
    · have eq : mono y' S' = mono (fY (I := I₀) (O := O)) (S'.preimage eJ eJ.injective.injOn) := by
        funext ω
        show ∏ j ∈ S', Function.extend eJ ω.2.1 0 j =
          ∏ j ∈ S'.preimage eJ eJ.injective.injOn, ω.2.1 j
        rw [← prod_preimage eJ S' eJ.injective.injOn (fun j => Function.extend eJ ω.2.1 0 j)
          (fun j hj hn => absurd (all j hj) hn)]
        exact prod_congr rfl fun i _ => eJ.injective.extend_apply _ _ _
      have cardle : (S'.preimage eJ eJ.injective.injOn).card ≤ S'.card := by
        rw [← card_map eJ]
        refine card_le_card fun j hj => ?_
        obtain ⟨j₀, h0, rfl⟩ := mem_map.mp hj
        exact mem_preimage.mp h0
      show φ * mono y' S' ∈ _
      rw [eq]
      exact Poly.gen (hC φ hφ) (cardle.trans hS')
    · push Not at all
      obtain ⟨j, hj, hn⟩ := all
      have z : mono y' S' = 0 := by
        funext ω
        exact prod_eq_zero hj (Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hn a ha)
      show φ * mono y' S' ∈ _
      rw [z, mul_zero]
      exact Submodule.zero_mem _
  rw [card_map] at hr'
  have := Submodule.add_mem_sup hv' hr'
  rw [e] at this
  exact this

end Padding

/-! ## An unconditional instance: the product maps -/

section Products
variable {I K : Type}

/-- The map listing all products `x_i y_j` is bilinear, in the form used by `divide`. -/
theorem products_bilinear [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (x : I → Bit) (y : J → Bit) (o : I × J) :
    x o.1 * y o.2 = ∑ i, ∑ j, (if o = (i, j) then (1 : Bit) else 0) * x i * y j := by
  rw [sum_eq_single o.1, sum_eq_single o.2]
  · simp
  · intro j _ hj
    rw [if_neg (fun h => hj (congrArg Prod.snd h).symm), zero_mul, zero_mul]
  · intro h
    exact absurd (mem_univ _) h
  · intro i _ hi
    exact sum_eq_zero fun j _ => by
      rw [if_neg (fun h => hi (congrArg Prod.fst h).symm), zero_mul, zero_mul]
  · intro h
    exact absurd (mem_univ _) h

/-- **`lem:reducing` and `lem:divide` combined, with no hypothesis left open**: for the
maps that list all products (which are `1`-exposing, hence `32`-reducing) the inclusion
(eq:ref) holds as soon as there are `k ≥ 18·32²·l²` players and the lengths are below `2^l`.
This shows that the hypotheses of `divide` are jointly satisfiable; the output lengths are
quadratic here, and `lem:short` is what makes them nearly linear. -/
theorem divide_products [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J]
    [DecidableEq K] {l : ℕ} (hl : 1 ≤ l) (hk : 18 * 32 ^ 2 * l ^ 2 ≤ Fintype.card K)
    (hJ : Fintype.card K * Fintype.card J < 2 ^ l)
    (hIO : Fintype.card I + Fintype.card I * (Fintype.card K * Fintype.card J) < 2 ^ l)
    (x : Ω → I → Bit) (y : Ω → K → J → Bit) (w : Ω → I × (K × J) → Bit)
    (ws : Ω → K → J × (I ⊕ I × (K × J)) → Bit) :
    Det (fun ω => (x ω, y ω)) ≤
      Det (fun ω => (y ω,
        zeta (fun (x : I → Bit) (y : K × J → Bit) (p : I × (K × J)) => x p.1 * y p.2) x y w ω,
        zetas (fun (x : J → Bit) (y : I ⊕ I × (K × J) → Bit)
          (p : J × (I ⊕ I × (K × J))) => x p.1 * y p.2) x y w ws ω)) ⊔
        ⨆ i : K, Det fun ω => (x ω, w ω, ws ω, fun j : {j : K // j ≠ i} => y ω j) := by
  have r1 : Reducing (fun (x : I → Bit) (y : K × J → Bit) (p : I × (K × J)) => x p.1 * y p.2)
      32 := (products_exposing (I := I) (J := K × J)).reducing le_rfl
  have r2 : Reducing (fun (x : J → Bit) (y : I ⊕ I × (K × J) → Bit)
      (p : J × (I ⊕ I × (K × J))) => x p.1 * y p.2) 32 :=
    (products_exposing (I := J) (J := I ⊕ I × (K × J))).reducing le_rfl
  refine divide _ _ x y w ws (fun o i p => if o = (i, p) then (1 : Bit) else 0)
    (fun x y o => products_bilinear x y o) (by norm_num) hl r1 r2 hk hJ ?_
  rw [Fintype.card_prod, Fintype.card_prod]
  exact hIO

end Products

/-! ## Lemma `lem:short`: sections in one variable, and the output count -/

section Sections
open Polynomial
variable {F : Type} [CommRing F] [CharP F 2]

/-- "In one variable, `v = v₀(Y²) + Y v₁(Y²)` gives `v₁(Y²) = ∂v` and `v₀(Y²) = v + Y ∂v`"
(line 552), over any commutative ring of characteristic two. -/
theorem section_one (v0 v1 : F[X]) :
    derivative (expand F 2 v0 + X * expand F 2 v1) = expand F 2 v1 ∧
    (expand F 2 v0 + X * expand F 2 v1) +
      X * derivative (expand F 2 v0 + X * expand F 2 v1) = expand F 2 v0 := by
  have d0 : ∀ p : F[X], derivative (expand F 2 p) = 0 := by
    intro p
    rw [derivative_expand]
    have two : ((2 : ℕ) : F[X]) = 0 := CharP.cast_eq_zero _ 2
    rw [two, zero_mul, mul_zero]
  have d : derivative (expand F 2 v0 + X * expand F 2 v1) = expand F 2 v1 := by
    rw [derivative_add, derivative_mul, d0, d0, derivative_X, one_mul, mul_zero, add_zero,
      zero_add]
  refine ⟨d, ?_⟩
  rw [d, add_assoc, CharTwo.add_self_eq_zero, add_zero]

end Sections

section OutputCount

/-- A `q`-element set has at most `(q+1)^h` subsets of at most `h` elements. -/
theorem small_subsets (q h : ℕ) :
    ((univ : Finset (Finset (Fin q))).filter fun T => T.card ≤ h).card ≤ (q + 1) ^ h := by
  have fib := card_eq_sum_card_fiberwise (s := (univ : Finset (Finset (Fin q))).filter
    fun T => T.card ≤ h) (t := range (h + 1)) (f := fun T => T.card)
    (fun T hT => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hT).2))
  rw [fib, add_pow]
  refine sum_le_sum fun i hi => ?_
  have hi' : i ≤ h := Nat.lt_succ_iff.mp (mem_range.mp hi)
  calc (((univ : Finset (Finset (Fin q))).filter fun T => T.card ≤ h).filter
        fun T => T.card = i).card ≤ (powersetCard i (univ : Finset (Fin q))).card :=
        card_le_card fun T hT => mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hT).2⟩
    _ = q.choose i := by rw [card_powersetCard, card_univ, Fintype.card_fin]
    _ ≤ q ^ i := Nat.choose_le_pow q i
    _ ≤ q ^ i * 1 ^ (h - i) * h.choose i := by
        rw [one_pow, mul_one]
        exact Nat.le_mul_of_pos_right _ (Nat.choose_pos hi')

/-- The output count of `lem:short` (line 561): there are at most `(q+1)^{b h₀}` tuples
`(T_0,…,T_{b-1})` of subsets of `[q]` of size at most `h₀`. (Each listed polynomial has
at most `(2N)^q` coefficients, which gives the paper's bound `(q+1)^{b h₀} (2N)^q`.) -/
theorem tuples_count (q h b : ℕ) :
    Fintype.card (Fin b → {T : Finset (Fin q) // T.card ≤ h}) ≤ (q + 1) ^ (b * h) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (small_subsets q h) b

end OutputCount

section Families
variable {κ τ : Type} [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]

/-- **Claim (ii) of Step 2 (lines 616–619) in the form used by `step2_same`.** Let
`Λ : F^κ → F^T` be additive, let `c(χ)` be the support of `Λχ`, and suppose that the sets
`c(χ)`, `χ ≠ 0`, are pairwise different (this follows from (i)). Then the family
`𝓕 = {c(χ) : χ ≠ 0}` has an odd number of members, and every `A` with `0 < |A| < κ` lies in an
even number of them. -/
theorem family_parity [Nonempty κ] (Λ : (κ → Bit) →+ (τ → Bit))
    (inj : ∀ χ χ' : κ → Bit, χ ≠ 0 → χ' ≠ 0 →
      (univ.filter fun t => Λ χ t = 1) = (univ.filter fun t => Λ χ' t = 1) → χ = χ') :
    Odd (((univ : Finset (κ → Bit)).erase 0).image
      fun χ => univ.filter fun t => Λ χ t = 1).card ∧
    ∀ A : Finset τ, A.Nonempty → A.card < Fintype.card κ →
      Even ((((univ : Finset (κ → Bit)).erase 0).image
        fun χ => univ.filter fun t => Λ χ t = 1).filter fun c => A ⊆ c).card := by
  have injOn : ∀ s : Finset (κ → Bit), s ⊆ univ.erase 0 →
      Set.InjOn (fun χ : κ → Bit => univ.filter fun t => Λ χ t = 1) ↑s := by
    intro s hs χ hχ χ' hχ' eq
    exact inj χ χ' (ne_of_mem_erase (hs hχ)) (ne_of_mem_erase (hs hχ')) eq
  constructor
  · rw [card_image_of_injOn (injOn _ subset_rfl), ← ZMod.natCast_eq_one_iff_odd,
      ← odd_count (κ := κ)]
    simp
  · intro A hA small
    rw [filter_image, card_image_of_injOn (injOn _ (filter_subset _ _)),
      ← ZMod.natCast_eq_zero_iff_even, ← parity Λ A hA small, ← sum_boole]
    refine sum_congr rfl fun χ _ => ?_
    have iff : (A ⊆ univ.filter fun t => Λ χ t = 1) ↔ ∀ t ∈ A, Λ χ t = 1 :=
      ⟨fun h t ht => (mem_filter.mp (h ht)).2, fun h t ht => mem_filter.mpr ⟨mem_univ _, h t ht⟩⟩
    by_cases h : ∀ t ∈ A, Λ χ t = 1
    · rw [if_pos h, if_pos (iff.mpr h)]
    · rw [if_neg h, if_neg (mt iff.mp h)]

end Families

/-! ## The partial derivatives of `F[Y]` are an instance of `Deriv` -/

section DerivInstance
open MvPolynomial
variable {σ F : Type} [DecidableEq σ] [CommRing F]

/-- `∂_i` as a linear endomorphism of `F[Y_i : i ∈ σ]`. -/
def dEnd (i : σ) : Module.End F (MvPolynomial σ F) :=
  ((pderiv i : Derivation F _ _) : MvPolynomial σ F →ₗ[F] MvPolynomial σ F)

theorem dEnd_commute (i j : σ) : Commute (dEnd (F := F) i) (dEnd j) := by
  refine LinearMap.ext fun p => ?_
  show pderiv i (pderiv j p) = pderiv j (pderiv i p)
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    by_cases h : i = j
    · subst h; rfl
    · rw [pderiv_monomial, pderiv_monomial, pderiv_monomial, pderiv_monomial]
      have e1 : (s - Finsupp.single j 1 : σ →₀ ℕ) i = s i := by
        simp [Finsupp.tsub_apply, Ne.symm h]
      have e2 : (s - Finsupp.single i 1 : σ →₀ ℕ) j = s j := by
        simp [Finsupp.tsub_apply, h]
      rw [e1, e2, tsub_right_comm]
      congr 1
      ring
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]

omit [DecidableEq σ] in
/-- "In characteristic two `∂_i² = 0`" (line 545). -/
theorem dEnd_sq [CharP F 2] (i : σ) (p : MvPolynomial σ F) : dEnd i (dEnd i p) = 0 := by
  show pderiv i (pderiv i p) = 0
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [pderiv_monomial, pderiv_monomial]
    have z : a * (s i : F) * (((s - Finsupp.single i 1 : σ →₀ ℕ) i : ℕ) : F) = 0 := by
      have e : (s - Finsupp.single i 1 : σ →₀ ℕ) i = s i - 1 := by simp [Finsupp.tsub_apply]
      rw [e, mul_assoc, ← Nat.cast_mul]
      obtain ⟨m, hm⟩ := Nat.even_mul_pred_self (s i)
      rw [hm, Nat.cast_add, CharTwo.add_self_eq_zero, mul_zero]
    rw [z, map_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]

/-- `∂^T`, the composition of the commuting maps `∂_i`, `i ∈ T`. -/
def pd (T : Finset σ) : Module.End F (MvPolynomial σ F) :=
  T.noncommProd dEnd fun i _ j _ _ => dEnd_commute i j

theorem pd_insert (i : σ) (T : Finset σ) (hi : i ∉ T) :
    pd (F := F) (insert i T) = dEnd i * pd T :=
  noncommProd_insert_of_notMem _ _ _ _ hi

theorem pd_empty : pd (F := F) (∅ : Finset σ) = 1 := noncommProd_empty _ _

theorem pd_union {X Y : Finset σ} (dis : Disjoint X Y) : pd (F := F) (X ∪ Y) = pd X * pd Y :=
  noncommProd_union_of_disjoint dis _ _

theorem pd_comm (i : σ) (T : Finset σ) : Commute (dEnd (F := F) i) (pd T) :=
  noncommProd_commute T dEnd _ (dEnd i) fun j _ => dEnd_commute i j

theorem pd_sq [CharP F 2] {X Y : Finset σ} (h : ¬ Disjoint X Y) (a : MvPolynomial σ F) :
    pd X (pd Y a) = 0 := by
  obtain ⟨i, hiX, hiY⟩ := not_disjoint_iff.mp h
  have hX : pd (F := F) X = pd (X.erase i) * dEnd i := by
    conv_lhs => rw [← insert_erase hiX]
    rw [pd_insert _ _ (notMem_erase i X), (pd_comm i _).eq]
  have hY : pd (F := F) Y = dEnd i * pd (Y.erase i) := by
    conv_lhs => rw [← insert_erase hiY]
    rw [pd_insert _ _ (notMem_erase i Y)]
  rw [hX, hY]
  show pd (X.erase i) (dEnd i (dEnd i (pd (Y.erase i) a))) = 0
  rw [dEnd_sq, map_zero]

/-- The partial derivatives of a polynomial ring in characteristic two satisfy the laws of
`Deriv`; so `leibniz` and the Step 2 lemmas apply to the paper's ring `𝓡 = F₂[Y_1,…,Y_q]`
(and to polynomial rings over any commutative ring of characteristic two, such as a ring of
functions `Ω → F₂`). -/
def pderivDeriv (σ F : Type) [DecidableEq σ] [CommRing F] [CharP F 2] :
    Deriv (MvPolynomial σ F) σ where
  D i := (dEnd i).toAddMonoidHom
  P T := (pd T).toAddMonoidHom
  leib i a b := by
    show pderiv i (a * b) = pderiv i a * b + a * pderiv i b
    rw [pderiv_mul]
  P_empty a := by
    show pd (F := F) ∅ a = a
    rw [pd_empty]
    rfl
  P_insert i T a hi := by
    show pd (insert i T) a = dEnd i (pd T a)
    rw [pd_insert i T hi]
    rfl
  comm i T a := LinearMap.congr_fun (pd_comm i T).eq a
  P_union X Y a dis := by
    show pd X (pd Y a) = pd (X ∪ Y) a
    rw [pd_union dis]
    rfl
  P_sq X Y a ndis := pd_sq ndis a

end DerivInstance

/-- **Equation (eq:leib) in the paper's ring**: for polynomials over a commutative ring of
characteristic two, `(∂^c u) v = ∑_{A ⊆ c} ∂^A (u ∂^{c∖A} v)`. -/
theorem leibniz_poly {σ F : Type} [DecidableEq σ] [CommRing F] [CharP F 2] (c : Finset σ)
    (u v : MvPolynomial σ F) : pd c u * v = ∑ A ∈ c.powerset, pd A (u * pd (c \ A) v) :=
  leibniz (pderivDeriv σ F).D (pderivDeriv σ F).P (pderivDeriv σ F).leib
    (pderivDeriv σ F).P_empty (pderivDeriv σ F).P_insert (pderivDeriv σ F).comm c u v

/-! ## Lemma `lem:short`: good functions (lines 565–572), for scalar functions

A function with values in the polynomial ring is `d`-good iff all its coefficients are; so
the notion is stated for one coefficient, i.e. for a function `Free I J O → Bit`. -/

section Good
variable {I O : Type}

/-- `μ` is `d`-good: `μ y^S ∈ Vis + Low_d` for all `|S| = d`. -/
def Good (B : (I → Bit) → (J → Bit) → O → Bit) (d : ℕ) (μ : Free I J O → Bit) : Prop :=
  ∀ S : Finset J, S.card = d → μ * mono fY S ∈ Vis B ⊔ Low I J O d

/-- Goodness "is preserved by sums" (line 569). -/
theorem Good.add {B : (I → Bit) → (J → Bit) → O → Bit} {d : ℕ} {μ μ' : Free I J O → Bit}
    (h : Good B d μ) (h' : Good B d μ') : Good B d (μ + μ') := by
  intro S hS
  rw [add_mul]
  exact Submodule.add_mem _ (h S hS) (h' S hS)

/-- Goodness "is preserved by increasing `d`" (line 569). -/
theorem Good.mono_d [DecidableEq J] {B : (I → Bit) → (J → Bit) → O → Bit} {d d' : ℕ}
    {μ : Free I J O → Bit} (h : Good B d μ) (le : d ≤ d') : Good B d' μ := by
  intro S hS
  obtain ⟨S0, hS0, hc⟩ := exists_subset_card_eq (le.trans hS.ge)
  obtain ⟨v, hv, r, hr, e⟩ := Submodule.mem_sup.mp (h S0 hc)
  have split : mono fY S = mono (fY (I := I) (O := O)) S0 * mono fY (S \ S0) := by
    rw [mono_union, union_sdiff_of_subset hS0]
  have e' : μ * mono fY S = v * mono fY (S \ S0) + r * mono fY (S \ S0) := by
    rw [split, ← add_mul, e, mul_assoc]
  rw [e']
  refine Submodule.add_mem_sup (Det.mul hv ⟨fun q => ∏ j ∈ S \ S0, q.1 j, fun _ => rfl⟩) ?_
  have hrest : mono fY (S \ S0) ∈ Low I J O (S \ S0).card := by
    have := Poly.gen (C := Det fun ω : Free I J O => (fX ω, fW ω)) (y := fY) (S := S \ S0)
      Det.one le_rfl
    rwa [one_mul] at this
  refine Poly.mono_deg ?_ (Poly.mul (fun a ha b hb => Det.mul ha hb) hr hrest)
  rw [card_sdiff_of_subset hS0, hc, hS]
  omega

/-- "The listed polynomials are `0`-good, since `B(x,y) = (w + B(x,y)) + w`" (line 570):
every output coordinate of `B` is `0`-good. -/
theorem good_output (B : (I → Bit) → (J → Bit) → O → Bit) (o : O) :
    Good B 0 (fun ω : Free I J O => B ω.1 ω.2.1 o) := by
  intro S hS
  rw [card_eq_zero.mp hS, mono_empty, mul_one]
  have e : (fun ω : Free I J O => B ω.1 ω.2.1 o) =
      (fun ω : Free I J O => ω.2.2 o + B ω.1 ω.2.1 o) + (fun ω => ω.2.2 o) := by
    funext ω
    simp only [Pi.add_apply]
    rw [add_comm (ω.2.2 o), add_assoc, cancelBit, add_zero]
  rw [e]
  exact Submodule.add_mem_sup ⟨fun q => q.2 o, fun _ => rfl⟩
    (Poly.coef ⟨fun q => q.2 o, fun _ => rfl⟩)

/-- "If all `x_a y_{a'}` are `d`-good, then `B` is `(d+1)`-exposing" (line 571). -/
theorem exposing_of_good [DecidableEq J] {B : (I → Bit) → (J → Bit) → O → Bit} {d : ℕ}
    (h : ∀ (i : I) (j : J), Good B d (fun ω : Free I J O => ω.1 i * ω.2.1 j)) :
    Exposing B (d + 1) := by
  intro i S hS
  obtain ⟨j, hj⟩ : S.Nonempty := card_pos.mp (by omega)
  have e : (fun ω : Free I J O => ω.1 i) * mono fY S =
      (fun ω : Free I J O => ω.1 i * ω.2.1 j) * mono fY (S.erase j) := by
    funext ω
    show ω.1 i * ∏ j' ∈ S, ω.2.1 j' = ω.1 i * ω.2.1 j * ∏ j' ∈ S.erase j, ω.2.1 j'
    rw [← mul_prod_erase S _ hj, mul_assoc]
  rw [e, Nat.add_sub_cancel]
  exact h i j (S.erase j) (by rw [card_erase_of_mem hj, hS]; rfl)

end Good

/-! ## The substitution principle (lines 510–514), general form -/

section Substitution

/-- The product of two spaces: the span of the products. -/
def SpaceMul (C D : Submodule Bit (Ω → Bit)) : Submodule Bit (Ω → Bit) :=
  Submodule.span Bit {ψ | ∃ c ∈ C, ∃ d ∈ D, ψ = c * d}

/-- The space `{φ ∘ π : φ ∈ V}`. -/
def Pull (π : Ω → Ω₀) (V : Submodule Bit (Ω₀ → Bit)) : Submodule Bit (Ω → Bit) :=
  V.map (LinearMap.funLeft Bit Bit π)

/-- **Substitution** (lines 510–514): if `V ⊆ ∑_j C_j 𝒟(β_j)` on `Ω₀` and `π : Ω → Ω₀` is
any map, the same inclusion holds on `Ω` after composing everything with `π`. -/
theorem substitution {ι : Type} (π : Ω → Ω₀) (V : Submodule Bit (Ω₀ → Bit))
    (C : ι → Submodule Bit (Ω₀ → Bit)) (β : ι → Ω₀ → A)
    (h : V ≤ ⨆ j, SpaceMul (C j) (Det (β j))) :
    Pull π V ≤ ⨆ j, SpaceMul (Pull π (C j)) (Det (β j ∘ π)) := by
  refine (Submodule.map_mono h).trans ?_
  rw [Submodule.map_iSup]
  refine iSup_mono fun j => ?_
  rw [Submodule.map_le_iff_le_comap]
  refine Submodule.span_le.mpr ?_
  rintro ψ ⟨c, hc, d, hd, rfl⟩
  have hc' : c ∘ π ∈ Pull π (C j) := Submodule.mem_map_of_mem (f := LinearMap.funLeft Bit Bit π) hc
  exact Submodule.subset_span ⟨c ∘ π, hc', d ∘ π, Det.comp π hd, rfl⟩

end Substitution

/-! ## `lem:referee` from the conclusion of `lem:short` -/

section RefereeFromShort

/-- `g`-reducing maps are `g'`-reducing for `g' ≥ g ≥ 1` (used for the "running maxima" in
the proof of `lem:referee`, line 732). -/
theorem Reducing.mono_g {I O : Type} {B : (I → Bit) → (J → Bit) → O → Bit} {g g' : ℕ}
    (hg : 1 ≤ g) (le : g ≤ g') (h : Reducing B g) : Reducing B g' := by
  intro T S hS
  refine sup_le_sup_left (Poly.mono_deg ?_) _
    (h T S ((Nat.mul_le_mul_right _ le).trans hS))
  rw [Nat.le_div_iff_mul_le (by omega)]
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le le
  have hq : ((n + 1 - 1) * S.card) / (n + 1) * (n + 1) ≤ (n + 1 - 1) * S.card :=
    Nat.div_mul_le_self _ _
  simp only [Nat.add_sub_cancel] at hq ⊢
  generalize (n * S.card) / (n + 1) = q at hq ⊢
  have hqs : q ≤ S.card := by
    have : q * (n + 1) ≤ S.card * (n + 1) := hq.trans (by nlinarith)
    exact Nat.le_of_mul_le_mul_right this (by omega)
  have e2 : n + 1 + m - 1 = n + m := by omega
  rw [e2]
  nlinarith [Nat.mul_le_mul_left m hqs]

/-- Summing against a zero-extended tuple. -/
theorem sum_extend {I I' : Type} [Fintype I] [Fintype I'] (e : I ↪ I') (f : I' → Bit)
    (x : I → Bit) : ∑ i', f i' * Function.extend e x 0 i' = ∑ i, f (e i) * x i := by
  classical
  have h1 : ∑ i, f (e i) * x i = ∑ i' ∈ univ.map e, f i' * Function.extend e x 0 i' := by
    rw [sum_map]
    exact sum_congr rfl fun i _ => by rw [e.injective.extend_apply]
  rw [h1]
  refine (sum_subset (subset_univ _) fun i' _ hi' => ?_).symm
  rw [Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hi' (mem_map.mpr ⟨a, mem_univ _, ha⟩)]
  exact mul_zero _

/-- **`lem:referee` from the conclusion of `lem:short`, without the asymptotics.**
Hypothesis `Hs` is the statement of `lem:short` in non-asymptotic form: for every `N < 2^l`
there is a bilinear `γ`-exposing map on two `N`-bit inputs with at most `δN` outputs
(`lem:short` itself, i.e. `γ, δ = N^{o(1)}`, is not formalized). Everything else in the
proof of `lem:referee` is checked: the passage to `32γ`-reducing maps (`lem:reducing`), the
restriction to shorter inputs, and `lem:divide` with `g = 32γ`, `k = 18 g² l²`. -/
theorem referee_of_short (γ δ l lam : ℕ) (hγ : 1 ≤ γ) (hl : 1 ≤ l)
    (Hs : ∀ (N : ℕ), N < 2 ^ l →
      ∃ (O : Type) (_ : Fintype O) (B : (Fin N → Bit) → (Fin N → Bit) → O → Bit)
        (b : O → Fin N → Fin N → Bit),
        (∀ x y o, B x y o = ∑ i, ∑ j, b o i j * x i * y j) ∧ Exposing B γ ∧
        Fintype.card O ≤ δ * N)
    (h1 : 18 * (32 * γ) ^ 2 * l ^ 2 * lam < 2 ^ l)
    (h2 : lam * (1 + δ * (18 * (32 * γ) ^ 2 * l ^ 2)) < 2 ^ l) :
    ∃ (O O' : Type) (_ : Fintype O) (_ : Fintype O')
      (B : (Fin lam → Bit) → (Fin (18 * (32 * γ) ^ 2 * l ^ 2) × Fin lam → Bit) → O → Bit)
      (B' : (Fin lam → Bit) → (Fin lam ⊕ O → Bit) → O' → Bit),
      Fintype.card O ≤ δ * (18 * (32 * γ) ^ 2 * l ^ 2 * lam) ∧
      Fintype.card O' ≤ δ * (lam * (1 + δ * (18 * (32 * γ) ^ 2 * l ^ 2))) ∧
      ∀ (Ω : Type) (x : Ω → Fin lam → Bit)
        (y : Ω → Fin (18 * (32 * γ) ^ 2 * l ^ 2) → Fin lam → Bit)
        (w : Ω → O → Bit) (ws : Ω → Fin (18 * (32 * γ) ^ 2 * l ^ 2) → O' → Bit),
        Det (fun ω => (x ω, y ω)) ≤
          Det (fun ω => (y ω, zeta B x y w ω, zetas B' x y w ws ω)) ⊔
            ⨆ i : Fin (18 * (32 * γ) ^ 2 * l ^ 2),
              Det fun ω => (x ω, w ω, ws ω,
                fun j : {j : Fin (18 * (32 * γ) ^ 2 * l ^ 2) // j ≠ i} => y ω j) := by
  refine referee_identity (32 * γ) δ l lam (by omega) hl ?_ h1 h2
  intro N hN I J _ _ hI hJ
  obtain ⟨O, fO, B, b, hB, hexp, hO⟩ := Hs N hN
  obtain ⟨eI⟩ : Nonempty (I ↪ Fin N) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact hI)
  obtain ⟨eJ⟩ : Nonempty (J ↪ Fin N) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact hJ)
  refine ⟨O, fO, fun x y => B (Function.extend eI x 0) (Function.extend eJ y 0),
    fun o i j => b o (eI i) (eJ j), fun x y o => ?_, (hexp.reducing hγ).restrict eI eJ, hO⟩
  show B (Function.extend eI x 0) (Function.extend eJ y 0) o =
    ∑ i, ∑ j, b o (eI i) (eJ j) * x i * y j
  rw [hB]
  have inner : ∀ i' : Fin N, ∑ j', b o i' j' * Function.extend eI x 0 i' *
      Function.extend eJ y 0 j' =
      (∑ j, b o i' (eJ j) * y j) * Function.extend eI x 0 i' := by
    intro i'
    rw [sum_extend eJ (fun j' => b o i' j' * Function.extend eI x 0 i') y, sum_mul]
    exact sum_congr rfl fun j _ => by ring
  rw [sum_congr rfl fun i' _ => inner i', sum_extend eI (fun i' => ∑ j, b o i' (eJ j) * y j) x]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun j _ => by ring

end RefereeFromShort

/-! ## Lemma `lem:short`, Step 2 in the paper's ring

Functions with values in `𝓡 = F₂[Y_1,…,Y_q]` are modelled as polynomials whose coefficients
are functions `Free I J O → Bit`. Such a polynomial is `d`-good iff all its coefficients are. -/

section GoodPoly
open MvPolynomial
variable {I O σ : Type} [DecidableEq σ]

theorem Good.nat_smul {B : (I → Bit) → (J → Bit) → O → Bit} {d : ℕ} {μ : Free I J O → Bit}
    (h : Good B d μ) (n : ℕ) : Good B d (n • μ) := fun S hS => by
  rw [smul_mul_assoc]
  exact _root_.nsmul_mem (h S hS) n

/-- The ring of functions on the free space has characteristic two. -/
instance freeCharTwo : CharP (Free I J O → Bit) 2 :=
  CharTwo.of_one_ne_zero_of_two_eq_zero
    (fun h => one_ne_zero (congrFun h (fun _ => 0, fun _ => 0, fun _ => 0)))
    (by funext ω; show (2 : Bit) = 0; decide)

/-- The `d`-good functions with values in the polynomial ring (lines 565–569). -/
def GoodPoly (B : (I → Bit) → (J → Bit) → O → Bit) (d : ℕ) :
    AddSubgroup (MvPolynomial σ (Free I J O → Bit)) where
  carrier := {μ | ∀ m, Good B d (coeff m μ)}
  add_mem' := by
    intro a b ha hb m
    rw [coeff_add]
    exact (ha m).add (hb m)
  zero_mem' := by
    intro m S _
    rw [coeff_zero, zero_mul]
    exact Submodule.zero_mem _
  neg_mem' := by
    intro a ha m S hS
    rw [coeff_neg, neg_mul]
    exact Submodule.neg_mem _ (ha m S hS)

omit [DecidableEq σ] in
/-- Goodness is preserved by the fixed linear map `∂_i` (line 569). -/
theorem GoodPoly.dEnd_mem {B : (I → Bit) → (J → Bit) → O → Bit} {d : ℕ}
    {μ : MvPolynomial σ (Free I J O → Bit)} (hμ : μ ∈ GoodPoly B d) (i : σ) :
    dEnd i μ ∈ GoodPoly B d := by
  intro m
  show Good B d (coeff m (pderiv i μ))
  rw [coeff_pderiv]
  have e : coeff (m + Finsupp.single i 1) μ * ((m i : Free I J O → Bit) + 1) =
      (m i + 1) • coeff (m + Finsupp.single i 1) μ := by
    rw [nsmul_eq_mul', Nat.cast_add, Nat.cast_one]
  rw [e]
  exact (hμ _).nat_smul _

/-- Goodness is preserved by the fixed linear maps `∂^A` (line 569). -/
theorem GoodPoly.pd_mem {B : (I → Bit) → (J → Bit) → O → Bit} {d : ℕ}
    {μ : MvPolynomial σ (Free I J O → Bit)} (hμ : μ ∈ GoodPoly B d) (A : Finset σ) :
    pd A μ ∈ GoodPoly B d := by
  induction A using Finset.induction_on with
  | empty => rw [pd_empty]; exact hμ
  | insert i T hi ih => rw [pd_insert i T hi]; exact GoodPoly.dEnd_mem ih i

/-- **Step 2 of `lem:short` in the paper's ring, the algebraic part (lines 620–628).**
Suppose `u ∂^{T'} v` is `d`-good whenever `T' ⊆ T` misses at least `κ` elements of `T`, and
let `𝓕_a` (`a` in a finite set) be families of subsets of `T` with (i) `|c' ∖ c| ≥ κ` for
distinct members of the union, and (ii) the parity conditions. Put
`u_a = ∑_{c ∈ 𝓕_a} ∂^c u`, `v_a = ∑_{c ∈ 𝓕_a} ∂^{T∖c} v` and `μ = u ∂^T v`. Then
`u_a v_{a'} + [a = a'] μ` is `d`-good for all `a, a'`: the hypothesis of Step 1.
(The existence of such families, proved in the paper by a Chernoff bound, and Step 1 itself
are not formalized.) -/
theorem step2_poly (B : (I → Bit) → (J → Bit) → O → Bit) (d κ : ℕ) (T : Finset σ)
    (u v : MvPolynomial σ (Free I J O → Bit))
    (hyp : ∀ T' : Finset σ, T' ⊆ T → κ ≤ (T \ T').card → u * pd T' v ∈ GoodPoly B d)
    {α : Type} [DecidableEq α] (ℱ : α → Finset (Finset σ)) (sub : ∀ a, ∀ c ∈ ℱ a, c ⊆ T)
    (far : ∀ a a', ∀ c ∈ ℱ a, ∀ c' ∈ ℱ a', c ≠ c' → κ ≤ (c' \ c).card)
    (disj : ∀ a a', a ≠ a' → ∀ c ∈ ℱ a, ∀ c' ∈ ℱ a', c ≠ c')
    (odd : ∀ a, Odd (ℱ a).card)
    (even : ∀ a, ∀ A : Finset σ, A.Nonempty → A.card < κ →
      Even ((ℱ a).filter fun c => A ⊆ c).card) (a a' : α) :
    (∑ c ∈ ℱ a, pd c u) * (∑ c' ∈ ℱ a', pd (T \ c') v) +
      (if a = a' then u * pd T v else 0) ∈ GoodPoly B d := by
  have good : ∀ A T' : Finset σ, T' ⊆ T → κ ≤ (T \ T').card →
      (pderivDeriv σ (Free I J O → Bit)).P A
        (u * (pderivDeriv σ (Free I J O → Bit)).P T' v) ∈ GoodPoly B d :=
    fun A T' h1 h2 => GoodPoly.pd_mem (hyp T' h1 h2) A
  by_cases h : a = a'
  · subst h
    rw [if_pos rfl]
    exact step2_same (pderivDeriv σ (Free I J O → Bit)) (GoodPoly B d) T κ u v good (ℱ a)
      (sub a) (far a a) (odd a) (even a)
  · rw [if_neg h, add_zero]
    exact step2_cross (pderivDeriv σ (Free I J O → Bit)) (GoodPoly B d) T κ u v good (ℱ a)
      (ℱ a') (sub a) (sub a') fun c hc c' hc' => far a a' c hc c' hc' (disj a a' h c hc c' hc')

/-- Step 2, the remaining hypothesis of Step 1 (line 628): "each `c'` has size at least `κ`,
so `u₀ v_{a'}` is also `d`-good", for any `u₀` (a `j`-section of `y`) satisfying the
hypothesis of Step 2. -/
theorem step2_poly_zero (B : (I → Bit) → (J → Bit) → O → Bit) (d κ : ℕ) (T : Finset σ)
    (u₀ v : MvPolynomial σ (Free I J O → Bit))
    (hyp : ∀ T' : Finset σ, T' ⊆ T → κ ≤ (T \ T').card → u₀ * pd T' v ∈ GoodPoly B d)
    (ℱ : Finset (Finset σ)) (sub : ∀ c ∈ ℱ, c ⊆ T) (big : ∀ c ∈ ℱ, κ ≤ c.card) :
    u₀ * (∑ c' ∈ ℱ, pd (T \ c') v) ∈ GoodPoly B d := by
  rw [mul_sum]
  exact (GoodPoly B d).sum_mem fun c hc => hyp _ sdiff_subset
    (by rw [Finset.sdiff_sdiff_eq_self (sub c hc)]; exact big c hc)

/-- Step 3 (line 637): "hence by (eq:leib) all `∂^{T'}u · ∂^T v'`" are good, once all
`u ∂^T v'` are. -/
theorem step3_derivs (B : (I → Bit) → (J → Bit) → O → Bit) (d : ℕ)
    (u v : MvPolynomial σ (Free I J O → Bit))
    (hyp : ∀ T : Finset σ, u * pd T v ∈ GoodPoly B d) (T' T : Finset σ) :
    pd T' u * pd T v ∈ GoodPoly B d := by
  rw [leibniz_poly]
  refine (GoodPoly B d).sum_mem fun A _ => GoodPoly.pd_mem ?_ A
  by_cases dis : Disjoint (T' \ A) T
  · rw [← Module.End.mul_apply, ← pd_union dis]
    exact hyp _
  · rw [pd_sq dis, mul_zero]
    exact (GoodPoly B d).zero_mem

end GoodPoly

section Step3Count

/-- **The counting skeleton of Step 3 (lines 634–637).** Let `Pr h d` say "all `u ∂^T v'`
with `|T| ≤ h` are `d`-good". If one application of Step 2 gives
`Pr h d → Pr (h + ⌊h/64⌋) (2Nd+1)` for `h ≥ h₀ ≥ 64`, then after `128 r` applications,
`r = ⌈log q⌉`, we get `Pr q d'` with `d' + 1 ≤ (2N)^{128 r} (d + 1)`. -/
theorem step3_iterate (Pr : ℕ → ℕ → Prop) (N h₀ : ℕ) (hN : 1 ≤ N) (h64 : 64 ≤ h₀)
    (step : ∀ h d, h₀ ≤ h → Pr h d → Pr (grow h) (2 * N * d + 1))
    (shrink : ∀ h h' d, h' ≤ h → Pr h d → Pr h' d)
    (d : ℕ) (start : Pr h₀ d) (q r : ℕ) (hq : q ≤ 2 ^ r) :
    ∃ d', Pr q d' ∧ d' + 1 ≤ (2 * N) ^ (128 * r) * (d + 1) := by
  have iter : ∀ t, h₀ ≤ grow^[t] h₀ ∧ Pr (grow^[t] h₀) ((fun d => 2 * N * d + 1)^[t] d) := by
    intro t
    induction t with
    | zero => exact ⟨le_rfl, start⟩
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ⟨ih.1.trans (Nat.le_add_right _ _), step _ _ ih.1 ih.2⟩
  exact ⟨_, shrink _ _ _ (grow_reach h64 hq) (iter (128 * r)).2, dstep_iter N hN d (128 * r)⟩

end Step3Count

/-! ## Lemma `lem:short`, Step 2: the Chernoff bound as a counting statement (lines 609–612) -/

section Chernoff

/-- The arithmetic of the tail bound: `(7/8)^n ≤ 2^{-8κ}` for `n ≥ 64κ`. -/
theorem chernoff_arith (κ n : ℕ) (h : 64 * κ ≤ n) : 2 ^ (8 * κ) * 7 ^ n ≤ 8 ^ n := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  have h1 : 2 ^ (8 * κ) * 7 ^ (64 * κ) ≤ 8 ^ (64 * κ) := by
    rw [pow_mul, pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (by norm_num) _
  calc 2 ^ (8 * κ) * 7 ^ (64 * κ + r) = 2 ^ (8 * κ) * 7 ^ (64 * κ) * 7 ^ r := by
        rw [pow_add]; ring
    _ ≤ 8 ^ (64 * κ) * 8 ^ r := Nat.mul_le_mul h1 (Nat.pow_le_pow_left (by norm_num) _)
    _ = 8 ^ (64 * κ + r) := by rw [pow_add]

/-- **The Chernoff bound of Step 2 as a count.** A pair `(v, v')` of uniform independent
strings in `F^T` (the distribution of `(Λ_a χ, Λ_{a'} χ')` for `(a,χ) ≠ (a',χ')`) is a map
`T → F × F`. If `|T| ≥ 64κ`, the fraction of pairs for which `supp v' ∖ supp v` has at most
`4κ` elements is at most `2^{-4κ}`: "it has at most `4κ ≤ |T|/16` elements with probability
at most `2^{-4κ}`". -/
theorem chernoff_pairs (τ : Type) [Fintype τ] [DecidableEq τ] (κ : ℕ)
    (h : 64 * κ ≤ Fintype.card τ) :
    2 ^ (4 * κ) * ((univ : Finset (τ → Bit × Bit)).filter fun p =>
      (univ.filter fun t => (p t).1 = 0 ∧ (p t).2 = 1).card ≤ 4 * κ).card ≤
      4 ^ Fintype.card τ := by
  obtain ⟨n, hn⟩ : ∃ n, n = Fintype.card τ := ⟨_, rfl⟩
  rw [← hn] at h ⊢
  have total : ∑ p : τ → Bit × Bit,
      ∏ t : τ, (if (p t).1 = 0 ∧ (p t).2 = 1 then 1 else 2 : ℕ) = 7 ^ n := by
    have := prod_univ_sum (fun _ : τ => (univ : Finset (Bit × Bit)))
      (fun _ b => (if b.1 = 0 ∧ b.2 = 1 then 1 else 2 : ℕ))
    rw [Fintype.piFinset_univ] at this
    rw [← this]
    have seven : ∑ b : Bit × Bit, (if b.1 = 0 ∧ b.2 = 1 then 1 else 2 : ℕ) = 7 := by decide
    simp [seven, hn]
  have b : 2 ^ (n - 4 * κ) * ((univ : Finset (τ → Bit × Bit)).filter fun p =>
      (univ.filter fun t => (p t).1 = 0 ∧ (p t).2 = 1).card ≤ 4 * κ).card ≤ 7 ^ n := by
    rw [← total, mul_comm, ← smul_eq_mul, ← sum_const]
    refine (sum_le_sum fun p hp => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _)
    have hp' := (mem_filter.mp hp).2
    rw [prod_ite, prod_const_one, one_mul, prod_const]
    apply Nat.pow_le_pow_right (by norm_num)
    have := card_filter_add_card_filter_not (s := (univ : Finset τ))
      (fun t => (p t).1 = 0 ∧ (p t).2 = 1)
    rw [card_univ, ← hn] at this
    omega
  have a := chernoff_arith κ n h
  have pos : 0 < 2 ^ (n - 4 * κ) * 2 ^ (4 * κ) := by positivity
  refine Nat.le_of_mul_le_mul_left ?_ pos
  have e8 : (8 : ℕ) ^ n = 2 ^ (n - 4 * κ) * 2 ^ (4 * κ) * 4 ^ n := by
    rw [← pow_add, show n - 4 * κ + 4 * κ = n by omega, ← mul_pow]
    norm_num
  have e2 : (2 : ℕ) ^ (8 * κ) = 2 ^ (4 * κ) * 2 ^ (4 * κ) := by
    rw [← pow_add]; congr 1; omega
  calc 2 ^ (n - 4 * κ) * 2 ^ (4 * κ) * (2 ^ (4 * κ) * _)
      = 2 ^ (8 * κ) * (2 ^ (n - 4 * κ) * _) := by rw [e2]; ring
    _ ≤ 2 ^ (8 * κ) * 7 ^ n := Nat.mul_le_mul_left _ b
    _ ≤ 8 ^ n := a
    _ = _ := e8

end Chernoff

/-! ## The same remarks for exposing maps (line 525; used for the padding in `lem:short`) -/

section PaddingExposing
variable {I O : Type}

/-- The substitution principle applied to an exposing map. -/
theorem Exposing.subst {B : (I → Bit) → (J → Bit) → O → Bit} {γ : ℕ}
    (h : Exposing B γ) (x : Ω → I → Bit) (y : Ω → J → Bit) (w : Ω → O → Bit)
    (i : I) (S : Finset J) (hS : S.card = γ) :
    (fun ω => x ω i) * mono y S ∈ Det (fun ω => (y ω, w ω + B (x ω) (y ω))) ⊔
      Poly (Det fun ω => (x ω, w ω)) y (γ - 1) := by
  obtain ⟨v, hv, r, hr, e⟩ := Submodule.mem_sup.mp (h i S hS)
  let π : Ω → Free I J O := fun ω => (x ω, y ω, w ω)
  have e' : (fun ω => x ω i) * mono y S = v ∘ π + r ∘ π := by
    funext ω
    exact (congrFun e (π ω)).symm
  have hv' : v ∘ π ∈ Det (fun ω => (y ω, w ω + B (x ω) (y ω))) := Det.comp π hv
  have hc : ∀ c ∈ Det (fun ω : Free I J O => (fX ω, fW ω)), c ∘ π ∈ Det fun ω => (x ω, w ω) :=
    fun c hc => Det.comp π hc
  have hr0 := Poly.comp π hc hr
  have hr' : r ∘ π ∈ Poly (Det fun ω => (x ω, w ω)) y (γ - 1) := hr0
  rw [e']
  exact Submodule.add_mem_sup hv' hr'

/-- Appending outputs to a `γ`-exposing map keeps it `γ`-exposing (line 525). -/
theorem Exposing.append {O2 : Type} {B : (I → Bit) → (J → Bit) → O → Bit} {γ : ℕ}
    (h : Exposing B γ) (B2 : (I → Bit) → (J → Bit) → O2 → Bit) :
    Exposing (fun x y => (Sum.elim (B x y) (B2 x y) : O ⊕ O2 → Bit)) γ := by
  intro i S hS
  let x' : Free I J (O ⊕ O2) → I → Bit := fun ω => ω.1
  let y' : Free I J (O ⊕ O2) → J → Bit := fun ω => ω.2.1
  let w' : Free I J (O ⊕ O2) → O → Bit := fun ω o => ω.2.2 (Sum.inl o)
  obtain ⟨v, hv, r, hr, e⟩ := Submodule.mem_sup.mp (h.subst x' y' w' i S hS)
  have hv' : v ∈ Det (fun ω : Free I J (O ⊕ O2) =>
      (ω.2.1, ω.2.2 + Sum.elim (B ω.1 ω.2.1) (B2 ω.1 ω.2.1))) := by
    obtain ⟨f, hf⟩ := hv
    exact ⟨fun q => f (q.1, fun o => q.2 (Sum.inl o)), fun ω => hf ω⟩
  have hC : ∀ φ ∈ Det (fun ω => (x' ω, w' ω)),
      φ ∈ Det (fun ω : Free I J (O ⊕ O2) => (ω.1, ω.2.2)) := by
    rintro φ ⟨f, hf⟩
    exact ⟨fun q => f (q.1, fun o => q.2 (Sum.inl o)), fun ω => hf ω⟩
  have hr' : r ∈ Poly (Det (fun ω : Free I J (O ⊕ O2) => (ω.1, ω.2.2))) y' (γ - 1) :=
    Submodule.span_mono (by
      rintro p ⟨φ, hφ, S', hS', rfl⟩
      exact ⟨φ, hC φ hφ, S', hS', rfl⟩) hr
  have := Submodule.add_mem_sup hv' hr'
  rw [e] at this
  exact this

/-- Restricting the inputs of a `γ`-exposing map to subsets of `I` and `J` keeps it
`γ`-exposing (line 525). This is the padding step of `lem:short` (line 536). -/
theorem Exposing.restrict {I₀ J₀ : Type} {B : (I → Bit) → (J → Bit) → O → Bit} {γ : ℕ}
    (h : Exposing B γ) (eI : I₀ ↪ I) (eJ : J₀ ↪ J) :
    Exposing (fun (x : I₀ → Bit) (y : J₀ → Bit) =>
      B (Function.extend eI x 0) (Function.extend eJ y 0)) γ := by
  classical
  intro i S hS
  let x' : Free I₀ J₀ O → I → Bit := fun ω => Function.extend eI ω.1 0
  let y' : Free I₀ J₀ O → J → Bit := fun ω => Function.extend eJ ω.2.1 0
  let w' : Free I₀ J₀ O → O → Bit := fun ω => ω.2.2
  obtain ⟨v, hv, r, hr, e⟩ := Submodule.mem_sup.mp
    (h.subst x' y' w' (eI i) (S.map eJ) (by rw [card_map]; exact hS))
  have eT : (fun ω => x' ω (eI i)) = fun ω : Free I₀ J₀ O => ω.1 i := by
    funext ω
    exact eI.injective.extend_apply _ _ _
  have eS : mono y' (S.map eJ) = mono (fY (I := I₀) (O := O)) S := by
    funext ω
    show ∏ j ∈ S.map eJ, Function.extend eJ ω.2.1 0 j = ∏ j ∈ S, ω.2.1 j
    rw [prod_map]
    exact prod_congr rfl fun i _ => eJ.injective.extend_apply _ _ _
  rw [eT, eS] at e
  have hv' : v ∈ Det (fun ω : Free I₀ J₀ O =>
      (ω.2.1, ω.2.2 + B (Function.extend eI ω.1 0) (Function.extend eJ ω.2.1 0))) := by
    obtain ⟨f, hf⟩ := hv
    exact ⟨fun q => f (Function.extend eJ q.1 0, q.2), fun ω => hf ω⟩
  have hC : ∀ φ ∈ Det (fun ω => (x' ω, w' ω)),
      φ ∈ Det (fun ω : Free I₀ J₀ O => (ω.1, ω.2.2)) := by
    rintro φ ⟨f, hf⟩
    exact ⟨fun q => f (Function.extend eI q.1 0, q.2), fun ω => hf ω⟩
  have hr' : r ∈ Poly (Det (fun ω : Free I₀ J₀ O => (ω.1, ω.2.2)))
      (fY (I := I₀) (J := J₀) (O := O)) (γ - 1) := by
    refine (Submodule.span_le.mpr ?_) hr
    rintro p ⟨φ, hφ, S', hS', rfl⟩
    by_cases all : ∀ j ∈ S', ∃ j₀, eJ j₀ = j
    · have eq : mono y' S' = mono (fY (I := I₀) (O := O)) (S'.preimage eJ eJ.injective.injOn) := by
        funext ω
        show ∏ j ∈ S', Function.extend eJ ω.2.1 0 j =
          ∏ j ∈ S'.preimage eJ eJ.injective.injOn, ω.2.1 j
        rw [← prod_preimage eJ S' eJ.injective.injOn (fun j => Function.extend eJ ω.2.1 0 j)
          (fun j hj hn => absurd (all j hj) hn)]
        exact prod_congr rfl fun i _ => eJ.injective.extend_apply _ _ _
      have cardle : (S'.preimage eJ eJ.injective.injOn).card ≤ S'.card := by
        rw [← card_map eJ]
        refine card_le_card fun j hj => ?_
        obtain ⟨j₀, h0, rfl⟩ := mem_map.mp hj
        exact mem_preimage.mp h0
      show φ * mono y' S' ∈ _
      rw [eq]
      exact Poly.gen (hC φ hφ) (cardle.trans hS')
    · push Not at all
      obtain ⟨j, hj, hn⟩ := all
      have z : mono y' S' = 0 := by
        funext ω
        exact prod_eq_zero hj (Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hn a ha)
      show φ * mono y' S' ∈ _
      rw [z, mul_zero]
      exact Submodule.zero_mem _
  have := Submodule.add_mem_sup hv' hr'
  rw [e] at this
  exact this

end PaddingExposing

end Referee4
end NC1

#print axioms NC1.Referee4.Exposing.reducing
#print axioms NC1.Referee4.code_exists
#print axioms NC1.Referee4.divide
#print axioms NC1.Referee4.divide_products
#print axioms NC1.Referee4.referee_of_short
#print axioms NC1.Referee4.Reducing.restrict
#print axioms NC1.Referee4.Exposing.restrict
#print axioms NC1.Referee4.Reducing.append
#print axioms NC1.Referee4.substitution
#print axioms NC1.Referee4.leibniz_poly
#print axioms NC1.Referee4.step2_poly
#print axioms NC1.Referee4.family_parity
#print axioms NC1.Referee4.chernoff_pairs
#print axioms NC1.Referee4.step3_iterate
#print axioms NC1.Referee4.exposing_of_good
