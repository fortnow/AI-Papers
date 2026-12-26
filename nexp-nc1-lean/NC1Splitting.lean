import NC1Elementary
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Section 5 of `NC1-elementary.tex`: splitting many lists at once

This file formalizes Section 5 (lines 743-857 of the paper): the Setting, the
interpolation vectors, the interpolation step, the reduction of the number of
misses, the degree bounds, the rounds, the finishing step, and Lemma 5.1
(Simultaneous splitting) itself. Lemma 4.5 (Referee identity) is **not** proved
here: it enters only as the hypothesis `RefereeLemma` (asymptotic form) or as
the field `refs` of `MergeCtx` (explicit form).

## The model

* Atoms are the elements of a finite type `V`, players the elements of `P`;
  `miss a : Finset P` is the set of players that miss the atom `a`.
* A monomial is a `Finset V` (a set of atoms). `missM miss μ` is the set of
  players that miss a monomial `μ`: those that miss one of its atoms.
* A polynomial is a function `Poly V F = Finset V → F`, the coefficient of each
  monomial ("formal `𝔽`-combinations of monomials"); a monomial *occurs* in `Z`
  if `Z μ ≠ 0`. `DegLE d Z`: every monomial of `Z` has at most `d` atoms.
  `Sees miss p Z`: the player `p` misses no monomial of `Z`.
  `SeenBy miss E r Z`: every monomial of `Z` is missed by at most `r` members of
  the team `E`. A list is a family `ι → Poly V F`; its length is `|ι|`.
* Products of polynomials are union convolutions (`NC1.Convolution.conv`), and
  `bil β x y` applies a bilinear map with coefficient array `β` to two lists.
* `Setting Ω X V P F` adds the semantics: `view p : Ω → X` is what the player
  `p` sees (the map `α_p`), `val a : Ω → F` is the function of the atom `a`, and
  `val a` depends only on `view p` when `p ∉ miss a`. `eval val Z` is the
  function of a polynomial.
* `DL S` is `𝒟(S)`, the functions on `Ω` determined by the values of the
  functions in `S`; `DP view p S` is `𝒟(p,S) = 𝒟(α_p, S)`. Both are submodules
  of `Ω → F`; the sum of spaces is `⊔`/`⨆`. The paper writes
  `𝒟(p,Ψ) = 𝒟(p)𝒟(Ψ)`, a product of spaces; `DP_eq_span` proves that on a
  finite `Ω` this product is `DP view p Ψ`, so the two descriptions agree.
* The paper has `𝔽 = 𝔽₂`. The combinatorial statements are proved over any
  field of characteristic two (with idempotent atoms where products are
  evaluated); the final statements are over `ZMod 2`.
* `Δ` is a natural number here, so `⌈D_j Δ⌉ = D_j Δ`.

## Main results

* `vectors_exist`, `paper_length`: the interpolation vectors.
* `interpolate`, `interpolation_paragraph`: `Z_a = Z_a^• + Z_a^∘`.
* `new_list_seen`, `step_degrees`, `step_inclusion`, `one_step`: one step of
  "Reducing the number of misses".
* `level`: the induction on the miss count; `round`, `rounds`: the `h_*` rounds;
  `Dseq`, `round_degree`: the degree bounds `D_j`.
* `publish`, `finishing`: the last paragraph.
* `splitting_explicit`, `splitting_explicit_F2`, `splitting_threshold`:
  Lemma 5.1 with explicit parameters and thresholds.
* `SimultaneousSplitting` (the statement of Lemma 5.1) and
  `simultaneous_splitting : RefereeLemma → SimultaneousSplitting`.
* `refereeIdentity_unit`: a sanity check that `RefereeIdentity` is satisfiable
  in a small nontrivial case.
-/

noncomputable section
namespace NC1
namespace Splitting
open Finset

/-! ## The setting -/

variable {V P F : Type}

/-- A polynomial: a formal `F`-combination of monomials, where a monomial is a
set of atoms. `Z μ` is the coefficient of the monomial `μ`. -/
abbrev Poly (V F : Type) := Finset V → F

/-- The players that miss a monomial. -/
def missM [DecidableEq P] (miss : V → Finset P) (μ : Finset V) : Finset P := μ.biUnion miss

/-- The player `p` sees every monomial that occurs in `Z`. -/
def Sees [DecidableEq P] [Zero F] (miss : V → Finset P) (p : P) (Z : Poly V F) : Prop :=
  ∀ μ, Z μ ≠ 0 → p ∉ missM miss μ

/-- Each monomial of `Z` is missed by at most `r` members of `E`. -/
def SeenBy [DecidableEq P] [Zero F] (miss : V → Finset P) (E : Finset P) (r : ℕ) (Z : Poly V F) : Prop :=
  ∀ μ, Z μ ≠ 0 → (missM miss μ ∩ E).card ≤ r

/-- The polynomial `Z` has degree at most `d`. -/
def DegLE [Zero F] (d : ℕ) (Z : Poly V F) : Prop := ∀ μ, Z μ ≠ 0 → μ.card ≤ d

theorem card_missM_le [DecidableEq P] (miss : V → Finset P) (Δ : ℕ) (hΔ : ∀ a, (miss a).card ≤ Δ)
    (μ : Finset V) : (missM miss μ).card ≤ μ.card * Δ := by
  calc (missM miss μ).card ≤ ∑ a ∈ μ, (miss a).card := card_biUnion_le
    _ ≤ ∑ _a ∈ μ, Δ := sum_le_sum fun a _ => hΔ a
    _ = μ.card * Δ := by simp

theorem missM_union [DecidableEq V] [DecidableEq P] (miss : V → Finset P) (μ ν : Finset V) :
    missM miss (μ ∪ ν) = missM miss μ ∪ missM miss ν := union_biUnion

theorem seenBy_zero_iff [DecidableEq P] [Field F] (miss : V → Finset P) (E : Finset P) (Z : Poly V F) :
    SeenBy miss E 0 Z ↔ ∀ p ∈ E, Sees miss p Z := by
  constructor
  · intro h p hp μ hμ hm
    have := h μ hμ
    rw [Nat.le_zero, card_eq_zero] at this
    have hin : p ∈ missM miss μ ∩ E := mem_inter.mpr ⟨hm, hp⟩
    rw [this] at hin
    exact absurd hin (notMem_empty p)
  · intro h μ hμ
    rw [Nat.le_zero, card_eq_zero, eq_empty_iff_forall_notMem]
    intro p hp
    exact h p (mem_inter.mp hp).2 μ hμ (mem_inter.mp hp).1

theorem SeenBy.mono [DecidableEq P] [Field F] {miss : V → Finset P} {E E' : Finset P} {r r' : ℕ} {Z : Poly V F}
    (h : SeenBy miss E r Z) (hE : E' ⊆ E) (hr : r ≤ r') : SeenBy miss E' r' Z :=
  fun μ hμ => (card_le_card (inter_subset_inter_left hE)).trans ((h μ hμ).trans hr)

theorem SeenBy.add [DecidableEq P] [Field F] {miss : V → Finset P} {E : Finset P} {r : ℕ} {Z Z' : Poly V F}
    (h : SeenBy miss E r Z) (h' : SeenBy miss E r Z') : SeenBy miss E r (Z + Z') := by
  intro μ hμ
  by_cases h0 : Z μ = 0
  · exact h' μ (by simpa [h0] using hμ)
  · exact h μ h0

theorem SeenBy.sum [DecidableEq P] [Field F] {miss : V → Finset P} {E : Finset P} {r : ℕ} {ι : Type} (s : Finset ι)
    (Z : ι → Poly V F) (h : ∀ i ∈ s, SeenBy miss E r (Z i)) : SeenBy miss E r (∑ i ∈ s, Z i) := by
  intro μ hμ
  rw [Finset.sum_apply] at hμ
  obtain ⟨i, hi, hne⟩ := exists_ne_zero_of_sum_ne_zero hμ
  exact h i hi μ hne

theorem SeenBy.smul [DecidableEq P] [Field F] {miss : V → Finset P} {E : Finset P} {r : ℕ} {Z : Poly V F} (c : F)
    (h : SeenBy miss E r Z) : SeenBy miss E r (c • Z) := by
  intro μ hμ
  exact h μ (fun h0 => hμ (by simp [h0]))

theorem DegLE.add [Field F] {d : ℕ} {Z Z' : Poly V F} (h : DegLE d Z) (h' : DegLE d Z') :
    DegLE d (Z + Z') := by
  intro μ hμ
  by_cases h0 : Z μ = 0
  · exact h' μ (by simpa [h0] using hμ)
  · exact h μ h0

theorem DegLE.sum [Field F] {d : ℕ} {ι : Type} (s : Finset ι) (Z : ι → Poly V F)
    (h : ∀ i ∈ s, DegLE d (Z i)) : DegLE d (∑ i ∈ s, Z i) := by
  intro μ hμ
  rw [Finset.sum_apply] at hμ
  obtain ⟨i, hi, hne⟩ := exists_ne_zero_of_sum_ne_zero hμ
  exact h i hi μ hne

theorem DegLE.smul [Field F] {d : ℕ} {Z : Poly V F} (c : F) (h : DegLE d Z) : DegLE d (c • Z) := by
  intro μ hμ
  exact h μ (fun h0 => hμ (by simp [h0]))

theorem DegLE.mono [Field F] {d d' : ℕ} {Z : Poly V F} (h : DegLE d Z) (hd : d ≤ d') : DegLE d' Z :=
  fun μ hμ => (h μ hμ).trans hd

/-- A polynomial of degree at most `d` is missed by at most `d * Δ` players. -/
theorem DegLE.seenBy [DecidableEq P] [Field F] {miss : V → Finset P} {Δ d : ℕ} (hΔ : ∀ a, (miss a).card ≤ Δ)
    {Z : Poly V F} (h : DegLE d Z) (E : Finset P) : SeenBy miss E (d * Δ) Z := by
  intro μ hμ
  calc (missM miss μ ∩ E).card ≤ (missM miss μ).card := card_le_card inter_subset_left
    _ ≤ μ.card * Δ := card_missM_le miss Δ hΔ μ
    _ ≤ d * Δ := Nat.mul_le_mul_right _ (h μ hμ)

/-! ## Interpolation -/

/-- Disjoint teams: a set `S` of players meets at most `|S|` teams. -/
theorem teams_meeting [DecidableEq P] {A : Type} (T : A → Finset P)
    (disj : ∀ a a', a ≠ a' → Disjoint (T a) (T a')) (S : Finset P) (B : Finset A)
    (hB : ∀ a ∈ B, ¬Disjoint (T a) S) : B.card ≤ S.card := by
  have h : ∀ a ∈ B, ∃ p, p ∈ T a ∧ p ∈ S := fun a ha => not_disjoint_iff.mp (hB a ha)
  choose f hfT hfS using h
  rw [← card_attach]
  apply card_le_card_of_injOn (fun a : B => f a a.2) (fun a _ => hfS a a.2)
  intro a _ a' _ e
  by_contra ne
  have ne' : (a : A) ≠ a' := fun h => ne (Subtype.ext h)
  have e' : f a a.2 = f a' a'.2 := e
  exact disjoint_left.mp (disj a a' ne') (hfT a a.2) (e' ▸ hfT a' a'.2)

/-- **Interpolation** (proof of Lemma 5.1), for given vectors. The teams `T a`
are pairwise disjoint, any `M` of the vectors `v a` are independent, and every
monomial of every `Z a` is missed by at most `M` players. Then there is a
common list `W` of `L` polynomials, using only monomials of the `Z a`
(first conclusion), such that with `Z_a^∘ = ∑_j v_a(j) W_j` every member of
`T a` sees every monomial of `Z_a^• = Z_a + Z_a^∘`. -/
theorem interpolate [DecidableEq P] [Field F] [CharP F 2] {A : Type} [Fintype A] {L : ℕ}
    (miss : V → Finset P) (T : A → Finset P)
    (disj : ∀ a a', a ≠ a' → Disjoint (T a) (T a'))
    (M : ℕ) (v : A → Fin L → F)
    (ind : ∀ B : Finset A, B.card ≤ M → LinearIndependent F (fun a : B => v a))
    (Z : A → Poly V F)
    (few : ∀ a μ, Z a μ ≠ 0 → (missM miss μ).card ≤ M) :
    ∃ W : Fin L → Poly V F,
      (∀ j μ, W j μ ≠ 0 → ∃ a, Z a μ ≠ 0) ∧
      ∀ a, SeenBy miss (T a) 0 (Z a + ∑ j, v a j • W j) := by
  classical
  have key : ∀ μ, ∃ w : Fin L → F, ((¬∃ a, Z a μ ≠ 0) → w = 0) ∧
      ∀ a, ¬Disjoint (T a) (missM miss μ) → Z a μ + ∑ j, v a j * w j = 0 := by
    intro μ
    by_cases h : ∃ a, Z a μ ≠ 0
    · obtain ⟨a0, h0⟩ := h
      have hB : (univ.filter fun a => ¬Disjoint (T a) (missM miss μ)).card ≤ M :=
        (teams_meeting T disj _ _ (fun a ha => (mem_filter.mp ha).2)).trans (few a0 μ h0)
      obtain ⟨w, hw⟩ := Interpolation.cancel v M ind _ hB (fun a => Z a μ)
      exact ⟨w, fun h' => (h' ⟨a0, h0⟩).elim,
        fun a ha => hw a (mem_filter.mpr ⟨mem_univ _, ha⟩)⟩
    · refine ⟨0, fun _ => rfl, fun a _ => ?_⟩
      have : Z a μ = 0 := by
        by_contra h'
        exact h ⟨a, h'⟩
      simp [this]
  choose w hw0 hw using key
  refine ⟨fun j μ => w μ j, ?_, ?_⟩
  · intro j μ hne
    by_contra h
    exact hne (by show w μ j = 0; rw [hw0 μ h]; rfl)
  · intro a
    rw [seenBy_zero_iff]
    intro p hp μ hne hmiss
    apply hne
    have nd : ¬Disjoint (T a) (missM miss μ) := not_disjoint_iff.mpr ⟨p, hp, hmiss⟩
    have := hw μ a nd
    simpa [Finset.sum_apply] using this

/-! ## Interpolation vectors -/

/-- The subsets of `{0,…,b-1}` with at most `k` elements. -/
def smallSubsets (b k : ℕ) : Finset (Finset ℕ) :=
  (range (k + 1)).biUnion fun i => powersetCard i (range b)

theorem mem_smallSubsets {b k : ℕ} {S : Finset ℕ} :
    S ∈ smallSubsets b k ↔ S ⊆ range b ∧ S.card ≤ k := by
  simp only [smallSubsets, mem_biUnion, mem_range, mem_powersetCard]
  constructor
  · rintro ⟨a, ha, hs, rfl⟩
    exact ⟨hs, by omega⟩
  · rintro ⟨hs, hk⟩
    exact ⟨S.card, by omega, hs, rfl⟩

/-- The count used in the union bound of the paper: there are at most
`(b+1)^k` subsets of size at most `k` of a set of `b` elements. -/
theorem card_smallSubsets_le (b k : ℕ) : (smallSubsets b k).card ≤ (b + 1) ^ k := by
  calc (smallSubsets b k).card
      ≤ ∑ i ∈ range (k + 1), (powersetCard i (range b)).card := card_biUnion_le
    _ = ∑ i ∈ range (k + 1), b.choose i := by simp
    _ ≤ ∑ i ∈ range (k + 1), b ^ i * 1 ^ (k - i) * k.choose i := by
        apply sum_le_sum
        intro i hi
        have h1 : 1 ≤ k.choose i := Nat.choose_pos (by have := mem_range.mp hi; omega)
        have h2 : b.choose i ≤ b ^ i := Nat.choose_le_pow b i
        calc b.choose i ≤ b ^ i * 1 := by omega
          _ ≤ b ^ i * 1 ^ (k - i) * k.choose i := by
            rw [one_pow, mul_one]; exact Nat.le_mul_of_pos_right _ h1
    _ = (b + 1) ^ k := (add_pow b 1 k).symm

/-- Greedy choice of vectors. In a finite abelian group with more than
`b^(M-1)` elements there are `b` elements such that no nonempty set of at most
`M` of them sums to zero. -/
theorem exists_sumfree {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (M : ℕ) :
    ∀ b : ℕ, b ^ (M - 1) < Fintype.card G →
    ∃ v : ℕ → G, ∀ S : Finset ℕ, S ⊆ range b → S.Nonempty → S.card ≤ M →
      ∑ a ∈ S, v a ≠ 0 := by
  intro b
  induction b with
  | zero =>
    intro _
    refine ⟨fun _ => 0, fun S hS hne _ => ?_⟩
    obtain ⟨a, ha⟩ := hne
    simpa using hS ha
  | succ b ih =>
    intro big
    have big' : b ^ (M - 1) < Fintype.card G :=
      lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.le_succ b) _) big
    obtain ⟨v, hv⟩ := ih big'
    let bad : Finset G := (smallSubsets b (M - 1)).image fun S => -∑ a ∈ S, v a
    have hbad : bad.card < (univ : Finset G).card := by
      calc bad.card ≤ (smallSubsets b (M - 1)).card := card_image_le
        _ ≤ (b + 1) ^ (M - 1) := card_smallSubsets_le b (M - 1)
        _ < (univ : Finset G).card := by rw [card_univ]; exact big
    obtain ⟨u, -, hu⟩ := exists_mem_notMem_of_card_lt_card hbad
    refine ⟨Function.update v b u, fun S hS hne hc => ?_⟩
    by_cases hb : b ∈ S
    · intro h0
      apply hu
      rw [← add_sum_erase S _ hb, Function.update_self] at h0
      have e : ∑ a ∈ S.erase b, Function.update v b u a = ∑ a ∈ S.erase b, v a := by
        apply sum_congr rfl
        intro a ha
        rw [Function.update_of_ne (ne_of_mem_erase ha)]
      rw [e] at h0
      refine mem_image.mpr ⟨S.erase b, mem_smallSubsets.mpr ⟨?_, ?_⟩, ?_⟩
      · intro a ha
        have h1 := hS (mem_of_mem_erase ha)
        have h2 := ne_of_mem_erase ha
        rw [mem_range] at h1 ⊢
        omega
      · rw [card_erase_of_mem hb]; omega
      · exact (eq_neg_of_add_eq_zero_left h0).symm
    · have e : ∑ a ∈ S, Function.update v b u a = ∑ a ∈ S, v a := by
        apply sum_congr rfl
        intro a ha
        rw [Function.update_of_ne (by rintro rfl; exact hb ha)]
      rw [e]
      refine hv S ?_ hne hc
      intro a ha
      have h1 := hS ha
      have h2 : a ≠ b := by rintro rfl; exact hb ha
      rw [mem_range] at h1 ⊢
      omega

/-- Over `𝔽₂`, a family in which no nonempty set of at most `M` vectors sums to
zero has every subfamily of at most `M` vectors linearly independent. -/
theorem independent_of_sumfree {A n : Type} [DecidableEq A] (v : A → n → ZMod 2) (M : ℕ)
    (h : ∀ S : Finset A, S.Nonempty → S.card ≤ M → ∑ a ∈ S, v a ≠ 0)
    (B : Finset A) (hB : B.card ≤ M) : LinearIndependent (ZMod 2) (fun a : B => v a) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  by_contra hi
  let S' : Finset B := univ.filter fun i => g i ≠ 0
  have two : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  have e : ∑ i : B, g i • v i = ∑ a ∈ S'.map (Function.Embedding.subtype _), v a := by
    rw [sum_map, sum_filter]
    apply sum_congr rfl
    intro j _
    by_cases hj : g j = 0
    · simp [hj]
    · simp [two _ hj]
  refine h (S'.map (Function.Embedding.subtype _)) ?_ ?_ (e ▸ hg)
  · exact ⟨i, mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩⟩
  · rw [card_map]
    calc S'.card ≤ (univ : Finset B).card := card_le_card (filter_subset _ _)
      _ = B.card := by simp
      _ ≤ M := hB

/-- **Existence of the interpolation vectors** (paragraph "Interpolation" of
the proof of Lemma 5.1). If `(b+1)^M < 2^L`, there are `b` vectors of length
`L` over `𝔽₂` such that any at most `M` of them are linearly independent.

The paper takes random vectors and a union bound over the at most `(b+1)^M`
nonempty subsets of size at most `M`; here the same count
(`card_smallSubsets_le`) is used in a greedy choice, which needs only
`b^(M-1) < 2^L`. -/
theorem vectors_exist (b M L : ℕ) (hL : (b + 1) ^ M < 2 ^ L) :
    ∃ v : Fin b → Fin L → ZMod 2, ∀ B : Finset (Fin b), B.card ≤ M →
      LinearIndependent (ZMod 2) (fun a : B => v a) := by
  have big : b ^ (M - 1) < Fintype.card (Fin L → ZMod 2) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    calc b ^ (M - 1) ≤ (b + 1) ^ (M - 1) := Nat.pow_le_pow_left (Nat.le_succ b) _
      _ ≤ (b + 1) ^ M := Nat.pow_le_pow_right (Nat.succ_pos b) (Nat.sub_le M 1)
      _ < 2 ^ L := hL
  obtain ⟨v, hv⟩ := exists_sumfree (G := Fin L → ZMod 2) M b big
  refine ⟨fun a => v a, fun B hB => ?_⟩
  apply independent_of_sumfree (fun a : Fin b => v a) M ?_ B hB
  intro S hne hc
  have h1 := hv (S.map Fin.valEmbedding) ?_ (hne.map) (by rw [card_map]; exact hc)
  · rw [sum_map] at h1
    exact h1
  · intro a ha
    obtain ⟨x, -, rfl⟩ := mem_map.mp ha
    exact mem_range.mpr x.isLt

/-- The length claimed in the paper, `1 + ⌈M log₂(b+1)⌉`, satisfies the
hypothesis of `vectors_exist`. -/
theorem paper_length (b M : ℕ) :
    (b + 1) ^ M < 2 ^ (1 + ⌈(M : ℝ) * Real.logb 2 ((b : ℝ) + 1)⌉₊) := by
  have hb : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  have key : (((b + 1) ^ M : ℕ) : ℝ) < ((2 ^ (1 + ⌈(M : ℝ) * Real.logb 2 ((b : ℝ) + 1)⌉₊) : ℕ) : ℝ) := by
    push_cast
    have e : ((b : ℝ) + 1) ^ M = (2 : ℝ) ^ ((M : ℝ) * Real.logb 2 ((b : ℝ) + 1)) := by
      rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hb,
        Real.rpow_natCast]
    rw [e, ← Real.rpow_natCast 2 (1 + _)]
    apply (Real.rpow_lt_rpow_left_iff (by norm_num)).mpr
    push_cast
    have := Nat.le_ceil ((M : ℝ) * Real.logb 2 ((b : ℝ) + 1))
    linarith
  exact_mod_cast key

/-! ## Reducing the number of misses -/

/-- The polynomial `Z_i` of the paper: the monomials of `Γ` that are missed by
exactly `s` members of the subteam `E`, with their coefficients. -/
def select [DecidableEq P] [Zero F] (miss : V → Finset P) (E : Finset P) (s : ℕ)
    (Γ : Poly V F) : Poly V F :=
  fun μ => if (missM miss μ ∩ E).card = s then Γ μ else 0

theorem select_degLE [DecidableEq P] [Field F] (miss : V → Finset P) (E : Finset P) (s d : ℕ)
    {Γ : Poly V F} (h : DegLE d Γ) : DegLE d (select miss E s Γ) := by
  intro μ hμ
  apply h μ
  intro h0
  apply hμ
  unfold select
  split_ifs <;> simp [h0]

/-- "Each is selected at most once and is seen by every other subteam": a
monomial of `Γ` that `s` members of the subteam `T i` miss is missed by no
member of another subteam. -/
theorem select_seen_other [DecidableEq P] [Field F] {K : Type} (miss : V → Finset P)
    (E : Finset P) (T : K → Finset P) (sub : ∀ i, T i ⊆ E)
    (disj : ∀ i j, i ≠ j → Disjoint (T i) (T j)) (s : ℕ)
    (Γ : Poly V F) (hΓ : SeenBy miss E s Γ) (i j : K) (ne : i ≠ j) :
    SeenBy miss (T j) 0 (select miss (T i) s Γ) := by
  intro μ hμ
  unfold select at hμ
  split_ifs at hμ with hc
  · have h1 := hΓ μ hμ
    have dj : Disjoint (missM miss μ ∩ T i) (missM miss μ ∩ T j) :=
      disjoint_of_subset_left inter_subset_right
        (disjoint_of_subset_right inter_subset_right (disj i j ne))
    have h2 : ((missM miss μ ∩ T i) ∪ (missM miss μ ∩ T j)).card ≤ (missM miss μ ∩ E).card := by
      apply card_le_card
      apply union_subset
      · exact inter_subset_inter_left (sub i)
      · exact inter_subset_inter_left (sub j)
    rw [card_union_of_disjoint dj] at h2
    omega
  · exact absurd rfl hμ

/-- After removing the selected monomials, every subteam misses each remaining
monomial at most `s - 1` times. -/
theorem rest_seen [DecidableEq P] [Field F] [CharP F 2] {K : Type} [Fintype K]
    (miss : V → Finset P) (E : Finset P) (T : K → Finset P) (sub : ∀ i, T i ⊆ E)
    (disj : ∀ i j, i ≠ j → Disjoint (T i) (T j)) (s : ℕ) (hs : 1 ≤ s)
    (Γ : Poly V F) (hΓ : SeenBy miss E s Γ) (i : K) :
    SeenBy miss (T i) (s - 1) (Γ + ∑ j, select miss (T j) s Γ) := by
  intro μ hμ
  by_contra hc
  apply hμ
  have hsel : ∀ j, select miss (T j) s Γ μ = if (missM miss μ ∩ T j).card = s then Γ μ else 0 :=
    fun j => rfl
  by_cases h0 : Γ μ = 0
  · simp [Finset.sum_apply, hsel, h0]
  · have h1 := hΓ μ h0
    have h2 : (missM miss μ ∩ T i).card ≤ (missM miss μ ∩ E).card :=
      card_le_card (inter_subset_inter_left (sub i))
    have hi : (missM miss μ ∩ T i).card = s := by omega
    have others : ∀ j, j ≠ i → select miss (T j) s Γ μ = 0 := by
      intro j hj
      by_contra hne
      have h3 := select_seen_other miss E T sub disj s Γ hΓ i j (Ne.symm hj) μ
        (by rw [hsel, if_pos hi]; exact h0)
      rw [hsel] at hne
      split_ifs at hne with hc'
      · omega
      · exact hne rfl
    rw [Pi.add_apply, Finset.sum_apply, sum_eq_single i (fun j _ hj => others j hj)
      (fun h => absurd (mem_univ i) h), hsel, if_pos hi]
    exact CharTwo.add_self_eq_zero _

/-- **The new list has one miss fewer** (paragraph "Reducing the number of
misses"). `E` is the current team, `T i` are its disjoint subteams, every
monomial of `Γ` is missed by at most `s ≥ 1` members of `E`, `Z_j` is
`select miss (T j) s Γ`, and `Zb j` stands for the bullet part `Z_j^•`, which
all members of `E` see. With `y_j = Z_j + Z_j^•` (which is `Z_j^∘` in
characteristic two) and `x = Γ + ∑_j y_j`, every monomial of `x`, and of `y_j`
for `j ≠ i`, is missed by at most `s - 1` members of `T i`. (For lists this is
applied entry by entry.) -/
theorem new_list_seen [DecidableEq P] [Field F] [CharP F 2] {K : Type} [Fintype K]
    (miss : V → Finset P) (E : Finset P) (T : K → Finset P) (sub : ∀ i, T i ⊆ E)
    (disj : ∀ i j, i ≠ j → Disjoint (T i) (T j)) (s : ℕ) (hs : 1 ≤ s)
    (Γ : Poly V F) (hΓ : SeenBy miss E s Γ)
    (Zb : K → Poly V F) (hb : ∀ j, SeenBy miss E 0 (Zb j)) (i : K) :
    SeenBy miss (T i) (s - 1) (Γ + ∑ j, (select miss (T j) s Γ + Zb j)) ∧
    ∀ j, j ≠ i → SeenBy miss (T i) (s - 1) (select miss (T j) s Γ + Zb j) := by
  have hbi : ∀ j, SeenBy miss (T i) (s - 1) (Zb j) :=
    fun j => (hb j).mono (sub i) (Nat.zero_le _)
  constructor
  · rw [sum_add_distrib, ← add_assoc]
    exact (rest_seen miss E T sub disj s hs Γ hΓ i).add (SeenBy.sum _ _ fun j _ => hbi j)
  · intro j hj
    exact ((select_seen_other miss E T sub disj s Γ hΓ j i hj).mono subset_rfl
      (Nat.zero_le _)).add (hbi j)

/-- `Γ = x + ∑ y_i` when `x = Γ + ∑ y_i`, in characteristic two. -/
theorem recover [Field F] [CharP F 2] {K : Type} [Fintype K] (Γ : Poly V F)
    (y : K → Poly V F) : Γ = (Γ + ∑ j, y j) + ∑ j, y j := by
  funext μ
  rw [Pi.add_apply, Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-! ### Products and bilinear maps of polynomials -/

theorem conv_ne [Fintype V] [DecidableEq V] [Field F] (Z Z' : Poly V F) (μ : Finset V)
    (h : Convolution.conv Z Z' μ ≠ 0) : ∃ μ₁ μ₂, μ₁ ∪ μ₂ = μ ∧ Z μ₁ ≠ 0 ∧ Z' μ₂ ≠ 0 := by
  unfold Convolution.conv at h
  obtain ⟨p, hp, hne⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨p.1, p.2, (mem_filter.mp hp).2, left_ne_zero_of_mul hne, right_ne_zero_of_mul hne⟩

theorem DegLE.conv [Fintype V] [DecidableEq V] [Field F] {d d' : ℕ} {Z Z' : Poly V F}
    (h : DegLE d Z) (h' : DegLE d' Z') : DegLE (d + d') (Convolution.conv Z Z') := by
  intro μ hμ
  obtain ⟨μ₁, μ₂, rfl, h1, h2⟩ := conv_ne Z Z' μ hμ
  exact (card_union_le _ _).trans (Nat.add_le_add (h μ₁ h1) (h' μ₂ h2))

theorem SeenBy.conv [Fintype V] [DecidableEq V] [DecidableEq P] [Field F]
    {miss : V → Finset P} {E : Finset P} {r r' : ℕ} {Z Z' : Poly V F}
    (h : SeenBy miss E r Z) (h' : SeenBy miss E r' Z') :
    SeenBy miss E (r + r') (Convolution.conv Z Z') := by
  intro μ hμ
  obtain ⟨μ₁, μ₂, rfl, h1, h2⟩ := conv_ne Z Z' μ hμ
  rw [missM_union, union_inter_distrib_right]
  exact (card_union_le _ _).trans (Nat.add_le_add (h μ₁ h1) (h' μ₂ h2))

/-- A bilinear map with coefficients `β`, applied to two lists of
polynomials. -/
def bil [Fintype V] [DecidableEq V] [Field F] {I J O : Type} [Fintype I] [Fintype J]
    (β : O → I → J → F) (x : I → Poly V F) (y : J → Poly V F) : O → Poly V F :=
  fun o => ∑ i, ∑ j, β o i j • Convolution.conv (x i) (y j)

theorem bil_degLE [Fintype V] [DecidableEq V] [Field F] {I J O : Type} [Fintype I] [Fintype J]
    (β : O → I → J → F) (x : I → Poly V F) (y : J → Poly V F) (d d' : ℕ)
    (hx : ∀ i, DegLE d (x i)) (hy : ∀ j, DegLE d' (y j)) (o : O) :
    DegLE (d + d') (bil β x y o) :=
  DegLE.sum _ _ fun i _ => DegLE.sum _ _ fun j _ => ((hx i).conv (hy j)).smul _

theorem bil_seenBy [Fintype V] [DecidableEq V] [DecidableEq P] [Field F] {I J O : Type}
    [Fintype I] [Fintype J] (miss : V → Finset P) (E : Finset P)
    (β : O → I → J → F) (x : I → Poly V F) (y : J → Poly V F) (r r' : ℕ)
    (hx : ∀ i, SeenBy miss E r (x i)) (hy : ∀ j, SeenBy miss E r' (y j)) (o : O) :
    SeenBy miss E (r + r') (bil β x y o) :=
  SeenBy.sum _ _ fun i _ => SeenBy.sum _ _ fun j _ => ((hx i).conv (hy j)).smul _

/-- **Degrees in one step** ("If the current degree is at most `d`, then
`x, y_i` have degree at most `d`, `w` at most `2d` and `w_i` at most `3d` by
bilinearity"). Here `wc` and `wc'` stand for the circle parts, which by
`interpolate` use only monomials of the interpolated polynomials. -/
theorem step_degrees [Fintype V] [DecidableEq V] [Field F] {I J K O O' : Type}
    [Fintype I] [Fintype J] [Fintype K] [Fintype O]
    (β : O → I → (K × J) → F) (β' : O' → J → (I ⊕ O) → F)
    (x : I → Poly V F) (y : K → J → Poly V F) (d : ℕ)
    (hx : ∀ i, DegLE d (x i)) (hy : ∀ k j, DegLE d (y k j))
    (wc : O → Poly V F) (hwc : ∀ o, DegLE (2 * d) (wc o)) :
    (∀ o, DegLE (2 * d) (bil β x (fun kj : K × J => y kj.1 kj.2) o + wc o)) ∧
    ∀ k o', DegLE (3 * d) (bil β' (y k)
      (Sum.elim x (fun o => bil β x (fun kj : K × J => y kj.1 kj.2) o + wc o)) o') := by
  have hw : ∀ o, DegLE (2 * d) (bil β x (fun kj : K × J => y kj.1 kj.2) o + wc o) := by
    intro o
    have := bil_degLE β x (fun kj : K × J => y kj.1 kj.2) d d hx (fun kj => hy kj.1 kj.2) o
    exact (this.mono (by omega)).add (hwc o)
  refine ⟨hw, fun k o' => ?_⟩
  have := bil_degLE β' (y k)
    (Sum.elim x (fun o => bil β x (fun kj : K × J => y kj.1 kj.2) o + wc o)) d (2 * d) (hy k)
    (fun io => by
      cases io with
      | inl i => exact (hx i).mono (by omega)
      | inr o => exact hw o) o'
  exact this.mono (by omega)

/-! ## Degree bounds -/

/-- The degrees `D_j` of the paper: `D_0 = 1` and `D_{j+1} = 3^{s_j} D_j`
with `s_j = D_j Δ`. -/
def Dseq (Δ : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => 3 ^ (Dseq Δ j * Δ) * Dseq Δ j

theorem Dseq_pos (Δ j : ℕ) : 0 < Dseq Δ j := by
  induction j with
  | zero => exact Nat.one_pos
  | succ j ih => exact Nat.mul_pos (Nat.pow_pos (by norm_num)) ih

theorem Dseq_le_succ (Δ j : ℕ) : Dseq Δ j ≤ Dseq Δ (j + 1) := by
  show Dseq Δ j ≤ 3 ^ (Dseq Δ j * Δ) * Dseq Δ j
  exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by norm_num))

theorem Dseq_mono (Δ : ℕ) {i j : ℕ} (h : i ≤ j) : Dseq Δ i ≤ Dseq Δ j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (Dseq_le_succ Δ _)

/-- **Degree bounds**: in round `j < h` the degree starts at most `D_j` and
at most triples in each of at most `s_j = D_j Δ` steps, so after `t` steps it
is at most `3^t D_j ≤ D_{j+1} ≤ D_h = D_*`. -/
theorem round_degree (Δ h j t : ℕ) (hj : j < h) (step : ℕ → ℕ) (start : step 0 ≤ Dseq Δ j)
    (triple : ∀ i < t, step (i + 1) ≤ 3 * step i) (ht : t ≤ Dseq Δ j * Δ) :
    step t ≤ Dseq Δ h := by
  calc step t ≤ 3 ^ t * Dseq Δ j := Interpolation.degree step _ t start triple
    _ ≤ 3 ^ (Dseq Δ j * Δ) * Dseq Δ j :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) ht)
    _ = Dseq Δ (j + 1) := rfl
    _ ≤ Dseq Δ h := Dseq_mono Δ hj

/-! ## Functions on `Ω` -/

/-- The value of a polynomial ("polynomials are formal combinations of
monomials and are evaluated to functions"); `val a` is the function of the
atom `a`, and a monomial is evaluated to the product of its atoms. -/
def eval [Fintype V] [Field F] {Ω : Type} (val : V → Ω → F) : Poly V F →ₗ[F] (Ω → F) where
  toFun Z := fun ω => ∑ μ, Z μ * ∏ a ∈ μ, val a ω
  map_add' Z Z' := by
    funext ω
    simp [add_mul, sum_add_distrib]
  map_smul' c Z := by
    funext ω
    simp [mul_sum, mul_assoc]

theorem eval_apply [Fintype V] [Field F] {Ω : Type} (val : V → Ω → F) (Z : Poly V F) (ω : Ω) :
    eval val Z ω = ∑ μ, Z μ * ∏ a ∈ μ, val a ω := rfl

theorem prod_union_idem [DecidableEq V] [Field F] (f : V → F) (idem : ∀ a, f a * f a = f a)
    (s t : Finset V) : ∏ a ∈ s ∪ t, f a = (∏ a ∈ s, f a) * ∏ a ∈ t, f a := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert b t hb ih =>
    rw [union_insert, prod_insert hb]
    by_cases hs : b ∈ s
    · rw [insert_eq_of_mem (mem_union_left _ hs), ih, ← mul_prod_erase s f hs]
      have e : ∀ R T : F, (f b * R) * (f b * T) = (f b * R) * T := fun R T => by
        rw [show (f b * R) * (f b * T) = (f b * f b) * R * T by ring, idem]
      rw [e]
    · rw [prod_insert (by simp [hs, hb]), ih]
      ring

/-- Products of polynomials evaluate to products of functions, because the
atoms are idempotent functions (`φ² = φ` in the paper, where `F = 𝔽₂`). -/
theorem eval_conv [Fintype V] [DecidableEq V] [Field F] {Ω : Type} (val : V → Ω → F)
    (idem : ∀ a ω, val a ω * val a ω = val a ω) (Z Z' : Poly V F) :
    eval val (Convolution.conv Z Z') = eval val Z * eval val Z' := by
  funext ω
  rw [Pi.mul_apply, eval_apply, eval_apply, eval_apply]
  unfold Convolution.conv
  rw [sum_mul_sum, ← sum_product', univ_product_univ,
    ← Finset.sum_fiberwise univ (fun p : Finset V × Finset V => p.1 ∪ p.2)]
  apply sum_congr rfl
  intro μ _
  rw [sum_mul]
  apply sum_congr rfl
  intro p hp
  rw [← (mem_filter.mp hp).2, prod_union_idem _ (fun a => idem a ω)]
  ring

/-- A bilinear map with coefficients `β`, applied to two lists of functions. -/
def bilF [Field F] {Ω I J O : Type} [Fintype I] [Fintype J]
    (β : O → I → J → F) (x : I → Ω → F) (y : J → Ω → F) : O → Ω → F :=
  fun o => ∑ i, ∑ j, β o i j • (x i * y j)

theorem eval_bil [Fintype V] [DecidableEq V] [Field F] {Ω I J O : Type} [Fintype I] [Fintype J]
    (val : V → Ω → F) (idem : ∀ a ω, val a ω * val a ω = val a ω)
    (β : O → I → J → F) (x : I → Poly V F) (y : J → Poly V F) (o : O) :
    eval val (bil β x y o) = bilF β (fun i => eval val (x i)) (fun j => eval val (y j)) o := by
  unfold bil bilF
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_sum]
  apply sum_congr rfl
  intro j _
  rw [map_smul, eval_conv val idem]

/-- The functions that take equal values at any two points related by `r`. -/
def DetBy [Field F] {Ω : Type} (r : Ω → Ω → Prop) : Submodule F (Ω → F) where
  carrier := {g | ∀ ω ω', r ω ω' → g ω = g ω'}
  add_mem' := by
    intro f g hf hg ω ω' h
    simp [hf ω ω' h, hg ω ω' h]
  zero_mem' := by
    intro ω ω' _
    rfl
  smul_mem' := by
    intro c f hf ω ω' h
    simp [hf ω ω' h]

/-- `𝒟(Γ)`: the functions determined by the values of the functions in `S`. -/
def DL [Field F] {Ω : Type} (S : Set (Ω → F)) : Submodule F (Ω → F) :=
  DetBy fun ω ω' => ∀ f ∈ S, f ω = f ω'

/-- `𝒟(p,Ψ)`: the functions determined by what the player `p` sees (the map
`view p`, written `α_p` in the paper) and by the functions in `S`. -/
def DP [Field F] {Ω X P : Type} (view : P → Ω → X) (p : P) (S : Set (Ω → F)) :
    Submodule F (Ω → F) :=
  DetBy fun ω ω' => view p ω = view p ω' ∧ ∀ f ∈ S, f ω = f ω'

theorem subset_DL [Field F] {Ω : Type} {S : Set (Ω → F)} {f : Ω → F} (h : f ∈ S) : f ∈ DL S :=
  fun _ _ hr => hr f h

theorem DL_le_of_mem [Field F] {Ω : Type} {S S' : Set (Ω → F)} (h : ∀ f ∈ S, f ∈ DL S') :
    DL S ≤ DL S' :=
  fun _ hg ω ω' hr => hg ω ω' fun f hf => h f hf ω ω' hr

theorem DL_mono [Field F] {Ω : Type} {S S' : Set (Ω → F)} (h : S ⊆ S') : DL S ≤ DL S' :=
  DL_le_of_mem fun _ hf => subset_DL (h hf)

theorem DL_le_DP [Field F] {Ω X P : Type} (view : P → Ω → X) (p : P) (S : Set (Ω → F)) :
    DL S ≤ DP view p S :=
  fun _ hg ω ω' hr => hg ω ω' hr.2

theorem DP_mono [Field F] {Ω X P : Type} (view : P → Ω → X) (p : P) {S S' : Set (Ω → F)}
    (h : S ⊆ S') : DP view p S ≤ DP view p S' :=
  fun _ hg ω ω' hr => hg ω ω' ⟨hr.1, fun f hf => hr.2 f (h hf)⟩

/-- **The Setting** of Section 5. -/
structure Setting (Ω X V P F : Type) where
  /-- what the player `p` sees: the map `α_p` on `Ω` -/
  view : P → Ω → X
  /-- the function of an atom -/
  val : V → Ω → F
  /-- the players that miss an atom -/
  miss : V → Finset P
  /-- `a ∈ 𝒟(p)` for `p ∉ miss(a)` -/
  seen : ∀ a p, p ∉ miss a → ∀ ω ω', view p ω = view p ω' → val a ω = val a ω'

/-- A player that sees every monomial of a polynomial sees its value:
`eval Z ∈ 𝒟(p) ⊆ 𝒟(p,Ψ)`. -/
theorem eval_mem_DP [Fintype V] [DecidableEq P] [Field F] {Ω X : Type}
    (σ : Setting Ω X V P F) (p : P) (Z : Poly V F) (h : Sees σ.miss p Z) (S : Set (Ω → F)) :
    eval σ.val Z ∈ DP σ.view p S := by
  intro ω ω' hr
  rw [eval_apply, eval_apply]
  apply sum_congr rfl
  intro μ _
  by_cases h0 : Z μ = 0
  · simp [h0]
  · congr 1
    apply prod_congr rfl
    intro a ha
    exact σ.seen a p (fun hm => h μ h0 (mem_biUnion.mpr ⟨a, ha, hm⟩)) ω ω' hr.1

/-! ## Finishing -/

/-- **Publishing.** If more than `M` players are fixed and every monomial of
`Z` is missed by at most `M` players, each monomial can be assigned to one of
the fixed players that sees it: `Z` is the sum of one polynomial per fixed
player, seen by that player, and no new monomials are used. -/
theorem publish [DecidableEq P] [Field F] (miss : V → Finset P) (S : Finset P) (M : ℕ)
    (hS : M < S.card) (Z : Poly V F) (few : ∀ μ, Z μ ≠ 0 → (missM miss μ).card ≤ M) :
    ∃ share : P → Poly V F, (∀ p, Sees miss p (share p)) ∧ (∑ p ∈ S, share p = Z) ∧
      ∀ p μ, share p μ ≠ 0 → Z μ ≠ 0 := by
  classical
  have h : ∀ μ, ∃ p, Z μ ≠ 0 → p ∈ S ∧ p ∉ missM miss μ := by
    intro μ
    by_cases h0 : Z μ = 0
    · obtain ⟨p, _⟩ := card_pos.mp (Nat.zero_lt_of_lt hS)
      exact ⟨p, fun h => absurd h0 h⟩
    · obtain ⟨p, hp, hm⟩ :=
        Interpolation.seer S (missM miss μ) (lt_of_le_of_lt (few μ h0) hS)
      exact ⟨p, fun _ => ⟨hp, hm⟩⟩
  choose owner ho using h
  have val : ∀ p μ, (fun p μ => if owner μ = p then Z μ else 0 : P → Poly V F) p μ =
      if owner μ = p then Z μ else 0 := fun _ _ => rfl
  refine ⟨fun p μ => if owner μ = p then Z μ else 0, ?_, ?_, ?_⟩
  · intro p μ hne hm
    rw [val] at hne
    split_ifs at hne with he
    · exact (ho μ hne).2 (he ▸ hm)
    · exact hne rfl
  · funext μ
    rw [Finset.sum_apply]
    by_cases h0 : Z μ = 0
    · simp [h0]
    · rw [sum_eq_single (owner μ)]
      · simp
      · intro p _ hp
        simp [Ne.symm hp]
      · intro h
        exact absurd (ho μ h0).1 h
  · intro p μ hne h0
    apply hne
    simp [h0]

/-- **Finishing** (last paragraph of the proof of Lemma 5.1). Let every
monomial of the list `Pl` be missed by at most `M` players, and fix a set `S`
of more than `M` players. Then each entry of `Pl` is published by the members
of `S` (`|S|` bits per entry, each the value of a polynomial seen by its
owner), and every inclusion `𝒟(G) ⊆ 𝒟(Pl) + ∑_p 𝒟(p)` turns into
`𝒟(G) ⊆ ∑_p 𝒟(p,Ψ)`. -/
theorem finishing [Fintype V] [DecidableEq P] [Field F] {Ω X ι : Type}
    (σ : Setting Ω X V P F) (M : ℕ) (S : Finset P) (hS : M < S.card)
    (Pl : ι → Poly V F) (few : ∀ i μ, Pl i μ ≠ 0 → (missM σ.miss μ).card ≤ M) :
    ∃ Ψ : ι × S → Poly V F, (∀ j, Sees σ.miss j.2 (Ψ j)) ∧
      ∀ G : Set (Ω → F),
        DL G ≤ DL (Set.range fun i => eval σ.val (Pl i)) ⊔ ⨆ p, DP σ.view p ∅ →
        DL G ≤ ⨆ p, DP σ.view p (Set.range fun j => eval σ.val (Ψ j)) := by
  have h := fun i => publish σ.miss S M hS (Pl i) (few i)
  choose share hsee hsum _ using h
  refine ⟨fun j => share j.1 j.2, fun j => hsee j.1 j.2, fun G merge => ?_⟩
  have top : ∀ p, DP σ.view p (Set.range fun j : ι × S => eval σ.val (share j.1 j.2)) ≤
      ⨆ p, DP σ.view p (Set.range fun j : ι × S => eval σ.val (share j.1 j.2)) :=
    fun p => le_iSup
      (fun p => DP σ.view p (Set.range fun j : ι × S => eval σ.val (share j.1 j.2))) p
  refine merge.trans (sup_le ?_ ?_)
  · obtain ⟨p0, _⟩ := card_pos.mp (Nat.zero_lt_of_lt hS)
    refine le_trans (DL_le_of_mem ?_) ((DL_le_DP σ.view p0 _).trans (top p0))
    rintro f ⟨i, rfl⟩
    show eval σ.val (Pl i) ∈ _
    rw [← hsum i, map_sum, ← sum_attach]
    apply Submodule.sum_mem
    intro p _
    exact subset_DL ⟨(i, p), rfl⟩
  · exact iSup_le fun p => (DP_mono σ.view p (Set.empty_subset _)).trans (top p)

/-! ## The referee identity (Lemmas 4.4 and 4.5), used as a hypothesis -/

/-- The inclusion (4.1) of the paper (`eq:ref`) for a fixed pair of bilinear
maps `B` (coefficients `β`) and `B'` (coefficients `β'`), for all tuples of
functions on all finite sets:
`𝒟(x,y) ⊆ 𝒟(y,ζ,ζ_*) + ∑_i 𝒟(x,w,w_*,y_{-i})`, where `ζ = w + B(x,y)` and
`ζ_i = w_i + B'(y_i,(x,w))`. This is the conclusion of Lemma 4.4; it is
**not proved here** and is only used as a hypothesis. -/
def RefereeIdentity [Field F] {I J K O O' : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype O]
    (β : O → I → (K × J) → F) (β' : O' → J → (I ⊕ O) → F) : Prop :=
  ∀ (Ω : Type) [Finite Ω] (x : I → Ω → F) (y : K → J → Ω → F) (w : O → Ω → F)
    (ws : K → O' → Ω → F),
    DL (Set.range x ∪ {f | ∃ k j, f = y k j}) ≤
      DL ({f | ∃ k j, f = y k j} ∪
          (Set.range fun o => w o + bilF β x (fun kj : K × J => y kj.1 kj.2) o) ∪
          {f | ∃ k o', f = ws k o' + bilF β' (y k) (Sum.elim x w) o'}) ⊔
      ⨆ i : K, DL (Set.range x ∪ Set.range w ∪ {f | ∃ k o', f = ws k o'} ∪
          {f | ∃ k j, k ≠ i ∧ f = y k j})

/-- **Lemma 4.5 (Referee identity)**, as a proposition: for every `ε > 0`,
all large `n` and every index set `I` with `1 ≤ |I| ≤ n²` (so `λ = |I| = |J|`)
there are `k = |K| ≤ n^ε` and bilinear maps `B, B'` with both output lengths at
most `λ n^ε` for which the referee identity holds. The threshold for `n` does
not depend on `λ` ("the bounds are uniform in `λ`").
**This is the documented hypothesis that stands for Lemma 4.5 of the paper;
it is not proved in this file.** -/
def RefereeLemma : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (I : Type) [Fintype I],
    1 ≤ Fintype.card I → Fintype.card I ≤ n ^ 2 →
    ∃ (K O O' : Type) (_ : Fintype K) (_ : Fintype O) (_ : Fintype O')
      (β : O → I → (K × I) → ZMod 2) (β' : O' → I → (I ⊕ O) → ZMod 2),
      (Fintype.card K : ℝ) ≤ (n : ℝ) ^ ε ∧
      (Fintype.card O : ℝ) ≤ Fintype.card I * (n : ℝ) ^ ε ∧
      (Fintype.card O' : ℝ) ≤ Fintype.card I * (n : ℝ) ^ ε ∧
      RefereeIdentity β β'

/-- **The inclusion of one step** (display after "Since `Γ = x + ∑ y_i` and
the masked outputs are the circle parts"). Here `y k` is the list `Z_k^∘`,
`wc = B(x,y)^∘`, `w = B(x,y)^• = B(x,y) + wc`, `wc' k = B'(y_k,(x,w))^∘` and
`ws k = B'(y_k,(x,w))^•`. The first space on the right is `𝒟` of the circle
parts, which are linear combinations of the common list `P_0`. -/
theorem step_inclusion [Fintype V] [DecidableEq V] [Field F] [CharP F 2] {Ω : Type} [Finite Ω]
    {I K O O' : Type} [Fintype I] [Fintype K] [Fintype O]
    (val : V → Ω → F) (idem : ∀ a ω, val a ω * val a ω = val a ω)
    (β : O → I → (K × I) → F) (β' : O' → I → (I ⊕ O) → F) (ref : RefereeIdentity β β')
    (Γ x : I → Poly V F) (y : K → I → Poly V F) (w wc : O → Poly V F)
    (ws wc' : K → O' → Poly V F)
    (hx : ∀ e, x e = Γ e + ∑ k, y k e)
    (hw : ∀ o, w o = bil β x (fun kj : K × I => y kj.1 kj.2) o + wc o)
    (hws : ∀ k o', ws k o' = bil β' (y k) (Sum.elim x w) o' + wc' k o') :
    DL (Set.range fun e => eval val (Γ e)) ≤
      DL ({f | ∃ k e, f = eval val (y k e)} ∪ (Set.range fun o => eval val (wc o)) ∪
          {f | ∃ k o', f = eval val (wc' k o')}) ⊔
      ⨆ i : K, DL ((Set.range fun e => eval val (x e)) ∪ (Set.range fun o => eval val (w o)) ∪
          {f | ∃ k o', f = eval val (ws k o')} ∪ {f | ∃ k e, k ≠ i ∧ f = eval val (y k e)}) := by
  have stepA : DL (Set.range fun e => eval val (Γ e)) ≤
      DL ((Set.range fun e => eval val (x e)) ∪ {f | ∃ k e, f = eval val (y k e)}) := by
    apply DL_le_of_mem
    rintro f ⟨e, rfl⟩
    have r : Γ e = x e + ∑ k, y k e := by
      rw [hx]
      exact recover (Γ e) (fun k => y k e)
    have r' : eval val (Γ e) = eval val (x e) + ∑ k, eval val (y k e) := by
      conv_lhs => rw [r]
      rw [map_add, map_sum]
    show eval val (Γ e) ∈ _
    rw [r']
    apply Submodule.add_mem
    · exact subset_DL (Or.inl ⟨e, rfl⟩)
    · apply Submodule.sum_mem
      intro k _
      exact subset_DL (Or.inr ⟨k, e, rfl⟩)
  have h := ref Ω (fun e => eval val (x e)) (fun k e => eval val (y k e))
    (fun o => eval val (w o)) (fun k o' => eval val (ws k o'))
  have cancel2 : ∀ a c : Ω → F, (a + c) + a = c := by
    intro a c
    funext ω
    simp only [Pi.add_apply]
    rw [add_comm (a ω), add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have e1 : ∀ o, eval val (w o) + bilF β (fun e => eval val (x e))
      (fun kj : K × I => eval val (y kj.1 kj.2)) o = eval val (wc o) := by
    intro o
    rw [hw, map_add, eval_bil val idem, cancel2]
  have se : (Sum.elim (fun e => eval val (x e)) (fun o => eval val (w o)) : I ⊕ O → Ω → F) =
      fun io => eval val (Sum.elim x w io) := by
    funext io
    cases io <;> rfl
  have e2 : ∀ k o', eval val (ws k o') + bilF β' (fun e => eval val (y k e))
      (Sum.elim (fun e => eval val (x e)) (fun o => eval val (w o))) o' =
      eval val (wc' k o') := by
    intro k o'
    rw [hws, map_add, eval_bil val idem, se, cancel2]
  simp only [e1, e2] at h
  exact stepA.trans h

/-! ## The statement of Lemma 5.1 -/

/-- **Lemma 5.1 (Simultaneous splitting)**, as a proposition. For constants
`A, δ, Δ` and every `ε > 0` there is a threshold `n₀`, depending only on these
four numbers, such that for all `n ≥ n₀`: in every Setting with `Q ≥ n^δ`
players in which each atom is missed by at most `Δ` players, and for every
family of at most `n^A` lists `Γ i` of length `m ≤ n` whose entries are sums of
atoms and constants (`DegLE 1`), one can publish `ℓ ≤ m n^ε` bits `Ψ` (each
`Ψ j` is a polynomial all of whose monomials are seen by the player `owner j`,
as in the paper's definition of publishing) such that
`𝒟(Γ_i) ⊆ ∑_p 𝒟(p,Ψ)` for every `i`.

"`m n^{o(1)}` bits" is rendered as "at most `m n^ε` bits for every fixed
`ε > 0` and all large `n`", with the threshold uniform over the player
families, atoms and lists, as the lemma says. The last sentence of the lemma
(the interpolation vectors can be chosen with any `⌈Δ D_*⌉` of them
independent) is a statement about the proof; it is realized in
`splitting_explicit_F2`. -/
def SimultaneousSplitting : Prop :=
  ∀ (A δ : ℝ) (Δ : ℕ) (ε : ℝ), 0 < A → 0 < δ → 0 < ε →
  ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (Ω X V P : Type) [Finite Ω] [Fintype V] [Fintype P] [DecidableEq P]
    (σ : Setting Ω X V P (ZMod 2)),
    (n : ℝ) ^ δ ≤ Fintype.card P →
    (∀ a, (σ.miss a).card ≤ Δ) →
    ∀ (I : Type) [Fintype I] (m : ℕ) (Γ : I → Fin m → Poly V (ZMod 2)),
      (Fintype.card I : ℝ) ≤ (n : ℝ) ^ A → m ≤ n →
      (∀ i e, DegLE 1 (Γ i e)) →
      ∃ (ℓ : ℕ) (Ψ : Fin ℓ → Poly V (ZMod 2)) (owner : Fin ℓ → P),
        (ℓ : ℝ) ≤ m * (n : ℝ) ^ ε ∧
        (∀ j, Sees σ.miss (owner j) (Ψ j)) ∧
        ∀ i, DL (Set.range fun e => eval σ.val (Γ i e)) ≤
          ⨆ p, DP σ.view p (Set.range fun j => eval σ.val (Ψ j))

/-! ## The interpolation paragraph, with the vectors -/

/-- **Interpolation**, as in the paper: for `b` disjoint teams and atoms
missed by at most `Δ` players there are vectors `v_a` of length
`1 + ⌈D Δ log₂(b+1)⌉` over `𝔽₂` such that all polynomials `Z_a` of degree at
most `D` can be written as `Z_a = Z_a^• + Z_a^∘`, where every member of `T_a`
sees every monomial of `Z_a^•`, and `Z_a^∘ = ∑_j v_a(j) W_j` is a linear
combination of a common list `W` of polynomials of degree at most `D`. -/
theorem interpolation_paragraph [DecidableEq P] {b : ℕ} (miss : V → Finset P) (Δ D : ℕ)
    (hΔ : ∀ a, (miss a).card ≤ Δ) (T : Fin b → Finset P)
    (disj : ∀ a a', a ≠ a' → Disjoint (T a) (T a')) :
    ∃ v : Fin b → Fin (1 + ⌈((D * Δ : ℕ) : ℝ) * Real.logb 2 ((b : ℝ) + 1)⌉₊) → ZMod 2,
      ∀ Z : Fin b → Poly V (ZMod 2), (∀ a, DegLE D (Z a)) →
        ∃ W : Fin (1 + ⌈((D * Δ : ℕ) : ℝ) * Real.logb 2 ((b : ℝ) + 1)⌉₊) → Poly V (ZMod 2),
          (∀ j, DegLE D (W j)) ∧
          ∀ a, DegLE D (Z a + ∑ j, v a j • W j) ∧
            SeenBy miss (T a) 0 (Z a + ∑ j, v a j • W j) := by
  obtain ⟨v, hv⟩ := vectors_exist b (D * Δ) _ (paper_length b (D * Δ))
  refine ⟨v, fun Z hZ => ?_⟩
  obtain ⟨W, hW, hs⟩ := interpolate miss T disj (D * Δ) v hv Z (fun a μ hμ =>
    (card_missM_le miss Δ hΔ μ).trans (Nat.mul_le_mul_right _ (hZ a μ hμ)))
  have hWd : ∀ j, DegLE D (W j) := fun j μ hμ => by
    obtain ⟨a, ha⟩ := hW j μ hμ
    exact hZ a μ ha
  exact ⟨W, hWd, fun a => ⟨(hZ a).add (DegLE.sum _ _ fun j _ => (hWd j).smul _), hs a⟩⟩

/-! ## Numerical claims -/

/-- "For large `n`, `b ≥ n^{δ/3}`", with the explicit threshold
`n^{δ/6} ≥ 2`. -/
theorem b_ge (n δ : ℝ) (hn : 1 ≤ n) (hδ : 0 < δ) (big : 2 ≤ n ^ (δ / 6)) :
    n ^ (δ / 3) ≤ (⌊n ^ (δ / 2)⌋₊ : ℝ) := by
  have n0 : 0 < n := by linarith
  have h1 : 1 ≤ n ^ (δ / 3) := Real.one_le_rpow hn (by positivity)
  have h2 : n ^ (δ / 2) = n ^ (δ / 3) * n ^ (δ / 6) := by
    rw [← Real.rpow_add n0]
    congr 1
    ring
  have h3 := Nat.lt_floor_add_one (n ^ (δ / 2))
  nlinarith

/-- "so `h_* = ⌈3A/δ⌉` rounds suffice": `b^{h_*} ≥ n^A`. -/
theorem rounds_suffice (n A δ : ℝ) (b : ℕ) (hn : 1 ≤ n) (hδ : 0 < δ)
    (hb : n ^ (δ / 3) ≤ b) : n ^ A ≤ (b : ℝ) ^ ⌈3 * A / δ⌉₊ := by
  have n0 : 0 ≤ n := by linarith
  calc n ^ A ≤ n ^ (δ / 3 * (⌈3 * A / δ⌉₊ : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le hn
        have := Nat.le_ceil (3 * A / δ)
        calc A = δ / 3 * (3 * A / δ) := by field_simp
          _ ≤ δ / 3 * (⌈3 * A / δ⌉₊ : ℝ) := by
            apply mul_le_mul_of_nonneg_left this (by positivity)
    _ = (n ^ (δ / 3)) ^ ⌈3 * A / δ⌉₊ := by
        rw [Real.rpow_mul n0, Real.rpow_natCast]
    _ ≤ (b : ℝ) ^ ⌈3 * A / δ⌉₊ := pow_le_pow_left₀ (Real.rpow_nonneg n0 _) hb _

/-- With at most `b^h` lists, `h` rounds of merging in groups of `b` end with
one list: the lists can be indexed by `h`-tuples of numbers below `b`. -/
theorem index_by_tuples (I : Type) [Fintype I] (b h : ℕ) (hI : Fintype.card I ≤ b ^ h) :
    Nonempty (I ↪ (Fin h → Fin b)) :=
  Function.Embedding.nonempty_of_card_le (by simpa using hI)

/-- `b = ⌊n^{δ/2}⌋` disjoint teams of `⌊n^{δ/2}⌋` players fit into `Q ≥ n^δ`
players ("teams of `⌊n^{δ/2}⌋` suffice"). -/
theorem teams_fit (n δ : ℝ) (Q : ℕ) (hn : 1 ≤ n) (hQ : n ^ δ ≤ Q) :
    ⌊n ^ (δ / 2)⌋₊ * ⌊n ^ (δ / 2)⌋₊ ≤ Q := by
  have n0 : 0 < n := by linarith
  have h0 : 0 ≤ n ^ (δ / 2) := Real.rpow_nonneg n0.le _
  have h1 := Nat.floor_le h0
  have h2 : n ^ (δ / 2) * n ^ (δ / 2) = n ^ δ := by
    rw [← Real.rpow_add n0]
    congr 1
    ring
  have h3 : ((⌊n ^ (δ / 2)⌋₊ * ⌊n ^ (δ / 2)⌋₊ : ℕ) : ℝ) ≤ Q := by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) ⌊n ^ (δ / 2)⌋₊]
  exact_mod_cast h3

/-- "all lengths used are at most `n²`": a length `m n^ε` with `m ≤ n` and
`ε ≤ 1` is at most `n²`. -/
theorem length_le_sq (n m lam : ℕ) (ε : ℝ) (hn : 1 ≤ n) (hm : m ≤ n) (hε : ε ≤ 1)
    (h : (lam : ℝ) ≤ m * (n : ℝ) ^ ε) : lam ≤ n ^ 2 := by
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) ^ ε ≤ n := by
    calc (n : ℝ) ^ ε ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le n1 hε
      _ = n := Real.rpow_one _
  have hm' : (m : ℝ) ≤ n := by exact_mod_cast hm
  have h0 : (0 : ℝ) ≤ (n : ℝ) ^ ε := Real.rpow_nonneg (by linarith) _
  have h2 : (lam : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) := by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  exact_mod_cast h2

/-! ## One full step of the reduction, for all lists at once -/

theorem DegLE.zero [Field F] (d : ℕ) : DegLE d (0 : Poly V F) := fun _ h => absurd rfl h

theorem SeenBy.zero [DecidableEq P] [Field F] (miss : V → Finset P) (E : Finset P) (r : ℕ) :
    SeenBy miss E r (0 : Poly V F) := fun _ h => absurd rfl h

/-- **Reducing the number of misses: one step, for all lists `a` at once.**
`T a` are the original disjoint teams with interpolation vectors `v a`, any `M`
of them independent; `E a ⊆ T a` is the current team of the list `Γ a`
(of length `|I|`, degree at most `d`, each monomial missed by at most `s ≥ 1`
members of `E a`), `Ts a i` (`i : K`) are disjoint subteams, and `β, β'` are
bilinear maps for which the referee identity holds. If `3 d Δ ≤ M`, there are
a common list `P0` of `L (k|I| + |O| + k|O'|)` polynomials and new lists
`Γ' i a` of `|I| + |O| + k|O'| + k|I|` polynomials, all of degree at most `3d`,
such that each monomial of `Γ' i a` is missed by at most `s - 1` members of
`Ts a i`, and `𝒟(Γ_a) ⊆ 𝒟(P0) + ∑_i 𝒟(Γ'_{i,a})`.

Difference from the paper: the new list is `(x, w, w_*, y)` with the entries of
`y_i` replaced by zeros, instead of `(x, w, w_*, y_{-i})`; this changes the
length from `(k-1)|I|` to `k|I|` in the last block and nothing else. -/
theorem one_step [Fintype V] [DecidableEq V] [DecidableEq P] [Field F] [CharP F 2]
    {Ω X : Type} [Finite Ω] (σ : Setting Ω X V P F)
    (idem : ∀ a ω, σ.val a ω * σ.val a ω = σ.val a ω)
    {A : Type} [Fintype A] (T : A → Finset P) (disj : ∀ a a', a ≠ a' → Disjoint (T a) (T a'))
    {L : ℕ} (M : ℕ) (v : A → Fin L → F)
    (ind : ∀ B : Finset A, B.card ≤ M → LinearIndependent F (fun a : B => v a))
    (Δ : ℕ) (hΔ : ∀ a, (σ.miss a).card ≤ Δ)
    {I K O O' : Type} [Fintype I] [Fintype K] [Fintype O]
    (β : O → I → (K × I) → F) (β' : O' → I → (I ⊕ O) → F) (ref : RefereeIdentity β β')
    (E : A → Finset P) (hE : ∀ a, E a ⊆ T a)
    (Ts : A → K → Finset P) (sub : ∀ a i, Ts a i ⊆ E a)
    (sdisj : ∀ a i j, i ≠ j → Disjoint (Ts a i) (Ts a j))
    (s d : ℕ) (hs : 1 ≤ s) (hM : 3 * d * Δ ≤ M)
    (Γ : A → I → Poly V F) (hΓ : ∀ a e, SeenBy σ.miss (E a) s (Γ a e))
    (hd : ∀ a e, DegLE d (Γ a e)) :
    ∃ (P0 : ((K × I) ⊕ O ⊕ (K × O')) × Fin L → Poly V F)
      (Γ' : K → A → (I ⊕ O ⊕ (K × O') ⊕ (K × I)) → Poly V F),
      (∀ j, DegLE (3 * d) (P0 j)) ∧
      (∀ i a e, DegLE (3 * d) (Γ' i a e)) ∧
      (∀ i a e, SeenBy σ.miss (Ts a i) (s - 1) (Γ' i a e)) ∧
      ∀ a, DL (Set.range fun e => eval σ.val (Γ a e)) ≤
        DL (Set.range fun j => eval σ.val (P0 j)) ⊔
          ⨆ i : K, DL (Set.range fun e => eval σ.val (Γ' i a e)) := by
  classical
  have interp : ∀ D' : ℕ, D' ≤ 3 * d → ∀ Z : A → Poly V F, (∀ a, DegLE D' (Z a)) →
      ∃ W : Fin L → Poly V F, (∀ j, DegLE D' (W j)) ∧
        ∀ a, SeenBy σ.miss (T a) 0 (Z a + ∑ j, v a j • W j) := by
    intro D' hD Z hZ
    obtain ⟨W, hW, hs⟩ := interpolate σ.miss T disj M v ind Z (fun a μ hμ =>
      (card_missM_le σ.miss Δ hΔ μ).trans ((Nat.mul_le_mul_right _ ((hZ a μ hμ).trans hD)).trans hM))
    refine ⟨W, fun j μ hμ => ?_, hs⟩
    obtain ⟨a, ha⟩ := hW j μ hμ
    exact hZ a μ ha
  -- the circle parts `y_i = Z_i^∘`
  have h1 := fun ie : K × I => interp d (by omega)
    (fun a => select σ.miss (Ts a ie.1) s (Γ a ie.2))
    (fun a => select_degLE _ _ _ _ (hd a ie.2))
  choose W1 hW1d hW1s using h1
  let y : A → K → I → Poly V F := fun a i e => ∑ j, v a j • W1 (i, e) j
  have hyd : ∀ a i e, DegLE d (y a i e) := fun a i e =>
    DegLE.sum _ _ fun j _ => (hW1d (i, e) j).smul _
  let x : A → I → Poly V F := fun a e => Γ a e + ∑ i, y a i e
  have hxd : ∀ a e, DegLE d (x a e) := fun a e =>
    (hd a e).add (DegLE.sum _ _ fun i _ => hyd a i e)
  -- `w = B(x,y)^•`
  have h2 := fun o : O => interp (2 * d) (by omega)
    (fun a => bil β (x a) (fun kj : K × I => y a kj.1 kj.2) o)
    (fun a => (bil_degLE β _ _ d d (hxd a) (fun kj => hyd a kj.1 kj.2) o).mono (by omega))
  choose W2 hW2d hW2s using h2
  let wc : A → O → Poly V F := fun a o => ∑ j, v a j • W2 o j
  let w : A → O → Poly V F := fun a o =>
    bil β (x a) (fun kj : K × I => y a kj.1 kj.2) o + wc a o
  have hwd : ∀ a o, DegLE (2 * d) (w a o) := fun a o =>
    ((bil_degLE β _ _ d d (hxd a) (fun kj => hyd a kj.1 kj.2) o).mono (by omega)).add
      (DegLE.sum _ _ fun j _ => (hW2d o j).smul _)
  -- `w_i = B'(y_i,(x,w))^•`
  have hxw : ∀ a (io : I ⊕ O), DegLE (2 * d) (Sum.elim (x a) (w a) io) := by
    rintro a (i | o)
    · exact (hxd a i).mono (by omega)
    · exact hwd a o
  have h3 := fun ko : K × O' => interp (3 * d) le_rfl
    (fun a => bil β' (y a ko.1) (Sum.elim (x a) (w a)) ko.2)
    (fun a => (bil_degLE β' _ _ d (2 * d) (hyd a ko.1) (hxw a) ko.2).mono (by omega))
  choose W3 hW3d hW3s using h3
  let wc' : A → K → O' → Poly V F := fun a k o' => ∑ j, v a j • W3 (k, o') j
  let ws : A → K → O' → Poly V F := fun a k o' =>
    bil β' (y a k) (Sum.elim (x a) (w a)) o' + wc' a k o'
  have hwsd : ∀ a k o', DegLE (3 * d) (ws a k o') := fun a k o' =>
    ((bil_degLE β' _ _ d (2 * d) (hyd a k) (hxw a) o').mono (by omega)).add
      (DegLE.sum _ _ fun j _ => (hW3d (k, o') j).smul _)
  -- `Z_j + Z_j^• = Z_j^∘`
  have hsel : ∀ a j e, select σ.miss (Ts a j) s (Γ a e) +
      (select σ.miss (Ts a j) s (Γ a e) + y a j e) = y a j e := by
    intro a j e
    funext μ
    rw [Pi.add_apply, Pi.add_apply, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  have hnew := fun a e i => new_list_seen σ.miss (E a) (Ts a) (sub a) (sdisj a) s hs (Γ a e)
    (hΓ a e) (fun j => select σ.miss (Ts a j) s (Γ a e) + y a j e)
    (fun j => (hW1s (j, e) a).mono (hE a) le_rfl) i
  simp only [hsel] at hnew
  refine ⟨fun q => Sum.elim (fun ie => W1 ie q.2)
      (Sum.elim (fun o => W2 o q.2) (fun ko => W3 ko q.2)) q.1,
    fun i a => Sum.elim (x a) (Sum.elim (w a) (Sum.elim (fun ko => ws a ko.1 ko.2)
      (fun ke => if ke.1 = i then 0 else y a ke.1 ke.2))), ?_, ?_, ?_, ?_⟩
  · rintro ⟨ie | o | ko, j⟩
    · exact (hW1d ie j).mono (by omega)
    · exact (hW2d o j).mono (by omega)
    · exact hW3d ko j
  · rintro i a (e | o | ko | ke)
    · exact (hxd a e).mono (by omega)
    · exact (hwd a o).mono (by omega)
    · exact hwsd a ko.1 ko.2
    · show DegLE (3 * d) (if ke.1 = i then 0 else y a ke.1 ke.2)
      split_ifs
      · exact DegLE.zero _
      · exact (hyd a ke.1 ke.2).mono (by omega)
  · rintro i a (e | o | ko | ke)
    · exact (hnew a e i).1
    · exact (hW2s o a).mono ((sub a i).trans (hE a)) (Nat.zero_le _)
    · exact (hW3s (ko.1, ko.2) a).mono ((sub a i).trans (hE a)) (Nat.zero_le _)
    · show SeenBy σ.miss (Ts a i) (s - 1) (if ke.1 = i then 0 else y a ke.1 ke.2)
      split_ifs with h
      · exact SeenBy.zero _ _ _
      · exact (hnew a ke.2 i).2 ke.1 h
  · intro a
    have h := step_inclusion σ.val idem β β' ref (Γ a) (x a) (y a) (w a) (wc a) (ws a) (wc' a)
      (fun e => rfl) (fun o => rfl) (fun k o' => rfl)
    refine h.trans (sup_le_sup (DL_le_of_mem ?_) (iSup_mono fun i => DL_mono ?_))
    · rintro f ((⟨k, e, rfl⟩ | ⟨o, rfl⟩) | ⟨k, o', rfl⟩)
      · show eval σ.val (∑ j, v a j • W1 (k, e) j) ∈ _
        rw [map_sum]
        refine Submodule.sum_mem _ fun j _ => ?_
        rw [map_smul]
        exact Submodule.smul_mem _ _ (subset_DL ⟨(Sum.inl (k, e), j), rfl⟩)
      · show eval σ.val (∑ j, v a j • W2 o j) ∈ _
        rw [map_sum]
        refine Submodule.sum_mem _ fun j _ => ?_
        rw [map_smul]
        exact Submodule.smul_mem _ _ (subset_DL ⟨(Sum.inr (Sum.inl o), j), rfl⟩)
      · show eval σ.val (∑ j, v a j • W3 (k, o') j) ∈ _
        rw [map_sum]
        refine Submodule.sum_mem _ fun j _ => ?_
        rw [map_smul]
        exact Submodule.smul_mem _ _ (subset_DL ⟨(Sum.inr (Sum.inr (k, o')), j), rfl⟩)
    · rintro f (((⟨e, rfl⟩ | ⟨o, rfl⟩) | ⟨k, o', rfl⟩) | ⟨k, e, hk, rfl⟩)
      · exact ⟨Sum.inl e, rfl⟩
      · exact ⟨Sum.inr (Sum.inl o), rfl⟩
      · exact ⟨Sum.inr (Sum.inr (Sum.inl (k, o'))), rfl⟩
      · refine ⟨Sum.inr (Sum.inr (Sum.inr (k, e))), ?_⟩
        show eval σ.val (if k = i then 0 else y a k e) = _
        rw [if_neg hk]

/-! ## The induction on the number of misses -/

theorem DL_le_DP_of_mem [Field F] {Ω X P : Type} (view : P → Ω → X) (p : P)
    {S S' : Set (Ω → F)} (h : ∀ f ∈ S, f ∈ DP view p S') : DL S ≤ DP view p S' :=
  fun _ hg ω ω' hr => hg ω ω' fun f hf => h f hf ω ω' hr

/-- "Split each team into `k` subteams": a team with at least `k m` members
contains `k` pairwise disjoint subteams with at least `m` members each
("one may discard surplus players at any split"). -/
theorem split_team [DecidableEq P] (E : Finset P) (K : Type) [Fintype K] (m : ℕ)
    (h : Fintype.card K * m ≤ E.card) :
    ∃ Ts : K → Finset P, (∀ i, Ts i ⊆ E) ∧ (∀ i j, i ≠ j → Disjoint (Ts i) (Ts j)) ∧
      ∀ i, m ≤ (Ts i).card := by
  have hc : Fintype.card (K × Fin m) ≤ Fintype.card E := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    exact h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  refine ⟨fun i => univ.image fun j : Fin m => (f (i, j)).1, ?_, ?_, ?_⟩
  · intro i p hp
    obtain ⟨j, -, rfl⟩ := mem_image.mp hp
    exact (f (i, j)).2
  · intro i j ne
    rw [disjoint_left]
    intro p hp hp'
    obtain ⟨j1, -, e1⟩ := mem_image.mp hp
    obtain ⟨j2, -, e2⟩ := mem_image.mp hp'
    have : f (i, j1) = f (j, j2) := Subtype.ext (e1.trans e2.symm)
    exact ne (congrArg Prod.fst (f.injective this))
  · intro i
    rw [card_image_of_injective]
    · simp
    · intro j1 j2 e
      have : f (i, j1) = f (i, j2) := Subtype.ext e
      exact congrArg Prod.snd (f.injective this)

/-- The length of the common list after `s` steps, for lists of length `lam`,
with `k` subteams, output lengths at most `u * (input length)` and
interpolation vectors of length `L`. -/
def len (L k u : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | s + 1, lam => L * (k * lam + u * lam + k * (u * lam)) +
      k * len L k u s (lam + u * lam + k * (u * lam) + k * lam)

theorem len_mono (L k u : ℕ) : ∀ (s : ℕ) {lam lam' : ℕ}, lam ≤ lam' →
    len L k u s lam ≤ len L k u s lam' := by
  intro s
  induction s with
  | zero => intro _ _ _; exact le_rfl
  | succ s ih =>
    intro lam lam' h
    simp only [len]
    have h1 : lam + u * lam + k * (u * lam) + k * lam ≤
        lam' + u * lam' + k * (u * lam') + k * lam' := by gcongr
    have h2 := ih h1
    gcongr

/-- **Reducing the number of misses: the induction on `s`** (the merge of
one group of lists). Suppose the referee identity is available for all lengths
from `1` to `lamBar`, with at most `kmax` players and output lengths at most
`u` times the input length (`refs`; this stands for Lemma 4.5). Let the lists
`Γ a` have length `|I|` and degree at most `d`, let each of their monomials be
missed by at most `s` members of the team `E a ⊆ T a`, where `|E a| ≥ kmax^s`,
`3^s d Δ ≤ M` and `(1+u+kmax u+kmax)^s |I| ≤ lamBar`. Then there is one common
list `Pl` of at most `len L kmax u s |I|` polynomials of degree at most `3^s d`
with `𝒟(Γ_a) ⊆ 𝒟(Pl) + ∑_p 𝒟(p)` for every `a`. -/
theorem level [Fintype V] [DecidableEq V] [DecidableEq P] [Field F] [CharP F 2]
    {Ω X : Type} [Finite Ω] (σ : Setting Ω X V P F)
    (idem : ∀ a ω, σ.val a ω * σ.val a ω = σ.val a ω)
    {A : Type} [Fintype A] (T : A → Finset P) (disj : ∀ a a', a ≠ a' → Disjoint (T a) (T a'))
    {L : ℕ} (M : ℕ) (v : A → Fin L → F)
    (ind : ∀ B : Finset A, B.card ≤ M → LinearIndependent F (fun a : B => v a))
    (Δ : ℕ) (hΔ : ∀ a, (σ.miss a).card ≤ Δ)
    (kmax u lamBar : ℕ)
    (refs : ∀ (I : Type) [Fintype I], 1 ≤ Fintype.card I → Fintype.card I ≤ lamBar →
      ∃ (K O O' : Type) (_ : Fintype K) (_ : Fintype O) (_ : Fintype O')
        (β : O → I → (K × I) → F) (β' : O' → I → (I ⊕ O) → F),
        Fintype.card K ≤ kmax ∧ Fintype.card O ≤ u * Fintype.card I ∧
        Fintype.card O' ≤ u * Fintype.card I ∧ RefereeIdentity β β') :
    ∀ (s : ℕ) (I : Type) [Fintype I] (d : ℕ) (E : A → Finset P) (Γ : A → I → Poly V F),
      (∀ a, E a ⊆ T a) → (∀ a, kmax ^ s ≤ (E a).card) →
      3 ^ s * d * Δ ≤ M →
      (1 + u + kmax * u + kmax) ^ s * Fintype.card I ≤ lamBar →
      (∀ a e, SeenBy σ.miss (E a) s (Γ a e)) → (∀ a e, DegLE d (Γ a e)) →
      ∃ (ι : Type) (_ : Fintype ι) (Pl : ι → Poly V F),
        Fintype.card ι ≤ len L (kmax) u s (Fintype.card I) ∧
        (∀ j, DegLE (3 ^ s * d) (Pl j)) ∧
        ∀ a, DL (Set.range fun e => eval σ.val (Γ a e)) ≤
          DL (Set.range fun j => eval σ.val (Pl j)) ⊔ ⨆ p, DP σ.view p ∅ := by
  classical
  intro s
  induction s with
  | zero =>
    intro I _ d E Γ hE hcard _ _ hΓ _
    refine ⟨Empty, inferInstance, fun j => j.elim, by simp, fun j => j.elim, fun a => ?_⟩
    obtain ⟨p, hp⟩ := card_pos.mp (lt_of_lt_of_le (by simp) (hcard a))
    refine le_sup_of_le_right (le_trans (DL_le_DP_of_mem σ.view p ?_)
      (le_iSup (fun p => DP σ.view p (∅ : Set (Ω → F))) p))
    rintro f ⟨e, rfl⟩
    exact eval_mem_DP σ p (Γ a e) ((seenBy_zero_iff σ.miss (E a) (Γ a e)).mp (hΓ a e) p hp) _
  | succ s ih =>
    intro I _ d E Γ hE hcard hM hlam hΓ hd
    by_cases hI : Fintype.card I = 0
    · have : IsEmpty I := Fintype.card_eq_zero_iff.mp hI
      refine ⟨Empty, inferInstance, fun j => j.elim, by simp, fun j => j.elim, fun a => ?_⟩
      refine le_sup_of_le_left (DL_mono ?_)
      rintro f ⟨e, -⟩
      exact isEmptyElim e
    · have G1 : 1 ≤ (1 + u + kmax * u + kmax) ^ s := Nat.one_le_pow _ _ (by omega)
      have hlam1 : Fintype.card I ≤ lamBar := by
        refine le_trans ?_ hlam
        exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
      obtain ⟨K, O, O', _, _, _, β, β', hK, hO, hO', ref⟩ := refs I (by omega) hlam1
      have hsplit := fun a => split_team (E a) K (kmax ^ s) (by
        have := hcard a
        rw [pow_succ, mul_comm] at this
        exact (Nat.mul_le_mul_right _ hK).trans this)
      choose Ts sub sdisj scard using hsplit
      have three : 3 * d * Δ ≤ M := by
        refine le_trans ?_ hM
        have : 3 ≤ 3 ^ (s + 1) := by
          calc 3 = 3 ^ 1 := by norm_num
            _ ≤ 3 ^ (s + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        gcongr
      obtain ⟨P0, Γ', hP0, hΓ'd, hΓ's, hinc⟩ := one_step σ idem T disj M v ind Δ hΔ β β' ref E hE
        Ts sub sdisj (s + 1) d (by omega) three Γ hΓ hd
      simp only [Nat.add_sub_cancel] at hΓ's
      have cI' : Fintype.card (I ⊕ O ⊕ (K × O') ⊕ (K × I)) ≤
          Fintype.card I + u * Fintype.card I + kmax * (u * Fintype.card I) +
            kmax * Fintype.card I := by
        simp only [Fintype.card_sum, Fintype.card_prod]
        have a1 : Fintype.card K * Fintype.card O' ≤ kmax * (u * Fintype.card I) :=
          Nat.mul_le_mul hK hO'
        have a2 : Fintype.card K * Fintype.card I ≤ kmax * Fintype.card I :=
          Nat.mul_le_mul_right _ hK
        omega
      have hrec := fun i : K => ih (I ⊕ O ⊕ (K × O') ⊕ (K × I)) (3 * d) (fun a => Ts a i) (Γ' i)
        (fun a => (sub a i).trans (hE a)) (fun a => scard a i)
        (by rw [show 3 ^ s * (3 * d) * Δ = 3 ^ (s + 1) * d * Δ by ring]; exact hM)
        (by
          refine le_trans ?_ hlam
          calc (1 + u + kmax * u + kmax) ^ s *
                Fintype.card (I ⊕ O ⊕ (K × O') ⊕ (K × I))
              ≤ (1 + u + kmax * u + kmax) ^ s *
                (Fintype.card I + u * Fintype.card I + kmax * (u * Fintype.card I) +
                  kmax * Fintype.card I) := Nat.mul_le_mul_left _ cI'
            _ = (1 + u + kmax * u + kmax) ^ (s + 1) * Fintype.card I := by
                ring)
        (fun a e => hΓ's i a e) (fun a e => hΓ'd i a e)
      choose ι' inst' Pl' hc' hd' hi' using hrec
      let _inst : ∀ i, Fintype (ι' i) := inst'
      refine ⟨(((K × I) ⊕ O ⊕ (K × O')) × Fin L) ⊕ (Σ i, ι' i), inferInstance,
        Sum.elim P0 (fun q => Pl' q.1 q.2), ?_, ?_, ?_⟩
      · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin, len]
        have h1 : ∑ i, Fintype.card (ι' i) ≤ kmax *
            len L kmax u s (Fintype.card I + u * Fintype.card I +
              kmax * (u * Fintype.card I) + kmax * Fintype.card I) := by
          calc ∑ i, Fintype.card (ι' i)
              ≤ ∑ _i : K, len L kmax u s (Fintype.card I + u * Fintype.card I +
                  kmax * (u * Fintype.card I) + kmax * Fintype.card I) :=
                sum_le_sum fun i _ => (hc' i).trans (len_mono L _ u s cI')
            _ = Fintype.card K * len L kmax u s (Fintype.card I + u * Fintype.card I +
                  kmax * (u * Fintype.card I) + kmax * Fintype.card I) := by simp
            _ ≤ _ := Nat.mul_le_mul_right _ hK
        have h2 : (Fintype.card K * Fintype.card I +
            (Fintype.card O + Fintype.card K * Fintype.card O')) * L ≤
            L * (kmax * Fintype.card I + u * Fintype.card I +
              kmax * (u * Fintype.card I)) := by
          rw [mul_comm]
          apply Nat.mul_le_mul_left
          have a1 : Fintype.card K * Fintype.card O' ≤ kmax * (u * Fintype.card I) :=
            Nat.mul_le_mul hK hO'
          have a2 : Fintype.card K * Fintype.card I ≤ kmax * Fintype.card I :=
            Nat.mul_le_mul_right _ hK
          omega
        omega
      · rintro (j | ⟨i, j⟩)
        · refine (hP0 j).mono ?_
          rw [pow_succ]
          nlinarith [G1, Nat.one_le_pow s 3 (by norm_num)]
        · have := hd' i j
          rw [show 3 ^ s * (3 * d) = 3 ^ (s + 1) * d by ring] at this
          exact this
      · intro a
        refine (hinc a).trans (sup_le ?_ (iSup_le fun i => (hi' i a).trans
          (sup_le ?_ le_sup_right)))
        · refine le_sup_of_le_left (DL_mono ?_)
          rintro f ⟨j, rfl⟩
          exact ⟨Sum.inl j, rfl⟩
        · refine le_sup_of_le_left (DL_mono ?_)
          rintro f ⟨j, rfl⟩
          exact ⟨Sum.inr ⟨i, j⟩, rfl⟩

/-! ## Rounds -/

/-- Padding a list with zeros to a prescribed length. -/
theorem pad [Fintype V] [Field F] {Ω : Type} (val : V → Ω → F) {ι : Type} [Fintype ι]
    (ℓ d : ℕ) (hc : Fintype.card ι ≤ ℓ) (Pl : ι → Poly V F) (hd : ∀ j, DegLE d (Pl j)) :
    ∃ Pl' : Fin ℓ → Poly V F, (∀ q, DegLE d (Pl' q)) ∧
      DL (Set.range fun j => eval val (Pl j)) ≤ DL (Set.range fun q => eval val (Pl' q)) := by
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ι ≤ Fintype.card (Fin ℓ) by simpa using hc)
  refine ⟨fun q => if h : ∃ j, f j = q then Pl h.choose else 0, ?_, DL_mono ?_⟩
  · intro q
    show DegLE d (if h : ∃ j, f j = q then Pl h.choose else 0)
    split_ifs with h
    · exact hd _
    · exact DegLE.zero _
  · rintro g ⟨j, rfl⟩
    refine ⟨f j, ?_⟩
    have h : ∃ j', f j' = f j := ⟨j, rfl⟩
    show eval val (if h : ∃ j', f j' = f j then Pl h.choose else 0) = _
    rw [dif_pos h, f.injective h.choose_spec]

/-- The hypotheses that stay fixed during all merges: idempotent atoms
(automatic over `𝔽₂`), disjoint teams `T a`, interpolation vectors `v a` any
`M` of which are independent, atoms missed by at most `Δ` players, and the
referee identity for `k = |K|` and all lengths from `1` to `lamBar`, with
output lengths at most `u` times the input length (this last field is the
hypothesis standing for Lemma 4.5). -/
structure MergeCtx [DecidableEq P] [Field F] {Ω X : Type} (σ : Setting Ω X V P F)
    {A : Type} (T : A → Finset P) {L : ℕ} (v : A → Fin L → F) (M Δ : ℕ)
    (kmax u lamBar : ℕ) : Prop where
  idem : ∀ a ω, σ.val a ω * σ.val a ω = σ.val a ω
  disj : ∀ a a', a ≠ a' → Disjoint (T a) (T a')
  ind : ∀ B : Finset A, B.card ≤ M → LinearIndependent F (fun a : B => v a)
  bound : ∀ a, (σ.miss a).card ≤ Δ
  refs : ∀ (I : Type) [Fintype I], 1 ≤ Fintype.card I → Fintype.card I ≤ lamBar →
      ∃ (K O O' : Type) (_ : Fintype K) (_ : Fintype O) (_ : Fintype O')
        (β : O → I → (K × I) → F) (β' : O' → I → (I ⊕ O) → F),
        Fintype.card K ≤ kmax ∧ Fintype.card O ≤ u * Fintype.card I ∧
        Fintype.card O' ≤ u * Fintype.card I ∧ RefereeIdentity β β'

/-- **One round**: every group of lists (indexed by `a`, one group for each
`t : J`, all groups using the same teams) of degree at most `d` and length
`lam` is merged into one list of degree at most `3^s d`, where `s ≥ d Δ`. -/
theorem round [Fintype V] [DecidableEq V] [DecidableEq P] [Field F] [CharP F 2]
    {Ω X : Type} [Finite Ω] {σ : Setting Ω X V P F} {A : Type} [Fintype A] {T : A → Finset P}
    {L : ℕ} {v : A → Fin L → F} {M Δ : ℕ} {kmax u lamBar : ℕ}
    (c : MergeCtx σ T v M Δ kmax u lamBar) (J : Type) (lam s d : ℕ)
    (Γ : J → A → Fin lam → Poly V F)
    (hT : ∀ a, kmax ^ s ≤ (T a).card) (hM : 3 ^ s * d * Δ ≤ M)
    (hlam : (1 + u + kmax * u + kmax) ^ s * lam ≤ lamBar)
    (hd : ∀ t a e, DegLE d (Γ t a e)) (hs : d * Δ ≤ s) :
    ∃ Pl : J → Fin (len L (kmax) u s lam) → Poly V F,
      (∀ t q, DegLE (3 ^ s * d) (Pl t q)) ∧
      ∀ t a, DL (Set.range fun e => eval σ.val (Γ t a e)) ≤
        DL (Set.range fun q => eval σ.val (Pl t q)) ⊔ ⨆ p, DP σ.view p ∅ := by
  have h : ∀ t, ∃ Pl : Fin (len L (kmax) u s lam) → Poly V F,
      (∀ q, DegLE (3 ^ s * d) (Pl q)) ∧
      ∀ a, DL (Set.range fun e => eval σ.val (Γ t a e)) ≤
        DL (Set.range fun q => eval σ.val (Pl q)) ⊔ ⨆ p, DP σ.view p ∅ := by
    intro t
    obtain ⟨ι, _, Pl0, hc, hdeg, hinc⟩ := level σ c.idem T c.disj M v c.ind Δ c.bound kmax u lamBar
      c.refs s (Fin lam) d T (Γ t) (fun a => subset_rfl) hT hM (by simpa using hlam)
      (fun a e => ((hd t a e).seenBy c.bound (T a)).mono subset_rfl hs) (hd t)
    obtain ⟨Pl', hd', hp⟩ := pad σ.val (len L (kmax) u s lam) (3 ^ s * d)
      (by simpa using hc) Pl0 hdeg
    exact ⟨Pl', hd', fun a => (hinc a).trans (sup_le_sup_right hp _)⟩
  choose Pl h1 h2 using h
  exact ⟨Pl, h1, h2⟩

/-- The list length after `h` rounds starting in round `j` with length
`lam`. -/
def lamR (L k u Δ : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, lam => lam
  | h + 1, j, lam => lamR L k u Δ h (j + 1) (len L k u (Dseq Δ j * Δ) lam)

/-- All lengths that occur in `h` rounds starting in round `j` with length
`lam` are at most `lamBar`, the largest length for which the referee identity
is available ("all lengths used are at most `n²`"). -/
def Fits (L k u Δ lamBar : ℕ) : ℕ → ℕ → ℕ → Prop
  | 0, _, _ => True
  | h + 1, j, lam => (1 + u + k * u + k) ^ (Dseq Δ j * Δ) * lam ≤ lamBar ∧
      Fits L k u Δ lamBar h (j + 1) (len L k u (Dseq Δ j * Δ) lam)

/-- **All rounds**: `|A|^h` lists, indexed by `h`-tuples, of degree at most
`D_j` are merged in `h` rounds into one list of degree at most `D_{j+h}`. -/
theorem rounds [Fintype V] [DecidableEq V] [DecidableEq P] [Field F] [CharP F 2]
    {Ω X : Type} [Finite Ω] {σ : Setting Ω X V P F} {A : Type} [Fintype A] {T : A → Finset P}
    {L : ℕ} {v : A → Fin L → F} {M Δ : ℕ} {kmax u lamBar : ℕ}
    (c : MergeCtx σ T v M Δ kmax u lamBar) :
    ∀ (h j lam : ℕ) (Γ : (Fin h → A) → Fin lam → Poly V F),
      (∀ a, ∀ j' < j + h, kmax ^ (Dseq Δ j' * Δ) ≤ (T a).card) →
      Dseq Δ (j + h) * Δ ≤ M → Fits L (kmax) u Δ lamBar h j lam →
      (∀ τ e, DegLE (Dseq Δ j) (Γ τ e)) →
      ∃ Pl : Fin (lamR L (kmax) u Δ h j lam) → Poly V F,
        (∀ q, DegLE (Dseq Δ (j + h)) (Pl q)) ∧
        ∀ τ, DL (Set.range fun e => eval σ.val (Γ τ e)) ≤
          DL (Set.range fun q => eval σ.val (Pl q)) ⊔ ⨆ p, DP σ.view p ∅ := by
  intro h
  induction h with
  | zero =>
    intro j lam Γ _ _ _ hd
    refine ⟨Γ default, fun q => hd default q, fun τ => ?_⟩
    rw [Subsingleton.elim τ default]
    exact le_sup_left
  | succ h ih =>
    intro j lam Γ hT hM hfit hd
    obtain ⟨hfit1, hfit2⟩ := hfit
    have hM1 : 3 ^ (Dseq Δ j * Δ) * Dseq Δ j * Δ ≤ M := by
      refine le_trans ?_ hM
      apply Nat.mul_le_mul_right
      exact Dseq_mono Δ (show j + 1 ≤ j + (h + 1) by omega)
    obtain ⟨Pl1, hdeg1, hinc1⟩ := round c (Fin h → A) lam (Dseq Δ j * Δ) (Dseq Δ j)
      (fun t a => Γ (Fin.cons a t)) (fun a => hT a j (by omega)) hM1 hfit1
      (fun t a e => hd _ e) le_rfl
    obtain ⟨Pl, hdeg, hinc⟩ := ih (j + 1) _ Pl1 (fun a j' hj' => hT a j' (by omega))
      (by rwa [show j + 1 + h = j + (h + 1) by omega]) hfit2 hdeg1
    refine ⟨Pl, fun q => ?_, fun τ => ?_⟩
    · have := hdeg q
      rwa [show j + 1 + h = j + (h + 1) by omega] at this
    · have h1 := hinc1 (Fin.tail τ) (τ 0)
      simp only [Fin.cons_self_tail] at h1
      exact h1.trans (sup_le (hinc (Fin.tail τ)) le_sup_right)

/-- **Lemma 5.1 with explicit parameters**, proved from the referee identity
(field `refs` of `MergeCtx`). There are `|A|` disjoint teams, `h` rounds,
at most `|A|^h` lists of length `lam` and degree at most `1 = D_0`; every team
has at least `kmax^{s_j}` members for each round `j < h`; any `M ≥ D_h Δ`
interpolation vectors are independent; all lengths that occur are at most
`lamBar` (`Fits`); and `S` is a set of more than `D_h Δ` players. Then
`lamR … h 0 lam * |S|` bits `Ψ` can be published (each is the value of a
polynomial seen by its owner) such that `𝒟(Γ_i) ⊆ ∑_p 𝒟(p,Ψ)` for all `i`. -/
theorem splitting_explicit [Fintype V] [DecidableEq V] [DecidableEq P] [Field F] [CharP F 2]
    {Ω X : Type} [Finite Ω] {σ : Setting Ω X V P F} {A : Type} [Fintype A] {T : A → Finset P}
    {L : ℕ} {v : A → Fin L → F} {M Δ : ℕ} {kmax u lamBar : ℕ}
    (c : MergeCtx σ T v M Δ kmax u lamBar) (h lam : ℕ)
    (hT : ∀ a, ∀ j' < h, kmax ^ (Dseq Δ j' * Δ) ≤ (T a).card)
    (hM : Dseq Δ h * Δ ≤ M) (hfit : Fits L (kmax) u Δ lamBar h 0 lam)
    (S : Finset P) (hS : Dseq Δ h * Δ < S.card)
    (I : Type) [Fintype I] (hI : Fintype.card I ≤ Fintype.card A ^ h)
    (Γ : I → Fin lam → Poly V F) (hΓ : ∀ i e, DegLE 1 (Γ i e)) :
    ∃ Ψ : Fin (lamR L (kmax) u Δ h 0 lam) × S → Poly V F,
      (∀ j, Sees σ.miss j.2 (Ψ j)) ∧
      ∀ i, DL (Set.range fun e => eval σ.val (Γ i e)) ≤
        ⨆ p, DP σ.view p (Set.range fun j => eval σ.val (Ψ j)) := by
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Fin h → A) by simpa using hI)
  obtain ⟨Pl, hdeg, hinc⟩ := rounds c h 0 lam
    (fun τ => if hτ : ∃ i, f i = τ then Γ hτ.choose else fun _ => 0)
    (fun a j' hj' => hT a j' (by omega)) (by simpa using hM) hfit
    (fun τ e => by
      show DegLE 1 ((if hτ : ∃ i, f i = τ then Γ hτ.choose else fun _ => 0) e)
      split_ifs with hτ
      · exact hΓ _ e
      · exact DegLE.zero _)
  simp only [Nat.zero_add] at hdeg
  obtain ⟨Ψ, hsee, hΨ⟩ := finishing σ (Dseq Δ h * Δ) S hS Pl (fun q μ hμ =>
    (card_missM_le σ.miss Δ c.bound μ).trans (Nat.mul_le_mul_right _ (hdeg q μ hμ)))
  refine ⟨Ψ, hsee, fun i => hΨ _ ?_⟩
  have h1 := hinc (f i)
  have hi : ∃ i', f i' = f i := ⟨i, rfl⟩
  simp only [dif_pos hi, f.injective hi.choose_spec] at h1
  exact h1

/-! ## Lemma 5.1 over `𝔽₂` with the paper's interpolation vectors -/

/-- **Lemma 5.1 (Simultaneous splitting), explicit form over `𝔽₂`**, with `b`
teams and the interpolation vectors of the paper, of length
`1 + ⌈M_* log₂(b+1)⌉` with `M_* = D_h Δ`, any `M_*` of which are independent.
The hypothesis `refs` stands for Lemma 4.5. -/
theorem splitting_explicit_F2 [Fintype V] [DecidableEq V] [DecidableEq P] {Ω X : Type} [Finite Ω]
    (σ : Setting Ω X V P (ZMod 2)) (Δ : ℕ) (bound : ∀ a, (σ.miss a).card ≤ Δ)
    (b h lam : ℕ) (T : Fin b → Finset P) (disj : ∀ a a', a ≠ a' → Disjoint (T a) (T a'))
    (kmax u lamBar : ℕ)
    (refs : ∀ (I : Type) [Fintype I], 1 ≤ Fintype.card I → Fintype.card I ≤ lamBar →
      ∃ (K O O' : Type) (_ : Fintype K) (_ : Fintype O) (_ : Fintype O')
        (β : O → I → (K × I) → ZMod 2) (β' : O' → I → (I ⊕ O) → ZMod 2),
        Fintype.card K ≤ kmax ∧ Fintype.card O ≤ u * Fintype.card I ∧
        Fintype.card O' ≤ u * Fintype.card I ∧ RefereeIdentity β β')
    (hT : ∀ a, ∀ j' < h, kmax ^ (Dseq Δ j' * Δ) ≤ (T a).card)
    (hfit : Fits (1 + ⌈((Dseq Δ h * Δ : ℕ) : ℝ) * Real.logb 2 ((b : ℝ) + 1)⌉₊)
      (kmax) u Δ lamBar h 0 lam)
    (S : Finset P) (hS : Dseq Δ h * Δ < S.card)
    (I : Type) [Fintype I] (hI : Fintype.card I ≤ b ^ h)
    (Γ : I → Fin lam → Poly V (ZMod 2)) (hΓ : ∀ i e, DegLE 1 (Γ i e)) :
    ∃ Ψ : Fin (lamR (1 + ⌈((Dseq Δ h * Δ : ℕ) : ℝ) * Real.logb 2 ((b : ℝ) + 1)⌉₊)
        (kmax) u Δ h 0 lam) × S → Poly V (ZMod 2),
      (∀ j, Sees σ.miss j.2 (Ψ j)) ∧
      ∀ i, DL (Set.range fun e => eval σ.val (Γ i e)) ≤
        ⨆ p, DP σ.view p (Set.range fun j => eval σ.val (Ψ j)) := by
  obtain ⟨v, hv⟩ := vectors_exist b (Dseq Δ h * Δ) _ (paper_length b (Dseq Δ h * Δ))
  have c : MergeCtx σ T v (Dseq Δ h * Δ) Δ kmax u lamBar :=
    ⟨fun a ω => squareBit _, disj, hv, bound, refs⟩
  exact splitting_explicit c h lam hT le_rfl hfit S hS I (by simpa using hI) Γ hΓ

/-! ## Length bounds -/

/-- The length of the common list of one round is at most
`L * lam * ((k+1)(1+u+ku+k))^s`: "the branching, the length multiplier ... are
all `n^{o(1)}` over constantly many steps". -/
theorem len_le (L k u : ℕ) : ∀ (s lam : ℕ),
    len L k u s lam ≤ L * lam * ((k + 1) * (1 + u + k * u + k)) ^ s := by
  intro s
  induction s with
  | zero => intro lam; simp [len]
  | succ s ih =>
    intro lam
    have hX : 1 ≤ ((k + 1) * (1 + u + k * u + k)) ^ s := Nat.one_le_pow _ _ (by positivity)
    have e : lam + u * lam + k * (u * lam) + k * lam = lam * (1 + u + k * u + k) := by ring
    have h1 : k * lam + u * lam + k * (u * lam) ≤ lam * (1 + u + k * u + k) := by
      rw [← e]
      linarith [Nat.zero_le lam]
    have h2 : L * (k * lam + u * lam + k * (u * lam)) ≤
        L * (lam * (1 + u + k * u + k)) * ((k + 1) * (1 + u + k * u + k)) ^ s :=
      (Nat.mul_le_mul_left _ h1).trans (Nat.le_mul_of_pos_right _ hX)
    have h3 : k * len L k u s (lam + u * lam + k * (u * lam) + k * lam) ≤
        k * (L * (lam * (1 + u + k * u + k)) * ((k + 1) * (1 + u + k * u + k)) ^ s) := by
      rw [e]
      exact Nat.mul_le_mul_left _ (ih _)
    calc len L k u (s + 1) lam
        = L * (k * lam + u * lam + k * (u * lam)) +
          k * len L k u s (lam + u * lam + k * (u * lam) + k * lam) := rfl
      _ ≤ L * (lam * (1 + u + k * u + k)) * ((k + 1) * (1 + u + k * u + k)) ^ s +
          k * (L * (lam * (1 + u + k * u + k)) * ((k + 1) * (1 + u + k * u + k)) ^ s) :=
        Nat.add_le_add h2 h3
      _ = L * lam * ((k + 1) * (1 + u + k * u + k)) ^ (s + 1) := by
        rw [pow_succ]
        ring

theorem lamR_mono (L k u Δ : ℕ) : ∀ (h j : ℕ) {lam lam' : ℕ}, lam ≤ lam' →
    lamR L k u Δ h j lam ≤ lamR L k u Δ h j lam' := by
  intro h
  induction h with
  | zero => intro _ _ _ hl; exact hl
  | succ h ih => intro j lam lam' hl; exact ih (j + 1) (len_mono L k u _ hl)

/-- After `h` rounds the list has length at most
`lam * (L * ((k+1)(1+u+ku+k))^{s})^h`, where `s` bounds all the miss counts
`s_j = D_j Δ` (for instance `s = M_* = D_* Δ`): this is the explicit form of
"one list of length `m n^{o(1)}`". -/
theorem lamR_le (L k u Δ s : ℕ) : ∀ (h j lam : ℕ), Dseq Δ (j + h) * Δ ≤ s →
    lamR L k u Δ h j lam ≤ lam * (L * ((k + 1) * (1 + u + k * u + k)) ^ s) ^ h := by
  intro h
  induction h with
  | zero => intro j lam _; simp [lamR]
  | succ h ih =>
    intro j lam hs
    have hj : Dseq Δ j * Δ ≤ s :=
      (Nat.mul_le_mul_right _ (Dseq_mono Δ (Nat.le_add_right j (h + 1)))).trans hs
    have h1 : len L k u (Dseq Δ j * Δ) lam ≤ lam * (L * ((k + 1) * (1 + u + k * u + k)) ^ s) := by
      calc len L k u (Dseq Δ j * Δ) lam
          ≤ L * lam * ((k + 1) * (1 + u + k * u + k)) ^ (Dseq Δ j * Δ) := len_le L k u _ lam
        _ ≤ L * lam * ((k + 1) * (1 + u + k * u + k)) ^ s :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) hj)
        _ = lam * (L * ((k + 1) * (1 + u + k * u + k)) ^ s) := by ring
    calc lamR L k u Δ (h + 1) j lam
        = lamR L k u Δ h (j + 1) (len L k u (Dseq Δ j * Δ) lam) := rfl
      _ ≤ lamR L k u Δ h (j + 1) (lam * (L * ((k + 1) * (1 + u + k * u + k)) ^ s)) :=
          lamR_mono L k u Δ h (j + 1) h1
      _ ≤ lam * (L * ((k + 1) * (1 + u + k * u + k)) ^ s) *
            (L * ((k + 1) * (1 + u + k * u + k)) ^ s) ^ h :=
          ih (j + 1) _ (by rwa [show j + 1 + h = j + (h + 1) by omega])
      _ = lam * (L * ((k + 1) * (1 + u + k * u + k)) ^ s) ^ (h + 1) := by
          rw [pow_succ]
          ring

theorem len_le_of_le (L k u : ℕ) {s' s : ℕ} (hs : s' ≤ s) (lam : ℕ) :
    len L k u s' lam ≤ lam * (L * ((k + 1) * (1 + u + k * u + k)) ^ s) := by
  calc len L k u s' lam
      ≤ L * lam * ((k + 1) * (1 + u + k * u + k)) ^ s' := len_le L k u _ lam
    _ ≤ L * lam * ((k + 1) * (1 + u + k * u + k)) ^ s :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) hs)
    _ = lam * (L * ((k + 1) * (1 + u + k * u + k)) ^ s) := by ring

/-- "All lengths used are at most `n²`": a sufficient explicit condition for
`Fits`, where `s` bounds all miss counts `s_j`. -/
theorem fits_of_le (L k u Δ lamBar s : ℕ) (hL : 1 ≤ L) : ∀ (h j lam : ℕ),
    Dseq Δ (j + h) * Δ ≤ s →
    (1 + u + k * u + k) ^ s * (lam * (L * ((k + 1) * (1 + u + k * u + k)) ^ s) ^ h) ≤ lamBar →
    Fits L k u Δ lamBar h j lam := by
  intro h
  induction h with
  | zero => intro _ _ _ _; trivial
  | succ h ih =>
    intro j lam hs hle
    have hj : Dseq Δ j * Δ ≤ s :=
      (Nat.mul_le_mul_right _ (Dseq_mono Δ (Nat.le_add_right j (h + 1)))).trans hs
    have hB : 1 ≤ L * ((k + 1) * (1 + u + k * u + k)) ^ s :=
      Nat.mul_pos hL (Nat.pow_pos (by positivity))
    refine ⟨le_trans ?_ hle, ih (j + 1) _ (by rwa [show j + 1 + h = j + (h + 1) by omega])
      (le_trans ?_ hle)⟩
    · calc (1 + u + k * u + k) ^ (Dseq Δ j * Δ) * lam
          ≤ (1 + u + k * u + k) ^ s * lam :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hj)
        _ ≤ (1 + u + k * u + k) ^ s *
              (lam * (L * ((k + 1) * (1 + u + k * u + k)) ^ s) ^ (h + 1)) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos hB))
    · apply Nat.mul_le_mul_left
      calc len L k u (Dseq Δ j * Δ) lam * (L * ((k + 1) * (1 + u + k * u + k)) ^ s) ^ h
          ≤ lam * (L * ((k + 1) * (1 + u + k * u + k)) ^ s) *
              (L * ((k + 1) * (1 + u + k * u + k)) ^ s) ^ h :=
            Nat.mul_le_mul_right _ (len_le_of_le L k u hj lam)
        _ = lam * (L * ((k + 1) * (1 + u + k * u + k)) ^ s) ^ (h + 1) := by
            rw [pow_succ]
            ring

/-- Re-indexing a finite published list by `Fin`. -/
theorem reindex [Fintype V] [DecidableEq P] [Field F] {Ω : Type} (val : V → Ω → F)
    (miss : V → Finset P) {ι : Type} [Fintype ι] (Ψ : ι → Poly V F) (owner : ι → P)
    (hsee : ∀ j, Sees miss (owner j) (Ψ j)) :
    ∃ (Ψ' : Fin (Fintype.card ι) → Poly V F) (owner' : Fin (Fintype.card ι) → P),
      (∀ j, Sees miss (owner' j) (Ψ' j)) ∧
      (Set.range fun j => eval val (Ψ' j)) = Set.range fun q => eval val (Ψ q) := by
  refine ⟨fun j => Ψ ((Fintype.equivFin ι).symm j), fun j => owner ((Fintype.equivFin ι).symm j),
    fun j => hsee _, ?_⟩
  exact (Fintype.equivFin ι).symm.surjective.range_comp fun q => eval val (Ψ q)

/-- **Lemma 5.1 at a fixed `n`, with explicit thresholds.** Here `h = h_*`,
`b = ⌊n^{δ/2}⌋`, `M = M_* = D_* Δ`, `L` is the length of the interpolation
vectors, `k` bounds the number of subteams and `u` the output-to-input ratio
in the referee identity (hypothesis `refs`, standing for Lemma 4.5 at this
`n`). The four "for large `n`" claims of the proof are the hypotheses
`t1` (`b ≥ n^{δ/3}`), `t2` and `t3` (teams of `⌊n^{δ/2}⌋` players suffice, and
there are `M_* + 1` players to publish), and `t4` (all lengths used are at most
`n²`). The conclusion gives at most `m B^h (M_*+1)` published bits. -/
theorem splitting_threshold [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
    {Ω X : Type} [Finite Ω] (σ : Setting Ω X V P (ZMod 2)) (n : ℕ) (A δ : ℝ) (Δ : ℕ)
    (hn : 1 ≤ n) (hδ : 0 < δ) (hQ : (n : ℝ) ^ δ ≤ Fintype.card P)
    (bound : ∀ a, (σ.miss a).card ≤ Δ)
    (h b M L B k u : ℕ) (hh : h = ⌈3 * A / δ⌉₊) (hb : b = ⌊(n : ℝ) ^ (δ / 2)⌋₊)
    (hM : M = Dseq Δ h * Δ) (hL : L = 1 + ⌈(M : ℝ) * Real.logb 2 ((b : ℝ) + 1)⌉₊)
    (hB : B = L * ((k + 1) * (1 + u + k * u + k)) ^ M) (hk : 1 ≤ k)
    (refs : ∀ (I : Type) [Fintype I], 1 ≤ Fintype.card I → Fintype.card I ≤ n ^ 2 →
      ∃ (K O O' : Type) (_ : Fintype K) (_ : Fintype O) (_ : Fintype O')
        (β : O → I → (K × I) → ZMod 2) (β' : O' → I → (I ⊕ O) → ZMod 2),
        Fintype.card K ≤ k ∧ Fintype.card O ≤ u * Fintype.card I ∧
        Fintype.card O' ≤ u * Fintype.card I ∧ RefereeIdentity β β')
    (t1 : 2 ≤ (n : ℝ) ^ (δ / 6)) (t2 : k ^ M ≤ b) (t3 : M + 1 ≤ b)
    (I : Type) [Fintype I] (m : ℕ) (Γ : I → Fin m → Poly V (ZMod 2))
    (hI : (Fintype.card I : ℝ) ≤ (n : ℝ) ^ A) (hΓ : ∀ i e, DegLE 1 (Γ i e))
    (t4 : (1 + u + k * u + k) ^ M * (m * B ^ h) ≤ n ^ 2) :
    ∃ (ℓ : ℕ) (Ψ : Fin ℓ → Poly V (ZMod 2)) (owner : Fin ℓ → P),
      ℓ ≤ m * B ^ h * (M + 1) ∧
      (∀ j, Sees σ.miss (owner j) (Ψ j)) ∧
      ∀ i, DL (Set.range fun e => eval σ.val (Γ i e)) ≤
        ⨆ p, DP σ.view p (Set.range fun j => eval σ.val (Ψ j)) := by
  subst hM hL hB
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hbge : (n : ℝ) ^ (δ / 3) ≤ b := by
    rw [hb]
    exact b_ge n δ n1 hδ t1
  have hIb : Fintype.card I ≤ b ^ h := by
    have := hI.trans (rounds_suffice n A δ b n1 hδ hbge)
    rw [← hh] at this
    exact_mod_cast this
  have hbb : b * b ≤ Fintype.card P := by
    rw [hb]
    exact teams_fit n δ _ n1 hQ
  obtain ⟨T, -, disj, hTc⟩ := split_team (univ : Finset P) (Fin b) b (by simpa using hbb)
  have hS0 : Dseq Δ h * Δ + 1 ≤ (univ : Finset P).card := by
    have b1 : 1 ≤ b := by omega
    calc Dseq Δ h * Δ + 1 ≤ b := t3
      _ ≤ b * b := Nat.le_mul_of_pos_left _ b1
      _ ≤ (univ : Finset P).card := by simpa using hbb
  obtain ⟨S, -, hSc⟩ := exists_subset_card_eq hS0
  have fits := fits_of_le _ k u Δ (n ^ 2) (Dseq Δ h * Δ) (Nat.le_add_right 1 _) h 0 m
    (by simp) t4
  obtain ⟨Ψ, hsee, hinc⟩ := splitting_explicit_F2 σ Δ bound b h m T disj k u (n ^ 2) refs
    (fun a j' hj' =>
      (Nat.pow_le_pow_right hk (Nat.mul_le_mul_right _ (Dseq_mono Δ hj'.le))).trans
        (t2.trans (hTc a)))
    fits S (by omega) I hIb Γ hΓ
  obtain ⟨Ψ', owner', hsee', hrange⟩ := reindex σ.val σ.miss Ψ (fun j => j.2.1) hsee
  refine ⟨_, Ψ', owner', ?_, hsee', fun i => ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, hSc]
    exact Nat.mul_le_mul_right _ (lamR_le _ k u Δ (Dseq Δ h * Δ) h 0 m (by simp))
  · rw [hrange]
    exact hinc i

/-! ## The asymptotic form: Lemma 5.1 from Lemma 4.5 -/

/-- Every positive power of `n` eventually exceeds any constant. -/
theorem ev_pow (C y : ℝ) (hy : 0 < y) : ∃ n₀ : ℕ, ∀ n ≥ n₀, C ≤ (n : ℝ) ^ y := by
  have h := (tendsto_rpow_atTop hy).comp tendsto_natCast_atTop_atTop
  simpa using Filter.eventually_atTop.mp (h.eventually_ge_atTop C)

/-- The length `1 + ⌈M log₂(b+1)⌉` of the interpolation vectors is `n^{o(1)}`:
it is at most `n^y` as soon as `n^{y/2}` exceeds an explicit constant. -/
theorem L_le (n : ℕ) (hn : 1 ≤ n) (M b : ℕ) (δ y : ℝ) (hδ : 0 < δ) (hy : 0 < y)
    (hb : (b : ℝ) ≤ (n : ℝ) ^ (δ / 2))
    (hz : 2 + (M : ℝ) + M * (δ / 2) * (1 / (y / 2 * Real.log 2)) ≤ (n : ℝ) ^ (y / 2)) :
    ((1 + ⌈(M : ℝ) * Real.logb 2 ((b : ℝ) + 1)⌉₊ : ℕ) : ℝ) ≤ (n : ℝ) ^ y := by
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have b0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have zz : (n : ℝ) ^ y = (n : ℝ) ^ (y / 2) * (n : ℝ) ^ (y / 2) := by
    rw [← Real.rpow_add n0]
    congr 1
    ring
  have z1 : 1 ≤ (n : ℝ) ^ (y / 2) := Real.one_le_rpow n1 (by positivity)
  have p1 : 1 ≤ (n : ℝ) ^ (δ / 2) := Real.one_le_rpow n1 (by positivity)
  have hlogn : Real.log n ≤ (n : ℝ) ^ (y / 2) / (y / 2) :=
    Real.log_le_rpow_div n0.le (by positivity)
  have hlogb : Real.logb 2 ((b : ℝ) + 1) ≤ 1 + δ / 2 * Real.logb 2 n := by
    calc Real.logb 2 ((b : ℝ) + 1) ≤ Real.logb 2 (2 * (n : ℝ) ^ (δ / 2)) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
      _ = 1 + δ / 2 * Real.logb 2 n := by
          rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num),
            Real.logb_rpow_eq_mul_logb_of_pos n0]
  have hlogb0 : 0 ≤ Real.logb 2 ((b : ℝ) + 1) := Real.logb_nonneg (by norm_num) (by linarith)
  have hceil := Nat.ceil_lt_add_one (mul_nonneg hM0 hlogb0)
  have hlog2 : Real.logb 2 n ≤ 1 / (y / 2 * Real.log 2) * (n : ℝ) ^ (y / 2) := by
    rw [← Real.log_div_log, div_le_iff₀ l2]
    calc Real.log n ≤ (n : ℝ) ^ (y / 2) / (y / 2) := hlogn
      _ = 1 / (y / 2 * Real.log 2) * (n : ℝ) ^ (y / 2) * Real.log 2 := by field_simp
  have κ0 : 0 ≤ (M : ℝ) * (δ / 2) * (1 / (y / 2 * Real.log 2)) := by positivity
  have h1 : (M : ℝ) * Real.logb 2 ((b : ℝ) + 1) ≤
      M + M * (δ / 2) * (1 / (y / 2 * Real.log 2)) * (n : ℝ) ^ (y / 2) := by
    calc (M : ℝ) * Real.logb 2 ((b : ℝ) + 1) ≤ M * (1 + δ / 2 * Real.logb 2 n) :=
          mul_le_mul_of_nonneg_left hlogb hM0
      _ ≤ M * (1 + δ / 2 * (1 / (y / 2 * Real.log 2) * (n : ℝ) ^ (y / 2))) := by gcongr
      _ = _ := by ring
  have h2 : 2 + (M : ℝ) + M * (δ / 2) * (1 / (y / 2 * Real.log 2)) * (n : ℝ) ^ (y / 2) ≤
      (2 + (M : ℝ) + M * (δ / 2) * (1 / (y / 2 * Real.log 2))) * (n : ℝ) ^ (y / 2) := by
    nlinarith
  have h3 : (2 + (M : ℝ) + M * (δ / 2) * (1 / (y / 2 * Real.log 2))) * (n : ℝ) ^ (y / 2) ≤
      (n : ℝ) ^ (y / 2) * (n : ℝ) ^ (y / 2) := mul_le_mul_of_nonneg_right hz (by linarith)
  push_cast
  rw [zz]
  linarith

/-- The arithmetic behind "for large `n`": if `k, u, L ≤ n^{ε'}` for a small
enough `ε'` and `n` exceeds a few explicit constants, the thresholds of
`splitting_threshold` hold and the number of published bits is at most
`m n^ε`. -/
theorem arithmetic (n : ℕ) (hn : 1 ≤ n) (M h k u L m b : ℕ) (ε' ε δ : ℝ) (hε' : 0 < ε')
    (hk : (k : ℝ) ≤ (n : ℝ) ^ ε') (hu : (u : ℝ) ≤ (n : ℝ) ^ ε') (hL : (L : ℝ) ≤ (n : ℝ) ^ ε')
    (hm : m ≤ n)
    (e1 : ε' * (M : ℝ) ≤ δ / 3) (e2 : ε' * ((2 * M + h + 3 * M * h : ℕ) : ℝ) ≤ 1 / 2)
    (e3 : ε' * ((h + 3 * M * h : ℕ) : ℝ) ≤ ε / 2)
    (hb : (n : ℝ) ^ (δ / 3) ≤ b)
    (c2 : (M : ℝ) + 1 ≤ (n : ℝ) ^ (δ / 3))
    (c4 : (4 : ℝ) ^ M * 8 ^ (M * h) ≤ (n : ℝ) ^ (1 / 2 : ℝ))
    (c5 : ((M : ℝ) + 1) * 8 ^ (M * h) ≤ (n : ℝ) ^ (ε / 2)) :
    k ^ M ≤ b ∧ M + 1 ≤ b ∧
    (1 + u + k * u + k) ^ M * (m * (L * ((k + 1) * (1 + u + k * u + k)) ^ M) ^ h) ≤ n ^ 2 ∧
    ((m * (L * ((k + 1) * (1 + u + k * u + k)) ^ M) ^ h * (M + 1) : ℕ) : ℝ) ≤ m * (n : ℝ) ^ ε := by
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) ≤ n := by linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (n : ℝ) ^ ε' := ⟨_, rfl⟩
  rw [← hx] at hk hu hL
  have x1 : 1 ≤ x := hx ▸ Real.one_le_rpow n1 hε'.le
  have x0 : 0 ≤ x := by linarith
  have xpow : ∀ (c : ℕ) (y : ℝ), ε' * (c : ℝ) ≤ y → x ^ c ≤ (n : ℝ) ^ y := by
    intro c y hc
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul n0]
    exact Real.rpow_le_rpow_of_exponent_le n1 hc
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have u0 : (0 : ℝ) ≤ u := Nat.cast_nonneg u
  have L0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have mn : (m : ℝ) ≤ n := by exact_mod_cast hm
  have ku : (k : ℝ) * u ≤ x * x := mul_le_mul hk hu u0 x0
  have xx : x ≤ x * x := by nlinarith
  have hG : (1 + (u : ℝ) + k * u + k) ≤ 4 * x ^ 2 := by nlinarith
  have G0 : (0 : ℝ) ≤ 1 + (u : ℝ) + k * u + k := by positivity
  have hKG : ((k : ℝ) + 1) * (1 + (u : ℝ) + k * u + k) ≤ 8 * x ^ 3 := by
    calc ((k : ℝ) + 1) * (1 + (u : ℝ) + k * u + k) ≤ (2 * x) * (4 * x ^ 2) :=
          mul_le_mul (by linarith) hG G0 (by linarith)
      _ = 8 * x ^ 3 := by ring
  have hB : (L : ℝ) * (((k : ℝ) + 1) * (1 + (u : ℝ) + k * u + k)) ^ M ≤ x * (8 * x ^ 3) ^ M :=
    mul_le_mul hL (pow_le_pow_left₀ (by positivity) hKG M) (by positivity) x0
  have B0 : (0 : ℝ) ≤ (L : ℝ) * (((k : ℝ) + 1) * (1 + (u : ℝ) + k * u + k)) ^ M := by positivity
  have hBh : ((L : ℝ) * (((k : ℝ) + 1) * (1 + (u : ℝ) + k * u + k)) ^ M) ^ h ≤
      (x * (8 * x ^ 3) ^ M) ^ h := pow_le_pow_left₀ B0 hB h
  have half : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = n := by
    rw [← Real.rpow_add (by linarith)]
    norm_num
  have halfε : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add (by linarith)]
    congr 1
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : ((k ^ M : ℕ) : ℝ) ≤ b := by
      push_cast
      calc (k : ℝ) ^ M ≤ x ^ M := pow_le_pow_left₀ k0 hk M
        _ ≤ (n : ℝ) ^ (δ / 3) := xpow M _ e1
        _ ≤ b := hb
    exact_mod_cast this
  · have : ((M + 1 : ℕ) : ℝ) ≤ b := by
      push_cast
      linarith
    exact_mod_cast this
  · have : (((1 + u + k * u + k) ^ M * (m * (L * ((k + 1) * (1 + u + k * u + k)) ^ M) ^ h) : ℕ) : ℝ)
        ≤ ((n ^ 2 : ℕ) : ℝ) := by
      push_cast
      calc (1 + (u : ℝ) + k * u + k) ^ M *
            (m * ((L : ℝ) * (((k : ℝ) + 1) * (1 + (u : ℝ) + k * u + k)) ^ M) ^ h)
          ≤ (4 * x ^ 2) ^ M * (n * (x * (8 * x ^ 3) ^ M) ^ h) := by
            apply mul_le_mul (pow_le_pow_left₀ G0 hG M) _ (by positivity) (by positivity)
            exact mul_le_mul mn hBh (by positivity) n0
        _ = (4 ^ M * 8 ^ (M * h)) * x ^ (2 * M + h + 3 * M * h) * n := by ring
        _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) * n := by
            apply mul_le_mul_of_nonneg_right _ n0
            exact mul_le_mul c4 (xpow _ _ e2) (by positivity) (by positivity)
        _ = (n : ℝ) ^ 2 := by rw [half]; ring
    exact_mod_cast this
  · push_cast
    calc (m : ℝ) * ((L : ℝ) * (((k : ℝ) + 1) * (1 + (u : ℝ) + k * u + k)) ^ M) ^ h * ((M : ℝ) + 1)
        ≤ m * (x * (8 * x ^ 3) ^ M) ^ h * ((M : ℝ) + 1) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hBh m0
      _ = m * ((((M : ℝ) + 1) * 8 ^ (M * h)) * x ^ (h + 3 * M * h)) := by ring
      _ ≤ m * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) := by
          apply mul_le_mul_of_nonneg_left _ m0
          exact mul_le_mul c5 (xpow _ _ e3) (by positivity) (by positivity)
      _ = m * (n : ℝ) ^ ε := by rw [halfε]

/-- **Lemma 5.1 (Simultaneous splitting) follows from Lemma 4.5.** The only
hypothesis is `RefereeLemma`, the statement of Lemma 4.5. -/
theorem simultaneous_splitting (ref : RefereeLemma) : SimultaneousSplitting := by
  intro A δ Δ ε _ hδ hε
  obtain ⟨h, hh⟩ : ∃ h : ℕ, h = ⌈3 * A / δ⌉₊ := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = Dseq Δ h * Δ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ((2 * M + h + 3 * M * h + M + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have c1 : 1 ≤ c := by
    rw [hc]
    exact_mod_cast (by omega : 1 ≤ 2 * M + h + 3 * M * h + M + 1)
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = min (δ / 3) (min (1 / 2) (ε / 2)) := ⟨_, rfl⟩
  have μ0 : 0 < μ := by
    rw [hμ]
    exact lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hε' : 0 < μ / c := div_pos μ0 (by linarith)
  have key : ∀ t : ℕ, t ≤ 2 * M + h + 3 * M * h + M + 1 → μ / c * (t : ℝ) ≤ μ := by
    intro t ht
    have tc : (t : ℝ) ≤ c := by
      rw [hc]
      exact_mod_cast ht
    calc μ / c * (t : ℝ) ≤ μ / c * c := mul_le_mul_of_nonneg_left tc hε'.le
      _ = μ := div_mul_cancel₀ _ (by linarith)
  have e1 : μ / c * (M : ℝ) ≤ δ / 3 :=
    (key M (by omega)).trans (hμ ▸ min_le_left _ _)
  have e2 : μ / c * ((2 * M + h + 3 * M * h : ℕ) : ℝ) ≤ 1 / 2 :=
    (key _ (by omega)).trans (hμ ▸ (min_le_right _ _).trans (min_le_left _ _))
  have e3 : μ / c * ((h + 3 * M * h : ℕ) : ℝ) ≤ ε / 2 :=
    (key _ (by omega)).trans (hμ ▸ (min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨n1, href⟩ := ref (μ / c / 2) (by positivity)
  obtain ⟨n7, h7⟩ := ev_pow 2 (μ / c / 2) (by positivity)
  obtain ⟨n2, h2⟩ := ev_pow 2 (δ / 6) (by positivity)
  obtain ⟨n3, h3⟩ := ev_pow ((M : ℝ) + 1) (δ / 3) (by positivity)
  obtain ⟨n4, h4⟩ := ev_pow ((4 : ℝ) ^ M * 8 ^ (M * h)) (1 / 2) (by norm_num)
  obtain ⟨n5, h5⟩ := ev_pow (((M : ℝ) + 1) * 8 ^ (M * h)) (ε / 2) (by positivity)
  obtain ⟨n6, h6⟩ := ev_pow (2 + (M : ℝ) + M * (δ / 2) * (1 / (μ / c / 2 * Real.log 2)))
    (μ / c / 2) (by positivity)
  refine ⟨max n1 (max n2 (max n3 (max n4 (max n5 (max n6 (max n7 1)))))), fun n hn => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hn
  obtain ⟨g1, g2, g3, g4, g5, g6, g8, g7⟩ := hn
  intro Ω X V P _ _ _ _ σ hQ bound I _ m Γ hI hm hΓ
  classical
  have nr : (1 : ℝ) ≤ n := by exact_mod_cast g7
  obtain ⟨x2, hx2⟩ : ∃ x2 : ℝ, x2 = (n : ℝ) ^ (μ / c / 2) := ⟨_, rfl⟩
  have x22 : 2 ≤ x2 := hx2 ▸ h7 n g8
  have x2sq : x2 * x2 = (n : ℝ) ^ (μ / c) := by
    rw [hx2, ← Real.rpow_add (by linarith)]
    congr 1
    ring
  obtain ⟨k, hkdef⟩ : ∃ k : ℕ, k = ⌊x2⌋₊ := ⟨_, rfl⟩
  obtain ⟨u, hudef⟩ : ∃ u : ℕ, u = ⌈x2⌉₊ := ⟨_, rfl⟩
  have hk1 : 1 ≤ k := by
    rw [hkdef]
    exact Nat.le_floor (by push_cast; linarith)
  have hk : (k : ℝ) ≤ (n : ℝ) ^ (μ / c) := by
    rw [hkdef, ← x2sq]
    have := Nat.floor_le (show (0 : ℝ) ≤ x2 by linarith)
    nlinarith
  have hu : (u : ℝ) ≤ (n : ℝ) ^ (μ / c) := by
    rw [hudef, ← x2sq]
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ x2 by linarith)
    nlinarith
  have refs : ∀ (I : Type) [Fintype I], 1 ≤ Fintype.card I → Fintype.card I ≤ n ^ 2 →
      ∃ (K O O' : Type) (_ : Fintype K) (_ : Fintype O) (_ : Fintype O')
        (β : O → I → (K × I) → ZMod 2) (β' : O' → I → (I ⊕ O) → ZMod 2),
        Fintype.card K ≤ k ∧ Fintype.card O ≤ u * Fintype.card I ∧
        Fintype.card O' ≤ u * Fintype.card I ∧ RefereeIdentity β β' := by
    intro I _ hI1 hI2
    obtain ⟨K, O, O', iK, iO, iO', β, β', hK, hO, hO', hid⟩ := href n g1 I hI1 hI2
    rw [← hx2] at hK hO hO'
    have up : ∀ t : ℕ, (t : ℝ) ≤ Fintype.card I * x2 → t ≤ u * Fintype.card I := by
      intro t ht
      have : (t : ℝ) ≤ ((u * Fintype.card I : ℕ) : ℝ) := by
        push_cast
        rw [hudef]
        calc (t : ℝ) ≤ Fintype.card I * x2 := ht
          _ ≤ Fintype.card I * (⌈x2⌉₊ : ℝ) :=
              mul_le_mul_of_nonneg_left (Nat.le_ceil x2) (Nat.cast_nonneg _)
          _ = (⌈x2⌉₊ : ℝ) * Fintype.card I := mul_comm _ _
      exact_mod_cast this
    exact ⟨K, O, O', iK, iO, iO', β, β', hkdef ▸ Nat.le_floor hK, up _ hO, up _ hO', hid⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = ⌊(n : ℝ) ^ (δ / 2)⌋₊ := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = 1 + ⌈(M : ℝ) * Real.logb 2 ((b : ℝ) + 1)⌉₊ := ⟨_, rfl⟩
  have hbn : (b : ℝ) ≤ (n : ℝ) ^ (δ / 2) := by
    rw [hb]
    exact Nat.floor_le (Real.rpow_nonneg (by linarith) _)
  have hbge : (n : ℝ) ^ (δ / 3) ≤ b := by
    rw [hb]
    exact b_ge n δ nr hδ (h2 n g2)
  have hLx : (L : ℝ) ≤ (n : ℝ) ^ (μ / c) := by
    rw [hL]
    exact L_le n g7 M b δ (μ / c) hδ hε' hbn (h6 n g6)
  obtain ⟨t2, t3, t4, hfin⟩ := arithmetic n g7 M h k u L m b (μ / c) ε δ hε' hk hu hLx hm e1 e2 e3
    hbge (h3 n g3) (h4 n g4) (h5 n g5)
  obtain ⟨ℓ, Ψ, owner, hℓ, hsee, hinc⟩ := splitting_threshold σ n A δ Δ g7 hδ hQ bound h b M L _
    k u hh hb hM hL rfl hk1 refs (h2 n g2) t2 t3 I m Γ hI hΓ t4
  refine ⟨ℓ, Ψ, owner, le_trans ?_ hfin, hsee, hinc⟩
  exact_mod_cast hℓ

/-! ## A sanity check of the referee identity -/

theorem DL_mul_mem [Field F] {Ω : Type} {S : Set (Ω → F)} {f g : Ω → F}
    (hf : f ∈ DL S) (hg : g ∈ DL S) : f * g ∈ DL S := by
  intro ω ω' hr
  rw [Pi.mul_apply, Pi.mul_apply, hf ω ω' hr, hg ω ω' hr]

theorem const_mem_DL [Field F] {Ω : Type} (S : Set (Ω → F)) (c : F) : (fun _ => c) ∈ DL S :=
  fun _ _ _ => rfl

theorem expand1 (f : ZMod 2 → ZMod 2) (a : ZMod 2) : f a = ∑ a', f a' * (a + (a' + 1)) := by
  have ind : ∀ a a' : ZMod 2, a + (a' + 1) = if a = a' then 1 else 0 := by decide
  simp [ind]

/-- The referee identity is satisfiable in a nontrivial case: for `λ = 1`
(one bit `x` and one bit per player `y_i`), two players, `B(x,y) = x y_1` and
no outputs of `B'`. Indeed `x y_1 y_2 = ζ y_2 + w y_2` with `ζ = w + x y_1`.
This only checks that `RefereeIdentity` has the intended shape; the identity
with near-linear output lengths is Lemma 4.4/4.5 of the paper and is not
proved here. -/
theorem refereeIdentity_unit :
    RefereeIdentity (F := ZMod 2) (I := Unit) (J := Unit) (K := Bool) (O := Unit) (O' := Empty)
      (fun _ _ kj => if kj.1 = true then 1 else 0) (fun o' _ _ => o'.elim) := by
  intro Ω _ x y w ws g hg
  classical
  have hζ : (w () + bilF (fun (_ : Unit) (_ : Unit) (kj : Bool × Unit) =>
      if kj.1 = true then (1 : ZMod 2) else 0) x (fun kj : Bool × Unit => y kj.1 kj.2) ()) =
      w () + x () * y true () := by
    simp [bilF, Fintype.sum_prod_type]
  -- names for the two kinds of spaces
  obtain ⟨S0, hS0⟩ : ∃ S0 : Set (Ω → ZMod 2), S0 = {f | ∃ k j, f = y k j} ∪
      (Set.range fun o => w o + bilF (fun (_ : Unit) (_ : Unit) (kj : Bool × Unit) =>
        if kj.1 = true then (1 : ZMod 2) else 0) x (fun kj : Bool × Unit => y kj.1 kj.2) o) ∪
      {f | ∃ k o', f = ws k o' + bilF (fun (o' : Empty) (_ : Unit) (_ : Unit ⊕ Unit) =>
        (o'.elim : ZMod 2)) (y k) (Sum.elim x w) o'} := ⟨_, rfl⟩
  obtain ⟨S1, hS1⟩ : ∃ S1 : Bool → Set (Ω → ZMod 2), S1 = fun i => Set.range x ∪ Set.range w ∪
      {f | ∃ k o', f = ws k o'} ∪ {f | ∃ k j, k ≠ i ∧ f = y k j} := ⟨_, rfl⟩
  suffices hmain : g ∈ DL S0 ⊔ ⨆ i : Bool, DL (S1 i) by
    subst hS0 hS1
    exact hmain
  have y0 : ∀ k, y k () ∈ DL S0 := fun k =>
    subset_DL (hS0 ▸ Or.inl (Or.inl ⟨k, (), rfl⟩))
  have ζ0 : (w () + x () * y true ()) ∈ DL S0 :=
    subset_DL (hS0 ▸ Or.inl (Or.inr ⟨(), hζ⟩))
  have x1 : ∀ i, x () ∈ DL (S1 i) := fun i =>
    subset_DL (hS1 ▸ Or.inl (Or.inl (Or.inl ⟨(), rfl⟩)))
  have w1 : ∀ i, w () ∈ DL (S1 i) := fun i =>
    subset_DL (hS1 ▸ Or.inl (Or.inl (Or.inr ⟨(), rfl⟩)))
  have y1 : ∀ i k, k ≠ i → y k () ∈ DL (S1 i) := fun i k hk =>
    subset_DL (hS1 ▸ Or.inr ⟨k, (), hk, rfl⟩)
  have in0 : ∀ f, f ∈ DL S0 → f ∈ DL S0 ⊔ ⨆ i : Bool, DL (S1 i) :=
    fun f hf => Submodule.mem_sup_left hf
  have in1 : ∀ (i : Bool) f, f ∈ DL (S1 i) → f ∈ DL S0 ⊔ ⨆ i : Bool, DL (S1 i) :=
    fun i f hf => Submodule.mem_sup_right (Submodule.mem_iSup_of_mem i hf)
  -- the eight monomials
  have m1 : x () * y true () * y false () ∈ DL S0 ⊔ ⨆ i : Bool, DL (S1 i) := by
    have e : x () * y true () * y false () =
        (w () + x () * y true ()) * y false () + w () * y false () := by
      funext ω
      simp only [Pi.add_apply, Pi.mul_apply]
      linear_combination (y false () ω) * (CharTwo.add_self_eq_zero (w () ω)).symm
    rw [e]
    exact Submodule.add_mem _ (in0 _ (DL_mul_mem ζ0 (y0 false)))
      (in1 true _ (DL_mul_mem (w1 true) (y1 true false (by decide))))
  have m2 : x () * y true () ∈ DL S0 ⊔ ⨆ i : Bool, DL (S1 i) :=
    in1 false _ (DL_mul_mem (x1 false) (y1 false true (by decide)))
  have m3 : x () * y false () ∈ DL S0 ⊔ ⨆ i : Bool, DL (S1 i) :=
    in1 true _ (DL_mul_mem (x1 true) (y1 true false (by decide)))
  have m4 : y true () * y false () ∈ DL S0 ⊔ ⨆ i : Bool, DL (S1 i) :=
    in0 _ (DL_mul_mem (y0 true) (y0 false))
  have m5 : x () ∈ DL S0 ⊔ ⨆ i : Bool, DL (S1 i) := in1 true _ (x1 true)
  have m6 : y true () ∈ DL S0 ⊔ ⨆ i : Bool, DL (S1 i) := in0 _ (y0 true)
  have m7 : y false () ∈ DL S0 ⊔ ⨆ i : Bool, DL (S1 i) := in0 _ (y0 false)
  have m8 : (fun _ => (1 : ZMod 2)) ∈ DL S0 ⊔ ⨆ i : Bool, DL (S1 i) :=
    in0 _ (const_mem_DL S0 1)
  have memS : ∀ α β γ : ZMod 2, (fun ω => (x () ω + α) * (y true () ω + β) *
      (y false () ω + γ)) ∈ DL S0 ⊔ ⨆ i : Bool, DL (S1 i) := by
    intro α β γ
    have e : (fun ω => (x () ω + α) * (y true () ω + β) * (y false () ω + γ)) =
        x () * y true () * y false () + γ • (x () * y true ()) + β • (x () * y false ()) +
        α • (y true () * y false ()) + (β * γ) • x () + (α * γ) • y true () +
        (α * β) • y false () + (α * β * γ) • (fun _ => (1 : ZMod 2)) := by
      funext ω
      simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ m1
      (Submodule.smul_mem _ _ m2)) (Submodule.smul_mem _ _ m3)) (Submodule.smul_mem _ _ m4))
      (Submodule.smul_mem _ _ m5)) (Submodule.smul_mem _ _ m6)) (Submodule.smul_mem _ _ m7))
      (Submodule.smul_mem _ _ m8)
  -- `g` is a function of the three bits
  let G : ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2 := fun a b c =>
    if h : ∃ ω, x () ω = a ∧ y true () ω = b ∧ y false () ω = c then g h.choose else 0
  have hG : ∀ ω, g ω = G (x () ω) (y true () ω) (y false () ω) := by
    intro ω
    have h : ∃ ω', x () ω' = x () ω ∧ y true () ω' = y true () ω ∧ y false () ω' = y false () ω :=
      ⟨ω, rfl, rfl, rfl⟩
    show g ω = if h : ∃ ω', x () ω' = x () ω ∧ y true () ω' = y true () ω ∧
      y false () ω' = y false () ω then g h.choose else 0
    rw [dif_pos h]
    apply hg
    rintro f (⟨⟨⟩, rfl⟩ | ⟨k, ⟨⟩, rfl⟩)
    · exact h.choose_spec.1.symm
    · cases k
      · exact h.choose_spec.2.2.symm
      · exact h.choose_spec.2.1.symm
  have eg : g = ∑ a', ∑ b', ∑ c', G a' b' c' • (fun ω => (x () ω + (a' + 1)) *
      (y true () ω + (b' + 1)) * (y false () ω + (c' + 1))) := by
    funext ω
    rw [hG ω, expand1 (fun a => G a (y true () ω) (y false () ω)) (x () ω)]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine sum_congr rfl fun a' _ => ?_
    rw [expand1 (fun b => G a' b (y false () ω)) (y true () ω), sum_mul]
    refine sum_congr rfl fun b' _ => ?_
    rw [expand1 (fun c => G a' b' c) (y false () ω), sum_mul, sum_mul]
    refine sum_congr rfl fun c' _ => ?_
    ring
  rw [eg]
  exact Submodule.sum_mem _ fun a' _ => Submodule.sum_mem _ fun b' _ =>
    Submodule.sum_mem _ fun c' _ => Submodule.smul_mem _ _ (memS _ _ _)

/-! ## `𝒟(p,Ψ)` is the product `𝒟(p) 𝒟(Ψ)` -/

/-- On a finite set, the functions determined by `α_p` and `S` are exactly the
span of the products of a function determined by `α_p` and a function
determined by `S`. So `DP view p S`, defined by "determined by the values",
is the space `𝒟(p,Ψ) = 𝒟(p)𝒟(Ψ)` of the paper (a product of spaces is the span
of the products). -/
theorem DP_eq_span [Field F] {Ω X P : Type} [Finite Ω] (view : P → Ω → X) (p : P)
    (S : Set (Ω → F)) :
    DP view p S = Submodule.span F
      {h | ∃ f ∈ DP view p (∅ : Set (Ω → F)), ∃ g ∈ DL S, h = f * g} := by
  classical
  cases nonempty_fintype Ω
  apply le_antisymm
  · intro h hh
    let C : Ω → Finset Ω := fun ω =>
      univ.filter fun ω' => view p ω = view p ω' ∧ ∀ f ∈ S, f ω = f ω'
    let pick : Finset Ω → Ω → Ω := fun s d => if hs : s.Nonempty then hs.choose else d
    have hCself : ∀ ω, ω ∈ C ω := fun ω => mem_filter.mpr ⟨mem_univ _, rfl, fun _ _ => rfl⟩
    have hpick : ∀ ω, pick (C ω) ω ∈ C ω := by
      intro ω
      have hne : (C ω).Nonempty := ⟨ω, hCself ω⟩
      show (if hs : (C ω).Nonempty then hs.choose else ω) ∈ C ω
      rw [dif_pos hne]
      exact hne.choose_spec
    have hCeq : ∀ ω ω', ω' ∈ C ω → C ω = C ω' := by
      intro ω ω' hω'
      obtain ⟨-, h1, h2⟩ := mem_filter.mp hω'
      ext z
      simp only [C, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨a, b⟩
        exact ⟨h1.symm.trans a, fun f hf => (h2 f hf).symm.trans (b f hf)⟩
      · rintro ⟨a, b⟩
        exact ⟨h1.trans a, fun f hf => (h2 f hf).trans (b f hf)⟩
    have hrep : ∀ ω ω', ω' ∈ C ω → pick (C ω) ω = pick (C ω') ω' := by
      intro ω ω' hω'
      have hne : (C ω).Nonempty := ⟨ω, hCself ω⟩
      have hne' : (C ω').Nonempty := ⟨ω', hCself ω'⟩
      show (if hs : (C ω).Nonempty then hs.choose else ω) =
        (if hs : (C ω').Nonempty then hs.choose else ω')
      rw [dif_pos hne, dif_pos hne']
      have gen : ∀ s t : Finset Ω, s = t → ∀ (hs : s.Nonempty) (ht : t.Nonempty),
          hs.choose = ht.choose := by
        rintro s _ rfl hs ht
        rfl
      exact gen _ _ (hCeq ω ω' hω') hne hne'
    have key : h = ∑ ω₀ ∈ univ.image (fun ω => pick (C ω) ω), h ω₀ •
        ((fun ω => if view p ω₀ = view p ω then (1 : F) else 0) *
          (fun ω => if ∀ f ∈ S, f ω₀ = f ω then (1 : F) else 0)) := by
      funext ω
      rw [Finset.sum_apply, sum_eq_single (pick (C ω) ω)]
      · obtain ⟨-, h1, h2⟩ := mem_filter.mp (hpick ω)
        simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
        rw [if_pos h1.symm, if_pos (fun f hf => (h2 f hf).symm), mul_one, mul_one]
        exact hh ω _ ⟨h1, h2⟩
      · intro ω₀ hω₀ hne
        obtain ⟨ω₁, -, rfl⟩ := mem_image.mp hω₀
        simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
        by_cases h1 : view p (pick (C ω₁) ω₁) = view p ω
        · by_cases h2 : ∀ f ∈ S, f (pick (C ω₁) ω₁) = f ω
          · exfalso
            apply hne
            have hmem : ω ∈ C (pick (C ω₁) ω₁) := mem_filter.mpr ⟨mem_univ _, h1, h2⟩
            have e1 : C ω₁ = C (pick (C ω₁) ω₁) := hCeq ω₁ _ (hpick ω₁)
            have hmem' : ω ∈ C ω₁ := e1 ▸ hmem
            exact hrep ω₁ ω hmem'
          · rw [if_neg h2]
            simp
        · rw [if_neg h1]
          simp
      · intro hnot
        exact absurd (mem_image.mpr ⟨ω, mem_univ _, rfl⟩) hnot
    rw [key]
    refine Submodule.sum_mem _ fun ω₀ _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine ⟨_, ?_, _, ?_, rfl⟩
    · intro ω ω' hr
      show (if view p ω₀ = view p ω then (1 : F) else 0) =
        if view p ω₀ = view p ω' then (1 : F) else 0
      rw [hr.1]
    · intro ω ω' hr
      show (if ∀ f ∈ S, f ω₀ = f ω then (1 : F) else 0) =
        if ∀ f ∈ S, f ω₀ = f ω' then (1 : F) else 0
      have : (∀ f ∈ S, f ω₀ = f ω) ↔ ∀ f ∈ S, f ω₀ = f ω' :=
        ⟨fun a f hf => (a f hf).trans (hr f hf), fun a f hf => (a f hf).trans (hr f hf).symm⟩
      simp only [this]
  · rw [Submodule.span_le]
    rintro h ⟨f, hf, g, hg, rfl⟩ ω ω' hr
    rw [Pi.mul_apply, Pi.mul_apply, hf ω ω' ⟨hr.1, fun _ hx => absurd hx (Set.notMem_empty _)⟩,
      hg ω ω' hr.2]

#print axioms vectors_exist
#print axioms interpolation_paragraph
#print axioms one_step
#print axioms level
#print axioms rounds
#print axioms finishing
#print axioms splitting_explicit
#print axioms splitting_explicit_F2
#print axioms lamR_le
#print axioms splitting_threshold
#print axioms simultaneous_splitting
#print axioms refereeIdentity_unit
#print axioms DP_eq_span

end Splitting
end NC1
