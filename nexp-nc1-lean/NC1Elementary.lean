import NC1
import Mathlib.Tactic.Tauto
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.CharP.Two

/-!
# The elementary route to `NEXP ⊄ NC¹/poly`: further verified ingredients

This file extends `NC1.lean` towards the proof in `NC1-elementary.tex`.
Section numbers refer to that paper. Nothing here changes `NC1.lean`.

* `NC1.Convolution`: the summation step of Section 3, which replaces
  rectangular matrix multiplication by a union convolution.
* `NC1.Slots`: the single-field team lemmas of Section 7.
* `NC1.Decoder`: the decoder identity behind Lemma 4.3.
* `NC1.Interpolation`: the interpolation step of Lemma 5.1.
* `NC1.Elementary`: the logical skeleton of Section 2.3.
-/
noncomputable section
namespace NC1
open Finset

/-! ## Section 3: union convolution -/
namespace Convolution

variable {D Λ R : Type} [DecidableEq D] [Fintype D] [CommRing R]

/-- Union convolution of two arrays indexed by subsets. -/
def conv (A A' : Finset D → R) (C : Finset D) : R :=
  ∑ p ∈ (univ : Finset (Finset D × Finset D)) with p.1 ∪ p.2 = C, A p.1 * A' p.2

/-- The zeta transform of an array indexed by subsets. -/
def zeta (A : Finset D → R) (C : Finset D) : R := ∑ U ∈ C.powerset, A U

/-- The zeta transform turns union convolution into a pointwise product.
This is why all values `conv A A' C` cost only `O(d 2^d)` ring operations. -/
theorem zeta_conv (A A' : Finset D → R) (C : Finset D) :
    zeta (conv A A') C = zeta A C * zeta A' C := by
  unfold zeta conv
  rw [sum_mul_sum, ← sum_product']
  have key : (C.powerset ×ˢ C.powerset : Finset (Finset D × Finset D)) =
      (univ : Finset (Finset D × Finset D)).filter (fun p => p.1 ∪ p.2 ∈ C.powerset) := by
    ext ⟨U, V⟩
    simp [union_subset_iff]
  rw [key]
  rw [← sum_fiberwise_of_maps_to (g := fun p : Finset D × Finset D => p.1 ∪ p.2)
    (t := C.powerset) (fun p hp => (mem_filter.mp hp).2)]
  apply sum_congr rfl
  intro Y hY
  apply sum_congr _ (fun _ _ => rfl)
  ext p
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => ⟨by rw [h]; exact hY, h⟩, fun h => h.2⟩

omit [Fintype D] in
/-- An array is determined by its zeta transform, so the convolution
can be recovered from the pointwise product. -/
theorem zeta_injective {A A' : Finset D → R} (h : ∀ C, zeta A C = zeta A' C) : A = A' := by
  funext C
  induction C using Finset.strongInduction with
  | H C ih =>
    have e := h C
    unfold zeta at e
    rw [← add_sum_erase _ _ (mem_powerset_self C), ← add_sum_erase _ A' (mem_powerset_self C)] at e
    have rest : ∑ U ∈ C.powerset.erase C, A U = ∑ U ∈ C.powerset.erase C, A' U :=
      sum_congr rfl fun U hU => ih U (by
        obtain ⟨ne, sub⟩ := mem_erase.mp hU
        exact (mem_powerset.mp sub).ssubset_of_ne ne)
    rw [rest] at e
    exact add_right_cancel e

/-- Convolution of two point masses. -/
theorem conv_point (X Y C : Finset D) (a b : R) :
    conv (fun U => if X = U then a else 0) (fun V => if Y = V then b else 0) C =
      if X ∪ Y = C then a * b else 0 := by
  unfold conv
  by_cases h : X ∪ Y = C
  · rw [if_pos h, sum_eq_single (X, Y)]
    · simp
    · rintro ⟨U, V⟩ _ ne
      by_cases hU : X = U
      · by_cases hV : Y = V
        · exact (ne (by rw [hU, hV])).elim
        · simp [hV]
      · simp [hU]
    · intro hn
      exact (hn (mem_filter.mpr ⟨mem_univ _, h⟩)).elim
  · rw [if_neg h]
    apply sum_eq_zero
    rintro ⟨U, V⟩ hp
    have huv : U ∪ V = C := (mem_filter.mp hp).2
    by_cases hU : X = U
    · by_cases hV : Y = V
      · subst hU hV; exact (h huv).elim
      · simp [hV]
    · simp [hU]

/-- Convolution is bilinear. -/
theorem conv_sum {ι κ : Type} (s : Finset ι) (t : Finset κ)
    (A : ι → Finset D → R) (A' : κ → Finset D → R) (C : Finset D) :
    conv (fun U => ∑ i ∈ s, A i U) (fun V => ∑ j ∈ t, A' j V) C =
      ∑ i ∈ s, ∑ j ∈ t, conv (A i) (A' j) C := by
  unfold conv
  simp_rw [sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

/-- A selector meets every directed difference of two index sets. -/
def Meets (W : Λ → Finset D) (C : Finset D) : Prop :=
  ∀ l m, l ≠ m → ¬ Disjoint C (W m \ W l)

omit [Fintype D] in
/-- The key observation of Section 3. A selector forces the two indices
to agree. The two parts are then disjoint and determine the selector on
and off the index set. -/
theorem pin (W : Λ → Finset D) {C : Finset D} (hC : Meets W C)
    (C₁ C₂ : Finset D) (l m : Λ) :
    (C₁ ∩ W l) ∪ (C₂ \ W m) = C ↔
      l = m ∧ C₁ ∩ W l = C ∩ W l ∧ C₂ \ W l = C \ W l := by
  constructor
  · intro h
    have lm : l = m := by
      by_contra ne
      apply hC l m ne
      rw [disjoint_left]
      intro a ha hb
      rw [← h] at ha
      rcases mem_union.mp ha with h1 | h2
      · exact (mem_sdiff.mp hb).2 (mem_inter.mp h1).2
      · exact (mem_sdiff.mp h2).2 (mem_sdiff.mp hb).1
    subst lm
    refine ⟨rfl, ?_, ?_⟩
    · ext a
      have := Finset.ext_iff.mp h a
      simp only [mem_union, mem_inter, mem_sdiff] at this ⊢
      tauto
    · ext a
      have := Finset.ext_iff.mp h a
      simp only [mem_union, mem_inter, mem_sdiff] at this ⊢
      tauto
  · rintro ⟨rfl, h1, h2⟩
    rw [h1, h2]
    ext a
    simp only [mem_union, mem_inter, mem_sdiff]
    tauto

omit [Fintype D] in
/-- Equal traces on and off a set force equality. -/
theorem same {W C C₁ : Finset D} (h1 : C₁ ∩ W = C ∩ W) (h2 : C₁ \ W = C \ W) : C₁ = C := by
  ext a
  have p := Finset.ext_iff.mp h1 a
  have q := Finset.ext_iff.mp h2 a
  simp only [mem_inter, mem_sdiff] at p q
  tauto

variable [Fintype Λ] [DecidableEq Λ]

/-- Counting selectors. If all directed differences have at least `t`
elements, all but `|Λ|² 2^(|D| - t)` subsets are selectors. With
`|Λ| = 2^β`, `t = 4β` and `|D| = d` this leaves at least `2^(d-1)`. -/
theorem manySelectors (W : Λ → Finset D) (t : ℕ)
    (far : ∀ l m, l ≠ m → t ≤ (W m \ W l).card) :
    ∃ bad : Finset (Finset D),
      bad.card ≤ Fintype.card Λ * Fintype.card Λ * 2 ^ (Fintype.card D - t) ∧
      ∀ C, C ∉ bad → Meets W C := by
  classical
  let miss : Λ × Λ → Finset (Finset D) := fun p =>
    if p.1 ≠ p.2 then (univ \ (W p.2 \ W p.1)).powerset else ∅
  refine ⟨univ.biUnion miss, ?_, ?_⟩
  · calc (univ.biUnion miss).card ≤ ∑ p : Λ × Λ, (miss p).card := card_biUnion_le
      _ ≤ ∑ _p : Λ × Λ, 2 ^ (Fintype.card D - t) := sum_le_sum fun p _ => by
          dsimp only [miss]
          split_ifs with ne
          · rw [card_powerset, card_univ_sdiff]
            exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (far _ _ ne) _)
          · simp
      _ = Fintype.card Λ * Fintype.card Λ * 2 ^ (Fintype.card D - t) := by
          simp [Fintype.card_prod]
  · intro C hC l m ne dis
    apply hC
    refine mem_biUnion.mpr ⟨(l, m), mem_univ _, ?_⟩
    dsimp only [miss]
    rw [if_pos ne, mem_powerset]
    intro a ha
    exact mem_sdiff.mpr ⟨mem_univ _, fun hb => disjoint_left.mp dis ha hb⟩

/-- The instance used in Section 3: at least half of all subsets of a
`d`-element set are selectors. -/
theorem halfSelectors (W : Λ → Finset D) (β : ℕ) (hβ : 1 ≤ β)
    (size : Fintype.card Λ = 2 ^ β) (hd : 4 * β ≤ Fintype.card D)
    (far : ∀ l m, l ≠ m → 4 * β ≤ (W m \ W l).card) :
    ∃ bad : Finset (Finset D), 2 * bad.card ≤ 2 ^ Fintype.card D ∧
      ∀ C, C ∉ bad → Meets W C := by
  obtain ⟨bad, small, ok⟩ := manySelectors W (4 * β) far
  refine ⟨bad, ?_, ok⟩
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card D = 4 * β + m := ⟨_, (Nat.add_sub_cancel' hd).symm⟩
  rw [size, hm, Nat.add_sub_cancel_left] at small
  rw [hm]
  have two : 2 * (2 ^ β * 2 ^ β) ≤ 2 ^ (4 * β) := by
    have e : 2 * (2 ^ β * 2 ^ β) = 2 ^ (2 * β + 1) := by rw [pow_succ, two_mul β, pow_add]; ring
    rw [e]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc 2 * bad.card ≤ 2 * (2 ^ β * 2 ^ β * 2 ^ m) := Nat.mul_le_mul_left 2 small
    _ = 2 * (2 ^ β * 2 ^ β) * 2 ^ m := by ring
    _ ≤ 2 ^ (4 * β) * 2 ^ m := Nat.mul_le_mul_right _ two
    _ = 2 ^ (4 * β + m) := (pow_add 2 _ _).symm

/-- The first array of Section 3. -/
def left (𝒞 : Finset (Finset D)) (W : Λ → Finset D) (F : Finset D → Λ → R)
    (U : Finset D) : R :=
  ∑ i ∈ (univ : Finset Λ) ×ˢ 𝒞, if i.2 ∩ W i.1 = U then F i.2 i.1 else 0

/-- The second array of Section 3. -/
def right (𝒞 : Finset (Finset D)) (W : Λ → Finset D) (G : Finset D → Λ → R)
    (V : Finset D) : R :=
  ∑ j ∈ (univ : Finset Λ) ×ˢ 𝒞, if j.2 \ W j.1 = V then G j.2 j.1 else 0

/-- The correction subtracted in Section 3, for the selector `C`. -/
def correction (𝒞 : Finset (Finset D)) (W : Λ → Finset D) (F G : Finset D → Λ → R)
    (C : Finset D) : R :=
  ∑ l, ∑ C₁ ∈ 𝒞, ∑ C₂ ∈ 𝒞,
    if C₁ ≠ C₂ ∧ C₁ ∩ W l = C ∩ W l ∧ C₂ \ W l = C \ W l then F C₁ l * G C₂ l else 0

/-- **The summation identity of Section 3.** At a selector, the union
convolution of the two arrays is the wanted sum over the index plus
the correction, which uses the same index in both factors. -/
theorem selector (𝒞 : Finset (Finset D)) (W : Λ → Finset D) (F G : Finset D → Λ → R)
    {C : Finset D} (mem : C ∈ 𝒞) (meet : Meets W C) :
    conv (left 𝒞 W F) (right 𝒞 W G) C =
      (∑ l, F C l * G C l) + correction 𝒞 W F G C := by
  unfold left right
  rw [conv_sum]
  simp_rw [conv_point, pin W meet]
  rw [sum_product]
  unfold correction
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro l _
  -- collapse the second index
  have inner (C₁ : Finset D) :
      (∑ j ∈ (univ : Finset Λ) ×ˢ 𝒞,
        if l = j.1 ∧ C₁ ∩ W l = C ∩ W l ∧ j.2 \ W l = C \ W l
          then F C₁ l * G j.2 j.1 else 0) =
      ∑ C₂ ∈ 𝒞, if C₁ ∩ W l = C ∩ W l ∧ C₂ \ W l = C \ W l
          then F C₁ l * G C₂ l else 0 := by
    rw [sum_product, sum_eq_single l]
    · simp
    · intro m _ ne
      apply sum_eq_zero
      intro C₂ _
      rw [if_neg (fun h => ne h.1.symm)]
    · intro h
      exact (h (mem_univ _)).elim
  simp_rw [inner]
  -- separate equal and distinct selectors
  have split (C₁ C₂ : Finset D) :
      (if C₁ ∩ W l = C ∩ W l ∧ C₂ \ W l = C \ W l then F C₁ l * G C₂ l else 0) =
      (if C₁ = C ∧ C₂ = C then F C l * G C l else 0) +
      (if C₁ ≠ C₂ ∧ C₁ ∩ W l = C ∩ W l ∧ C₂ \ W l = C \ W l
        then F C₁ l * G C₂ l else 0) := by
    by_cases e : C₁ = C₂
    · subst e
      by_cases h : C₁ ∩ W l = C ∩ W l ∧ C₁ \ W l = C \ W l
      · have : C₁ = C := same h.1 h.2
        subst this
        simp
      · have ne : ¬ C₁ = C := fun e => h (by rw [e]; exact ⟨rfl, rfl⟩)
        simp [h, ne]
    · have ne : ¬ (C₁ = C ∧ C₂ = C) := fun h => e (h.1.trans h.2.symm)
      simp [e, ne]
  simp_rw [split, sum_add_distrib]
  congr 1
  rw [sum_eq_single C]
  · rw [sum_eq_single C]
    · simp
    · intro C₂ _ ne
      simp [ne]
    · intro h; exact (h mem).elim
  · intro C₁ _ ne
    apply sum_eq_zero
    intro C₂ _
    simp [ne]
  · intro h; exact (h mem).elim

/-- The output of a node of the recursion: subtracting the correction
from the convolution leaves exactly the sum over the common index. -/
theorem answer (𝒞 : Finset (Finset D)) (W : Λ → Finset D) (F G : Finset D → Λ → R)
    {C : Finset D} (mem : C ∈ 𝒞) (meet : Meets W C) :
    conv (left 𝒞 W F) (right 𝒞 W G) C - correction 𝒞 W F G C = ∑ l, F C l * G C l := by
  rw [selector 𝒞 W F G mem meet, add_sub_cancel_right]

/-- The invariant `s ≥ 1024 K¹⁰ β` passes to the children, which have
half as many words, index length at most `128 β` and at least
`(s - r)/4` omitted positions, where `r < 48 β`. -/
theorem invariant (K s β r : ℕ) (hK : 1 ≤ K) (hr : r ≤ 48 * β)
    (h : 1024 * (2 * K) ^ 10 * β ≤ s) :
    1024 * K ^ 10 * (128 * β) ≤ (s - r) / 4 := by
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 4)]
  have k1 : 1 ≤ K ^ 10 := Nat.one_le_pow _ _ hK
  have e : (2 * K) ^ 10 = 1024 * K ^ 10 := by rw [mul_pow]; norm_num
  rw [e] at h
  have big : 48 * β ≤ 524288 * K ^ 10 * β := by nlinarith
  have : 1024 * K ^ 10 * (128 * β) * 4 + r ≤ s := by nlinarith
  omega

/-- The three families of recursive calls have five times the volume
of their parent. Here the selector has `r` bits and the subsets live
in a set of size `r + 1`. -/
theorem volume (K l r : ℕ) (hK : 1 ≤ K) (hr : r ≤ l) :
    2 ^ ((K - 1) * r) * (2 * 2 ^ (r + 1) + 2 ^ r) * 2 ^ (K * (l - r)) = 5 * 2 ^ (K * l) := by
  have e : 2 * 2 ^ (r + 1) + 2 ^ r = 5 * 2 ^ r := by rw [pow_succ]; ring
  rw [e]
  have expo : (K - 1) * r + r + K * (l - r) = K * l := by
    obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m, l = r + m := ⟨l - r, by omega⟩
    simp only [Nat.add_sub_cancel, Nat.add_sub_cancel_left]
    ring
  calc 2 ^ ((K - 1) * r) * (5 * 2 ^ r) * 2 ^ (K * (l - r))
      = 5 * 2 ^ ((K - 1) * r + r + K * (l - r)) := by rw [pow_add, pow_add]; ring
    _ = 5 * 2 ^ (K * l) := by rw [expo]

end Convolution

/-! ## Section 7: teams over a single field -/
namespace Slots
open Polynomial

variable {K ι : Type} [Field K]

/-- A nonzero tuple of polynomials of degree below `R` has fewer than
`R` common roots. -/
theorem commonRoots [DecidableEq K] (p : ι → K[X]) (R : ℕ) (ne : ∃ i, p i ≠ 0)
    (deg : ∀ i, (p i).natDegree < R) :
    ∃ B : Finset K, B.card < R ∧ ∀ b, (∀ i, (p i).eval b = 0) → b ∈ B := by
  obtain ⟨i, hi⟩ := ne
  refine ⟨(p i).roots.toFinset, ?_, fun b hb => ?_⟩
  · exact lt_of_le_of_lt ((Multiset.toFinset_card_le _).trans (card_roots' _)) (deg i)
  · exact Multiset.mem_toFinset.mpr ((mem_roots hi).mpr (hb i))

/-- Membership of the player `(c, f)` in the team `U_b(S, s)`. A slot
has coordinates `ι`. The label `s i c β` is the polynomial in `Y`
obtained from coordinate `i` at `X = c`, `Z = β`, and similarly `f i β`. -/
def Member (Z : Finset K) (s : ι → K → K → K[X]) (b c : K) (f : ι → K → K[X]) : Prop :=
  ∃ β ∈ Z, (∃ i, f i β - s i c β ≠ 0) ∧ ∀ i, (f i β - s i c β).eval b = 0

/-- A player lies in at most `|Z| (R - 1)` of the teams `U_b(S, s)`. -/
theorem fewTeams (Z : Finset K) (s : ι → K → K → K[X]) (c : K) (f : ι → K → K[X])
    (R : ℕ) (deg : ∀ i β, (f i β - s i c β).natDegree < R) :
    ∃ B : Finset K, B.card ≤ Z.card * (R - 1) ∧ ∀ b, Member Z s b c f → b ∈ B := by
  classical
  have h (β : K) : ∃ B : Finset K, B.card ≤ R - 1 ∧
      ∀ b, (∃ i, f i β - s i c β ≠ 0) → (∀ i, (f i β - s i c β).eval b = 0) → b ∈ B := by
    by_cases ne : ∃ i, f i β - s i c β ≠ 0
    · obtain ⟨B, hB, mem⟩ := commonRoots (fun i => f i β - s i c β) R ne (fun i => deg i β)
      exact ⟨B, by omega, fun b _ z => mem b z⟩
    · exact ⟨∅, by simp, fun b h _ => (ne h).elim⟩
  choose bad small mem using h
  refine ⟨Z.biUnion bad, ?_, ?_⟩
  · calc (Z.biUnion bad).card ≤ ∑ β ∈ Z, (bad β).card := card_biUnion_le
      _ ≤ ∑ _β ∈ Z, (R - 1) := sum_le_sum fun β _ => small β
      _ = Z.card * (R - 1) := by simp
  · rintro b ⟨β, hβ, ne, zero⟩
    exact mem_biUnion.mpr ⟨β, hβ, mem β b ne zero⟩

/-- No team is empty: add `Y - b` to one coordinate of the label. -/
theorem nonempty [DecidableEq ι] (Z : Finset K) (hZ : Z.Nonempty)
    (s : ι → K → K → K[X]) (b c : K) (i₀ : ι) :
    Member Z s b c (fun i β => s i c β + if i = i₀ then X - C b else 0) := by
  obtain ⟨β, hβ⟩ := hZ
  refine ⟨β, hβ, ⟨i₀, ?_⟩, fun i => ?_⟩
  · simp [X_sub_C_ne_zero]
  · by_cases h : i = i₀ <;> simp [h]

/-- A member of a projected team `V_l(β, ζ(X,Y,β))` lies in the team
`U_b(S, ζ')` as soon as the slot difference is nonzero at `(c, β)` and
the key gives agreement at `Y = b`. -/
theorem projected (Z : Finset K) (ζ ζ' : ι → K → K → K[X]) (b c β : K) (hβ : β ∈ Z)
    (f : ι → K → K[X]) (hf : ∀ i, f i β = ζ i c β)
    (ne : ∃ i, ζ i c β - ζ' i c β ≠ 0)
    (key : ∀ i, (ζ i c β).eval b = (ζ' i c β).eval b) :
    Member Z ζ' b c f := by
  obtain ⟨i, hi⟩ := ne
  exact ⟨β, hβ, ⟨i, by rw [hf]; exact hi⟩, fun i => by rw [hf, eval_sub, key, sub_self]⟩

end Slots

/-! ## Section 4: the decoder identity -/
namespace Decoder

variable {μ T : Type} [Fintype μ] [DecidableEq μ]

/-- Decode within radius `e` and output `φ` of the message; output
zero outside all decoding balls. -/
def hat (code : T → μ → Bit) (φ : T → Bit) (e : ℕ) (ξ : μ → Bit) : Bit :=
  open Classical in
  if h : ∃ x, hammingDist ξ (code x) ≤ e then φ h.choose else 0

/-- Codewords are more than `2e` apart. -/
def Separated (code : T → μ → Bit) (e : ℕ) : Prop :=
  ∀ x x', x ≠ x' → 2 * e < hammingDist (code x) (code x')

omit [DecidableEq μ] in
theorem hat_eq {code : T → μ → Bit} {e : ℕ} (sep : Separated code e) (φ : T → Bit)
    {ξ : μ → Bit} {x : T} (hx : hammingDist ξ (code x) ≤ e) : hat code φ e ξ = φ x := by
  classical
  have ex : ∃ x, hammingDist ξ (code x) ≤ e := ⟨x, hx⟩
  unfold hat
  rw [dif_pos ex]
  congr 1
  by_contra ne
  have far := sep _ _ ne
  have tri := hammingDist_triangle (code ex.choose) ξ (code x)
  have near := ex.choose_spec
  rw [hammingDist_comm] at near
  omega

/-- The coefficient of an error pattern `A`: the sum of the decoder
over all strings that agree with the codeword outside `A`. -/
def psi (code : T → μ → Bit) (φ : T → Bit) (e : ℕ) (A : Finset μ) (x : T) : Bit :=
  ∑ ξ : μ → Bit, if ∀ κ ∈ univ \ A, ξ κ = code x κ then hat code φ e ξ else 0

omit [DecidableEq μ] in
private theorem flip_ne (b : Bit) : b + 1 ≠ b := by revert b; decide

omit [DecidableEq μ] in
private theorem flip_flip (b : Bit) : b + 1 + 1 = b := by revert b; decide

/-- No error: the coefficient is the message bit. -/
theorem psi_empty {code : T → μ → Bit} {e : ℕ} (sep : Separated code e) (φ : T → Bit)
    (x : T) : psi code φ e ∅ x = φ x := by
  unfold psi
  rw [sum_eq_single (code x)]
  · rw [if_pos (fun _ _ => rfl)]
    exact hat_eq sep φ (by simp)
  · intro ξ _ ne
    rw [if_neg]
    intro h
    exact ne (funext fun κ => h κ (by simp))
  · intro h; exact (h (mem_univ _)).elim

/-- Few errors: the coefficient vanishes, because the strings that
agree with the codeword outside `A` come in pairs. -/
theorem psi_small {code : T → μ → Bit} {e : ℕ} (sep : Separated code e) (φ : T → Bit)
    (x : T) {A : Finset μ} (ne : A.Nonempty) (small : A.card ≤ e) :
    psi code φ e A x = 0 := by
  obtain ⟨a, ha⟩ := ne
  unfold psi
  have val (ξ : μ → Bit) :
      (if ∀ κ ∈ univ \ A, ξ κ = code x κ then hat code φ e ξ else 0) =
      (if ∀ κ ∈ univ \ A, ξ κ = code x κ then φ x else 0) := by
    split_ifs with h
    · apply hat_eq sep φ
      refine le_trans ?_ small
      unfold hammingDist
      apply card_le_card
      intro κ hκ
      by_contra out
      exact (mem_filter.mp hκ).2 (h κ (by simp [out]))
    · rfl
  simp_rw [val]
  let flip : (μ → Bit) → (μ → Bit) := fun ξ => Function.update ξ a (ξ a + 1)
  have off (ξ : μ → Bit) (κ : μ) (hκ : κ ∈ univ \ A) : flip ξ κ = ξ κ := by
    have : κ ≠ a := fun e => (mem_sdiff.mp hκ).2 (e ▸ ha)
    simp [flip, Function.update_of_ne this]
  apply sum_involution (fun ξ _ => flip ξ)
  · intro ξ _
    have same : (∀ κ ∈ univ \ A, flip ξ κ = code x κ) ↔ (∀ κ ∈ univ \ A, ξ κ = code x κ) :=
      forall₂_congr fun κ hκ => by rw [off ξ κ hκ]
    simp only [same]
    split_ifs
    · exact cancelBit _
    · exact add_zero _
  · intro ξ _ _ eq
    have := congrFun eq a
    simp only [flip, Function.update_self] at this
    exact flip_ne _ this
  · intro ξ _; exact mem_univ _
  · intro ξ _
    funext κ
    by_cases h : κ = a
    · subst h; simp [flip, flip_flip]
    · simp [flip, Function.update_of_ne h]

/-- **The decoder identity** behind Lemma 4.3. Evaluated at the masked
codeword with errors `ε`, the decoder polynomial is the message bit
times all masks, plus terms with more than `e` error factors. -/
theorem identity {code : T → μ → Bit} {e : ℕ} (sep : Separated code e) (φ : T → Bit)
    (x : T) (α ε : μ → Bit) :
    (∑ ξ : μ → Bit, hat code φ e ξ *
        ∏ κ, (ε κ + α κ * (if ξ κ = code x κ then 1 else 0))) =
      φ x * ∏ κ, α κ +
      ∑ A ∈ (univ : Finset (Finset μ)) with e < A.card,
        psi code φ e A x * ((∏ κ ∈ A, ε κ) * ∏ κ ∈ univ \ A, α κ) := by
  have expand (ξ : μ → Bit) :
      (∏ κ, (ε κ + α κ * (if ξ κ = code x κ then 1 else 0))) =
      ∑ A : Finset μ, ((∏ κ ∈ A, ε κ) * ∏ κ ∈ univ \ A, α κ) *
        (if ∀ κ ∈ univ \ A, ξ κ = code x κ then 1 else 0) := by
    rw [prod_add, powerset_univ]
    apply sum_congr rfl
    intro A _
    rw [prod_mul_distrib, prod_boole, mul_assoc]
    congr
  have all : (∑ ξ : μ → Bit, hat code φ e ξ *
        ∏ κ, (ε κ + α κ * (if ξ κ = code x κ then 1 else 0))) =
      ∑ A : Finset μ, psi code φ e A x * ((∏ κ ∈ A, ε κ) * ∏ κ ∈ univ \ A, α κ) := by
    simp_rw [expand, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro A _
    unfold psi
    rw [sum_mul]
    apply sum_congr rfl
    intro ξ _
    split_ifs <;> ring
  rw [all, ← sum_filter_add_sum_filter_not univ (fun A : Finset μ => e < A.card), add_comm]
  congr 1
  rw [sum_eq_single ∅]
  · rw [psi_empty sep]
    simp
  · intro A hA ne
    rw [psi_small sep φ x (nonempty_iff_ne_empty.mpr ne) (by simpa using (mem_filter.mp hA).2),
      zero_mul]
  · intro h
    exact (h (mem_filter.mpr ⟨mem_univ _, by simp⟩)).elim

end Decoder

/-! ## Section 5: interpolation -/
namespace Interpolation

variable {T n A F : Type} [Fintype n] [Field F]

/-- Independent vectors can be given arbitrary inner products with one
vector. -/
theorem solve [Fintype T] (v : T → n → F) (ind : LinearIndependent F v) (c : T → F) :
    ∃ w : n → F, ∀ a, ∑ j, v a j * w j = c a := by
  classical
  have hr : (Matrix.of v).rank = Fintype.card T :=
    LinearIndependent.rank_matrix (M := Matrix.of v) ind
  have top : LinearMap.range (Matrix.of v).mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fintype_fun_eq_card, ← hr, Matrix.rank]
  obtain ⟨w, hw⟩ := LinearMap.range_eq_top.mp top c
  refine ⟨w, fun a => ?_⟩
  have h := congrFun hw a
  rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at h
  exact h

/-- The interpolation step of Lemma 5.1, over any field of
characteristic two. If any `m` of the vectors are independent and at
most `m` teams miss a monomial, one vector `w` cancels its coefficient
`c a` in each of these teams. -/
theorem cancel [CharP F 2] (v : A → n → F) (m : ℕ)
    (ind : ∀ B : Finset A, B.card ≤ m → LinearIndependent F (fun a : B => v a))
    (B : Finset A) (hB : B.card ≤ m) (c : A → F) :
    ∃ w : n → F, ∀ a ∈ B, c a + ∑ j, v a j * w j = 0 := by
  obtain ⟨w, hw⟩ := solve (fun a : B => v a) (ind B hB) (fun a => c a)
  exact ⟨w, fun a ha => by rw [hw ⟨a, ha⟩]; exact CharTwo.add_self_eq_zero _⟩

/-- Publishing the final list of Lemma 5.1: among more players than can
miss a monomial, one sees it. -/
theorem seer {P : Type} [DecidableEq P] (players missers : Finset P)
    (h : missers.card < players.card) : ∃ p ∈ players, p ∉ missers :=
  exists_mem_notMem_of_card_lt_card h

/-- The degree recursion of Lemma 5.1: one step of the merge at most
triples the degree, so `s` steps multiply it by at most `3^s`. -/
theorem degree (step : ℕ → ℕ) (d s : ℕ) (start : step 0 ≤ d)
    (triple : ∀ i < s, step (i + 1) ≤ 3 * step i) : step s ≤ 3 ^ s * d := by
  induction s with
  | zero => simpa using start
  | succ s ih =>
    have h := ih (fun i hi => triple i (by omega))
    have t := triple s (by omega)
    rw [pow_succ]
    nlinarith

end Interpolation

/-! ## Section 2.3: the logical skeleton -/
namespace Elementary

/-- The objects of Section 2.3 for a unary language. -/
structure Setup where
  /-- labelings of the table for `1^h` -/
  Label : ℕ → Type
  /-- families of protocol trees guessed by the machine `N` -/
  Guess : ℕ → Type
  /-- the labeling violates no template -/
  valid : (h : ℕ) → Label h → Prop
  /-- every column has depth at most `a log n` -/
  shallow : (h : ℕ) → Label h → Prop
  /-- the labeling computed by the guessed trees -/
  table : (h : ℕ) → Guess h → Label h
  /-- membership of `1^h` in the hard language -/
  yes : ℕ → Prop

/-- The machine `N` accepts if some guess defines a valid labeling. -/
def Setup.accepts (S : Setup) (h : ℕ) : Prop := ∃ P, S.valid h (S.table h P)

/-- Step 3 of Section 2.3. Given the local encoding (Lemma 2.5),
shallow witnesses (Step 1) and protocols for shallow columns
(Lemma 2.1), the machine `N` decides the language at all large lengths. -/
theorem decides (S : Setup)
    (encode : ∀ h, S.yes h ↔ ∃ w, S.valid h w)
    (easy : ∃ H, ∀ h ≥ H, S.yes h → ∃ w, S.valid h w ∧ S.shallow h w)
    (protocol : ∃ H, ∀ h ≥ H, ∀ w, S.shallow h w → ∃ P, S.table h P = w) :
    ∃ H, ∀ h ≥ H, (S.accepts h ↔ S.yes h) := by
  obtain ⟨H₁, e⟩ := easy
  obtain ⟨H₂, p⟩ := protocol
  refine ⟨H₁ + H₂, fun h hh => ⟨?_, ?_⟩⟩
  · rintro ⟨P, hP⟩
    exact (encode h).mpr ⟨_, hP⟩
  · intro y
    obtain ⟨w, vw, sw⟩ := e h (by omega) y
    obtain ⟨P, rfl⟩ := p h (by omega) w sw
    exact ⟨P, vw⟩

/-- The contrapositive used in the proof of the theorem. The hypothesis
`hard` stands for the time hierarchy: `N` is too fast to decide the
language. The conclusion is that infinitely often every valid labeling
has a column that is not shallow. -/
theorem hardWitnesses (S : Setup)
    (encode : ∀ h, S.yes h ↔ ∃ w, S.valid h w)
    (protocol : ∃ H, ∀ h ≥ H, ∀ w, S.shallow h w → ∃ P, S.table h P = w)
    (hard : ¬ ∃ H, ∀ h ≥ H, (S.accepts h ↔ S.yes h)) :
    ∀ H, ∃ h ≥ H, S.yes h ∧ ∀ w, S.valid h w → ¬ S.shallow h w := by
  intro H
  by_contra no
  apply hard
  apply decides S encode _ protocol
  refine ⟨H, fun h hh y => ?_⟩
  by_contra none
  exact no ⟨h, hh, y, fun w vw sw => none ⟨w, vw, sw⟩⟩

/-- The value of a row address, least significant bit first. -/
def value (z : ℕ → Bool) (n : ℕ) : ℕ := ∑ i ∈ range n, if z i then 2 ^ i else 0

/-- The successor mask of Lemma 2.5. If a row has exactly `j` trailing
ones, flipping its bits `0, …, j` (the mask `2^{j+1} - 1`) adds one. -/
theorem successor (z : ℕ → Bool) (n j : ℕ) (hj : j < n)
    (ones : ∀ i < j, z i = true) (zero : z j = false) :
    value (fun i => if i ≤ j then !z i else z i) n = value z n + 1 := by
  have geom : ∀ k, (∑ i ∈ range k, 2 ^ i) + 1 = 2 ^ k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [sum_range_succ, pow_succ]; omega
  unfold value
  rw [← sum_range_add_sum_Ico _ (show j + 1 ≤ n by omega),
    ← sum_range_add_sum_Ico (fun i => if z i then 2 ^ i else 0) (show j + 1 ≤ n by omega)]
  have high : ∑ i ∈ Ico (j + 1) n, (if (if i ≤ j then !z i else z i) = true then 2 ^ i else 0) =
      ∑ i ∈ Ico (j + 1) n, (if z i then 2 ^ i else 0) :=
    sum_congr rfl fun i hi => by
      have : ¬ i ≤ j := by have := (mem_Ico.mp hi).1; omega
      rw [if_neg this]
  have lowNew : ∑ i ∈ range (j + 1), (if (if i ≤ j then !z i else z i) = true then 2 ^ i else 0) =
      2 ^ j := by
    rw [sum_range_succ, sum_eq_zero, zero_add]
    · simp [zero]
    · intro i hi
      have lt := mem_range.mp hi
      simp [ones i lt, show i ≤ j by omega]
  have lowOld : ∑ i ∈ range (j + 1), (if z i then 2 ^ i else 0) + 1 = 2 ^ j := by
    rw [sum_range_succ, zero, ← geom j]
    simp only [Bool.false_eq_true, if_false, add_zero]
    congr 1
    exact sum_congr rfl fun i hi => by rw [ones i (mem_range.mp hi), if_pos rfl]
  rw [high, lowNew]
  omega

/-- The majority bound of the appendix: `4(a+1)` trials with error
`1/10` leave error below `2^{-a}`. -/
theorem majority (a : ℕ) : 2 ^ (4 * (a + 1)) * 2 ^ a < 10 ^ (2 * (a + 1)) := by
  have e1 : 2 ^ (4 * (a + 1)) = 16 ^ (a + 1) := by rw [pow_mul]; norm_num
  have e2 : 10 ^ (2 * (a + 1)) = 100 ^ (a + 1) := by rw [pow_mul]; norm_num
  have le : 2 ^ a ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have lt : 32 ^ (a + 1) < 100 ^ (a + 1) := Nat.pow_lt_pow_left (by decide) (by omega)
  have e3 : 16 ^ (a + 1) * 2 ^ (a + 1) = 32 ^ (a + 1) := by rw [← mul_pow]; norm_num
  calc 2 ^ (4 * (a + 1)) * 2 ^ a ≤ 16 ^ (a + 1) * 2 ^ (a + 1) := by
        rw [e1]; exact Nat.mul_le_mul_left _ le
    _ = 32 ^ (a + 1) := e3
    _ < 100 ^ (a + 1) := lt
    _ = 10 ^ (2 * (a + 1)) := e2.symm

end Elementary
end NC1
end

#print axioms NC1.Convolution.zeta_conv
#print axioms NC1.Convolution.zeta_injective
#print axioms NC1.Convolution.selector
#print axioms NC1.Convolution.answer
#print axioms NC1.Convolution.halfSelectors
#print axioms NC1.Convolution.invariant
#print axioms NC1.Convolution.volume
#print axioms NC1.Slots.fewTeams
#print axioms NC1.Slots.nonempty
#print axioms NC1.Slots.projected
#print axioms NC1.Decoder.identity
#print axioms NC1.Interpolation.cancel
#print axioms NC1.Interpolation.seer
#print axioms NC1.Interpolation.degree
#print axioms NC1.Elementary.decides
#print axioms NC1.Elementary.hardWitnesses
#print axioms NC1.Elementary.successor
#print axioms NC1.Elementary.majority
