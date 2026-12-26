import NC1Elementary
import Mathlib.Order.MinMax
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Rat.Floor
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# The classical ingredients of `NC1-elementary.tex`

Section and lemma numbers refer to that paper. Nothing here changes
`NC1.lean` or `NC1Elementary.lean`.

* `NC1.Sorting`: the sorting network of Lemma 2.5, its stages, the proof
  that it sorts every input and preserves the records, and the zero-one
  principle.
* `NC1.Templates`: the templates of a gate and the guards of Lemma 2.5.
* `NC1.Memory`: the memory check of Lemma 2.5 on the sorted access log,
  and the sorted check of the simulation on tapes.
* `NC1.Hierarchy`: the delayed diagonalization of Lemma 2.3 over an
  abstract machine model.
* `NC1.Timing`: the arithmetic of Section 2.3.
* `NC1.EasyWitness`: ingredients of the proof of Lemma 2.4.
* `NC1.Skeleton`: the logical skeleton of the proof of Theorem 1.1.
-/
noncomputable section
namespace NC1
open Finset

/-! ## Lemma 2.5: the bitonic sorting network -/
namespace Sorting

variable {α β : Type} [LinearOrder α] [LinearOrder β]

/-- The partner of wire `z` at a stage with mask `2^j`: the wire `z ⊕ 2^j`. -/
def flip (j z : ℕ) : ℕ := z ^^^ 2 ^ j

/-- One stage of the network with mask `2^j`. Wire `z` reads the previous
stage at `z` and `z ⊕ 2^j`. Bit `j` of `z` identifies the half, and `dir z`
is the direction of the block of `z` (`false` is ascending). In an
ascending block the wire with bit `j` equal to zero keeps the smaller key. -/
def stage (dir : ℕ → Bool) (j : ℕ) (f : ℕ → α) (z : ℕ) : α :=
  if z.testBit j = dir z then min (f z) (f (flip j z)) else max (f z) (f (flip j z))

/-- The merge of blocks of size `2^j`: the stages with masks
`2^{j-1}, …, 2, 1`, in this order. -/
def mergeTo (dir : ℕ → Bool) : ℕ → (ℕ → α) → ℕ → α
  | 0, f => f
  | j + 1, f => mergeTo dir j (stage dir j f)

/-- The direction of the block of `z` while sorting blocks of size `2^a` in
a network on `2^n` wires: bit `a` of `z`, with bit `n` set to zero. -/
def dirOf (n a z : ℕ) : Bool := decide (a < n) && z.testBit a

/-- Sort blocks of size `2^a` for `a = 1, …, a`. -/
def sortTo (n : ℕ) : ℕ → (ℕ → α) → ℕ → α
  | 0, f => f
  | a + 1, f => mergeTo (dirOf n (a + 1)) (a + 1) (sortTo n a f)

/-- The sorting network of Lemma 2.5 on the wires `0, …, 2^n - 1`. -/
def network (n : ℕ) (f : ℕ → α) : ℕ → α := sortTo n n f

/-! ### The list of stages -/

/-- The mask exponents `j - 1, …, 1, 0` of a merge. -/
def masks : ℕ → List ℕ
  | 0 => []
  | j + 1 => j :: masks j

/-- The stages `(a, j)` of the network, in order: `a` is the block
exponent and `2^j` is the mask. -/
def stagesTo : ℕ → List (ℕ × ℕ)
  | 0 => []
  | a + 1 => stagesTo a ++ (masks (a + 1)).map fun j => (a + 1, j)

/-- Run a list of stages. -/
def run (n : ℕ) (l : List (ℕ × ℕ)) (f : ℕ → α) : ℕ → α :=
  l.foldl (fun g p => stage (dirOf n p.1) p.2 g) f

theorem mergeTo_eq (dir : ℕ → Bool) : ∀ (j : ℕ) (f : ℕ → α),
    mergeTo dir j f = (masks j).foldl (fun g i => stage dir i g) f
  | 0, _ => rfl
  | j + 1, f => by
    show mergeTo dir j (stage dir j f) = _
    rw [mergeTo_eq dir j]
    rfl

theorem sortTo_eq (n : ℕ) : ∀ (a : ℕ) (f : ℕ → α), sortTo n a f = run n (stagesTo a) f
  | 0, _ => rfl
  | a + 1, f => by
    show mergeTo (dirOf n (a + 1)) (a + 1) (sortTo n a f) =
      (stagesTo a ++ (masks (a + 1)).map fun j => (a + 1, j)).foldl _ f
    rw [List.foldl_append, List.foldl_map, mergeTo_eq, sortTo_eq n a f]
    rfl

/-- The network is the composition of its stages. -/
theorem network_eq (n : ℕ) (f : ℕ → α) : network n f = run n (stagesTo n) f :=
  sortTo_eq n n f

theorem masks_length : ∀ j, (masks j).length = j
  | 0 => rfl
  | j + 1 => by show (masks j).length + 1 = j + 1; rw [masks_length j]

/-- The network on `2^n` wires has `n(n+1)/2` stages. -/
theorem stages_length (n : ℕ) : 2 * (stagesTo n).length = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show 2 * (stagesTo n ++ (masks (n + 1)).map fun j => (n + 1, j)).length = _
    rw [List.length_append, List.length_map, masks_length, Nat.mul_add, ih]
    ring

/-- Every stage `(a, j)` has `1 ≤ a ≤ n` and `j < a`: the masks are
`2^{a-1}, …, 1`. -/
theorem stages_mem (n a j : ℕ) (h : (a, j) ∈ stagesTo n) : 1 ≤ a ∧ a ≤ n ∧ j < a := by
  have mm : ∀ k i, i ∈ masks k → i < k := by
    intro k
    induction k with
    | zero => intro i hi; cases hi
    | succ k ih =>
      intro i hi
      rcases List.mem_cons.mp hi with rfl | h'
      · omega
      · have := ih i h'; omega
  induction n with
  | zero => cases h
  | succ n ih =>
    rcases List.mem_append.mp h with h' | h'
    · have := ih h'; omega
    · obtain ⟨i, hi, e⟩ := List.mem_map.mp h'
      have := mm _ _ hi
      cases e
      omega

example : stagesTo 3 = [(1, 0), (2, 1), (2, 0), (3, 2), (3, 1), (3, 0)] := rfl

/-! ### Addresses -/

theorem pw (j : ℕ) : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ, Nat.mul_comm]

theorem es0 (B j : ℕ) : 2 * B * 2 ^ j = B * 2 ^ (j + 1) := by rw [pw]; ring

theorem es1 (B j : ℕ) : (2 * B + 1) * 2 ^ j = B * 2 ^ (j + 1) + 2 ^ j := by rw [pw]; ring

theorem tb (B j i : ℕ) (hi : i < 2 ^ j) :
    (B * 2 ^ j + i).testBit j = decide (B % 2 = 1) := by
  have pos : 0 < 2 ^ j := Nat.two_pow_pos j
  have e : (B * 2 ^ j + i) / 2 ^ j = B := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt hi, Nat.zero_add]
  rw [Nat.testBit_eq_decide_div_mod_eq, e]

theorem tb_lo (B j i : ℕ) (hi : i < 2 ^ j) : (B * 2 ^ (j + 1) + i).testBit j = false := by
  rw [← es0, tb _ _ _ hi]
  exact decide_eq_false (by omega)

theorem tb_hi (B j i : ℕ) (hi : i < 2 ^ j) :
    (B * 2 ^ (j + 1) + (2 ^ j + i)).testBit j = true := by
  rw [← Nat.add_assoc, ← es1, tb _ _ _ hi]
  exact decide_eq_true (by omega)

theorem flip_lo (B j i : ℕ) (hi : i < 2 ^ j) :
    flip j (B * 2 ^ (j + 1) + i) = B * 2 ^ (j + 1) + (2 ^ j + i) := by
  have hi' : i < 2 ^ (j + 1) := by have := pw j; omega
  have hi2 : 2 ^ j + i < 2 ^ (j + 1) := by have := pw j; omega
  unfold flip
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor, Nat.testBit_two_pow, Nat.mul_comm B,
    Nat.testBit_two_pow_mul_add B hi' k, Nat.testBit_two_pow_mul_add B hi2 k]
  by_cases c : k < j + 1
  · rw [if_pos c, if_pos c]
    by_cases e : j = k
    · subst e
      rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hi]
      simp
    · rw [Nat.testBit_two_pow_add_gt (show k < j by omega) i]
      simp [e]
  · rw [if_neg c, if_neg c]
    have : ¬ j = k := by omega
    simp [this]

theorem flip_flip (j z : ℕ) : flip j (flip j z) = z := by
  unfold flip
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem flip_hi (B j i : ℕ) (hi : i < 2 ^ j) :
    flip j (B * 2 ^ (j + 1) + (2 ^ j + i)) = B * 2 ^ (j + 1) + i := by
  rw [← flip_lo B j i hi, flip_flip]

/-! ### Values of a stage on a block -/

theorem stage_const (dir : ℕ → Bool) (j : ℕ) (g : ℕ → α) (z : ℕ) (c : α)
    (h1 : g z = c) (h2 : g (flip j z) = c) : stage dir j g z = c := by
  unfold stage
  rw [h1, h2]
  split <;> simp

theorem stage_lo (dir : ℕ → Bool) (j : ℕ) (g : ℕ → α) (B i : ℕ) (hi : i < 2 ^ j)
    (d : dir (B * 2 ^ (j + 1) + i) = false) :
    stage dir j g (B * 2 ^ (j + 1) + i) =
      min (g (B * 2 ^ (j + 1) + i)) (g (B * 2 ^ (j + 1) + (2 ^ j + i))) := by
  unfold stage
  rw [flip_lo B j i hi, tb_lo B j i hi, d, if_pos rfl]

theorem stage_hi (dir : ℕ → Bool) (j : ℕ) (g : ℕ → α) (B i : ℕ) (hi : i < 2 ^ j)
    (d : dir (B * 2 ^ (j + 1) + (2 ^ j + i)) = false) :
    stage dir j g (B * 2 ^ (j + 1) + (2 ^ j + i)) =
      max (g (B * 2 ^ (j + 1) + (2 ^ j + i))) (g (B * 2 ^ (j + 1) + i)) := by
  unfold stage
  rw [flip_hi B j i hi, tb_hi B j i hi, d, if_neg (show ¬ (true = false) by decide)]

/-- A merge keeps a block constant if it is constant. -/
theorem mergeTo_const (dir : ℕ → Bool) (c : α) : ∀ (j : ℕ) (g : ℕ → α) (B : ℕ),
    (∀ i < 2 ^ j, g (B * 2 ^ j + i) = c) → ∀ i < 2 ^ j, mergeTo dir j g (B * 2 ^ j + i) = c := by
  intro j
  induction j with
  | zero => intro g B h i hi; exact h i hi
  | succ j ih =>
    intro g B h i hi
    have p := pw j
    have lo : ∀ i < 2 ^ j, stage dir j g (B * 2 ^ (j + 1) + i) = c := fun i hi =>
      stage_const dir j g _ c (h i (by omega))
        (by rw [flip_lo B j i hi]; exact h _ (by omega))
    have hi' : ∀ i < 2 ^ j, stage dir j g (B * 2 ^ (j + 1) + 2 ^ j + i) = c := fun i hi => by
      rw [Nat.add_assoc]
      exact stage_const dir j g _ c (h _ (by omega))
        (by rw [flip_hi B j i hi]; exact h _ (by omega))
    have r0 := ih (stage dir j g) (2 * B) (by rw [es0]; exact lo)
    have r1 := ih (stage dir j g) (2 * B + 1) (by rw [es1]; exact hi')
    rw [es0] at r0
    rw [es1] at r1
    show mergeTo dir j (stage dir j g) (B * 2 ^ (j + 1) + i) = c
    by_cases c1 : i < 2 ^ j
    · exact r0 i c1
    · obtain ⟨k, rfl⟩ : ∃ k, i = 2 ^ j + k := ⟨i - 2 ^ j, by omega⟩
      rw [← Nat.add_assoc]
      exact r1 k (by omega)

/-! ### Thresholded keys -/

theorem min_true {x y : Bool} : min x y = true ↔ x = true ∧ y = true := by
  cases x <;> cases y <;> decide

theorem max_true {x y : Bool} : max x y = true ↔ x = true ∨ y = true := by
  cases x <;> cases y <;> decide

/-- The block of `N` wires starting at `s` is sorted in ascending order. -/
def Asc (g : ℕ → Bool) (s N : ℕ) : Prop := ∃ p, p ≤ N ∧ ∀ i < N, (g (s + i) = true ↔ p ≤ i)

/-- The block of `N` wires starting at `s` is sorted in descending order. -/
def Desc (g : ℕ → Bool) (s N : ℕ) : Prop := ∃ q, q ≤ N ∧ ∀ i < N, (g (s + i) = true ↔ i < q)

/-- On the block of `N` wires starting at `s` the ones, or the zeros, form
an interval. This says that the ones form a cyclic interval. -/
def Bitonic (g : ℕ → Bool) (s N : ℕ) : Prop :=
  ∃ p q, p ≤ q ∧ q ≤ N ∧
    ((∀ i < N, (g (s + i) = true ↔ p ≤ i ∧ i < q)) ∨
     (∀ i < N, (g (s + i) = false ↔ p ≤ i ∧ i < q)))

theorem asc_one (g : ℕ → Bool) (s : ℕ) : Asc g s 1 := by
  cases h : g (s + 0) with
  | false =>
    refine ⟨1, le_rfl, fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    rw [h]
    decide
  | true =>
    refine ⟨0, Nat.zero_le _, fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    rw [h]
    decide

theorem desc_one (g : ℕ → Bool) (s : ℕ) : Desc g s 1 := by
  cases h : g (s + 0) with
  | false =>
    refine ⟨0, Nat.zero_le _, fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    rw [h]
    decide
  | true =>
    refine ⟨1, le_rfl, fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    rw [h]
    decide

/-- The first step of an ascending merge on thresholded keys. Compare
opposite wires of a block of size `2m` whose ones form a cyclic interval,
keeping the smaller key in the first half. Then both halves are again
cyclic intervals, and the first half is zero or the second half is one. -/
theorem cleaner (g g' : ℕ → Bool) (s m : ℕ)
    (lo : ∀ i < m, (g' (s + i) = true ↔ g (s + i) = true ∧ g (s + (m + i)) = true))
    (hi : ∀ i < m, (g' (s + m + i) = true ↔ g (s + i) = true ∨ g (s + (m + i)) = true))
    (bit : Bitonic g s (2 * m)) :
    Bitonic g' s m ∧ Bitonic g' (s + m) m ∧
      ((∀ i < m, g' (s + i) = false) ∨ (∀ i < m, g' (s + m + i) = true)) := by
  obtain ⟨p, q, hpq, hq, h | h⟩ := bit
  · have A : ∀ i < m, (g' (s + i) = true ↔ (p ≤ i ∧ i < q) ∧ (p ≤ m + i ∧ m + i < q)) := by
      intro i hi'
      rw [lo i hi', h i (by omega), h (m + i) (by omega)]
    have B : ∀ i < m, (g' (s + m + i) = true ↔ (p ≤ i ∧ i < q) ∨ (p ≤ m + i ∧ m + i < q)) := by
      intro i hi'
      rw [hi i hi', h i (by omega), h (m + i) (by omega)]
    by_cases c : q ≤ p + m
    · have z : ∀ i < m, g' (s + i) = false := by
        intro i hi'
        rw [Bool.eq_false_iff, ne_eq, A i hi']
        omega
      refine ⟨⟨0, 0, le_rfl, Nat.zero_le _, Or.inl fun i hi' => ?_⟩, ?_, Or.inl z⟩
      · rw [A i hi']; omega
      · by_cases c1 : q ≤ m
        · exact ⟨p, q, hpq, c1, Or.inl fun i hi' => by rw [B i hi']; omega⟩
        · by_cases c2 : m ≤ p
          · exact ⟨p - m, q - m, by omega, by omega, Or.inl fun i hi' => by
              rw [B i hi']; omega⟩
          · exact ⟨q - m, p, by omega, by omega, Or.inr fun i hi' => by
              rw [Bool.eq_false_iff, ne_eq, B i hi']; omega⟩
    · have o : ∀ i < m, g' (s + m + i) = true := by
        intro i hi'
        rw [B i hi']
        omega
      refine ⟨⟨p, q - m, by omega, by omega, Or.inl fun i hi' => ?_⟩,
        ⟨0, m, Nat.zero_le _, le_rfl, Or.inl fun i hi' =>
          ⟨fun _ => ⟨Nat.zero_le _, hi'⟩, fun _ => o i hi'⟩⟩, Or.inr o⟩
      rw [A i hi']; omega
  · have h' : ∀ i < 2 * m, (g (s + i) = true ↔ ¬ (p ≤ i ∧ i < q)) := by
      intro i hi'
      rw [← h i hi', Bool.not_eq_false]
    have A : ∀ i < m,
        (g' (s + i) = true ↔ ¬ (p ≤ i ∧ i < q) ∧ ¬ (p ≤ m + i ∧ m + i < q)) := by
      intro i hi'
      rw [lo i hi', h' i (by omega), h' (m + i) (by omega)]
    have B : ∀ i < m,
        (g' (s + m + i) = true ↔ ¬ (p ≤ i ∧ i < q) ∨ ¬ (p ≤ m + i ∧ m + i < q)) := by
      intro i hi'
      rw [hi i hi', h' i (by omega), h' (m + i) (by omega)]
    by_cases c : q ≤ p + m
    · have o : ∀ i < m, g' (s + m + i) = true := by
        intro i hi'
        rw [B i hi']
        omega
      refine ⟨?_, ⟨0, m, Nat.zero_le _, le_rfl, Or.inl fun i hi' =>
          ⟨fun _ => ⟨Nat.zero_le _, hi'⟩, fun _ => o i hi'⟩⟩, Or.inr o⟩
      by_cases c1 : q ≤ m
      · exact ⟨p, q, hpq, c1, Or.inr fun i hi' => by
          rw [Bool.eq_false_iff, ne_eq, A i hi']; omega⟩
      · by_cases c2 : m ≤ p
        · exact ⟨p - m, q - m, by omega, by omega, Or.inr fun i hi' => by
            rw [Bool.eq_false_iff, ne_eq, A i hi']; omega⟩
        · exact ⟨q - m, p, by omega, by omega, Or.inl fun i hi' => by
            rw [A i hi']; omega⟩
    · have z : ∀ i < m, g' (s + i) = false := by
        intro i hi'
        rw [Bool.eq_false_iff, ne_eq, A i hi']
        omega
      refine ⟨⟨0, 0, le_rfl, Nat.zero_le _, Or.inl fun i hi' => ?_⟩,
        ⟨p, q - m, by omega, by omega, Or.inr fun i hi' => ?_⟩, Or.inl z⟩
      · rw [A i hi']; omega
      · rw [Bool.eq_false_iff, ne_eq, B i hi']; omega

/-- Two sorted halves that are ordered relative to each other form a
sorted block. -/
theorem asc_join (M : ℕ → Bool) (s m : ℕ) (a1 : Asc M s m) (a2 : Asc M (s + m) m)
    (sep : (∀ i < m, M (s + i) = false) ∨ (∀ i < m, M (s + m + i) = true)) :
    Asc M s (2 * m) := by
  obtain ⟨p1, hp1, a1⟩ := a1
  obtain ⟨p2, hp2, a2⟩ := a2
  rcases sep with z | o
  · refine ⟨m + p2, by omega, fun i hi => ?_⟩
    by_cases c : i < m
    · exact ⟨fun h => (by rw [z i c] at h; cases h), fun h => (by omega)⟩
    · obtain ⟨k, rfl⟩ : ∃ k, i = m + k := ⟨i - m, by omega⟩
      rw [← Nat.add_assoc, a2 k (by omega)]
      omega
  · refine ⟨p1, by omega, fun i hi => ?_⟩
    by_cases c : i < m
    · exact a1 i c
    · obtain ⟨k, rfl⟩ : ∃ k, i = m + k := ⟨i - m, by omega⟩
      exact ⟨fun _ => by omega, fun _ => by rw [← Nat.add_assoc]; exact o k (by omega)⟩

/-- The ascending merge sorts a block whose ones form a cyclic interval. -/
theorem merge_asc (dir : ℕ → Bool) : ∀ (j : ℕ) (g : ℕ → Bool) (B : ℕ),
    (∀ i < 2 ^ j, dir (B * 2 ^ j + i) = false) → Bitonic g (B * 2 ^ j) (2 ^ j) →
    Asc (mergeTo dir j g) (B * 2 ^ j) (2 ^ j) := by
  intro j
  induction j with
  | zero =>
    intro g B _ _
    rw [pow_zero]
    exact asc_one _ _
  | succ j ih =>
    intro g B hd bit
    have p := pw j
    have lo : ∀ i < 2 ^ j, (stage dir j g (B * 2 ^ (j + 1) + i) = true ↔
        g (B * 2 ^ (j + 1) + i) = true ∧ g (B * 2 ^ (j + 1) + (2 ^ j + i)) = true) := by
      intro i hi
      rw [stage_lo dir j g B i hi (hd i (by omega)), min_true]
    have hi : ∀ i < 2 ^ j, (stage dir j g (B * 2 ^ (j + 1) + 2 ^ j + i) = true ↔
        g (B * 2 ^ (j + 1) + i) = true ∨ g (B * 2 ^ (j + 1) + (2 ^ j + i)) = true) := by
      intro i hi
      rw [Nat.add_assoc, stage_hi dir j g B i hi (hd (2 ^ j + i) (by omega)), max_true, or_comm]
    have bit' : Bitonic g (B * 2 ^ (j + 1)) (2 * 2 ^ j) := by rw [← p]; exact bit
    obtain ⟨b1, b2, sep⟩ := cleaner g (stage dir j g) (B * 2 ^ (j + 1)) (2 ^ j) lo hi bit'
    have d0 : ∀ i < 2 ^ j, dir (2 * B * 2 ^ j + i) = false := fun i hi => by
      rw [es0]; exact hd i (by omega)
    have d1 : ∀ i < 2 ^ j, dir ((2 * B + 1) * 2 ^ j + i) = false := fun i hi => by
      rw [es1, Nat.add_assoc]; exact hd (2 ^ j + i) (by omega)
    have a1 := ih (stage dir j g) (2 * B) d0 (by rw [es0]; exact b1)
    have a2 := ih (stage dir j g) (2 * B + 1) d1 (by rw [es1]; exact b2)
    rw [es0] at a1
    rw [es1] at a2
    have sep' : (∀ i < 2 ^ j, mergeTo dir j (stage dir j g) (B * 2 ^ (j + 1) + i) = false) ∨
        (∀ i < 2 ^ j, mergeTo dir j (stage dir j g) (B * 2 ^ (j + 1) + 2 ^ j + i) = true) := by
      rcases sep with z | o
      · left
        have := mergeTo_const dir false j (stage dir j g) (2 * B) (by rw [es0]; exact z)
        rw [es0] at this
        exact this
      · right
        have := mergeTo_const dir true j (stage dir j g) (2 * B + 1) (by rw [es1]; exact o)
        rw [es1] at this
        exact this
    have fin := asc_join _ _ _ a1 a2 sep'
    rw [← p] at fin
    exact fin

theorem Bitonic.neg {g : ℕ → Bool} {s N : ℕ} (h : Bitonic g s N) :
    Bitonic (fun z => !g z) s N := by
  obtain ⟨p, q, hpq, hq, h | h⟩ := h
  · exact ⟨p, q, hpq, hq, Or.inr fun i hi => by simpa using h i hi⟩
  · exact ⟨p, q, hpq, hq, Or.inl fun i hi => by simpa using h i hi⟩

/-- Complementing the keys exchanges the two directions. -/
theorem stage_neg (dir : ℕ → Bool) (j : ℕ) (g : ℕ → Bool) :
    stage dir j (fun z => !g z) = fun z => !stage (fun z => !dir z) j g z := by
  funext z
  show (if z.testBit j = dir z then min (!g z) (!g (flip j z)) else max (!g z) (!g (flip j z))) =
    !(if z.testBit j = !dir z then min (g z) (g (flip j z)) else max (g z) (g (flip j z)))
  cases z.testBit j <;> cases dir z <;> cases g z <;> cases g (flip j z) <;> rfl

theorem mergeTo_neg (dir : ℕ → Bool) (j : ℕ) : ∀ g : ℕ → Bool,
    mergeTo dir j (fun z => !g z) = fun z => !mergeTo (fun z => !dir z) j g z := by
  induction j with
  | zero => intro g; rfl
  | succ j ih =>
    intro g
    show mergeTo dir j (stage dir j fun z => !g z) = _
    rw [stage_neg]
    exact ih _

/-- The descending merge sorts a block whose ones form a cyclic interval. -/
theorem merge_desc (dir : ℕ → Bool) (j : ℕ) (g : ℕ → Bool) (B : ℕ)
    (hd : ∀ i < 2 ^ j, dir (B * 2 ^ j + i) = true) (bit : Bitonic g (B * 2 ^ j) (2 ^ j)) :
    Desc (mergeTo dir j g) (B * 2 ^ j) (2 ^ j) := by
  obtain ⟨p, hp, a⟩ := merge_asc (fun z => !dir z) j (fun z => !g z) B
    (fun i hi => by simp [hd i hi]) bit.neg
  have e : mergeTo dir j g = fun z => !mergeTo (fun z => !dir z) j (fun z => !g z) z := by
    rw [mergeTo_neg (fun z => !dir z) j g]
    funext z
    simp
  refine ⟨p, hp, fun i hi => ?_⟩
  rw [e]
  show (!mergeTo (fun z => !dir z) j (fun z => !g z) (B * 2 ^ j + i)) = true ↔ i < p
  rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, a i hi]
  omega

/-- After sorting blocks of size `2^a`, every block is sorted in its
direction. -/
theorem sortTo_blocks (n : ℕ) : ∀ a ≤ n, ∀ (g : ℕ → Bool) (B : ℕ),
    (dirOf n a (B * 2 ^ a) = false → Asc (sortTo n a g) (B * 2 ^ a) (2 ^ a)) ∧
    (dirOf n a (B * 2 ^ a) = true → Desc (sortTo n a g) (B * 2 ^ a) (2 ^ a)) := by
  intro a
  induction a with
  | zero =>
    intro _ g B
    rw [pow_zero]
    exact ⟨fun _ => asc_one _ _, fun _ => desc_one _ _⟩
  | succ a ih =>
    intro ha g B
    have lt : a < n := ha
    have p := pw a
    have h0 : dirOf n a (2 * B * 2 ^ a) = false := by
      have t := tb (2 * B) a 0 (Nat.two_pow_pos a)
      rw [Nat.add_zero] at t
      unfold dirOf
      rw [t]
      simp
    have h1 : dirOf n a ((2 * B + 1) * 2 ^ a) = true := by
      have t := tb (2 * B + 1) a 0 (Nat.two_pow_pos a)
      rw [Nat.add_zero] at t
      have e1 : (2 * B + 1) % 2 = 1 := by omega
      unfold dirOf
      rw [t]
      simp [e1, lt]
    obtain ⟨p1, hp1, a1⟩ := (ih (le_of_lt lt) g (2 * B)).1 h0
    obtain ⟨q, hq, a2⟩ := (ih (le_of_lt lt) g (2 * B + 1)).2 h1
    rw [es0] at a1
    rw [es1] at a2
    have bit : Bitonic (sortTo n a g) (B * 2 ^ (a + 1)) (2 ^ (a + 1)) := by
      refine ⟨p1, 2 ^ a + q, by omega, by omega, Or.inl fun i hi => ?_⟩
      by_cases c : i < 2 ^ a
      · rw [a1 i c]; omega
      · obtain ⟨k, rfl⟩ : ∃ k, i = 2 ^ a + k := ⟨i - 2 ^ a, by omega⟩
        rw [← Nat.add_assoc, a2 k (by omega)]
        omega
    have dconst : ∀ i < 2 ^ (a + 1),
        dirOf n (a + 1) (B * 2 ^ (a + 1) + i) = dirOf n (a + 1) (B * 2 ^ (a + 1)) := by
      intro i hi
      have t := tb B (a + 1) 0 (Nat.two_pow_pos _)
      rw [Nat.add_zero] at t
      unfold dirOf
      rw [tb B (a + 1) i hi, t]
    constructor
    · intro d
      exact merge_asc _ (a + 1) _ B (fun i hi => by rw [dconst i hi]; exact d) bit
    · intro d
      exact merge_desc _ (a + 1) _ B (fun i hi => by rw [dconst i hi]; exact d) bit

/-- The network sorts thresholded keys. -/
theorem network_sorts_bool (n : ℕ) (g : ℕ → Bool) (x y : ℕ) (hxy : x ≤ y) (hy : y < 2 ^ n) :
    network n g x ≤ network n g y := by
  have d : dirOf n n (0 * 2 ^ n) = false := by simp [dirOf]
  obtain ⟨p, _, a⟩ := (sortTo_blocks n n le_rfl g 0).1 d
  rw [Bool.le_iff_imp]
  intro hx
  have ax := a x (by omega)
  have ay := a y hy
  rw [Nat.zero_mul, Nat.zero_add] at ax ay
  exact ay.mpr (le_trans (ax.mp hx) hxy)

/-! ### Comparators commute with thresholds -/

theorem stage_comp (φ : α → β) (mono : Monotone φ) (dir : ℕ → Bool) (j : ℕ) (f : ℕ → α) :
    stage dir j (φ ∘ f) = φ ∘ stage dir j f := by
  funext z
  simp only [stage, Function.comp_apply, apply_ite φ, mono.map_min, mono.map_max]

theorem mergeTo_comp (φ : α → β) (mono : Monotone φ) (dir : ℕ → Bool) : ∀ (j : ℕ) (f : ℕ → α),
    mergeTo dir j (φ ∘ f) = φ ∘ mergeTo dir j f
  | 0, _ => rfl
  | j + 1, f => by
    show mergeTo dir j (stage dir j (φ ∘ f)) = φ ∘ mergeTo dir j (stage dir j f)
    rw [stage_comp φ mono, mergeTo_comp φ mono dir j]

theorem sortTo_comp (φ : α → β) (mono : Monotone φ) (n : ℕ) : ∀ (a : ℕ) (f : ℕ → α),
    sortTo n a (φ ∘ f) = φ ∘ sortTo n a f
  | 0, _ => rfl
  | a + 1, f => by
    show mergeTo _ (a + 1) (sortTo n a (φ ∘ f)) = φ ∘ mergeTo _ (a + 1) (sortTo n a f)
    rw [sortTo_comp φ mono n a, mergeTo_comp φ mono]

/-- The zero-one principle. A transformation of sequences that commutes
with every monotone map to `Bool` and sorts the first `m` entries of
every sequence of bits sorts the first `m` entries of every sequence. -/
theorem zeroOne (m : ℕ) (N : (ℕ → α) → ℕ → α) (N' : (ℕ → Bool) → ℕ → Bool)
    (comm : ∀ φ : α → Bool, Monotone φ → ∀ f, N' (φ ∘ f) = φ ∘ N f)
    (sorts : ∀ g x y, x ≤ y → y < m → N' g x ≤ N' g y) :
    ∀ f x y, x ≤ y → y < m → N f x ≤ N f y := by
  intro f x y hxy hy
  by_contra bad
  rw [not_le] at bad
  let φ : α → Bool := fun t => decide (N f x ≤ t)
  have mono : Monotone φ := by
    intro s t hst
    rw [Bool.le_iff_imp]
    intro hs
    exact decide_eq_true (le_trans (of_decide_eq_true hs) hst)
  have key := sorts (φ ∘ f) x y hxy hy
  rw [comm φ mono f, Bool.le_iff_imp] at key
  have top : φ (N f y) = true := key (decide_eq_true le_rfl)
  exact absurd (of_decide_eq_true top) (not_le.mpr bad)

/-- **Lemma 2.5, sorting network.** The network sorts arbitrary keys: its
output is nondecreasing on the wires `0, …, 2^n - 1`. -/
theorem network_sorts (n : ℕ) (f : ℕ → α) (x y : ℕ) (hxy : x ≤ y) (hy : y < 2 ^ n) :
    network n f x ≤ network n f y :=
  zeroOne (2 ^ n) (network n) (network n) (fun φ mono f => sortTo_comp φ mono n n f)
    (network_sorts_bool n) f x y hxy hy

example : (List.range 4).map (network 2 (fun z => 3 - z)) = [0, 1, 2, 3] := by decide

example : (List.range 8).map (network 3 (fun z => (5 * z + 3) % 8)) =
    [0, 1, 2, 3, 4, 5, 6, 7] := by decide

/-! ### Every stage preserves the records -/

theorem tb_flip_self (j z : ℕ) : (flip j z).testBit j = !z.testBit j := by
  unfold flip
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  simp

theorem tb_flip_ne (j a z : ℕ) (h : j ≠ a) : (flip j z).testBit a = z.testBit a := by
  unfold flip
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  simp [h]

/-- The partner of a wire lies in a block of the same direction. -/
theorem dirOf_flip (n a j z : ℕ) (h : j < a) : dirOf n a (flip j z) = dirOf n a z := by
  unfold dirOf
  rw [tb_flip_ne j a z (by omega)]

theorem flip_lt (n j z : ℕ) (hj : j < n) (hz : z < 2 ^ n) : flip j z < 2 ^ n :=
  Nat.xor_lt_two_pow hz (Nat.pow_lt_pow_right (by decide) hj)

/-- The wire whose record wire `z` copies at a stage. -/
def pick (dir : ℕ → Bool) (j : ℕ) (f : ℕ → α) (z : ℕ) : ℕ :=
  if z.testBit j = dir z then (if f z ≤ f (flip j z) then z else flip j z)
  else (if f (flip j z) ≤ f z then z else flip j z)

theorem stage_pick (dir : ℕ → Bool) (j : ℕ) (f : ℕ → α) (z : ℕ) :
    stage dir j f z = f (pick dir j f z) := by
  unfold stage pick
  by_cases c : z.testBit j = dir z
  · rw [if_pos c, if_pos c]
    by_cases h : f z ≤ f (flip j z)
    · rw [if_pos h, min_eq_left h]
    · rw [if_neg h, min_eq_right ((le_total _ _).resolve_left h)]
  · rw [if_neg c, if_neg c]
    by_cases h : f (flip j z) ≤ f z
    · rw [if_pos h, max_eq_left h]
    · rw [if_neg h, max_eq_right ((le_total _ _).resolve_left h)]

theorem pick_mem (dir : ℕ → Bool) (j : ℕ) (f : ℕ → α) (z : ℕ) :
    pick dir j f z = z ∨ pick dir j f z = flip j z := by
  unfold pick
  split_ifs <;> simp

/-- The two wires in a pair make complementary choices. -/
theorem pick_pick (dir : ℕ → Bool) (j : ℕ) (hd : ∀ z, dir (flip j z) = dir z) (f : ℕ → α)
    (z : ℕ) : pick dir j f (pick dir j f z) = z := by
  by_cases c : z.testBit j = dir z
  · have c' : ¬ (flip j z).testBit j = dir (flip j z) := by
      rw [tb_flip_self, hd, ← c]
      cases z.testBit j <;> decide
    by_cases h : f z ≤ f (flip j z)
    · have e : pick dir j f z = z := by unfold pick; rw [if_pos c, if_pos h]
      rw [e, e]
    · have e : pick dir j f z = flip j z := by unfold pick; rw [if_pos c, if_neg h]
      rw [e]
      unfold pick
      rw [if_neg c', flip_flip, if_neg h]
  · have c' : (flip j z).testBit j = dir (flip j z) := by
      rw [tb_flip_self, hd]
      revert c
      cases z.testBit j <;> cases dir z <;> decide
    by_cases h : f (flip j z) ≤ f z
    · have e : pick dir j f z = z := by unfold pick; rw [if_neg c, if_pos h]
      rw [e, e]
    · have e : pick dir j f z = flip j z := by unfold pick; rw [if_neg c, if_neg h]
      rw [e]
      unfold pick
      rw [if_pos c', flip_flip, if_neg h]

/-- `g` lists the records of `f` in another order, and the wires
`0, …, 2^n - 1` keep their records among themselves. -/
def Rearranges (n : ℕ) (f g : ℕ → α) : Prop :=
  ∃ σ : ℕ → ℕ, Function.Bijective σ ∧ (∀ z, σ z < 2 ^ n ↔ z < 2 ^ n) ∧ g = f ∘ σ

omit [LinearOrder α] in
theorem Rearranges.refl (n : ℕ) (f : ℕ → α) : Rearranges n f f :=
  ⟨id, Function.bijective_id, fun _ => Iff.rfl, rfl⟩

omit [LinearOrder α] in
theorem Rearranges.trans {n : ℕ} {f g k : ℕ → α} (h1 : Rearranges n f g)
    (h2 : Rearranges n g k) : Rearranges n f k := by
  obtain ⟨σ, bσ, lσ, rfl⟩ := h1
  obtain ⟨τ, bτ, lτ, rfl⟩ := h2
  exact ⟨σ ∘ τ, bσ.comp bτ, fun z => (lσ (τ z)).trans (lτ z), rfl⟩

/-- Every stage preserves the records. -/
theorem stage_rearranges (n : ℕ) (dir : ℕ → Bool) (j : ℕ) (hj : j < n)
    (hd : ∀ z, dir (flip j z) = dir z) (f : ℕ → α) : Rearranges n f (stage dir j f) := by
  refine ⟨pick dir j f, Function.Involutive.bijective (pick_pick dir j hd f), fun z => ?_,
    funext fun z => stage_pick dir j f z⟩
  rcases pick_mem dir j f z with e | e
  · rw [e]
  · rw [e]
    exact ⟨fun h => by have := flip_lt n j _ hj h; rwa [flip_flip] at this, flip_lt n j z hj⟩

theorem mergeTo_rearranges (n : ℕ) (dir : ℕ → Bool) : ∀ j : ℕ, j ≤ n →
    (∀ i < j, ∀ z, dir (flip i z) = dir z) → ∀ f : ℕ → α, Rearranges n f (mergeTo dir j f) := by
  intro j
  induction j with
  | zero => intro _ _ f; exact Rearranges.refl n f
  | succ j ih =>
    intro hj hd f
    exact (stage_rearranges n dir j (by omega) (hd j (by omega)) f).trans
      (ih (by omega) (fun i hi => hd i (by omega)) _)

theorem sortTo_rearranges (n : ℕ) : ∀ a : ℕ, a ≤ n → ∀ f : ℕ → α,
    Rearranges n f (sortTo n a f) := by
  intro a
  induction a with
  | zero => intro _ f; exact Rearranges.refl n f
  | succ a ih =>
    intro ha f
    exact (ih (by omega) f).trans
      (mergeTo_rearranges n _ (a + 1) ha (fun i hi z => dirOf_flip n (a + 1) i z hi) _)

/-- **Lemma 2.5, sorting network.** The output of the network is a
rearrangement of the records on the wires `0, …, 2^n - 1`. -/
theorem network_rearranges (n : ℕ) (f : ℕ → α) : Rearranges n f (network n f) :=
  sortTo_rearranges n n le_rfl f

/-- **Lemma 2.5, sorting network.** The last stage is a sorted permutation
of the records. -/
theorem network_spec (n : ℕ) (f : ℕ → α) :
    ∃ σ : ℕ → ℕ, Function.Bijective σ ∧ (∀ z, σ z < 2 ^ n ↔ z < 2 ^ n) ∧
      network n f = f ∘ σ ∧ ∀ x y, x ≤ y → y < 2 ^ n → f (σ x) ≤ f (σ y) := by
  obtain ⟨σ, bσ, lσ, e⟩ := network_rearranges n f
  refine ⟨σ, bσ, lσ, e, fun x y hxy hy => ?_⟩
  have h := network_sorts n f x y hxy hy
  rw [e] at h
  exact h

end Sorting

/-! ## Lemma 2.5: templates for gates, and the guards -/
namespace Templates

/-- "Compiling local checks into templates." The four templates of a
gate, forbidding `(a, b, 1 - g(a,b))`, are violated by no pattern exactly
when the gate column holds the value of the gate. -/
theorem gate (g : Bool → Bool → Bool) (x y o : Bool) :
    (∀ a b : Bool, ¬ (x = a ∧ y = b ∧ o = !g a b)) ↔ o = g x y := by
  constructor
  · intro h
    by_contra ne
    exact h x y ⟨rfl, rfl, by revert ne; cases o <;> cases g x y <;> decide⟩
  · rintro e a b ⟨ea, eb, h⟩
    rw [e, ea, eb] at h
    exact absurd h (by cases g a b <;> decide)

/-- "Exactly one guard holds except on the final row." The guard `E_j`
says that bit `j` of the row is zero and the bits below it are one. By
`NC1.Elementary.successor` its mask takes `z` to `z + 1`. -/
theorem guard (z : ℕ → Bool) (n : ℕ) (h : ¬ ∀ i < n, z i = true) :
    ∃! j, j < n ∧ z j = false ∧ ∀ i < j, z i = true := by
  classical
  have ex : ∃ j, j < n ∧ z j = false := by
    by_contra no
    refine h fun i hi => ?_
    cases hz : z i with
    | true => rfl
    | false => exact absurd ⟨i, hi, hz⟩ no
  refine ⟨Nat.find ex, ⟨(Nat.find_spec ex).1, (Nat.find_spec ex).2, fun i hi => ?_⟩, ?_⟩
  · have min := Nat.find_min ex hi
    cases hz : z i with
    | true => rfl
    | false => exact absurd ⟨lt_trans hi (Nat.find_spec ex).1, hz⟩ min
  · rintro j ⟨hj, zj, ones⟩
    rcases Nat.lt_trichotomy j (Nat.find ex) with lt | eq | gt
    · exact absurd ⟨hj, zj⟩ (Nat.find_min ex lt)
    · exact eq
    · have one := ones _ gt
      rw [(Nat.find_spec ex).2] at one
      cases one

/-- The guarded checks link every row to its successor. If, for every
`j < n` and every row `z` satisfying the guard `E_j`, the field `Q` at the
row `z ⊕ (2^{j+1} - 1)` equals the field `Q'` at `z`, then every row but
the final one has a successor row `z'`, with value one more, such that
`Q z' = Q' z`. -/
theorem chain {α : Type} (n : ℕ) (Q Q' : (ℕ → Bool) → α)
    (check : ∀ z j, j < n → z j = false → (∀ i < j, z i = true) →
      Q (fun i => if i ≤ j then !z i else z i) = Q' z)
    (z : ℕ → Bool) (h : ¬ ∀ i < n, z i = true) :
    ∃ z', Elementary.value z' n = Elementary.value z n + 1 ∧ Q z' = Q' z := by
  obtain ⟨j, ⟨hj, zj, ones⟩, _⟩ := guard z n h
  exact ⟨_, Elementary.successor z n j hj ones zj, check z j hj zj ones⟩

/-- On the final row no guard holds. -/
theorem guard_last (z : ℕ → Bool) (n : ℕ) (h : ∀ i < n, z i = true) :
    ¬ ∃ j, j < n ∧ z j = false ∧ ∀ i < j, z i = true := by
  rintro ⟨j, hj, zj, _⟩
  rw [h j hj] at zj
  cases zj

end Templates

/-! ## Lemma 2.5: the memory check -/
namespace Memory

variable {Q S : Type} [LinearOrder Q]

/-- The contents of a tape before step `t`, when step `u` writes the
symbol `wr u` at position `pos u` and `I` is the initial tape. -/
def content (I : Q → S) (pos : ℕ → Q) (wr : ℕ → S) : ℕ → Q → S
  | 0 => I
  | t + 1 => Function.update (content I pos wr t) (pos t) (wr t)

theorem content_keep (I : Q → S) (pos : ℕ → Q) (wr : ℕ → S) (P : Q) (s t : ℕ) (hst : s ≤ t)
    (h : ∀ u, s ≤ u → u < t → pos u ≠ P) : content I pos wr t P = content I pos wr s P := by
  induction t, hst using Nat.le_induction with
  | base => rfl
  | succ t hst ih =>
    have ne : P ≠ pos t := fun e => h t hst (Nat.lt_succ_self t) e.symm
    show Function.update (content I pos wr t) (pos t) (wr t) P = _
    rw [Function.update_of_ne ne]
    exact ih fun u su ut => h u su (by omega)

theorem content_write (I : Q → S) (pos : ℕ → Q) (wr : ℕ → S) (t : ℕ) :
    content I pos wr (t + 1) (pos t) = wr t :=
  Function.update_self _ _ _

/-- `σ` lists the steps `0, …, T - 1` in the order of the key
(position, step): wire `z` of the sorted log carries the record of step
`σ z`. -/
structure SortedLog (pos : ℕ → Q) (σ : ℕ → ℕ) (T : ℕ) : Prop where
  maps : ∀ z < T, σ z < T
  inj : ∀ x < T, ∀ y < T, σ x = σ y → x = y
  surj : ∀ t < T, ∃ z < T, σ z = t
  sorted : ∀ x y, x ≤ y → y < T →
    pos (σ x) < pos (σ y) ∨ (pos (σ x) = pos (σ y) ∧ σ x ≤ σ y)

variable (I : Q → S) {pos : ℕ → Q} (wr : ℕ → S) {σ : ℕ → ℕ} {T : ℕ}

/-- No earlier step visits the cell of the first record of the sorted log. -/
theorem SortedLog.head (hs : SortedLog pos σ T) (hT : 0 < T) :
    ∀ u < σ 0, pos u ≠ pos (σ 0) := by
  intro u ut e
  obtain ⟨y, hy, rfl⟩ := hs.surj u (lt_trans ut (hs.maps 0 hT))
  rcases hs.sorted 0 y (Nat.zero_le _) hy with h | ⟨_, h⟩
  · rw [e] at h
    exact lt_irrefl _ h
  · omega

/-- "The step numbers in the sorting keys are distinct. Thus the
predecessor in a run of equal positions is exactly the most recent earlier
access." A record that starts a run is the first access to its cell. -/
theorem SortedLog.adjacent (hs : SortedLog pos σ T) (z : ℕ) (hz : z + 1 < T) :
    (pos (σ z) < pos (σ (z + 1)) ∧ ∀ u < σ (z + 1), pos u ≠ pos (σ (z + 1))) ∨
    (pos (σ z) = pos (σ (z + 1)) ∧ σ z < σ (z + 1) ∧
      ∀ u, σ z < u → u < σ (z + 1) → pos u ≠ pos (σ (z + 1))) := by
  have hzT : z < T := by omega
  have ne : σ z ≠ σ (z + 1) := fun e => by have := hs.inj z hzT (z + 1) hz e; omega
  have between : ∀ u < T, pos u = pos (σ (z + 1)) → u < σ (z + 1) →
      pos u = pos (σ z) ∧ u ≤ σ z := by
    intro u hu e ut
    obtain ⟨y, hy, rfl⟩ := hs.surj u hu
    by_cases c : y ≤ z
    · rcases hs.sorted y z c hzT with h | ⟨h1, h2⟩
      · rcases hs.sorted z (z + 1) (Nat.le_succ z) hz with h' | ⟨h', _⟩
        · rw [e] at h
          exact absurd (lt_trans h h') (lt_irrefl _)
        · rw [e, h'] at h
          exact absurd h (lt_irrefl _)
      · exact ⟨h1, h2⟩
    · rcases hs.sorted (z + 1) y (by omega) hy with h | ⟨_, h⟩
      · rw [e] at h
        exact absurd h (lt_irrefl _)
      · omega
  have ut := hs.maps (z + 1) hz
  rcases hs.sorted z (z + 1) (Nat.le_succ z) hz with h | ⟨h1, h2⟩
  · left
    refine ⟨h, fun u ut' e => ?_⟩
    have k := (between u (by omega) e ut').1
    rw [← k, e] at h
    exact lt_irrefl _ h
  · right
    refine ⟨h1, lt_of_le_of_ne h2 ne, fun u su ut' e => ?_⟩
    have := (between u (by omega) e ut').2
    omega

/-- The first record of the sorted log reads the initial symbol. -/
theorem first (hs : SortedLog pos σ T) (hT : 0 < T) :
    content I pos wr (σ 0) (pos (σ 0)) = I (pos (σ 0)) :=
  content_keep I pos wr _ 0 (σ 0) (Nat.zero_le _) fun u _ ut => hs.head hT u ut

/-- The symbol in the cell of a later record: the symbol written by the
previous record if it has the same position, and the initial symbol
otherwise. -/
theorem next (hs : SortedLog pos σ T) (z : ℕ) (hz : z + 1 < T) :
    content I pos wr (σ (z + 1)) (pos (σ (z + 1))) =
      if pos (σ (z + 1)) = pos (σ z) then wr (σ z) else I (pos (σ (z + 1))) := by
  rcases hs.adjacent z hz with ⟨lt, none⟩ | ⟨eq, lt, none⟩
  · rw [if_neg lt.ne']
    exact content_keep I pos wr _ 0 _ (Nat.zero_le _) fun u _ ut => none u ut
  · rw [if_pos eq.symm, content_keep I pos wr (pos (σ (z + 1))) (σ z + 1) (σ (z + 1)) lt
      (fun u su ut => none u (by omega) ut), ← eq]
    exact content_write I pos wr (σ z)

/-- **Lemma 2.5, memory.** Let the access log of a tape be sorted by
(position, step). The local check on the sorted log passes if and only if
every read returns the symbol in the cell, that is, the log is the log of
a correct tape history. The check requires the first read to be the
initial symbol, and each later read to be the previous write if the
previous record has the same position, and the initial symbol otherwise. -/
theorem check_iff (rd : ℕ → S) (hs : SortedLog pos σ T) :
    ((0 < T → rd (σ 0) = I (pos (σ 0))) ∧
      ∀ z, z + 1 < T → rd (σ (z + 1)) =
        if pos (σ (z + 1)) = pos (σ z) then wr (σ z) else I (pos (σ (z + 1)))) ↔
    ∀ t < T, rd t = content I pos wr t (pos t) := by
  constructor
  · rintro ⟨c0, c1⟩ t ht
    obtain ⟨z, hz, rfl⟩ := hs.surj t ht
    cases z with
    | zero => rw [first I wr hs (by omega)]; exact c0 (by omega)
    | succ z => rw [next I wr hs z hz]; exact c1 z hz
  · intro h
    exact ⟨fun hT => by rw [h _ (hs.maps 0 hT), first I wr hs hT],
      fun z hz => by rw [h _ (hs.maps _ hz), next I wr hs z hz]⟩

/-! ### The access log of a random-access machine ("Simulation on tapes") -/

/-- The memory of a random-access machine before access `t`. Access `u`
has address `addr u`; it is a write of the word `v u` if `w u` is true,
and a read otherwise. -/
def store (I : Q → S) (addr : ℕ → Q) (w : ℕ → Bool) (v : ℕ → S) : ℕ → Q → S
  | 0 => I
  | t + 1 => if w t then Function.update (store I addr w v t) (addr t) (v t)
      else store I addr w v t

/-- The register of the scan when it reaches record `z` of the sorted
log. It is reset to the initial word at the start of each address group,
and a write replaces it. -/
def register (I : Q → S) (addr : ℕ → Q) (w : ℕ → Bool) (v : ℕ → S) (σ : ℕ → ℕ) : ℕ → S
  | 0 => I (addr (σ 0))
  | z + 1 => if addr (σ (z + 1)) = addr (σ z) then
      (if w (σ z) then v (σ z) else register I addr w v σ z)
      else I (addr (σ (z + 1)))

theorem store_keep (I : Q → S) (addr : ℕ → Q) (w : ℕ → Bool) (v : ℕ → S) (P : Q) (s t : ℕ)
    (hst : s ≤ t) (h : ∀ u, s ≤ u → u < t → addr u ≠ P) :
    store I addr w v t P = store I addr w v s P := by
  induction t, hst using Nat.le_induction with
  | base => rfl
  | succ t hst ih =>
    have ne : P ≠ addr t := fun e => h t hst (Nat.lt_succ_self t) e.symm
    have ih' := ih fun u su ut => h u su (by omega)
    show (if w t = true then Function.update (store I addr w v t) (addr t) (v t)
      else store I addr w v t) P = _
    by_cases c : w t = true
    · rw [if_pos c, Function.update_of_ne ne]
      exact ih'
    · rw [if_neg c]
      exact ih'

theorem store_step (I : Q → S) (addr : ℕ → Q) (w : ℕ → Bool) (v : ℕ → S) (t : ℕ) :
    store I addr w v (t + 1) (addr t) =
      if w t then v t else store I addr w v t (addr t) := by
  show (if w t = true then Function.update (store I addr w v t) (addr t) (v t)
    else store I addr w v t) (addr t) = _
  by_cases c : w t = true
  · rw [if_pos c, if_pos c, Function.update_self]
  · rw [if_neg c, if_neg c]

/-- The register of the scan holds the word stored at the address of the
record it reaches. No assumption is made on the reads. -/
theorem register_eq (I : Q → S) (addr : ℕ → Q) (w : ℕ → Bool) (v : ℕ → S)
    (hs : SortedLog addr σ T) : ∀ z < T,
    register I addr w v σ z = store I addr w v (σ z) (addr (σ z)) := by
  intro z
  induction z with
  | zero =>
    intro hT
    exact (store_keep I addr w v _ 0 (σ 0) (Nat.zero_le _) fun u _ ut => hs.head hT u ut).symm
  | succ z ih =>
    intro hz
    have ihz := ih (by omega)
    show (if addr (σ (z + 1)) = addr (σ z) then
      (if w (σ z) = true then v (σ z) else register I addr w v σ z)
      else I (addr (σ (z + 1)))) = _
    rcases hs.adjacent z hz with ⟨lt, none⟩ | ⟨eq, lt, none⟩
    · rw [if_neg lt.ne']
      exact (store_keep I addr w v _ 0 _ (Nat.zero_le _) fun u _ ut => none u ut).symm
    · rw [if_pos eq.symm, store_keep I addr w v (addr (σ (z + 1))) (σ z + 1) (σ (z + 1)) lt
        (fun u su ut => none u (by omega) ut), ← eq, store_step, ihz]

/-- **Simulation on tapes, the sorted check.** Sort the access log by
(address, access counter) and scan each address group with a register.
Every read equals the register if and only if every guessed read is the
word stored at its address, that is, the memory accesses agree with a
real run. -/
theorem scan_iff (I : Q → S) (addr : ℕ → Q) (w : ℕ → Bool) (v : ℕ → S)
    (hs : SortedLog addr σ T) :
    (∀ z < T, w (σ z) = false → v (σ z) = register I addr w v σ z) ↔
    ∀ t < T, w t = false → v t = store I addr w v t (addr t) := by
  constructor
  · intro h t ht wt
    obtain ⟨z, hz, rfl⟩ := hs.surj t ht
    rw [← register_eq I addr w v hs z hz]
    exact h z hz wt
  · intro h z hz wz
    rw [register_eq I addr w v hs z hz]
    exact h _ (hs.maps z hz) wz

/-- The sorting key (position, step) of the record of step `t`. -/
def key (pos : ℕ → Q) (t : ℕ) : Q ×ₗ ℕ := toLex (pos t, t)

/-- The sorting network of Lemma 2.5, applied to the keys of the
`2^n` steps, lists the steps in the order of (position, step). -/
theorem network_log (n : ℕ) (pos : ℕ → Q) :
    ∃ σ : ℕ → ℕ, (∀ z, Sorting.network n (key pos) z = key pos (σ z)) ∧
      SortedLog pos σ (2 ^ n) := by
  obtain ⟨σ, bσ, lσ, e⟩ := Sorting.network_rearranges n (key pos)
  refine ⟨σ, fun z => congrFun e z, ⟨fun z hz => (lσ z).mpr hz, fun x _ y _ h => bσ.1 h,
    fun t ht => ?_, fun x y hxy hy => ?_⟩⟩
  · obtain ⟨z, rfl⟩ := bσ.2 t
    exact ⟨z, (lσ z).mp ht, rfl⟩
  · have h := Sorting.network_sorts n (key pos) x y hxy hy
    rw [e] at h
    exact Prod.Lex.toLex_le_toLex.mp h

/-- **Lemma 2.5, memory, with the sorting network.** Sort the keys
(position, step) of the `2^n` steps by the network, and write `(P z, St z)`
for the key on wire `z`. The read and written symbols on wire `z` are those
of step `St z`. The check `A_0 = I(P_0)` and
`A_{z+1} = W_z` if `P_{z+1} = P_z`, `A_{z+1} = I(P_{z+1})` otherwise,
passes if and only if every read returns the symbol in the cell. -/
theorem network_check (n : ℕ) (I : Q → S) (pos : ℕ → Q) (rd wr : ℕ → S) (P : ℕ → Q)
    (St : ℕ → ℕ) (out : ∀ z, Sorting.network n (key pos) z = toLex (P z, St z)) :
    (rd (St 0) = I (P 0) ∧ ∀ z, z + 1 < 2 ^ n →
      rd (St (z + 1)) = if P (z + 1) = P z then wr (St z) else I (P (z + 1))) ↔
    ∀ t < 2 ^ n, rd t = content I pos wr t (pos t) := by
  obtain ⟨σ, hσ, hs⟩ := network_log n pos
  have e : ∀ z, (P z, St z) = (pos (σ z), σ z) := fun z =>
    toLex.injective ((out z).symm.trans (hσ z))
  have e1 : ∀ z, P z = pos (σ z) := fun z => congrArg Prod.fst (e z)
  have e2 : ∀ z, St z = σ z := fun z => congrArg Prod.snd (e z)
  rw [← check_iff I wr rd hs]
  simp only [e1, e2]
  exact ⟨fun ⟨a, b⟩ => ⟨fun _ => a, b⟩, fun ⟨a, b⟩ => ⟨a (Nat.two_pow_pos n), b⟩⟩

/-- The same statement with the sorted tuple read off the last stage of
the network: `P_z` and `T_z` are the two components of the key on wire
`z`. -/
theorem sorted_check_iff (n : ℕ) (I : Q → S) (pos : ℕ → Q) (rd wr : ℕ → S) :
    (rd (ofLex (Sorting.network n (key pos) 0)).2 =
        I (ofLex (Sorting.network n (key pos) 0)).1 ∧
      ∀ z, z + 1 < 2 ^ n → rd (ofLex (Sorting.network n (key pos) (z + 1))).2 =
        if (ofLex (Sorting.network n (key pos) (z + 1))).1 =
            (ofLex (Sorting.network n (key pos) z)).1
        then wr (ofLex (Sorting.network n (key pos) z)).2
        else I (ofLex (Sorting.network n (key pos) (z + 1))).1) ↔
    ∀ t < 2 ^ n, rd t = content I pos wr t (pos t) :=
  network_check n I pos rd wr (fun z => (ofLex (Sorting.network n (key pos) z)).1)
    (fun z => (ofLex (Sorting.network n (key pos) z)).2) (fun _ => rfl)

end Memory

namespace Memory

/-- One step of a machine with one tape. The transition relation `δ`
relates the state and the symbol read to the new state, the symbol
written and the head motion, and `move d h h'` says that the motion `d`
takes the head from `h` to `h'`. A configuration is a state, a head
position and a tape. -/
def Step {St Sym Mv : Type} (δ : St → Sym → St → Sym → Mv → Prop) (move : Mv → ℕ → ℕ → Prop)
    (c c' : St × ℕ × (ℕ → Sym)) : Prop :=
  ∃ b d, δ c.1 (c.2.2 c.2.1) c'.1 b d ∧ move d c.2.1 c'.2.1 ∧
    c'.2.2 = Function.update c.2.2 c.2.1 b

/-- **Lemma 2.5, the converse direction, for one tape.** Records that
pass the transition checks and whose reads return the symbol in the cell
form a computation: consecutive rows are consecutive configurations. By
`check_iff` and `network_check` the hypothesis `memory` is equivalent to
the local check on the sorted records. Several tapes, the initial and the
accepting row are not treated here. -/
theorem computation {St Sym Mv : Type} (δ : St → Sym → St → Sym → Mv → Prop)
    (move : Mv → ℕ → ℕ → Prop) (T : ℕ) (I : ℕ → Sym) (q q' : ℕ → St) (H : ℕ → ℕ)
    (rd wr : ℕ → Sym) (d : ℕ → Mv)
    (legal : ∀ z < T, δ (q z) (rd z) (q' z) (wr z) (d z))
    (state : ∀ z, z + 1 < T → q (z + 1) = q' z)
    (head : ∀ z, z + 1 < T → move (d z) (H z) (H (z + 1)))
    (memory : ∀ z < T, rd z = content I H wr z (H z)) :
    ∀ z, z + 1 < T → Step δ move (q z, H z, content I H wr z)
      (q (z + 1), H (z + 1), content I H wr (z + 1)) := by
  intro z hz
  refine ⟨wr z, d z, ?_, head z hz, rfl⟩
  show δ (q z) (content I H wr z (H z)) (q (z + 1)) (wr z) (d z)
  rw [← memory z (by omega), state z hz]
  exact legal z (by omega)

/-- A computation of `T` rows from the initial configuration whose last
row is in the accepting state. -/
def Accepts {St Sym Mv : Type} (δ : St → Sym → St → Sym → Mv → Prop)
    (move : Mv → ℕ → ℕ → Prop) (q₀ qacc : St) (I : ℕ → Sym) (T : ℕ) : Prop :=
  ∃ c : ℕ → St × ℕ × (ℕ → Sym), c 0 = (q₀, 0, I) ∧
    (∀ z, z + 1 < T → Step δ move (c z) (c (z + 1))) ∧ (c (T - 1)).1 = qacc

/-- The records of Lemma 2.5 for one tape and their checks. Row `z` holds
the state `q z`, the chosen transition (its target `q' z`, the written
symbol `wr z` and the motion `d z`), the head position `H z` and the read
symbol `rd z`. The checks are: the first row is initial, the last row
is accepting, every chosen transition is legal, consecutive rows are
linked, and every read returns the symbol in the cell. -/
def Records {St Sym Mv : Type} (δ : St → Sym → St → Sym → Mv → Prop)
    (move : Mv → ℕ → ℕ → Prop) (q₀ qacc : St) (I : ℕ → Sym) (T : ℕ) : Prop :=
  ∃ (q q' : ℕ → St) (H : ℕ → ℕ) (rd wr : ℕ → Sym) (d : ℕ → Mv),
    q 0 = q₀ ∧ H 0 = 0 ∧ q (T - 1) = qacc ∧
    (∀ z < T, δ (q z) (rd z) (q' z) (wr z) (d z)) ∧
    (∀ z, z + 1 < T → q (z + 1) = q' z) ∧
    (∀ z, z + 1 < T → move (d z) (H z) (H (z + 1))) ∧
    (∀ z < T, rd z = content I H wr z (H z))

/-- **Lemma 2.5 at the level of records, for one tape.** If the accepting
state always has a legal move (the paper gives it a self-loop), there are
records passing all checks if and only if there is an accepting
computation. By `network_check` the last check is the local check on
the sorted records when `T = 2^n`. The compilation of the checks into
templates is not formalized. -/
theorem records_iff {St Sym Mv : Type} (δ : St → Sym → St → Sym → Mv → Prop)
    (move : Mv → ℕ → ℕ → Prop) (q₀ qacc : St) (I : ℕ → Sym) (T : ℕ)
    (loop : ∀ s, ∃ q' b d, δ qacc s q' b d) :
    Records δ move q₀ qacc I T ↔ Accepts δ move q₀ qacc I T := by
  constructor
  · rintro ⟨q, q', H, rd, wr, d, h0, hH, hacc, legal, state, head, memory⟩
    refine ⟨fun z => (q z, H z, content I H wr z), ?_,
      computation δ move T I q q' H rd wr d legal state head memory, hacc⟩
    show (q 0, H 0, content I H wr 0) = (q₀, 0, I)
    rw [h0, hH]
    rfl
  · rintro ⟨c, c0, steps, acc⟩
    have ex : ∀ z, ∃ (q' : St) (b : Sym) (d : Mv),
        (z + 1 < T → δ (c z).1 ((c z).2.2 (c z).2.1) q' b d ∧ q' = (c (z + 1)).1 ∧
          move d (c z).2.1 (c (z + 1)).2.1 ∧
          (c (z + 1)).2.2 = Function.update (c z).2.2 (c z).2.1 b) ∧
        (z + 1 = T → δ (c z).1 ((c z).2.2 (c z).2.1) q' b d) := by
      intro z
      by_cases h : z + 1 < T
      · obtain ⟨b, d, h1, h2, h3⟩ := steps z h
        exact ⟨(c (z + 1)).1, b, d, fun _ => ⟨h1, rfl, h2, h3⟩, fun e => by omega⟩
      · obtain ⟨q', b, d, hl⟩ := loop ((c z).2.2 (c z).2.1)
        refine ⟨q', b, d, fun h' => absurd h' h, fun e => ?_⟩
        have ez : z = T - 1 := by omega
        have e1 : (c z).1 = qacc := by rw [ez]; exact acc
        rw [e1]
        exact hl
    choose q' wr d hP using ex
    have tape : ∀ z, z < T → (c z).2.2 = content I (fun z => (c z).2.1) wr z := by
      intro z
      induction z with
      | zero => intro _; exact congrArg (fun x => x.2.2) c0
      | succ z ih =>
        intro hz
        rw [((hP z).1 hz).2.2.2, ih (by omega)]
        rfl
    refine ⟨fun z => (c z).1, q', fun z => (c z).2.1, fun z => (c z).2.2 (c z).2.1, wr, d,
      congrArg (fun x => x.1) c0, congrArg (fun x => x.2.1) c0, acc, ?_, ?_, ?_, ?_⟩
    · intro z hz
      by_cases h : z + 1 < T
      · exact ((hP z).1 h).1
      · exact (hP z).2 (by omega)
    · intro z hz
      exact ((hP z).1 hz).2.1.symm
    · intro z hz
      exact ((hP z).1 hz).2.2.1
    · intro z hz
      show (c z).2.2 (c z).2.1 = content I (fun z => (c z).2.1) wr z (c z).2.1
      rw [← tape z hz]

end Memory

/-! ## Appendix A.1: the unary hierarchy -/
namespace Hierarchy

/-- The interval endpoints: `a_1 = 16` and `a_{i+1} = 2^{2^{a_i^2}}`.
The value `a 0 = 0` is not used by the paper. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 16
  | i + 2 => 2 ^ 2 ^ a (i + 1) ^ 2

theorem a_succ (i : ℕ) (hi : 1 ≤ i) : a (i + 1) = 2 ^ 2 ^ a i ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rfl

theorem a_lt (i : ℕ) : a i < a (i + 1) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · show (0 : ℕ) < 16
    decide
  · rw [a_succ i hi]
    have h1 : a i ≤ a i ^ 2 := Nat.le_self_pow (by decide) _
    have h2 : a i ^ 2 < 2 ^ a i ^ 2 := Nat.lt_two_pow_self
    have h3 : a i < 2 ^ a i := Nat.lt_two_pow_self
    exact lt_of_lt_of_le h3 (Nat.pow_le_pow_right (by decide) (by omega))

theorem le_a (i : ℕ) : i ≤ a i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => have := a_lt i; omega

theorem sixteen_le (i : ℕ) (hi : 1 ≤ i) : 16 ≤ a i := by
  induction i, hi using Nat.le_induction with
  | base => exact le_rfl
  | succ i _ ih => have := a_lt i; omega

/-- The code used at stage `i`: the number of trailing zeros of `i`. -/
def code (i : ℕ) : ℕ := padicValNat 2 i

/-- The enumeration has repetitions: every code is used at arbitrarily
late stages. -/
theorem code_often (m H : ℕ) : ∃ i, 1 ≤ i ∧ H ≤ i ∧ code i = m := by
  have pos : 0 < 2 ^ m := Nat.two_pow_pos m
  refine ⟨2 ^ m * (2 * H + 1), Nat.mul_pos pos (by omega), by nlinarith, ?_⟩
  have h1 : (2 : ℕ) ^ m ≠ 0 := pos.ne'
  have h2 : 2 * H + 1 ≠ 0 := by omega
  have h3 : ¬ 2 ∣ 2 * H + 1 := by omega
  unfold code
  rw [padicValNat.mul h1 h2, padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd h3, add_zero]

/-- The time bound `T(h) = 2^{h - ⌈log h⌉^2}` of Section 2.2. -/
def T (h : ℕ) : ℚ := 2 ^ ((h : ℤ) - (Nat.clog 2 h : ℤ) ^ 2)

/-- The cap `T_*(j) = ⌈j T(j)⌉`. -/
def Tstar (j : ℕ) : ℕ := ⌈(j : ℚ) * T j⌉₊

theorem T_nonneg (h : ℕ) : 0 ≤ T h := zpow_nonneg (by norm_num) _

/-- "The cap then covers its entire run": a run of at most `c T(h)` steps
is within the cap `T_*(h)` as soon as `h ≥ c`. -/
theorem cap_covers (c h : ℕ) (hc : c ≤ h) : ⌊(c : ℚ) * T h⌋₊ ≤ Tstar h := by
  have h1 : (c : ℚ) * T h ≤ (h : ℚ) * T h :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (T_nonneg h)
  exact (Nat.floor_le_ceil _).trans (Nat.ceil_mono h1)

/-- An abstract model of nondeterministic machines on unary inputs.
Machines are named by their codes; every natural number is a code
(malformed codes reject). Only the two closure properties below are
used by the diagonal argument. -/
structure Model where
  /-- machine `m` accepts `1^h` -/
  accepts : ℕ → ℕ → Prop
  /-- every branch of machine `m` on `1^h` halts within `t` steps -/
  halts : ℕ → ℕ → ℕ → Prop
  /-- bounded acceptance: machine `m` has an accepting branch on `1^h` of
  at most `t` steps -/
  bounded : ℕ → ℕ → ℕ → Prop
  /-- a time bound may be increased -/
  halts_mono : ∀ m h t t', t ≤ t' → halts m h t → halts m h t'
  /-- if every branch halts within the cap, bounded acceptance is
  acceptance -/
  cap : ∀ m h t, halts m h t → (bounded m h t ↔ accepts m h)

/-- Machine `m` decides the unary language `L` in time `O(T(h))`: for
some constant `c` and all `h ≥ c` it is correct on `1^h` and every branch
halts within `c T(h)` steps. -/
def Model.Decides (M : Model) (m : ℕ) (L : ℕ → Prop) : Prop :=
  ∃ c, ∀ h ≥ c, (M.accepts m h ↔ L h) ∧ M.halts m h ⌊(c : ℚ) * T h⌋₊

/-- **Lemma 2.3, the diagonal argument.** Let `L` satisfy the interior
rule (on `a_i < h < a_{i+1}` it is bounded acceptance of machine `code i`
on `1^{h+1}` with cap `T_*(h+1)`) and the endpoint rule (at `h = a_{i+1}`
it is the complement of bounded acceptance on `1^{a_i+1}`). Then no
machine decides `L` in time `O(T(h))`. The chain of equivalences is
`NC1.Plan.delayed`, applied to a plan whose only relevant field is the
language. That `L` is in `NTIME(2^h)` is not formalized. -/
theorem no_fast_machine (M : Model) (L : ℕ → Prop)
    (interior : ∀ i ≥ 1, ∀ h, a i < h → h < a (i + 1) →
      (L h ↔ M.bounded (code i) (h + 1) (Tstar (h + 1))))
    (endpoint : ∀ i ≥ 1, (L (a (i + 1)) ↔ ¬ M.bounded (code i) (a i + 1) (Tstar (a i + 1)))) :
    ¬ ∃ m, M.Decides m L := by
  rintro ⟨m, c, hc⟩
  let P : Plan :=
    { a := fun _ => 0, b := fun _ => 0, C := 0, J := 0, last := fun _ => 0, start := 0,
      W := fun h => PLift (L h), wDepth := fun _ _ => 0, cap := fun _ => 0,
      cheap := fun _ _ => True, depth := fun _ _ => 0, limit := fun _ => 0,
      loss := fun _ => 0, rate := fun _ => 0, target := fun _ _ _ => false,
      allowed := fun _ _ _ _ _ => True }
  have iffL : ∀ h, Nonempty (P.W h) ↔ L h := fun h => ⟨fun ⟨⟨x⟩⟩ => x, fun x => ⟨⟨x⟩⟩⟩
  have diag : P.DiagonalSchedule (fun m h => M.bounded m h (Tstar h)) := by
    intro m H
    obtain ⟨i, hi1, hiH, rfl⟩ := code_often m H
    refine ⟨a i + 1, a (i + 1), by have := le_a i; omega, a_lt i, fun j vj je => ?_, ?_⟩
    · rw [iffL]
      exact interior i hi1 j (by omega) je
    · rw [iffL]
      exact endpoint i hi1
  refine P.delayed diag m c fun h hh => ?_
  rw [iffL]
  obtain ⟨dec, halt⟩ := hc h hh
  rw [← dec]
  exact (M.cap m h _ (M.halts_mono m h _ _ (cap_covers c h hh) halt)).symm

theorem a_strictMono : StrictMono a := strictMono_nat_of_lt_succ a_lt

/-- The diagonal language of the proof of Lemma 2.3. It rejects the
lengths `h ≤ a_1`. On `a_i < h < a_{i+1}` it is bounded acceptance of
machine `code i` on `1^{h+1}` with cap `T_*(h+1)`. At `h = a_{i+1}` it is
the complement of bounded acceptance of that machine on `1^{a_i+1}`. -/
def diag (M : Model) (h : ℕ) : Prop :=
  (∃ i, 1 ≤ i ∧ a i < h ∧ h < a (i + 1) ∧ M.bounded (code i) (h + 1) (Tstar (h + 1))) ∨
  (∃ i, 1 ≤ i ∧ h = a (i + 1) ∧ ¬ M.bounded (code i) (a i + 1) (Tstar (a i + 1)))

theorem diag_interior (M : Model) (i : ℕ) (hi : 1 ≤ i) (h : ℕ) (lo : a i < h)
    (up : h < a (i + 1)) : diag M h ↔ M.bounded (code i) (h + 1) (Tstar (h + 1)) := by
  constructor
  · rintro (⟨j, _, l, u, b⟩ | ⟨j, _, e, _⟩)
    · have h1 := a_strictMono.lt_iff_lt.mp (lt_trans l up)
      have h2 := a_strictMono.lt_iff_lt.mp (lt_trans lo u)
      have e : j = i := by omega
      subst e
      exact b
    · exfalso
      subst e
      have h1 := a_strictMono.lt_iff_lt.mp lo
      have h2 := a_strictMono.lt_iff_lt.mp up
      omega
  · intro b
    exact Or.inl ⟨i, hi, lo, up, b⟩

theorem diag_endpoint (M : Model) (i : ℕ) (hi : 1 ≤ i) :
    diag M (a (i + 1)) ↔ ¬ M.bounded (code i) (a i + 1) (Tstar (a i + 1)) := by
  constructor
  · rintro (⟨j, _, l, u, _⟩ | ⟨j, _, e, b⟩)
    · exfalso
      have h1 := a_strictMono.lt_iff_lt.mp l
      have h2 := a_strictMono.lt_iff_lt.mp u
      omega
    · have h1 := a_strictMono.injective e
      have e' : j = i := by omega
      subst e'
      exact b
  · intro b
    exact Or.inr ⟨i, hi, rfl, b⟩

/-- **Lemma 2.3, lower bound.** No machine decides the diagonal language
in time `O(T(h))`. -/
theorem unary_hierarchy (M : Model) : ¬ ∃ m, M.Decides m (diag M) :=
  no_fast_machine M (diag M) (fun i hi h lo up => diag_interior M i hi h lo up)
    (fun i hi => diag_endpoint M i hi)

theorem T_eq (h : ℕ) : T h = 2 ^ h / 2 ^ Nat.clog 2 h ^ 2 := by
  unfold T
  rw [zpow_sub₀ (by norm_num), zpow_natCast]
  congr 1

/-- "Interior simulations take `T_*(h+1) poly(h) = O(2^h)` time": for
`j = h + 1` and `⌈log j⌉ ≥ k + 1`, `T_*(j) j^k ≤ 2^j + j^k`. -/
theorem interior_time (k j : ℕ) (hk : k + 1 ≤ Nat.clog 2 j) :
    (Tstar j : ℚ) * (j : ℚ) ^ k ≤ 2 ^ j + (j : ℚ) ^ k := by
  have hj : j ≤ 2 ^ Nat.clog 2 j := Nat.le_pow_clog (by decide) j
  have p : j ^ (k + 1) ≤ 2 ^ Nat.clog 2 j ^ 2 :=
    calc j ^ (k + 1) ≤ (2 ^ Nat.clog 2 j) ^ (k + 1) := Nat.pow_le_pow_left hj _
      _ = 2 ^ (Nat.clog 2 j * (k + 1)) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ Nat.clog 2 j ^ 2 := Nat.pow_le_pow_right (by decide)
          (by rw [pow_two]; exact Nat.mul_le_mul_left _ hk)
  have pQ : (j : ℚ) ^ (k + 1) ≤ 2 ^ Nat.clog 2 j ^ 2 := by exact_mod_cast p
  have pos : (0 : ℚ) < 2 ^ Nat.clog 2 j ^ 2 := by positivity
  have main : (j : ℚ) * T j * (j : ℚ) ^ k ≤ 2 ^ j := by
    rw [T_eq, show (j : ℚ) * (2 ^ j / 2 ^ Nat.clog 2 j ^ 2) * (j : ℚ) ^ k =
      (j : ℚ) ^ (k + 1) * 2 ^ j / 2 ^ Nat.clog 2 j ^ 2 by ring, div_le_iff₀ pos, mul_comm]
    exact mul_le_mul_of_nonneg_left pQ (by positivity)
  have ceil : (Tstar j : ℚ) ≤ (j : ℚ) * T j + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg j) (T_nonneg j))).le
  have jk : (0 : ℚ) ≤ (j : ℚ) ^ k := by positivity
  calc (Tstar j : ℚ) * (j : ℚ) ^ k ≤ ((j : ℚ) * T j + 1) * (j : ℚ) ^ k :=
        mul_le_mul_of_nonneg_right ceil jk
    _ = (j : ℚ) * T j * (j : ℚ) ^ k + (j : ℚ) ^ k := by ring
    _ ≤ 2 ^ j + (j : ℚ) ^ k := by linarith

theorem Tstar_le (j : ℕ) : Tstar j ≤ j * 2 ^ j := by
  have sq : (0 : ℤ) ≤ (Nat.clog 2 j : ℤ) ^ 2 := by positivity
  have t : T j ≤ 2 ^ (j : ℤ) := by
    unfold T
    exact zpow_le_zpow_right₀ (by norm_num) (by linarith)
  unfold Tstar
  apply Nat.ceil_le.mpr
  push_cast
  calc (j : ℚ) * T j ≤ j * 2 ^ (j : ℤ) := mul_le_mul_of_nonneg_left t (by positivity)
    _ = (j : ℚ) * 2 ^ j := by rw [zpow_natCast]

/-- "Endpoint enumeration takes `2^{O(T_*(a_i+1))} ≤ h`" at `h = a_{i+1}`,
for every constant `C` and every stage with `C ≤ a_i`. -/
theorem endpoint_time (C i : ℕ) (hi : 1 ≤ i) (hC : C ≤ a i) :
    2 ^ (C * Tstar (a i + 1)) ≤ a (i + 1) := by
  have hx := sixteen_le i hi
  rw [a_succ i hi]
  apply Nat.pow_le_pow_right (by decide)
  have t := Tstar_le (a i + 1)
  have h1 : a i + 1 ≤ 2 ^ a i := Nat.lt_two_pow_self
  have h2 : C ≤ 2 ^ a i := le_trans hC (le_of_lt Nat.lt_two_pow_self)
  calc C * Tstar (a i + 1) ≤ 2 ^ a i * ((a i + 1) * 2 ^ (a i + 1)) := Nat.mul_le_mul h2 t
    _ ≤ 2 ^ a i * (2 ^ a i * 2 ^ (a i + 1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h1)
    _ = 2 ^ (3 * a i + 1) := by ring
    _ ≤ 2 ^ a i ^ 2 := Nat.pow_le_pow_right (by decide) (by nlinarith)

end Hierarchy

/-! ## Section 2.3: the arithmetic of Steps 2 and 3 and of the simulation -/
namespace Timing

/-- Step 2: the outer coordinates. With `M = ⌊(n - s₀)/k⌋` there are
`r = n - s₀ - kM < k` outer coordinates, and `r + kM = n - s₀`. -/
theorem outer (n s₀ k : ℕ) (hk : 1 ≤ k) :
    n - s₀ - k * ((n - s₀) / k) < k ∧ n - s₀ - k * ((n - s₀) / k) + k * ((n - s₀) / k) = n - s₀ := by
  have h1 := Nat.div_add_mod (n - s₀) k
  have h2 := Nat.mod_lt (n - s₀) hk
  constructor <;> omega

/-- Step 3: tabulating the `X_i` is within the cost of the summation,
`(k-1)M + b ≤ kM`, as `b ≤ M`. -/
theorem tabulate (k M b : ℕ) (hk : 1 ≤ k) (hb : b ≤ M) : (k - 1) * M + b ≤ k * M := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]
  omega

/-- Step 3: the guess is within the bound, `n - M + B ≤ n - s₀`, as
`b = s₀ + 3B ≤ M`. -/
theorem guess (n M B s₀ : ℕ) (hb : s₀ + 3 * B ≤ M) (hM : M ≤ n) : n - M + B ≤ n - s₀ := by
  omega

theorem pow_bound : ∀ m, 20 ≤ m → 4 * (m + 1) ^ 4 ≤ 2 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h1 : 21 * (m + 1) ≤ (m + 1) ^ 2 := by nlinarith
    have h2 : 21 * (m + 1) ^ 2 ≤ (m + 1) ^ 3 := by nlinarith
    have h3 : 21 * (m + 1) ^ 3 ≤ (m + 1) ^ 4 := by nlinarith
    have step : (m + 1 + 1) ^ 4 ≤ 2 * (m + 1) ^ 4 := by nlinarith
    rw [pow_succ 2 m]
    omega

/-- Step 2: for `n > 2^20` the `s₀ = 2⌈log n⌉^2` reserved coordinates
are at most `B = ⌊√n⌋`. -/
theorem reserved (n : ℕ) (hn : 2 ^ 20 < n) : 2 * Nat.clog 2 n ^ 2 ≤ Nat.sqrt n := by
  have hL : 20 < Nat.clog 2 n := (Nat.lt_clog_iff_pow_lt (by decide)).mpr hn
  have h1 : 2 ^ (Nat.clog 2 n).pred < n := Nat.pow_pred_clog_lt_self (by decide) (by omega)
  obtain ⟨m, hm⟩ : ∃ m, Nat.clog 2 n = m + 1 := ⟨Nat.clog 2 n - 1, by omega⟩
  rw [hm] at h1 ⊢
  have h2 := pow_bound m (by omega)
  rw [Nat.pred_succ] at h1
  rw [Nat.le_sqrt']
  have e : (2 * (m + 1) ^ 2) ^ 2 = 4 * (m + 1) ^ 4 := by ring
  omega

/-- Step 2: `b = s₀ + 3B ≤ 4√n` for `n > 2^20`. -/
theorem b_le (n : ℕ) (hn : 2 ^ 20 < n) :
    (2 * Nat.clog 2 n ^ 2 + 3 * Nat.sqrt n) ^ 2 ≤ 16 * n := by
  have h1 := reserved n hn
  have h2 := Nat.sqrt_le' n
  have h3 : (2 * Nat.clog 2 n ^ 2 + 3 * Nat.sqrt n) ^ 2 ≤ (4 * Nat.sqrt n) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have e : (4 * Nat.sqrt n) ^ 2 = 16 * Nat.sqrt n ^ 2 := by ring
  omega

/-- Step 2: the hypothesis of the summation lemma, `1024 k^10 b ≤ M`, for
`n ≥ 2^96`, where `k = 2^{⌊(log n)/32⌋}`, `s₀ = 2⌈log n⌉^2`,
`M = ⌊(n - s₀)/k⌋`, `B = ⌊√n⌋` and `b = s₀ + 3B`. The paper says
`1024 k^10 b = O(n^{26/32}) = o(M)`. -/
theorem blocks_large (n : ℕ) (hn : 2 ^ 96 ≤ n) :
    1024 * (2 ^ (Nat.log 2 n / 32)) ^ 10 * (2 * Nat.clog 2 n ^ 2 + 3 * Nat.sqrt n) ≤
      (n - 2 * Nat.clog 2 n ^ 2) / 2 ^ (Nat.log 2 n / 32) := by
  have big : (0 : ℕ) < 2 ^ 96 := by norm_num
  have n0 : n ≠ 0 := by omega
  have hl : 96 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
  have hs := reserved n (lt_of_lt_of_le (by norm_num) hn)
  have k8 : 2 ^ 3 ≤ 2 ^ (Nat.log 2 n / 32) := Nat.pow_le_pow_right (by decide) (by omega)
  have k32 : (2 ^ (Nat.log 2 n / 32)) ^ 32 ≤ n := by
    rw [← pow_mul]
    exact le_trans (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _))
      (Nat.pow_log_le_self 2 n0)
  have hB : (2 ^ (Nat.log 2 n / 32)) ^ 16 ≤ Nat.sqrt n := by
    rw [Nat.le_sqrt', ← pow_mul]
    exact k32
  have hBB := Nat.sqrt_le' n
  generalize Nat.sqrt n = B at hs hB hBB ⊢
  generalize 2 * Nat.clog 2 n ^ 2 = s₀ at hs ⊢
  generalize 2 ^ (Nat.log 2 n / 32) = k at k8 k32 hB ⊢
  have kpos : 0 < k := lt_of_lt_of_le (by norm_num) k8
  rw [Nat.le_div_iff_mul_le kpos]
  have k5 : 4097 ≤ k ^ 5 := le_trans (by norm_num) (Nat.pow_le_pow_left k8 5)
  have k11 : 0 < k ^ 11 := by positivity
  have c1 : 4097 * (k ^ 11 * B) ≤ k ^ 16 * B := by
    have h : 4097 * k ^ 11 ≤ k ^ 5 * k ^ 11 := Nat.mul_le_mul_right _ k5
    calc 4097 * (k ^ 11 * B) = 4097 * k ^ 11 * B := by ring
      _ ≤ k ^ 5 * k ^ 11 * B := Nat.mul_le_mul_right _ h
      _ = k ^ 16 * B := by ring
  have c2 : k ^ 16 * B ≤ B ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ hB
  have c3 : k ^ 11 * s₀ ≤ k ^ 11 * B := Nat.mul_le_mul_left _ hs
  have c4 : B ≤ k ^ 11 * B := Nat.le_mul_of_pos_left _ k11
  have e : 1024 * k ^ 10 * (s₀ + 3 * B) * k = 1024 * (k ^ 11 * s₀) + 3072 * (k ^ 11 * B) := by
    ring
  rw [e]
  omega

/-- The threshold in `blocks_large` cannot be lowered below `2^64`: at
`n = 2^64` the value of `k` jumps to `4` and `1024 k^10 b > M`. So "for
large `h`" in Step 2 means at least `n > 2^64`. -/
theorem blocks_fail (n : ℕ) (hn : n = 2 ^ 64) :
    (n - 2 * Nat.clog 2 n ^ 2) / 2 ^ (Nat.log 2 n / 32) <
      1024 * (2 ^ (Nat.log 2 n / 32)) ^ 10 * (2 * Nat.clog 2 n ^ 2 + 3 * Nat.sqrt n) := by
  have h1 : Nat.log 2 n = 64 := by rw [hn]; exact Nat.log_pow (by decide) 64
  have h2 : Nat.clog 2 n = 64 := by rw [hn]; exact Nat.clog_pow 2 64 (by decide)
  have h3 : Nat.sqrt n = 2 ^ 32 := by
    rw [hn, show (2 : ℕ) ^ 64 = (2 ^ 32) ^ 2 by norm_num]
    exact Nat.sqrt_eq' _
  rw [h1, h2, h3, hn]
  norm_num

/-- Step 3 uses `b ≤ M`. -/
theorem b_le_M (n : ℕ) (hn : 2 ^ 96 ≤ n) :
    2 * Nat.clog 2 n ^ 2 + 3 * Nat.sqrt n ≤
      (n - 2 * Nat.clog 2 n ^ 2) / 2 ^ (Nat.log 2 n / 32) :=
  le_trans (Nat.le_mul_of_pos_left _ (by positivity)) (blocks_large n hn)

/-- Step 2: the count in (2) is at most `2^{s₀}` and fits in `w = s₀ + 1`
bits. -/
theorem count_fits (s₀ c : ℕ) (h : c ≤ 2 ^ s₀) : c < 2 ^ (s₀ + 1) := by
  have := Nat.two_pow_pos s₀
  rw [pow_succ]
  omega

/-- "Simulation on tapes", the final comparison. Let `n = h + c₁` and
`s₀ = 2⌈log n⌉^2`. A running time `2^{n - s₀} n^c` is at most
`T(h) = 2^{h - ⌈log h⌉^2}` as soon as `⌈log n⌉ ≥ c₁ + c`. Here the
inequality is multiplied out. -/
theorem time_vs_gap (h c₁ c : ℕ) (large : c₁ + c ≤ Nat.clog 2 (h + c₁)) :
    2 ^ (h + c₁) * (h + c₁) ^ c * 2 ^ Nat.clog 2 h ^ 2 ≤
      2 ^ h * 2 ^ (2 * Nat.clog 2 (h + c₁) ^ 2) := by
  have hn : h + c₁ ≤ 2 ^ Nat.clog 2 (h + c₁) := Nat.le_pow_clog (by decide) _
  have hl : Nat.clog 2 h ≤ Nat.clog 2 (h + c₁) := Nat.clog_mono_right 2 (by omega)
  generalize Nat.clog 2 (h + c₁) = L at large hn hl ⊢
  generalize Nat.clog 2 h = l at hl ⊢
  have p1 : (h + c₁) ^ c ≤ 2 ^ (L * c) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hn c
  have p2 : 2 ^ l ^ 2 ≤ 2 ^ L ^ 2 :=
    Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left hl 2)
  have q1 : c₁ ≤ L * c₁ := by
    rcases Nat.eq_zero_or_pos L with z | pos
    · have : c₁ = 0 := by omega
      simp [this]
    · exact Nat.le_mul_of_pos_left _ pos
  have q2 : L * (c₁ + c) ≤ L * L := Nat.mul_le_mul_left L large
  have e : c₁ + L * c + L ^ 2 ≤ 2 * L ^ 2 := by nlinarith
  calc 2 ^ (h + c₁) * (h + c₁) ^ c * 2 ^ l ^ 2
      ≤ 2 ^ (h + c₁) * 2 ^ (L * c) * 2 ^ L ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ p1) p2
    _ = 2 ^ (h + (c₁ + L * c + L ^ 2)) := by ring
    _ ≤ 2 ^ (h + 2 * L ^ 2) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 2 ^ h * 2 ^ (2 * L ^ 2) := pow_add _ _ _

/-- "There are `O(log U) = O(n)` passes": the bound `U = 2^{n - s₀} n^c`
on the number of steps is at most `2^n` when `c ≤ 2⌈log n⌉`. -/
theorem passes (n c : ℕ) (hc : c ≤ 2 * Nat.clog 2 n) (hs : 2 * Nat.clog 2 n ^ 2 ≤ n) :
    2 ^ (n - 2 * Nat.clog 2 n ^ 2) * n ^ c ≤ 2 ^ n := by
  have hn : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
  generalize Nat.clog 2 n = L at hc hs hn
  have p1 : n ^ c ≤ 2 ^ (L * c) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hn c
  have p2 : L * c ≤ 2 * L ^ 2 := by nlinarith [Nat.mul_le_mul_left L hc]
  calc 2 ^ (n - 2 * L ^ 2) * n ^ c ≤ 2 ^ (n - 2 * L ^ 2) * 2 ^ (2 * L ^ 2) :=
        Nat.mul_le_mul_left _ (le_trans p1 (Nat.pow_le_pow_right (by decide) p2))
    _ = 2 ^ n := by
        rw [← pow_add]
        congr 1
        omega

/-- "Simulation on tapes", the final comparison, in the form of the
paper: `2^{n - s₀} n^c ≤ T(h)` for `n = h + c₁`, `s₀ = 2⌈log n⌉^2` and
`⌈log n⌉ ≥ c₁ + c`. -/
theorem N_time (h c₁ c : ℕ) (large : c₁ + c ≤ Nat.clog 2 (h + c₁)) :
    (2 : ℚ) ^ (((h + c₁ : ℕ) : ℤ) - 2 * (Nat.clog 2 (h + c₁) : ℤ) ^ 2) * ((h + c₁ : ℕ) : ℚ) ^ c ≤
      Hierarchy.T h := by
  have key : (2 : ℚ) ^ (h + c₁) * ((h + c₁ : ℕ) : ℚ) ^ c * 2 ^ Nat.clog 2 h ^ 2 ≤
      2 ^ h * 2 ^ (2 * Nat.clog 2 (h + c₁) ^ 2) := by
    exact_mod_cast time_vs_gap h c₁ c large
  have two : (2 : ℚ) ≠ 0 := by norm_num
  have e1 : (2 : ℚ) ^ (((h + c₁ : ℕ) : ℤ) - 2 * (Nat.clog 2 (h + c₁) : ℤ) ^ 2) =
      2 ^ (h + c₁) / 2 ^ (2 * Nat.clog 2 (h + c₁) ^ 2) := by
    rw [zpow_sub₀ two, zpow_natCast]
    congr 1
  have e2 := Hierarchy.T_eq h
  have pb : (0 : ℚ) < 2 ^ (2 * Nat.clog 2 (h + c₁) ^ 2) := by positivity
  have pd : (0 : ℚ) < 2 ^ Nat.clog 2 h ^ 2 := by positivity
  rw [e1, e2, le_div_iff₀ pd, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ pb]
  exact key

end Timing

/-! ## Appendix A.2: ingredients of the easy witness lemma -/
namespace EasyWitness

section Extension
variable {F : Type} [Field F] {a : ℕ}

/-- The multilinear extension of a table on `a` bits, obtained by
interpolation on the Boolean cube. -/
def mle (f : (Fin a → Bool) → F) (z : Fin a → F) : F :=
  ∑ x : Fin a → Bool, f x * ∏ i, (if x i then z i else 1 - z i)

/-- The multilinear extension agrees with the table on Boolean points. -/
theorem mle_bool (f : (Fin a → Bool) → F) (y : Fin a → Bool) :
    mle f (fun i => if y i then 1 else 0) = f y := by
  unfold mle
  rw [Finset.sum_eq_single y]
  · rw [Finset.prod_eq_one, mul_one]
    intro i _
    by_cases hy : y i = true <;> simp [hy]
  · intro x _ hx
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra h
      exact hx (funext fun i => not_not.mp fun hi => h ⟨i, hi⟩)
    rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
    by_cases hx' : x i = true <;> by_cases hy' : y i = true <;> simp [hx', hy'] at hi ⊢
  · intro h
    exact absurd (Finset.mem_univ y) h

/-- A bit as a field element. -/
def bit (b : Bool) : F := if b then 1 else 0

/-- Arithmetization of negation by `1 - x`. -/
theorem arith_not (b : Bool) : (1 : F) - bit b = bit (!b) := by
  cases b <;> simp [bit]

/-- Arithmetization of conjunction by `xy`. -/
theorem arith_and (b c : Bool) : (bit b : F) * bit c = bit (b && c) := by
  cases b <;> cases c <;> simp [bit]

/-- Arithmetization of disjunction by `x + y - xy`. -/
theorem arith_or (b c : Bool) : (bit b : F) + bit c - bit b * bit c = bit (b || c) := by
  cases b <;> cases c <;> simp [bit]

/-- Multilinearization: `(1 - X) P_0 + X P_1` agrees with `P` at Boolean
values of the variable. -/
theorem linearize (P : F → F) (b : Bool) : (1 - bit b) * P 0 + bit b * P 1 = P (bit b) := by
  cases b <;> simp [bit]

/-- "Solve for `α` so `C(t₀) = z₀`." -/
theorem curve_anchor (x z₀ β t₀ : F) (h : t₀ ≠ 0) :
    x + (z₀ - x - β * t₀ ^ 2) / t₀ * t₀ + β * t₀ ^ 2 = z₀ := by
  field_simp
  ring

/-- At distinct nonzero parameters the points of the curve are pairwise
independent, by the two-by-two Vandermonde determinant: every pair of
values is taken for exactly one pair of coefficients. This is stated for
one coordinate; the coordinates of the curve are independent. -/
theorem curve_pair (x t₁ t₂ : F) (h₁ : t₁ ≠ 0) (h₂ : t₂ ≠ 0) (h₁₂ : t₁ ≠ t₂) (y₁ y₂ : F) :
    ∃! p : F × F, x + p.1 * t₁ + p.2 * t₁ ^ 2 = y₁ ∧ x + p.1 * t₂ + p.2 * t₂ ^ 2 = y₂ := by
  have h₃ : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr h₁₂.symm
  have den : t₁ * t₂ * (t₂ - t₁) ≠ 0 := mul_ne_zero (mul_ne_zero h₁ h₂) h₃
  refine ⟨((t₂ ^ 2 * (y₁ - x) - t₁ ^ 2 * (y₂ - x)) / (t₁ * t₂ * (t₂ - t₁)),
    (t₁ * (y₂ - x) - t₂ * (y₁ - x)) / (t₁ * t₂ * (t₂ - t₁))), ⟨?_, ?_⟩, ?_⟩
  · show x + (t₂ ^ 2 * (y₁ - x) - t₁ ^ 2 * (y₂ - x)) / (t₁ * t₂ * (t₂ - t₁)) * t₁ +
      (t₁ * (y₂ - x) - t₂ * (y₁ - x)) / (t₁ * t₂ * (t₂ - t₁)) * t₁ ^ 2 = y₁
    field_simp
    ring
  · show x + (t₂ ^ 2 * (y₁ - x) - t₁ ^ 2 * (y₂ - x)) / (t₁ * t₂ * (t₂ - t₁)) * t₂ +
      (t₁ * (y₂ - x) - t₂ * (y₁ - x)) / (t₁ * t₂ * (t₂ - t₁)) * t₂ ^ 2 = y₂
    field_simp
    ring
  · rintro ⟨α, β⟩ ⟨e₁, e₂⟩
    subst e₁ e₂
    refine Prod.ext ?_ ?_
    · show α = _
      rw [eq_div_iff den]
      ring
    · show β = _
      rw [eq_div_iff den]
      ring

/-- The multilinear extension along a curve whose coordinates are the
polynomials `c i`, as a polynomial in the parameter. -/
def mleCurve (f : (Fin a → Bool) → F) (c : Fin a → Polynomial F) : Polynomial F :=
  ∑ x : Fin a → Bool, Polynomial.C (f x) * ∏ i, (if x i then c i else 1 - c i)

theorem mleCurve_eval (f : (Fin a → Bool) → F) (c : Fin a → Polynomial F) (t : F) :
    (mleCurve f c).eval t = mle f (fun i => (c i).eval t) := by
  unfold mleCurve mle
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : x i = true <;> simp [h]

theorem mleCurve_degree (f : (Fin a → Bool) → F) (c : Fin a → Polynomial F) (d : ℕ)
    (hc : ∀ i, (c i).natDegree ≤ d) : (mleCurve f c).natDegree ≤ d * a := by
  unfold mleCurve
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun x _ => ?_
  refine le_trans (Polynomial.natDegree_C_mul_le _ _)
    (le_trans (Polynomial.natDegree_prod_le _ _) ?_)
  have each : ∀ i, (if x i = true then c i else 1 - c i).natDegree ≤ d := by
    intro i
    split
    · exact hc i
    · exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) (hc i))
  calc ∑ i, (if x i = true then c i else 1 - c i).natDegree
      ≤ ∑ _i : Fin a, d := Finset.sum_le_sum fun i _ => each i
    _ = d * a := by simp [mul_comm]

/-- "Put `D = 2a`": along the curve `C(t) = x + αt + βt^2` the multilinear
extension is a polynomial of degree at most `2a` in `t`. -/
theorem curve_degree (f : (Fin a → Bool) → F) (x α β : Fin a → F) :
    (mleCurve f fun i => Polynomial.C (β i) * Polynomial.X ^ 2 +
      Polynomial.C (α i) * Polynomial.X + Polynomial.C (x i)).natDegree ≤ 2 * a :=
  mleCurve_degree f _ 2 fun _ => Polynomial.natDegree_quadratic_le

/-- The constant term of the extension along the curve is its value at
the target `x`. For a Boolean target this is the table entry, by
`mle_bool`. -/
theorem curve_constant (f : (Fin a → Bool) → F) (x α β : Fin a → F) :
    (mleCurve f fun i => Polynomial.C (β i) * Polynomial.X ^ 2 +
      Polynomial.C (α i) * Polynomial.X + Polynomial.C (x i)).eval 0 = mle f x := by
  rw [mleCurve_eval]
  congr 1
  funext i
  simp

end Extension

/-- The count of candidate polynomials. If `L` candidates each hit the
lists at more than `τ` parameters and two candidates share at most `D`
hits, the union of their hits has more than `Q = q ε^{-2}` elements, as
soon as `L τ ≥ 2Q` and `L D < τ`. This is the arithmetic
`L τ - \binom L2 D > q ε^{-2}`. -/
theorem candidates (L τ D Q : ℚ) (hL : 0 < L) (hD : 0 ≤ D) (many : 2 * Q ≤ L * τ)
    (small : L * D < τ) : Q < L * τ - L * (L - 1) / 2 * D := by
  nlinarith [mul_lt_mul_of_pos_left small hL, mul_nonneg hL.le hD]

/-- The choice of `q`. Write `E = ε^{-1} = 100r`, so that
`L = 2qε^{-2}/τ = 8E^3`, `D = 2a` and `τ = εq/4 = q/(4E)`. If
`q ≥ 10^6 (a+1) ε^{-4}` then `L D < τ`, the chance `L D/(q-1)` of a false
match is below `1/20`, and the Chebyshev error `16/(ε^2 q)` is at most
`1/20`. -/
theorem choice_of_q (a E q : ℕ) (hE : 1 ≤ E) (hq : 10 ^ 6 * (a + 1) * E ^ 4 ≤ q) :
    4 * E * (8 * E ^ 3 * (2 * a)) < q ∧ 20 * (8 * E ^ 3 * (2 * a)) < q - 1 ∧
      20 * (16 * E ^ 2) ≤ q := by
  have e4 : 1 ≤ E ^ 4 := Nat.one_le_pow _ _ hE
  have e3 : E ^ 3 ≤ E ^ 4 := Nat.pow_le_pow_right hE (by decide)
  have e2 : E ^ 2 ≤ E ^ 4 := Nat.pow_le_pow_right hE (by decide)
  have a3 : a * E ^ 3 ≤ a * E ^ 4 := Nat.mul_le_mul_left _ e3
  have x1 : 4 * E * (8 * E ^ 3 * (2 * a)) = 64 * (a * E ^ 4) := by ring
  have x2 : 20 * (8 * E ^ 3 * (2 * a)) = 320 * (a * E ^ 3) := by ring
  have x3 : 10 ^ 6 * (a + 1) * E ^ 4 = 1000000 * (a * E ^ 4) + 1000000 * E ^ 4 := by ring
  rw [x1, x2]
  rw [x3] at hq
  refine ⟨by omega, by omega, by omega⟩

/-- The hybrid argument. If the acceptance probability rises from at most
`1/3` to `1` along `r` replacements, some replacement increases it by at
least `2/(3r)`. -/
theorem hybrid (r : ℕ) (hr : 0 < r) (p : ℕ → ℚ) (h0 : p 0 ≤ 1 / 3) (h1 : p r = 1) :
    ∃ i < r, 2 / (3 * (r : ℚ)) ≤ p (i + 1) - p i := by
  by_contra no'
  have no : ∀ i < r, p (i + 1) - p i < 2 / (3 * (r : ℚ)) := fun i hi =>
    not_le.mp fun h => no' ⟨i, hi, h⟩
  have hr' : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne'
  have s := Finset.sum_range_sub p r
  have lt : ∑ i ∈ range r, (p (i + 1) - p i) < ∑ _i ∈ range r, (2 / (3 * (r : ℚ))) :=
    Finset.sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hr.ne')
      (fun i hi => no i (mem_range.mp hi))
  rw [sum_const, card_range, nsmul_eq_mul] at lt
  have e : (r : ℚ) * (2 / (3 * (r : ℚ))) = 2 / 3 := by
    field_simp
  linarith

/-- The predictor: the bit `b` with higher acceptance `A b`, and the tie
bit `c` in case of a tie. -/
def predict (A : Bool → Bool) (c : Bool) : Bool := if A true = A false then c else A true

/-- The prediction advantage. With a fair tie bit, the probability that
the predictor outputs `g` exceeds `1/2` by `(A_g - A_{1-g})/2`. -/
theorem advantage (A : Bool → Bool) (g : Bool) :
    ((if predict A true = g then 1 else 0) + (if predict A false = g then 1 else 0) : ℚ) / 2 =
      1 / 2 + ((if A g then 1 else 0) - (if A (!g) then 1 else 0)) / 2 := by
  cases g <;> cases h1 : A true <;> cases h2 : A false <;> simp [predict, h1, h2] <;> norm_num

/-- The hard language exists "by counting": fewer than `2^m` strings of
length `m` (those computed by small circuits) miss some string. -/
theorem missed (m : ℕ) (S : Finset (Fin m → Bool)) (h : S.card < 2 ^ m) : ∃ x, x ∉ S := by
  by_contra no
  have all : S = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun x => not_not.mp fun hx => no ⟨x, hx⟩
  rw [all, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
  exact lt_irrefl _ h

/-- The size of a list. If the squared correlations of the listed values
sum to at most one (the sign characters are orthonormal) and each listed
correlation is at least `ε`, the list has at most `ε^{-2}` values. -/
theorem list_size {V : Type} (s : Finset V) (c : V → ℚ) (ε : ℚ) (hε : 0 < ε)
    (bessel : ∑ v ∈ s, c v ^ 2 ≤ 1) (listed : ∀ v ∈ s, ε ≤ c v) :
    (s.card : ℚ) ≤ 1 / ε ^ 2 := by
  have h : (s.card : ℚ) * ε ^ 2 ≤ ∑ v ∈ s, c v ^ 2 := by
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun v hv => pow_le_pow_left₀ hε.le (listed v hv) 2
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- The error of the interactive proof: `J` steps, each passing a false
claim with probability at most `D/q`, over a field of size `q ≥ 4JD`. -/
theorem soundness_budget (J D q : ℕ) (hq : 4 * J * D ≤ q) (pos : 0 < q) :
    (J : ℚ) * ((D : ℚ) / q) ≤ 1 / 4 := by
  have hq' : (0 : ℚ) < q := by exact_mod_cast pos
  have h : (4 * J * D : ℚ) ≤ q := by exact_mod_cast hq
  rw [← mul_div_assoc, div_le_iff₀ hq']
  linarith

/-- The arithmetic of the Chebyshev step. Let the `q - 1` nonzero
parameters hit the lists with probability `ρ ≥ ε` each, pairwise
independently. The number of hits has mean `(q-1)ρ` and variance at most
`(q-1)ρ`. Chebyshev's inequality bounds the probability of at most
`τ = εq/4` hits by `variance/(mean - τ)^2`, and this is at most
`16/(ε^2 q)`. -/
theorem chebyshev_bound (ε ρ q : ℚ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hρ : ε ≤ ρ) (hq : 4 ≤ q) :
    (q - 1) * ρ ≤ 16 / (ε ^ 2 * q) * ((q - 1) * ρ - ε * q / 4) ^ 2 := by
  have q1 : 0 ≤ q - 1 := by linarith
  have hx : (q - 1) * ε ≤ (q - 1) * ρ := mul_le_mul_of_nonneg_left hρ q1
  have hq2 : 0 ≤ ε * (q - 2) := mul_nonneg hε.le (by linarith)
  have eq0 : 0 ≤ ε * q := mul_nonneg hε.le (by linarith)
  generalize (q - 1) * ρ = x at hx ⊢
  have hx1 : ε * q ≤ 2 * x := by nlinarith
  have hx0 : 0 ≤ x := by linarith
  have sq : (x / 2) ^ 2 ≤ (x - ε * q / 4) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h3 : ε ^ 2 * q ≤ 2 * x := by
    have := mul_le_mul_of_nonneg_right hε1 eq0
    nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 hx0
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg x]

/-- The union of `L` sets of at least `τ` elements each, any two of which
share at most `D` elements, has at least `L τ - \binom L2 D` elements. -/
theorem union_bound {X : Type} [DecidableEq X] (H : ℕ → Finset X) (τ D : ℕ) : ∀ L : ℕ,
    (∀ i < L, τ ≤ (H i).card) → (∀ i < L, ∀ j < L, i ≠ j → (H i ∩ H j).card ≤ D) →
    L * τ ≤ ((range L).biUnion H).card + L.choose 2 * D := by
  intro L
  induction L with
  | zero => intro _ _; simp
  | succ L ih =>
    intro big meet
    have ih' := ih (fun i hi => big i (by omega)) (fun i hi j hj => meet i (by omega) j (by omega))
    have inter : (H L ∩ (range L).biUnion H).card ≤ L * D := by
      rw [Finset.inter_biUnion]
      calc ((range L).biUnion fun i => H L ∩ H i).card
          ≤ ∑ i ∈ range L, (H L ∩ H i).card := Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ range L, D := Finset.sum_le_sum fun i hi => by
            have := mem_range.mp hi
            exact meet L (by omega) i (by omega) (by omega)
        _ = L * D := by simp
    have cu := Finset.card_union_add_card_inter (H L) ((range L).biUnion H)
    have b := big L (by omega)
    rw [Finset.range_add_one, Finset.biUnion_insert, Nat.choose_succ_succ', Nat.choose_one_right]
    have e1 : (L + 1) * τ = L * τ + τ := by ring
    have e2 : (L + L.choose 2) * D = L * D + L.choose 2 * D := by ring
    rw [e1, e2]
    omega

/-- "By averaging at least an `ε` fraction of `z` list `f̃(z)`." If the
agreement `p z ≤ 1` has average at least `1/2 + ε`, then at least an `ε`
fraction of the points have agreement at least `1/2 + ε/2`. -/
theorem averaging {Z : Type} (s : Finset Z) (p : Z → ℚ) (ε : ℚ) (hε : 0 ≤ ε)
    (le1 : ∀ z ∈ s, p z ≤ 1) (avg : (1 / 2 + ε) * s.card ≤ ∑ z ∈ s, p z) :
    ε * s.card ≤ (s.filter fun z => 1 / 2 + ε / 2 ≤ p z).card := by
  have split := Finset.sum_filter_add_sum_filter_not s (fun z => 1 / 2 + ε / 2 ≤ p z) p
  have cards : ((s.filter fun z => 1 / 2 + ε / 2 ≤ p z).card : ℚ) +
      (s.filter fun z => ¬ 1 / 2 + ε / 2 ≤ p z).card = s.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := s) (fun z => 1 / 2 + ε / 2 ≤ p z)
  have h1 : ∑ z ∈ s.filter (fun z => 1 / 2 + ε / 2 ≤ p z), p z ≤
      (s.filter fun z => 1 / 2 + ε / 2 ≤ p z).card := by
    calc ∑ z ∈ s.filter (fun z => 1 / 2 + ε / 2 ≤ p z), p z
        ≤ (s.filter fun z => 1 / 2 + ε / 2 ≤ p z).card • (1 : ℚ) :=
          Finset.sum_le_card_nsmul _ _ _ fun z hz => le1 z (Finset.mem_filter.mp hz).1
      _ = _ := by simp
  have h2 : ∑ z ∈ s.filter (fun z => ¬ 1 / 2 + ε / 2 ≤ p z), p z ≤
      (s.filter fun z => ¬ 1 / 2 + ε / 2 ≤ p z).card * (1 / 2 + ε / 2) := by
    calc ∑ z ∈ s.filter (fun z => ¬ 1 / 2 + ε / 2 ≤ p z), p z
        ≤ (s.filter fun z => ¬ 1 / 2 + ε / 2 ≤ p z).card • (1 / 2 + ε / 2) :=
          Finset.sum_le_card_nsmul _ _ _ fun z hz =>
            le_of_lt (not_le.mp (Finset.mem_filter.mp hz).2)
      _ = _ := by rw [nsmul_eq_mul]
  have gnn : (0 : ℚ) ≤ ((s.filter fun z => 1 / 2 + ε / 2 ≤ p z).card : ℚ) := Nat.cast_nonneg _
  generalize ((s.filter fun z => 1 / 2 + ε / 2 ≤ p z).card : ℚ) = G at *
  generalize ((s.filter fun z => ¬ 1 / 2 + ε / 2 ≤ p z).card : ℚ) = Bd at *
  have gn : 0 ≤ ε * G := mul_nonneg hε gnn
  have eN : ε * (s.card : ℚ) = ε * G + ε * Bd := by rw [← cards]; ring
  nlinarith

section Design
variable {F : Type} [Field F] [DecidableEq F]

/-- Two distinct polynomials of degree at most `D` agree on at most `D`
points: "each wrong candidate agrees with the true polynomial on at most
`D` points". -/
theorem agreement (S : Finset F) (D : ℕ) (p q : Polynomial F) (hp : p.natDegree ≤ D)
    (hq : q.natDegree ≤ D) (hpq : p ≠ q) :
    (S.filter fun x => p.eval x = q.eval x).card ≤ D := by
  have ne : p - q ≠ 0 := sub_ne_zero.mpr hpq
  have deg : (p - q).natDegree ≤ D := le_trans (Polynomial.natDegree_sub_le p q) (max_le hp hq)
  have sub : (S.filter fun x => p.eval x = q.eval x).val ⊆ (p - q).roots := by
    intro x hx
    have hx' := (Finset.mem_filter.mp (Finset.mem_val.mp hx)).2
    rw [Polynomial.mem_roots ne, Polynomial.IsRoot, Polynomial.eval_sub, hx', sub_self]
  exact le_trans (Polynomial.card_le_degree_of_subset_roots sub) deg

/-- The design of the generator. The graphs of two distinct polynomials
of degree at most `d` over a domain `S` meet in at most `d` points. -/
theorem design (S : Finset F) (d : ℕ) (p q : Polynomial F) (hp : p.natDegree ≤ d)
    (hq : q.natDegree ≤ d) (hpq : p ≠ q) :
    ((S.image fun x => (x, p.eval x)) ∩ (S.image fun x => (x, q.eval x))).card ≤ d := by
  have c2 : ((S.image fun x => (x, p.eval x)) ∩ (S.image fun x => (x, q.eval x))) ⊆
      (S.filter fun x => p.eval x = q.eval x).image fun x => (x, p.eval x) := by
    intro u hu
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hu
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨y, hy, e⟩ := Finset.mem_image.mp h2
    have exy : y = x := congrArg Prod.fst e
    subst exy
    exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hx, (congrArg Prod.snd e).symm⟩, rfl⟩
  exact le_trans (Finset.card_le_card c2)
    (le_trans Finset.card_image_le (agreement S d p q hp hq hpq))

/-- The count of candidate polynomials, combinatorial part. Let `Lists`
be the set of pairs `(t, v)` with `v` in the list at the point `C(t)` of
the curve. If `L` distinct polynomials of degree at most `D` each hit the
lists at `τ` or more parameters, then `L τ - \binom L2 D ≤ |Lists|`.
With `candidates` this bounds the number of candidates. -/
theorem candidate_count (S : Finset F) (Lists : Finset (F × F)) (D τ L : ℕ)
    (p : ℕ → Polynomial F) (deg : ∀ i < L, (p i).natDegree ≤ D)
    (distinct : ∀ i < L, ∀ j < L, i ≠ j → p i ≠ p j)
    (hits : ∀ i < L, τ ≤ ((S.image fun t => (t, (p i).eval t)) ∩ Lists).card) :
    L * τ ≤ Lists.card + L.choose 2 * D := by
  have meet : ∀ i < L, ∀ j < L, i ≠ j →
      (((S.image fun t => (t, (p i).eval t)) ∩ Lists) ∩
        ((S.image fun t => (t, (p j).eval t)) ∩ Lists)).card ≤ D := fun i hi j hj ne =>
    le_trans (Finset.card_le_card
      (Finset.inter_subset_inter Finset.inter_subset_left Finset.inter_subset_left))
      (design S D (p i) (p j) (deg i hi) (deg j hj) (distinct i hi j hj ne))
  have ub := union_bound (fun i => (S.image fun t => (t, (p i).eval t)) ∩ Lists) τ D L hits meet
  have sub : ((range L).biUnion fun i => (S.image fun t => (t, (p i).eval t)) ∩ Lists) ⊆
      Lists := Finset.biUnion_subset.mpr fun i _ => Finset.inter_subset_right
  have := Finset.card_le_card sub
  omega

/-- The design has enough sets: over a field with at least `l ≥ 2`
elements there are at least `l^{⌈log r⌉+1} ≥ r` polynomials of degree at
most `⌈log r⌉`. Only the inequality is proved here. -/
theorem design_count (l r : ℕ) (hl : 2 ≤ l) : r ≤ l ^ (Nat.clog 2 r + 1) :=
  calc r ≤ 2 ^ Nat.clog 2 r := Nat.le_pow_clog (by decide) r
    _ ≤ l ^ Nat.clog 2 r := Nat.pow_le_pow_left hl _
    _ ≤ l ^ (Nat.clog 2 r + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ _)

/-- Each set of the design has the size of the domain. -/
theorem design_size (S : Finset F) (p : Polynomial F) :
    (S.image fun x => (x, p.eval x)).card = S.card :=
  Finset.card_image_of_injective _ fun _ _ e => congrArg Prod.fst e

end Design

end EasyWitness

/-! ## Comparator networks in general -/
namespace Sorting

variable {α β : Type} [LinearOrder α] [LinearOrder β]

/-- A comparator on the wires `i` and `j`: wire `i` receives the smaller
key and wire `j` the larger key. -/
def comparator (i j : ℕ) (f : ℕ → α) : ℕ → α := fun z =>
  if z = i then min (f i) (f j) else if z = j then max (f i) (f j) else f z

/-- A comparator network, as a list of comparators applied in order. -/
def runNet (l : List (ℕ × ℕ)) (f : ℕ → α) : ℕ → α :=
  l.foldl (fun g c => comparator c.1 c.2 g) f

theorem comparator_comp (φ : α → β) (mono : Monotone φ) (i j : ℕ) (f : ℕ → α) :
    comparator i j (φ ∘ f) = φ ∘ comparator i j f := by
  funext z
  simp only [comparator, Function.comp_apply, apply_ite φ, mono.map_min, mono.map_max]

theorem runNet_comp (φ : α → β) (mono : Monotone φ) : ∀ (l : List (ℕ × ℕ)) (f : ℕ → α),
    runNet l (φ ∘ f) = φ ∘ runNet l f
  | [], _ => rfl
  | c :: l, f => by
    show runNet l (comparator c.1 c.2 (φ ∘ f)) = φ ∘ runNet l (comparator c.1 c.2 f)
    rw [comparator_comp φ mono, runNet_comp φ mono l]

/-- The zero-one principle for comparator networks: a network that sorts
the first `m` wires of every input of bits sorts them for every input. -/
theorem zero_one_principle (l : List (ℕ × ℕ)) (m : ℕ)
    (sorts : ∀ (g : ℕ → Bool) (x y : ℕ), x ≤ y → y < m → runNet l g x ≤ runNet l g y)
    (f : ℕ → α) (x y : ℕ) (hxy : x ≤ y) (hy : y < m) : runNet l f x ≤ runNet l f y :=
  zeroOne m (runNet l) (runNet l) (fun φ mono f => runNet_comp φ mono l f) sorts f x y hxy hy

end Sorting

/-! ## Section 2.3 with the hierarchy: the logical skeleton of Theorem 1.1 -/
namespace Skeleton

/-- The proof of Theorem 1.1, with the lemmas that are not formalized
as named hypotheses. This extends `NC1.Elementary.decides` by the
hierarchy argument and by the comparison of the running time of `N` with
`T(h)`.

* `language`: the unary language is the diagonal language of Lemma 2.3.
* `encode`: Lemma 2.5 (local conditions), which also needs that the
  language is in `NTIME(2^h)`.
* `easy`: Step 1, from Lemma 2.4 (easy witnesses) and `NEXP ⊆ NC¹/poly`.
* `protocol`: Lemma 2.1, protocols for shallow columns.
* `machine`: Steps 2 and 3 and the simulation on tapes: some machine of
  the model accepts exactly when `N` does and halts within
  `2^{n - s₀} n^c` steps, where `n = h + c₁` and `s₀ = 2⌈log n⌉^2`.

Only `easy` depends on the assumption `NEXP ⊆ NC¹/poly`, so the theorem
says that this assumption fails once the other four inputs are proved.
None of the five hypotheses is proved in this file. -/
theorem theorem_one (M : Hierarchy.Model) (S : Elementary.Setup)
    (language : ∀ h, S.yes h ↔ Hierarchy.diag M h)
    (encode : ∀ h, S.yes h ↔ ∃ w, S.valid h w)
    (easy : ∃ H, ∀ h ≥ H, S.yes h → ∃ w, S.valid h w ∧ S.shallow h w)
    (protocol : ∃ H, ∀ h ≥ H, ∀ w, S.shallow h w → ∃ P, S.table h P = w)
    (machine : ∃ m c₁ c, ∀ h, (M.accepts m h ↔ S.accepts h) ∧
      M.halts m h ⌊(2 : ℚ) ^ (((h + c₁ : ℕ) : ℤ) - 2 * (Nat.clog 2 (h + c₁) : ℤ) ^ 2) *
        ((h + c₁ : ℕ) : ℚ) ^ c⌋₊) : False := by
  obtain ⟨H, dec⟩ := Elementary.decides S encode easy protocol
  obtain ⟨m, c₁, c, mc⟩ := machine
  apply Hierarchy.unary_hierarchy M
  refine ⟨m, 2 ^ (c₁ + c) + H + 1, fun h hh => ?_⟩
  obtain ⟨acc, halt⟩ := mc h
  have p2 := Nat.two_pow_pos (c₁ + c)
  have large : c₁ + c ≤ Nat.clog 2 (h + c₁) := by
    rcases Nat.eq_zero_or_pos (c₁ + c) with z | pos
    · omega
    · have lt : 2 ^ (c₁ + c - 1) < h + c₁ := by
        have : 2 ^ (c₁ + c - 1) < 2 ^ (c₁ + c) := Nat.pow_lt_pow_right (by decide) (by omega)
        omega
      have := (Nat.lt_clog_iff_pow_lt (by decide)).mpr lt
      omega
  have t1 := Timing.N_time h c₁ c large
  have T0 := Hierarchy.T_nonneg h
  have t2 : Hierarchy.T h ≤ ((2 ^ (c₁ + c) + H + 1 : ℕ) : ℚ) * Hierarchy.T h := by
    have one : (1 : ℚ) ≤ ((2 ^ (c₁ + c) + H + 1 : ℕ) : ℚ) := by
      exact_mod_cast Nat.le_add_left 1 _
    nlinarith
  exact ⟨acc.trans ((dec h (by omega)).trans (language h)),
    M.halts_mono m h _ _ (Nat.floor_mono (le_trans t1 t2)) halt⟩

end Skeleton
end NC1
end

#print axioms NC1.Sorting.stages_length
#print axioms NC1.Sorting.network_eq
#print axioms NC1.Sorting.network_sorts
#print axioms NC1.Sorting.network_rearranges
#print axioms NC1.Sorting.network_spec
#print axioms NC1.Sorting.zero_one_principle
#print axioms NC1.Templates.gate
#print axioms NC1.Templates.guard
#print axioms NC1.Templates.chain
#print axioms NC1.Memory.check_iff
#print axioms NC1.Memory.network_check
#print axioms NC1.Memory.sorted_check_iff
#print axioms NC1.Memory.scan_iff
#print axioms NC1.Memory.computation
#print axioms NC1.Memory.records_iff
#print axioms NC1.Hierarchy.code_often
#print axioms NC1.Hierarchy.no_fast_machine
#print axioms NC1.Hierarchy.unary_hierarchy
#print axioms NC1.Hierarchy.interior_time
#print axioms NC1.Hierarchy.endpoint_time
#print axioms NC1.Timing.outer
#print axioms NC1.Timing.b_le
#print axioms NC1.Timing.blocks_large
#print axioms NC1.Timing.blocks_fail
#print axioms NC1.Timing.passes
#print axioms NC1.Timing.time_vs_gap
#print axioms NC1.Timing.N_time
#print axioms NC1.EasyWitness.mle_bool
#print axioms NC1.EasyWitness.curve_pair
#print axioms NC1.EasyWitness.averaging
#print axioms NC1.EasyWitness.list_size
#print axioms NC1.EasyWitness.chebyshev_bound
#print axioms NC1.EasyWitness.candidates
#print axioms NC1.EasyWitness.union_bound
#print axioms NC1.EasyWitness.choice_of_q
#print axioms NC1.EasyWitness.hybrid
#print axioms NC1.EasyWitness.advantage
#print axioms NC1.EasyWitness.design
#print axioms NC1.EasyWitness.agreement
#print axioms NC1.EasyWitness.candidate_count
#print axioms NC1.EasyWitness.curve_degree
#print axioms NC1.EasyWitness.curve_constant
#print axioms NC1.Skeleton.theorem_one
