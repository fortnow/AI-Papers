/-
The concrete model: machines given by their computations (`BPP/Statement.lean`) form a system,
and the main theorem gives `MainStatement`.
-/
import BPP.Stage
import BPP.Statement

open Finset Classical

namespace BPP

/-- The entries queried on a run are among the entries occurring in the tree. -/
theorem DTree.queries_subset_support {E : Type*} [DecidableEq E] (c : Col E) :
    ∀ T : DTree E, DTree.queries c T ⊆ DTree.support T
  | .leaf _ => by simp [DTree.queries, DTree.support]
  | .node w l r => by
      simp only [DTree.queries, DTree.support]
      apply Finset.insert_subset_insert
      split_ifs
      · exact (DTree.queries_subset_support c r).trans Finset.subset_union_right
      · exact (DTree.queries_subset_support c l).trans Finset.subset_union_left

/-- The entry `(i, x, u)` as a function of `u`. -/
def entryOf (i : ℕ) (x : List Bool) (u : Fin (8 ^ x.length)) : Entry := ⟨i, x, u⟩

theorem entryOf_injective (i : ℕ) (x : List Bool) : Function.Injective (entryOf i x) := by
  intro u v h
  simp only [entryOf, Sigma.mk.injEq, heq_eq_eq, true_and] at h
  exact h

/-- Counting the entries of a row with a given property is counting the values `u`. -/
theorem card_filter_entry (c : Col Entry) (b : Bool) (i : ℕ) (x : List Bool) :
    (((Finset.univ : Finset (Fin (8 ^ x.length))).image (entryOf i x)).filter
        fun w => c w ≠ b).card
      = (Finset.univ.filter fun u : Fin (8 ^ x.length) => c ⟨i, x, u⟩ ≠ b).card := by
  rw [Finset.filter_image, Finset.card_image_of_injective _ (entryOf_injective i x)]
  rfl

/-- The system of a family of machines. -/
noncomputable def MachineFamily.toSys (M : MachineFamily) : Sys where
  E := Entry
  Row := ℕ × List Bool
  decE := inferInstanceAs (DecidableEq Entry)
  decRow := inferInstanceAs (DecidableEq (ℕ × List Bool))
  rowOf := fun w => (w.1, w.2.1)
  idx := fun R => R.1
  len := fun R => R.2.length
  ent := fun R => (Finset.univ : Finset (Fin (8 ^ R.2.length))).image (entryOf R.1 R.2)
  mem_ent := by
    intro w R
    constructor
    · intro h
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 h
      rfl
    · rintro rfl
      obtain ⟨i, x, u⟩ := w
      exact Finset.mem_image.2 ⟨u, Finset.mem_univ _, rfl⟩
  card_ent := by
    intro R
    rw [Finset.card_image_of_injective _ (entryOf_injective R.1 R.2), Finset.card_univ,
      Fintype.card_fin]
  rows := fun i ℓ =>
    (Finset.univ : Finset (Fin ℓ → Bool)).image (fun f => (i, List.ofFn f))
  mem_rows := by
    intro R i ℓ
    constructor
    · intro h
      obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 h
      exact ⟨rfl, List.length_ofFn⟩
    · rintro ⟨rfl, rfl⟩
      obtain ⟨i, x⟩ := R
      exact Finset.mem_image.2 ⟨x.get, Finset.mem_univ _, by rw [List.ofFn_get]⟩
  card_rows := by
    intro i ℓ
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  P := fun R => M.P R.1 R.2
  finP := fun R => M.fin R.1 R.2
  decP := fun R => Classical.decEq _
  tree := fun R => M.tree R.1 R.2
  depth_le := fun R p => M.depth_le R.1 R.2 p
  qlen := by
    intro R p c w hw
    exact M.len_le R.1 R.2 p w (DTree.queries_subset_support c _ hw)

theorem main (M : MachineFamily) : MainStatement M := by
  obtain ⟨c, hc⟩ := main_sys M.toSys
  refine ⟨c, fun i => ?_⟩
  rcases hc i with ⟨R, hR, hnv⟩ | ⟨n₀, h⟩
  · left
    obtain ⟨j, x⟩ := R
    have hj : j = i := hR
    subst hj
    exact ⟨x, hnv⟩
  · right
    refine ⟨n₀, fun x hx => ?_⟩
    obtain ⟨hval, hcard⟩ := h (i, x) rfl hx
    have hval' : Valued (M.tree i x) c := hval
    refine ⟨M.toSys.valB (i, x) c, ?_, ?_⟩
    · by_cases hb : Accepts (M.tree i x) c
      · have hv : M.toSys.valB (i, x) c = true := decide_eq_true hb
        rw [hv]
        exact hb
      · have hv : M.toSys.valB (i, x) c = false := decide_eq_false hb
        rw [hv]
        exact hval'.resolve_left hb
    · have hk := card_filter_entry c (M.toSys.valB (i, x) c) i x
      exact (congrArg (fun n => 4 * n) hk.symm).trans_le hcard

end BPP
