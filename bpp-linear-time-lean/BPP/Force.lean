/-
The counting argument behind the termination of `Force` (section 5.2 of
`adaptive-oracle-draft-v2.md`), in abstract form.

`G` is the class of colourings over which Force quantifies, `val` the value they give the row,
`H g` the heavy set of the row under `g`, and `a` the current state `ẽ`.  The rounds chose
`g 0, g 1, …, g (r-1)`; round `j` chose a colouring agreeing with `a` on the heavy sets added
before.  If after these rounds the class still contains colourings of both values agreeing
with `a` on everything added, then `r ≤ 2h - 2`.
-/
import BPP.LemmaA

open Finset

namespace BPP

variable {E : Type*} [DecidableEq E]

/-- One side of the count: the rounds whose value differs from that of `gb` inject into
`H gb`, and miss one of its elements. -/
theorem force_side (G : Set (Col E)) (val : Col E → Bool) (H : Col E → Finset E) (h : ℕ)
    (hH : ∀ g ∈ G, (H g).card ≤ h)
    (hconf : ∀ g ∈ G, ∀ g' ∈ G, val g ≠ val g' → ∃ w, w ∈ H g ∧ w ∈ H g' ∧ g w ≠ g' w)
    (a : Col E) {r : ℕ} (g : Fin r → Col E) (hG : ∀ j, g j ∈ G)
    (hagree : ∀ i j, i < j → ∀ w ∈ H (g i), g j w = a w)
    {gb gb' : Col E} (hgb : gb ∈ G) (hgb' : gb' ∈ G) (hne : val gb ≠ val gb')
    (hb : ∀ i, ∀ w ∈ H (g i), gb w = a w) (hb' : ∀ i, ∀ w ∈ H (g i), gb' w = a w) :
    (univ.filter fun j : Fin r => val (g j) ≠ val gb).card + 1 ≤ h := by
  classical
  set T := univ.filter fun j : Fin r => val (g j) ≠ val gb
  have ex : ∀ j : {j // j ∈ T}, ∃ w, w ∈ H (g j.1) ∧ w ∈ H gb ∧ g j.1 w ≠ gb w := fun j =>
    hconf (g j.1) (hG j.1) gb hgb (mem_filter.mp j.2).2
  choose f hf1 hf2 hf3 using ex
  obtain ⟨ws, hws, hws', hwsne⟩ := hconf gb hgb gb' hgb' hne
  -- a witness of an earlier round is not the witness of a later one
  have hlt : ∀ j j' : {j // j ∈ T}, j.1 < j'.1 → f j ≠ f j' := by
    intro j j' hjj heq
    have e1 : g j'.1 (f j) = a (f j) := hagree j.1 j'.1 hjj _ (hf1 j)
    have e2 : gb (f j) = a (f j) := hb j.1 _ (hf1 j)
    exact hf3 j' (by rw [← heq, e1, e2])
  have hinj : Function.Injective f := by
    intro j j' heq
    rcases lt_trichotomy j.1 j'.1 with hlt' | heq' | hgt
    · exact absurd heq (hlt j j' hlt')
    · exact Subtype.ext heq'
    · exact absurd heq.symm (hlt j' j hgt)
  have hnot : ws ∉ T.attach.image f := by
    intro hmem
    obtain ⟨j, -, rfl⟩ := mem_image.mp hmem
    exact hwsne ((hb j.1 _ (hf1 j)).trans (hb' j.1 _ (hf1 j)).symm)
  have hsub : insert ws (T.attach.image f) ⊆ H gb := by
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact hws
    · obtain ⟨j, -, rfl⟩ := mem_image.mp hw
      exact hf2 j
  have hcard : (insert ws (T.attach.image f)).card = T.card + 1 := by
    rw [card_insert_of_notMem hnot, card_image_of_injective _ hinj, card_attach]
  calc T.card + 1 = (insert ws (T.attach.image f)).card := hcard.symm
    _ ≤ (H gb).card := card_le_card hsub
    _ ≤ h := hH gb hgb

/-- **Termination count for Force.**  If after `r` rounds the class still contains colourings
`g0`, `g1` of values 0 and 1 that agree with the state on everything added, then
`r + 2 ≤ 2h`. -/
theorem force_rounds_le (G : Set (Col E)) (val : Col E → Bool) (H : Col E → Finset E) (h : ℕ)
    (hH : ∀ g ∈ G, (H g).card ≤ h)
    (hconf : ∀ g ∈ G, ∀ g' ∈ G, val g ≠ val g' → ∃ w, w ∈ H g ∧ w ∈ H g' ∧ g w ≠ g' w)
    (a : Col E) {r : ℕ} (g : Fin r → Col E) (hG : ∀ j, g j ∈ G)
    (hagree : ∀ i j, i < j → ∀ w ∈ H (g i), g j w = a w)
    {g0 g1 : Col E} (hg0 : g0 ∈ G) (hg1 : g1 ∈ G) (hv0 : val g0 = false) (hv1 : val g1 = true)
    (h0 : ∀ i, ∀ w ∈ H (g i), g0 w = a w) (h1 : ∀ i, ∀ w ∈ H (g i), g1 w = a w) :
    r + 2 ≤ 2 * h := by
  classical
  have s0 := force_side G val H h hH hconf a g hG hagree hg0 hg1 (by simp [hv0, hv1]) h0 h1
  have s1 := force_side G val H h hH hconf a g hG hagree hg1 hg0 (by simp [hv0, hv1]) h1 h0
  rw [hv0] at s0
  rw [hv1] at s1
  have hpart : (univ.filter fun j : Fin r => val (g j) ≠ false).card
      + (univ.filter fun j : Fin r => val (g j) ≠ true).card = r := by
    have e : (univ.filter fun j : Fin r => val (g j) ≠ true)
        = univ.filter fun j : Fin r => ¬ (val (g j) ≠ false) := by
      ext j; cases val (g j) <;> simp
    rw [e, card_filter_add_card_filter_not]
    simp
  omega

end BPP
