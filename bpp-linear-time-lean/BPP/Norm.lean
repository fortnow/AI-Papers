/-
The normalization pass (section 6): from an arbitrary colouring extending the frozen part it
produces a member with sparse errors.
-/
import BPP.Process
import BPP.Conflict

open Finset Classical

namespace BPP

namespace Data

variable {S : Sys} (D : Data S)

/-! ### Abbreviations for the normalization pass -/

section Norm

variable (d : Col S.E)

/-- The state of the normalization pass before length `n` is processed. -/
noncomputable def nst (n : ℕ) : PState S :=
  stateP (D.normRule D.r) ⟨d, D.dom⟩ n

/-- The value chosen by Force for the row `R` at its turn. -/
noncomputable def nbv (R : S.Row) : Bool :=
  D.forceB R (D.nst d (S.len R)).col

/-- The certificate set of the row `R` at its turn. -/
noncomputable def nZ (R : S.Row) : Finset S.E :=
  D.forceZ R (D.nst d (S.len R)).col

variable {d}

/-- The output extends the frozen part (as `d` does). -/
theorem norm_of_dom {w : S.E} (hw : w ∈ D.dom) : D.norm D.r d w = d w :=
  outP_of_frozen (D.normRule D.r) ⟨d, D.dom⟩ (w := w) hw

/-- The output agrees with the state at the turn of `R` on the certificate set of `R`. -/
theorem norm_Z {R : S.Row} {w : S.E} (hp : D.proc D.r R) (hw : w ∈ D.nZ d R) :
    D.norm D.r d w = (D.nst d (S.len R)).col w :=
  outP_Z (D.normRule D.r) ⟨d, D.dom⟩ (R := R) hp hw

/-- An entry of a processed row that does not carry the forced value was frozen: it is in the
frozen part or it is a long entry of the certificate set of a processed row. -/
theorem norm_rw {R : S.Row} {w : S.E} (hp : D.proc D.r R) (hw : w ∈ S.ent R)
    (hne : D.norm D.r d w ≠ D.nbv d R) :
    w ∈ D.dom ∨ ∃ R', D.proc D.r R' ∧ w ∈ D.nZ d R' ∧ S.long w R' := by
  have hfr : w ∈ (stateP (D.normRule D.r) ⟨d, D.dom⟩ (S.len R + 1)).fr := by
    by_contra hfr
    exact hne (outP_rewritten (D.normRule D.r) ⟨d, D.dom⟩ (R := R) hp trivial hw hfr)
  rw [stateP_fr_eq] at hfr
  rcases hfr with hdom | ⟨R', hp', -, hZ', hl⟩
  · exact Or.inl hdom
  · exact Or.inr ⟨R', hp', hZ', hl⟩

/-- The value of a processed row under the output is the forced value, provided the output is
a member one position below. -/
theorem norm_val (hD : D.Std) (hC : ∀ i, 1 ≤ i → i ≤ D.r → D.Conf i) {R : S.Row}
    (hp : D.proc D.r R) (he : D.norm D.r d ∈ D.Mem (D.pos R - 1) (D.rhoMin / 16)) :
    S.valB R (D.norm D.r d) = D.nbv d R := by
  have h1 := hp.2.1
  have hle := hp.2.2
  have hρ := D.rho_pos (D.pos R)
  have hmin := D.rhoMin_le hD.toWF h1 hle
  have he8 : D.norm D.r d ∈ D.Mem (D.pos R - 1) (D.rho (D.pos R) / 8) :=
    D.Mem_mono le_rfl (by linarith) he
  exact D.forceB_eq hD h1 (hC (D.pos R) h1 hle) ⟨he8, fun w hw => D.norm_Z hp hw⟩

/-- The count of wrong entries of a processed row whose value under the output is the forced
value. -/
theorem norm_card_wrong_le (hD : D.Std) {R : S.Row} (hp : D.proc D.r R)
    (hv : S.valB R (D.norm D.r d) = D.nbv d R) :
    ((S.wrongSet (D.norm D.r d) R).card : ℚ) ≤ D.rhoMin / 16 * 8 ^ S.len R := by
  obtain ⟨U₁, hU₁, hU₁'⟩ := D.dom_count hD R hp.1
  obtain ⟨U₂, hU₂, hU₂'⟩ := D.count_long hD.toWF (fun R' => D.nZ d R')
    (fun R' _ => D.card_forceZ_le R' _) R hp.1
  have hS2 := hD.S2 (S.len R) hp.1
  have hU₁q : (U₁.card : ℚ) ≤ (Cb (S.len R) : ℚ) := by exact_mod_cast hU₁
  have hU₂q : (U₂.card : ℚ) ≤ (Cb (S.len R) : ℚ) := by exact_mod_cast hU₂
  have hCb : (0 : ℚ) ≤ (Cb (S.len R) : ℚ) := Nat.cast_nonneg _
  have hsub : S.wrongSet (D.norm D.r d) R ⊆ U₁ ∪ U₂ := by
    intro w hw
    obtain ⟨hw1, hw2⟩ := S.mem_wrongSet.1 hw
    rw [hv] at hw2
    rcases D.norm_rw hp hw1 hw2 with hdom | ⟨R', hp', hZ', hl⟩
    · exact mem_union.2 (Or.inl (hU₁' w hw1 hdom))
    · exact mem_union.2 (Or.inr (hU₂' w hw1 ⟨R', hp'.2.1, hl, hZ'⟩))
  have hcard : (S.wrongSet (D.norm D.r d) R).card ≤ U₁.card + U₂.card :=
    (card_le_card hsub).trans (card_union_le U₁ U₂)
  have hcardq : ((S.wrongSet (D.norm D.r d) R).card : ℚ) ≤ U₁.card + U₂.card := by
    exact_mod_cast hcard
  linarith

/-- The main claim, by induction on the position. -/
theorem norm_claim (hD : D.Std) (hC : ∀ i, 1 ≤ i → i ≤ D.r → D.Conf i)
    (hd : ∀ w ∈ D.dom, d w = D.pi w) :
    ∀ i, i ≤ D.r → D.norm D.r d ∈ D.Mem i (D.rhoMin / 16) := by
  have hdom : ∀ w ∈ D.dom, D.norm D.r d w = D.pi w := fun w hw => by
    rw [D.norm_of_dom hw]
    exact hd w hw
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨hdom, fun R h1 h0 => ?_⟩
    omega
  | succ i ih =>
    intro hi
    have hm := ih (by omega)
    refine ⟨hdom, fun R h1 hle => ?_⟩
    by_cases hle' : D.pos R ≤ i
    · exact hm.2 R h1 hle'
    · have hpos : D.pos R - 1 = i := by omega
      have hρ := D.rho_pos (D.pos R)
      have hmin := D.rhoMin_le hD.toWF h1 (D.pos_le_r R)
      have hm' : D.norm D.r d ∈ D.Mem (D.pos R - 1) (D.rhoMin / 16) := by
        rw [hpos]
        exact hm
      refine ⟨Data.Std.valued D hD h1 (β := D.rhoMin / 16) (by linarith) hm', fun hact => ?_⟩
      have hp : D.proc D.r R := ⟨hact, h1, D.pos_le_r R⟩
      exact D.norm_card_wrong_le hD hp (D.norm_val hD hC hp hm')

end Norm

/-- **Lemma N.** -/
theorem norm_mem (hD : D.Std) (hC : ∀ i, 1 ≤ i → i ≤ D.r → D.Conf i)
    (d : Col S.E) (hd : ∀ w ∈ D.dom, d w = D.pi w) :
    D.norm D.r d ∈ D.Mem D.r (D.rhoMin / 16) :=
  D.norm_claim hD hC hd D.r le_rfl

end Data

end BPP
