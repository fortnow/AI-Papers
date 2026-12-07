/-
Mechanics of a pass (`stateP`, `outP` of `BPP/Sys.lean`): frozen entries keep their bits, an
entry changes at most once (when its row is processed), and the output agrees with the state
on every certificate set.  Independent of stage data.
-/
import BPP.Sys

open Finset Classical

namespace BPP

variable {S : Sys} (ρ : Rule S) (σ₀ : PState S)

/-! ### One step -/

theorem stateP_succ (n : ℕ) : stateP ρ σ₀ (n + 1) = stepP ρ n (stateP ρ σ₀ n) := rfl

theorem mem_stepP_fr {n : ℕ} {σ : PState S} {w : S.E} :
    w ∈ (stepP ρ n σ).fr ↔
      w ∈ σ.fr ∨ ∃ R, ρ.proc R ∧ S.len R = n ∧ w ∈ ρ.Z σ R ∧ S.long w R := Iff.rfl

/-- If the rewriting condition of step `n` fails for `w`, the step keeps the bit of `w`. -/
theorem stepP_col_neg {n : ℕ} {σ : PState S} {w : S.E}
    (h : ¬ (ρ.proc (S.rowOf w) ∧ S.len (S.rowOf w) = n ∧ ρ.rw σ (S.rowOf w) ∧
      w ∉ (stepP ρ n σ).fr)) :
    (stepP ρ n σ).col w = σ.col w := by
  show (if _ then _ else _) = _
  exact ite_eq_right h

/-- If the rewriting condition of step `n` holds for `w`, the step writes the value bit. -/
theorem stepP_col_pos {n : ℕ} {σ : PState S} {w : S.E}
    (h : ρ.proc (S.rowOf w) ∧ S.len (S.rowOf w) = n ∧ ρ.rw σ (S.rowOf w) ∧
      w ∉ (stepP ρ n σ).fr) :
    (stepP ρ n σ).col w = ρ.b σ (S.rowOf w) := by
  show (if _ then _ else _) = _
  exact ite_eq_left h

/-- A step at a length other than that of the row of `w` does not change the bit of `w`. -/
theorem stepP_col_of_ne {n : ℕ} {σ : PState S} {w : S.E} (h : S.len (S.rowOf w) ≠ n) :
    (stepP ρ n σ).col w = σ.col w :=
  stepP_col_neg ρ fun h' => h h'.2.1

/-- A step does not change the bit of an entry that is frozen after the step. -/
theorem stepP_col_of_mem {n : ℕ} {σ : PState S} {w : S.E} (h : w ∈ (stepP ρ n σ).fr) :
    (stepP ρ n σ).col w = σ.col w :=
  stepP_col_neg ρ fun h' => h'.2.2.2 h

theorem stepP_col_of_not_proc {n : ℕ} {σ : PState S} {w : S.E} (h : ¬ ρ.proc (S.rowOf w)) :
    (stepP ρ n σ).col w = σ.col w :=
  stepP_col_neg ρ fun h' => h h'.1

theorem stepP_col_of_not_rw {n : ℕ} {σ : PState S} {w : S.E} (h : ¬ ρ.rw σ (S.rowOf w)) :
    (stepP ρ n σ).col w = σ.col w :=
  stepP_col_neg ρ fun h' => h h'.2.2.1

theorem outP_eq (w : S.E) :
    outP ρ σ₀ w = (stepP ρ (S.len (S.rowOf w)) (stateP ρ σ₀ (S.len (S.rowOf w)))).col w := rfl

/-! ### The process -/

theorem stateP_fr_mono {n k : ℕ} (h : n ≤ k) :
    (stateP ρ σ₀ n).fr ⊆ (stateP ρ σ₀ k).fr := by
  induction h with
  | refl => exact fun _ hx => hx
  | step _ ih =>
    intro w hw
    rw [stateP_succ]
    exact (mem_stepP_fr ρ).2 (Or.inl (ih hw))

theorem stateP_fr_eq (n : ℕ) :
    (stateP ρ σ₀ n).fr = σ₀.fr ∪
      {w | ∃ R, ρ.proc R ∧ S.len R < n ∧ w ∈ ρ.Z (stateP ρ σ₀ (S.len R)) R ∧ S.long w R} := by
  induction n with
  | zero =>
    ext w
    constructor
    · intro h
      exact Or.inl h
    · rintro (h | ⟨R, _, h, _⟩)
      · exact h
      · exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    ext w
    rw [stateP_succ, mem_stepP_fr]
    constructor
    · rintro (h | ⟨R, hp, hl, hz, hlong⟩)
      · rw [ih] at h
        rcases h with h | ⟨R, hp, hl, hz, hlong⟩
        · exact Or.inl h
        · exact Or.inr ⟨R, hp, by omega, hz, hlong⟩
      · subst hl
        exact Or.inr ⟨R, hp, Nat.lt_succ_self _, hz, hlong⟩
    · rintro (h | ⟨R, hp, hl, hz, hlong⟩)
      · left
        rw [ih]
        exact Or.inl h
      · by_cases he : S.len R = n
        · right
          rw [he] at hz
          exact ⟨R, hp, he, hz, hlong⟩
        · left
          rw [ih]
          exact Or.inr ⟨R, hp, by omega, hz, hlong⟩

/-- A frozen entry never changes again. -/
theorem stateP_col_frozen {w : S.E} {n k : ℕ} (hw : w ∈ (stateP ρ σ₀ n).fr) (h : n ≤ k) :
    (stateP ρ σ₀ k).col w = (stateP ρ σ₀ n).col w := by
  induction h with
  | refl => rfl
  | @step k hk ih =>
    have hmem : w ∈ (stateP ρ σ₀ (k + 1)).fr := stateP_fr_mono ρ σ₀ (Nat.le_succ_of_le hk) hw
    rw [stateP_succ] at hmem ⊢
    rw [stepP_col_of_mem ρ hmem, ih]

/-- Before its row is processed an entry has its initial bit. -/
theorem stateP_col_before {w : S.E} {n : ℕ} (h : n ≤ S.len (S.rowOf w)) :
    (stateP ρ σ₀ n).col w = σ₀.col w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stateP_succ, stepP_col_of_ne ρ (by omega), ih (by omega)]

/-- After its row is processed an entry has its final bit. -/
theorem stateP_col_after {w : S.E} {n : ℕ} (h : S.len (S.rowOf w) < n) :
    (stateP ρ σ₀ n).col w = outP ρ σ₀ w := by
  have h' : S.len (S.rowOf w) + 1 ≤ n := h
  induction h' with
  | refl => rfl
  | @step k hk ih =>
    have hk' : S.len (S.rowOf w) < k := hk
    rw [stateP_succ, stepP_col_of_ne ρ (by omega), ih hk']

theorem outP_of_not_proc {w : S.E} (h : ¬ ρ.proc (S.rowOf w)) : outP ρ σ₀ w = σ₀.col w := by
  rw [outP_eq, stepP_col_of_not_proc ρ h, stateP_col_before ρ σ₀ (Nat.le_refl _)]

/-- An entry frozen at some time has in the output the bit it had then. -/
theorem outP_frozen_at {w : S.E} {n : ℕ} (hw : w ∈ (stateP ρ σ₀ n).fr) :
    outP ρ σ₀ w = (stateP ρ σ₀ n).col w := by
  by_cases h : n ≤ S.len (S.rowOf w) + 1
  · exact stateP_col_frozen ρ σ₀ hw h
  · exact (stateP_col_after ρ σ₀ (by omega)).symm

theorem outP_of_frozen {w : S.E} (h : w ∈ σ₀.fr) : outP ρ σ₀ w = σ₀.col w :=
  outP_frozen_at ρ σ₀ (n := 0) h

/-- An entry that is short for `R` is final when `R` is processed. -/
theorem outP_short {R : S.Row} {w : S.E} (h : ¬ S.long w R) :
    outP ρ σ₀ w = (stateP ρ σ₀ (S.len R)).col w := by
  have h' : ¬ S.len R ≤ 2 * S.len (S.rowOf w) := h
  exact (stateP_col_after ρ σ₀ (by omega)).symm

/-- Invariant (1) of the second review: the output agrees with the state at the turn of `R` on
the certificate set of `R`. -/
theorem outP_Z {R : S.Row} {w : S.E} (hR : ρ.proc R)
    (hw : w ∈ ρ.Z (stateP ρ σ₀ (S.len R)) R) :
    outP ρ σ₀ w = (stateP ρ σ₀ (S.len R)).col w := by
  by_cases hl : S.long w R
  · have hmem : w ∈ (stateP ρ σ₀ (S.len R + 1)).fr := by
      rw [stateP_succ]
      exact (mem_stepP_fr ρ).2 (Or.inr ⟨R, hR, rfl, hw, hl⟩)
    rw [outP_frozen_at ρ σ₀ hmem]
    rw [stateP_succ] at hmem ⊢
    exact stepP_col_of_mem ρ hmem
  · exact outP_short ρ σ₀ hl

theorem outP_rewritten {R : S.Row} {w : S.E} (hR : ρ.proc R)
    (hrw : ρ.rw (stateP ρ σ₀ (S.len R)) R) (hw : w ∈ S.ent R)
    (hfr : w ∉ (stateP ρ σ₀ (S.len R + 1)).fr) :
    outP ρ σ₀ w = ρ.b (stateP ρ σ₀ (S.len R)) R := by
  have hrow : S.rowOf w = R := (S.mem_ent w R).1 hw
  subst hrow
  rw [outP_eq]
  exact stepP_col_pos ρ ⟨hR, rfl, hrw, hfr⟩

theorem outP_not_rewritten {R : S.Row} {w : S.E}
    (hrw : ¬ ρ.rw (stateP ρ σ₀ (S.len R)) R) (hw : w ∈ S.ent R) :
    outP ρ σ₀ w = σ₀.col w := by
  have hrow : S.rowOf w = R := (S.mem_ent w R).1 hw
  subst hrow
  rw [outP_eq, stepP_col_of_not_rw ρ hrw, stateP_col_before ρ σ₀ (Nat.le_refl _)]

/-- An entry whose output bit differs from its initial bit was rewritten with its row. -/
theorem outP_ne_init {w : S.E} (h : outP ρ σ₀ w ≠ σ₀.col w) :
    ρ.proc (S.rowOf w) ∧ ρ.rw (stateP ρ σ₀ (S.len (S.rowOf w))) (S.rowOf w) ∧
      w ∉ (stateP ρ σ₀ (S.len (S.rowOf w) + 1)).fr ∧
      outP ρ σ₀ w = ρ.b (stateP ρ σ₀ (S.len (S.rowOf w))) (S.rowOf w) := by
  have hp : ρ.proc (S.rowOf w) := by
    by_contra hp
    exact h (outP_of_not_proc ρ σ₀ hp)
  have hrw : ρ.rw (stateP ρ σ₀ (S.len (S.rowOf w))) (S.rowOf w) := by
    by_contra hrw
    exact h (outP_not_rewritten ρ σ₀ hrw ((S.mem_ent w _).2 rfl))
  have hfr : w ∉ (stateP ρ σ₀ (S.len (S.rowOf w) + 1)).fr := by
    intro hfr
    apply h
    rw [outP_frozen_at ρ σ₀ hfr]
    rw [stateP_succ] at hfr ⊢
    rw [stepP_col_of_mem ρ hfr, stateP_col_before ρ σ₀ (Nat.le_refl _)]
  exact ⟨hp, hrw, hfr, outP_rewritten ρ σ₀ hp hrw ((S.mem_ent w _).2 rfl) hfr⟩

end BPP
