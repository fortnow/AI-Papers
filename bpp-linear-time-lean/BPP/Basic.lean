/-
Basic facts about positions, members, robustness bounds and values.
-/
import BPP.Sys

open Finset Classical

namespace BPP

namespace Sys

variable (S : Sys)

/-- If `d` agrees with `c` on the queries of every path under `c`, the computation of the row
has the same number of accepting paths under both. -/
theorem acc_eq_of_agree (R : S.Row) {c d : Col S.E}
    (h : ∀ p, ∀ w ∈ (S.tree R p).queries c, d w = c w) :
    acc (S.tree R) d = acc (S.tree R) c := by
  unfold acc
  have hf : (Finset.univ.filter fun p => (S.tree R p).eval d = true)
      = Finset.univ.filter fun p => (S.tree R p).eval c = true := by
    ext p
    simp only [mem_filter, mem_univ, true_and]
    rw [DTree.eval_congr (S.tree R p) (h p)]
  rw [hf]

theorem valB_eq_of_agree (R : S.Row) {c d : Col S.E}
    (h : ∀ p, ∀ w ∈ (S.tree R p).queries c, d w = c w) :
    S.valB R d = S.valB R c ∧ (Valued (S.tree R) d ↔ Valued (S.tree R) c) := by
  have hacc := S.acc_eq_of_agree R h
  unfold Sys.valB Valued Accepts Rejects
  rw [hacc]
  exact ⟨rfl, Iff.rfl⟩

theorem valB_true_iff (R : S.Row) (d : Col S.E) : S.valB R d = true ↔ Accepts (S.tree R) d := by
  unfold Sys.valB
  exact decide_eq_true_iff

theorem valB_false_iff {R : S.Row} {d : Col S.E} (h : Valued (S.tree R) d) :
    S.valB R d = false ↔ Rejects (S.tree R) d := by
  unfold Sys.valB
  rw [decide_eq_false_iff_not]
  constructor
  · intro hn
    rcases h with h | h
    · exact absurd h hn
    · exact h
  · intro hr ha
    exact not_accepts_and_rejects _ _ ⟨ha, hr⟩

theorem card_wrongSet_le (d : Col S.E) (R : S.Row) : (S.wrongSet d R).card ≤ 8 ^ S.len R := by
  unfold Sys.wrongSet
  exact (Finset.card_filter_le _ _).trans (le_of_eq (S.card_ent R))

theorem mem_wrongSet {d : Col S.E} {R : S.Row} {w : S.E} :
    w ∈ S.wrongSet d R ↔ w ∈ S.ent R ∧ d w ≠ S.valB R d := by
  unfold Sys.wrongSet
  rw [mem_filter]

end Sys

namespace Data

variable {S : Sys} (D : Data S)

theorem pos_le_r (R : S.Row) : D.pos R ≤ D.r := by
  by_cases hh : ∃ i, 1 ≤ i ∧ i ≤ D.r ∧ D.sidx i = S.idx R ∧ D.thr i < S.len R
  · have he : D.pos R = Nat.find hh := dite_eq_left hh
    rw [he]
    exact (Nat.find_spec hh).2.1
  · have he : D.pos R = 0 := dite_eq_right hh
    rw [he]
    exact Nat.zero_le _

theorem pos_spec {R : S.Row} (h : 1 ≤ D.pos R) :
    D.pos R ≤ D.r ∧ D.sidx (D.pos R) = S.idx R ∧ D.thr (D.pos R) < S.len R := by
  by_cases hh : ∃ i, 1 ≤ i ∧ i ≤ D.r ∧ D.sidx i = S.idx R ∧ D.thr i < S.len R
  · have he : D.pos R = Nat.find hh := dite_eq_left hh
    rw [he]
    exact (Nat.find_spec hh).2
  · have he : D.pos R = 0 := dite_eq_right hh
    omega

theorem pos_eq (hD : D.WF) {R : S.Row} {i : ℕ} (h1 : 1 ≤ i) (hr : i ≤ D.r)
    (hs : D.sidx i = S.idx R) (ht : D.thr i < S.len R) : D.pos R = i := by
  have hh : ∃ i, 1 ≤ i ∧ i ≤ D.r ∧ D.sidx i = S.idx R ∧ D.thr i < S.len R :=
    ⟨i, h1, hr, hs, ht⟩
  have he : D.pos R = Nat.find hh := dite_eq_left hh
  have hle : Nat.find hh ≤ i := Nat.find_min' hh ⟨h1, hr, hs, ht⟩
  have hsp := Nat.find_spec hh
  rw [he]
  by_contra hne
  have hlt : Nat.find hh < i := lt_of_le_of_ne hle hne
  have := hD.sidx_lt (Nat.find hh) i hsp.1 hlt hr
  rw [hsp.2.2.1, hs] at this
  exact lt_irrefl _ this

/-- An obligated row lies beyond its threshold; if the row is inside the prefix or not, its
position does not depend on the frozen part. -/
theorem pos_congr (D' : Data S) (hr : D'.r = D.r) (hs : D'.sidx = D.sidx) (ht : D'.thr = D.thr)
    (R : S.Row) : D'.pos R = D.pos R := by
  obtain ⟨dom, pi, m, r, sidx, thr⟩ := D
  obtain ⟨dom', pi', m', r', sidx', thr'⟩ := D'
  simp only at hr hs ht
  subst hr hs ht
  rfl

theorem Mem_mono {t t' : ℕ} {β β' : ℚ} (ht : t' ≤ t) (hβ : β ≤ β') :
    D.Mem t β ⊆ D.Mem t' β' := by
  intro d hd
  refine ⟨hd.1, ?_⟩
  intro R h1 h2
  have h := hd.2 R h1 (le_trans h2 ht)
  refine ⟨h.1, ?_⟩
  intro hm
  have h8 : (0 : ℚ) ≤ 8 ^ S.len R := by positivity
  exact (h.2 hm).trans (mul_le_mul_of_nonneg_right hβ h8)

theorem Mem_pi {t : ℕ} {β : ℚ} {d : Col S.E} (h : d ∈ D.Mem t β) :
    ∀ w ∈ D.dom, d w = D.pi w := by
  exact h.1

theorem Mem_valued {t : ℕ} {β : ℚ} {d : Col S.E} (h : d ∈ D.Mem t β) {R : S.Row}
    (h1 : 1 ≤ D.pos R) (ht : D.pos R ≤ t) : Valued (S.tree R) d := by
  exact (h.2 R h1 ht).1

theorem Mem_wrong {t : ℕ} {β : ℚ} {d : Col S.E} (h : d ∈ D.Mem t β) {R : S.Row}
    (h1 : 1 ≤ D.pos R) (ht : D.pos R ≤ t) (hm : D.m < S.len R) :
    ((S.wrongSet d R).card : ℚ) ≤ β * 8 ^ S.len R := by
  exact (h.2 R h1 ht).2 hm

theorem rho_pos (i : ℕ) : 0 < D.rho i := by
  exact eta_pos _

theorem rho_le_one (i : ℕ) : D.rho i ≤ 1 / 256 := by
  exact eta_le _

theorem rho_lt (hD : D.WF) {i j : ℕ} (h1 : 1 ≤ j) (h : j < i) (hr : i ≤ D.r) :
    D.rho i ≤ D.rho j / 16 := by
  exact eta_le_of_lt (hD.sidx_lt j i h1 h hr)

theorem rhoMin_pos : 0 < D.rhoMin := by
  unfold Data.rhoMin
  split_ifs
  · exact one_pos
  · exact D.rho_pos _

theorem rhoMin_le_one : D.rhoMin ≤ 1 := by
  unfold Data.rhoMin
  split_ifs
  · exact le_refl _
  · exact (D.rho_le_one _).trans (by norm_num)

theorem rhoMin_le (hD : D.WF) {i : ℕ} (h1 : 1 ≤ i) (hr : i ≤ D.r) : D.rhoMin ≤ D.rho i := by
  have hr0 : D.r ≠ 0 := by omega
  have he : D.rhoMin = D.rho D.r := ite_eq_right hr0
  rw [he]
  rcases Nat.lt_or_ge i D.r with hlt | hge
  · have h := D.rho_lt hD h1 hlt (le_refl _)
    have hp := D.rho_pos i
    linarith
  · have : i = D.r := le_antisymm hr hge
    rw [this]

/-- The numerical condition (S2) for every survivor. -/
theorem Std.cb_le (hD : D.Std) {i : ℕ} (h1 : 1 ≤ i) (hr : i ≤ D.r) {ℓ : ℕ} (hℓ : D.m < ℓ) :
    64 * (Cb ℓ : ℚ) ≤ D.rho i * 8 ^ ℓ := by
  have h2 := hD.S2 ℓ hℓ
  have hle := D.rhoMin_le hD.toWF h1 hr
  have h8 : (0 : ℚ) ≤ 8 ^ ℓ := by positivity
  exact h2.trans (mul_le_mul_of_nonneg_right hle h8)

/-- (S1) in the form used most: members at tolerance `ρ/2` give an obligated row a value. -/
theorem Std.valued (hD : D.Std) {R : S.Row} (h1 : 1 ≤ D.pos R) {β : ℚ}
    (hβ : β ≤ D.rho (D.pos R) / 2) {d : Col S.E} (hd : d ∈ D.Mem (D.pos R - 1) β) :
    Valued (S.tree R) d := by
  exact hD.S1 R h1 d (D.Mem_mono (le_refl _) hβ hd)

end Data

end BPP
