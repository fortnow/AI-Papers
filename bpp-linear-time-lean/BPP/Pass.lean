/-
Lemma P: the hybrid pass at level `t` (section 5.3).
-/
import BPP.Process
import BPP.Conflict

open Finset Classical

namespace BPP

namespace Data

variable {S : Sys} (D : Data S)

/-! ### Abbreviations for the hybrid pass and unfolding of its rule -/

section Hyb

variable (t : ℕ) (d c : Col S.E) (F : Set S.E)

/-- The state of the hybrid pass before length `n` is processed. -/
noncomputable def hst (n : ℕ) : PState S :=
  stateP (D.hybRule t d c F) (D.hybInit t d c F) n

/-- The value chosen by the rule of the hybrid pass for the row `R` at its turn. -/
noncomputable def hbv (R : S.Row) : Bool :=
  (D.hybRule t d c F).b (D.hst t d c F (S.len R)) R

/-- The certificate set of the row `R` at its turn. -/
noncomputable def hZ (R : S.Row) : Finset S.E :=
  (D.hybRule t d c F).Z (D.hst t d c F (S.len R)) R

variable {t d c F}

theorem hyb_init_col (w : S.E) :
    (D.hybInit t d c F).col w = if w ∈ F then c w else d w := rfl

/-- Case 1 of the rule. -/
theorem hbv_case1 {R : S.Row} (h1 : (↑(D.Hf c R) : Set S.E) ⊆ F) :
    D.hbv t d c F R = S.valB R c := by
  show (if (↑(D.Hf c R) : Set S.E) ⊆ F then S.valB R c
    else if ∀ w ∈ D.Hf d R, (D.hst t d c F (S.len R)).col w = d w then S.valB R d
    else D.forceB R (D.hst t d c F (S.len R)).col) = _
  rw [ite_eq_left h1]

/-- Case 2 of the rule. -/
theorem hbv_case2 {R : S.Row} (h1 : ¬ (↑(D.Hf c R) : Set S.E) ⊆ F)
    (h2 : ∀ w ∈ D.Hf d R, (D.hst t d c F (S.len R)).col w = d w) :
    D.hbv t d c F R = S.valB R d := by
  show (if (↑(D.Hf c R) : Set S.E) ⊆ F then S.valB R c
    else if ∀ w ∈ D.Hf d R, (D.hst t d c F (S.len R)).col w = d w then S.valB R d
    else D.forceB R (D.hst t d c F (S.len R)).col) = _
  rw [ite_eq_right h1, ite_eq_left h2]

/-- Case 3 of the rule: the value. -/
theorem hbv_case3 {R : S.Row} (h1 : ¬ (↑(D.Hf c R) : Set S.E) ⊆ F)
    (h2 : ¬ ∀ w ∈ D.Hf d R, (D.hst t d c F (S.len R)).col w = d w) :
    D.hbv t d c F R = D.forceB R (D.hst t d c F (S.len R)).col := by
  show (if (↑(D.Hf c R) : Set S.E) ⊆ F then S.valB R c
    else if ∀ w ∈ D.Hf d R, (D.hst t d c F (S.len R)).col w = d w then S.valB R d
    else D.forceB R (D.hst t d c F (S.len R)).col) = _
  rw [ite_eq_right h1, ite_eq_right h2]

/-- Case 3 of the rule: the certificate set. -/
theorem hZ_case3 {R : S.Row} (h1 : ¬ (↑(D.Hf c R) : Set S.E) ⊆ F)
    (h2 : ¬ ∀ w ∈ D.Hf d R, (D.hst t d c F (S.len R)).col w = d w) :
    D.hZ t d c F R = D.forceZ R (D.hst t d c F (S.len R)).col := by
  show (if (↑(D.Hf c R) : Set S.E) ⊆ F ∨
      ∀ w ∈ D.Hf d R, (D.hst t d c F (S.len R)).col w = d w then ∅
    else D.forceZ R (D.hst t d c F (S.len R)).col) = _
  rw [ite_eq_right (not_or.mpr ⟨h1, h2⟩)]

/-- Certificate sets are small. -/
theorem card_hZ_le (R : S.Row) :
    (D.hZ t d c F R).card ≤ 2 * (hb (D.pos R) (S.len R)) ^ 2 := by
  show (if (↑(D.Hf c R) : Set S.E) ⊆ F ∨
      ∀ w ∈ D.Hf d R, (D.hst t d c F (S.len R)).col w = d w then (∅ : Finset S.E)
    else D.forceZ R (D.hst t d c F (S.len R)).col).card ≤ _
  split_ifs
  · simp
  · exact D.card_forceZ_le R _

/-! ### The mechanics of the pass, restated for the hybrid pass -/

/-- (P2): the output is `c` on `F`. -/
theorem pass_of_F {w : S.E} (hw : w ∈ F) : D.pass t d c F w = c w := by
  have h := outP_of_frozen (D.hybRule t d c F) (D.hybInit t d c F) (w := w) (Or.inl hw)
  rw [hyb_init_col, ite_eq_left hw] at h
  exact h

/-- A long-claimed entry of `d` keeps its initial bit in the output. -/
theorem pass_of_LC {w : S.E} (hw : w ∈ D.LC t d) :
    D.pass t d c F w = if w ∈ F then c w else d w :=
  outP_of_frozen (D.hybRule t d c F) (D.hybInit t d c F) (w := w) (Or.inr hw)

/-- A long-claimed entry of `d` keeps its initial bit in every state. -/
theorem hst_of_LC {w : S.E} (hw : w ∈ D.LC t d) (n : ℕ) :
    (D.hst t d c F n).col w = if w ∈ F then c w else d w :=
  stateP_col_frozen (D.hybRule t d c F) (D.hybInit t d c F) (w := w) (n := 0) (k := n)
    (Or.inr hw) (Nat.zero_le n)

/-- The output agrees with the state at the turn of `R` on the certificate set of `R`. -/
theorem pass_Z {R : S.Row} {w : S.E} (hp : D.proc t R) (hw : w ∈ D.hZ t d c F R) :
    D.pass t d c F w = (D.hst t d c F (S.len R)).col w :=
  outP_Z (D.hybRule t d c F) (D.hybInit t d c F) (R := R) hp hw

/-- An entry that is short for `R` is final at the turn of `R`. -/
theorem pass_short {R : S.Row} {w : S.E} (h : ¬ S.long w R) :
    D.pass t d c F w = (D.hst t d c F (S.len R)).col w :=
  outP_short (D.hybRule t d c F) (D.hybInit t d c F) h

/-- A row that is not rewritten keeps its initial bits. -/
theorem pass_not_rw {R : S.Row} {w : S.E} (hb : D.hbv t d c F R = S.valB R d)
    (hw : w ∈ S.ent R) : D.pass t d c F w = if w ∈ F then c w else d w :=
  outP_not_rewritten (D.hybRule t d c F) (D.hybInit t d c F) (R := R)
    (fun h => h hb) hw

/-- In a rewritten row, an entry that does not carry the new value was frozen. -/
theorem pass_rw {R : S.Row} {w : S.E} (hp : D.proc t R)
    (hb : D.hbv t d c F R ≠ S.valB R d) (hw : w ∈ S.ent R)
    (hne : D.pass t d c F w ≠ D.hbv t d c F R) :
    w ∈ F ∨ w ∈ D.LC t d ∨
      ∃ R', D.proc t R' ∧ w ∈ D.hZ t d c F R' ∧ S.long w R' := by
  have hfr : w ∈ (stateP (D.hybRule t d c F) (D.hybInit t d c F) (S.len R + 1)).fr := by
    by_contra hfr
    exact hne (outP_rewritten (D.hybRule t d c F) (D.hybInit t d c F) (R := R) hp hb hw hfr)
  rw [stateP_fr_eq] at hfr
  rcases hfr with (hF | hLC) | ⟨R', hp', -, hZ', hl⟩
  · exact Or.inl hF
  · exact Or.inr (Or.inl hLC)
  · exact Or.inr (Or.inr ⟨R', hp', hZ', hl⟩)

/-- An entry whose output bit differs from its initial bit lies in a processed row that was
rewritten, and it is neither in `F` nor long-claimed under `d`. -/
theorem pass_ne_init {w : S.E} (h : D.pass t d c F w ≠ if w ∈ F then c w else d w) :
    D.proc t (S.rowOf w) ∧ D.hbv t d c F (S.rowOf w) ≠ S.valB (S.rowOf w) d ∧
      w ∉ D.LC t d ∧ w ∉ F := by
  obtain ⟨hp, hrw, hfr, -⟩ := outP_ne_init (D.hybRule t d c F) (D.hybInit t d c F) (w := w) h
  have hsub := stateP_fr_mono (D.hybRule t d c F) (D.hybInit t d c F)
    (Nat.zero_le (S.len (S.rowOf w) + 1))
  refine ⟨hp, hrw, fun hLC => hfr (hsub (Or.inr hLC)), fun hF => hfr (hsub (Or.inl hF))⟩

end Hyb

/-! ### Step (a): the output on the frozen part -/

section Main

variable {t : ℕ} {β : ℚ} {d c : Col S.E} {F : Set S.E}

/-- The output extends the frozen part. -/
theorem pass_dom (hR : D.PassReq t β d c F) :
    ∀ w ∈ D.dom, D.pass t d c F w = D.pi w := by
  intro w hw
  rw [D.pass_of_F (hR.hF hw)]
  exact D.Mem_pi hR.hc w hw

/-! ### Step (b): values and wrong entries -/

/-- If the state at the turn of a processed row `R` agrees with `d` on `Hf d R`, so does the
output: the long entries are long-claimed, hence frozen from the start, the short ones are
final. -/
theorem pass_eq_d_on_Hf {R : S.Row} (hp : D.proc t R)
    (h : ∀ w ∈ D.Hf d R, (D.hst t d c F (S.len R)).col w = d w) :
    ∀ w ∈ D.Hf d R, D.pass t d c F w = d w := by
  intro w hw
  by_cases hl : S.long w R
  · have hLC : w ∈ D.LC t d := ⟨R, hp, hw, hl⟩
    rw [D.pass_of_LC hLC, ← D.hst_of_LC hLC (S.len R)]
    exact h w hw
  · rw [D.pass_short hl]
    exact h w hw

/-- The value of a processed row under the output is the value chosen by the rule, provided the
output is a member one position below. -/
theorem val_step (hD : D.Std) (hA : ∀ i, 1 ≤ i → i ≤ t → D.LemA i ∧ D.Conf i)
    (hR : D.PassReq t β d c F) {R : S.Row} (hp : D.proc t R)
    (he : D.pass t d c F ∈ D.Mem (D.pos R - 1) (9 * β / 8)) :
    S.valB R (D.pass t d c F) = D.hbv t d c F R := by
  obtain ⟨hact, h1, hle⟩ := hp
  have hp : D.proc t R := ⟨hact, h1, hle⟩
  obtain ⟨hLA, hCf⟩ := hA (D.pos R) h1 hle
  have hβ := hR.hβ (D.pos R) h1 hle
  have hρ := D.rho_pos (D.pos R)
  have hc8 : c ∈ D.Mem (D.pos R - 1) (D.rho (D.pos R) / 8) :=
    D.Mem_mono (by omega) (by linarith) hR.hc
  have hd8 : d ∈ D.Mem (D.pos R - 1) (D.rho (D.pos R) / 8) :=
    D.Mem_mono (by omega) (by linarith) hR.hd
  have he8 : D.pass t d c F ∈ D.Mem (D.pos R - 1) (D.rho (D.pos R) / 8) :=
    D.Mem_mono le_rfl (by linarith) he
  have he3 : D.pass t d c F ∈ D.Mem (D.pos R - 1) (D.rho (D.pos R) / 3) :=
    D.Mem_mono le_rfl (by linarith) he
  by_cases h1c : (↑(D.Hf c R) : Set S.E) ⊆ F
  · rw [D.hbv_case1 h1c]
    exact hLA R rfl c hc8 _ he3 (fun w hw => D.pass_of_F (h1c (Finset.mem_coe.2 hw)))
  · by_cases h2 : ∀ w ∈ D.Hf d R, (D.hst t d c F (S.len R)).col w = d w
    · rw [D.hbv_case2 h1c h2]
      exact hLA R rfl d hd8 _ he3 (D.pass_eq_d_on_Hf hp h2)
    · rw [D.hbv_case3 h1c h2]
      refine D.forceB_eq hD h1 hCf ⟨he8, fun w hw => ?_⟩
      exact D.pass_Z hp (by rw [D.hZ_case3 h1c h2]; exact hw)

/-- The trichotomy for entries of `F`: an entry of `F` in a processed row that is neither in
the frozen part nor long-claimed under `c`, and that does not carry the value chosen for its
row, is wrong for `c`. -/
theorem trich (hR : D.PassReq t β d c F) {R : S.Row} (hp : D.proc t R) {w : S.E}
    (hw : w ∈ S.ent R) (hF : w ∈ F) (hdom : w ∉ D.dom) (hLC : w ∉ D.LC t c)
    (hne : D.pass t d c F w ≠ D.hbv t d c F R) : c w ≠ S.valB R c := by
  have hrow : S.rowOf w = R := (S.mem_ent w R).1 hw
  have hclo := hR.hcl w hF hdom (by rw [hrow]; exact hp) hLC
  rw [hrow] at hclo
  have h1 : (↑(D.Hf c R) : Set S.E) ⊆ F := fun x hx =>
    hclo (Finset.mem_coe.2 (D.Hf_sub_clo hp.2.1 hp.2.2 (Finset.mem_coe.1 hx)))
  rw [D.hbv_case1 h1, D.pass_of_F hF] at hne
  exact hne

/-- Wrong entries of a processed row that was not rewritten. -/
theorem wrong_not_rw (hR : D.PassReq t β d c F) {R : S.Row} (hp : D.proc t R)
    (hb : D.hbv t d c F R = S.valB R d) :
    ∀ w ∈ S.ent R, D.pass t d c F w ≠ D.hbv t d c F R →
      d w ≠ S.valB R d ∨ c w ≠ S.valB R c ∨ w ∈ D.LC t c ∨ w ∈ D.dom := by
  intro w hw hne
  by_cases hF : w ∈ F
  · by_cases hdom : w ∈ D.dom
    · exact Or.inr (Or.inr (Or.inr hdom))
    · by_cases hLC : w ∈ D.LC t c
      · exact Or.inr (Or.inr (Or.inl hLC))
      · exact Or.inr (Or.inl (D.trich hR hp hw hF hdom hLC hne))
  · rw [D.pass_not_rw hb hw, ite_eq_right hF, hb] at hne
    exact Or.inl hne

/-- Wrong entries of a processed row that was rewritten. -/
theorem wrong_rw (hD : D.Std) (hR : D.PassReq t β d c F) {R : S.Row} (hp : D.proc t R)
    (hb : D.hbv t d c F R ≠ S.valB R d) :
    ∃ Λ : Finset S.E, Λ.card ≤ 2 * Cb (S.len R) ∧
      ∀ w ∈ S.ent R, D.pass t d c F w ≠ D.hbv t d c F R →
        c w ≠ S.valB R c ∨ w ∈ D.LC t c ∨ w ∈ D.dom ∨ w ∈ Λ := by
  obtain ⟨U₁, hU₁, hU₁'⟩ := D.LC_count hD.toWF t d R hp.1
  obtain ⟨U₂, hU₂, hU₂'⟩ := D.count_long hD.toWF (fun R' => D.hZ t d c F R')
    (fun R' _ => D.card_hZ_le R') R hp.1
  refine ⟨U₁ ∪ U₂, ?_, ?_⟩
  · have := card_union_le U₁ U₂
    omega
  · intro w hw hne
    rcases D.pass_rw hp hb hw hne with hF | hLCd | ⟨R', hp', hZ', hl⟩
    · by_cases hdom : w ∈ D.dom
      · exact Or.inr (Or.inr (Or.inl hdom))
      · by_cases hLC : w ∈ D.LC t c
        · exact Or.inr (Or.inl hLC)
        · exact Or.inl (D.trich hR hp hw hF hdom hLC hne)
    · exact Or.inr (Or.inr (Or.inr (mem_union.2 (Or.inl (hU₁' w hw hLCd)))))
    · exact Or.inr (Or.inr (Or.inr (mem_union.2
        (Or.inr (hU₂' w hw ⟨R', hp'.2.1, hl, hZ'⟩)))))

/-- The count of wrong entries of a processed row whose value under the output is the value
chosen by the rule. -/
theorem card_wrong_le (hD : D.Std) (hR : D.PassReq t β d c F) {R : S.Row} (hp : D.proc t R)
    (hv : S.valB R (D.pass t d c F) = D.hbv t d c F R) :
    ((S.wrongSet (D.pass t d c F) R).card : ℚ) ≤ 9 * β / 8 * 8 ^ S.len R := by
  obtain ⟨Uc, hUc, hUc'⟩ := D.LC_count hD.toWF t c R hp.1
  obtain ⟨Ud, hUd, hUd'⟩ := D.dom_count hD R hp.1
  have hC := hR.hC (S.len R) hp.1
  have hwd := D.Mem_wrong hR.hd hp.2.1 hp.2.2 hp.1
  have hwc := D.Mem_wrong hR.hc hp.2.1 hp.2.2 hp.1
  have hUcq : (Uc.card : ℚ) ≤ (Cb (S.len R) : ℚ) := by exact_mod_cast hUc
  have hUdq : (Ud.card : ℚ) ≤ (Cb (S.len R) : ℚ) := by exact_mod_cast hUd
  have hCb : (0 : ℚ) ≤ (Cb (S.len R) : ℚ) := Nat.cast_nonneg _
  by_cases hb : D.hbv t d c F R = S.valB R d
  · have hsub : S.wrongSet (D.pass t d c F) R ⊆
        S.wrongSet d R ∪ S.wrongSet c R ∪ Uc ∪ Ud := by
      intro w hw
      obtain ⟨hw1, hw2⟩ := S.mem_wrongSet.1 hw
      rw [hv] at hw2
      simp only [mem_union]
      rcases D.wrong_not_rw hR hp hb w hw1 hw2 with h | h | h | h
      · exact Or.inl (Or.inl (Or.inl (S.mem_wrongSet.2 ⟨hw1, h⟩)))
      · exact Or.inl (Or.inl (Or.inr (S.mem_wrongSet.2 ⟨hw1, h⟩)))
      · exact Or.inl (Or.inr (hUc' w hw1 h))
      · exact Or.inr (hUd' w hw1 h)
    have hcard : (S.wrongSet (D.pass t d c F) R).card ≤
        (S.wrongSet d R).card + (S.wrongSet c R).card + Uc.card + Ud.card := by
      have h1 := card_union_le (S.wrongSet d R ∪ S.wrongSet c R ∪ Uc) Ud
      have h2 := card_union_le (S.wrongSet d R ∪ S.wrongSet c R) Uc
      have h3 := card_union_le (S.wrongSet d R) (S.wrongSet c R)
      have h4 := card_le_card hsub
      omega
    have hcardq : ((S.wrongSet (D.pass t d c F) R).card : ℚ) ≤
        (S.wrongSet d R).card + (S.wrongSet c R).card + Uc.card + Ud.card := by
      exact_mod_cast hcard
    linarith
  · obtain ⟨Λ, hΛ, hΛ'⟩ := D.wrong_rw hD hR hp hb
    have hΛq : (Λ.card : ℚ) ≤ 2 * (Cb (S.len R) : ℚ) := by exact_mod_cast hΛ
    have hsub : S.wrongSet (D.pass t d c F) R ⊆ S.wrongSet c R ∪ Uc ∪ Ud ∪ Λ := by
      intro w hw
      obtain ⟨hw1, hw2⟩ := S.mem_wrongSet.1 hw
      rw [hv] at hw2
      simp only [mem_union]
      rcases hΛ' w hw1 hw2 with h | h | h | h
      · exact Or.inl (Or.inl (Or.inl (S.mem_wrongSet.2 ⟨hw1, h⟩)))
      · exact Or.inl (Or.inl (Or.inr (hUc' w hw1 h)))
      · exact Or.inl (Or.inr (hUd' w hw1 h))
      · exact Or.inr h
    have hcard : (S.wrongSet (D.pass t d c F) R).card ≤
        (S.wrongSet c R).card + Uc.card + Ud.card + Λ.card := by
      have h1 := card_union_le (S.wrongSet c R ∪ Uc ∪ Ud) Λ
      have h2 := card_union_le (S.wrongSet c R ∪ Uc) Ud
      have h3 := card_union_le (S.wrongSet c R) Uc
      have h4 := card_le_card hsub
      omega
    have hcardq : ((S.wrongSet (D.pass t d c F) R).card : ℚ) ≤
        (S.wrongSet c R).card + Uc.card + Ud.card + Λ.card := by
      exact_mod_cast hcard
    linarith

/-- The main claim, by induction on the position. -/
theorem main_claim (hD : D.Std) (hA : ∀ i, 1 ≤ i → i ≤ t → D.LemA i ∧ D.Conf i)
    (hR : D.PassReq t β d c F) :
    ∀ i, i ≤ t → D.pass t d c F ∈ D.Mem i (9 * β / 8) ∧
      ∀ R, D.proc t R → D.pos R ≤ i → S.valB R (D.pass t d c F) = D.hbv t d c F R := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨⟨D.pass_dom hR, fun R h1 h0 => ?_⟩, fun R hp h0 => ?_⟩
    · omega
    · have := hp.2.1
      omega
  | succ i ih =>
    intro hi
    obtain ⟨hm, hv⟩ := ih (by omega)
    have hv' : ∀ R, D.proc t R → D.pos R ≤ i + 1 →
        S.valB R (D.pass t d c F) = D.hbv t d c F R := by
      intro R hp hle
      by_cases hle' : D.pos R ≤ i
      · exact hv R hp hle'
      · have hpos : D.pos R - 1 = i := by omega
        exact D.val_step hD hA hR hp (by rw [hpos]; exact hm)
    refine ⟨⟨hm.1, fun R h1 hle => ?_⟩, hv'⟩
    by_cases hle' : D.pos R ≤ i
    · exact hm.2 R h1 hle'
    · have hpos : D.pos R - 1 = i := by omega
      have hβ := hR.hβ (D.pos R) h1 (by omega)
      have hρ := D.rho_pos (D.pos R)
      refine ⟨Data.Std.valued D hD h1 (β := 9 * β / 8) (by linarith)
        (by rw [hpos]; exact hm), fun hact => ?_⟩
      have hp : D.proc t R := ⟨hact, h1, by omega⟩
      exact D.card_wrong_le hD hR hp (hv' R hp hle)

/-! ### Step (c): (P3) -/

/-- A processed row whose value was changed has a closure under `d` that meets
`F ∩ {d ≠ c}`; by strong induction on the length. -/
theorem clo_meets (hA : ∀ i, 1 ≤ i → i ≤ t → D.LemA i ∧ D.Conf i)
    (hR : D.PassReq t β d c F) (hm : D.pass t d c F ∈ D.Mem t (9 * β / 8))
    (hv : ∀ R, D.proc t R → S.valB R (D.pass t d c F) = D.hbv t d c F R) :
    ∀ n, ∀ R, S.len R = n → D.proc t R → D.hbv t d c F R ≠ S.valB R d →
      ∃ w' ∈ D.clo d t R, w' ∈ F ∧ d w' ≠ c w' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro R hn hp hb
    -- the state at the turn of `R` differs from `d` somewhere on `Hf d R`
    have hex : ∃ w' ∈ D.Hf d R, (D.hst t d c F (S.len R)).col w' ≠ d w' := by
      by_contra hall
      have hall' : ∀ w ∈ D.Hf d R, (D.hst t d c F (S.len R)).col w = d w := by
        intro w hw
        by_contra hne
        exact hall ⟨w, hw, hne⟩
      by_cases h1c : (↑(D.Hf c R) : Set S.E) ⊆ F
      · obtain ⟨hLA, -⟩ := hA (D.pos R) hp.2.1 hp.2.2
        have hβ := hR.hβ (D.pos R) hp.2.1 hp.2.2
        have hρ := D.rho_pos (D.pos R)
        have hd8 : d ∈ D.Mem (D.pos R - 1) (D.rho (D.pos R) / 8) :=
          D.Mem_mono (by have := hp.2.2; omega) (by linarith) hR.hd
        have he3 : D.pass t d c F ∈ D.Mem (D.pos R - 1) (D.rho (D.pos R) / 3) :=
          D.Mem_mono (by have := hp.2.2; omega) (by linarith) hm
        have := hLA R rfl d hd8 _ he3 (D.pass_eq_d_on_Hf hp hall')
        rw [hv R hp] at this
        exact hb this
      · exact hb (D.hbv_case2 h1c hall')
    obtain ⟨w', hw', hne⟩ := hex
    have hw'clo : w' ∈ D.clo d t R := D.Hf_sub_clo hp.2.1 hp.2.2 hw'
    by_cases hl : S.long w' R
    · have hLC : w' ∈ D.LC t d := ⟨R, hp, hw', hl⟩
      rw [D.hst_of_LC hLC] at hne
      by_cases hF : w' ∈ F
      · rw [ite_eq_left hF] at hne
        exact ⟨w', hw'clo, hF, fun h => hne h.symm⟩
      · rw [ite_eq_right hF] at hne
        exact absurd rfl hne
    · rw [← D.pass_short hl] at hne
      by_cases hF : w' ∈ F
      · rw [D.pass_of_F hF] at hne
        exact ⟨w', hw'clo, hF, fun h => hne h.symm⟩
      · have hne' : D.pass t d c F w' ≠ if w' ∈ F then c w' else d w' := by
          rw [ite_eq_right hF]; exact hne
        obtain ⟨hp', hb', hLC', -⟩ := D.pass_ne_init hne'
        have hlt : S.len (S.rowOf w') < n := by
          have : ¬ S.len R ≤ 2 * S.len (S.rowOf w') := hl
          omega
        obtain ⟨w'', hw'', hF'', hne''⟩ := ih _ hlt (S.rowOf w') rfl hp' hb'
        exact ⟨w'', D.clo_closed hp hw'clo hp' hLC' hw'', hF'', hne''⟩

/-- (P3). -/
theorem pass_P3 (hA : ∀ i, 1 ≤ i → i ≤ t → D.LemA i ∧ D.Conf i)
    (hR : D.PassReq t β d c F) (hm : D.pass t d c F ∈ D.Mem t (9 * β / 8))
    (hv : ∀ R, D.proc t R → S.valB R (D.pass t d c F) = D.hbv t d c F R) :
    ∀ w, D.pass t d c F w ≠ d w →
      (w ∈ F ∧ d w ≠ c w) ∨
      (D.proc t (S.rowOf w) ∧ w ∉ D.LC t d ∧
        ∃ w' ∈ D.clo d t (S.rowOf w), w' ∈ F ∧ d w' ≠ c w') := by
  intro w hne
  by_cases hF : w ∈ F
  · rw [D.pass_of_F hF] at hne
    exact Or.inl ⟨hF, fun h => hne h.symm⟩
  · have hne' : D.pass t d c F w ≠ if w ∈ F then c w else d w := by
      rw [ite_eq_right hF]; exact hne
    obtain ⟨hp, hb, hLC, -⟩ := D.pass_ne_init hne'
    exact Or.inr ⟨hp, hLC, D.clo_meets hA hR hm hv _ (S.rowOf w) rfl hp hb⟩

end Main

/-- **Lemma P** at level `t`. -/
theorem passOK_of (hD : D.Std) {t : ℕ} (ht : t ≤ D.r)
    (hA : ∀ i, 1 ≤ i → i ≤ t → D.LemA i ∧ D.Conf i) : D.PassOK t := by
  intro β d c F hR
  obtain ⟨hm, hv⟩ := D.main_claim hD hA hR t le_rfl
  have hv' : ∀ R, D.proc t R → S.valB R (D.pass t d c F) = D.hbv t d c F R :=
    fun R hp => hv R hp hp.2.2
  refine ⟨hm, ?_, ?_, fun w hw => D.pass_of_F hw, D.pass_P3 hA hR hm hv'⟩
  · intro R hp hval w hw hne
    rw [hv' R hp] at hval hne
    exact D.wrong_not_rw hR hp hval w hw hne
  · intro R hp hval
    rw [hv' R hp] at hval
    obtain ⟨Λ, hΛ, hΛ'⟩ := D.wrong_rw hD hR hp hval
    refine ⟨Λ, hΛ, fun w hw hne => ?_⟩
    rw [hv' R hp] at hne
    exact hΛ' w hw hne

end Data

end BPP
