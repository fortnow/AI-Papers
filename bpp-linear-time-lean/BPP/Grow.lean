/-
Growing the prefix (section 7, Lemma G).
-/
import BPP.Closure

open Finset Classical

namespace BPP

namespace Data

variable {S : Sys} (D : Data S)

/-- Grow the prefix to `m'` from the member `c`: freeze `c` on all entries of length `≤ m'` and
on the heavy sets (computed for the old data) of the obligated rows that enter the prefix. -/
noncomputable def grow (c : Col S.E) (m' : ℕ) : Data S where
  dom := D.dom ∪ {w | S.len (S.rowOf w) ≤ m'} ∪
    {w | ∃ R, D.m < S.len R ∧ S.len R ≤ m' ∧ 1 ≤ D.pos R ∧ w ∈ D.Hf c R}
  pi := c
  m := m'
  r := D.r
  sidx := D.sidx
  thr := D.thr

/-! ### Elementary facts about `grow` -/

@[simp] theorem grow_pi (c : Col S.E) (m' : ℕ) : (D.grow c m').pi = c := rfl

@[simp] theorem grow_m (c : Col S.E) (m' : ℕ) : (D.grow c m').m = m' := rfl

@[simp] theorem grow_r (c : Col S.E) (m' : ℕ) : (D.grow c m').r = D.r := rfl

@[simp] theorem grow_sidx (c : Col S.E) (m' : ℕ) : (D.grow c m').sidx = D.sidx := rfl

@[simp] theorem grow_thr (c : Col S.E) (m' : ℕ) : (D.grow c m').thr = D.thr := rfl

@[simp] theorem grow_pos (c : Col S.E) (m' : ℕ) (R : S.Row) : (D.grow c m').pos R = D.pos R :=
  D.pos_congr (D.grow c m') rfl rfl rfl R

@[simp] theorem grow_rho (c : Col S.E) (m' : ℕ) (i : ℕ) : (D.grow c m').rho i = D.rho i := rfl

@[simp] theorem grow_rhoMin (c : Col S.E) (m' : ℕ) : (D.grow c m').rhoMin = D.rhoMin := rfl

theorem mem_grow_dom {c : Col S.E} {m' : ℕ} {w : S.E} :
    w ∈ (D.grow c m').dom ↔
      w ∈ D.dom ∨ S.len (S.rowOf w) ≤ m' ∨
        ∃ R, D.m < S.len R ∧ S.len R ≤ m' ∧ 1 ≤ D.pos R ∧ w ∈ D.Hf c R := by
  unfold Data.grow
  simp only [Set.mem_union, Set.mem_ofPred_eq, or_assoc]

theorem dom_sub_grow_dom (c : Col S.E) (m' : ℕ) : D.dom ⊆ (D.grow c m').dom := by
  intro w hw
  exact D.mem_grow_dom.2 (Or.inl hw)

theorem len_le_mem_grow_dom (c : Col S.E) {m' : ℕ} {w : S.E} (h : S.len (S.rowOf w) ≤ m') :
    w ∈ (D.grow c m').dom :=
  D.mem_grow_dom.2 (Or.inr (Or.inl h))

theorem ent_sub_grow_dom (c : Col S.E) {m' : ℕ} {R : S.Row} (h : S.len R ≤ m') {w : S.E}
    (hw : w ∈ S.ent R) : w ∈ (D.grow c m').dom := by
  apply D.len_le_mem_grow_dom
  rw [(S.mem_ent w R).1 hw]
  exact h

theorem Hf_sub_grow_dom (c : Col S.E) {m' : ℕ} {R : S.Row} (h1 : D.m < S.len R)
    (h2 : S.len R ≤ m') (h3 : 1 ≤ D.pos R) {w : S.E} (hw : w ∈ D.Hf c R) :
    w ∈ (D.grow c m').dom :=
  D.mem_grow_dom.2 (Or.inr (Or.inr ⟨R, h1, h2, h3, hw⟩))

/-- Membership for the grown data, in terms of the old positions. -/
theorem mem_grow_Mem_iff {c : Col S.E} {m' : ℕ} {t : ℕ} {β : ℚ} {d : Col S.E} :
    d ∈ (D.grow c m').Mem t β ↔
      (∀ w ∈ (D.grow c m').dom, d w = c w) ∧
      ∀ R, 1 ≤ D.pos R → D.pos R ≤ t →
        Valued (S.tree R) d ∧
        (m' < S.len R → ((S.wrongSet d R).card : ℚ) ≤ β * 8 ^ S.len R) := by
  unfold Data.Mem
  simp only [Set.mem_ofPred_eq, grow_pos, grow_pi, grow_m]

/-- The member from which the prefix is grown is a member for the new data. -/
theorem grow_mem_self {c : Col S.E} {t : ℕ} {β : ℚ} {m' : ℕ} (hc : c ∈ D.Mem t β)
    (hm : D.m ≤ m') : c ∈ (D.grow c m').Mem t β := by
  rw [mem_grow_Mem_iff]
  refine ⟨fun _ _ => rfl, ?_⟩
  intro R h1 h2
  exact ⟨D.Mem_valued hc h1 h2, fun hlt => D.Mem_wrong hc h1 h2 (by omega)⟩

/-- Statements `(α_i)` and `(β_i)` of the proof of Lemma G. -/
theorem grow_alpha_beta (hD : D.Std) (hA : ∀ i, 1 ≤ i → i ≤ D.r → D.LemA i)
    {c : Col S.E} {ρ' : ℚ} {m' : ℕ} (hc : c ∈ D.Mem D.r ρ') (hρ : ρ' ≤ D.rhoMin / 16)
    (hm : D.m ≤ m') (i : ℕ) : 1 ≤ i → i ≤ D.r →
    (∀ γ : ℚ, ρ' ≤ γ → γ ≤ D.rho i / 2 →
      (D.grow c m').Mem (i - 1) γ ⊆ D.Mem (i - 1) γ) ∧
    (∀ R, D.pos R = i → D.m < S.len R → S.len R ≤ m' →
      ∀ d' ∈ (D.grow c m').Mem (i - 1) (D.rho i / 3), S.valB R d' = S.valB R c) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro h1 hr
  have hρi : ρ' ≤ D.rho i / 16 := by
    have := D.rhoMin_le hD.toWF h1 hr
    linarith
  have hpi := D.rho_pos i
  have hα : ∀ γ : ℚ, ρ' ≤ γ → γ ≤ D.rho i / 2 →
      (D.grow c m').Mem (i - 1) γ ⊆ D.Mem (i - 1) γ := by
    intro γ hγ1 hγ2 d' hd'
    obtain ⟨hdom, hrows⟩ := D.mem_grow_Mem_iff.1 hd'
    refine ⟨?_, ?_⟩
    · intro w hw
      rw [hdom w (D.dom_sub_grow_dom c m' hw)]
      exact hc.1 w hw
    · intro R hR1 hR2
      obtain ⟨hval, hwr⟩ := hrows R hR1 hR2
      refine ⟨hval, ?_⟩
      intro hmR
      rcases Nat.lt_or_ge m' (S.len R) with hlt | hge
      · exact hwr hlt
      · -- a row that enters the prefix
        have hj : D.pos R < i := by omega
        have hjr : D.pos R ≤ D.r := by omega
        have hrho := D.rho_lt hD.toWF hR1 hj hr
        have hpj := D.rho_pos (D.pos R)
        have hd'j : d' ∈ (D.grow c m').Mem (D.pos R - 1) (D.rho (D.pos R) / 3) :=
          (D.grow c m').Mem_mono (by omega) (by linarith) hd'
        have hv := (ih (D.pos R) hj hR1 hjr).2 R rfl hmR hge d' hd'j
        have hagree : ∀ w ∈ S.ent R, d' w = c w := by
          intro w hw
          exact hdom w (D.ent_sub_grow_dom c hge hw)
        have hws : S.wrongSet d' R = S.wrongSet c R := by
          ext w
          simp only [Sys.mem_wrongSet]
          constructor
          · rintro ⟨hw, hne⟩
            refine ⟨hw, ?_⟩
            rw [← hagree w hw, ← hv]
            exact hne
          · rintro ⟨hw, hne⟩
            refine ⟨hw, ?_⟩
            rw [hagree w hw, hv]
            exact hne
        rw [hws]
        have hcw := D.Mem_wrong hc hR1 hjr hmR
        have h8 : (0 : ℚ) ≤ 8 ^ S.len R := by positivity
        exact hcw.trans (mul_le_mul_of_nonneg_right hγ1 h8)
  refine ⟨hα, ?_⟩
  intro R hR hmR hRm d' hd'
  have hd := hα (D.rho i / 3) (by linarith) (by linarith) hd'
  have hcm : c ∈ D.Mem (i - 1) (D.rho i / 8) := D.Mem_mono (by omega) (by linarith) hc
  have hag : ∀ w ∈ D.Hf c R, d' w = c w := by
    intro w hw
    exact (D.mem_grow_Mem_iff.1 hd').1 w (D.Hf_sub_grow_dom c hmR hRm (by omega) hw)
  exact hA i h1 hr R hR c hcm d' hd hag

/-- `(α)`: members of the grown data at a level below a survivor are members of the old data. -/
theorem grow_Mem_sub (hD : D.Std) (hA : ∀ i, 1 ≤ i → i ≤ D.r → D.LemA i)
    {c : Col S.E} {ρ' : ℚ} {m' : ℕ} (hc : c ∈ D.Mem D.r ρ') (hρ : ρ' ≤ D.rhoMin / 16)
    (hm : D.m ≤ m') {i : ℕ} (h1 : 1 ≤ i) (hr : i ≤ D.r) {γ : ℚ} (hγ1 : ρ' ≤ γ)
    (hγ2 : γ ≤ D.rho i / 2) : (D.grow c m').Mem (i - 1) γ ⊆ D.Mem (i - 1) γ :=
  (D.grow_alpha_beta hD hA hc hρ hm i h1 hr).1 γ hγ1 hγ2

/-- `(β)`: a row entering the prefix has the value it has under `c` in every member of the grown
data. -/
theorem grow_valB (hD : D.Std) (hA : ∀ i, 1 ≤ i → i ≤ D.r → D.LemA i)
    {c : Col S.E} {ρ' : ℚ} {m' : ℕ} (hc : c ∈ D.Mem D.r ρ') (hρ : ρ' ≤ D.rhoMin / 16)
    (hm : D.m ≤ m') {R : S.Row} (h1 : 1 ≤ D.pos R) (hmR : D.m < S.len R) (hRm : S.len R ≤ m')
    {d' : Col S.E} (hd' : d' ∈ (D.grow c m').Mem (D.pos R - 1) (D.rho (D.pos R) / 3)) :
    S.valB R d' = S.valB R c :=
  (D.grow_alpha_beta hD hA hc hρ hm (D.pos R) h1 (D.pos_le_r R)).2 R rfl hmR hRm d' hd'

/-- **Lemma G.**  Growing from a member of small tolerance preserves the standing assumptions. -/
theorem grow_std (hD : D.Std) (hA : ∀ i, 1 ≤ i → i ≤ D.r → D.LemA i)
    {c : Col S.E} {ρ' : ℚ} {m' : ℕ} (hc : c ∈ D.Mem D.r ρ') (hρ : ρ' ≤ D.rhoMin / 16)
    (hm : D.m ≤ m') : (D.grow c m').Std := by
  have hab := D.grow_alpha_beta hD hA hc hρ hm
  have hρi : ∀ i, 1 ≤ i → i ≤ D.r → ρ' ≤ D.rho i / 16 := by
    intro i h1 hr
    have := D.rhoMin_le hD.toWF h1 hr
    linarith
  have hwf : (D.grow c m').WF := by
    refine ⟨hD.sidx_lt, ?_, ?_, hD.hsq, ?_⟩
    · intro i h1 hr
      have := hD.thr_le i h1 hr
      show D.thr i ≤ m'
      omega
    · have := hD.r_le
      show D.r ≤ m'
      omega
    · intro w hw
      exact D.len_le_mem_grow_dom c hw
  refine ⟨hwf, ?_, ?_, ?_, ?_⟩
  · -- (S1)
    intro R hR1 d hd
    simp only [grow_pos, grow_rho] at hR1 hd
    have hRr := D.pos_le_r R
    have hpi := D.rho_pos (D.pos R)
    have hρR := hρi _ hR1 hRr
    exact hD.S1 R hR1 d ((hab _ hR1 hRr).1 _ (by linarith) (le_refl _) hd)
  · -- (S2)
    intro ℓ hℓ
    simp only [grow_m] at hℓ
    simp only [grow_rhoMin]
    exact hD.S2 ℓ (by omega)
  · -- (S3)
    obtain ⟨Zs, hZ1, hZ2⟩ := hD.S3
    refine ⟨fun R => if S.len R ≤ D.m then Zs R else D.Hf c R, ?_, ?_⟩
    · intro R
      simp only [grow_pos]
      by_cases h : S.len R ≤ D.m
      · rw [ite_eq_left h]
        exact hZ1 R
      · rw [ite_eq_right h]
        exact D.card_Hf_le c R
    · intro w hw hlen
      simp only [grow_m] at hlen
      simp only [grow_pos, grow_m]
      rcases D.mem_grow_dom.1 hw with hw | hw | ⟨R, h1, h2, h3, h4⟩
      · obtain ⟨R, hR1, hR2, hR3⟩ := hZ2 w hw (by omega)
        refine ⟨R, hR1, by omega, ?_⟩
        rw [ite_eq_left hR2]
        exact hR3
      · omega
      · refine ⟨R, h3, h2, ?_⟩
        rw [ite_eq_right (by omega)]
        exact h4
  · -- (S4)
    intro R hR1 hRm
    simp only [grow_pos, grow_m] at hR1 hRm
    simp only [grow_pos, grow_rho]
    have hRr := D.pos_le_r R
    have hpi := D.rho_pos (D.pos R)
    have hρR := hρi _ hR1 hRr
    obtain ⟨hα, hβ⟩ := hab _ hR1 hRr
    rcases Nat.lt_or_ge D.m (S.len R) with hlt | hge
    · -- a row entering the prefix
      refine ⟨S.valB R c, fun d hd => hβ R rfl hlt hRm d hd, ?_⟩
      have hw := D.Mem_wrong hc hR1 hRr hlt
      have h1 := D.rhoMin_le_one
      have h8 : (0 : ℚ) ≤ 8 ^ S.len R := by positivity
      have h16 : ρ' * 8 ^ S.len R ≤ (1 / 16) * 8 ^ S.len R :=
        mul_le_mul_of_nonneg_right (by linarith) h8
      have hq : (4 * ((S.wrongSet c R).card : ℚ)) ≤ 8 ^ S.len R := by linarith
      have hn : 4 * (S.wrongSet c R).card ≤ 8 ^ S.len R := by exact_mod_cast hq
      exact hn
    · -- a row of the old prefix
      obtain ⟨b, hb1, hb2⟩ := hD.S4 R hR1 hge
      refine ⟨b, fun d hd => hb1 d (hα _ (by linarith) (by linarith) hd), ?_⟩
      refine le_trans (Nat.mul_le_mul_left 4 (Finset.card_le_card ?_)) hb2
      intro w hw
      rw [mem_filter] at hw ⊢
      have hwd : w ∈ D.dom := hD.pre w (by rw [(S.mem_ent w R).1 hw.1]; exact hge)
      refine ⟨hw.1, ?_⟩
      rw [← hc.1 w hwd]
      exact hw.2

end Data

end BPP
