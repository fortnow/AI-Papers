/-
The stage construction and the limit colouring (section 7), giving the main theorem for an
abstract system.
-/
import BPP.Levels
import BPP.Norm
import BPP.Grow

open Finset Classical

namespace BPP

namespace Data

variable {S : Sys}

/-! ### The initial data -/

/-- The initial stage data: the prefix of length 40 is frozen to `false`, no survivors. -/
noncomputable def init (S : Sys) : Data S where
  dom := {w | S.len (S.rowOf w) ≤ 40}
  pi := fun _ => false
  m := 40
  r := 0
  sidx := fun _ => 0
  thr := fun _ => 0

theorem init_pos (R : S.Row) : (init S).pos R = 0 := by
  have h := (init S).pos_le_r R
  have h0 : (init S).r = 0 := rfl
  omega

theorem init_std (S : Sys) : (init S).Std := by
  have hpos : ∀ R : S.Row, ¬ 1 ≤ (init S).pos R := by
    intro R h
    have := init_pos (S := S) R
    omega
  have hr : (init S).r = 0 := rfl
  have hm : (init S).m = 40 := rfl
  have hWF : (init S).WF := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i j h1 h2 h3
      omega
    · intro i h1 h2
      omega
    · omega
    · intro i h1 h2
      omega
    · intro w hw
      exact hw
  refine ⟨hWF, ?_, ?_, ?_, ?_⟩
  · intro R h
    exact absurd h (hpos R)
  · intro ℓ hℓ
    have he : (init S).rhoMin = 1 := ite_eq_left hr
    rw [he]
    have h1 := numeric 0 ℓ (by omega)
    have h2 := eta_le 0
    have h8 : (0 : ℚ) ≤ 8 ^ ℓ := by positivity
    have h3 : eta 0 * 8 ^ ℓ ≤ 1 * 8 ^ ℓ :=
      mul_le_mul_of_nonneg_right (h2.trans (by norm_num)) h8
    exact h1.trans h3
  · refine ⟨fun _ => ∅, ?_, ?_⟩
    · intro R
      simp
    · intro w hw hlt
      have hw' : S.len (S.rowOf w) ≤ 40 := hw
      omega
  · intro R h
    exact absurd h (hpos R)

/-! ### Adding a survivor -/

/-- Add the machine of index `k` as a new survivor, with threshold the current prefix length. -/
noncomputable def addSurv (D : Data S) (k : ℕ) : Data S :=
  { D with
    r := D.r + 1
    sidx := Function.update D.sidx (D.r + 1) k
    thr := Function.update D.thr (D.r + 1) D.m }

theorem addSurv_sidx_old (D : Data S) (k : ℕ) {i : ℕ} (hi : i ≤ D.r) :
    (D.addSurv k).sidx i = D.sidx i := by
  show Function.update D.sidx (D.r + 1) k i = D.sidx i
  exact Function.update_of_ne (by omega) _ _

theorem addSurv_thr_old (D : Data S) (k : ℕ) {i : ℕ} (hi : i ≤ D.r) :
    (D.addSurv k).thr i = D.thr i := by
  show Function.update D.thr (D.r + 1) D.m i = D.thr i
  exact Function.update_of_ne (by omega) _ _

theorem addSurv_sidx_new (D : Data S) (k : ℕ) : (D.addSurv k).sidx (D.r + 1) = k := by
  show Function.update D.sidx (D.r + 1) k (D.r + 1) = k
  exact Function.update_self _ _ _

theorem addSurv_thr_new (D : Data S) (k : ℕ) : (D.addSurv k).thr (D.r + 1) = D.m := by
  show Function.update D.thr (D.r + 1) D.m (D.r + 1) = D.m
  exact Function.update_self _ _ _

theorem addSurv_rho_old (D : Data S) (k : ℕ) {i : ℕ} (hi : i ≤ D.r) :
    (D.addSurv k).rho i = D.rho i := by
  unfold Data.rho
  rw [addSurv_sidx_old D k hi]

theorem addSurv_rho_new (D : Data S) (k : ℕ) : (D.addSurv k).rho (D.r + 1) = eta k := by
  unfold Data.rho
  rw [addSurv_sidx_new D k]

theorem addSurv_rhoMin (D : Data S) (k : ℕ) : (D.addSurv k).rhoMin = eta k := by
  have h : (D.addSurv k).rhoMin = (D.addSurv k).rho (D.addSurv k).r :=
    ite_eq_right (Nat.succ_ne_zero D.r)
  rw [h]
  exact addSurv_rho_new D k

/-- The survivor indices are strictly increasing, so there are at most `k` of them below `k`. -/
theorem r_le_of_lt {D : Data S} (hD : D.WF) {k : ℕ}
    (hk : ∀ i, 1 ≤ i → i ≤ D.r → D.sidx i < k) : D.r ≤ k := by
  have key : ∀ i, 1 ≤ i → i ≤ D.r → i ≤ D.sidx i + 1 := by
    intro i
    induction i with
    | zero => intro h; omega
    | succ i ih =>
      intro h1 h2
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · subst h0
        omega
      · have h3 := ih hpos (by omega)
        have h4 := hD.sidx_lt i (i + 1) hpos (by omega) h2
        omega
  rcases Nat.eq_zero_or_pos D.r with h0 | hpos
  · omega
  · have h1 := key D.r hpos le_rfl
    have h2 := hk D.r hpos le_rfl
    omega

theorem addSurv_WF {D : Data S} {k : ℕ} (hD : D.WF)
    (hk : ∀ i, 1 ≤ i → i ≤ D.r → D.sidx i < k) (hm : 8 * k + 40 ≤ D.m)
    (hh : ∀ L, D.m < L → (hb (D.r + 1) L) ^ 2 ≤ 2 ^ (L / 16)) : (D.addSurv k).WF := by
  have hr : (D.addSurv k).r = D.r + 1 := rfl
  have hmm : (D.addSurv k).m = D.m := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j h1 h2 h3
    rw [hr] at h3
    rw [addSurv_sidx_old D k (by omega : i ≤ D.r)]
    rcases Nat.lt_or_ge j (D.r + 1) with hj | hj
    · rw [addSurv_sidx_old D k (by omega : j ≤ D.r)]
      exact hD.sidx_lt i j h1 h2 (by omega)
    · have hj' : j = D.r + 1 := by omega
      rw [hj', addSurv_sidx_new]
      exact hk i h1 (by omega)
  · intro i h1 h2
    rw [hr] at h2
    rw [hmm]
    rcases Nat.lt_or_ge i (D.r + 1) with hi | hi
    · rw [addSurv_thr_old D k (by omega : i ≤ D.r)]
      exact hD.thr_le i h1 (by omega)
    · have hi' : i = D.r + 1 := by omega
      rw [hi', addSurv_thr_new]
  · rw [hr, hmm]
    have := r_le_of_lt hD hk
    omega
  · intro i h1 h2 L hL
    rw [hr] at h2
    rcases Nat.lt_or_ge i (D.r + 1) with hi | hi
    · rw [addSurv_thr_old D k (by omega : i ≤ D.r)] at hL
      exact hD.hsq i h1 (by omega) L hL
    · have hi' : i = D.r + 1 := by omega
      rw [hi', addSurv_thr_new] at hL
      rw [hi']
      exact hh L hL
  · intro w hw
    exact hD.pre w hw

/-- A row of the new survivor beyond the prefix gets the new position. -/
theorem addSurv_pos_new {D : Data S} {k : ℕ} (hW : (D.addSurv k).WF) {R : S.Row}
    (hR : S.idx R = k) (hl : D.m < S.len R) : (D.addSurv k).pos R = D.r + 1 := by
  refine (D.addSurv k).pos_eq hW (by omega) (le_refl _) ?_ ?_
  · rw [addSurv_sidx_new, hR]
  · rw [addSurv_thr_new]
    exact hl

/-- All other rows keep their position. -/
theorem addSurv_pos_old {D : Data S} {k : ℕ} (hD : D.WF) (hW : (D.addSurv k).WF) {R : S.Row}
    (hR : ¬ (S.idx R = k ∧ D.m < S.len R)) : (D.addSurv k).pos R = D.pos R := by
  have hr : (D.addSurv k).r = D.r + 1 := rfl
  by_cases h1 : 1 ≤ D.pos R
  · have hs := D.pos_spec h1
    refine (D.addSurv k).pos_eq hW h1 (by rw [hr]; omega) ?_ ?_
    · rw [addSurv_sidx_old D k hs.1]
      exact hs.2.1
    · rw [addSurv_thr_old D k hs.1]
      exact hs.2.2
  · by_contra hne
    have h1' : 1 ≤ (D.addSurv k).pos R := by omega
    have hs := (D.addSurv k).pos_spec h1'
    rw [hr] at hs
    by_cases hj : (D.addSurv k).pos R ≤ D.r
    · have h2 := hs.2.1
      have h3 := hs.2.2
      rw [addSurv_sidx_old D k hj] at h2
      rw [addSurv_thr_old D k hj] at h3
      have := D.pos_eq hD h1' hj h2 h3
      omega
    · have he : (D.addSurv k).pos R = D.r + 1 := by omega
      have h2 := hs.2.1
      have h3 := hs.2.2
      rw [he, addSurv_sidx_new] at h2
      rw [he, addSurv_thr_new] at h3
      exact hR ⟨h2.symm, h3⟩

/-- The classes of members at the old levels do not change. -/
theorem addSurv_Mem {D : Data S} {k : ℕ} (hD : D.WF) (hW : (D.addSurv k).WF)
    (hk : ∀ i, 1 ≤ i → i ≤ D.r → D.sidx i < k) {t : ℕ} (ht : t ≤ D.r) (β : ℚ) :
    (D.addSurv k).Mem t β = D.Mem t β := by
  ext d
  constructor
  · intro hd
    refine ⟨hd.1, ?_⟩
    intro R h1 h2
    have hs := D.pos_spec h1
    have hR : ¬ (S.idx R = k ∧ D.m < S.len R) := by
      rintro ⟨hi, -⟩
      have := hk (D.pos R) h1 hs.1
      omega
    have hpe := addSurv_pos_old hD hW hR
    exact hd.2 R (by rw [hpe]; exact h1) (by rw [hpe]; exact h2)
  · intro hd
    refine ⟨hd.1, ?_⟩
    intro R h1 h2
    have hR : ¬ (S.idx R = k ∧ D.m < S.len R) := by
      rintro ⟨hi, hl⟩
      have := addSurv_pos_new hW hi hl
      omega
    have hpe := addSurv_pos_old hD hW hR
    rw [hpe] at h1 h2
    exact hd.2 R h1 h2

/-- Adding a survivor preserves the standing assumptions. -/
theorem addSurv_std (D : Data S) (k : ℕ) (hD : D.Std)
    (hk : ∀ i, 1 ≤ i → i ≤ D.r → D.sidx i < k) (hm : 8 * k + 40 ≤ D.m)
    (hh : ∀ L, D.m < L → (hb (D.r + 1) L) ^ 2 ≤ 2 ^ (L / 16))
    (hv : ∀ d ∈ D.Mem D.r (eta k), ∀ R, S.idx R = k → Valued (S.tree R) d) :
    (D.addSurv k).Std := by
  have hW : (D.addSurv k).WF := addSurv_WF hD.toWF hk hm hh
  have hmm : (D.addSurv k).m = D.m := rfl
  -- a row with an old position in the new data
  have hold : ∀ R : S.Row, ¬ (S.idx R = k ∧ D.m < S.len R) →
      (D.addSurv k).pos R = D.pos R := fun R hR => addSurv_pos_old hD.toWF hW hR
  refine ⟨hW, ?_, ?_, ?_, ?_⟩
  · -- (S1)
    intro R h1 d hd
    by_cases hR : S.idx R = k ∧ D.m < S.len R
    · have hpe := addSurv_pos_new hW hR.1 hR.2
      rw [hpe, addSurv_rho_new] at hd
      have hsimp : D.r + 1 - 1 = D.r := by omega
      rw [hsimp, addSurv_Mem hD.toWF hW hk le_rfl] at hd
      have hd' : d ∈ D.Mem D.r (eta k) :=
        D.Mem_mono le_rfl (by have := eta_pos k; linarith) hd
      exact hv d hd' R hR.1
    · have hpe := hold R hR
      rw [hpe] at h1 hd
      have hs := D.pos_spec h1
      rw [addSurv_rho_old D k hs.1, addSurv_Mem hD.toWF hW hk (by omega)] at hd
      exact hD.S1 R h1 d hd
  · -- (S2)
    intro ℓ hℓ
    rw [hmm] at hℓ
    rw [addSurv_rhoMin]
    exact numeric k ℓ (by omega)
  · -- (S3)
    obtain ⟨Zs, hZ1, hZ2⟩ := hD.S3
    refine ⟨Zs, ?_, ?_⟩
    · intro R
      refine (hZ1 R).trans (hb_mono_pos ?_ _)
      by_cases hR : S.idx R = k ∧ D.m < S.len R
      · rw [addSurv_pos_new hW hR.1 hR.2]
        have := D.pos_le_r R
        omega
      · rw [hold R hR]
    · intro w hw hl
      obtain ⟨R, hR1, hR2, hR3⟩ := hZ2 w hw hl
      have hR : ¬ (S.idx R = k ∧ D.m < S.len R) := by
        rintro ⟨-, hl'⟩
        omega
      exact ⟨R, by rw [hold R hR]; exact hR1, hR2, hR3⟩
  · -- (S4)
    intro R h1 hl
    rw [hmm] at hl
    have hR : ¬ (S.idx R = k ∧ D.m < S.len R) := by
      rintro ⟨-, hl'⟩
      omega
    have hpe := hold R hR
    rw [hpe] at h1 ⊢
    have hs := D.pos_spec h1
    rw [addSurv_rho_old D k hs.1, addSurv_Mem hD.toWF hW hk (by omega)]
    exact hD.S4 R h1 hl

/-! ### Extension of stage data, killed machines, survivors -/

/-- `D'` extends `D`. -/
structure Ext (D D' : Data S) : Prop where
  hdom : D.dom ⊆ D'.dom
  hpi : ∀ w ∈ D.dom, D'.pi w = D.pi w
  hr : D.r ≤ D'.r
  hsurv : ∀ i, 1 ≤ i → i ≤ D.r → D'.sidx i = D.sidx i ∧ D'.thr i = D.thr i
  hm : D.m ≤ D'.m

theorem Ext.refl (D : Data S) : Ext D D :=
  ⟨fun _ h => h, fun _ _ => rfl, le_rfl, fun _ _ _ => ⟨rfl, rfl⟩, le_rfl⟩

theorem Ext.trans {A B C : Data S} (h1 : Ext A B) (h2 : Ext B C) : Ext A C := by
  refine ⟨fun w hw => h2.hdom (h1.hdom hw), ?_, le_trans h1.hr h2.hr, ?_, le_trans h1.hm h2.hm⟩
  · intro w hw
    rw [h2.hpi w (h1.hdom hw), h1.hpi w hw]
  · intro i hi1 hi2
    have ha := h1.hsurv i hi1 hi2
    have hb := h2.hsurv i hi1 (le_trans hi2 h1.hr)
    exact ⟨hb.1.trans ha.1, hb.2.trans ha.2⟩

/-- The machine of index `j` has been killed: some row of it has no value under the frozen part,
and everything this row can query is frozen. -/
def Killed (D : Data S) (j : ℕ) : Prop :=
  ∃ R, S.idx R = j ∧ (∀ w, S.len (S.rowOf w) ≤ S.len R ^ 2 → w ∈ D.dom) ∧
    ¬ Valued (S.tree R) D.pi

/-- The machine of index `j` is a survivor. -/
def Surv (D : Data S) (j : ℕ) : Prop := ∃ i, 1 ≤ i ∧ i ≤ D.r ∧ D.sidx i = j

theorem Ext.killed {D D' : Data S} (h : Ext D D') {j : ℕ} (hj : D.Killed j) : D'.Killed j := by
  obtain ⟨R, hR, hdom, hnv⟩ := hj
  refine ⟨R, hR, fun w hw => h.hdom (hdom w hw), ?_⟩
  have hag : ∀ p, ∀ w ∈ (S.tree R p).queries D.pi, D'.pi w = D.pi w := by
    intro p w hw
    exact h.hpi w (hdom w (S.qlen R p D.pi w hw))
  have hv := (S.valB_eq_of_agree R hag).2
  exact fun hv' => hnv (hv.1 hv')

theorem Ext.surv {D D' : Data S} (h : Ext D D') {j : ℕ} (hj : D.Surv j) : D'.Surv j := by
  obtain ⟨i, h1, h2, h3⟩ := hj
  exact ⟨i, h1, le_trans h2 h.hr, (h.hsurv i h1 h2).1.trans h3⟩

theorem ext_grow (D : Data S) {c : Col S.E} {m' : ℕ} (hc : ∀ w ∈ D.dom, c w = D.pi w)
    (hm : D.m ≤ m') : Ext D (D.grow c m') := by
  refine ⟨?_, hc, le_rfl, fun _ _ _ => ⟨rfl, rfl⟩, hm⟩
  intro w hw
  exact Or.inl (Or.inl hw)

theorem ext_addSurv (D : Data S) (k : ℕ) : Ext D (D.addSurv k) := by
  refine ⟨fun _ h => h, fun _ _ => rfl, ?_, ?_, le_rfl⟩
  · show D.r ≤ D.r + 1
    omega
  · intro i h1 h2
    exact ⟨addSurv_sidx_old D k h2, addSurv_thr_old D k h2⟩

/-- The tolerance of a new stage is admissible for `grow`. -/
theorem eta_le_rhoMin (D : Data S) {k : ℕ} (hk : ∀ i, 1 ≤ i → i ≤ D.r → D.sidx i < k) :
    eta k ≤ D.rhoMin / 16 := by
  unfold Data.rhoMin
  by_cases hr : D.r = 0
  · rw [ite_eq_left hr]
    have := eta_le k
    linarith
  · rw [ite_eq_right hr]
    exact eta_le_of_lt (hk D.r (by omega) le_rfl)

/-! ### The invariant and one stage -/

/-- The invariant before stage `k`. -/
structure Inv (k : ℕ) (D : Data S) : Prop where
  std : D.Std
  lt : ∀ i, 1 ≤ i → i ≤ D.r → D.sidx i < k
  hm : 8 * k + 40 ≤ D.m
  done : ∀ j, j < k → D.Surv j ∨ D.Killed j

theorem inv_init (S : Sys) : Inv 0 (init S) := by
  refine ⟨init_std S, ?_, ?_, ?_⟩
  · intro i h1 h2
    have h0 : (init S).r = 0 := rfl
    omega
  · show 8 * 0 + 40 ≤ 40
    omega
  · intro j hj
    omega

/-- Passing from stage `k` to stage `k + 1`: the old machines keep their status. -/
theorem inv_succ {k : ℕ} {D D₂ : Data S} (h : Inv k D) (hE : Ext D D₂) (hstd : D₂.Std)
    (hlt : ∀ i, 1 ≤ i → i ≤ D₂.r → D₂.sidx i < k + 1) (hm : 8 * (k + 1) + 40 ≤ D₂.m)
    (hk : D₂.Surv k ∨ D₂.Killed k) : Inv (k + 1) D₂ := by
  refine ⟨hstd, hlt, hm, ?_⟩
  intro j hj
  rcases Nat.lt_or_ge j k with hjk | hjk
  · rcases h.done j hjk with hs | hkl
    · exact Or.inl (hE.surv hs)
    · exact Or.inr (hE.killed hkl)
  · have : j = k := by omega
    rw [this]
    exact hk

/-- The kill step. -/
theorem stage_kill {k : ℕ} {D : Data S} (hD : D.Std)
    (hlt : ∀ i, 1 ≤ i → i ≤ D.r → D.sidx i < k) (hm : 8 * (k + 1) + 40 ≤ D.m)
    {d : Col S.E} (hd : d ∈ D.Mem D.r (eta k)) {R : S.Row} (hR : S.idx R = k)
    (hnv : ¬ Valued (S.tree R) d) :
    ∃ D₂ : Data S, D₂.Std ∧ (∀ i, 1 ≤ i → i ≤ D₂.r → D₂.sidx i < k + 1) ∧
      8 * (k + 1) + 40 ≤ D₂.m ∧ D₂.Killed k ∧ Ext D D₂ := by
  obtain ⟨hAC, -⟩ := D.all_levels hD
  have hmax : D.m ≤ max D.m (S.len R ^ 2) := le_max_left _ _
  have hstd : (D.grow d (max D.m (S.len R ^ 2))).Std :=
    D.grow_std hD (fun i h1 hr => (hAC i h1 hr).1) hd (eta_le_rhoMin D hlt) hmax
  refine ⟨D.grow d (max D.m (S.len R ^ 2)), hstd, ?_, ?_, ?_, ext_grow D (D.Mem_pi hd) hmax⟩
  · intro i h1 h2
    have := hlt i h1 h2
    show D.sidx i < k + 1
    omega
  · show 8 * (k + 1) + 40 ≤ max D.m (S.len R ^ 2)
    omega
  · refine ⟨R, hR, ?_, hnv⟩
    intro w hw
    exact Or.inl (Or.inr (le_trans hw (le_max_right _ _)))

/-- The survive step. -/
theorem stage_surv {k : ℕ} {D : Data S} (hD : D.Std)
    (hlt : ∀ i, 1 ≤ i → i ≤ D.r → D.sidx i < k) (hm : 8 * (k + 1) + 40 ≤ D.m)
    (hh : ∀ L, D.m < L → (hb (D.r + 1) L) ^ 2 ≤ 2 ^ (L / 16))
    (hv : ∀ d ∈ D.Mem D.r (eta k), ∀ R, S.idx R = k → Valued (S.tree R) d) :
    ∃ D₂ : Data S, D₂.Std ∧ (∀ i, 1 ≤ i → i ≤ D₂.r → D₂.sidx i < k + 1) ∧
      8 * (k + 1) + 40 ≤ D₂.m ∧ D₂.Surv k ∧ Ext D D₂ := by
  have hr : (D.addSurv k).r = D.r + 1 := rfl
  refine ⟨D.addSurv k, addSurv_std D k hD hlt (by omega) hh hv, ?_, hm, ?_, ext_addSurv D k⟩
  · intro i h1 h2
    rw [hr] at h2
    rcases Nat.lt_or_ge i (D.r + 1) with hi | hi
    · rw [addSurv_sidx_old D k (by omega : i ≤ D.r)]
      have := hlt i h1 (by omega)
      omega
    · have hi' : i = D.r + 1 := by omega
      rw [hi', addSurv_sidx_new]
      omega
  · exact ⟨D.r + 1, by omega, le_of_eq hr.symm, addSurv_sidx_new D k⟩

/-- The second half of a stage: kill the machine of index `k` if possible, otherwise let it
survive. -/
theorem stage_fin {k : ℕ} {D : Data S} (hD : D.Std)
    (hlt : ∀ i, 1 ≤ i → i ≤ D.r → D.sidx i < k) (hm : 8 * (k + 1) + 40 ≤ D.m)
    (hh : ∀ L, D.m < L → (hb (D.r + 1) L) ^ 2 ≤ 2 ^ (L / 16)) :
    ∃ D₂ : Data S, D₂.Std ∧ (∀ i, 1 ≤ i → i ≤ D₂.r → D₂.sidx i < k + 1) ∧
      8 * (k + 1) + 40 ≤ D₂.m ∧ (D₂.Surv k ∨ D₂.Killed k) ∧ Ext D D₂ := by
  by_cases hex : ∃ d ∈ D.Mem D.r (eta k), ∃ R, S.idx R = k ∧ ¬ Valued (S.tree R) d
  · obtain ⟨d, hd, R, hR, hnv⟩ := hex
    obtain ⟨D₂, h1, h2, h3, h4, h5⟩ := stage_kill hD hlt hm hd hR hnv
    exact ⟨D₂, h1, h2, h3, Or.inr h4, h5⟩
  · have hv : ∀ d ∈ D.Mem D.r (eta k), ∀ R, S.idx R = k → Valued (S.tree R) d := by
      intro d hd R hR
      by_contra hnv
      exact hex ⟨d, hd, R, hR, hnv⟩
    obtain ⟨D₂, h1, h2, h3, h4, h5⟩ := stage_surv hD hlt hm hh hv
    exact ⟨D₂, h1, h2, h3, Or.inl h4, h5⟩

/-- One stage. -/
theorem stage_step {k : ℕ} {D : Data S} (h : Inv k D) : ∃ D', Inv (k + 1) D' ∧ Ext D D' := by
  obtain ⟨hAC, -⟩ := D.all_levels h.std
  have hc : D.norm D.r D.pi ∈ D.Mem D.r (D.rhoMin / 16) :=
    D.norm_mem h.std (fun i h1 hr => (hAC i h1 hr).2) D.pi (fun _ _ => rfl)
  obtain ⟨L₀, hL₀⟩ := exists_thr (D.r + 1)
  obtain ⟨m', hm1, hm2, hm3⟩ : ∃ m' : ℕ, D.m ≤ m' ∧ 8 * (k + 1) + 40 ≤ m' ∧ L₀ ≤ m' :=
    ⟨max (max D.m (8 * (k + 1) + 40)) L₀,
      le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _), le_max_right _ _⟩
  have hstd₁ : (D.grow (D.norm D.r D.pi) m').Std :=
    D.grow_std h.std (fun i h1 hr => (hAC i h1 hr).1) hc le_rfl hm1
  have hE₁ : Ext D (D.grow (D.norm D.r D.pi) m') := ext_grow D (D.Mem_pi hc) hm1
  have hlt₁ : ∀ i, 1 ≤ i → i ≤ (D.grow (D.norm D.r D.pi) m').r →
      (D.grow (D.norm D.r D.pi) m').sidx i < k := h.lt
  have hm₁ : 8 * (k + 1) + 40 ≤ (D.grow (D.norm D.r D.pi) m').m := hm2
  have hh₁ : ∀ L, (D.grow (D.norm D.r D.pi) m').m < L →
      (hb ((D.grow (D.norm D.r D.pi) m').r + 1) L) ^ 2 ≤ 2 ^ (L / 16) := by
    intro L hL
    have hL' : m' < L := hL
    exact hL₀ L (by omega)
  obtain ⟨D₂, h1, h2, h3, h4, h5⟩ := stage_fin hstd₁ hlt₁ hm₁ hh₁
  exact ⟨D₂, inv_succ h (hE₁.trans h5) h1 h2 h3 h4, hE₁.trans h5⟩

/-! ### The sequence of stages and the limit colouring -/

/-- The stage data before stage `k`, with the invariant. -/
noncomputable def seqAux (S : Sys) : (k : ℕ) → {D : Data S // Inv k D}
  | 0 => ⟨init S, inv_init S⟩
  | k + 1 => ⟨Classical.choose (stage_step (seqAux S k).2),
      (Classical.choose_spec (stage_step (seqAux S k).2)).1⟩

/-- The stage data before stage `k`. -/
noncomputable def seq (S : Sys) (k : ℕ) : Data S := (seqAux S k).1

theorem seq_inv (S : Sys) (k : ℕ) : Inv k (seq S k) := (seqAux S k).2

theorem seq_ext_succ (S : Sys) (k : ℕ) : Ext (seq S k) (seq S (k + 1)) :=
  (Classical.choose_spec (stage_step (seqAux S k).2)).2

theorem seq_ext (S : Sys) {k K : ℕ} (h : k ≤ K) : Ext (seq S k) (seq S K) := by
  induction K with
  | zero =>
    have : k = 0 := by omega
    rw [this]
    exact Ext.refl _
  | succ K ih =>
    rcases Nat.lt_or_ge k (K + 1) with hlt | hge
    · exact (ih (by omega)).trans (seq_ext_succ S K)
    · have : k = K + 1 := by omega
      rw [this]
      exact Ext.refl _

/-- The limit colouring. -/
noncomputable def cinf (S : Sys) : Col S.E :=
  fun w => (seq S (S.len (S.rowOf w) + 1)).pi w

/-- The limit colouring extends every frozen part. -/
theorem cinf_eq (S : Sys) (K : ℕ) (w : S.E) (hw : w ∈ (seq S K).dom) :
    cinf S w = (seq S K).pi w := by
  show (seq S (S.len (S.rowOf w) + 1)).pi w = (seq S K).pi w
  have hI := seq_inv S (S.len (S.rowOf w) + 1)
  have hw' : w ∈ (seq S (S.len (S.rowOf w) + 1)).dom :=
    hI.std.pre w (by have := hI.hm; omega)
  rcases le_total K (S.len (S.rowOf w) + 1) with h | h
  · exact (seq_ext S h).hpi w hw
  · exact ((seq_ext S h).hpi w hw').symm

/-- A long row of a survivor inside a sufficiently long prefix has a value under every colouring
extending the frozen part, and at most a quarter of its bits differ from the value. -/
theorem Std.row_ok {D : Data S} (hD : D.Std) {cc : Col S.E}
    (hcc : ∀ w ∈ D.dom, cc w = D.pi w) {R : S.Row} {i : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ D.r)
    (his : D.sidx i = S.idx R) (hthr : D.thr i < S.len R) (hlen : S.len R ^ 2 ≤ D.m) :
    Valued (S.tree R) cc ∧
      4 * ((S.ent R).filter fun w => cc w ≠ S.valB R cc).card ≤ 8 ^ S.len R := by
  have hpos : D.pos R = i := D.pos_eq hD.toWF hi1 hir his hthr
  have hlen1 : S.len R ≤ D.m := by
    have h1 : S.len R ≤ S.len R ^ 2 := by nlinarith [Nat.zero_le (S.len R)]
    omega
  obtain ⟨b, hb1, hb2⟩ := hD.S4 R (by omega) hlen1
  rw [hpos] at hb1
  obtain ⟨hAC, -⟩ := D.all_levels hD
  have hcK : D.norm D.r D.pi ∈ D.Mem D.r (D.rhoMin / 16) :=
    D.norm_mem hD (fun i h1 hr => (hAC i h1 hr).2) D.pi (fun _ _ => rfl)
  have hcK' : D.norm D.r D.pi ∈ D.Mem (i - 1) (D.rho i / 3) := by
    refine D.Mem_mono (by omega) ?_ hcK
    have h1 := D.rhoMin_le hD.toWF hi1 hir
    have h2 := D.rho_pos i
    linarith
  have hval : Valued (S.tree R) (D.norm D.r D.pi) :=
    D.Mem_valued hcK (by omega) (by omega)
  have hag : ∀ p, ∀ w ∈ (S.tree R p).queries (D.norm D.r D.pi), cc w = D.norm D.r D.pi w := by
    intro p w hw
    have hwd : w ∈ D.dom := hD.pre w (le_trans (S.qlen R p _ w hw) hlen)
    rw [hcc w hwd, D.Mem_pi hcK w hwd]
  obtain ⟨hv1, hv2⟩ := S.valB_eq_of_agree R hag
  have hbb : S.valB R cc = b := by
    rw [hv1]
    exact hb1 _ hcK'
  refine ⟨hv2.2 hval, ?_⟩
  have hf : ((S.ent R).filter fun w => cc w ≠ S.valB R cc)
      = (S.ent R).filter fun w => D.pi w ≠ b := by
    apply Finset.filter_congr
    intro w hw
    have hrow : S.rowOf w = R := (S.mem_ent w R).1 hw
    have hwd : w ∈ D.dom := hD.pre w (by rw [hrow]; exact hlen1)
    rw [hcc w hwd, hbb]
  rw [hf]
  exact hb2

end Data

open Data in
/-- **Main theorem for an abstract system.**  Some colouring makes every machine either lack a
value on some row, or have a value and a three-quarters correct row on all long rows. -/
theorem main_sys (S : Sys) :
    ∃ c : Col S.E, ∀ i : ℕ,
      (∃ R, S.idx R = i ∧ ¬ Valued (S.tree R) c) ∨
      ∃ n₀, ∀ R, S.idx R = i → n₀ ≤ S.len R →
        Valued (S.tree R) c ∧
        4 * ((S.ent R).filter fun w => c w ≠ S.valB R c).card ≤ 8 ^ S.len R := by
  refine ⟨cinf S, fun j => ?_⟩
  have hI := seq_inv S (j + 1)
  rcases hI.done j (Nat.lt_succ_self j) with hs | hk
  · right
    obtain ⟨i, hi1, hir, his⟩ := hs
    refine ⟨(seq S (j + 1)).thr i + 1, fun R hR hlen => ?_⟩
    have hK := seq_inv S (max (j + 1) (S.len R ^ 2))
    have hE := seq_ext S (le_max_left (j + 1) (S.len R ^ 2))
    have hsv := hE.hsurv i hi1 hir
    have hmK : S.len R ^ 2 ≤ (seq S (max (j + 1) (S.len R ^ 2))).m := by
      have h1 := hK.hm
      have h2 : S.len R ^ 2 ≤ max (j + 1) (S.len R ^ 2) := le_max_right _ _
      omega
    refine hK.std.row_ok (fun w hw => cinf_eq S _ w hw) hi1 (le_trans hir hE.hr) ?_ ?_ hmK
    · rw [hsv.1, his, hR]
    · rw [hsv.2]
      omega
  · left
    obtain ⟨R, hR, hdom, hnv⟩ := hk
    refine ⟨R, hR, ?_⟩
    have hag : ∀ p, ∀ w ∈ (S.tree R p).queries (seq S (j + 1)).pi,
        cinf S w = (seq S (j + 1)).pi w := by
      intro p w hw
      exact cinf_eq S (j + 1) w (hdom w (S.qlen R p _ w hw))
    have hv := (S.valB_eq_of_agree R hag).2
    exact fun hv' => hnv (hv.1 hv')

end BPP
