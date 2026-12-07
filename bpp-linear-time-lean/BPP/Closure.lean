/-
Heavy sets and closures: unfolding, Facts 1 and 2 of section 2, size bounds, and the count of
entries of a row that can be claimed as long entries by other rows.
-/
import BPP.Basic

open Finset Classical

namespace BPP

namespace Data

variable {S : Sys} (D : Data S)

/-- Unfolding of the closure. -/
theorem clo_eq (d : Col S.E) (t : ℕ) (R : S.Row) :
    D.clo d t R =
      if 1 ≤ D.pos R ∧ D.pos R ≤ t then
        D.Hf d R ∪ (D.Hf d R).biUnion fun w =>
          if 2 * S.len (S.rowOf w) < S.len R ∧ D.m < S.len (S.rowOf w) ∧
              1 ≤ D.pos (S.rowOf w) ∧ D.pos (S.rowOf w) ≤ t
          then D.clo d t (S.rowOf w) else ∅
      else ∅ := by
  rw [Data.clo]
  simp only [dite_eq_ite]
  rfl

/-! ### Helper lemmas -/

/-- A term of the union defining a closure is contained in the closure. -/
theorem clo_term_sub {d : Col S.E} {t : ℕ} {R : S.Row} {w : S.E}
    (h1 : 1 ≤ D.pos R) (ht : D.pos R ≤ t) (hw : w ∈ D.Hf d R)
    (hs : 2 * S.len (S.rowOf w) < S.len R) (hm : D.m < S.len (S.rowOf w))
    (hp1 : 1 ≤ D.pos (S.rowOf w)) (hpt : D.pos (S.rowOf w) ≤ t) :
    D.clo d t (S.rowOf w) ⊆ D.clo d t R := by
  intro x hx
  rw [D.clo_eq d t R, ite_eq_left ⟨h1, ht⟩]
  refine mem_union_right _ (mem_biUnion.mpr ⟨w, hw, ?_⟩)
  rw [ite_eq_left ⟨hs, hm, hp1, hpt⟩]
  exact hx

theorem clo_eq_empty {d : Col S.E} {t : ℕ} {R : S.Row} (h : ¬ (1 ≤ D.pos R ∧ D.pos R ≤ t)) :
    D.clo d t R = ∅ := by
  rw [D.clo_eq d t R, ite_eq_right h]

/-- Size of `V`, given the size of closures at the level below. -/
theorem card_V_le_of (d : Col S.E) (R : S.Row) (p : S.P R)
    (hclo : ∀ R' : S.Row, (D.clo d (D.pos R - 1) R').card ≤ gb (D.pos R - 1) (S.len R')) :
    (D.V d R p).card ≤ vb (D.pos R) (S.len R) := by
  unfold Data.V
  set Q := (S.tree R p).queries d with hQ
  set G := gb (D.pos R - 1) (S.len R ^ 2) with hG
  have hq : Q.card ≤ S.len R ^ 2 :=
    (DTree.card_queries_le d (S.tree R p)).trans (S.depth_le R p)
  have hterm : ∀ w ∈ Q,
      (if D.m < S.len (S.rowOf w) ∧ 1 ≤ D.pos (S.rowOf w) ∧ D.pos (S.rowOf w) < D.pos R
        then D.clo d (D.pos R - 1) (S.rowOf w) else (∅ : Finset S.E)).card ≤ G := by
    intro w hw
    split_ifs with hc
    · exact (hclo (S.rowOf w)).trans (gb_mono_len _ (S.qlen R p d w hw))
    · simp
  have hsum := Finset.sum_le_card_nsmul Q _ G hterm
  have hbi := Finset.card_biUnion_le (s := Q) (t := fun w =>
      if D.m < S.len (S.rowOf w) ∧ 1 ≤ D.pos (S.rowOf w) ∧ D.pos (S.rowOf w) < D.pos R
        then D.clo d (D.pos R - 1) (S.rowOf w) else (∅ : Finset S.E))
  have hun := Finset.card_union_le Q (Q.biUnion fun w =>
      if D.m < S.len (S.rowOf w) ∧ 1 ≤ D.pos (S.rowOf w) ∧ D.pos (S.rowOf w) < D.pos R
        then D.clo d (D.pos R - 1) (S.rowOf w) else (∅ : Finset S.E))
  rw [smul_eq_mul] at hsum
  have hmul : Q.card * G ≤ S.len R ^ 2 * G := Nat.mul_le_mul_right _ hq
  have hvb : vb (D.pos R) (S.len R) = S.len R ^ 2 + S.len R ^ 2 * G := by
    unfold vb
    rw [← hG, Nat.mul_add, Nat.mul_one]
  rw [hvb]
  omega

/-- Size of the heavy set, given the size of closures at the level below. -/
theorem card_Hf_le_of (d : Col S.E) (R : S.Row)
    (hclo : ∀ R' : S.Row, (D.clo d (D.pos R - 1) R').card ≤ gb (D.pos R - 1) (S.len R')) :
    (D.Hf d R).card ≤ hb (D.pos R) (S.len R) := by
  unfold Data.Hf
  have h := card_heavy_le (V := fun d' p => D.V d' R p) (v := vb (D.pos R) (S.len R)) (c := d)
    (fun p => D.card_V_le_of d R p hclo)
  have hhb : hb (D.pos R) (S.len R)
      = 12 * vb (D.pos R) (S.len R) * vb (D.pos R) (S.len R) := by
    unfold hb
    rw [pow_two, Nat.mul_assoc]
  rw [hhb]
  exact h

/-- Size of a closure at level `t`, given the size of closures at all lower levels. -/
theorem card_clo_le_of (d : Col S.E) (t : ℕ)
    (hlow : ∀ s, s < t → ∀ R' : S.Row, (D.clo d s R').card ≤ gb s (S.len R'))
    (R : S.Row) : (D.clo d t R).card ≤ gb t (S.len R) := by
  induction hn : S.len R using Nat.strong_induction_on generalizing R with
  | _ n ih =>
    subst hn
    by_cases hc : 1 ≤ D.pos R ∧ D.pos R ≤ t
    · have ht1 : 1 ≤ t := le_trans hc.1 hc.2
      have hHf : (D.Hf d R).card ≤ hb t (S.len R) :=
        (D.card_Hf_le_of d R (hlow _ (by omega))).trans (hb_mono_pos hc.2 _)
      rw [D.clo_eq d t R, ite_eq_left hc]
      set G := gb t ((S.len R - 1) / 2) with hG
      have hterm : ∀ w ∈ D.Hf d R,
          (if 2 * S.len (S.rowOf w) < S.len R ∧ D.m < S.len (S.rowOf w) ∧
              1 ≤ D.pos (S.rowOf w) ∧ D.pos (S.rowOf w) ≤ t
            then D.clo d t (S.rowOf w) else (∅ : Finset S.E)).card ≤ G := by
        intro w hw
        split_ifs with hcw
        · have hlt : S.len (S.rowOf w) < S.len R := by omega
          have hle : S.len (S.rowOf w) ≤ (S.len R - 1) / 2 := by omega
          exact (ih _ hlt (S.rowOf w) rfl).trans (gb_mono_len t hle)
        · simp
      have hsum := Finset.sum_le_card_nsmul (D.Hf d R) _ G hterm
      have hbi := Finset.card_biUnion_le (s := D.Hf d R) (t := fun w =>
          if 2 * S.len (S.rowOf w) < S.len R ∧ D.m < S.len (S.rowOf w) ∧
              1 ≤ D.pos (S.rowOf w) ∧ D.pos (S.rowOf w) ≤ t
            then D.clo d t (S.rowOf w) else (∅ : Finset S.E))
      have hun := Finset.card_union_le (D.Hf d R) ((D.Hf d R).biUnion fun w =>
          if 2 * S.len (S.rowOf w) < S.len R ∧ D.m < S.len (S.rowOf w) ∧
              1 ≤ D.pos (S.rowOf w) ∧ D.pos (S.rowOf w) ≤ t
            then D.clo d t (S.rowOf w) else (∅ : Finset S.E))
      rw [smul_eq_mul] at hsum
      have hmul : (D.Hf d R).card * G ≤ hb t (S.len R) * G := Nat.mul_le_mul_right _ hHf
      rcases Nat.eq_zero_or_pos (S.len R) with h0 | hpos
      · -- no entry is short for a row of length 0
        have hempty : ((D.Hf d R).biUnion fun w =>
            if 2 * S.len (S.rowOf w) < S.len R ∧ D.m < S.len (S.rowOf w) ∧
                1 ≤ D.pos (S.rowOf w) ∧ D.pos (S.rowOf w) ≤ t
              then D.clo d t (S.rowOf w) else (∅ : Finset S.E)) = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro x hx
          obtain ⟨w, _, hxw⟩ := mem_biUnion.mp hx
          have hneg : ¬ (2 * S.len (S.rowOf w) < S.len R ∧ D.m < S.len (S.rowOf w) ∧
              1 ≤ D.pos (S.rowOf w) ∧ D.pos (S.rowOf w) ≤ t) := by
            intro hh; omega
          rw [ite_eq_right hneg] at hxw
          exact absurd hxw (Finset.notMem_empty x)
        rw [hempty, Finset.union_empty]
        exact hHf.trans (hb_le_gb ht1 _)
      · have hrec := gb_rec (t := t) (ℓ := S.len R) (ℓ' := (S.len R - 1) / 2) ht1 (by omega)
        rw [← hG] at hrec
        omega
    · rw [D.clo_eq_empty hc]
      simp

theorem geom_two_lt (n : ℕ) : ∑ L ∈ range n, 2 ^ L < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega

/-- The obligated rows of length at most `n`. -/
noncomputable def oblRows (n : ℕ) : Finset S.Row :=
  (Finset.Icc 1 D.r).biUnion fun j =>
    (Finset.range (n + 1)).biUnion fun L => S.rows (D.sidx j) L

theorem mem_oblRows {n : ℕ} {R : S.Row} (h1 : 1 ≤ D.pos R) (hn : S.len R ≤ n) :
    R ∈ D.oblRows n := by
  have hsp := D.pos_spec h1
  unfold Data.oblRows
  refine mem_biUnion.mpr ⟨D.pos R, Finset.mem_Icc.mpr ⟨h1, hsp.1⟩, ?_⟩
  refine mem_biUnion.mpr ⟨S.len R, Finset.mem_range.mpr (by omega), ?_⟩
  exact (S.mem_rows R _ _).mpr ⟨hsp.2.1.symm, rfl⟩

theorem card_oblRows_le (n : ℕ) : (D.oblRows n).card ≤ D.r * 2 ^ (n + 1) := by
  unfold Data.oblRows
  have hinner : ∀ j ∈ Finset.Icc 1 D.r,
      ((Finset.range (n + 1)).biUnion fun L => S.rows (D.sidx j) L).card ≤ 2 ^ (n + 1) := by
    intro j _
    refine (Finset.card_biUnion_le).trans ?_
    have h1 : ∑ L ∈ Finset.range (n + 1), (S.rows (D.sidx j) L).card
        ≤ ∑ L ∈ Finset.range (n + 1), 2 ^ L :=
      Finset.sum_le_sum fun L _ => S.card_rows _ L
    exact h1.trans (le_of_lt (geom_two_lt (n + 1)))
  refine (Finset.card_biUnion_le).trans ?_
  have hsum := Finset.sum_le_card_nsmul (Finset.Icc 1 D.r) _ (2 ^ (n + 1)) hinner
  rw [smul_eq_mul, Nat.card_Icc] at hsum
  have : D.r + 1 - 1 = D.r := by omega
  rw [this] at hsum
  exact hsum

theorem queries_sub_V (d : Col S.E) (R : S.Row) (p : S.P R) :
    (S.tree R p).queries d ⊆ D.V d R p := by
  unfold Data.V
  exact subset_union_left

theorem clo_sub_V {d : Col S.E} {R : S.Row} {p : S.P R} {w : S.E}
    (hw : w ∈ (S.tree R p).queries d) (hact : D.m < S.len (S.rowOf w))
    (h1 : 1 ≤ D.pos (S.rowOf w)) (hlt : D.pos (S.rowOf w) < D.pos R) :
    D.clo d (D.pos R - 1) (S.rowOf w) ⊆ D.V d R p := by
  intro x hx
  unfold Data.V
  refine mem_union_right _ (mem_biUnion.mpr ⟨w, hw, ?_⟩)
  rw [ite_eq_left ⟨hact, h1, hlt⟩]
  exact hx

theorem Hf_sub_clo {d : Col S.E} {t : ℕ} {R : S.Row} (h1 : 1 ≤ D.pos R) (ht : D.pos R ≤ t) :
    D.Hf d R ⊆ D.clo d t R := by
  rw [D.clo_eq d t R, ite_eq_left ⟨h1, ht⟩]
  exact subset_union_left

/-- A closure contains the closure of each of its entries that is not long-claimed and lies in a
processed row. -/
theorem clo_closed {d : Col S.E} {t : ℕ} {R₀ : S.Row} {w : S.E} (hR₀ : D.proc t R₀)
    (hw : w ∈ D.clo d t R₀) (hproc : D.proc t (S.rowOf w)) (hLC : w ∉ D.LC t d) :
    D.clo d t (S.rowOf w) ⊆ D.clo d t R₀ := by
  induction hn : S.len R₀ using Nat.strong_induction_on generalizing R₀ w with
  | _ n ih =>
    subst hn
    have hw' := hw
    rw [D.clo_eq d t R₀, ite_eq_left hR₀.2] at hw'
    rcases mem_union.mp hw' with hH | hB
    · have hshort : 2 * S.len (S.rowOf w) < S.len R₀ := by
        by_contra hcon
        exact hLC ⟨R₀, hR₀, hH, by unfold Sys.long; omega⟩
      exact D.clo_term_sub hR₀.2.1 hR₀.2.2 hH hshort hproc.1 hproc.2.1 hproc.2.2
    · obtain ⟨w₁, hw₁, hx⟩ := mem_biUnion.mp hB
      by_cases hc : 2 * S.len (S.rowOf w₁) < S.len R₀ ∧ D.m < S.len (S.rowOf w₁) ∧
          1 ≤ D.pos (S.rowOf w₁) ∧ D.pos (S.rowOf w₁) ≤ t
      · rw [ite_eq_left hc] at hx
        have hlt : S.len (S.rowOf w₁) < S.len R₀ := by omega
        have h1 := ih _ hlt (R₀ := S.rowOf w₁) (w := w) ⟨hc.2.1, hc.2.2.1, hc.2.2.2⟩ hx hproc
          hLC rfl
        exact h1.trans
          (D.clo_term_sub hR₀.2.1 hR₀.2.2 hw₁ hc.1 hc.2.1 hc.2.2.1 hc.2.2.2)
      · rw [ite_eq_right hc] at hx
        exact absurd hx (Finset.notMem_empty w)

/-- **Fact 1.** -/
theorem fact1 {d : Col S.E} {R : S.Row} {p : S.P R} {w : S.E} (hw : w ∈ D.V d R p)
    (hproc : D.proc (D.pos R - 1) (S.rowOf w)) (hLC : w ∉ D.LC (D.pos R - 1) d) :
    D.clo d (D.pos R - 1) (S.rowOf w) ⊆ D.V d R p := by
  have hlt : D.pos (S.rowOf w) < D.pos R := by
    have := hproc.2.1
    have := hproc.2.2
    omega
  have hw' := hw
  unfold Data.V at hw'
  rcases mem_union.mp hw' with hq | hB
  · exact D.clo_sub_V hq hproc.1 hproc.2.1 hlt
  · obtain ⟨w₀, hw₀, hx⟩ := mem_biUnion.mp hB
    by_cases hc : D.m < S.len (S.rowOf w₀) ∧ 1 ≤ D.pos (S.rowOf w₀) ∧
        D.pos (S.rowOf w₀) < D.pos R
    · rw [ite_eq_left hc] at hx
      have hp0 : D.proc (D.pos R - 1) (S.rowOf w₀) := ⟨hc.1, hc.2.1, by omega⟩
      exact (D.clo_closed hp0 hx hproc hLC).trans (D.clo_sub_V hw₀ hc.1 hc.2.1 hc.2.2)
    · rw [ite_eq_right hc] at hx
      exact absurd hx (Finset.notMem_empty w)

/-- **Fact 2.** -/
theorem fact2 {d : Col S.E} {R : S.Row} {w : S.E} (hw : w ∈ D.Hf d R)
    (hproc : D.proc (D.pos R - 1) (S.rowOf w)) (hLC : w ∉ D.LC (D.pos R - 1) d) :
    D.clo d (D.pos R - 1) (S.rowOf w) ⊆ D.Hf d R := by
  intro x hx
  by_contra hxH
  unfold Data.Hf at hxH hw
  rw [not_mem_heavy_iff] at hxH
  have hsub : (univ.filter fun p : S.P R => w ∈ D.V d R p)
      ⊆ univ.filter fun p : S.P R => x ∈ D.V d R p := by
    intro p hp
    rw [mem_filter] at hp ⊢
    exact ⟨hp.1, D.fact1 hp.2 hproc hLC hx⟩
  have hcard := Finset.card_le_card hsub
  have hwn : ¬ w ∉ heavy (fun d' p => D.V d' R p) (vb (D.pos R) (S.len R)) d :=
    fun h => h hw
  rw [not_mem_heavy_iff] at hwn
  apply hwn
  refine le_trans ?_ hxH
  exact Nat.mul_le_mul_left _ hcard

theorem card_clo_le (d : Col S.E) (t : ℕ) (R : S.Row) :
    (D.clo d t R).card ≤ gb t (S.len R) := by
  induction t using Nat.strong_induction_on generalizing R with
  | _ t ih => exact D.card_clo_le_of d t (fun s hs R' => ih s hs R') R

theorem card_V_le (d : Col S.E) (R : S.Row) (p : S.P R) :
    (D.V d R p).card ≤ vb (D.pos R) (S.len R) := by
  exact D.card_V_le_of d R p (fun R' => D.card_clo_le d _ R')

theorem card_Hf_le (d : Col S.E) (R : S.Row) :
    (D.Hf d R).card ≤ hb (D.pos R) (S.len R) := by
  exact D.card_Hf_le_of d R (fun R' => D.card_clo_le d _ R')

/-- An entry outside the heavy set lies in few of the sets `V`. -/
theorem not_mem_Hf_iff {d : Col S.E} {R : S.Row} {w : S.E} :
    w ∉ D.Hf d R ↔
      12 * vb (D.pos R) (S.len R) * (univ.filter fun p : S.P R => w ∈ D.V d R p).card
        ≤ Fintype.card (S.P R) := by
  unfold Data.Hf
  exact not_mem_heavy_iff

/-- Counting: the entries of an active row `T` that lie in sets `Zs R` of obligated rows `R` for
which they are long number at most `Cb (len T)`, if each `Zs R` has at most `2 hb²` elements. -/
theorem count_long (hD : D.WF) (Zs : S.Row → Finset S.E)
    (hZ : ∀ R, 1 ≤ D.pos R → (Zs R).card ≤ 2 * (hb (D.pos R) (S.len R)) ^ 2)
    (T : S.Row) (hT : D.m < S.len T) :
    ∃ U : Finset S.E, U.card ≤ Cb (S.len T) ∧
      ∀ w ∈ S.ent T, (∃ R, 1 ≤ D.pos R ∧ S.long w R ∧ w ∈ Zs R) → w ∈ U := by
  set l := S.len T with hl
  refine ⟨(D.oblRows (2 * l)).biUnion fun R => if 1 ≤ D.pos R then Zs R else ∅, ?_, ?_⟩
  · have hterm : ∀ R ∈ D.oblRows (2 * l),
        (if 1 ≤ D.pos R then Zs R else (∅ : Finset S.E)).card ≤ 2 * 2 ^ (l / 8) := by
      intro R hR
      split_ifs with h1
      · have hsp := D.pos_spec h1
        have hsq := hD.hsq (D.pos R) h1 hsp.1 (S.len R) hsp.2.2
        have hlen : S.len R ≤ 2 * l := by
          unfold Data.oblRows at hR
          obtain ⟨j, _, hR⟩ := mem_biUnion.mp hR
          obtain ⟨L, hL, hR⟩ := mem_biUnion.mp hR
          have := ((S.mem_rows R _ _).mp hR).2
          have := Finset.mem_range.mp hL
          omega
        have hpow : 2 ^ (S.len R / 16) ≤ 2 ^ (l / 8) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        have := hZ R h1
        omega
      · simp
    refine (Finset.card_biUnion_le).trans ?_
    have hsum := Finset.sum_le_card_nsmul (D.oblRows (2 * l)) _ (2 * 2 ^ (l / 8)) hterm
    rw [smul_eq_mul] at hsum
    have hrows := D.card_oblRows_le (2 * l)
    have hr : D.r ≤ l := by
      have := hD.r_le
      omega
    have hca := count_arith (r := D.r) (ℓ := l) hr
    calc _ ≤ (D.oblRows (2 * l)).card * (2 * 2 ^ (l / 8)) := hsum
      _ ≤ D.r * 2 ^ (2 * l + 1) * (2 * 2 ^ (l / 8)) := Nat.mul_le_mul_right _ hrows
      _ ≤ Cb l := hca
  · rintro w hw ⟨R, h1, hlong, hwZ⟩
    have hrow : S.rowOf w = T := (S.mem_ent w T).mp hw
    have hlen : S.len R ≤ 2 * l := by
      unfold Sys.long at hlong
      rw [hrow] at hlong
      exact hlong
    refine mem_biUnion.mpr ⟨R, D.mem_oblRows h1 hlen, ?_⟩
    rw [ite_eq_left h1]
    exact hwZ

theorem LC_count (hD : D.WF) (t : ℕ) (d : Col S.E) (T : S.Row) (hT : D.m < S.len T) :
    ∃ U : Finset S.E, U.card ≤ Cb (S.len T) ∧ ∀ w ∈ S.ent T, w ∈ D.LC t d → w ∈ U := by
  have hZ : ∀ R, 1 ≤ D.pos R → (D.Hf d R).card ≤ 2 * (hb (D.pos R) (S.len R)) ^ 2 := by
    intro R _
    have h := D.card_Hf_le d R
    have h2 : hb (D.pos R) (S.len R) ≤ (hb (D.pos R) (S.len R)) ^ 2 := by
      rw [pow_two]
      exact Nat.le_mul_self _
    omega
  obtain ⟨U, hU, hmem⟩ := D.count_long hD (fun R => D.Hf d R) hZ T hT
  refine ⟨U, hU, ?_⟩
  rintro w hw ⟨R, hproc, hH, hlong⟩
  exact hmem w hw ⟨R, hproc.2.1, hlong, hH⟩

theorem dom_count (hD : D.Std) (T : S.Row) (hT : D.m < S.len T) :
    ∃ U : Finset S.E, U.card ≤ Cb (S.len T) ∧ ∀ w ∈ S.ent T, w ∈ D.dom → w ∈ U := by
  obtain ⟨Zs, hcard, hsrc⟩ := hD.S3
  have hZ : ∀ R, 1 ≤ D.pos R → (Zs R).card ≤ 2 * (hb (D.pos R) (S.len R)) ^ 2 := by
    intro R _
    have h := hcard R
    have h2 : hb (D.pos R) (S.len R) ≤ (hb (D.pos R) (S.len R)) ^ 2 := by
      rw [pow_two]
      exact Nat.le_mul_self _
    omega
  obtain ⟨U, hU, hmem⟩ := D.count_long hD.toWF Zs hZ T hT
  refine ⟨U, hU, ?_⟩
  intro w hw hdom
  have hrow : S.rowOf w = T := (S.mem_ent w T).mp hw
  obtain ⟨R, h1, hlen, hwZ⟩ := hsrc w hdom (by rw [hrow]; exact hT)
  refine hmem w hw ⟨R, h1, ?_, hwZ⟩
  unfold Sys.long
  rw [hrow]
  omega

end Data

end BPP
