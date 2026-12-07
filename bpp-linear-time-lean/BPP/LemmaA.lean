/-
Lemma A of `adaptive-oracle-draft-v2.md`, in two forms.

* `lemmaA_abstract`: the minimal-counterexample and double-counting argument (section 4,
  steps (i)-(v)), with the hybrid step given as a hypothesis.  At position `t` of the draft
  the hypothesis is supplied by the hybrid pass (Lemma P); here it is an assumption.
* `lemmaA_one`: the unconditional statement at position 1, where the hybrid is a plain
  overwrite, together with the conflict lemma at position 1.
-/
import BPP.DTree

open Finset

namespace BPP

variable {E : Type*} [DecidableEq E] {P : Type*} [Fintype P] [DecidableEq P]

/-- The heavy set: entries lying in `V c p` for more than a `1/(12 v)` fraction of the paths. -/
def heavy (V : Col E → P → Finset E) (v : ℕ) (c : Col E) : Finset E :=
  (univ.biUnion (V c)).filter fun w =>
    Fintype.card P < 12 * v * (univ.filter fun p => w ∈ V c p).card

/-- The heavy set of a fixed family of path sets. -/
def heavySet (W : P → Finset E) (v : ℕ) : Finset E :=
  (univ.biUnion W).filter fun w =>
    Fintype.card P < 12 * v * (univ.filter fun p => w ∈ W p).card

omit [DecidableEq P] in
theorem heavy_eq_heavySet (V : Col E → P → Finset E) (v : ℕ) (c : Col E) :
    heavy V v c = heavySet (V c) v := rfl

omit [DecidableEq P] in
theorem not_mem_heavy_iff {V : Col E → P → Finset E} {v : ℕ} {c : Col E} {w : E} :
    w ∉ heavy V v c ↔ 12 * v * (univ.filter fun p => w ∈ V c p).card ≤ Fintype.card P := by
  classical
  unfold heavy
  rw [mem_filter, not_and_or, not_lt]
  constructor
  · rintro (h | h)
    · have : (univ.filter fun p => w ∈ V c p) = ∅ := by
        ext p
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · intro hp; exact absurd (mem_biUnion.mpr ⟨p, mem_univ p, hp⟩) h
        · intro hp; simp at hp
      rw [this]; simp
    · exact h
  · intro h; exact Or.inr h

omit [DecidableEq P] in
/-- The heavy set has at most `12 v²` elements. -/
theorem card_heavy_le {V : Col E → P → Finset E} {v : ℕ} {c : Col E}
    (hV : ∀ p, (V c p).card ≤ v) : (heavy V v c).card ≤ 12 * v * v := by
  classical
  set N := Fintype.card P
  set H := heavy V v c
  -- every heavy entry lies in many `V c p`
  have h1 : ∀ w ∈ H, N + 1 ≤ 12 * v * (univ.filter fun p => w ∈ V c p).card := by
    intro w hw
    have := (mem_filter.mp hw).2
    omega
  have h2 : H.card * (N + 1) ≤ ∑ w ∈ H, 12 * v * (univ.filter fun p => w ∈ V c p).card := by
    rw [card_eq_sum_ones, sum_mul]
    exact sum_le_sum fun w hw => by simpa using h1 w hw
  have h3 : ∑ w ∈ H, (univ.filter fun p => w ∈ V c p).card ≤ N * v := by
    calc ∑ w ∈ H, (univ.filter fun p => w ∈ V c p).card
        = ∑ w ∈ H, ∑ p : P, (if w ∈ V c p then 1 else 0) := by
          refine sum_congr rfl fun w _ => ?_
          rw [card_filter]
      _ = ∑ p : P, ∑ w ∈ H, (if w ∈ V c p then 1 else 0) := sum_comm
      _ ≤ ∑ _p : P, v := by
          refine sum_le_sum fun p _ => ?_
          rw [← card_filter]
          exact (card_le_card (fun w hw => (mem_filter.mp hw).2)).trans (hV p)
      _ = N * v := by simp [N]
  have h4 : H.card * (N + 1) ≤ 12 * v * (N * v) := by
    calc H.card * (N + 1) ≤ ∑ w ∈ H, 12 * v * (univ.filter fun p => w ∈ V c p).card := h2
      _ = 12 * v * ∑ w ∈ H, (univ.filter fun p => w ∈ V c p).card := by rw [mul_sum]
      _ ≤ 12 * v * (N * v) := Nat.mul_le_mul_left _ h3
  by_contra hlt
  push Not at hlt
  have : (12 * v * v + 1) * (N + 1) ≤ H.card * (N + 1) := Nat.mul_le_mul_right _ hlt
  nlinarith

/-- Step (i): if `c` rejects and `d` accepts, more than a third of the paths see a
difference between `d` and `c` on `V c p`. -/
theorem card_pne_gt {tree : P → DTree E} {V : Col E → P → Finset E} {c d : Col E}
    (hVc : ∀ p, (tree p).queries c ⊆ V c p)
    (hrej : Rejects tree c) (hacc : Accepts tree d) :
    Fintype.card P < 3 * (univ.filter fun p => ∃ w ∈ V c p, d w ≠ c w).card := by
  classical
  set Ad := univ.filter fun p => (tree p).eval d = true
  set Ac := univ.filter fun p => (tree p).eval c = true
  have hsub : Ad \ Ac ⊆ univ.filter fun p => ∃ w ∈ V c p, d w ≠ c w := by
    intro p hp
    rw [mem_sdiff] at hp
    have hd : (tree p).eval d = true := (mem_filter.mp hp.1).2
    have hc : ¬ (tree p).eval c = true := fun h => hp.2 (mem_filter.mpr ⟨mem_univ _, h⟩)
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    by_contra hno
    push Not at hno
    have := DTree.eval_congr (tree p) (fun w hw => hno w (hVc p hw))
    exact hc (this ▸ hd)
  have h1 : Ad.card - Ac.card ≤ (Ad \ Ac).card := le_card_sdiff _ _
  have h2 := card_le_card hsub
  have ha : 2 * Fintype.card P < 3 * Ad.card := hacc
  have hr : 3 * Ac.card < Fintype.card P := hrej
  omega

omit [DecidableEq P] in
/-- Step (ii), the double counting.  `S` is any set of more than a third of the paths, and
every entry where `d` and `c` differ is light for `c`.  Then some `q ∈ S` is such that fewer
than a quarter of the paths `p` have `V d p` meeting `V c q` at a difference. -/
theorem double_count {V : Col E → P → Finset E} {v : ℕ} {c d : Col E}
    (hV : ∀ p, (V d p).card ≤ v)
    (hlight : ∀ w, d w ≠ c w → w ∉ heavy V v c)
    {S : Finset P} (hS : Fintype.card P < 3 * S.card) :
    ∃ q ∈ S, 4 * (univ.filter fun p => ∃ w ∈ V d p, w ∈ V c q ∧ d w ≠ c w).card
      < Fintype.card P := by
  classical
  set N := Fintype.card P
  let B : P → Finset P := fun q => univ.filter fun p => ∃ w ∈ V d p, w ∈ V c q ∧ d w ≠ c w
  let cnt : E → ℕ := fun w => (univ.filter fun q => w ∈ V c q).card
  by_contra hno
  push Not at hno
  have hno' : ∀ q ∈ S, N ≤ 4 * (B q).card := hno
  have hSN : S.card ≤ N := by simpa [N] using card_le_univ S
  -- each `B q` is bounded by a double sum of indicators
  have key : ∀ q, (B q).card ≤
      ∑ p : P, ∑ w ∈ V d p, (if w ∈ V c q ∧ d w ≠ c w then 1 else 0) := by
    intro q
    rw [card_filter]
    refine sum_le_sum fun p _ => ?_
    split_ifs with h
    · obtain ⟨w, hw, hw'⟩ := h
      calc 1 = (if w ∈ V c q ∧ d w ≠ c w then 1 else 0) := by simp [hw']
        _ ≤ ∑ w ∈ V d p, (if w ∈ V c q ∧ d w ≠ c w then 1 else 0) :=
          single_le_sum (f := fun w => if w ∈ V c q ∧ d w ≠ c w then 1 else 0)
            (fun _ _ => Nat.zero_le _) hw
    · exact Nat.zero_le _
  have total : ∑ q : P, (B q).card ≤
      ∑ p : P, ∑ w ∈ V d p, (if d w ≠ c w then cnt w else 0) := by
    calc ∑ q : P, (B q).card
        ≤ ∑ q : P, ∑ p : P, ∑ w ∈ V d p, (if w ∈ V c q ∧ d w ≠ c w then 1 else 0) :=
          sum_le_sum fun q _ => key q
      _ = ∑ p : P, ∑ q : P, ∑ w ∈ V d p, (if w ∈ V c q ∧ d w ≠ c w then 1 else 0) := sum_comm
      _ = ∑ p : P, ∑ w ∈ V d p, ∑ q : P, (if w ∈ V c q ∧ d w ≠ c w then 1 else 0) :=
          sum_congr rfl fun p _ => sum_comm
      _ = ∑ p : P, ∑ w ∈ V d p, (if d w ≠ c w then cnt w else 0) := by
          refine sum_congr rfl fun p _ => sum_congr rfl fun w _ => ?_
          by_cases h : d w ≠ c w
          · have h' : (if d w ≠ c w then cnt w else 0) = cnt w := by simp [h]
            rw [h']
            simp only [cnt, card_filter]
            refine sum_congr rfl fun q _ => ?_
            simp [h]
          · simp [h]
  have bound : 12 * v * ∑ q : P, (B q).card ≤ N * (v * N) := by
    calc 12 * v * ∑ q : P, (B q).card
        ≤ 12 * v * ∑ p : P, ∑ w ∈ V d p, (if d w ≠ c w then cnt w else 0) :=
          Nat.mul_le_mul_left _ total
      _ = ∑ p : P, ∑ w ∈ V d p, 12 * v * (if d w ≠ c w then cnt w else 0) := by
          rw [mul_sum]; exact sum_congr rfl fun p _ => mul_sum _ _ _
      _ ≤ ∑ p : P, ∑ _w ∈ V d p, N := by
          refine sum_le_sum fun p _ => sum_le_sum fun w _ => ?_
          split_ifs with h
          · exact not_mem_heavy_iff.mp (hlight w h)
          · simp
      _ ≤ ∑ _p : P, v * N := by
          refine sum_le_sum fun p _ => ?_
          rw [sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (hV p)
      _ = N * (v * N) := by simp [N]
  have lower : N * S.card ≤ 4 * ∑ q : P, (B q).card := by
    calc N * S.card = ∑ _q ∈ S, N := by simp [mul_comm]
      _ ≤ ∑ q ∈ S, 4 * (B q).card := sum_le_sum hno'
      _ = 4 * ∑ q ∈ S, (B q).card := by rw [mul_sum]
      _ ≤ 4 * ∑ q : P, (B q).card :=
          Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ S))
  rcases Nat.eq_zero_or_pos v with hv | hv
  · -- `v = 0`: every `V d p` is empty, so every `B q` is empty
    have hB : ∀ q, (B q).card = 0 := by
      intro q
      rw [card_eq_zero, filter_eq_empty_iff]
      rintro p - ⟨w, hw, -⟩
      have := hV p
      rw [hv, Nat.le_zero, card_eq_zero] at this
      rw [this] at hw
      simp at hw
    have : N * S.card ≤ 0 := by simpa [hB] using lower
    have hN : 0 < N := by omega
    have hS0 : 0 < S.card := by omega
    have := Nat.mul_pos hN hS0
    omega
  · have hN : 0 < N := by omega
    -- 12 v N |S| ≤ 48 v Σ ≤ 4 v N², but 3 |S| > N
    have e1 : 12 * v * (N * S.card) ≤ 4 * (N * (v * N)) := by
      calc 12 * v * (N * S.card) ≤ 12 * v * (4 * ∑ q : P, (B q).card) :=
            Nat.mul_le_mul_left _ lower
        _ = 4 * (12 * v * ∑ q : P, (B q).card) := by ring
        _ ≤ 4 * (N * (v * N)) := Nat.mul_le_mul_left _ bound
    have e2 : 4 * (N * (v * N)) < 12 * v * (N * S.card) := by
      have : 4 * v * N * N < 4 * v * N * (3 * S.card) :=
        Nat.mul_lt_mul_of_pos_left hS (by positivity)
      calc 4 * (N * (v * N)) = 4 * v * N * N := by ring
        _ < 4 * v * N * (3 * S.card) := this
        _ = 12 * v * (N * S.card) := by ring
    omega

/-- **Lemma A, abstract form.**  `c` rejects.  `K` is a class of colourings that accept and
agree with `c` on its heavy set.  Suppose every `d ∈ K` and every set `F` of the form
`heavy ∪ ⋃_{p ∈ S'} V c p` admit a hybrid `e`: equal to `c` on `F`, with every path whose set
`V d p` avoids the differences inside `F` running as under `d`, having a value, and lying in
`K` if it accepts.  Then `K` is empty. -/
theorem lemmaA_abstract (tree : P → DTree E) (V : Col E → P → Finset E) (v : ℕ)
    (c : Col E) (K : Set (Col E))
    (hVc : ∀ p, (tree p).queries c ⊆ V c p)
    (hV : ∀ d ∈ K, ∀ p, (V d p).card ≤ v)
    (hrej : Rejects tree c)
    (hacc : ∀ d ∈ K, Accepts tree d)
    (hH : ∀ d ∈ K, ∀ w ∈ heavy V v c, d w = c w)
    (hyb : ∀ d ∈ K, ∀ S' : Finset P,
      ∃ e : Col E, (∀ w ∈ heavy V v c ∪ S'.biUnion (V c), e w = c w) ∧
        (∀ p, (∀ w ∈ V d p, w ∈ heavy V v c ∪ S'.biUnion (V c) → d w = c w) →
          (tree p).eval e = (tree p).eval d) ∧
        Valued tree e ∧ (Accepts tree e → e ∈ K)) :
    K = ∅ := by
  classical
  set N := Fintype.card P
  let Pne : Col E → Finset P := fun d => univ.filter fun p => ∃ w ∈ V c p, d w ≠ c w
  have main : ∀ n, ∀ d ∈ K, (Pne d).card = n → False := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro d hd hn
      -- (i)
      have hS : N < 3 * (Pne d).card := card_pne_gt hVc hrej (hacc d hd)
      -- (ii)
      have hlight : ∀ w, d w ≠ c w → w ∉ heavy V v c := fun w hw hwH => hw (hH d hd w hwH)
      obtain ⟨q, hqS, hq⟩ := double_count (hV d hd) hlight hS
      set B := univ.filter fun p => ∃ w ∈ V d p, w ∈ V c q ∧ d w ≠ c w
      -- (iii)
      let S' : Finset P := insert q (univ.filter fun p => p ∉ Pne d)
      let F : Finset E := heavy V v c ∪ S'.biUnion (V c)
      obtain ⟨e, heF, hpres, hval, hK⟩ := hyb d hd S'
      -- (iv) paths outside `B` run as under `d`
      have hrun : ∀ p, p ∉ B → (tree p).eval e = (tree p).eval d := by
        intro p hp
        apply hpres
        intro w hwV hwF
        simp only [S', mem_union, mem_biUnion, mem_insert, mem_filter, mem_univ, true_and] at hwF
        rcases hwF with hwH | ⟨p', hp', hw'⟩
        · exact hH d hd w hwH
        · rcases hp' with rfl | hp'
          · by_contra hne
            exact hp (mem_filter.mpr ⟨mem_univ _, w, hwV, hw', hne⟩)
          · by_contra hne
            exact hp' (mem_filter.mpr ⟨mem_univ _, w, hw', hne⟩)
      have hsub : (univ.filter fun p => (tree p).eval d = true) \ B ⊆
          univ.filter fun p => (tree p).eval e = true := by
        intro p hp
        rw [mem_sdiff] at hp
        rw [mem_filter]
        exact ⟨mem_univ _, (hrun p hp.2).trans (mem_filter.mp hp.1).2⟩
      have h1 : acc tree d - B.card ≤ acc tree e :=
        (le_card_sdiff _ _).trans (card_le_card hsub)
      have hd_acc : 2 * N < 3 * acc tree d := hacc d hd
      have he_acc : Accepts tree e := by
        rcases hval with h | h
        · exact h
        · exfalso
          have h' : 3 * acc tree e < N := h
          omega
      have heK : e ∈ K := hK he_acc
      -- (v) the set of disturbed paths shrinks
      have hlt : (Pne e).card < (Pne d).card := by
        apply card_lt_card
        rw [ssubset_iff_of_subset]
        · refine ⟨q, hqS, ?_⟩
          intro hqe
          obtain ⟨w, hw, hne⟩ := (mem_filter.mp hqe).2
          apply hne
          apply heF
          simp only [S', mem_union, mem_biUnion, mem_insert, mem_filter, mem_univ, true_and]
          exact Or.inr ⟨q, Or.inl rfl, hw⟩
        · intro p hp
          by_contra hpd
          obtain ⟨w, hw, hne⟩ := (mem_filter.mp hp).2
          apply hne
          apply heF
          simp only [S', mem_union, mem_biUnion, mem_insert, mem_filter, mem_univ, true_and]
          exact Or.inr ⟨p, Or.inr hpd, hw⟩
      exact ih _ (hn ▸ hlt) e heK rfl
  by_contra hne
  obtain ⟨d0, hd0⟩ := Set.nonempty_iff_ne_empty.mpr hne
  exact main _ d0 hd0 rfl

/-! ### Position 1: the hybrid is an overwrite -/

/-- A class of colourings closed under pointwise mixing of two of its members.  At position 1
of the draft this is the class of all colourings extending the frozen part `π`. -/
def MixClosed (C : Set (Col E)) : Prop :=
  ∀ c ∈ C, ∀ d ∈ C, ∀ e : Col E, (∀ w, e w = c w ∨ e w = d w) → e ∈ C

/-- At position 1 the set attached to a path is its set of queries. -/
def V1 (tree : P → DTree E) (c : Col E) (p : P) : Finset E := (tree p).queries c

/-- The heavy set at position 1, for a computation making at most `q` queries per path. -/
def H1 (tree : P → DTree E) (q : ℕ) (c : Col E) : Finset E := heavy (V1 tree) q c

omit [DecidableEq P] in
theorem card_H1_le (tree : P → DTree E) (q : ℕ) (hq : ∀ p, (tree p).depth ≤ q) (c : Col E) :
    (H1 tree q c).card ≤ 12 * q * q :=
  card_heavy_le fun p => (DTree.card_queries_le c (tree p)).trans (hq p)

theorem lemmaA_one_aux (tree : P → DTree E) (q : ℕ) (hq : ∀ p, (tree p).depth ≤ q)
    (C : Set (Col E)) (hmix : MixClosed C) (hrob : ∀ e ∈ C, Valued tree e)
    {c d : Col E} (hc : c ∈ C) (hd : d ∈ C) (hagree : ∀ w ∈ H1 tree q c, d w = c w)
    (hrej : Rejects tree c) (hacc : Accepts tree d) : False := by
  classical
  let K : Set (Col E) := {d' | d' ∈ C ∧ (∀ w ∈ H1 tree q c, d' w = c w) ∧ Accepts tree d'}
  have hK : K = ∅ := by
    apply lemmaA_abstract tree (V1 tree) q c K
    · intro p; exact subset_rfl
    · intro d' _ p; exact (DTree.card_queries_le d' (tree p)).trans (hq p)
    · exact hrej
    · intro d' hd'; exact hd'.2.2
    · intro d' hd'; exact hd'.2.1
    · intro d' hd' S'
      set F : Finset E := heavy (V1 tree) q c ∪ S'.biUnion (V1 tree c) with hF
      have hHF : H1 tree q c ⊆ F := fun w hw => mem_union_left _ hw
      refine ⟨fun w => if w ∈ F then c w else d' w, ?_, ?_, ?_, ?_⟩
      · intro w hw; simp [hw]
      · intro p hp
        apply DTree.eval_congr
        intro w hw
        by_cases hwF : w ∈ F
        · simp only [hwF, ite_true]; exact (hp w hw hwF).symm
        · simp [hwF]
      · apply hrob
        apply hmix c hc d' hd'.1
        intro w; by_cases hwF : w ∈ F <;> simp [hwF]
      · intro hacc'
        refine ⟨?_, ?_, hacc'⟩
        · apply hmix c hc d' hd'.1
          intro w; by_cases hwF : w ∈ F <;> simp [hwF]
        · intro w hw; simp [hHF hw]
  have : d ∈ K := ⟨hd, hagree, hacc⟩
  rw [hK] at this
  exact this

/-- **Lemma A at position 1.**  Let the computation make at most `q` queries per path and have
a value under every colouring of a mix-closed class `C`.  If `c, d ∈ C` agree on the heavy
set of `c`, the computation has the same value under both. -/
theorem lemmaA_one (tree : P → DTree E) (q : ℕ) (hq : ∀ p, (tree p).depth ≤ q)
    (C : Set (Col E)) (hmix : MixClosed C) (hrob : ∀ e ∈ C, Valued tree e)
    {c d : Col E} (hc : c ∈ C) (hd : d ∈ C) (hagree : ∀ w ∈ H1 tree q c, d w = c w) :
    (Accepts tree c ↔ Accepts tree d) ∧ (Rejects tree c ↔ Rejects tree d) := by
  classical
  -- the same computation with outputs flipped
  let tree' : P → DTree E := fun p => (tree p).neg
  have hq' : ∀ p, (tree' p).depth ≤ q := fun p => by simpa [tree'] using hq p
  have hrob' : ∀ e ∈ C, Valued tree' e := fun e he => by
    rcases hrob e he with h | h
    · exact Or.inr ((rejects_neg_iff tree e).mpr h)
    · exact Or.inl ((accepts_neg_iff tree e).mpr h)
  have hH' : H1 tree' q c = H1 tree q c := by
    unfold H1 V1 heavy
    simp [tree']
  have no1 : Rejects tree c → Accepts tree d → False :=
    lemmaA_one_aux tree q hq C hmix hrob hc hd hagree
  have no2 : Accepts tree c → Rejects tree d → False := fun ha hr =>
    lemmaA_one_aux tree' q hq' C hmix hrob' hc hd (by rw [hH']; exact hagree)
      ((rejects_neg_iff tree c).mpr ha) ((accepts_neg_iff tree d).mpr hr)
  have vc := hrob c hc
  have vd := hrob d hd
  have xc := not_accepts_and_rejects tree c
  have xd := not_accepts_and_rejects tree d
  constructor
  · constructor
    · intro ha
      rcases vd with h | h
      · exact h
      · exact (no2 ha h).elim
    · intro ha
      rcases vc with h | h
      · exact h
      · exact (no1 h ha).elim
  · constructor
    · intro hr
      rcases vd with h | h
      · exact (no1 hr h).elim
      · exact h
    · intro hr
      rcases vc with h | h
      · exact (no2 h hr).elim
      · exact h

/-- **Conflict lemma at position 1.**  If two colourings of the class give the computation
different values, their heavy sets share an entry on which they differ. -/
theorem conflict_one (tree : P → DTree E) (q : ℕ) (hq : ∀ p, (tree p).depth ≤ q)
    (C : Set (Col E)) (hmix : MixClosed C) (hrob : ∀ e ∈ C, Valued tree e)
    {g h : Col E} (hg : g ∈ C) (hh : h ∈ C)
    (hdiff : Rejects tree g ∧ Accepts tree h) :
    ∃ w, w ∈ H1 tree q g ∧ w ∈ H1 tree q h ∧ g w ≠ h w := by
  classical
  by_contra hno
  push Not at hno
  -- overwrite `h` by `g` on the heavy set of `g`
  let e : Col E := fun w => if w ∈ H1 tree q g then g w else h w
  have heC : e ∈ C := by
    apply hmix g hg h hh
    intro w; by_cases hw : w ∈ H1 tree q g <;> simp [e, hw]
  have h1 := lemmaA_one tree q hq C hmix hrob hg heC (fun w hw => by simp [e, hw])
  have h2 := lemmaA_one tree q hq C hmix hrob hh heC (fun w hw => by
    by_cases hwg : w ∈ H1 tree q g
    · simp only [e, hwg, ite_true]; exact hno w hwg hw
    · simp [e, hwg])
  exact not_accepts_and_rejects tree e ⟨h2.1.mp hdiff.2, h1.2.mp hdiff.1⟩

end BPP
