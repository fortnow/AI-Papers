/-
Lemma A at position `i`, from Lemma P at level `i - 1` (section 4).
-/
import BPP.Closure

open Finset Classical

namespace BPP

namespace Data

variable {S : Sys} (D : Data S)

/-- The wrong entries of `R'` under `d'` that are not excused by `c`: not wrong for `c`, not
long-claimed for `c` at level `t`, and not frozen. -/
noncomputable def exc (c : Col S.E) (t : ℕ) (d' : Col S.E) (R' : S.Row) : Finset S.E :=
  (S.wrongSet d' R').filter fun w => ¬ (c w ≠ S.valB R' c ∨ w ∈ D.LC t c ∨ w ∈ D.dom)

theorem mem_exc {c : Col S.E} {t : ℕ} {d' : Col S.E} {R' : S.Row} {w : S.E} :
    w ∈ D.exc c t d' R' ↔
      (w ∈ S.ent R' ∧ d' w ≠ S.valB R' d') ∧
        ¬ (c w ≠ S.valB R' c ∨ w ∈ D.LC t c ∨ w ∈ D.dom) := by
  unfold Data.exc
  rw [mem_filter, S.mem_wrongSet]

/-- A colouring extending the frozen part, giving the rows of position `≤ t` a value, and with
few unexcused wrong entries, is a member at tolerance `rho / 2`. -/
theorem mem_of_exc (hD : D.Std) {i : ℕ} (h1 : 1 ≤ i) (hr : i ≤ D.r) {t : ℕ} {c e : Col S.E}
    (hc : c ∈ D.Mem t (D.rho i / 8))
    (hpi : ∀ w ∈ D.dom, e w = D.pi w)
    (hv : ∀ R', 1 ≤ D.pos R' → D.pos R' ≤ t → Valued (S.tree R') e)
    (hx : ∀ R', D.proc t R' → ((D.exc c t e R').card : ℚ) ≤ D.rho i / 3 * 8 ^ S.len R') :
    e ∈ D.Mem t (D.rho i / 2) := by
  refine ⟨hpi, fun R' h1' ht' => ⟨hv R' h1' ht', fun hm => ?_⟩⟩
  obtain ⟨U₁, hU₁, hU₁'⟩ := D.LC_count hD.toWF t c R' hm
  obtain ⟨U₂, hU₂, hU₂'⟩ := D.dom_count hD R' hm
  have hsub : S.wrongSet e R' ⊆ D.exc c t e R' ∪ (S.wrongSet c R' ∪ (U₁ ∪ U₂)) := by
    intro w hw
    have hw' := S.mem_wrongSet.mp hw
    by_cases hno : c w ≠ S.valB R' c ∨ w ∈ D.LC t c ∨ w ∈ D.dom
    · refine mem_union_right _ ?_
      rcases hno with h | h | h
      · exact mem_union_left _ (S.mem_wrongSet.mpr ⟨hw'.1, h⟩)
      · exact mem_union_right _ (mem_union_left _ (hU₁' w hw'.1 h))
      · exact mem_union_right _ (mem_union_right _ (hU₂' w hw'.1 h))
    · exact mem_union_left _ (D.mem_exc.mpr ⟨hw', hno⟩)
  have hcard : (S.wrongSet e R').card ≤
      (D.exc c t e R').card + ((S.wrongSet c R').card + (U₁.card + U₂.card)) := by
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
    refine Nat.add_le_add_left ((card_union_le _ _).trans ?_) _
    exact Nat.add_le_add_left (card_union_le _ _) _
  have hcardQ : ((S.wrongSet e R').card : ℚ) ≤
      (D.exc c t e R').card + ((S.wrongSet c R').card + ((U₁.card : ℚ) + U₂.card)) := by
    exact_mod_cast hcard
  have hU₁Q : (U₁.card : ℚ) ≤ Cb (S.len R') := by exact_mod_cast hU₁
  have hU₂Q : (U₂.card : ℚ) ≤ Cb (S.len R') := by exact_mod_cast hU₂
  have hcw := D.Mem_wrong hc h1' ht' hm
  have hcb := Std.cb_le D hD h1 hr hm
  have hxx := hx R' ⟨hm, h1', ht'⟩
  have hpos : 0 < D.rho i * 8 ^ S.len R' := mul_pos (D.rho_pos i) (by positivity)
  linarith

/-- The hybrid step of Lemma A: the output of the pass at level `pos R - 1` with respect to a
finset `F₀` satisfying the closure condition. -/
theorem lemA_hyb (hD : D.Std) {R : S.Row} (h1 : 1 ≤ D.pos R)
    (hP : D.PassOK (D.pos R - 1))
    {c d' : Col S.E} (hc : c ∈ D.Mem (D.pos R - 1) (D.rho (D.pos R) / 8))
    (hpi : ∀ w ∈ D.dom, d' w = D.pi w)
    (hv : ∀ R', 1 ≤ D.pos R' → D.pos R' ≤ D.pos R - 1 → Valued (S.tree R') d')
    (hx : ∀ R', D.proc (D.pos R - 1) R' →
      ((D.exc c (D.pos R - 1) d' R').card : ℚ) ≤ D.rho (D.pos R) / 3 * 8 ^ S.len R')
    (F₀ : Finset S.E)
    (hF₀ : ∀ w ∈ F₀, D.proc (D.pos R - 1) (S.rowOf w) → w ∉ D.LC (D.pos R - 1) c →
      D.clo c (D.pos R - 1) (S.rowOf w) ⊆ F₀) :
    ∃ e : Col S.E, (∀ w ∈ F₀, e w = c w) ∧
      (∀ p : S.P R, (∀ w ∈ D.V d' R p, w ∈ F₀ → d' w = c w) →
        (S.tree R p).eval e = (S.tree R p).eval d') ∧
      e ∈ D.Mem (D.pos R - 1) (D.rho (D.pos R) / 2) ∧
      (∀ w ∈ D.dom, e w = D.pi w) ∧
      (∀ R', 1 ≤ D.pos R' → D.pos R' ≤ D.pos R - 1 → Valued (S.tree R') e) ∧
      (∀ R', D.proc (D.pos R - 1) R' →
        ((D.exc c (D.pos R - 1) e R').card : ℚ) ≤ D.rho (D.pos R) / 3 * 8 ^ S.len R') := by
  have hr : D.pos R ≤ D.r := D.pos_le_r R
  have hρ : 0 < D.rho (D.pos R) := D.rho_pos _
  have hd'M : d' ∈ D.Mem (D.pos R - 1) (D.rho (D.pos R) / 2) :=
    D.mem_of_exc hD h1 hr hc hpi hv hx
  have hcM : c ∈ D.Mem (D.pos R - 1) (D.rho (D.pos R) / 2) :=
    D.Mem_mono (le_refl _) (by linarith) hc
  have req : D.PassReq (D.pos R - 1) (D.rho (D.pos R)) d' c (D.dom ∪ ↑F₀) := by
    refine ⟨?_, ?_, hd'M, hcM, Set.subset_union_left, ?_⟩
    · intro j hj1 hjt
      have hlt := D.rho_lt hD.toWF hj1 (by omega : j < D.pos R) hr
      have hj := D.rho_pos j
      linarith
    · intro ℓ hℓ
      have hcb := Std.cb_le D hD h1 hr hℓ
      have h0 : (0 : ℚ) ≤ Cb ℓ := Nat.cast_nonneg _
      linarith
    · intro w hw hnd hproc hLC
      rcases hw with hw | hw
      · exact absurd hw hnd
      · intro x hx'
        exact Or.inr (mem_coe.mpr (hF₀ w (mem_coe.mp hw) hproc hLC (mem_coe.mp hx')))
  obtain ⟨hM, hPa, hPb, hP2, hP3⟩ := hP _ _ _ _ req
  have hpiE : ∀ w ∈ D.dom, D.pass (D.pos R - 1) d' c (D.dom ∪ ↑F₀) w = D.pi w :=
    fun w hw => (hP2 w (Or.inl hw)).trans (hc.1 w hw)
  have hvE : ∀ R', 1 ≤ D.pos R' → D.pos R' ≤ D.pos R - 1 →
      Valued (S.tree R') (D.pass (D.pos R - 1) d' c (D.dom ∪ ↑F₀)) :=
    fun R' a b => (hM.2 R' a b).1
  have hxE : ∀ R', D.proc (D.pos R - 1) R' →
      ((D.exc c (D.pos R - 1) (D.pass (D.pos R - 1) d' c (D.dom ∪ ↑F₀)) R').card : ℚ)
        ≤ D.rho (D.pos R) / 3 * 8 ^ S.len R' := by
    intro R' hproc
    by_cases heq : S.valB R' (D.pass (D.pos R - 1) d' c (D.dom ∪ ↑F₀)) = S.valB R' d'
    · have hsub : D.exc c (D.pos R - 1) (D.pass (D.pos R - 1) d' c (D.dom ∪ ↑F₀)) R'
          ⊆ D.exc c (D.pos R - 1) d' R' := by
        intro w hw
        obtain ⟨⟨hwe, hne⟩, hno⟩ := D.mem_exc.mp hw
        rcases hPa R' hproc heq w hwe hne with h | h
        · exact D.mem_exc.mpr ⟨⟨hwe, h⟩, hno⟩
        · exact absurd h hno
      exact (Nat.cast_le.mpr (card_le_card hsub)).trans (hx R' hproc)
    · obtain ⟨Λ, hΛ, hΛ'⟩ := hPb R' hproc heq
      have hsub : D.exc c (D.pos R - 1) (D.pass (D.pos R - 1) d' c (D.dom ∪ ↑F₀)) R' ⊆ Λ := by
        intro w hw
        obtain ⟨⟨hwe, hne⟩, hno⟩ := D.mem_exc.mp hw
        rcases hΛ' w hwe hne with h | h | h | h
        · exact absurd (Or.inl h) hno
        · exact absurd (Or.inr (Or.inl h)) hno
        · exact absurd (Or.inr (Or.inr h)) hno
        · exact h
      have hcard : (D.exc c (D.pos R - 1) (D.pass (D.pos R - 1) d' c (D.dom ∪ ↑F₀)) R').card
          ≤ 2 * Cb (S.len R') := (card_le_card hsub).trans hΛ
      have hcardQ : ((D.exc c (D.pos R - 1)
          (D.pass (D.pos R - 1) d' c (D.dom ∪ ↑F₀)) R').card : ℚ) ≤ 2 * (Cb (S.len R') : ℚ) := by
        exact_mod_cast hcard
      have hcb := Std.cb_le D hD h1 hr hproc.1
      have hpos : 0 < D.rho (D.pos R) * 8 ^ S.len R' := mul_pos hρ (by positivity)
      linarith
  refine ⟨D.pass (D.pos R - 1) d' c (D.dom ∪ ↑F₀), ?_, ?_, ?_, hpiE, hvE, hxE⟩
  · exact fun w hw => hP2 w (Or.inr (mem_coe.mpr hw))
  · intro p hp
    have key : ∀ w' ∈ D.V d' R p, w' ∈ D.dom ∪ (↑F₀ : Set S.E) → d' w' = c w' := by
      intro w' hV hF
      rcases hF with h | h
      · exact (hpi w' h).trans (hc.1 w' h).symm
      · exact hp w' hV (mem_coe.mp h)
    apply DTree.eval_congr
    intro w hw
    by_contra hne
    rcases hP3 w hne with ⟨hF, hdc⟩ | ⟨hproc, hLC, w', hw', hF, hdc⟩
    · exact hdc (key w (D.queries_sub_V d' R p hw) hF)
    · have hlt : D.pos (S.rowOf w) < D.pos R := by
        have := hproc.2.2
        omega
      have hV : w' ∈ D.V d' R p := D.clo_sub_V hw hproc.1 hproc.2.1 hlt hw'
      exact hdc (key w' hV hF)
  · exact D.mem_of_exc hD h1 hr hc hpiE hvE hxE

/-- The core of Lemma A, for a family of trees with the same runs as `S.tree R` (the trees
themselves, or the trees with outputs flipped): `c` rejecting and `d` accepting is impossible. -/
theorem lemA_core (hD : D.Std) {R : S.Row} (h1 : 1 ≤ D.pos R)
    (hP : D.PassOK (D.pos R - 1))
    (tree : S.P R → DTree S.E)
    (hq : ∀ p (c : Col S.E), (tree p).queries c = (S.tree R p).queries c)
    (hev : ∀ p (e d : Col S.E), (S.tree R p).eval e = (S.tree R p).eval d →
      (tree p).eval e = (tree p).eval d)
    (hval : ∀ e : Col S.E, Valued (S.tree R) e → Valued tree e)
    {c d : Col S.E} (hc : c ∈ D.Mem (D.pos R - 1) (D.rho (D.pos R) / 8))
    (hd : d ∈ D.Mem (D.pos R - 1) (D.rho (D.pos R) / 3))
    (hag : ∀ w ∈ D.Hf c R, d w = c w)
    (hrej : Rejects tree c) (hacc : Accepts tree d) : False := by
  let K : Set (Col S.E) := {d' | (∀ w ∈ D.dom, d' w = D.pi w) ∧ (∀ w ∈ D.Hf c R, d' w = c w) ∧
    Accepts tree d' ∧
    (∀ R', 1 ≤ D.pos R' → D.pos R' ≤ D.pos R - 1 → Valued (S.tree R') d') ∧
    ∀ R', D.proc (D.pos R - 1) R' →
      ((D.exc c (D.pos R - 1) d' R').card : ℚ) ≤ D.rho (D.pos R) / 3 * 8 ^ S.len R'}
  have hK : K = ∅ := by
    apply lemmaA_abstract tree (fun d' p => D.V d' R p) (vb (D.pos R) (S.len R)) c K
    · intro p
      rw [hq]
      exact D.queries_sub_V c R p
    · intro d' _ p
      exact D.card_V_le d' R p
    · exact hrej
    · intro d' hd'
      exact hd'.2.2.1
    · intro d' hd'
      exact hd'.2.1
    · intro d' hd' S'
      obtain ⟨hk1, hk2, hk3, hk4, hk5⟩ := hd'
      have hcl : ∀ w ∈ D.Hf c R ∪ S'.biUnion (fun p => D.V c R p),
          D.proc (D.pos R - 1) (S.rowOf w) → w ∉ D.LC (D.pos R - 1) c →
          D.clo c (D.pos R - 1) (S.rowOf w) ⊆ D.Hf c R ∪ S'.biUnion (fun p => D.V c R p) := by
        intro w hw hproc hLC
        rcases mem_union.mp hw with h | h
        · exact (D.fact2 h hproc hLC).trans subset_union_left
        · obtain ⟨p, hp, hwp⟩ := mem_biUnion.mp h
          exact (D.fact1 hwp hproc hLC).trans
            (fun x hx => mem_union_right _ (mem_biUnion.mpr ⟨p, hp, hx⟩))
      obtain ⟨e, he1, he2, heM, he4, he5, he6⟩ :=
        D.lemA_hyb hD h1 hP hc hk1 hk4 hk5 (D.Hf c R ∪ S'.biUnion (fun p => D.V c R p)) hcl
      refine ⟨e, he1, ?_, ?_, ?_⟩
      · intro p hp
        exact hev p e d' (he2 p hp)
      · exact hval e (Std.valued D hD h1 (le_refl _) heM)
      · intro ha
        exact ⟨he4, fun w hw => he1 w (mem_union_left _ hw), ha, he5, he6⟩
  have hdK : d ∈ K := by
    refine ⟨hd.1, hag, hacc, fun R' a b => (hd.2 R' a b).1, fun R' hproc => ?_⟩
    have hsub : D.exc c (D.pos R - 1) d R' ⊆ S.wrongSet d R' := by
      unfold Data.exc
      exact filter_subset _ _
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans
      (D.Mem_wrong hd hproc.2.1 hproc.2.2 hproc.1)
  rw [hK] at hdK
  exact hdK

theorem lemA_of_pass (hD : D.Std) {i : ℕ} (h1 : 1 ≤ i) (hr : i ≤ D.r)
    (hP : D.PassOK (i - 1)) : D.LemA i := by
  intro R hpos c hc d hd hag
  subst hpos
  have hρ := D.rho_pos (D.pos R)
  have vc : Valued (S.tree R) c := Std.valued D hD h1 (by linarith) hc
  have vd : Valued (S.tree R) d := Std.valued D hD h1 (by linarith) hd
  have no1 : Rejects (S.tree R) c → Accepts (S.tree R) d → False :=
    D.lemA_core hD h1 hP (S.tree R) (fun _ _ => rfl) (fun _ _ _ h => h) (fun _ h => h)
      hc hd hag
  have no2 : Accepts (S.tree R) c → Rejects (S.tree R) d → False := fun ha hr' =>
    D.lemA_core hD h1 hP (fun p => (S.tree R p).neg) (fun p c => DTree.queries_neg c _)
      (fun p e d h => by rw [DTree.eval_neg, DTree.eval_neg, h])
      (fun e h => by
        rcases h with h | h
        · exact Or.inr ((rejects_neg_iff (S.tree R) e).mpr h)
        · exact Or.inl ((accepts_neg_iff (S.tree R) e).mpr h))
      hc hd hag ((rejects_neg_iff (S.tree R) c).mpr ha) ((accepts_neg_iff (S.tree R) d).mpr hr')
  rcases vc with hca | hcr <;> rcases vd with hda | hdr
  · rw [(S.valB_true_iff R d).mpr hda, (S.valB_true_iff R c).mpr hca]
  · exact (no2 hca hdr).elim
  · exact (no1 hcr hda).elim
  · rw [(S.valB_false_iff (Or.inr hdr)).mpr hdr, (S.valB_false_iff (Or.inr hcr)).mpr hcr]

end Data

end BPP
