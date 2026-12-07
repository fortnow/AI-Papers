/-
The conflict lemma at position `i` and the correctness of Force (section 5.2).
-/
import BPP.Closure

open Finset Classical

namespace BPP

namespace Data

variable {S : Sys} (D : Data S)

theorem conf_of_pass (hD : D.Std) {i : ℕ} (h1 : 1 ≤ i) (hr : i ≤ D.r)
    (hP : D.PassOK (i - 1)) (hA : D.LemA i) : D.Conf i := by
  intro R hpos g hg h hh hne
  subst hpos
  by_contra hno
  have hno' : ∀ w, w ∈ D.Hf g R → w ∈ D.Hf h R → g w = h w := by
    intro w hw1 hw2
    by_contra hw
    exact hno ⟨w, hw1, hw2, hw⟩
  have hρ := D.rho_pos (D.pos R)
  have hgpi := D.Mem_pi hg
  have hhpi := D.Mem_pi hh
  have hreq : D.PassReq (D.pos R - 1) (D.rho (D.pos R) / 4) h g (D.dom ∪ ↑(D.Hf g R)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj1 hj2
      have e1 := D.rho_lt hD.toWF hj1 (by omega : j < D.pos R) hr
      have e2 := D.rho_pos j
      linarith
    · intro ℓ hℓ
      have e1 := Data.Std.cb_le D hD h1 hr hℓ
      linarith
    · exact D.Mem_mono le_rfl (by linarith) hh
    · exact D.Mem_mono le_rfl (by linarith) hg
    · exact Set.subset_union_left
    · intro w hw hwd hproc hLC
      rcases hw with hw | hw
      · exact absurd hw hwd
      · have hsub := D.fact2 (Finset.mem_coe.mp hw) hproc hLC
        exact fun x hx => Or.inr (Finset.mem_coe.mpr (hsub (Finset.mem_coe.mp hx)))
  obtain ⟨hP1, -, -, hP2, hP3⟩ := hP _ _ _ _ hreq
  have hmem : D.pass (D.pos R - 1) h g (D.dom ∪ ↑(D.Hf g R))
      ∈ D.Mem (D.pos R - 1) (D.rho (D.pos R) / 3) :=
    D.Mem_mono le_rfl (by linarith) hP1
  have hv1 : S.valB R (D.pass (D.pos R - 1) h g (D.dom ∪ ↑(D.Hf g R))) = S.valB R g := by
    apply hA R rfl g hg _ hmem
    intro w hw
    exact hP2 w (Or.inr (Finset.mem_coe.mpr hw))
  have hv2 : S.valB R (D.pass (D.pos R - 1) h g (D.dom ∪ ↑(D.Hf g R))) = S.valB R h := by
    apply hA R rfl h hh _ hmem
    intro w hw
    by_contra hwne
    have hF : ∀ w', w' ∈ D.Hf h R → w' ∈ (D.dom ∪ ↑(D.Hf g R) : Set S.E) →
        h w' ≠ g w' → False := by
      intro w' hw1 hw2 hw3
      rcases hw2 with hw2 | hw2
      · exact hw3 ((hhpi w' hw2).trans (hgpi w' hw2).symm)
      · exact hw3 (hno' w' (Finset.mem_coe.mp hw2) hw1).symm
    rcases hP3 w hwne with ⟨hwF, hwd⟩ | ⟨hproc, hLC, w', hw'c, hw'F, hw'd⟩
    · exact hF w hw hwF hwd
    · exact hF w' (D.fact2 hw hproc hLC hw'c) hw'F hw'd
  exact hne (hv1.symm.trans hv2)

/-- Force can always return a certificate set. -/
theorem force_exists (hD : D.Std) {R : S.Row} (h1 : 1 ≤ D.pos R) (hC : D.Conf (D.pos R))
    (a : Col S.E) : ∃ Z, D.ForceSpec R a Z := by
  by_contra hno
  set hh := hb (D.pos R) (S.len R) with hhdef
  -- every small set leaves both values in its class
  have key : ∀ Z : Finset S.E, Z.card ≤ 2 * hh ^ 2 →
      ∃ g0 ∈ D.G (D.pos R) a Z, ∃ g1 ∈ D.G (D.pos R) a Z,
        S.valB R g0 = false ∧ S.valB R g1 = true := by
    intro Z hZ
    by_contra hne
    apply hno
    refine ⟨Z, hZ, fun g hg g' hg' => ?_⟩
    by_contra hv
    rcases Bool.eq_false_or_eq_true (S.valB R g) with e1 | e1 <;>
      rcases Bool.eq_false_or_eq_true (S.valB R g') with e2 | e2
    · exact hv (e1.trans e2.symm)
    · exact hne ⟨g', hg', g, hg, e2, e1⟩
    · exact hne ⟨g, hg, g', hg', e1, e2⟩
    · exact hv (e1.trans e2.symm)
  have hcard : ∀ (g : ℕ → Col S.E) (n : ℕ), n ≤ 2 * hh →
      ((range n).biUnion fun i => D.Hf (g i) R).card ≤ 2 * hh ^ 2 := by
    intro g n hn
    calc ((range n).biUnion fun i => D.Hf (g i) R).card
        ≤ ∑ i ∈ range n, (D.Hf (g i) R).card := card_biUnion_le
      _ ≤ ∑ i ∈ range n, hh := sum_le_sum fun i _ => D.card_Hf_le (g i) R
      _ = n * hh := by rw [sum_const, card_range, smul_eq_mul]
      _ ≤ 2 * hh * hh := Nat.mul_le_mul_right _ hn
      _ = 2 * hh ^ 2 := by ring
  -- the rounds
  have seq : ∀ n, n ≤ 2 * hh → ∃ g : ℕ → Col S.E, ∀ j, j < n →
      g j ∈ D.G (D.pos R) a ((range j).biUnion fun i => D.Hf (g i) R) := by
    intro n
    induction n with
    | zero => intro _; exact ⟨fun _ => a, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    | succ n ih =>
      intro hn
      obtain ⟨g, hg⟩ := ih (by omega)
      obtain ⟨g0, hg0, -⟩ := key _ (hcard g n (by omega))
      obtain ⟨g', hg'1, hg'2⟩ : ∃ g' : ℕ → Col S.E, (∀ j, j < n → g' j = g j) ∧ g' n = g0 :=
        ⟨fun j => if j < n then g j else g0, fun j hj => by simp [hj], by simp⟩
      refine ⟨g', fun j hj => ?_⟩
      have hU : ((range j).biUnion fun i => D.Hf (g' i) R)
          = (range j).biUnion fun i => D.Hf (g i) R := by
        apply biUnion_congr rfl
        intro i hi
        have hi' : i < n := by have := mem_range.mp hi; omega
        rw [hg'1 i hi']
      rw [hU]
      by_cases hjn : j < n
      · rw [hg'1 j hjn]; exact hg j hjn
      · have hj' : j = n := by omega
        rw [hj', hg'2]; exact hg0
  obtain ⟨g, hg⟩ := seq (2 * hh) le_rfl
  obtain ⟨g0, hg0, g1, hg1, hv0, hv1⟩ := key _ (hcard g (2 * hh) le_rfl)
  have hfin := force_rounds_le (D.Mem (D.pos R - 1) (D.rho (D.pos R) / 8)) (S.valB R)
    (fun g => D.Hf g R) hh (fun g _ => D.card_Hf_le g R)
    (fun g hg g' hg' hv => hC R rfl g hg g' hg' hv) a (fun j : Fin (2 * hh) => g j)
    (fun j => (hg j j.2).1)
    (fun i j hij w hw =>
      (hg j j.2).2 w (mem_biUnion.mpr ⟨i.1, mem_range.mpr (Fin.lt_def.mp hij), hw⟩))
    hg0.1 hg1.1 hv0 hv1
    (fun i w hw => hg0.2 w (mem_biUnion.mpr ⟨i.1, mem_range.mpr i.2, hw⟩))
    (fun i w hw => hg1.2 w (mem_biUnion.mpr ⟨i.1, mem_range.mpr i.2, hw⟩))
  omega

theorem forceZ_spec (hD : D.Std) {R : S.Row} (h1 : 1 ≤ D.pos R) (hC : D.Conf (D.pos R))
    (a : Col S.E) : D.ForceSpec R a (D.forceZ R a) := by
  have hex := D.force_exists hD h1 hC a
  unfold forceZ
  rw [dif_pos hex]
  exact Classical.choose_spec hex

theorem card_forceZ_le (R : S.Row) (a : Col S.E) :
    (D.forceZ R a).card ≤ 2 * (hb (D.pos R) (S.len R)) ^ 2 := by
  unfold forceZ
  by_cases hex : ∃ Z, D.ForceSpec R a Z
  · rw [dif_pos hex]
    exact (Classical.choose_spec hex).1
  · rw [dif_neg hex]
    simp

/-- Any lower member that agrees with the state on the certificate set gives the row the value
returned by Force. -/
theorem forceB_eq (hD : D.Std) {R : S.Row} (h1 : 1 ≤ D.pos R) (hC : D.Conf (D.pos R))
    {a e : Col S.E} (he : e ∈ D.G (D.pos R) a (D.forceZ R a)) :
    S.valB R e = D.forceB R a := by
  have hex : ∃ g, g ∈ D.G (D.pos R) a (D.forceZ R a) := ⟨e, he⟩
  unfold forceB
  rw [dif_pos hex]
  exact (D.forceZ_spec hD h1 hC a).2 e he _ (Classical.choose_spec hex)

end Data

end BPP
