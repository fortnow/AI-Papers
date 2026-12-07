/-
The induction on levels: Lemma P at level `i - 1` gives Lemma A and the conflict lemma at
position `i`, which give Lemma P at level `i`.
-/
import BPP.LemmaAt
import BPP.Pass

open Finset Classical

namespace BPP

namespace Data

variable {S : Sys} (D : Data S)

theorem all_levels (hD : D.Std) :
    (∀ i, 1 ≤ i → i ≤ D.r → D.LemA i ∧ D.Conf i) ∧ ∀ t, t ≤ D.r → D.PassOK t := by
  have key : ∀ t, t ≤ D.r →
      (∀ i, 1 ≤ i → i ≤ t → D.LemA i ∧ D.Conf i) ∧ D.PassOK t := by
    intro t
    induction t with
    | zero =>
      intro h0
      have h : ∀ i, 1 ≤ i → i ≤ 0 → D.LemA i ∧ D.Conf i := fun i h1 h2 => by omega
      exact ⟨h, D.passOK_of hD h0 h⟩
    | succ t ih =>
      intro ht
      obtain ⟨hAC, hP⟩ := ih (by omega)
      have hP' : D.PassOK (t + 1 - 1) := by simpa using hP
      have hA : D.LemA (t + 1) := D.lemA_of_pass hD (by omega) ht hP'
      have hC : D.Conf (t + 1) := D.conf_of_pass hD (by omega) ht hP' hA
      have h : ∀ i, 1 ≤ i → i ≤ t + 1 → D.LemA i ∧ D.Conf i := by
        intro i h1 h2
        rcases Nat.lt_or_ge i (t + 1) with hlt | hge
        · exact hAC i h1 (by omega)
        · have : i = t + 1 := by omega
          subst this
          exact ⟨hA, hC⟩
      exact ⟨h, D.passOK_of hD ht h⟩
  exact ⟨fun i h1 hr => (key D.r le_rfl).1 i h1 hr, fun t ht => (key t ht).2⟩

end Data

end BPP
