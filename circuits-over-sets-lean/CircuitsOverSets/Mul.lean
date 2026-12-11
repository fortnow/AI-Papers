import CircuitsOverSets.Formula

/-!
# The formula `MUL` (Section 3)

`fMUL M` is the formula of the draft.  `mem_fMUL` is Proposition 5 at the level of formulas:
the value of `fMUL M` is the set of numbers `(2^a+1)(2^b+1)(2^(ab)+1)` with `a`, `b` prime,
`a ≡ 5`, `b ≡ 7 (mod M)`.
-/

namespace Circ

open Formula

/-- Primes in the residue class `τ` modulo `M`. -/
def PrimeClass (τ M : ℕ) : Set ℕ := {p | p.Prime ∧ p % M = τ}

/-- `E_τ = EP ∩ (P_τ + 1)` -/
def fEPc (τ M : ℕ) : Formula := .inter fEP (.add (fP τ M) (.const 1))

theorem mem_fEPc {n τ M : ℕ} (hM : 2 ≤ M) (hτ : τ < M) (hτ3 : 3 ≤ τ) :
    n ∈ eval (fEPc τ M) ↔ ∃ p ∈ PrimeClass τ M, n = d p := by
  simp only [fEPc, mem_inter, mem_fEP, mem_add, mem_fP hM hτ, mem_const, PrimeClass,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨p, hp, -, rfl⟩, x, ⟨q, rfl⟩, y, rfl, h⟩
    have hpe : M * q + τ = p := d_injective (by unfold d; exact h)
    refine ⟨p, ⟨hp, ?_⟩, rfl⟩
    rw [← hpe, Nat.mul_add_mod, Nat.mod_eq_of_lt hτ]
  · rintro ⟨p, ⟨hp, hmod⟩, rfl⟩
    have hp3 : 3 ≤ p := by
      have := Nat.mod_le p M; omega
    refine ⟨⟨p, hp, hp.odd_of_ne_two (by omega), rfl⟩, 2 ^ p, ⟨p / M, ?_⟩, 1, rfl, rfl⟩
    congr 1
    rw [← hmod, Nat.div_add_mod]

section pairs

variable {E : Formula} {S : Set ℕ}

theorem mem_pairs_notQ (hE : ∀ n, n ∈ eval E ↔ ∃ p ∈ S, n = d p) (hS : ∀ p ∈ S, 1 ≤ p)
    {n : ℕ} : n ∈ eval (.inter (.mul E E) (.compl fQ)) ↔
      ∃ u ∈ S, ∃ u' ∈ S, u ≠ u' ∧ n = d u * d u' := by
  simp only [mem_inter, mem_mul, mem_compl, hE]
  constructor
  · rintro ⟨⟨x, ⟨u, hu, rfl⟩, y, ⟨u', hu', rfl⟩, rfl⟩, hQ⟩
    refine ⟨u, hu, u', hu', ?_, rfl⟩
    intro h
    exact hQ ((d_mul_d_mem_fQ (hS u hu) (hS u' hu')).mpr h)
  · rintro ⟨u, hu, u', hu', hne, rfl⟩
    refine ⟨⟨d u, ⟨u, hu, rfl⟩, d u', ⟨u', hu', rfl⟩, rfl⟩, ?_⟩
    intro h
    exact hne ((d_mul_d_mem_fQ (hS u hu) (hS u' hu')).mp h)

theorem mem_pairs_Q (hE : ∀ n, n ∈ eval E ↔ ∃ p ∈ S, n = d p) (hS : ∀ p ∈ S, 1 ≤ p)
    {n : ℕ} : n ∈ eval (.inter (.mul E E) fQ) ↔ ∃ u ∈ S, n = d u ^ 2 := by
  simp only [mem_inter, mem_mul, hE]
  constructor
  · rintro ⟨⟨x, ⟨u, hu, rfl⟩, y, ⟨u', hu', rfl⟩, rfl⟩, hQ⟩
    have := (d_mul_d_mem_fQ (hS u hu) (hS u' hu')).mp hQ
    subst this
    exact ⟨u, hu, by ring⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨d u, ⟨u, hu, rfl⟩, d u, ⟨u, hu, rfl⟩, by ring⟩,
      (by rw [pow_two]; exact (d_mul_d_mem_fQ (hS u hu) (hS u hu)).mpr rfl)⟩

end pairs

theorem multiple_iff {t n : ℕ} (hn : 0 < n) : (∃ s, 1 ≤ s ∧ t * s = n) ↔ t ∣ n := by
  constructor
  · rintro ⟨s, -, rfl⟩; exact dvd_mul_right _ _
  · rintro ⟨s, rfl⟩
    refine ⟨s, ?_, rfl⟩
    rcases Nat.eq_zero_or_pos s with rfl | h
    · simp at hn
    · exact h

/-- The formula `MUL` of Section 3. -/
def fMUL (M : ℕ) : Formula :=
  .inter (.inter (.inter (.inter
    (.mul (.mul (fEPc 5 M) (fEPc 7 M)) fOM)
    (.compl (.mul (.inter (.mul (fEPc 5 M) (fEPc 5 M)) (.compl fQ)) (fGe 1))))
    (.compl (.mul (.inter (.mul (fEPc 7 M) (fEPc 7 M)) (.compl fQ)) (fGe 1))))
    (.mul (.inter (.mul (fEPc 5 M) (fEPc 5 M)) fQ) (fGe 1)))
    (.mul (.inter (.mul (fEPc 7 M) (fEPc 7 M)) fQ) (fGe 1))

theorem classes (M : ℕ) : Classes (PrimeClass 5 M) (PrimeClass 7 M) where
  primeA := fun a ⟨ha, hmod⟩ => ⟨ha, by have := Nat.mod_le a M; omega⟩
  primeB := fun b ⟨hb, hmod⟩ => ⟨hb, by have := Nat.mod_le b M; omega⟩
  disj := fun a ⟨_, hmod⟩ ⟨_, hmod'⟩ => by omega

theorem mem_fMUL_spec {M n : ℕ} (hM : 8 ≤ M) :
    n ∈ eval (fMUL M) ↔ MulSpec (PrimeClass 5 M) (PrimeClass 7 M) n := by
  have hA := fun n => mem_fEPc (n := n) (τ := 5) (M := M) (by omega) (by omega) (by omega)
  have hB := fun n => mem_fEPc (n := n) (τ := 7) (M := M) (by omega) (by omega) (by omega)
  have hA1 : ∀ p ∈ PrimeClass 5 M, 1 ≤ p := fun p hp => hp.1.one_lt.le
  have hB1 : ∀ p ∈ PrimeClass 7 M, 1 ≤ p := fun p hp => hp.1.one_lt.le
  have hT : n ∈ eval (.mul (.mul (fEPc 5 M) (fEPc 7 M)) fOM) ↔
      ∃ a ∈ PrimeClass 5 M, ∃ b ∈ PrimeClass 7 M, ∃ c, OMexp c ∧ n = d a * d b * d c := by
    simp only [mem_mul, hA, hB, mem_fOM]
    constructor
    · rintro ⟨x, ⟨y, ⟨a, ha, rfl⟩, z, ⟨b, hb, rfl⟩, rfl⟩, w, ⟨c, hc, rfl⟩, rfl⟩
      exact ⟨a, ha, b, hb, c, hc, rfl⟩
    · rintro ⟨a, ha, b, hb, c, hc, rfl⟩
      exact ⟨d a * d b, ⟨d a, ⟨a, ha, rfl⟩, d b, ⟨b, hb, rfl⟩, rfl⟩, d c, ⟨c, hc, rfl⟩, rfl⟩
  have step : ∀ (F : Formula) (P : ℕ → Prop), (∀ t, t ∈ eval F ↔ P t) → 0 < n →
      (n ∈ eval (.mul F (fGe 1)) ↔ ∃ t, P t ∧ t ∣ n) := by
    intro F P hF hn
    simp only [mem_mul, mem_fGe, hF]
    constructor
    · rintro ⟨t, ht, s, hs, rfl⟩; exact ⟨t, ht, dvd_mul_right _ _⟩
    · rintro ⟨t, ht, hdv⟩
      obtain ⟨s, hs, rfl⟩ := (multiple_iff hn).mpr hdv
      exact ⟨t, ht, s, hs, rfl⟩
  have pos_of : (∃ a ∈ PrimeClass 5 M, ∃ b ∈ PrimeClass 7 M, ∃ c, OMexp c ∧
      n = d a * d b * d c) → 0 < n := by
    rintro ⟨a, -, b, -, c, -, rfl⟩
    exact Nat.mul_pos (Nat.mul_pos (d_pos a) (d_pos b)) (d_pos c)
  unfold fMUL MulSpec
  simp only [mem_inter, mem_compl, hT]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    have hn := pos_of h1
    rw [step _ _ (fun t => mem_pairs_notQ hA hA1) hn] at h2
    rw [step _ _ (fun t => mem_pairs_notQ hB hB1) hn] at h3
    rw [step _ _ (fun t => mem_pairs_Q hA hA1) hn] at h4
    rw [step _ _ (fun t => mem_pairs_Q hB hB1) hn] at h5
    refine ⟨h1, ?_, ?_, ?_, ?_⟩
    · rintro ⟨u, hu, u', hu', hne, hdv⟩
      exact h2 ⟨_, ⟨u, hu, u', hu', hne, rfl⟩, hdv⟩
    · rintro ⟨u, hu, u', hu', hne, hdv⟩
      exact h3 ⟨_, ⟨u, hu, u', hu', hne, rfl⟩, hdv⟩
    · obtain ⟨t, ⟨u, hu, rfl⟩, hdv⟩ := h4
      exact ⟨u, hu, hdv⟩
    · obtain ⟨t, ⟨u, hu, rfl⟩, hdv⟩ := h5
      exact ⟨u, hu, hdv⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hn := pos_of h1
    rw [step _ _ (fun t => mem_pairs_notQ hA hA1) hn, step _ _ (fun t => mem_pairs_notQ hB hB1) hn,
      step _ _ (fun t => mem_pairs_Q hA hA1) hn, step _ _ (fun t => mem_pairs_Q hB hB1) hn]
    refine ⟨⟨⟨⟨h1, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rintro ⟨t, ⟨u, hu, u', hu', hne, rfl⟩, hdv⟩
      exact h2 ⟨u, hu, u', hu', hne, hdv⟩
    · rintro ⟨t, ⟨u, hu, u', hu', hne, rfl⟩, hdv⟩
      exact h3 ⟨u, hu, u', hu', hne, hdv⟩
    · obtain ⟨u, hu, hdv⟩ := h4
      exact ⟨_, ⟨u, hu, rfl⟩, hdv⟩
    · obtain ⟨u, hu, hdv⟩ := h5
      exact ⟨_, ⟨u, hu, rfl⟩, hdv⟩

/-- **Proposition 5 for formulas.** -/
theorem mem_fMUL {M n : ℕ} (hM : 8 ≤ M) :
    n ∈ eval (fMUL M) ↔
      ∃ a b, a.Prime ∧ a % M = 5 ∧ b.Prime ∧ b % M = 7 ∧ n = d a * d b * d (a * b) := by
  rw [mem_fMUL_spec hM, gadget (classes M)]
  constructor
  · rintro ⟨a, ⟨ha, ha'⟩, b, ⟨hb, hb'⟩, rfl⟩; exact ⟨a, b, ha, ha', hb, hb', rfl⟩
  · rintro ⟨a, b, ha, ha', hb, hb', rfl⟩; exact ⟨a, ⟨ha, ha'⟩, b, ⟨hb, hb'⟩, rfl⟩

end Circ
