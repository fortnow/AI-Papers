import CircuitsOverSets.Formula

/-!
# The formula `MUL_L` (Section 3)

Fix `k ≥ 3` and `L = 2^k`.  `fMUL k` is the formula `MUL_L` of the draft.  `mem_fMUL` is
Proposition 5 at the level of formulas: the value of `fMUL k` is the set of numbers
`(2^(La)+1)(2^(Lb)+1)(2^(L·ab)+1)` with `a`, `b` prime, `a ≡ 5`, `b ≡ 7 (mod 16)`.
-/

namespace Circ

open Formula

/-- Primes in the residue class `τ` modulo `M`. -/
def PrimeClass (τ M : ℕ) : Set ℕ := {p | p.Prime ∧ p % M = τ}

/-- `E_τ = EP_L ∩ (P_{Lτ} + 1)`, with `P` taken modulo `16L`. -/
def fEPc (τ L : ℕ) : Formula := .inter (fEPL L) (.add (fP (L * τ) (16 * L)) (.const 1))

theorem mem_fEPc {n τ L : ℕ} (hL : 2 ≤ L) (hτ : τ < 16) (hτ3 : 3 ≤ τ) :
    n ∈ eval (fEPc τ L) ↔ ∃ p ∈ PrimeClass τ 16, n = d (L * p) := by
  have hL1 : 1 ≤ L := by omega
  simp only [fEPc, mem_inter, mem_fEPL hL, mem_add,
    mem_fP (by omega : 2 ≤ 16 * L) (by nlinarith : L * τ < 16 * L), mem_const, PrimeClass,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨p, hp, -, rfl⟩, x, ⟨q, rfl⟩, y, rfl, h⟩
    have hpe : 16 * L * q + L * τ = L * p := d_injective (by unfold d; exact h)
    have hpe' : 16 * q + τ = p := Nat.eq_of_mul_eq_mul_left (by omega : 0 < L) (by
      rw [← hpe]; ring)
    refine ⟨p, ⟨hp, ?_⟩, rfl⟩
    rw [← hpe', Nat.mul_add_mod, Nat.mod_eq_of_lt hτ]
  · rintro ⟨p, ⟨hp, hmod⟩, rfl⟩
    have hp3 : 3 ≤ p := by
      have := Nat.mod_le p 16; omega
    refine ⟨⟨p, hp, hp.odd_of_ne_two (by omega), rfl⟩, 2 ^ (L * p), ⟨p / 16, ?_⟩, 1, rfl, rfl⟩
    congr 1
    have := Nat.div_add_mod p 16
    rw [hmod] at this
    calc L * p = L * (16 * (p / 16) + τ) := by rw [this]
      _ = 16 * L * (p / 16) + L * τ := by ring

section pairs

variable {L : ℕ} {E : Formula} {S : Set ℕ}

theorem mem_pairs_notQ (hL : 1 ≤ L) (hE : ∀ n, n ∈ eval E ↔ ∃ p ∈ S, n = d (L * p))
    (hS : ∀ p ∈ S, 1 ≤ p) {n : ℕ} : n ∈ eval (.inter (.mul E E) (.compl fQ)) ↔
      ∃ u ∈ S, ∃ u' ∈ S, u ≠ u' ∧ n = d (L * u) * d (L * u') := by
  simp only [mem_inter, mem_mul, mem_compl, hE]
  constructor
  · rintro ⟨⟨x, ⟨u, hu, rfl⟩, y, ⟨u', hu', rfl⟩, rfl⟩, hQ⟩
    refine ⟨u, hu, u', hu', ?_, rfl⟩
    intro h
    exact hQ ((dL_mul_dL_mem_fQ hL (hS u hu) (hS u' hu')).mpr h)
  · rintro ⟨u, hu, u', hu', hne, rfl⟩
    refine ⟨⟨d (L * u), ⟨u, hu, rfl⟩, d (L * u'), ⟨u', hu', rfl⟩, rfl⟩, ?_⟩
    intro h
    exact hne ((dL_mul_dL_mem_fQ hL (hS u hu) (hS u' hu')).mp h)

theorem mem_pairs_Q (hL : 1 ≤ L) (hE : ∀ n, n ∈ eval E ↔ ∃ p ∈ S, n = d (L * p))
    (hS : ∀ p ∈ S, 1 ≤ p) {n : ℕ} :
    n ∈ eval (.inter (.mul E E) fQ) ↔ ∃ u ∈ S, n = d (L * u) ^ 2 := by
  simp only [mem_inter, mem_mul, hE]
  constructor
  · rintro ⟨⟨x, ⟨u, hu, rfl⟩, y, ⟨u', hu', rfl⟩, rfl⟩, hQ⟩
    have := (dL_mul_dL_mem_fQ hL (hS u hu) (hS u' hu')).mp hQ
    subst this
    exact ⟨u, hu, by ring⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨d (L * u), ⟨u, hu, rfl⟩, d (L * u), ⟨u, hu, rfl⟩, by ring⟩,
      (by rw [pow_two]; exact (dL_mul_dL_mem_fQ hL (hS u hu) (hS u hu)).mpr rfl)⟩

end pairs

theorem multiple_iff {t n : ℕ} (hn : 0 < n) : (∃ s, 1 ≤ s ∧ t * s = n) ↔ t ∣ n := by
  constructor
  · rintro ⟨s, -, rfl⟩; exact dvd_mul_right _ _
  · rintro ⟨s, rfl⟩
    refine ⟨s, ?_, rfl⟩
    rcases Nat.eq_zero_or_pos s with rfl | h
    · simp at hn
    · exact h

/-- The formula `MUL_L` of Section 3, `L = 2^k`. -/
def fMUL (k : ℕ) : Formula :=
  let L := 2 ^ k
  .inter (.inter (.inter (.inter
    (.mul (.mul (fEPc 5 L) (fEPc 7 L)) (fOML L))
    (.compl (.mul (.inter (.mul (fEPc 5 L) (fEPc 5 L)) (.compl fQ)) (fGe 1))))
    (.compl (.mul (.inter (.mul (fEPc 7 L) (fEPc 7 L)) (.compl fQ)) (fGe 1))))
    (.mul (.inter (.mul (fEPc 5 L) (fEPc 5 L)) fQ) (fGe 1)))
    (.mul (.inter (.mul (fEPc 7 L) (fEPc 7 L)) fQ) (fGe 1))

/-- The classes `≡ 5` and `≡ 7 (mod 16)` are admissible for `L = 2^k`, `k ≥ 3`: their
primes are odd and, being `≢ 1 (mod 16)`, coprime to `2^L+1`. -/
theorem classes {k : ℕ} (hk : 3 ≤ k) : Classes (2 ^ k) (PrimeClass 5 16) (PrimeClass 7 16) where
  primeA := fun a ⟨ha, hmod⟩ => ⟨ha, by omega, coprime_fermat hk ha (by omega)⟩
  primeB := fun b ⟨hb, hmod⟩ => ⟨hb, by omega, coprime_fermat hk hb (by omega)⟩
  disj := fun a ⟨_, hmod⟩ ⟨_, hmod'⟩ => by omega

theorem mem_fMUL_spec {k n : ℕ} (hk : 1 ≤ k) :
    n ∈ eval (fMUL k) ↔ MulSpec (2 ^ k) (PrimeClass 5 16) (PrimeClass 7 16) n := by
  have hL : 2 ≤ 2 ^ k := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    simpa using this
  have hL1 : 1 ≤ 2 ^ k := by omega
  have hA := fun n => mem_fEPc (n := n) (τ := 5) hL (by omega) (by omega)
  have hB := fun n => mem_fEPc (n := n) (τ := 7) hL (by omega) (by omega)
  have hA1 : ∀ p ∈ PrimeClass 5 16, 1 ≤ p := fun p hp => hp.1.one_lt.le
  have hB1 : ∀ p ∈ PrimeClass 7 16, 1 ≤ p := fun p hp => hp.1.one_lt.le
  have hT : n ∈ eval (.mul (.mul (fEPc 5 (2 ^ k)) (fEPc 7 (2 ^ k))) (fOML (2 ^ k))) ↔
      ∃ a ∈ PrimeClass 5 16, ∃ b ∈ PrimeClass 7 16, ∃ c, OMexp c ∧
        n = d (2 ^ k * a) * d (2 ^ k * b) * d (2 ^ k * c) := by
    simp only [mem_mul, hA, hB, mem_fOML hL]
    constructor
    · rintro ⟨x, ⟨y, ⟨a, ha, rfl⟩, z, ⟨b, hb, rfl⟩, rfl⟩, w, ⟨c, hc, rfl⟩, rfl⟩
      exact ⟨a, ha, b, hb, c, hc, rfl⟩
    · rintro ⟨a, ha, b, hb, c, hc, rfl⟩
      exact ⟨_, ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩, _, ⟨c, hc, rfl⟩, rfl⟩
  have step : ∀ (F : Formula) (P : ℕ → Prop), (∀ t, t ∈ eval F ↔ P t) → 0 < n →
      (n ∈ eval (.mul F (fGe 1)) ↔ ∃ t, P t ∧ t ∣ n) := by
    intro F P hF hn
    simp only [mem_mul, mem_fGe, hF]
    constructor
    · rintro ⟨t, ht, s, hs, rfl⟩; exact ⟨t, ht, dvd_mul_right _ _⟩
    · rintro ⟨t, ht, hdv⟩
      obtain ⟨s, hs, rfl⟩ := (multiple_iff hn).mpr hdv
      exact ⟨t, ht, s, hs, rfl⟩
  have pos_of : (∃ a ∈ PrimeClass 5 16, ∃ b ∈ PrimeClass 7 16, ∃ c, OMexp c ∧
      n = d (2 ^ k * a) * d (2 ^ k * b) * d (2 ^ k * c)) → 0 < n := by
    rintro ⟨a, -, b, -, c, -, rfl⟩
    exact Nat.mul_pos (Nat.mul_pos (d_pos _) (d_pos _)) (d_pos _)
  unfold fMUL MulSpec
  simp only [mem_inter, mem_compl, hT]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    have hn := pos_of h1
    rw [step _ _ (fun t => mem_pairs_notQ hL1 hA hA1) hn] at h2
    rw [step _ _ (fun t => mem_pairs_notQ hL1 hB hB1) hn] at h3
    rw [step _ _ (fun t => mem_pairs_Q hL1 hA hA1) hn] at h4
    rw [step _ _ (fun t => mem_pairs_Q hL1 hB hB1) hn] at h5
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
    rw [step _ _ (fun t => mem_pairs_notQ hL1 hA hA1) hn,
      step _ _ (fun t => mem_pairs_notQ hL1 hB hB1) hn,
      step _ _ (fun t => mem_pairs_Q hL1 hA hA1) hn, step _ _ (fun t => mem_pairs_Q hL1 hB hB1) hn]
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
theorem mem_fMUL {k n : ℕ} (hk : 3 ≤ k) :
    n ∈ eval (fMUL k) ↔
      ∃ a b, a.Prime ∧ a % 16 = 5 ∧ b.Prime ∧ b % 16 = 7 ∧
        n = d (2 ^ k * a) * d (2 ^ k * b) * d (2 ^ k * (a * b)) := by
  rw [mem_fMUL_spec (by omega), gadget Nat.one_le_two_pow (classes hk)]
  constructor
  · rintro ⟨a, ⟨ha, ha'⟩, b, ⟨hb, hb'⟩, rfl⟩; exact ⟨a, b, ha, ha', hb, hb', rfl⟩
  · rintro ⟨a, b, ha, ha', hb, hb', rfl⟩; exact ⟨a, ⟨ha, ha'⟩, b, ⟨hb, hb'⟩, rfl⟩

end Circ
