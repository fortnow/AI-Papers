import CircuitsOverSets.NumberTheory

/-!
# The multiplication gadget, arithmetic form (Proposition 5 of the draft)

`MulSpec A B w` is the conjunction of the five conditions that the formula `MUL` imposes on a
number `w`.  The theorem `gadget` says that these hold exactly for
`w = (2^a+1)(2^b+1)(2^(ab)+1)` with `a ∈ A`, `b ∈ B`.
-/

namespace Circ

theorem exists_prime_dvd_d {u : ℕ} (hu : u.Prime) (h5 : 5 ≤ u) :
    ∃ l, l.Prime ∧ l ≠ 3 ∧ l ∣ d u := by
  have hodd : Odd u := hu.odd_of_ne_two (by omega)
  obtain ⟨n, hn⟩ := three_dvd_d hodd
  have hbig : 33 ≤ d u := by
    have : 2 ^ 5 ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) h5
    unfold d; omega
  have hn1 : n ≠ 1 := by rintro rfl; omega
  obtain ⟨l, hl, hln⟩ := Nat.exists_prime_and_dvd hn1
  refine ⟨l, hl, ?_, ?_⟩
  · rintro rfl
    apply not_nine_dvd_d hu h5
    obtain ⟨m, rfl⟩ := hln
    exact ⟨m, by rw [hn]; ring⟩
  · rw [hn]; exact Dvd.dvd.mul_left hln 3

theorem prime_exp_dvd_of_d_dvd {u a b c : ℕ} (hu : u.Prime) (h5 : 5 ≤ u)
    (h : d u ∣ d a * d b * d c) : u ∣ a ∨ u ∣ b ∨ u ∣ c := by
  obtain ⟨l, hl, hl3, hlu⟩ := exists_prime_dvd_d hu h5
  rcases (hl.dvd_mul).mp (hlu.trans h) with h1 | h1
  · rcases (hl.dvd_mul).mp h1 with h2 | h2
    · exact Or.inl (dvd_of_prime_dvd_d hu hl hl3 hlu h2)
    · exact Or.inr (Or.inl (dvd_of_prime_dvd_d hu hl hl3 hlu h2))
  · exact Or.inr (Or.inr (dvd_of_prime_dvd_d hu hl hl3 hlu h1))

/-- The step that handles the shared factor 3: a square divisor coming from the wrong prime
`u ≠ a` forces `2^u+1` to divide the rest. -/
theorem d_dvd_of_sq_dvd {u a R : ℕ} (hu : u.Prime) (h5 : 5 ≤ u) (ha : a.Prime) (hua : u ≠ a)
    (h3R : 3 ∣ R) (h : d u ^ 2 ∣ d a * R) : d u ∣ R := by
  have hodd : Odd u := hu.odd_of_ne_two (by omega)
  obtain ⟨n, hn⟩ := three_dvd_d hodd
  have h3n : ¬ 3 ∣ n := by
    rintro ⟨m, rfl⟩
    exact not_nine_dvd_d hu h5 ⟨m, by rw [hn]; ring⟩
  have hcop : Nat.Coprime n (d a) := by
    apply Nat.coprime_of_dvd
    intro k hk hkn hka
    have hk3 : k ≠ 3 := by rintro rfl; exact h3n hkn
    have hku : k ∣ d u := by rw [hn]; exact Dvd.dvd.mul_left hkn 3
    exact hua ((Nat.prime_dvd_prime_iff_eq hu ha).mp (dvd_of_prime_dvd_d hu hk hk3 hku hka))
  have hnR : n ∣ R := by
    have : n ∣ d a * R := by
      refine Dvd.dvd.trans ?_ h
      rw [hn]; exact ⟨3 * (3 * n), by ring⟩
    exact hcop.dvd_of_dvd_mul_left this
  have h3cop : Nat.Coprime 3 n := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3n
  rw [hn]
  exact h3cop.mul_dvd_of_dvd_of_dvd h3R hnR

theorem exp_dvd_of_d_dvd_mul {a b c : ℕ} (ha : a.Prime) (h5 : 5 ≤ a) (hb : b.Prime)
    (hab : a ≠ b) (h : d a ∣ d b * d c) : a ∣ c := by
  obtain ⟨l, hl, hl3, hla⟩ := exists_prime_dvd_d ha h5
  rcases (hl.dvd_mul).mp (hla.trans h) with h1 | h1
  · exact absurd ((Nat.prime_dvd_prime_iff_eq ha hb).mp
      (dvd_of_prime_dvd_d ha hl hl3 hla h1)) hab
  · exact dvd_of_prime_dvd_d ha hl hl3 hla h1

/-- Exponents `c` with `2^c+1 ∈ OM`. -/
def OMexp (c : ℕ) : Prop := Odd c ∧ 3 ≤ c ∧ ∀ t, t ∣ c → 1 < t → t < c → t.Prime

/-- Two disjoint classes of primes, all at least 5. -/
structure Classes (A B : Set ℕ) : Prop where
  primeA : ∀ a ∈ A, a.Prime ∧ 5 ≤ a
  primeB : ∀ b ∈ B, b.Prime ∧ 5 ≤ b
  disj : ∀ a ∈ A, a ∉ B

/-- The five conditions imposed by the formula `MUL`. -/
def MulSpec (A B : Set ℕ) (w : ℕ) : Prop :=
  (∃ a ∈ A, ∃ b ∈ B, ∃ c, OMexp c ∧ w = d a * d b * d c) ∧
  (¬ ∃ u ∈ A, ∃ u' ∈ A, u ≠ u' ∧ d u * d u' ∣ w) ∧
  (¬ ∃ u ∈ B, ∃ u' ∈ B, u ≠ u' ∧ d u * d u' ∣ w) ∧
  (∃ u ∈ A, d u ^ 2 ∣ w) ∧ (∃ u ∈ B, d u ^ 2 ∣ w)

/-- **Proposition 5.** -/
theorem gadget {A B : Set ℕ} (hAB : Classes A B) (w : ℕ) :
    MulSpec A B w ↔ ∃ a ∈ A, ∃ b ∈ B, w = d a * d b * d (a * b) := by
  constructor
  · rintro ⟨⟨a, haA, b, hbB, c, hc, rfl⟩, hCA, hCB, ⟨u, huA, hu2⟩, ⟨v, hvB, hv2⟩⟩
    obtain ⟨ha, ha5⟩ := hAB.primeA a haA
    obtain ⟨hb, hb5⟩ := hAB.primeB b hbB
    obtain ⟨hu, hu5⟩ := hAB.primeA u huA
    obtain ⟨hv, hv5⟩ := hAB.primeB v hvB
    have hab : a ≠ b := fun h => hAB.disj a haA (h ▸ hbB)
    have hao : Odd a := ha.odd_of_ne_two (by omega)
    have hbo : Odd b := hb.odd_of_ne_two (by omega)
    obtain ⟨hco, hc3, hcdiv⟩ := hc
    have e : d a * d b * d c = d b * (d a * d c) := by ring
    have hua : u = a := by
      by_contra hne
      have h1 : d u ∣ d b * d c := by
        apply d_dvd_of_sq_dvd hu hu5 ha hne ((three_dvd_d hbo).mul_right _)
        rwa [mul_assoc] at hu2
      apply hCA
      refine ⟨u, huA, a, haA, hne, ?_⟩
      rw [mul_comm (d u), mul_assoc]
      exact mul_dvd_mul_left _ h1
    rw [hua] at hu2
    have hac : a ∣ c := by
      apply exp_dvd_of_d_dvd_mul ha ha5 hb hab
      have : d a * d a ∣ d a * (d b * d c) := by rw [← pow_two, ← mul_assoc]; exact hu2
      exact Nat.dvd_of_mul_dvd_mul_left (d_pos a) this
    have hvb : v = b := by
      by_contra hne
      have h1 : d v ∣ d a * d c := by
        apply d_dvd_of_sq_dvd hv hv5 hb hne ((three_dvd_d hao).mul_right _)
        rwa [e] at hv2
      apply hCB
      refine ⟨v, hvB, b, hbB, hne, ?_⟩
      rw [e, mul_comm (d v)]
      exact mul_dvd_mul_left _ h1
    rw [hvb] at hv2
    have hbc : b ∣ c := by
      apply exp_dvd_of_d_dvd_mul hb hb5 ha (Ne.symm hab)
      have : d b * d b ∣ d b * (d a * d c) := by rw [← pow_two, ← e]; exact hv2
      exact Nat.dvd_of_mul_dvd_mul_left (d_pos b) this
    have habc : a * b ∣ c :=
      ((Nat.coprime_primes ha hb).mpr hab).mul_dvd_of_dvd_of_dvd hac hbc
    have hceq : c = a * b := by
      by_contra hne
      have hle : a * b ≤ c := Nat.le_of_dvd (by omega) habc
      have hlt : a * b < c := lt_of_le_of_ne hle (Ne.symm hne)
      have h1 : 1 < a * b := by nlinarith
      exact Nat.not_prime_mul (by omega) (by omega) (hcdiv _ habc h1 hlt)
    exact ⟨a, haA, b, hbB, by rw [hceq]⟩
  · rintro ⟨a, haA, b, hbB, rfl⟩
    obtain ⟨ha, ha5⟩ := hAB.primeA a haA
    obtain ⟨hb, hb5⟩ := hAB.primeB b hbB
    have hao : Odd a := ha.odd_of_ne_two (by omega)
    have hbo : Odd b := hb.odd_of_ne_two (by omega)
    have key : ∀ u, u.Prime → 5 ≤ u → d u ∣ d a * d b * d (a * b) → u = a ∨ u = b := by
      intro u hu hu5 h
      rcases prime_exp_dvd_of_d_dvd hu hu5 h with h1 | h1 | h1
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hu ha).mp h1)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hu hb).mp h1)
      · rcases (hu.dvd_mul).mp h1 with h2 | h2
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hu ha).mp h2)
        · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hu hb).mp h2)
    refine ⟨⟨a, haA, b, hbB, a * b, ⟨hao.mul hbo, by nlinarith, ?_⟩, rfl⟩, ?_, ?_,
      ⟨a, haA, ?_⟩, ⟨b, hbB, ?_⟩⟩
    · intro t ht h1 hlt
      rcases (Nat.dvd_prime ha).mp (Nat.gcd_dvd_right t a) with hg | hg
      · have htb : t ∣ b := Nat.Coprime.dvd_of_dvd_mul_left hg ht
        rcases (Nat.dvd_prime hb).mp htb with h | h
        · omega
        · rw [h]; exact hb
      · obtain ⟨k, rfl⟩ := Nat.gcd_eq_right_iff_dvd.mp hg
        have hk : k ∣ b := Nat.dvd_of_mul_dvd_mul_left ha.pos ht
        rcases (Nat.dvd_prime hb).mp hk with h | h
        · rw [h, mul_one]; exact ha
        · rw [h] at hlt; omega
    · rintro ⟨u, huA, u', hu'A, hne, h⟩
      have h1 := key u (hAB.primeA u huA).1 (hAB.primeA u huA).2
        (Dvd.dvd.trans (dvd_mul_right _ _) h)
      have h2 := key u' (hAB.primeA u' hu'A).1 (hAB.primeA u' hu'A).2
        (Dvd.dvd.trans (dvd_mul_left _ _) h)
      have e1 : u = a := by
        rcases h1 with h | h
        · exact h
        · exact absurd hbB (h ▸ hAB.disj u huA)
      have e2 : u' = a := by
        rcases h2 with h | h
        · exact h
        · exact absurd hbB (h ▸ hAB.disj u' hu'A)
      exact hne (e1.trans e2.symm)
    · rintro ⟨u, huB, u', hu'B, hne, h⟩
      have h1 := key u (hAB.primeB u huB).1 (hAB.primeB u huB).2
        (Dvd.dvd.trans (dvd_mul_right _ _) h)
      have h2 := key u' (hAB.primeB u' hu'B).1 (hAB.primeB u' hu'B).2
        (Dvd.dvd.trans (dvd_mul_left _ _) h)
      have e1 : u = b := by
        rcases h1 with h | h
        · exact absurd (h ▸ huB) (hAB.disj a haA)
        · exact h
      have e2 : u' = b := by
        rcases h2 with h | h
        · exact absurd (h ▸ hu'B) (hAB.disj a haA)
        · exact h
      exact hne (e1.trans e2.symm)
    · have hdv : d a ∣ d (a * b) := (d_dvd_d_iff ha.one_lt.le).mpr
        ⟨dvd_mul_right a b, by rw [Nat.mul_div_cancel_left _ ha.pos]; exact hbo⟩
      obtain ⟨m, hm⟩ := hdv
      exact ⟨d b * m, by rw [hm]; ring⟩
    · have hdv : d b ∣ d (a * b) := (d_dvd_d_iff hb.one_lt.le).mpr
        ⟨dvd_mul_left b a, by rw [Nat.mul_div_cancel _ hb.pos]; exact hao⟩
      obtain ⟨m, hm⟩ := hdv
      exact ⟨d a * m, by rw [hm]; ring⟩

end Circ
