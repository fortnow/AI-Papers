import CircuitsOverSets.NumberTheory

/-!
# The multiplication gadget, arithmetic form (Proposition 5 of the draft)

Fix `L ≥ 1` and write `D(e) = 2^(L·e)+1`.  `MulSpec L A B w` is the conjunction of the five
conditions that the formula `MUL_L` imposes on a number `w`.  The theorem `gadget` says that
these hold exactly for `w = D(a)·D(b)·D(ab)` with `a ∈ A`, `b ∈ B`, provided the primes in
`A ∪ B` are odd and coprime to the common factor `q = 2^L+1`.  (For `L = 1`, `q = 3`.)
-/

namespace Circ

section

variable {L : ℕ}

/-- A prime of `2^(Lu)+1` that does not divide `q = 2^L+1`. -/
theorem exists_prime_dvd_dL (hL : 1 ≤ L) {u : ℕ} (hu : u.Prime) (hu2 : u ≠ 2)
    (hcop : Nat.Coprime u (d L)) : ∃ l, l.Prime ∧ ¬ l ∣ d L ∧ l ∣ d (L * u) := by
  have hodd : Odd u := hu.odd_of_ne_two hu2
  obtain ⟨n, hn⟩ := q_dvd hL hodd
  have hnc := quot_coprime hodd hcop hn
  have hn1 : n ≠ 1 := by
    rintro rfl
    have h1 : L * u = L * 1 := d_injective (by rw [hn, mul_one, mul_one])
    have := hu.two_le
    have := Nat.eq_of_mul_eq_mul_left (by omega) h1
    omega
  obtain ⟨l, hl, hln⟩ := Nat.exists_prime_and_dvd hn1
  refine ⟨l, hl, fun hlq => ?_, ?_⟩
  · have := Nat.dvd_gcd hln hlq
    rw [hnc.gcd_eq_one] at this
    exact hl.one_lt.ne' (Nat.dvd_one.mp this)
  · rw [hn]; exact Dvd.dvd.mul_left hln _

theorem prime_exp_dvd_of_dL_dvd (hL : 1 ≤ L) {u a b c : ℕ} (hu : u.Prime) (hu2 : u ≠ 2)
    (hcop : Nat.Coprime u (d L)) (h : d (L * u) ∣ d (L * a) * d (L * b) * d (L * c)) :
    u ∣ a ∨ u ∣ b ∨ u ∣ c := by
  obtain ⟨l, hl, hlq, hlu⟩ := exists_prime_dvd_dL hL hu hu2 hcop
  rcases (hl.dvd_mul).mp (hlu.trans h) with h1 | h1
  · rcases (hl.dvd_mul).mp h1 with h2 | h2
    · exact Or.inl (dvd_of_prime_dvd_dL hL hu hu2 hl hlq hlu h2)
    · exact Or.inr (Or.inl (dvd_of_prime_dvd_dL hL hu hu2 hl hlq hlu h2))
  · exact Or.inr (Or.inr (dvd_of_prime_dvd_dL hL hu hu2 hl hlq hlu h1))

/-- The step that handles the shared factor `q`: a square divisor coming from the wrong prime
`u ≠ a` forces `2^(Lu)+1` to divide the rest. -/
theorem dL_dvd_of_sq_dvd (hL : 1 ≤ L) {u a R : ℕ} (hu : u.Prime) (hu2 : u ≠ 2)
    (hcop : Nat.Coprime u (d L)) (ha : a.Prime) (hua : u ≠ a) (hqR : d L ∣ R)
    (h : d (L * u) ^ 2 ∣ d (L * a) * R) : d (L * u) ∣ R := by
  have hodd : Odd u := hu.odd_of_ne_two hu2
  obtain ⟨n, hn⟩ := q_dvd hL hodd
  have hnq := quot_coprime hodd hcop hn
  have hcop' : Nat.Coprime n (d (L * a)) := by
    apply Nat.coprime_of_dvd
    intro k hk hkn hka
    have hkq : ¬ k ∣ d L := fun hkq => by
      have := Nat.dvd_gcd hkn hkq
      rw [hnq.gcd_eq_one] at this
      exact hk.one_lt.ne' (Nat.dvd_one.mp this)
    have hku : k ∣ d (L * u) := by rw [hn]; exact Dvd.dvd.mul_left hkn _
    exact hua ((Nat.prime_dvd_prime_iff_eq hu ha).mp
      (dvd_of_prime_dvd_dL hL hu hu2 hk hkq hku hka))
  have hnR : n ∣ R := by
    have : n ∣ d (L * a) * R := by
      refine Dvd.dvd.trans ?_ h
      rw [hn]; exact ⟨d L * (d L * n), by ring⟩
    exact hcop'.dvd_of_dvd_mul_left this
  rw [hn]
  exact hnq.symm.mul_dvd_of_dvd_of_dvd hqR hnR

theorem exp_dvd_of_dL_dvd_mul (hL : 1 ≤ L) {a b c : ℕ} (ha : a.Prime) (ha2 : a ≠ 2)
    (hcop : Nat.Coprime a (d L)) (hb : b.Prime) (hab : a ≠ b)
    (h : d (L * a) ∣ d (L * b) * d (L * c)) : a ∣ c := by
  obtain ⟨l, hl, hlq, hla⟩ := exists_prime_dvd_dL hL ha ha2 hcop
  rcases (hl.dvd_mul).mp (hla.trans h) with h1 | h1
  · exact absurd ((Nat.prime_dvd_prime_iff_eq ha hb).mp
      (dvd_of_prime_dvd_dL hL ha ha2 hl hlq hla h1)) hab
  · exact dvd_of_prime_dvd_dL hL ha ha2 hl hlq hla h1

end

/-- Exponents `c` with `2^(Lc)+1 ∈ OM_L`. -/
def OMexp (c : ℕ) : Prop := Odd c ∧ 3 ≤ c ∧ ∀ t, t ∣ c → 1 < t → t < c → t.Prime

/-- Two disjoint classes of odd primes coprime to `2^L+1`. -/
structure Classes (L : ℕ) (A B : Set ℕ) : Prop where
  primeA : ∀ a ∈ A, a.Prime ∧ a ≠ 2 ∧ Nat.Coprime a (d L)
  primeB : ∀ b ∈ B, b.Prime ∧ b ≠ 2 ∧ Nat.Coprime b (d L)
  disj : ∀ a ∈ A, a ∉ B

/-- The five conditions imposed by the formula `MUL_L`. -/
def MulSpec (L : ℕ) (A B : Set ℕ) (w : ℕ) : Prop :=
  (∃ a ∈ A, ∃ b ∈ B, ∃ c, OMexp c ∧ w = d (L * a) * d (L * b) * d (L * c)) ∧
  (¬ ∃ u ∈ A, ∃ u' ∈ A, u ≠ u' ∧ d (L * u) * d (L * u') ∣ w) ∧
  (¬ ∃ u ∈ B, ∃ u' ∈ B, u ≠ u' ∧ d (L * u) * d (L * u') ∣ w) ∧
  (∃ u ∈ A, d (L * u) ^ 2 ∣ w) ∧ (∃ u ∈ B, d (L * u) ^ 2 ∣ w)

/-- **Proposition 5.** -/
theorem gadget {L : ℕ} (hL : 1 ≤ L) {A B : Set ℕ} (hAB : Classes L A B) (w : ℕ) :
    MulSpec L A B w ↔ ∃ a ∈ A, ∃ b ∈ B, w = d (L * a) * d (L * b) * d (L * (a * b)) := by
  constructor
  · rintro ⟨⟨a, haA, b, hbB, c, hc, rfl⟩, hCA, hCB, ⟨u, huA, hu2⟩, ⟨v, hvB, hv2⟩⟩
    obtain ⟨ha, ha2, hac'⟩ := hAB.primeA a haA
    obtain ⟨hb, hb2, hbc'⟩ := hAB.primeB b hbB
    obtain ⟨hu, hu2', huc⟩ := hAB.primeA u huA
    obtain ⟨hv, hv2', hvc⟩ := hAB.primeB v hvB
    have hab : a ≠ b := fun h => hAB.disj a haA (h ▸ hbB)
    have hao : Odd a := ha.odd_of_ne_two ha2
    have hbo : Odd b := hb.odd_of_ne_two hb2
    obtain ⟨hco, hc3, hcdiv⟩ := hc
    have e : d (L * a) * d (L * b) * d (L * c) = d (L * b) * (d (L * a) * d (L * c)) := by ring
    have hua : u = a := by
      by_contra hne
      have h1 : d (L * u) ∣ d (L * b) * d (L * c) := by
        apply dL_dvd_of_sq_dvd hL hu hu2' huc ha hne ((q_dvd hL hbo).mul_right _)
        rwa [mul_assoc] at hu2
      apply hCA
      refine ⟨u, huA, a, haA, hne, ?_⟩
      rw [mul_comm (d (L * u)), mul_assoc]
      exact mul_dvd_mul_left _ h1
    rw [hua] at hu2
    have hac : a ∣ c := by
      apply exp_dvd_of_dL_dvd_mul hL ha ha2 hac' hb hab
      have : d (L * a) * d (L * a) ∣ d (L * a) * (d (L * b) * d (L * c)) := by
        rw [← pow_two, ← mul_assoc]; exact hu2
      exact Nat.dvd_of_mul_dvd_mul_left (d_pos _) this
    have hvb : v = b := by
      by_contra hne
      have h1 : d (L * v) ∣ d (L * a) * d (L * c) := by
        apply dL_dvd_of_sq_dvd hL hv hv2' hvc hb hne ((q_dvd hL hao).mul_right _)
        rwa [e] at hv2
      apply hCB
      refine ⟨v, hvB, b, hbB, hne, ?_⟩
      rw [e, mul_comm (d (L * v))]
      exact mul_dvd_mul_left _ h1
    rw [hvb] at hv2
    have hbc : b ∣ c := by
      apply exp_dvd_of_dL_dvd_mul hL hb hb2 hbc' ha (Ne.symm hab)
      have : d (L * b) * d (L * b) ∣ d (L * b) * (d (L * a) * d (L * c)) := by
        rw [← pow_two, ← e]; exact hv2
      exact Nat.dvd_of_mul_dvd_mul_left (d_pos _) this
    have habc : a * b ∣ c :=
      ((Nat.coprime_primes ha hb).mpr hab).mul_dvd_of_dvd_of_dvd hac hbc
    have hceq : c = a * b := by
      by_contra hne
      have hle : a * b ≤ c := Nat.le_of_dvd (by omega) habc
      have hlt : a * b < c := lt_of_le_of_ne hle (Ne.symm hne)
      have := ha.two_le
      have := hb.two_le
      have h1 : 1 < a * b := by nlinarith
      exact Nat.not_prime_mul (by omega) (by omega) (hcdiv _ habc h1 hlt)
    exact ⟨a, haA, b, hbB, by rw [hceq]⟩
  · rintro ⟨a, haA, b, hbB, rfl⟩
    obtain ⟨ha, ha2, _⟩ := hAB.primeA a haA
    obtain ⟨hb, hb2, _⟩ := hAB.primeB b hbB
    have hao : Odd a := ha.odd_of_ne_two ha2
    have hbo : Odd b := hb.odd_of_ne_two hb2
    have key : ∀ u, u.Prime → u ≠ 2 → Nat.Coprime u (d L) →
        d (L * u) ∣ d (L * a) * d (L * b) * d (L * (a * b)) → u = a ∨ u = b := by
      intro u hu hu2 huc h
      rcases prime_exp_dvd_of_dL_dvd hL hu hu2 huc h with h1 | h1 | h1
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hu ha).mp h1)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hu hb).mp h1)
      · rcases (hu.dvd_mul).mp h1 with h2 | h2
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hu ha).mp h2)
        · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hu hb).mp h2)
    have ha3 : 3 ≤ a := by have := ha.two_le; omega
    have hb3 : 3 ≤ b := by have := hb.two_le; omega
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
      obtain ⟨hu, hu2, huc⟩ := hAB.primeA u huA
      obtain ⟨hu', hu2', huc'⟩ := hAB.primeA u' hu'A
      have h1 := key u hu hu2 huc (Dvd.dvd.trans (dvd_mul_right _ _) h)
      have h2 := key u' hu' hu2' huc' (Dvd.dvd.trans (dvd_mul_left _ _) h)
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
      obtain ⟨hu, hu2, huc⟩ := hAB.primeB u huB
      obtain ⟨hu', hu2', huc'⟩ := hAB.primeB u' hu'B
      have h1 := key u hu hu2 huc (Dvd.dvd.trans (dvd_mul_right _ _) h)
      have h2 := key u' hu' hu2' huc' (Dvd.dvd.trans (dvd_mul_left _ _) h)
      have e1 : u = b := by
        rcases h1 with h | h
        · exact absurd (h ▸ huB) (hAB.disj a haA)
        · exact h
      have e2 : u' = b := by
        rcases h2 with h | h
        · exact absurd (h ▸ hu'B) (hAB.disj a haA)
        · exact h
      exact hne (e1.trans e2.symm)
    · have hdv : d (L * a) ∣ d (L * (a * b)) := (dL_dvd_iff hL ha.one_lt.le).mpr
        ⟨dvd_mul_right a b, by rw [Nat.mul_div_cancel_left _ ha.pos]; exact hbo⟩
      obtain ⟨m, hm⟩ := hdv
      exact ⟨d (L * b) * m, by rw [hm]; ring⟩
    · have hdv : d (L * b) ∣ d (L * (a * b)) := (dL_dvd_iff hL hb.one_lt.le).mpr
        ⟨dvd_mul_left b a, by rw [Nat.mul_div_cancel _ hb.pos]; exact hao⟩
      obtain ⟨m, hm⟩ := hdv
      exact ⟨d (L * a) * m, by rw [hm]; ring⟩

end Circ
