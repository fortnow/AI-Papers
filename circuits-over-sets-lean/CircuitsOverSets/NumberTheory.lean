import Mathlib

/-!
# Arithmetic of the numbers `2 ^ e + 1`

Section 2 (Fact 3) and the arithmetic core of Section 3 (Proposition 5) of the draft
"The membership problem for circuits over sets of natural numbers is undecidable".
Nothing in this file mentions circuits.
-/

namespace Circ

/-- `d e = 2 ^ e + 1`. -/
def d (e : ℕ) : ℕ := 2 ^ e + 1

theorem d_pos (e : ℕ) : 0 < d e := by unfold d; positivity

theorem d_odd (e : ℕ) (he : 1 ≤ e) : ¬ 2 ∣ d e := by
  unfold d
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  rw [pow_succ]; omega

/-- Fact 3(a): `2^x+1 ∣ 2^y+1` iff `y` is an odd multiple of `x`. -/
theorem d_dvd_d_iff {x y : ℕ} (hx : 1 ≤ x) : d x ∣ d y ↔ x ∣ y ∧ Odd (y / x) := by
  obtain ⟨q, r, hy, hrx⟩ : ∃ q r, y = x * q + r ∧ r < x :=
    ⟨y / x, y % x, (Nat.div_add_mod y x).symm, Nat.mod_lt _ (by omega)⟩
  have hq : y / x = q := by
    subst hy
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrx, add_zero]
  have hr : y % x = r := by
    subst hy
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrx]
  have hdv : x ∣ y ↔ r = 0 := by rw [Nat.dvd_iff_mod_eq_zero, hr]
  rw [hq, hdv]
  have hD : (2:ℤ)^x ≡ -1 [ZMOD ((2:ℤ)^x + 1)] := by
    rw [Int.modEq_iff_dvd]; exact ⟨-1, by ring⟩
  have h1 : (2:ℤ)^y + 1 ≡ (-1)^q * 2^r + 1 [ZMOD ((2:ℤ)^x + 1)] := by
    rw [hy, pow_add, pow_mul]
    exact ((hD.pow q).mul_right _).add_right _
  have key : d x ∣ d y ↔ ((2:ℤ)^x + 1) ∣ (-1)^q * 2^r + 1 := by
    rw [← Int.natCast_dvd_natCast]
    simp only [d]; push_cast
    exact h1.dvd_iff
  rw [key]
  have h2r : (2:ℤ)^r < 2^x := by exact_mod_cast Nat.pow_lt_pow_right (by norm_num) hrx
  have hpos : (0:ℤ) < 2^r := by positivity
  rcases Nat.even_or_odd q with he | ho
  · rw [he.neg_one_pow, one_mul]
    constructor
    · intro h
      have := Int.le_of_dvd (by linarith) h
      linarith
    · rintro ⟨_, ho⟩
      exact absurd he (Nat.not_even_iff_odd.mpr ho)
  · rw [ho.neg_one_pow]
    constructor
    · intro h
      refine ⟨?_, ho⟩
      by_contra hr0
      have h2 : (2:ℤ) ≤ 2^r := by
        have : (2:ℤ)^1 ≤ 2^r := pow_le_pow_right₀ (by norm_num) (by omega)
        simpa using this
      have h' : ((2:ℤ)^x + 1) ∣ 2^r - 1 := by
        have := (dvd_neg (a := (2:ℤ)^x + 1)).mpr h
        convert this using 1; ring
      have := Int.le_of_dvd (by linarith) h'
      linarith
    · rintro ⟨hr0, _⟩
      rw [hr0]; norm_num

theorem three_dvd_d {u : ℕ} (hu : Odd u) : 3 ∣ d u := by
  have := Odd.nat_add_dvd_pow_add_pow 2 1 hu
  simpa [d] using this

theorem not_nine_dvd_d {u : ℕ} (hu : u.Prime) (h5 : 5 ≤ u) : ¬ 9 ∣ d u := by
  have h2 : ¬ 2 ∣ u := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hu).mp h; omega
  have h3 : ¬ 3 ∣ u := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hu).mp h; omega
  have hmod : u % 6 = 1 ∨ u % 6 = 5 := by omega
  have key : d u ≡ 2 ^ (u % 6) + 1 [MOD 9] := by
    have h64 : 2 ^ 6 ≡ 1 [MOD 9] := by decide
    have := ((h64.pow (u / 6)).mul_right (2 ^ (u % 6))).add_right 1
    rw [one_pow, one_mul, ← pow_mul, ← pow_add, Nat.div_add_mod] at this
    exact this
  intro h9
  have h0 : d u ≡ 0 [MOD 9] := (Nat.modEq_zero_iff_dvd).mpr h9
  rcases hmod with h | h <;> rw [h] at key <;>
    exact absurd (key.symm.trans h0) (by decide)

/-- Fact 3(b): a prime `l ≠ 3` dividing `2^u+1` (`u` prime) has `ord_l(2) = 2u`; hence if it
divides `2^e+1` then `u ∣ e`. -/
theorem dvd_of_prime_dvd_d {u e l : ℕ} (hu : u.Prime) (hl : l.Prime) (hl3 : l ≠ 3)
    (hlu : l ∣ d u) (hle : l ∣ d e) : u ∣ e := by
  have : Fact l.Prime := ⟨hl⟩
  have cast : ∀ {t : ℕ}, l ∣ d t → (2 : ZMod l) ^ t = -1 := by
    intro t ht
    have h0 : ((d t : ℕ) : ZMod l) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr ht
    simp only [d] at h0; push_cast at h0
    linear_combination h0
  have h2u := cast hlu
  have h2e := cast hle
  have hl2 : l ≠ 2 := by
    rintro rfl
    exact d_odd u hu.one_lt.le hlu
  have hne : (1 : ZMod l) ≠ -1 := by
    intro h
    have h20 : ((2:ℕ) : ZMod l) = 0 := by push_cast; linear_combination h
    have := (ZMod.natCast_eq_zero_iff 2 l).mp h20
    exact hl2 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp this)
  have ho1 : orderOf (2 : ZMod l) ∣ 2 * u :=
    orderOf_dvd_of_pow_eq_one (by rw [mul_comm, pow_mul, h2u]; norm_num)
  have ho2 : ¬ orderOf (2 : ZMod l) ∣ u := fun h => by
    have := orderOf_dvd_iff_pow_eq_one.mp h
    rw [h2u] at this; exact hne this.symm
  have ho3 : orderOf (2 : ZMod l) ∣ 2 * e :=
    orderOf_dvd_of_pow_eq_one (by rw [mul_comm, pow_mul, h2e]; norm_num)
  set o := orderOf (2 : ZMod l) with hodef
  have hpo : (2 : ZMod l) ^ o = 1 := pow_orderOf_eq_one _
  rcases (Nat.dvd_prime hu).mp (Nat.gcd_dvd_right o u) with hg | hg
  · have ho : o ∣ 2 := Nat.Coprime.dvd_of_dvd_mul_right hg ho1
    rcases (Nat.dvd_prime Nat.prime_two).mp ho with h | h
    · exact absurd (by rw [h]; exact one_dvd u) ho2
    · exfalso
      rw [h] at hpo
      have h30 : ((3:ℕ) : ZMod l) = 0 := by push_cast; linear_combination hpo
      have := (ZMod.natCast_eq_zero_iff 3 l).mp h30
      exact hl3 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_three).mp this)
  · have hud : u ∣ o := Nat.gcd_eq_right_iff_dvd.mp hg
    obtain ⟨k, hk⟩ := hud
    rw [hk] at ho1 ho2 ho3
    have hk2 : k ∣ 2 := by
      have : u * k ∣ u * 2 := by rwa [mul_comm u 2]
      exact Nat.dvd_of_mul_dvd_mul_left hu.pos this
    rcases (Nat.dvd_prime Nat.prime_two).mp hk2 with h | h
    · rw [h] at ho2; exact absurd (by simp) ho2
    · rw [h] at ho3
      have : u * 2 ∣ e * 2 := by rwa [mul_comm e 2]
      exact Nat.dvd_of_mul_dvd_mul_right (by norm_num) this

end Circ
