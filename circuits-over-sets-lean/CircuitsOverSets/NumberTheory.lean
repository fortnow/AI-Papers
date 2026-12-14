import Mathlib

/-!
# Arithmetic of the numbers `2 ^ e + 1`

Section 2 (Fact 3) and the arithmetic core of Section 3 (Proposition 5) of the draft
"The membership problem for circuits over sets of natural numbers is undecidable".
Nothing in this file mentions circuits.  The gadget works with the numbers `2^(L·e)+1`; the
second half of the file proves the facts about them that the gadget needs, with the common
factor `q = 2^L+1` in place of the factor `3` of the case `L = 1`.
-/

namespace Circ

/-- `d e = 2 ^ e + 1`. -/
def d (e : ℕ) : ℕ := 2 ^ e + 1

theorem d_pos (e : ℕ) : 0 < d e := by unfold d; positivity

theorem d_strictMono : StrictMono d := by
  intro a b h
  unfold d
  have := Nat.pow_lt_pow_right (show 1 < 2 by norm_num) h
  omega

theorem d_injective : Function.Injective d := d_strictMono.injective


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

/-! ## The numbers `2^(L·e)+1` -/

/-- Fact 3 for exponents scaled by `L`. -/
theorem dL_dvd_iff {L x y : ℕ} (hL : 1 ≤ L) (hx : 1 ≤ x) :
    d (L * x) ∣ d (L * y) ↔ x ∣ y ∧ Odd (y / x) := by
  rw [d_dvd_d_iff (by nlinarith), Nat.mul_dvd_mul_iff_left (by omega),
    Nat.mul_div_mul_left _ _ (by omega)]

/-- The common factor: `2^L+1` divides `2^(L·u)+1` for odd `u`. -/
theorem q_dvd {L u : ℕ} (hL : 1 ≤ L) (hu : Odd u) : d L ∣ d (L * u) := by
  have := (dL_dvd_iff (y := u) hL (le_refl 1)).mpr ⟨one_dvd u, by simpa using hu⟩
  simpa using this

/-- `(2^(L·u)+1)/(2^L+1) ≡ u (mod 2^L+1)` for odd `u`. -/
theorem quot_modEq {L u n : ℕ} (hu : Odd u) (hn : d (L * u) = d L * n) : n ≡ u [MOD d L] := by
  set β : ℤ := 2 ^ L with hβ
  have hgeom : (∑ i ∈ Finset.range u, (-β) ^ i) * (β + 1) = β ^ u + 1 := by
    have h := geom_sum_mul (-β) u
    rw [hu.neg_pow] at h
    linear_combination (-1 : ℤ) * h
  have hq : (β + 1) ≠ 0 := by positivity
  have hnZ : (n : ℤ) = ∑ i ∈ Finset.range u, (-β) ^ i := by
    have h1 : (β + 1) * n = β ^ u + 1 := by
      have := congrArg (fun t : ℕ => (t : ℤ)) hn
      simp only [d] at this
      push_cast at this
      rw [hβ, ← pow_mul]
      linarith
    apply mul_right_cancel₀ hq
    rw [mul_comm, h1, ← hgeom]
  rw [← ZMod.natCast_eq_natCast_iff]
  have hz : (2 : ZMod (d L)) ^ L + 1 = 0 := by
    have := ZMod.natCast_self (d L)
    simp only [d] at this
    exact_mod_cast this
  have : ((n : ℤ) : ZMod (d L)) = (u : ZMod (d L)) := by
    rw [hnZ]
    push_cast
    have hb : -(2 : ZMod (d L)) ^ L = 1 := by linear_combination -hz
    rw [hβ]
    push_cast
    simp [hb]
  exact_mod_cast this

/-- If `gcd(u, 2^L+1) = 1` then the quotient is coprime to `2^L+1`. -/
theorem quot_coprime {L u n : ℕ} (hu : Odd u) (hcop : Nat.Coprime u (d L))
    (hn : d (L * u) = d L * n) : Nat.Coprime n (d L) := by
  unfold Nat.Coprime
  rw [(quot_modEq hu hn).gcd_eq]
  exact hcop

/-- Fact 3(b) for base `2^L`: a prime `l ∤ 2^L+1` dividing `2^(Lu)+1` (`u` prime) has
`ord_l(2^L) = 2u`; hence if it divides `2^(Le)+1` then `u ∣ e`. -/
theorem dvd_of_prime_dvd_dL {L u e l : ℕ} (hL : 1 ≤ L) (hu : u.Prime) (hu2 : u ≠ 2) (hl : l.Prime)
    (hlq : ¬ l ∣ d L) (hlu : l ∣ d (L * u)) (hle : l ∣ d (L * e)) : u ∣ e := by
  have : Fact l.Prime := ⟨hl⟩
  set β : ZMod l := 2 ^ L with hβ
  have cast : ∀ {t : ℕ}, l ∣ d (L * t) → β ^ t = -1 := by
    intro t ht
    have h0 : ((d (L * t) : ℕ) : ZMod l) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr ht
    simp only [d] at h0; push_cast at h0
    rw [hβ, ← pow_mul]
    linear_combination h0
  have h2u := cast hlu
  have h2e := cast hle
  have hl2 : l ≠ 2 := by
    rintro rfl
    exact d_odd _ (Nat.mul_pos (by omega) hu.pos) hlu
  have hne : (1 : ZMod l) ≠ -1 := by
    intro h
    have h20 : ((2:ℕ) : ZMod l) = 0 := by push_cast; linear_combination h
    have := (ZMod.natCast_eq_zero_iff 2 l).mp h20
    exact hl2 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp this)
  have ho1 : orderOf β ∣ 2 * u :=
    orderOf_dvd_of_pow_eq_one (by rw [mul_comm, pow_mul, h2u]; norm_num)
  have ho2 : ¬ orderOf β ∣ u := fun h => by
    have := orderOf_dvd_iff_pow_eq_one.mp h
    rw [h2u] at this; exact hne this.symm
  have ho3 : orderOf β ∣ 2 * e :=
    orderOf_dvd_of_pow_eq_one (by rw [mul_comm, pow_mul, h2e]; norm_num)
  set o := orderOf β with hodef
  rcases (Nat.dvd_prime hu).mp (Nat.gcd_dvd_right o u) with hg | hg
  · have ho : o ∣ 2 := Nat.Coprime.dvd_of_dvd_mul_right hg ho1
    rcases (Nat.dvd_prime Nat.prime_two).mp ho with h | h
    · exact absurd (by rw [h]; exact one_dvd u) ho2
    · exfalso
      have hodd : u % 2 = 1 := Nat.odd_iff.mp (hu.odd_of_ne_two hu2)
      have hb : β = -1 := by
        have := pow_mod_orderOf β u
        rw [← hodef, h, hodd, pow_one] at this
        rw [this, h2u]
      have hq0 : ((d L : ℕ) : ZMod l) = 0 := by
        simp only [d]; push_cast
        rw [← hβ, hb]; ring
      exact hlq ((ZMod.natCast_eq_zero_iff _ _).mp hq0)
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

/-- Every prime dividing `2^(2^k)+1` is `≡ 1 (mod 2^(k+1))`; for `k ≥ 3`, `≡ 1 (mod 16)`. -/
theorem prime_dvd_fermat_mod16 {k p : ℕ} (hk : 3 ≤ k) (hp : p.Prime) (h : p ∣ d (2 ^ k)) :
    p % 16 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact d_odd _ Nat.one_le_two_pow h
  have h0 : ((d (2 ^ k) : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  simp only [d] at h0; push_cast at h0
  have hm1 : (2 : ZMod p) ^ 2 ^ k = -1 := by linear_combination h0
  have hne : (1 : ZMod p) ≠ -1 := by
    intro h1
    have h20 : ((2:ℕ) : ZMod p) = 0 := by push_cast; linear_combination h1
    have := (ZMod.natCast_eq_zero_iff 2 p).mp h20
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
  have hord1 : orderOf (2 : ZMod p) ∣ 2 ^ (k + 1) :=
    orderOf_dvd_of_pow_eq_one (by rw [pow_succ, pow_mul, hm1]; norm_num)
  obtain ⟨i, hi, hio⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord1
  have hik : i = k + 1 := by
    by_contra hne'
    have : orderOf (2 : ZMod p) ∣ 2 ^ k := by
      rw [hio]; exact Nat.pow_dvd_pow 2 (by omega)
    have := orderOf_dvd_iff_pow_eq_one.mp this
    rw [hm1] at this
    exact hne this.symm
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h20
    have : ((2:ℕ) : ZMod p) = 0 := by exact_mod_cast h20
    have := (ZMod.natCast_eq_zero_iff 2 p).mp this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
  have hdvd := ZMod.orderOf_dvd_card_sub_one h2ne
  rw [hio, hik] at hdvd
  have h16 : 16 ∣ p - 1 := (Nat.pow_dvd_pow 2 (show 4 ≤ k + 1 by omega)).trans hdvd
  have := hp.two_le
  omega

/-- Hence primes `≢ 1 (mod 16)` are coprime to `2^(2^k)+1`. -/
theorem coprime_fermat {k p : ℕ} (hk : 3 ≤ k) (hp : p.Prime) (h1 : p % 16 ≠ 1) :
    Nat.Coprime p (d (2 ^ k)) :=
  (Nat.Prime.coprime_iff_not_dvd hp).mpr fun h => h1 (prime_dvd_fermat_mod16 hk hp h)

end Circ
