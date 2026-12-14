import CircuitsOverSets.Gadget

/-!
# Formulas over sets of natural numbers and the basic definable sets (Section 2)

`Formula` is the syntax of McKenzie–Wagner formulas with all five operations; `eval` is the set
computed.  Each definable set of the draft is given as an explicit `Formula` (a `def`, so the
construction is a program) together with a lemma characterising membership in its value.
-/

open Pointwise

namespace Circ

inductive Formula : Type
  | const : ℕ → Formula
  | union : Formula → Formula → Formula
  | inter : Formula → Formula → Formula
  | compl : Formula → Formula
  | add : Formula → Formula → Formula
  | mul : Formula → Formula → Formula

namespace Formula

/-- The set computed by a formula. -/
def eval : Formula → Set ℕ
  | const n => {n}
  | union a b => eval a ∪ eval b
  | inter a b => eval a ∩ eval b
  | compl a => (eval a)ᶜ
  | add a b => eval a + eval b
  | mul a b => eval a * eval b

@[simp] theorem mem_const {n k : ℕ} : n ∈ eval (const k) ↔ n = k := Iff.rfl
@[simp] theorem mem_union {n : ℕ} {a b : Formula} :
    n ∈ eval (union a b) ↔ n ∈ eval a ∨ n ∈ eval b := Iff.rfl
@[simp] theorem mem_inter {n : ℕ} {a b : Formula} :
    n ∈ eval (inter a b) ↔ n ∈ eval a ∧ n ∈ eval b := Iff.rfl
@[simp] theorem mem_compl {n : ℕ} {a : Formula} : n ∈ eval (compl a) ↔ n ∉ eval a := Iff.rfl
theorem mem_add {n : ℕ} {a b : Formula} :
    n ∈ eval (add a b) ↔ ∃ x ∈ eval a, ∃ y ∈ eval b, x + y = n := Set.mem_add
theorem mem_mul {n : ℕ} {a b : Formula} :
    n ∈ eval (mul a b) ↔ ∃ x ∈ eval a, ∃ y ∈ eval b, x * y = n := Set.mem_mul

/-- `∅ = {0} ∩ {1}` -/
def fEmpty : Formula := inter (const 0) (const 1)
/-- `ℕ` -/
def fNat : Formula := compl fEmpty
/-- `{n | k ≤ n} = {k} + ℕ` -/
def fGe (k : ℕ) : Formula := add (const k) fNat
/-- `kℕ = {k} × ℕ` -/
def fMult (k : ℕ) : Formula := mul (const k) fNat
/-- `{r + m j}` -/
def fAP (r m : ℕ) : Formula := add (const r) (fMult m)

@[simp] theorem mem_fEmpty {n : ℕ} : n ∈ eval fEmpty ↔ False := by
  simp only [fEmpty, mem_inter, mem_const]
  constructor
  · rintro ⟨h0, h1⟩; omega
  · exact False.elim

@[simp] theorem mem_fNat {n : ℕ} : n ∈ eval fNat ↔ True := by
  simp [fNat]

@[simp] theorem mem_fGe {n k : ℕ} : n ∈ eval (fGe k) ↔ k ≤ n := by
  simp only [fGe, mem_add, mem_const, mem_fNat]
  constructor
  · rintro ⟨x, rfl, y, -, rfl⟩; omega
  · intro h; exact ⟨k, rfl, n - k, trivial, by omega⟩

@[simp] theorem mem_fMult {n k : ℕ} : n ∈ eval (fMult k) ↔ k ∣ n := by
  simp only [fMult, mem_mul, mem_const, mem_fNat]
  constructor
  · rintro ⟨x, rfl, y, -, rfl⟩; exact dvd_mul_right _ _
  · rintro ⟨c, rfl⟩; exact ⟨k, rfl, c, trivial, rfl⟩

theorem mem_fAP {n r m : ℕ} : n ∈ eval (fAP r m) ↔ ∃ j, n = r + m * j := by
  simp only [fAP, mem_add, mem_const, mem_fMult]
  constructor
  · rintro ⟨x, rfl, y, ⟨c, rfl⟩, rfl⟩; exact ⟨c, rfl⟩
  · rintro ⟨j, rfl⟩; exact ⟨r, rfl, m * j, dvd_mul_right _ _, rfl⟩

/-- `POW = ℕ≥1 ∩ ¬((3 + 2ℕ) × ℕ≥1)`, the powers of two. -/
def fPow : Formula := inter (fGe 1) (compl (mul (fAP 3 2) (fGe 1)))

theorem mem_fPow {n : ℕ} : n ∈ eval fPow ↔ ∃ k, n = 2 ^ k := by
  simp only [fPow, mem_inter, mem_compl, mem_mul, mem_fGe, mem_fAP]
  constructor
  · rintro ⟨h1, h2⟩
    rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd n with h | ⟨p, hp, ⟨s, rfl⟩, ⟨j, hj⟩⟩
    · exact h
    · exfalso
      apply h2
      have hp2 := hp.two_le
      refine ⟨p, ⟨j - 1, by omega⟩, s, ?_, rfl⟩
      rcases Nat.eq_zero_or_pos s with rfl | hs
      · simp at h1
      · exact hs
  · rintro ⟨k, rfl⟩
    refine ⟨Nat.one_le_two_pow, ?_⟩
    rintro ⟨x, ⟨j, rfl⟩, y, -, hxy⟩
    have hdvd : 3 + 2 * j ∣ 2 ^ k := ⟨y, hxy.symm⟩
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    rcases i with _ | i
    · simp at hi; omega
    · rw [pow_succ] at hi; omega

/-- `P_τ = POW ∩ (2^τ + (2^M - 1)ℕ)`: powers of two with exponent `≡ τ (mod M)`. -/
def fP (τ M : ℕ) : Formula := inter fPow (fAP (2 ^ τ) (2 ^ M - 1))

theorem pow_succ_eq (A q : ℕ) : ∃ c, (A + 1) ^ q = 1 + A * c := by
  induction q with
  | zero => exact ⟨0, by simp⟩
  | succ q ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨c * (A + 1) + 1, by rw [pow_succ, hc]; ring⟩

theorem mem_fP {n τ M : ℕ} (hM : 2 ≤ M) (hτ : τ < M) :
    n ∈ eval (fP τ M) ↔ ∃ q, n = 2 ^ (M * q + τ) := by
  simp only [fP, mem_inter, mem_fPow, mem_fAP]
  have hM1 : 2 ^ M = 2 * 2 ^ (M - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hM2 : 2 ≤ 2 ^ (M - 1) := by
    have : 2 ^ 1 ≤ 2 ^ (M - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using this
  obtain ⟨A, hA⟩ : ∃ A, 2 ^ M = A + 1 := ⟨2 ^ M - 1, by omega⟩
  have hAsub : 2 ^ M - 1 = A := by omega
  rw [hAsub]
  have small : ∀ r, r < M → 2 ^ r < A := by
    intro r hr
    have : 2 ^ r ≤ 2 ^ (M - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have expand : ∀ q r, ∃ c, 2 ^ (M * q + r) = 2 ^ r + A * c := by
    intro q r
    obtain ⟨c, hc⟩ := pow_succ_eq A q
    exact ⟨c * 2 ^ r, by rw [pow_add, pow_mul, hA, hc]; ring⟩
  constructor
  · rintro ⟨⟨k, rfl⟩, j, hj⟩
    obtain ⟨c, hc⟩ := expand (k / M) (k % M)
    rw [Nat.div_add_mod] at hc
    have hr := small (k % M) (Nat.mod_lt _ (by omega))
    have hτ' := small τ hτ
    have h1 : (2 ^ (k % M) + A * c) % A = (2 ^ τ + A * j) % A := by rw [← hc, hj]
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
      Nat.mod_eq_of_lt hτ'] at h1
    have h2 : k % M = τ := Nat.pow_right_injective (le_refl 2) h1
    exact ⟨k / M, by rw [← h2, Nat.div_add_mod]⟩
  · rintro ⟨q, rfl⟩
    obtain ⟨c, hc⟩ := expand q τ
    exact ⟨⟨_, rfl⟩, c, hc⟩

/-- `PF = POW + 1` -/
def fPF : Formula := add fPow (const 1)

theorem mem_fPF {n : ℕ} : n ∈ eval fPF ↔ ∃ k, n = d k := by
  simp only [fPF, mem_add, mem_fPow, mem_const, d]
  constructor
  · rintro ⟨x, ⟨k, rfl⟩, y, rfl, rfl⟩; exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩; exact ⟨2 ^ k, ⟨k, rfl⟩, 1, rfl, rfl⟩

/-! ### The sets for base `2^L` -/

section scaled

variable {L : ℕ}

/-- `POW_L = P_0` modulo `L`: the powers `2^(L·k)`. -/
def fPowL (L : ℕ) : Formula := fP 0 L

theorem mem_fPowL (hL : 2 ≤ L) {n : ℕ} : n ∈ eval (fPowL L) ↔ ∃ k, n = 2 ^ (L * k) := by
  simp [fPowL, mem_fP hL (by omega : 0 < L)]

/-- `PF_L = POW_L + 1`: the numbers `2^(L·k)+1`. -/
def fPFL (L : ℕ) : Formula := add (fPowL L) (const 1)

theorem mem_fPFL (hL : 2 ≤ L) {n : ℕ} : n ∈ eval (fPFL L) ↔ ∃ k, n = d (L * k) := by
  simp only [fPFL, mem_add, mem_fPowL hL, mem_const, d]
  constructor
  · rintro ⟨x, ⟨k, rfl⟩, y, rfl, rfl⟩; exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩; exact ⟨_, ⟨k, rfl⟩, 1, rfl, rfl⟩

theorem dL_le_iff (hL : 1 ≤ L) {j k : ℕ} : d (L * j) ≤ d (L * k) ↔ j ≤ k := by
  rw [d_strictMono.le_iff_le]
  exact Nat.mul_le_mul_left_iff (by omega)

/-- `PF_L ∩ ℕ_{≥ 2^(2L)+1}`: the numbers `2^(L·k)+1` with `k ≥ 2`. -/
def fPF2L (L : ℕ) : Formula := inter (fPFL L) (fGe (d (L * 2)))

theorem mem_fPF2L (hL : 2 ≤ L) {n : ℕ} : n ∈ eval (fPF2L L) ↔ ∃ k, 2 ≤ k ∧ n = d (L * k) := by
  simp only [fPF2L, mem_inter, mem_fPFL hL, mem_fGe]
  constructor
  · rintro ⟨⟨k, rfl⟩, h⟩; exact ⟨k, (dL_le_iff (by omega)).mp h, rfl⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨⟨k, rfl⟩, (dL_le_iff (by omega)).mpr hk⟩

/-- Elements of `PF_L` divisible by `q = 2^L+1` and at least `2^(3L)+1`: odd `c ≥ 3`. -/
theorem odd_exp_iffL (hL : 1 ≤ L) {c : ℕ} :
    (d L ∣ d (L * c) ∧ d (L * 3) ≤ d (L * c)) ↔ (Odd c ∧ 3 ≤ c) := by
  have h := dL_dvd_iff (x := 1) (y := c) hL le_rfl
  rw [mul_one, Nat.div_one] at h
  rw [h, dL_le_iff hL]
  simp

/-- For odd `c`: `2^(Lk)+1` is a proper divisor of `2^(Lc)+1` iff `k` is a proper divisor
of `c`. -/
theorem proper_div_iffL (hL : 1 ≤ L) {c k : ℕ} (hc : Odd c) (hk : 1 ≤ k) :
    (∃ s, 2 ≤ s ∧ d (L * k) * s = d (L * c)) ↔ (k ∣ c ∧ k < c) := by
  constructor
  · rintro ⟨s, hs, h⟩
    have hdv : d (L * k) ∣ d (L * c) := ⟨s, h.symm⟩
    have hkc := ((dL_dvd_iff hL hk).mp hdv).1
    refine ⟨hkc, ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_dvd hc.pos hkc) with rfl | hlt
    · exfalso
      have := d_pos (L * k)
      nlinarith
    · exact hlt
  · rintro ⟨hkc, hlt⟩
    have hquot : Odd (c / k) := by
      have : c / k * k = c := Nat.div_mul_cancel hkc
      rw [← this] at hc
      exact (Nat.odd_mul.mp hc).1
    obtain ⟨s, hs⟩ := (dL_dvd_iff hL hk).mpr ⟨hkc, hquot⟩
    refine ⟨s, ?_, hs.symm⟩
    have hlt' : d (L * k) < d (L * c) := d_strictMono (Nat.mul_lt_mul_of_pos_left hlt (by omega))
    have := d_pos (L * k)
    by_contra h2
    have : s = 0 ∨ s = 1 := by omega
    rcases this with rfl | rfl <;> simp at hs <;> omega

/-- `EP_L`: the numbers `2^(L·p)+1`, `p` an odd prime. -/
def fEPL (L : ℕ) : Formula :=
  inter (inter (inter (fPFL L) (fMult (d L))) (fGe (d (L * 3)))) (compl (mul (fPF2L L) (fGe 2)))

theorem mem_fEPL (hL : 2 ≤ L) {n : ℕ} :
    n ∈ eval (fEPL L) ↔ ∃ p, p.Prime ∧ Odd p ∧ n = d (L * p) := by
  have hL1 : 1 ≤ L := by omega
  simp only [fEPL, mem_inter, mem_compl, mem_mul, mem_fPFL hL, mem_fMult, mem_fGe, mem_fPF2L hL]
  constructor
  · rintro ⟨⟨⟨⟨c, rfl⟩, h3⟩, h9⟩, hno⟩
    obtain ⟨hodd, hc3⟩ := (odd_exp_iffL hL1).mp ⟨h3, h9⟩
    refine ⟨c, ?_, hodd, rfl⟩
    by_contra hnp
    obtain ⟨m, hmc, hm2, hmlt⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hnp
    obtain ⟨s, hs, hsd⟩ := (proper_div_iffL hL1 hodd (by omega)).mpr ⟨hmc, hmlt⟩
    exact hno ⟨d (L * m), ⟨m, hm2, rfl⟩, s, hs, hsd⟩
  · rintro ⟨p, hp, hodd, rfl⟩
    have hp3 : 3 ≤ p := by
      rcases hodd with ⟨j, hj⟩
      have := hp.two_le; omega
    obtain ⟨h3, h9⟩ := (odd_exp_iffL hL1).mpr ⟨hodd, hp3⟩
    refine ⟨⟨⟨⟨p, rfl⟩, h3⟩, h9⟩, ?_⟩
    rintro ⟨x, ⟨k, hk, rfl⟩, s, hs, hsd⟩
    obtain ⟨hkp, hlt⟩ := (proper_div_iffL hL1 hodd (by omega)).mp ⟨s, hs, hsd⟩
    rcases (Nat.dvd_prime hp).mp hkp with h | h <;> omega

theorem dL_injective (hL : 1 ≤ L) {x y : ℕ} (h : d (L * x) = d (L * y)) : x = y :=
  Nat.eq_of_mul_eq_mul_left (by omega) (d_injective h)

/-- `OM_L`: the numbers `2^(L·c)+1`, `c ≥ 3` odd, every proper divisor `> 1` of `c` prime. -/
def fOML (L : ℕ) : Formula :=
  inter (inter (inter (fPFL L) (fMult (d L))) (fGe (d (L * 3))))
    (compl (mul (inter (fPF2L L) (compl (fEPL L))) (fGe 2)))

theorem mem_fOML (hL : 2 ≤ L) {n : ℕ} : n ∈ eval (fOML L) ↔ ∃ c, OMexp c ∧ n = d (L * c) := by
  have hL1 : 1 ≤ L := by omega
  simp only [fOML, mem_inter, mem_compl, mem_mul, mem_fPFL hL, mem_fMult, mem_fGe,
    mem_fPF2L hL, mem_fEPL hL]
  constructor
  · rintro ⟨⟨⟨⟨c, rfl⟩, h3⟩, h9⟩, hno⟩
    obtain ⟨hodd, hc3⟩ := (odd_exp_iffL hL1).mp ⟨h3, h9⟩
    refine ⟨c, ⟨hodd, hc3, ?_⟩, rfl⟩
    intro t htc ht1 htlt
    by_contra hnp
    obtain ⟨s, hs, hsd⟩ := (proper_div_iffL hL1 hodd (by omega)).mpr ⟨htc, htlt⟩
    apply hno
    refine ⟨d (L * t), ⟨⟨t, ht1, rfl⟩, ?_⟩, s, hs, hsd⟩
    rintro ⟨p, hp, -, hpe⟩
    exact hnp (dL_injective hL1 hpe ▸ hp)
  · rintro ⟨c, ⟨hodd, hc3, hdiv⟩, rfl⟩
    obtain ⟨h3, h9⟩ := (odd_exp_iffL hL1).mpr ⟨hodd, hc3⟩
    refine ⟨⟨⟨⟨c, rfl⟩, h3⟩, h9⟩, ?_⟩
    rintro ⟨x, ⟨⟨k, hk, rfl⟩, hnotEP⟩, s, hs, hsd⟩
    obtain ⟨hkc, hlt⟩ := (proper_div_iffL hL1 hodd (by omega)).mp ⟨s, hs, hsd⟩
    apply hnotEP
    refine ⟨k, hdiv k hkc (by omega) hlt, ?_, rfl⟩
    obtain ⟨m, rfl⟩ := hkc
    exact (Nat.odd_mul.mp hodd).1

end scaled

/-- No number `2^x + 2^y + 2^(x+y)` with `1 ≤ x < y` is a sum of two powers of two. -/
theorem three_pows {x y i j : ℕ} (hx : 1 ≤ x) (hxy : x < y) :
    2 ^ x + 2 ^ y + 2 ^ (x + y) ≠ 2 ^ i + 2 ^ j := by
  intro h
  wlog hij : i ≤ j generalizing i j
  · exact this (i := j) (j := i) (by rw [h, add_comm]) (by omega)
  have lt_of : ∀ {a b : ℕ}, 2 ^ a < 2 ^ b → a < b := fun h =>
    (Nat.pow_lt_pow_iff_right (by norm_num)).mp h
  have hxy1 : 2 ^ x < 2 ^ y := Nat.pow_lt_pow_right (by norm_num) hxy
  have hy1 : 2 ^ (y + 1) ≤ 2 ^ (x + y) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e1 : 2 ^ (y + 1) = 2 * 2 ^ y := by ring
  have e2 : 2 ^ (x + y + 1) = 2 * 2 ^ (x + y) := by ring
  have e3 : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
  have hxpos : 0 < 2 ^ x := by positivity
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · have a1 : 2 ^ (x + y) < 2 ^ (i + 1) := by omega
    have a2 : 2 ^ (i + 1) < 2 ^ (x + y + 1) := by omega
    have := lt_of a1
    have := lt_of a2
    omega
  · have hipos : 0 < 2 ^ i := by positivity
    have hi : 2 ^ i < 2 ^ j := Nat.pow_lt_pow_right (by norm_num) hlt
    have a1 : 2 ^ j < 2 ^ (x + y + 1) := by omega
    have a2 : 2 ^ (x + y) < 2 ^ (j + 1) := by omega
    have hj : j = x + y := by
      have := lt_of a1
      have := lt_of a2
      omega
    subst hj
    have b1 : 2 ^ y < 2 ^ i := by omega
    have b2 : 2 ^ i < 2 ^ (y + 1) := by omega
    have := lt_of b1
    have := lt_of b2
    omega

/-- The equality test: `(2^x+1)(2^y+1) = 1 + 2^i + 2^j` forces `x = y`. -/
theorem eq_of_d_mul_d {x y i j : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (h : d x * d y = 1 + 2 ^ i + 2 ^ j) : x = y := by
  have key : ∀ a b : ℕ, d a * d b = 1 + (2 ^ a + 2 ^ b + 2 ^ (a + b)) := by
    intro a b; unfold d; ring
  rcases lt_trichotomy x y with hlt | heq | hgt
  · exact absurd (by rw [key] at h; omega) (three_pows (i := i) (j := j) hx hlt)
  · exact heq
  · have h' : d y * d x = 1 + 2 ^ i + 2 ^ j := by rw [mul_comm]; exact h
    exact absurd (by rw [key] at h'; omega) (three_pows (i := i) (j := j) hy hgt)

/-- `Q = (PF × PF) ∩ odd ∩ (1 + POW + POW)`: the squares `(2^x+1)^2`. -/
def fQ : Formula :=
  inter (inter (mul fPF fPF) (fAP 1 2)) (add (add (const 1) fPow) fPow)

theorem mem_fQ {n : ℕ} : n ∈ eval fQ ↔ ∃ x, 1 ≤ x ∧ n = d x ^ 2 := by
  simp only [fQ, mem_inter, mem_mul, mem_add, mem_fPF, mem_fAP, mem_fPow, mem_const]
  constructor
  · rintro ⟨⟨⟨a, ⟨x, rfl⟩, b, ⟨y, rfl⟩, rfl⟩, ⟨t, ht⟩⟩, ⟨s, ⟨o, rfl, p, ⟨i, rfl⟩, rfl⟩, q, ⟨j, rfl⟩, hs⟩⟩
    have hx : 1 ≤ x := by
      by_contra hx0
      have : x = 0 := by omega
      subst this
      simp only [d, pow_zero] at ht; omega
    have hy : 1 ≤ y := by
      by_contra hy0
      have : y = 0 := by omega
      subst this
      simp only [d, pow_zero] at ht; omega
    have := eq_of_d_mul_d hx hy hs.symm
    subst this
    exact ⟨x, hx, by ring⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
    refine ⟨⟨⟨d (y + 1), ⟨_, rfl⟩, d (y + 1), ⟨_, rfl⟩, by ring⟩,
      ⟨2 * 2 ^ y * 2 ^ y + 2 * 2 ^ y, by unfold d; ring⟩⟩,
      ⟨1 + 2 ^ (y + 2), ⟨1, rfl, 2 ^ (y + 2), ⟨_, rfl⟩, rfl⟩, 2 ^ (2 * (y + 1)), ⟨_, rfl⟩,
        by unfold d; ring⟩⟩

/-- Products of two elements `2^u+1`, `2^v+1` (`u, v ≥ 1`) lie in `Q` iff `u = v`. -/
theorem d_mul_d_mem_fQ {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    d u * d v ∈ eval fQ ↔ u = v := by
  rw [mem_fQ]
  constructor
  · rintro ⟨x, -, h⟩
    refine eq_of_d_mul_d (i := x + 1) (j := 2 * x) hu hv ?_
    rw [h]; unfold d; ring
  · rintro rfl; exact ⟨u, hu, by ring⟩

/-- Products `(2^(Lu)+1)(2^(Lv)+1)` lie in `Q` iff `u = v`. -/
theorem dL_mul_dL_mem_fQ {L u v : ℕ} (hL : 1 ≤ L) (hu : 1 ≤ u) (hv : 1 ≤ v) :
    d (L * u) * d (L * v) ∈ eval fQ ↔ u = v := by
  rw [d_mul_d_mem_fQ (Nat.mul_pos (by omega) hu) (Nat.mul_pos (by omega) hv)]
  exact ⟨fun h => Nat.eq_of_mul_eq_mul_left (by omega) h, fun h => by rw [h]⟩

end Formula

end Circ

