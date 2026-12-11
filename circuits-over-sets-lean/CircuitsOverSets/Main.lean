import CircuitsOverSets.Reduce

/-!
# Main statements

* `ThreePrimesInAP` is the statement of Ayoub's theorem (Theorem 11 of the paper).  It is not
  proved here; it is a hypothesis of the final theorems.
* `sixPrimes_of_threePrimes` is Corollary 12.
* `main_reduction` : `I(F_D) ≠ ∅ ↔ D` solvable.
* `main_membership`, `main_nonmembership` : the two membership forms at the end of the proof of
  Theorem 1.
-/

namespace Circ

open Formula

/-- Ayoub's theorem (Trans. AMS 74 (1953), Main Theorem): for `k ≥ 1` and `b₁,b₂,b₃` coprime to
`k`, every sufficiently large odd `N ≡ b₁+b₂+b₃ (mod k)` is a sum of three primes
`p_i ≡ b_i (mod k)`. -/
def ThreePrimesInAP : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ b₁ b₂ b₃ : ℕ, b₁.Coprime k → b₂.Coprime k → b₃.Coprime k →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Odd N → N % k = (b₁ + b₂ + b₃) % k →
      ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧
        p₁ % k = b₁ % k ∧ p₂ % k = b₂ % k ∧ p₃ % k = b₃ % k ∧ N = p₁ + p₂ + p₃

/-- **Corollary 12.**  (No appeal to Dirichlet's theorem is needed: a large prime in the class
is obtained from a first application of the three-primes statement.) -/
theorem sixPrimes_of_threePrimes (h : ThreePrimesInAP) {m : ℕ} (hm : 4 ≤ m) {r : ℕ}
    (hr : r = 5 ∨ r = 7) : SixPrimes (2 ^ m) r := by
  have h16 : 2 ^ 4 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have hodd : Odd r := by rcases hr with rfl | rfl <;> decide
  have hr16 : r < 16 := by rcases hr with rfl | rfl <;> norm_num
  have hcop : r.Coprime (2 ^ m) := Nat.Coprime.pow_right m (Nat.coprime_two_right.mpr hodd)
  have he : Even (2 ^ m) := (Nat.even_pow.mpr ⟨even_two, by omega⟩)
  obtain ⟨N₀, hN₀⟩ := h (2 ^ m) (by omega) r r r hcop hcop hcop
  have hrmod : r % 2 ^ m = r := Nat.mod_eq_of_lt (by omega)
  -- every prime in the class is odd
  have podd : ∀ p, p % 2 ^ m = r → Odd p := fun p hp => by
    have h1 := Nat.div_add_mod p (2 ^ m)
    rw [hp] at h1
    rw [← h1]
    exact (he.mul_right _).add_odd hodd
  -- the target residue and parity, for numbers of the form `2^m * w + 3 * r`
  have key : ∀ w, N₀ ≤ 2 ^ m * w + (r + r + r) →
      ∃ p₁ p₂ p₃ : ℕ, (p₁.Prime ∧ p₁ % 2 ^ m = r) ∧ (p₂.Prime ∧ p₂ % 2 ^ m = r) ∧
        (p₃.Prime ∧ p₃ % 2 ^ m = r) ∧ 2 ^ m * w + (r + r + r) = p₁ + p₂ + p₃ := fun w hw => by
    obtain ⟨p₁, p₂, p₃, h1, h2, h3, m1, m2, m3, hsum⟩ := hN₀ (2 ^ m * w + (r + r + r)) hw
      ((he.mul_right _).add_odd ((hodd.add_odd hodd).add_odd hodd)) (Nat.mul_add_mod _ _ _)
    rw [hrmod] at m1 m2 m3
    exact ⟨p₁, p₂, p₃, ⟨h1, m1⟩, ⟨h2, m2⟩, ⟨h3, m3⟩, hsum⟩
  -- a prime `p ≡ r` with `p ≥ N₀`
  obtain ⟨p, hp, hpm, hpN⟩ : ∃ p, p.Prime ∧ p % 2 ^ m = r ∧ N₀ ≤ p := by
    have h16N : 16 * N₀ ≤ 2 ^ m * N₀ := Nat.mul_le_mul_right _ h16
    obtain ⟨p₁, p₂, p₃, ⟨h1, m1⟩, ⟨h2, m2⟩, ⟨h3, m3⟩, hsum⟩ := key N₀ (by omega)
    by_cases c1 : N₀ ≤ p₁
    · exact ⟨p₁, h1, m1, c1⟩
    by_cases c2 : N₀ ≤ p₂
    · exact ⟨p₂, h2, m2, c2⟩
    exact ⟨p₃, h3, m3, by omega⟩
  intro v
  obtain ⟨q, hq⟩ : ∃ q, p = 2 ^ m * q + r := ⟨p / 2 ^ m, by
    have := Nat.div_add_mod p (2 ^ m); rw [hpm] at this; exact this.symm⟩
  obtain ⟨p₁, p₂, p₃, hp1, hp2, hp3, hsum⟩ := key (v + 3 * q) (by
    have : 2 ^ m * (v + 3 * q) = 2 ^ m * v + 3 * (2 ^ m * q) := by ring
    omega)
  refine ⟨fun s => if s = 0 then p₁ else if s = 1 then p₂ else if s = 2 then p₃ else p, ?_, ?_⟩
  · intro s hs
    interval_cases s <;> simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ite_true, ite_false,
      one_ne_zero, reduceCtorEq] <;> first | exact hp1 | exact hp2 | exact hp3 | exact ⟨hp, hpm⟩
  · have : 2 ^ m * (v + 3 * q) = 2 ^ m * v + 3 * (2 ^ m * q) := by ring
    simp only [ite_true, ite_false, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, one_ne_zero]
    norm_num
    omega

theorem zero_mem_zero_mul (F : Formula) :
    0 ∈ eval (.mul (.const 0) F) ↔ (eval F).Nonempty := by
  simp only [mem_mul, mem_const]
  constructor
  · rintro ⟨a, -, b, hb, -⟩
    exact ⟨b, hb⟩
  · rintro ⟨b, hb⟩
    exact ⟨0, rfl, b, hb, zero_mul b⟩

theorem zero_mem_compl_zero_mul (F : Formula) :
    0 ∈ eval (.inter (.const 0) (.compl (.mul (.const 0) F))) ↔ eval F = ∅ := by
  rw [mem_inter, mem_compl, zero_mem_zero_mul, Set.not_nonempty_iff_eq_empty]
  simp only [mem_const, true_and]

/-- **Theorem 1, the reduction.**  Assuming the statement of Ayoub's theorem, the explicitly
defined formula `reduce D` over `∪, ∩, ¯, +, ×` evaluates to a nonempty set exactly when the
system `D` of equations `y_i = 1`, `y_i = y_j + y_k`, `y_i = y_j·y_k` has a solution in `ℕ`. -/
theorem main_reduction (h : ThreePrimesInAP) (D : List DEq) :
    (eval (reduce D)).Nonempty ↔ DSolvable D :=
  reduce_correct (fun _ hm => sixPrimes_of_threePrimes h (by omega) (Or.inl rfl))
    (fun _ hm => sixPrimes_of_threePrimes h (by omega) (Or.inr rfl)) D

/-- Solvability of `D` as a membership question for a formula. -/
theorem main_membership (h : ThreePrimesInAP) (D : List DEq) :
    0 ∈ eval (.mul (.const 0) (reduce D)) ↔ DSolvable D :=
  (zero_mem_zero_mul _).trans (main_reduction h D)

/-- Unsolvability of `D` as a membership question for a formula. -/
theorem main_nonmembership (h : ThreePrimesInAP) (D : List DEq) :
    0 ∈ eval (.inter (.const 0) (.compl (.mul (.const 0) (reduce D)))) ↔ ¬ DSolvable D := by
  rw [zero_mem_compl_zero_mul, ← Set.not_nonempty_iff_eq_empty, main_reduction h D]

end Circ
