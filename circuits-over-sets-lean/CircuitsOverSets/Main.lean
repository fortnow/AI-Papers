import CircuitsOverSets.Reduce

/-!
# Main statements

* `ThreePrimesMod16 r`: every large `N ≡ 3r (mod 16)` is a sum of three primes `≡ r (mod 16)`.
  The final theorems assume this for `r = 5` and `r = 7` only.  It is the case `k = 16`,
  `b₁ = b₂ = b₃ = r` of Ayoub's theorem (`ThreePrimesInAP`, Theorem 11 of the paper), which is
  not proved here.
* `sixPrimes_of_mod16` is Corollary 12.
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

/-- The case of Ayoub's theorem that is used: modulus `16`, all three residues equal to `r`. -/
def ThreePrimesMod16 (r : ℕ) : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → N % 16 = 3 * r % 16 →
    ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧
      p₁ % 16 = r ∧ p₂ % 16 = r ∧ p₃ % 16 = r ∧ N = p₁ + p₂ + p₃

theorem threePrimesMod16_of_ayoub (h : ThreePrimesInAP) {r : ℕ} (hr : r = 5 ∨ r = 7) :
    ThreePrimesMod16 r := by
  have hcop : r.Coprime 16 := by rcases hr with rfl | rfl <;> decide
  obtain ⟨N₀, hN₀⟩ := h 16 (by norm_num) r r r hcop hcop hcop
  refine ⟨N₀, fun N hN hmod => ?_⟩
  have hodd : Odd N := by
    rw [Nat.odd_iff]
    rcases hr with rfl | rfl <;> omega
  obtain ⟨p₁, p₂, p₃, h1, h2, h3, m1, m2, m3, hsum⟩ :=
    hN₀ N hN hodd (by rw [hmod]; ring_nf)
  have hrm : r % 16 = r := by rcases hr with rfl | rfl <;> norm_num
  rw [hrm] at m1 m2 m3
  exact ⟨p₁, p₂, p₃, h1, h2, h3, m1, m2, m3, hsum⟩

/-- **Corollary 12.**  (No appeal to Dirichlet's theorem is needed: a large prime in the class
is obtained from a first application of the three-primes statement.) -/
theorem sixPrimes_of_mod16 {r : ℕ} (h : ThreePrimesMod16 r) :
    SixPrimes 16 r := by
  obtain ⟨N₀, hN₀⟩ := h
  have key : ∀ w, N₀ ≤ 16 * w + 3 * r →
      ∃ p₁ p₂ p₃ : ℕ, (p₁.Prime ∧ p₁ % 16 = r) ∧ (p₂.Prime ∧ p₂ % 16 = r) ∧
        (p₃.Prime ∧ p₃ % 16 = r) ∧ 16 * w + 3 * r = p₁ + p₂ + p₃ := fun w hw => by
    obtain ⟨p₁, p₂, p₃, h1, h2, h3, m1, m2, m3, hsum⟩ := hN₀ _ hw (by omega)
    exact ⟨p₁, p₂, p₃, ⟨h1, m1⟩, ⟨h2, m2⟩, ⟨h3, m3⟩, hsum⟩
  -- a prime `p ≡ r` with `p ≥ N₀`
  obtain ⟨p, hp, hpm, hpN⟩ : ∃ p, p.Prime ∧ p % 16 = r ∧ N₀ ≤ p := by
    obtain ⟨p₁, p₂, p₃, ⟨h1, m1⟩, ⟨h2, m2⟩, ⟨h3, m3⟩, hsum⟩ := key N₀ (by omega)
    by_cases c1 : N₀ ≤ p₁
    · exact ⟨p₁, h1, m1, c1⟩
    by_cases c2 : N₀ ≤ p₂
    · exact ⟨p₂, h2, m2, c2⟩
    exact ⟨p₃, h3, m3, by omega⟩
  intro v
  obtain ⟨q, hq⟩ : ∃ q, p = 16 * q + r := ⟨p / 16, by omega⟩
  obtain ⟨p₁, p₂, p₃, hp1, hp2, hp3, hsum⟩ := key (v + 3 * q) (by omega)
  refine ⟨fun s => if s = 0 then p₁ else if s = 1 then p₂ else if s = 2 then p₃ else p, ?_, ?_⟩
  · intro s hs
    interval_cases s <;> simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ite_true, ite_false,
      one_ne_zero, reduceCtorEq] <;> first | exact hp1 | exact hp2 | exact hp3 | exact ⟨hp, hpm⟩
  · simp only [ite_true, ite_false, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, one_ne_zero]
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

/-- **Theorem 1, the reduction.**  Assuming the three-primes statement for the modulus `16`
and the residues `5` and `7`, the explicitly defined formula `reduce D` over `∪, ∩, ¯, +, ×`
evaluates to a nonempty set exactly when the system `D` of equations `y_i = 1`,
`y_i = y_j + y_k`, `y_i = y_j·y_k` has a solution in `ℕ`. -/
theorem main_reduction (h5 : ThreePrimesMod16 5) (h7 : ThreePrimesMod16 7) (D : List DEq) :
    (eval (reduce D)).Nonempty ↔ DSolvable D :=
  reduce_correct (sixPrimes_of_mod16 h5) (sixPrimes_of_mod16 h7) D

/-- The same, from the full statement of Ayoub's theorem. -/
theorem main_reduction_of_ayoub (h : ThreePrimesInAP) (D : List DEq) :
    (eval (reduce D)).Nonempty ↔ DSolvable D :=
  main_reduction (threePrimesMod16_of_ayoub h (Or.inl rfl))
    (threePrimesMod16_of_ayoub h (Or.inr rfl)) D

/-- Solvability of `D` as a membership question for a formula. -/
theorem main_membership (h5 : ThreePrimesMod16 5) (h7 : ThreePrimesMod16 7) (D : List DEq) :
    0 ∈ eval (.mul (.const 0) (reduce D)) ↔ DSolvable D :=
  (zero_mem_zero_mul _).trans (main_reduction h5 h7 D)

/-- Unsolvability of `D` as a membership question for a formula. -/
theorem main_nonmembership (h5 : ThreePrimesMod16 5) (h7 : ThreePrimesMod16 7) (D : List DEq) :
    0 ∈ eval (.inter (.const 0) (.compl (.mul (.const 0) (reduce D)))) ↔ ¬ DSolvable D := by
  rw [zero_mem_compl_zero_mul, ← Set.not_nonempty_iff_eq_empty, main_reduction h5 h7 D]

end Circ
