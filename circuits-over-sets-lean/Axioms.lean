import CircuitsOverSets

/-! Axiom audit: each line should list only `propext`, `Classical.choice`, `Quot.sound`. -/

#print axioms Circ.d_dvd_d_iff
#print axioms Circ.quot_modEq
#print axioms Circ.coprime_fermat
#print axioms Circ.gadget
#print axioms Circ.mem_fMUL
#print axioms Circ.Constraint.mem_pat
#print axioms Circ.System.mem_formula
#print axioms Circ.signed_sum
#print axioms Circ.reduce_sound
#print axioms Circ.reduce_correct
#print axioms Circ.sixPrimes_of_mod16
#print axioms Circ.threePrimesMod16_of_ayoub
#print axioms Circ.main_reduction
#print axioms Circ.main_reduction_of_ayoub
#print axioms Circ.main_membership
#print axioms Circ.main_nonmembership
#print axioms Circ.main_reduction01

/-! The reduction is a program: for two small systems, the exponent `k` (`L = 2^k`, tag
modulus `16L`), the number of tagged constraints and the size of `F_D` (before and after
expanding the constants to `{0}`, `{1}`). -/
#eval Circ.kOf [Circ.DEq.one 0]
#eval (Circ.sysOf [Circ.DEq.one 0]).cs.length
#eval (Circ.reduce [Circ.DEq.one 0]).size
#eval (Circ.reduce01 [Circ.DEq.one 0]).size
#eval Circ.kOf [Circ.DEq.mul 0 1 2]
#eval (Circ.sysOf [Circ.DEq.mul 0 1 2]).cs.length
#eval (Circ.reduce [Circ.DEq.mul 0 1 2]).size

/-! Sanity check of the unconditional direction: `y₀ = 1, y₀ = y₀ + y₀` has no solution, so
`F_D` is empty, with no hypothesis. -/
example : Circ.Formula.eval (Circ.reduce [Circ.DEq.one 0, Circ.DEq.add 0 0 0]) = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty]
  intro h
  obtain ⟨y, hy⟩ := Circ.reduce_sound _ h
  have h1 := hy (Circ.DEq.one 0) (by simp)
  have h2 := hy (Circ.DEq.add 0 0 0) (by simp)
  simp only [Circ.DEq.Holds] at h1 h2
  omega
