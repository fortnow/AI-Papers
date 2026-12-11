import CircuitsOverSets.Dioph

/-!
# From abstract constraints to a tagged system, and the reduction (Section 5, second half)

`tagAux t L` turns a list of abstract constraints into (K)/(E)/(A)/(G) constraints, giving the
variable `u` the home tag `u` and each constraint a block of 48 fresh tags starting at `t`.
`reduce D` is the formula `F_D` of the paper, and `reduce_correct` says that its value is
nonempty iff `D` is solvable, given the six-primes statement for the moduli `2^m`, `m ≥ 6`.
-/

namespace Circ

open Formula

/-- The tagged constraints for one abstract constraint, with fresh tags `t, ..., t+47`. -/
def block (t : ℕ) : AC → List Constraint
  | .one u => [.K u 1]
  | .add u v w => [.A t (t + 1) (t + 2), .E v (t + 1), .E w (t + 2), .E u (t + 3)]
  | .pm u v z => [.G t, .E u (t + 5), .E v (t + 7), .E z (t + 35)]

def tagAux : ℕ → List AC → List Constraint
  | _, [] => []
  | t, c :: L => block t c ++ tagAux (t + 48) L

theorem block_sound {M t : ℕ} {c : AC} {x : ℕ → ℕ} (h : ∀ c' ∈ block t c, c'.Sat M x) :
    c.Holds M x := by
  cases c with
  | one u => exact h (.K u 1) List.mem_cons_self
  | add u v w =>
    simp only [block, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      Constraint.Sat] at h
    obtain ⟨⟨-, h3⟩, hv, hw, hu⟩ := h
    have e : t + 1 + (t + 2) - t = t + 3 := by omega
    rw [e] at h3
    show x u = x v + x w
    rw [hu, h3, hv, hw]
  | pm u v z =>
    simp only [block, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      Constraint.Sat] at h
    obtain ⟨⟨-, ha, hb, -, h35, -⟩, hu, hv, hz⟩ := h
    show (M * x u + 5).Prime ∧ (M * x v + 7).Prime ∧ (M * x u + 5) * (M * x v + 7) = M * x z + 35
    rw [hu, hv, hz]
    exact ⟨ha, hb, h35.symm⟩

theorem tag_sound {M : ℕ} {x : ℕ → ℕ} : ∀ (L : List AC) (t : ℕ),
    (∀ c ∈ tagAux t L, c.Sat M x) → AllHold M x L
  | [], _, _ => allHold_nil
  | c :: L, t, h => by
    have h' : (∀ c' ∈ block t c, c'.Sat M x) ∧ ∀ c' ∈ tagAux (t + 48) L, c'.Sat M x :=
      List.forall_mem_append.mp h
    exact allHold_cons.mpr ⟨block_sound h'.1, tag_sound L _ h'.2⟩

/-- Tags of a block are below `t + 48`, and the block is well formed when `t + 48 ≤ M`. -/
theorem block_wf {M t : ℕ} {c : AC} (hv : ∀ u ∈ c.vars, u < t) (hM : t + 48 ≤ M) :
    ∀ c' ∈ block t c, c'.WF M ∧ ∀ τ ∈ c'.tags, τ < t + 48 := by
  cases c <;>
    simp only [AC.vars, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hv <;>
    simp only [block, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      Constraint.WF, Constraint.tags] <;>
    omega

theorem block_complete {M t : ℕ} {c : AC} (hv : ∀ u ∈ c.vars, u < t) (val : ℕ → ℕ)
    (hc : c.Holds M val) :
    ∃ x : ℕ → ℕ, (∀ u < t, x u = val u) ∧ ∀ c' ∈ block t c, c'.Sat M x := by
  cases c with
  | one u => exact ⟨val, fun _ _ => rfl, fun c' hc' => by
      simp only [block, List.mem_cons, List.not_mem_nil, or_false] at hc'
      subst hc'
      exact hc⟩
  | add u v w =>
    simp only [AC.vars, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hv
    have hc' : val u = val v + val w := hc
    obtain ⟨x, hx⟩ : ∃ x : ℕ → ℕ, ∀ τ, x τ = if τ < t then val τ else if τ = t then 0 else
        if τ = t + 1 then val v else if τ = t + 2 then val w else val v + val w :=
      ⟨_, fun _ => rfl⟩
    have xlt : ∀ τ < t, x τ = val τ := fun τ hτ => by rw [hx]; split_ifs; rfl
    have x0 : x t = 0 := by rw [hx]; split_ifs <;> first | rfl | omega
    have x1 : x (t + 1) = val v := by rw [hx]; split_ifs <;> first | rfl | omega
    have x2 : x (t + 2) = val w := by rw [hx]; split_ifs <;> first | rfl | omega
    have x3 : x (t + 3) = val v + val w := by rw [hx]; split_ifs <;> first | rfl | omega
    refine ⟨x, xlt, ?_⟩
    have e : t + 1 + (t + 2) - t = t + 3 := by omega
    simp only [block, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      Constraint.Sat, e]
    rw [x0, x1, x2, x3, xlt u hv.1, xlt v hv.2.1, xlt w hv.2.2]
    exact ⟨⟨rfl, rfl⟩, rfl, rfl, hc'⟩
  | pm u v z =>
    simp only [AC.vars, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hv
    obtain ⟨ha, hb, hab⟩ : (M * val u + 5).Prime ∧ (M * val v + 7).Prime ∧
      (M * val u + 5) * (M * val v + 7) = M * val z + 35 := hc
    obtain ⟨x, hx⟩ : ∃ x : ℕ → ℕ, ∀ τ, x τ = if τ < t then val τ else if τ = t then 0 else
        if τ = t + 5 then val u else if τ = t + 7 then val v else
        if τ = t + 12 then val u + val v else if τ = t + 35 then val z else
        if τ = t + 40 then val z + val u else if τ = t + 42 then val z + val v else
        val z + val u + val v := ⟨_, fun _ => rfl⟩
    have xlt : ∀ τ < t, x τ = val τ := fun τ hτ => by rw [hx, ite_eq_left hτ]
    have x0 : x t = 0 := by
      rw [hx, ite_eq_right (by omega), ite_eq_left rfl]
    have x5 : x (t + 5) = val u := by
      rw [hx, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    have x7 : x (t + 7) = val v := by
      rw [hx, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    have x12 : x (t + 12) = val u + val v := by
      rw [hx, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    have x35 : x (t + 35) = val z := by
      rw [hx, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    have x40 : x (t + 40) = val z + val u := by
      rw [hx, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    have x42 : x (t + 42) = val z + val v := by
      rw [hx, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    have x47 : x (t + 47) = val z + val u + val v := by
      rw [hx, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    refine ⟨x, xlt, ?_⟩
    simp only [block, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      Constraint.Sat]
    rw [x0, x5, x7, x12, x35, x40, x42, x47, xlt u hv.1, xlt v hv.2.1, xlt z hv.2.2]
    refine ⟨⟨rfl, ha, hb, by ring, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
    · rw [hab]
    · rw [hab]; ring
    · rw [hab]; ring
    · rw [hab]; ring

theorem tag_complete {M : ℕ} : ∀ (L : List AC) (t : ℕ) (val : ℕ → ℕ),
    (∀ c ∈ L, ∀ u ∈ c.vars, u < t) → AllHold M val L →
    ∃ x : ℕ → ℕ, (∀ u < t, x u = val u) ∧ ∀ c ∈ tagAux t L, c.Sat M x
  | [], _, val, _, _ => ⟨val, fun _ _ => rfl, fun _ hc => absurd hc List.not_mem_nil⟩
  | c :: L, t, val, hv, h => by
    obtain ⟨h1, h2⟩ := allHold_cons.mp h
    have hvc := hv c List.mem_cons_self
    obtain ⟨x1, hag1, hb⟩ := block_complete hvc val h1
    have hv' : ∀ c' ∈ L, ∀ u ∈ c'.vars, u < t + 48 := fun c' hc' u hu =>
      Nat.lt_add_right _ (hv c' (List.mem_cons_of_mem _ hc') u hu)
    have h2' : AllHold M x1 L :=
      (allHold_congr fun c' hc' u hu =>
        hag1 u (hv c' (List.mem_cons_of_mem _ hc') u hu)).mpr h2
    obtain ⟨x, hag, hall⟩ := tag_complete L (t + 48) x1 hv' h2'
    refine ⟨x, fun u hu => by rw [hag u (by omega), hag1 u hu], ?_⟩
    intro c' hc'
    rcases List.mem_append.mp hc' with hm | hm
    · have htags : ∀ τ ∈ c'.tags, τ < t + 48 := by
        -- the bound on the tags does not depend on the modulus
        exact (block_wf (M := t + 48) hvc (le_refl _) c' hm).2
      exact (Constraint.sat_congr fun τ hτ => hag τ (htags τ hτ)).mpr (hb c' hm)
    · exact hall c' hm

theorem tag_wf {M : ℕ} : ∀ (L : List AC) (t : ℕ), (∀ c ∈ L, ∀ u ∈ c.vars, u < t) →
    t + 48 * L.length ≤ M →
    ∀ c ∈ tagAux t L, c.WF M ∧ ∀ τ ∈ c.tags, τ < t + 48 * L.length
  | [], _, _, _ => fun _ hc => absurd hc List.not_mem_nil
  | c :: L, t, hv, hM => by
    simp only [List.length_cons, Nat.mul_succ] at hM ⊢
    intro c' hc'
    rcases List.mem_append.mp hc' with hm | hm
    · obtain ⟨h1, h2⟩ := block_wf (M := M) (hv c List.mem_cons_self) (by omega) c' hm
      exact ⟨h1, fun τ hτ => by have := h2 τ hτ; omega⟩
    · obtain ⟨h1, h2⟩ := tag_wf (M := M) L (t + 48) (fun c'' hc'' u hu =>
        Nat.lt_add_right _ (hv c'' (List.mem_cons_of_mem _ hc'') u hu)) (by omega) c' hm
      exact ⟨h1, fun τ hτ => by have := h2 τ hτ; omega⟩

/-! ## The reduction -/

/-- A strict upper bound for the variables of `D`. -/
def bound (D : List DEq) : ℕ := (D.flatMap DEq.vars).foldr max 0 + 1

theorem le_foldr_max : ∀ (L : List ℕ) {x : ℕ}, x ∈ L → x ≤ L.foldr max 0
  | [], _, h => absurd h List.not_mem_nil
  | y :: L, x, h => by
    rcases List.mem_cons.mp h with rfl | hm
    · exact le_max_left _ _
    · exact le_trans (le_foldr_max L hm) (le_max_right _ _)

theorem lt_bound {D : List DEq} : ∀ e ∈ D, ∀ u ∈ e.vars, u < bound D := fun e he _ hu =>
  Nat.lt_succ_of_le (le_foldr_max _ (List.mem_flatMap.mpr ⟨e, he, hu⟩))

/-- The abstract constraints of `D` for the modulus `2^m`. -/
def acs (m : ℕ) (D : List DEq) : List AC := compileAux m (bound D) D

/-- Number of variables of `acs m D`; the first free tag. -/
def nV (m : ℕ) (D : List DEq) : ℕ := bound D + blk m * D.length

/-- Number of tags used. -/
def top (m : ℕ) (D : List DEq) : ℕ := nV m D + 48 * (acs m D).length

theorem top_le (m : ℕ) (D : List DEq) :
    top m D ≤ bound D + 3978 * D.length + 49 * D.length * m := by
  have h := compile_length m D (bound D)
  unfold top nV acs blk
  have e1 : (90 + m) * D.length = 90 * D.length + D.length * m := by ring
  have e2 : (81 + m) * D.length = 81 * D.length + D.length * m := by ring
  have e3 : 49 * D.length * m = 49 * (D.length * m) := by ring
  rw [e2] at h
  rw [e1, e3]
  omega

theorem exists_m (D : List DEq) : ∃ m, 6 ≤ m ∧ top m D ≤ 2 ^ m := by
  obtain ⟨a, ha⟩ : ∃ a, a = bound D + 3978 * D.length := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 49 * D.length := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = a + 2 * c + 4 := ⟨_, rfl⟩
  refine ⟨2 * q, by omega, le_trans (top_le _ D) ?_⟩
  rw [← ha, ← hc]
  have h1 : q < 2 ^ q := Nat.lt_two_pow_self
  have h2 : 2 ^ (2 * q) = 2 ^ q * 2 ^ q := by rw [two_mul, pow_add]
  have h3 : q * q ≤ 2 ^ q * 2 ^ q := Nat.mul_le_mul h1.le h1.le
  have h4 : a + c * (2 * q) ≤ q * q := by
    have : q * q = a * q + 2 * c * q + 4 * q := by rw [hq]; ring
    have h5 : a ≤ a * q := Nat.le_mul_of_pos_right a (by omega)
    have h6 : c * (2 * q) = 2 * c * q := by ring
    omega
  rw [h2]
  exact le_trans h4 h3

/-- The exponent `m` of the modulus: the least `m ≥ 6` with `2^m` at least the number of tags. -/
def mOf (D : List DEq) : ℕ := Nat.find (exists_m D)

theorem mOf_spec (D : List DEq) : 6 ≤ mOf D ∧ top (mOf D) D ≤ 2 ^ mOf D := Nat.find_spec (exists_m D)

/-- The tagged system `S_D` of Proposition 13. -/
def sysOf (D : List DEq) : System where
  M := 2 ^ mOf D
  T := List.range (top (mOf D) D)
  cs := tagAux (nV (mOf D) D) (acs (mOf D) D)

/-- The formula `F_D`. -/
def reduce (D : List DEq) : Formula := (sysOf D).formula

theorem acs_vars (m : ℕ) (D : List DEq) : ∀ c ∈ acs m D, ∀ u ∈ c.vars, u < nV m D :=
  compile_vars D (bound D) lt_bound

theorem sysOf_wf (D : List DEq) : (sysOf D).WF := by
  obtain ⟨h6, htop⟩ := mOf_spec D
  have h64 : 2 ^ 6 ≤ 2 ^ mOf D := Nat.pow_le_pow_right (by norm_num) h6
  refine ⟨by show 48 ≤ 2 ^ mOf D; omega, List.nodup_range, ?_, ?_⟩
  · intro τ hτ
    have : τ < top (mOf D) D := List.mem_range.mp hτ
    show τ < 2 ^ mOf D
    omega
  · intro c hc
    obtain ⟨h1, h2⟩ := tag_wf (M := 2 ^ mOf D) (acs (mOf D) D) (nV (mOf D) D)
      (acs_vars _ D) htop c hc
    exact ⟨h1, fun τ hτ => List.mem_range.mpr (h2 τ hτ)⟩

/-- **Proposition 13**, given the six-primes statement. -/
theorem sysOf_sol (h5 : ∀ m, 6 ≤ m → SixPrimes (2 ^ m) 5) (h7 : ∀ m, 6 ≤ m → SixPrimes (2 ^ m) 7)
    (D : List DEq) : (∃ x, (sysOf D).Sol x) ↔ DSolvable D := by
  obtain ⟨h6, -⟩ := mOf_spec D
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, compile_sound D _ (tag_sound _ _ hx)⟩
  · rintro ⟨y, hy⟩
    obtain ⟨val, -, hval⟩ := compile_complete (h5 _ h6) (h7 _ h6) D (bound D) y lt_bound hy
    obtain ⟨x, -, hx⟩ := tag_complete (M := 2 ^ mOf D) (acs (mOf D) D) (nV (mOf D) D) val
      (acs_vars _ D) hval
    exact ⟨x, hx⟩

/-- **Soundness, unconditionally**: if `F_D` is nonempty then `D` is solvable.  No number
theory is used in this direction. -/
theorem reduce_sound (D : List DEq) : (eval (reduce D)).Nonempty → DSolvable D := fun h => by
  obtain ⟨x, hx⟩ := (System.nonempty_iff (sysOf_wf D)).mp h
  exact ⟨x, compile_sound D _ (tag_sound _ _ hx)⟩

/-- **The reduction is correct** (Theorem 1, first part), given the six-primes statement:
`I(F_D) ≠ ∅` iff `D` has a solution in the natural numbers. -/
theorem reduce_correct (h5 : ∀ m, 6 ≤ m → SixPrimes (2 ^ m) 5)
    (h7 : ∀ m, 6 ≤ m → SixPrimes (2 ^ m) 7) (D : List DEq) :
    (eval (reduce D)).Nonempty ↔ DSolvable D :=
  (System.nonempty_iff (sysOf_wf D)).trans (sysOf_sol h5 h7 D)

end Circ
