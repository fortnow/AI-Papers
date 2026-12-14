import CircuitsOverSets.Dioph

/-!
# From abstract constraints to a tagged system, and the reduction (Section 5, second half)

The abstract constraints of `D` are computed with the fixed modulus `16`.  Tags live modulo
`M = 16L`, `L = 2^k`, and are laid out in columns: a tag is `θ + j·L` with column `θ < L` and
row `j < 16`.  Variable `u` gets the tag `u` (column `u`, row 0); the `i`-th abstract
constraint gets the whole column `θ = nV + i`.  `reduce D` is the formula `F_D` of the paper,
and `reduce_correct` says that its value is nonempty iff `D` is solvable, given the
three-primes statement for the modulus `16` and the residues `5` and `7`.
-/

namespace Circ

open Formula

/-- The tagged constraints for one abstract constraint in column `θ`, with `L = 2^k`. -/
def block (k θ : ℕ) : AC → List Constraint
  | .one u => [.K u 1]
  | .add u v w => [.A θ (θ + 1 * 2 ^ k) (θ + 2 * 2 ^ k), .E v (θ + 1 * 2 ^ k),
      .E w (θ + 2 * 2 ^ k), .E u (θ + 3 * 2 ^ k)]
  | .pm u v z => [.G θ k, .E u (θ + 5 * 2 ^ k), .E v (θ + 7 * 2 ^ k), .E z (θ + 3 * 2 ^ k)]

theorem block_sound {M k θ : ℕ} {c : AC} {x : ℕ → ℕ} (h : ∀ c' ∈ block k θ c, c'.Sat M x) :
    c.Holds 16 x := by
  cases c with
  | one u => exact h (.K u 1) List.mem_cons_self
  | add u v w =>
    simp only [block, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      Constraint.Sat] at h
    obtain ⟨⟨-, h3⟩, hv, hw, hu⟩ := h
    have e : θ + 1 * 2 ^ k + (θ + 2 * 2 ^ k) - θ = θ + 3 * 2 ^ k := by omega
    rw [e] at h3
    show x u = x v + x w
    rw [hu, h3, hv, hw]
  | pm u v z =>
    simp only [block, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      Constraint.Sat] at h
    obtain ⟨⟨-, ha, hb, h3, -⟩, hu, hv, hz⟩ := h
    show (16 * x u + 5).Prime ∧ (16 * x v + 7).Prime ∧ (16 * x u + 5) * (16 * x v + 7) =
      16 * x z + 3
    rw [hu, hv, hz]
    exact ⟨ha, hb, h3.symm⟩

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

/-- The abstract constraints of `D`, for the modulus `2^4 = 16`. -/
def acs (D : List DEq) : List AC := compileAux 4 (bound D) D

/-- Number of variables of `acs D`. -/
def nV (D : List DEq) : ℕ := bound D + blk 4 * D.length

/-- Number of columns needed. -/
def nCol (D : List DEq) : ℕ := nV D + (acs D).length

theorem acs_vars (D : List DEq) : ∀ c ∈ acs D, ∀ u ∈ c.vars, u < nV D :=
  compile_vars D (bound D) lt_bound

theorem exists_k (D : List DEq) : ∃ k, 3 ≤ k ∧ nCol D ≤ 2 ^ k :=
  ⟨nCol D + 3, by omega, le_of_lt (lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by norm_num) (by omega)))⟩

/-- `L = 2^k` with `k` least such that `k ≥ 3` and every column fits below `L`. -/
def kOf (D : List DEq) : ℕ := Nat.find (exists_k D)

theorem kOf_spec (D : List DEq) : 3 ≤ kOf D ∧ nCol D ≤ 2 ^ kOf D := Nat.find_spec (exists_k D)

/-- The tagged constraints: the block of the `i`-th abstract constraint in column `nV + i`. -/
def tagged (D : List DEq) : List Constraint :=
  (List.range (acs D).length).flatMap fun i => block (kOf D) (nV D + i) ((acs D).getD i (.one 0))

/-- The tagged system `S_D` of Proposition 13: modulus `16·2^k`, all tags below it. -/
def sysOf (D : List DEq) : System where
  M := 16 * 2 ^ kOf D
  T := List.range (16 * 2 ^ kOf D)
  cs := tagged D

/-- The formula `F_D`. -/
def reduce (D : List DEq) : Formula := (sysOf D).formula

theorem mem_tagged {D : List DEq} {c' : Constraint} :
    c' ∈ tagged D ↔ ∃ i < (acs D).length, c' ∈ block (kOf D) (nV D + i) ((acs D).getD i (.one 0)) := by
  simp [tagged, List.mem_flatMap]

theorem block_wf {k θ nV : ℕ} {c : AC} (hk : 3 ≤ k) (hv : ∀ u ∈ c.vars, u < nV) (hθ1 : nV ≤ θ)
    (hθ2 : θ < 2 ^ k) : ∀ c' ∈ block k θ c, c'.WF (16 * 2 ^ k) ∧ ∀ τ ∈ c'.tags, τ < 16 * 2 ^ k := by
  cases c <;>
    simp only [AC.vars, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hv <;>
    simp only [block, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      Constraint.WF, Constraint.tags, true_and] <;>
    omega

theorem sysOf_wf (D : List DEq) : (sysOf D).WF := by
  obtain ⟨hk, hcol⟩ := kOf_spec D
  have h8 : 2 ^ 3 ≤ 2 ^ kOf D := Nat.pow_le_pow_right (by norm_num) hk
  refine ⟨by show 48 ≤ 16 * 2 ^ kOf D; omega, List.nodup_range, fun τ hτ => List.mem_range.mp hτ, ?_⟩
  intro c hc
  obtain ⟨i, hi, hm⟩ := mem_tagged.mp hc
  have hmem : (acs D).getD i (.one 0) ∈ acs D := by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  have hθ : nV D + i < 2 ^ kOf D := by unfold nCol at hcol; omega
  obtain ⟨h1, h2⟩ := block_wf hk (acs_vars D _ hmem) (by omega) hθ c hm
  exact ⟨h1, fun τ hτ => List.mem_range.mpr (h2 τ hτ)⟩

theorem tag_sound {D : List DEq} {x : ℕ → ℕ} (h : (sysOf D).Sol x) : AllHold (2 ^ 4) x (acs D) := by
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  have : ∀ c' ∈ block (kOf D) (nV D + i) ((acs D).getD i (.one 0)), c'.Sat (sysOf D).M x :=
    fun c' hc' => h c' (mem_tagged.mpr ⟨i, hi, hc'⟩)
  rw [List.getD_eq_getElem _ _ hi] at this
  exact block_sound this

/-- **Soundness, unconditionally**: if `F_D` is nonempty then `D` is solvable.  No number
theory is used in this direction. -/
theorem reduce_sound (D : List DEq) : (eval (reduce D)).Nonempty → DSolvable D := fun h => by
  obtain ⟨x, hx⟩ := (System.nonempty_iff (sysOf_wf D)).mp h
  exact ⟨x, compile_sound D _ (tag_sound hx)⟩

/-! ### Completeness -/

/-- The values of the tags in the column of an abstract constraint, by row. -/
def rowVal (val : ℕ → ℕ) : AC → ℕ → ℕ
  | .one _ => fun _ => 0
  | .add _ v w => fun j => if j = 1 then val v else if j = 2 then val w
      else if j = 3 then val v + val w else 0
  | .pm u v z => fun j => if j = 3 then val z else if j = 5 then val u else if j = 7 then val v
      else if j = 8 then val z + val u else if j = 10 then val z + val v
      else if j = 12 then val u + val v else if j = 15 then val z + val u + val v else 0

theorem block_complete {k θ nV : ℕ} {c : AC} {x val : ℕ → ℕ} (hv : ∀ u ∈ c.vars, u < nV)
    (hxv : ∀ u < nV, x u = val u) (hrow : ∀ j < 16, x (θ + j * 2 ^ k) = rowVal val c j)
    (hc : c.Holds 16 val) : ∀ c' ∈ block k θ c, c'.Sat (16 * 2 ^ k) x := by
  have r0 : x θ = rowVal val c 0 := by simpa using hrow 0 (by norm_num)
  cases c with
  | one u =>
    simp only [AC.vars, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hv
    intro c' hc'
    simp only [block, List.mem_cons, List.not_mem_nil, or_false] at hc'
    subst hc'
    show x u = 1
    rw [hxv u hv]; exact hc
  | add u v w =>
    simp only [AC.vars, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hv
    have hc' : val u = val v + val w := hc
    have e : θ + 1 * 2 ^ k + (θ + 2 * 2 ^ k) - θ = θ + 3 * 2 ^ k := by omega
    simp only [block, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      Constraint.Sat, e]
    rw [r0, hrow 1 (by norm_num), hrow 2 (by norm_num), hrow 3 (by norm_num), hxv u hv.1,
      hxv v hv.2.1, hxv w hv.2.2]
    simp only [rowVal]
    norm_num
    exact hc'
  | pm u v z =>
    simp only [AC.vars, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hv
    obtain ⟨ha, hb, hab⟩ : (16 * val u + 5).Prime ∧ (16 * val v + 7).Prime ∧
      (16 * val u + 5) * (16 * val v + 7) = 16 * val z + 3 := hc
    simp only [block, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      Constraint.Sat]
    rw [r0, hrow 3 (by norm_num), hrow 5 (by norm_num), hrow 7 (by norm_num),
      hrow 8 (by norm_num), hrow 10 (by norm_num), hrow 12 (by norm_num), hrow 15 (by norm_num),
      hxv u hv.1, hxv v hv.2.1, hxv z hv.2.2]
    simp only [rowVal]
    norm_num
    refine ⟨ha, hb, hab.symm, ?_, ?_, ?_, ?_⟩ <;> (try rw [hab]) <;> ring

theorem tag_complete {D : List DEq} {val : ℕ → ℕ} (h : AllHold (2 ^ 4) val (acs D)) :
    ∃ x, (sysOf D).Sol x := by
  obtain ⟨hk, hcol⟩ := kOf_spec D
  set k := kOf D
  set L := 2 ^ k with hL
  have hLpos : 0 < L := by positivity
  let x : ℕ → ℕ := fun τ => if τ < nV D then val τ
    else rowVal val ((acs D).getD (τ % L - nV D) (.one 0)) (τ / L)
  have hxv : ∀ u < nV D, x u = val u := fun u hu => by simp only [x]; rw [ite_eq_left hu]
  have hrow : ∀ i < (acs D).length, ∀ j < 16,
      x (nV D + i + j * L) = rowVal val ((acs D).getD i (.one 0)) j := by
    intro i hi j _
    have hlt : nV D + i < L := by unfold nCol at hcol; omega
    have h1 : (nV D + i + j * L) % L = nV D + i := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    have h2 : (nV D + i + j * L) / L = j := by
      rw [Nat.add_mul_div_right _ _ hLpos, Nat.div_eq_of_lt hlt, zero_add]
    simp only [x]
    rw [ite_eq_right (by omega), h1, h2, Nat.add_sub_cancel_left]
  refine ⟨x, fun c' hc' => ?_⟩
  obtain ⟨i, hi, hm⟩ := mem_tagged.mp hc'
  have hmem : (acs D).getD i (.one 0) ∈ acs D := by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  exact block_complete (acs_vars D _ hmem) hxv (hrow i hi) (h _ hmem) c' hm

/-- **Proposition 13**, given the six-primes statement for the modulus `16`. -/
theorem sysOf_sol (h5 : SixPrimes 16 5) (h7 : SixPrimes 16 7) (D : List DEq) :
    (∃ x, (sysOf D).Sol x) ↔ DSolvable D := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, compile_sound D _ (tag_sound hx)⟩
  · rintro ⟨y, hy⟩
    obtain ⟨val, -, hval⟩ := compile_complete (m := 4) rfl h5 h7 D (bound D) y lt_bound hy
    exact tag_complete hval

/-- **The reduction is correct** (Theorem 1, first part), given the six-primes statement for
the modulus `16`: `I(F_D) ≠ ∅` iff `D` has a solution in the natural numbers. -/
theorem reduce_correct (h5 : SixPrimes 16 5) (h7 : SixPrimes 16 7) (D : List DEq) :
    (eval (reduce D)).Nonempty ↔ DSolvable D :=
  (System.nonempty_iff (sysOf_wf D)).trans (sysOf_sol h5 h7 D)

end Circ
