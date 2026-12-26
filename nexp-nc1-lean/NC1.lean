import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Choose
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Average-case formula lower bounds, a partial formalization

The constructions below are over arbitrary finite sets and fields. The final
transfer is conditional. See README.md for the hypotheses and their status.
-/
noncomputable section
namespace NC1
open Finset
abbrev Bit := ZMod 2
theorem cancelBit (x : Bit) : x + x = 0 := by
  revert x
  decide
theorem squareBit (x : Bit) : x * x = x := by
  revert x
  decide

namespace Matching

variable {α : Type} [DecidableEq α]
abbrev Vars (α : Type) := (Finset α → Bit) → (α → Bit) → Bit

def mask (S : Finset α) (u : α → Bit) : Bit := ∏ i ∈ S, u i
def shift (z : Finset α → Bit) (u : α → Bit) (x : Bit) :=
  fun A => z A + x * mask A u

/-- A linear combination of legal matching terms. Each product node
combines disjoint supports, using every leftover position as a mask. -/
inductive Packed (r : ℕ) : ℕ → Finset α → Vars α → Prop where
  | atom {A : Finset α} (size : A.card = r) : Packed r 1 A (fun z _ => z A)
  | zero {d S} : Packed r d S (fun _ _ => 0)
  | plus {d S f g} (hf : Packed r d S f) (hg : Packed r d S g) :
      Packed r d S (fun z u => f z u + g z u)
  | pair {d A B S f g} (hf : Packed r d A f) (hg : Packed r d B g)
      (ha : A ⊆ S) (hb : B ⊆ S) (hd : Disjoint A B) :
      Packed r (d+d) S (fun z u => f z u * g z u * mask (S \ (A ∪ B)) u)

def Moves (S : Finset α) (f : Vars α) : Prop :=
  ∀ z u x, f (shift z u x) u = f z u + x * mask S u

def defect (S A : Finset α) (f : Vars α) : Vars α :=
  fun z u => f z u * mask (S \ A) u

private theorem leftovers {A B S : Finset α} (_ha : A ⊆ S) (hb : B ⊆ S)
    (hd : Disjoint A B) (u : α → Bit) :
    mask (S \ (A ∪ B)) u * mask B u = mask (S \ A) u := by
  have sub : B ⊆ S \ A := fun i hi => mem_sdiff.mpr
    ⟨hb hi, fun h => disjoint_left.mp hd h hi⟩
  have he : S \ (A ∪ B) = (S \ A) \ B := by
    ext i
    simp only [mem_sdiff, mem_union]
    tauto
  rw [he]
  exact prod_sdiff sub

private theorem edge {A B S : Finset α} {f g : Vars α}
    (ha : A ⊆ S) (hb : B ⊆ S) (hd : Disjoint A B)
    (mf : Moves A f) (mg : Moves B g) (z : Finset α → Bit) (u : α → Bit) (x : Bit) :
    f (shift z u x) u * g (shift z u x) u * mask (S \ (A ∪ B)) u =
    f z u * g z u * mask (S \ (A ∪ B)) u +
      x * (defect S A f z u + defect S B g z u + mask S u) := by
  have e := leftovers ha hb hd u
  have e' := leftovers hb ha hd.symm u
  rw [union_comm B A] at e'
  have e'' : mask (S \ A) u * mask A u = mask S u := prod_sdiff ha
  unfold defect
  rw [mf, mg, ← e'', ← e, ← e']
  linear_combination (mask A u * mask B u * mask (S \ (A ∪ B)) u) * (squareBit x)

private theorem twoEdges {r d : ℕ} {S A B C : Finset α} {f g w : Vars α}
    (ha : A ⊆ S) (hb : B ⊆ S) (hc : C ⊆ S) (ac : Disjoint A C) (bc : Disjoint B C)
    (pf : Packed r d A f) (pg : Packed r d B g) (pw : Packed r d C w)
    (mf : Moves A f) (mg : Moves B g) (mw : Moves C w) :
    ∃ h, Packed r (d+d) S h ∧ ∀ z u x, h (shift z u x) u =
      h z u + x * (defect S A f z u + defect S B g z u) := by
  refine ⟨_, .plus (.pair pf pw ha hc ac) (.pair pg pw hb hc bc), ?_⟩
  intro z u x
  rw [edge ha hc ac mf mw, edge hb hc bc mg mw]
  generalize defect S A f z u = a
  generalize defect S B g z u = b
  generalize defect S C w z u = c
  generalize mask S u = l
  have e : a + c + l + (b + c + l) = a + b := by
    rw [show a + c + l + (b + c + l) = a+b+(c+c)+(l+l) by ring, cancelBit, cancelBit]
    simp
  rw [add_add_add_comm, ← mul_add, e]

/-- Walking by exchanges gives an even walk in the disjointness graph.
The two endpoints use the same chosen functions when their supports coincide. -/
private theorem walk {r d t : ℕ} {S : Finset α} (hs : S.card = t+t+1)
    (F : Finset α → Vars α)
    (ok : ∀ A : Finset α, A.card = t → Packed r d A (F A) ∧ Moves A (F A))
    (B : Finset α) (hb : B ⊆ S) (tb : B.card = t)
    (n : ℕ) (A : Finset α) (ha : A ⊆ S) (ta : A.card = t) (dist : (A \ B).card ≤ n) :
    ∃ h, Packed r (d+d) S h ∧ ∀ z u x, h (shift z u x) u =
      h z u + x * (defect S A (F A) z u + defect S B (F B) z u) := by
  induction n generalizing A <;> (
    by_cases eq : A = B
    · subst A
      refine ⟨_, .zero, ?_⟩
      intro z u x
      simp only [cancelBit, mul_zero, add_zero]
    have ab : ¬ A ⊆ B := fun h => eq (eq_of_subset_of_card_le h (by omega))
    obtain ⟨a,aa⟩ := sdiff_nonempty.mpr ab
    have pos := card_pos.mpr (show (A \ B).Nonempty from ⟨a,aa⟩)
    try omega)

  have ba : ¬ B ⊆ A := fun h => eq (eq_of_subset_of_card_le h (by omega)).symm
  obtain ⟨b,bb⟩ := sdiff_nonempty.mpr ba
  obtain ⟨ain,aout⟩ := mem_sdiff.mp aa
  obtain ⟨bin,bout⟩ := mem_sdiff.mp bb
  let T := insert b (A.erase a)
  have ht : T ⊆ S := insert_subset (hb bin) ((erase_subset a A).trans ha)
  have tt : T.card = t := by
    have p := card_pos.mpr (show A.Nonempty from ⟨a,ain⟩)
    unfold T
    rw [card_insert_of_notMem (fun h => bout (mem_erase.mp h).2), card_erase_of_mem ain]
    omega
  have less : (T \ B).card < (A \ B).card := by
    have sub : T \ B ⊆ (A \ B).erase a := by
      intro i hi
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hi
      rcases mem_insert.mp h1 with e | h
      · exact (h2 (e.symm ▸ bin)).elim
      obtain ⟨ne,h3⟩ := mem_erase.mp h
      exact mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨h3,h2⟩⟩
    have small := card_le_card sub
    rw [card_erase_of_mem aa] at small
    omega
  rename_i n ih
  obtain ⟨v,pv,mv⟩ := ih T ht tt (by omega)
  have room : t ≤ (S \ insert b A).card := by
    rw [card_sdiff_of_subset (insert_subset (hb bin) ha), card_insert_of_notMem bout]
    omega
  obtain ⟨C,sub,tc⟩ := exists_subset_card_eq room
  have hc : C ⊆ S := sub.trans sdiff_subset
  have ac : Disjoint A C := disjoint_left.mpr fun i hi ci =>
    (mem_sdiff.mp (sub ci)).2 (mem_insert_of_mem hi)
  have bc : Disjoint T C := disjoint_left.mpr fun i hi ci =>
    (mem_sdiff.mp (sub ci)).2 ((insert_subset_insert b (erase_subset a A)) hi)
  obtain ⟨p,pp,mp⟩ := twoEdges ha ht hc ac bc (ok A ta).1 (ok T tt).1
    (ok C tc).1 (ok A ta).2 (ok T tt).2 (ok C tc).2
  refine ⟨_, .plus pp pv, ?_⟩
  intro z u x
  rw [mp,mv,add_add_add_comm,← mul_add,← add_assoc,add_assoc (defect S A (F A) z u),
    cancelBit,add_zero]

theorem matching (r e : ℕ) (S : Finset α) (size : S.card + 1 = (r+1)*2^e) :
    ∃ f, Packed r (2^e) S f ∧ Moves S f := by
  classical
  induction e generalizing S with
  | zero =>
    simp only [pow_zero, mul_one] at *
    exact ⟨_, .atom (by omega), fun _ _ _ => rfl⟩
  | succ e ih =>
    let t := (r+1)*2^e - 1
    have hpos : 0 < (r+1)*2^e := by positivity
    rw [pow_succ, ← mul_assoc] at size
    have hs : S.card = t+t+1 := by unfold t; omega
    have hx (A : Finset α) : ∃ f, A.card = t → Packed r (2^e) A f ∧ Moves A f := by
      by_cases h : A.card = t
      · obtain ⟨f,hf⟩ := ih A (by unfold t at h; omega)
        exact ⟨f,fun _ => hf⟩
      exact ⟨fun _ _ => 0,fun ht => (h ht).elim⟩
    choose F ok using hx
    obtain ⟨A,ha,ta⟩ := exists_subset_card_eq (show t ≤ S.card by omega)
    obtain ⟨B,sub,tb⟩ := exists_subset_card_eq (show t ≤ (S \ A).card by
      rw [card_sdiff_of_subset ha]; omega)
    have hb : B ⊆ S := sub.trans sdiff_subset
    have hd : Disjoint A B := disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (sub hj)).2 hi
    obtain ⟨h,ph,mh⟩ := walk hs F ok B hb tb _ A ha ta le_rfl
    rw [pow_succ, mul_two]
    refine ⟨_, .plus (.pair (ok A ta).1 (ok B tb).1 ha hb hd) ph, ?_⟩
    intro z u x
    dsimp only
    rw [edge ha hb hd (ok A ta).2 (ok B tb).2, mh, add_add_add_comm, ← mul_add]
    rw [add_right_comm (_ + _) (mask S u), cancelBit, zero_add]


omit [DecidableEq α] in
/-- The row recovery equation. For each target, exactly its own source
survives after summing the matching shifts. -/
theorem recover {I : Type} [Fintype I] [DecidableEq I]
    {S : Finset α} {f : Vars α} (move : Moves S f)
    (t : I) (x : I → Bit) (labels : I → α → Bit)
    (sep : ∀ i, mask S (labels i) = if i = t then 1 else 0)
    (z : I → Finset α → Bit) :
    (∑ i, f (shift (z i) (labels i) (x i)) (labels i)) =
      (∑ i, f (z i) (labels i)) + x t := by
  unfold Moves at move
  simp_rw [move,sep]
  rw [sum_add_distrib]
  simp [mul_ite]

omit [DecidableEq α] in
theorem separate {I P : Type} [DecidableEq I] [DecidableEq P]
    (S : Finset α) (row : I → α → P)
    (inj : ∀ i j, (∀ a ∈ S, row i a = row j a) → i = j) (t i : I) :
    mask S (fun a => if row i a = row t a then 1 else 0) = if i = t then 1 else 0 := by
  unfold mask
  rw [prod_boole]
  by_cases e : i = t
  · subst i; simp
  · rw [if_neg e,if_neg (fun h => e (inj i t h))]

end Matching
end NC1
end

/-! # Common viewers, bad evaluations, and reassembling the split lists -/
noncomputable section
namespace NC1.Teams
open Finset Polynomial

section Projection
variable {K I : Type} [Field K] [DecidableEq K] [Fintype I]

/-- For D differences of degree at most M-1, a set of D(M-1)+1
test points suffices. We can use a different nonzero coefficient
polynomial for each difference. -/
theorem goodPoint (p : I → K[X]) (s : Finset K) (d : ℕ)
    (size : Fintype.card I * d < s.card)
    (ne : ∀ i, p i ≠ 0) (deg : ∀ i, (p i).natDegree ≤ d) :
    ∃ x ∈ s, ∀ i, (p i).eval x ≠ 0 := by
  let bad := fun i => (p i).roots.toFinset
  have small : (univ.biUnion bad).card < s.card := calc
    _ ≤ ∑ i, (bad i).card := card_biUnion_le
    _ ≤ ∑ _i : I, d := sum_le_sum fun i _ =>
      (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (deg i))
    _ = Fintype.card I * d := by simp
    _ < _ := size
  obtain ⟨x,hx,h⟩ := exists_mem_notMem_of_card_lt_card small
  refine ⟨x,hx, fun i hi => h (mem_biUnion.mpr ⟨i,mem_univ _,?_⟩)⟩
  exact Multiset.mem_toFinset.mpr ((mem_roots (ne i)).mpr hi)

/-- A whole fiber sees the product unless its name is the image of
a bad evaluation point. The images need not be disjoint. -/
theorem missed {J : Type} [DecidableEq J] (p : I → K[X]) (θ : K → J) (d : ℕ)
    (ne : ∀ i, p i ≠ 0) (deg : ∀ i, (p i).natDegree ≤ d) :
    ∃ B : Finset J, B.card ≤ Fintype.card I * d ∧
      ∀ l ∉ B, ∀ c, θ c = l → ∀ i, (p i).eval c ≠ 0 := by
  let bad := fun i => (p i).roots.toFinset
  refine ⟨(univ.biUnion bad).image θ,?_,?_⟩
  · calc
      _ ≤ (univ.biUnion bad).card := card_image_le
      _ ≤ ∑ i, (bad i).card := card_biUnion_le
      _ ≤ ∑ _i : I, d := sum_le_sum fun i _ =>
        (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (deg i))
      _ = Fintype.card I * d := by simp
  · intro l hl c hc i h
    apply hl
    apply mem_image.mpr
    refine ⟨c, mem_biUnion.mpr ⟨i,mem_univ _,?_⟩, hc⟩
    exact Multiset.mem_toFinset.mpr ((mem_roots (ne i)).mpr h)
end Projection

/-- A public key product can choose all requested local names
simultaneously because the coordinate sets of a matching are disjoint. -/
theorem glue {I A V : Type} [Nonempty V] (blocks : I → Set A)
    (disj : ∀ i j, i ≠ j → Disjoint (blocks i) (blocks j))
    (need : I → A → V) : ∃ name : A → V, ∀ i, ∀ a ∈ blocks i, name a = need i a := by
  classical
  let name := fun a => if h : ∃ i, a ∈ blocks i then need h.choose a else Classical.arbitrary V
  refine ⟨name,?_⟩
  intro i a ha
  have ex : ∃ j, a ∈ blocks j := ⟨i,ha⟩
  dsimp only [name]
  rw [dif_pos ex]
  have eq : ex.choose = i := by
    by_contra h
    exact Set.disjoint_left.mp (disj _ _ h) ex.choose_spec ha
  rw [eq]

/-- The polynomial used in the glued name is always a valid residual. -/
theorem residual {E : Type} [Field E] (p : E[X]) (b : E) :
    p + (X - C b) - p ≠ 0 ∧ (p + (X - C b) - p).eval b = 0 := by
  rw [add_sub_cancel_left]
  exact ⟨X_sub_C_ne_zero b,by simp⟩

variable {W P I J X T : Type}
def Local (view : P → W → W → Prop) (p : P) (f : W → Bit) :=
  ∀ a b, view p a b → f a = f b

/-- The callback receives the entire tuple of team names. -/
theorem assemble [Fintype I] [DecidableEq I] [Fintype J] [Fintype X] [DecidableEq X]
    (view : P → W → W → Prop) (θ : T → I → J) (onto : Function.Surjective θ)
    (named : T → P) (input : W → I → X) (g : (I → X) → Bit)
    (shares : I → X → J → W → Bit)
    (split : ∀ w i a, (∑ j, shares i a j w) = if input w i = a then 1 else 0)
    (see : ∀ c i a, Local view (named c) (shares i a (θ c i))) :
    ∃ (who : (I → J) → P) (part : (I → J) → W → Bit),
      (∀ t, Local view (who t) (part t)) ∧
      ∀ w, (∑ t, part t w) = g (input w) := by
  classical
  choose pick eq using onto
  let part := fun (t : I → J) (w : W) =>
    ∑ a : I → X, g a * ∏ i, shares i (a i) (t i) w
  refine ⟨fun t => named (pick t),part,?_,?_⟩
  · intro t u v hv
    apply sum_congr rfl
    intro a _
    apply congrArg (g a * ·)
    apply prod_congr rfl
    intro i _
    have h := see (pick t) i (a i) u v hv
    rw [eq t] at h
    exact h
  · intro w
    unfold part
    rw [sum_comm]
    have expand (a : I → X) :
        (∑ t : I → J, g a * ∏ i, shares i (a i) (t i) w) =
          if input w = a then g a else 0 := by
      rw [← mul_sum]
      have p := prod_univ_sum (fun _ : I => (univ : Finset J))
        (fun i j => shares i (a i) j w)
      have all : Fintype.piFinset (fun _ : I => (univ : Finset J)) =
          (univ : Finset (I → J)) := by ext; simp
      rw [all] at p
      rw [← p]
      simp_rw [split]
      rw [prod_boole]
      by_cases he : input w = a
      · simp [he]
      · have no : ¬ ∀ i ∈ (univ : Finset I), input w i = a i :=
          fun h => he (funext fun i => h i (mem_univ _))
        rw [if_neg no, if_neg he, mul_zero]
    simp_rw [expand]
    simp
end NC1.Teams
end

/-! # The middle coefficient of the referee determinant in characteristic two -/
noncomputable section
namespace NC1.Referee
open Polynomial Finset
variable {R I : Type} [CommRing R] [Nontrivial R]

omit [Nontrivial R] in
theorem top (p : R[X]) (u : R) (d : ℕ) (h : p.natDegree ≤ d) :
    (taylor u p).coeff d = p.coeff d := by
  rcases h.eq_or_lt with eq | lt
  · subst d; exact coeff_taylor_natDegree u p
  · rw [coeff_eq_zero_of_natDegree_lt lt, coeff_eq_zero_of_natDegree_lt
      (show (taylor u p).natDegree < d by rw [natDegree_taylor]; exact lt)]

/-- Split Q into two blocks of N coefficients. Frobenius removes
every mixed term, avoiding any separate parity lemma. -/
theorem middle [CharP R 2] (p : R[X]) (u : R) (e : ℕ)
    (h : p.natDegree ≤ 2*2^e-1) :
    (taylor u p).coeff (2^e-1) =
      p.coeff (2^e-1) + u^(2^e)*p.coeff (2*2^e-1) := by
  let n := 2^e
  have pos : 0 < n := by unfold n; positivity
  have nz : (X : R[X])^n ≠ 1 := fun eq => by
    have a := congrArg natDegree eq
    rw [natDegree_X_pow,natDegree_one] at a
    omega
  let a := p %ₘ (X^n)
  let b := p /ₘ (X^n)
  have ha : a.natDegree < n := by
    simpa only [natDegree_X_pow] using natDegree_modByMonic_lt p (monic_X_pow n) nz
  have hb : b.natDegree ≤ n-1 := by
    unfold b
    rw [natDegree_divByMonic _ (monic_X_pow n), natDegree_X_pow]
    change p.natDegree ≤ 2*n-1 at h
    omega
  have decomp : p = a + X^n*b := (modByMonic_add_div _ _).symm
  have fr : (X+C u)^n = X^n + C (u^n) := by
    rw [map_pow]; exact add_pow_expChar_pow _ _ 2 e
  change (taylor u p).coeff (n-1) = p.coeff (n-1) + u^n * p.coeff (2*n-1)
  rw [decomp, map_add,taylor_mul, taylor_X_pow, fr, add_mul, coeff_add,
    coeff_add, coeff_X_pow_mul', if_neg (by omega), coeff_C_mul,
    top a u _ (by omega), top b u _ hb, coeff_add, coeff_X_pow_mul',if_neg (by omega),
    coeff_add, coeff_eq_zero_of_natDegree_lt (show a.natDegree < 2*n-1 by omega),
    coeff_X_pow_mul',if_pos (by omega), show 2*n-1-n=n-1 by omega]
  simp

variable [Fintype I] [DecidableEq I]

/-- The first column is constant, and all other columns have variable
entries only on the diagonal. -/
def pencil (a : Option I → R) (m : I → R) (err : Option I → I → R) :
    Matrix (Option I) (Option I) R[X] :=
  Matrix.of fun i j => match j with
    | none => C (a i)
    | some k => C (err i k) + C (if i = some k then m k else 0)*X

theorem pencilBound (a : Option I → R) (m : I → R) (err : Option I → I → R) :
    let p := (pencil a m err).det
    p.natDegree ≤ Fintype.card I ∧
    p.coeff (Fintype.card I) = a none * ∏ i, m i := by
  let A := pencil a m err
  have bound (i : Option I) (j : I) : (A i (some j)).natDegree ≤ 1 := by
    change (C (err i j) + C (if i = some j then m j else 0)*X).natDegree ≤ 1
    refine (natDegree_add_le (C (err i j)) (C (if i = some j then m j else 0)*X)).trans ?_
    exact max_le (by simp) ((natDegree_C_mul_le _ X).trans (by simp))
  have expan : A.det = ∑ σ : Equiv.Perm (Option I),
      C (((σ.sign : ℤ) : R) * a (σ none)) * ∏ j : I, A (σ (some j)) (some j) := by
    rw [Matrix.det_apply']
    apply sum_congr rfl
    intro σ _
    rw [Fintype.prod_option, map_mul, map_intCast, mul_assoc]
    rfl
  change A.det.natDegree ≤ _ ∧ A.det.coeff _ = _
  rw [expan]
  constructor
  · apply natDegree_sum_le_of_forall_le
    intro σ _
    refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
    exact (sum_le_sum (s := univ) (fun j _ => bound (σ (some j)) j)).trans (by simp)
  · rw [finsetSum_coeff,sum_eq_single_of_mem (1 : Equiv.Perm (Option I)) (mem_univ _)]
    · rw [coeff_C_mul]
      have h := coeff_prod_of_natDegree_le univ (fun j => A (some j) (some j)) 1
        (fun j _ => bound _ _)
      simp only [card_univ,mul_one] at h
      simp only [Equiv.Perm.one_apply,h]
      simp [A,pencil]
    · intro σ _ ne
      have ex : ∃ j : I, σ (some j) ≠ some j := by
        by_contra! fixed
        apply ne
        apply Equiv.ext
        intro i
        cases i with
        | some i => exact fixed i
        | none =>
          change σ none = none
          cases eq : σ none with
          | none => rfl
          | some j =>
            have he := σ.injective (eq.trans (fixed j).symm)
            contradiction
      obtain ⟨j,hj⟩ := ex
      have h := coeff_prod_of_natDegree_le univ (fun k => A (σ (some k)) (some k)) 1
        (fun k _ => bound _ _)
      simp only [card_univ,mul_one] at h
      rw [coeff_C_mul,h,prod_eq_zero (mem_univ j),mul_zero]
      simp [A,pencil,hj]

/-- Simultaneously add a multiple of column zero to each other column. -/
def perturb (A : Matrix (Option I) (Option I) R[X]) (v : I → R) (s : Finset I) :
    Matrix (Option I) (Option I) R[X] :=
  Matrix.of fun i j => A i j + match j with
    | none => 0
    | some k => if k ∈ s then C (v k) * A i none else 0

omit [Nontrivial R] in
theorem perturb_det (A : Matrix (Option I) (Option I) R[X]) (v : I → R) (s : Finset I) :
    (perturb A v s).det = A.det := by
  induction s using Finset.induction_on with
  | empty =>
    have eq : perturb A v ∅ = A := by ext i j : 1; cases j <;> simp [perturb]
    rw [eq]
  | @insert j s hj ih =>
    have up : perturb A v (insert j s) =
        (perturb A v s).updateCol (some j)
          (fun i => perturb A v s i (some j) + C (v j) • perturb A v s i none) := by
      ext i k : 1
      cases k with
      | none => simp [perturb]
      | some k =>
        by_cases e : k = j
        · subst k; simp [perturb,hj,smul_eq_mul]
        · simp [perturb,e]
    rw [up,Matrix.det_updateCol_add_smul_self _ (by simp),ih]

/-- The matrix before the column operations. The distinguished entry
in the first column is a(None) = m₀ u₀. The coefficient ring may itself
be a multivariate polynomial ring or a ring of functions. -/
def original (u : R) (a : Option I → R) (m : I → R)
    (err : Option I → I → R) (v : I → R) :=
  perturb ((taylorAlgHom u).toRingHom.mapMatrix (pencil a m err)) v univ

omit [Nontrivial R] in
theorem entry (u : R) (a : Option I → R) (m : I → R)
    (err : Option I → I → R) (v : I → R) (i : Option I) (j : I) :
    original u a m err v i (some j) =
      C (err i j) + C (if i = some j then m j else 0)*(X+C u) + C (v j) * C (a i) := by
  change taylor u (C (err i j) + C (if i = some j then m j else 0)*X) +
    (if j ∈ (univ : Finset I) then C (v j) * taylor u (C (a i)) else 0) = _
  rw [if_pos (mem_univ _),map_add,taylor_mul,taylor_C,taylor_C,taylor_X,taylor_C]

theorem determinant [CharP R 2] (u : R) (a : Option I → R) (m : I → R)
    (err : Option I → I → R) (v : I → R) (e : ℕ)
    (size : Fintype.card I = 2*2^e-1) :
    (original u a m err v).det.coeff (2^e-1) =
    (pencil a m err).det.coeff (2^e-1) + u^(2^e)*(a none * ∏ j, m j) := by
  obtain ⟨bd,topEq⟩ := pencilBound a m err
  rw [size] at bd topEq
  rw [original,perturb_det,← RingHom.map_det]
  exact (middle _ u e bd).trans (by rw [topEq])

end NC1.Referee
end

/-! # Counting protocol transcripts and the selector recursion -/
noncomputable section
namespace NC1
open Finset

namespace Transcript
variable {I V J X : Type}

/-- Most recent bit first. A node is indexed by the history so far.
The speaker can only inspect the local view supplied to it. -/
structure Tree (I V : Type) where
  speaker : List Bool → I
  say : I → List Bool → V → Bool
  out : List Bool → Bool

namespace Tree
variable (P : Tree I V) (v : I → V)
def run : ℕ → List Bool
  | 0 => []
  | n+1 =>
    let t := run n
    P.say (P.speaker t) t (v (P.speaker t)) :: t

def checks (i : I) (a : V) : List Bool → Prop
  | [] => True
  | b :: t => checks i a t ∧ (P.speaker t = i → b = P.say i t a)

@[simp] theorem length_run (n : ℕ) : (P.run v n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [run,ih]

theorem unique (t : List Bool) :
    (∀ i, P.checks i (v i) t) ↔ t = P.run v t.length := by
  induction t with
  | nil => simp [checks,run]
  | cons b t ih =>
    simp only [checks, List.length_cons,run,List.cons.injEq]
    constructor
    · intro h
      have he := ih.mp (fun i => (h i).1)
      refine ⟨?_,he⟩
      rw [← he]
      exact (h _).2 rfl
    · rintro ⟨e,he⟩ i
      refine ⟨ih.mpr he i,?_⟩
      intro k
      subst i
      rw [← he] at e
      exact e
end Tree

variable (P : J → Tree I V) (v : J → I → V) (n : ℕ)
def honest (P : J → Tree I V) (v : J → I → V) (n : ℕ) :=
  fun j => (P j).run (v j) n

/-- Arbitrary simultaneous queries (in particular the three shifted
queries). The public output condition is attached to a designated player. -/
def factor (P : J → Tree I V) (v : J → I → V)
    (owner : I) (bad : (J → Bool) → Prop) (t : J → List Bool) (i : I) : Prop :=
  (∀ j, (P j).checks i (v j i) (t j)) ∧ (i = owner → bad (fun j => (P j).out (t j)))

theorem localFactor (v' : J → I → V) (i : I) (hv : ∀ j, v j i = v' j i)
    (owner : I) (bad : (J → Bool) → Prop) (t : J → List Bool) :
    factor P v owner bad t i ↔ factor P v' owner bad t i := by
  unfold factor; simp_rw [hv]

open scoped Classical in
theorem countOnce [Fintype I] (owner : I) (bad : (J → Bool) → Prop)
    (T : Finset (J → List Bool)) (full : honest P v n ∈ T)
    (lens : ∀ t ∈ T, ∀ j, (t j).length = n) :
    (∑ t ∈ T, ∏ i, if factor P v owner bad t i then 1 else 0 : ℕ) =
      if bad (fun j => (P j).out (honest P v n j)) then 1 else 0 := by
  have eq (t) (ht : t ∈ T) (ok : ∀ i ∈ (univ : Finset I), factor P v owner bad t i) :
      t = honest P v n := by
    funext j
    have h := ((P j).unique (v j) (t j)).mp (fun i => (ok i (mem_univ _)).1 j)
    rw [lens t ht j] at h
    exact h
  simp_rw [prod_boole]
  rw [sum_eq_single_of_mem _ full]
  · have iff' : (∀ i ∈ (univ : Finset I), factor P v owner bad (honest P v n) i) ↔
        bad (fun j => (P j).out (honest P v n j)) := by
      constructor
      · exact fun h => (h owner (mem_univ _)).2 rfl
      · intro hb i _
        refine ⟨fun j => ?_,fun _ => hb⟩
        apply ((P j).unique (v j) _).mpr
        rw [lens _ full j]
        rfl
    by_cases ok : bad (fun j => (P j).out (honest P v n j))
    · rw [if_pos (iff'.mpr ok),if_pos ok]
    · rw [if_neg (mt iff'.mp ok), if_neg ok]
  · intro t ht ne
    exact if_neg fun h => ne (eq t ht h)

end Transcript

namespace Selector
variable {R A B L I E Y : Type} [CommRing R]

/-- The selector matrix product minus all collisions with different
selectors is exactly the desired sum of products. -/
theorem correct [Fintype A] [Fintype B] [Fintype L] [Fintype I]
    [DecidableEq A] [DecidableEq B]
    (F G : L → A → B → I → R) (a : A) (v : B) :
    (∑ l, (∑ w, ∏ i, F l a w i) * (∑ b, ∏ i, G l b v i)) -
    (∑ l, ∑ w, ∑ b, if w = v ∧ b = a then 0 else ∏ i, F l a w i * G l b v i) =
    ∑ l, (∏ i, F l a v i) * (∏ i, G l a v i) := by
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro l _
  rw [sum_mul,← sum_sub_distrib]
  have diff (w : B) :
      (∏ i, F l a w i) * (∑ b, ∏ i, G l b v i) -
        (∑ b, if w = v ∧ b = a then 0 else ∏ i, F l a w i * G l b v i) =
        if w = v then (∏ i, F l a w i) * (∏ i, G l a v i) else 0 := by
    rw [mul_sum,← sum_sub_distrib]
    by_cases ew : w = v
    · subst w
      rw [sum_eq_single_of_mem a (mem_univ _)]
      · simp
      · intro b _ nb
        simp [nb,prod_mul_distrib]
    · simp [ew,prod_mul_distrib]
  simp_rw [diff]
  simp

abbrev Words (I E Y : Type) := I → E → Bool → Y
def decode (c : E → Bool) (w : Words I E Y) : Words I E Y :=
  fun i e b => w i e (if b then !(c e) else c e)

theorem involution (c : E → Bool) (w : Words I E Y) :
    decode c (decode c w) = w := by
  funext i e b
  cases b <;> cases he : c e <;> simp [decode,he]

/-- Factor i may miss an arbitrary common set of coordinates in its word. -/
def Omits (i : I) (hidden : E → Bool → Prop) (f : Words I E Y → R) : Prop :=
  ∀ w w', (∀ j e b, ¬ (j = i ∧ hidden e b) → w j e b = w' j e b) → f w = f w'

theorem correctionOmits (i : I) (S : Set E) (c c' : E → Bool)
    (F G : Words I E Y → R)
    (hf : Omits i (fun e b => e ∈ S ∧ b = false) F)
    (hg : Omits i (fun e b => e ∈ S ∧ b = true) G) :
    Omits i (fun e b => e ∈ S ∧ c e ≠ c' e ∧ b = c e)
      (fun w => F (decode c w) * G (decode c' w)) := by
  intro w w' h
  apply congrArg₂ (· * ·)
  · apply hf
    intro j e b visible
    apply h
    rintro ⟨eq,hs,_,hb⟩
    cases b
    · exact visible ⟨eq,hs,rfl⟩
    · cases he : c e <;> simp [he] at hb
  · apply hg
    intro j e b visible
    apply h
    rintro ⟨eq,hs,ne,hb⟩
    cases b
    · exact ne (by simpa using hb.symm)
    · exact visible ⟨eq,hs,rfl⟩

/-- A rounded version of the depth invariant. Only integer operations
are used. This permits a fixed safety margin at every level. -/
def room (M b : ℕ) : ℕ → ℕ
  | 0 => M
  | i+1 => (room M b i - 20 * (21^i*b)) / 4

theorem slack (M b i t : ℕ) (ht : 1 ≤ t) (h : (t+1)*84^i*b ≤ M) :
    t*(21^i*b) ≤ room M b i := by
  induction i generalizing t with
  | zero => simp only [room,pow_zero,one_mul] at *; nlinarith
  | succ i ih =>
    rw [room,Nat.le_div_iff_mul_le (by decide : 0 < 4)]
    have e := ih (84*t+20) (by omega) (by
      rw [pow_succ] at h
      exact le_trans (by
        have nn : 0 ≤ 63 * (84^i*b) := Nat.zero_le _
        nlinarith only [nn]) h)
    rw [pow_succ]
    exact Nat.le_sub_of_add_le (by nlinarith only [e])

end Selector
end NC1
end

/-! # Full binary basis, balancing and integer correlation -/
noncomputable section
namespace NC1
open Finset
abbrev Cube (n : ℕ) := Fin n → Bool

inductive Formula (n : ℕ) where
  | lit (i : Fin n) (neg : Bool)
  | const (b : Bool)
  | gate (op : Bool → Bool → Bool) (l r : Formula n)

namespace Formula
variable {n : ℕ}

def eval : Formula n → Cube n → Bool
  | lit i b, x => xor b (x i)
  | const b, _ => b
  | gate op l r, x => op (l.eval x) (r.eval x)

def leaves : Formula n → ℕ
  | gate _ l r => l.leaves + r.leaves
  | _ => 1

def depth : Formula n → ℕ
  | gate _ l r => max l.depth r.depth + 1
  | _ => 0

theorem basic (f : Formula n) : f.depth < f.leaves := by
  induction f <;> simp only [leaves,depth] <;> omega

/-- Cut off a subtree with more than t and at most 2t leaves. The
two other formulas are the two constant substitutions in its context. -/
theorem cut (t : ℕ) (pos : 1 ≤ t) (f : Formula n) (big : t < f.leaves) :
    ∃ u v w : Formula n, t < u.leaves ∧ u.leaves ≤ 2*t ∧
      v.leaves + u.leaves ≤ f.leaves + 1 ∧ w.leaves + u.leaves ≤ f.leaves + 1 ∧
      ∀ x, f.eval x = if u.eval x then v.eval x else w.eval x := by
  induction f with
  | lit | const => simp only [leaves] at big; omega
  | gate op l r il ir =>
    by_cases hl : t < l.leaves
    · obtain ⟨u,v,w,a,b,c,d,e⟩ := il hl
      refine ⟨u,gate op v r,gate op w r,a,b,?_,?_,?_⟩
      · simp only [leaves]; omega
      · simp only [leaves]; omega
      · intro x; simp only [eval,e x]; split <;> rfl
    by_cases hr : t < r.leaves
    · obtain ⟨u,v,w,a,b,c,d,e⟩ := ir hr
      refine ⟨u,gate op l v,gate op l w,a,b,?_,?_,?_⟩
      · simp only [leaves]; omega
      · simp only [leaves]; omega
      · intro x; simp only [eval,e x]; split <;> rfl
    refine ⟨gate op l r,const true,const false,big,?_,?_,?_,?_⟩
    · simp only [leaves]; omega
    · simp only [leaves]; omega
    · simp only [leaves]; omega
    · intro x
      have test (b : Bool) : b = if b = true then true else false := by cases b <;> rfl
      exact test _

def mux (u v w : Formula n) :=
  gate (· || ·) (gate (· && ·) u v) (gate (fun a b => !a && b) u w)

theorem mux_eval (u v w : Formula n) (x : Cube n) :
    (mux u v w).eval x = if u.eval x then v.eval x else w.eval x := by
  cases he : u.eval x <;> simp [mux,eval,he]

def Cap (n m d : ℕ) :=
  ∀ f : Formula n, f.leaves ≤ m → ∃ g : Formula n, g.depth ≤ d ∧ g.eval = f.eval

theorem step (m d : ℕ) (h : Cap n (4*m/5) d) : Cap n m (d+2) := by
  intro f hf
  by_cases sm : f.leaves ≤ 2
  · exact ⟨f,by have := basic f; omega,rfl⟩
  obtain ⟨u,v,w,a,b,c,e,ev⟩ := cut (f.leaves/3) (by omega) f (by omega)
  obtain ⟨u',du,eu⟩ := h u (by omega)
  obtain ⟨v',dv,ev'⟩ := h v (by omega)
  obtain ⟨w',dw,ew⟩ := h w (by omega)
  refine ⟨mux u' v' w',?_,?_⟩
  · simp only [mux,depth]; omega
  · funext x; rw [mux_eval,eu,ev',ew,ev]

theorem balance (n k : ℕ) : Cap n (2^k) (8*k) := by
  induction k with
  | zero =>
    intro f hf
    exact ⟨f,by have := basic f; simp at *; omega,rfl⟩
  | succ k ih =>
    rw [show 8*(k+1) = 8*k+2+2+2+2 by omega]
    apply step
    apply step
    apply step
    apply step
    intro f hf
    rw [pow_succ] at hf
    exact ih f (by omega)
end Formula

def width (n : ℕ) := n.log2 + 1
def score {n : ℕ} (f g : Cube n → Bool) : ℕ :=
  (∑ x, if f x = g x then (1 : ℤ) else -1).natAbs

/-- The score is the absolute unnormalized signed sum.
Multiplying through by n^a keeps the inequalities exact. -/
def AgainstDepth {n : ℕ} (f : Cube n → Bool) (d a : ℕ) :=
  ∀ g : Formula n, g.depth ≤ d → score f g.eval * n^a ≤ Fintype.card (Cube n)

def Secure {n : ℕ} (f : Cube n → Bool) (a : ℕ) :=
  ∀ g : Formula n, g.leaves ≤ n^a ∨ g.depth ≤ a * width n →
    score f g.eval * n^a ≤ Fintype.card (Cube n)

theorem convertDepth {n a d e : ℕ} {f : Cube n → Bool}
    (h : AgainstDepth f d e) (hn : 1 ≤ n) (ha : a ≤ e)
    (hd : 8*(a*width n) ≤ d) : Secure f a := by
  have helper (g : Formula n) (bound : g.depth ≤ d) :
      score f g.eval * n^a ≤ Fintype.card (Cube n) :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn ha)).trans (h g bound)
  intro g hg
  rcases hg with size | dep
  · have lt : n < 2^width n := Nat.lt_log2_self
    have hsize : g.leaves ≤ 2^(a * width n) := by
      rw [Nat.mul_comm a,pow_mul]
      exact size.trans (Nat.pow_le_pow_left lt.le _)
    obtain ⟨u,du,eu⟩ := Formula.balance n _ g hsize
    rw [← eu]
    exact helper u (du.trans hd)
  · exact helper g (by omega)

theorem noExact {n a : ℕ} {f : Cube n → Bool} (h : Secure f a)
    (big : 1 < n) (pos : 0 < a) (g : Formula n)
    (small : g.leaves ≤ n^a ∨ g.depth ≤ a*width n) : g.eval ≠ f := by
  intro e
  have bound := h g small
  rw [e] at bound
  have eq : score f f = Fintype.card (Cube n) := by simp [score]
  rw [eq] at bound
  have gt := Nat.pow_lt_pow_right big pos
  rw [pow_zero] at gt
  have strict := Nat.mul_lt_mul_of_pos_left gt (Fintype.card_pos (α := Cube n))
  rw [mul_one] at strict
  omega
end NC1
end

/-! # The finite short diagonal, proved by a rational product potential -/
noncomputable section
namespace NC1.Diagonal
open Finset

/-- A depth-b formula can be padded using projection gates. -/
def family (n : ℕ) : ℕ → Finset (Cube n → Bool)
  | 0 => (univ : Finset (Option (Fin n) × Bool)).image
      (fun p x => match p.1 with | none => p.2 | some i => xor p.2 (x i))
  | b+1 => (univ ×ˢ (family n b ×ˢ family n b)).image
      (fun (p : (Bool → Bool → Bool) × (Cube n → Bool) × (Cube n → Bool)) x =>
        p.1 (p.2.1 x) (p.2.2 x))

theorem included {n : ℕ} (b : ℕ) (f : Formula n) (h : f.depth ≤ b) : f.eval ∈ family n b := by
  induction b generalizing f with
  | zero =>
    rw [family]
    cases f with
    | lit i v => exact mem_image.mpr ⟨(some i,v),mem_univ _,rfl⟩
    | const v => exact mem_image.mpr ⟨(none,v),mem_univ _,rfl⟩
    | gate => simp [Formula.depth] at h
  | succ b ih =>
    rw [family]
    apply mem_image.mpr
    by_cases lo : f.depth ≤ b
    · have e := ih f lo
      exact ⟨(fun x _ => x,f.eval,f.eval),mem_product.mpr
        ⟨mem_univ _,mem_product.mpr ⟨e,e⟩⟩,rfl⟩
    cases f with
    | lit | const => simp [Formula.depth] at lo
    | gate op a c =>
      simp only [Formula.depth] at h
      exact ⟨(op,a.eval,c.eval),mem_product.mpr ⟨mem_univ _,mem_product.mpr
        ⟨ih a (by omega),ih c (by omega)⟩⟩,rfl⟩

theorem count (n b : ℕ) : (family n b).card * 16 ≤ 2^((n+5)*2^b) := by
  induction b with
  | zero =>
    rw [family]
    refine (Nat.mul_le_mul_right _ card_image_le).trans ?_
    simp only [card_univ,Fintype.card_prod,Fintype.card_option,Fintype.card_fin,
      Fintype.card_bool,pow_zero,mul_one,pow_add]
    have p : n+1 ≤ 2^n := Nat.lt_two_pow_self
    omega
  | succ b ih =>
    rw [family]
    refine (Nat.mul_le_mul_right _ card_image_le).trans ?_
    rw [card_product,card_product, card_univ,Fintype.card_fun,Fintype.card_fun,
      Fintype.card_bool,pow_succ 2 b,← mul_assoc (n+5),pow_mul 2 ((n+5)*2^b)]
    calc
      _ = ((family n b).card * 16)^2 := by ring
      _ ≤ _ := Nat.pow_le_pow_left ih _

section Potential
variable {X : Type} [Fintype X] [DecidableEq X]

def weight (t : ℚ) (a b : Bool) := if a = b then 1+t else 1-t
def pot (t : ℚ) (f g : X → Bool) := ∏ x, weight t (f x) (g x)

theorem mass (t : ℚ) (g : X → Bool) :
    (∑ f : X → Bool, pot t f g) = 2^Fintype.card X := by
  have h := prod_univ_sum (fun _ : X => (univ : Finset Bool))
      (fun i j => weight t j (g i))
  have a (i : X) : (∑ b, weight t b (g i)) = 2 := by
    rw [Fintype.sum_bool]
    cases g i <;> simp [weight] <;> ring
  simp_rw [a] at h
  rw [Fintype.piFinset_univ] at h
  simpa [pot] using h.symm

theorem existsTable (t : ℚ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (S : Finset (X → Bool)) (k : ℕ) (small : 2*S.card < 2^(3*k)) :
    ∃ f : X → Bool, ∀ g ∈ S, pot t f g < 2^(3*k) ∧ pot (-t) f g < 2^(3*k) := by
  let F := fun (f g : X → Bool) => pot t f g + pot (-t) f g
  have low : (∑ f, ∑ g ∈ S, F f g) < ∑ _f : X → Bool, (2:ℚ)^(3*k) := by
    rw [sum_comm]
    unfold F
    simp_rw [sum_add_distrib,mass]
    simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_bool,nsmul_eq_mul,
      Nat.cast_pow,Nat.cast_ofNat]
    have h : (2:ℚ)*S.card < 2^(3*k) := by exact_mod_cast small
    nlinarith only [mul_lt_mul_of_pos_left h (by positivity : (0:ℚ)<2^Fintype.card X)]
  obtain ⟨f,_,hf⟩ := exists_lt_of_sum_lt low
  refine ⟨f,?_⟩
  intro g hg
  have pos (a : ℚ) (ha : -1 ≤ a) (ha' : a ≤ 1) (u : X → Bool) : 0 ≤ pot a f u := by
    apply prod_nonneg
    intro x _
    unfold weight
    split <;> linarith
  have h1 := pos t (by linarith) ht'
  have h2 := pos (-t) (by linarith) (by linarith)
  have z : F f g < 2^(3*k) :=
    lt_of_le_of_lt (single_le_sum (f := F f) (fun a _ => add_nonneg (h1 a) (h2 a)) hg) hf
  unfold F at z
  constructor <;> linarith [h1 g,h2 g]

end Potential

theorem penalty {a b k z : ℕ} (hz : 0 < z) (n : a+b = 32*z^2*k)
    (gap : b+32*z*k ≤ a) :
    let t : ℚ := 1/(8*z)
    2^(3*k) ≤ (1+t)^a * (1-t)^b := by
  let t : ℚ := 1/(8*z)
  have p : 0 < (z : ℚ) := by exact_mod_cast hz
  have ge : (1:ℚ) ≤ z := by exact_mod_cast hz
  have t0 : 0 ≤ t := by unfold t; positivity
  have t1 : t ≤ 1 := (div_le_iff₀ (by positivity : 0 < 8*(z:ℚ))).mpr (by linarith)
  have h0 : 0 ≤ 1-t^2 := by nlinarith
  have h1 : 1-t^2 ≤ 1 := by nlinarith
  have up : (2:ℚ) ≤ (1+t)^(8*z) := by
    have e := one_add_mul_le_pow (show -2 ≤ t by linarith) (8*z)
    refine le_trans ?_ e
    push_cast
    unfold t
    field_simp
    nlinarith
  have down : (1:ℚ)/2 ≤ (1-t^2)^(32*z^2) := by
    rw [sub_eq_add_neg]
    refine le_trans ?_ (one_add_mul_le_pow (show -2 ≤ -(t^2) by linarith) _)
    push_cast
    unfold t
    field_simp
    nlinarith
  have left : (2:ℚ)^(4*k) ≤ (1+t)^(a-b) := calc
    _ ≤ ((1+t)^(8*z))^(4*k) := pow_le_pow_left₀ (by norm_num) up _
    _ ≤ _ := by
      rw [← pow_mul]
      apply pow_le_pow_right₀ (by linarith)
      rw [show 8*z*(4*k) = 32*z*k by ring]
      omega
  have right : ((1:ℚ)/2)^k ≤ (1-t^2)^b := calc
    _ ≤ ((1-t^2)^(32*z^2))^k := pow_le_pow_left₀ (by norm_num) down k
    _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_of_le_one h0 h1 (by omega)
  change (2:ℚ)^(3*k) ≤ (1+t)^a*(1-t)^b
  calc
    _ = (2:ℚ)^(4*k)*(1/2)^k := by rw [pow_mul,pow_mul,← mul_pow]; norm_num
    _ ≤ (1+t)^(a-b)*(1-t^2)^b := mul_le_mul left right (by positivity) (by positivity)
    _ = _ := by
      rw [show 1-t^2 = (1+t)*(1-t) by ring,mul_pow,← mul_assoc,← pow_add,
        Nat.sub_add_cancel (by omega)]


theorem sizeEnough (b : ℕ) (hb : 2 ≤ b) :
    2*(family (10*b) b).card < 2^(3*2^(8*b-5)) := by
  have cap : 10*b+5 ≤ 2^(7*b-5) := by
    induction b, hb using Nat.le_induction with
    | base => decide
    | succ i hi ih =>
      rw [show 7*(i+1)-5=7*i-5+7 by omega,pow_add]
      omega
  have ec : (10*b+5)*2^b ≤ 2^(8*b-5) := by
    have e := Nat.mul_le_mul_right (2^b) cap
    rwa [← pow_add,show 7*b-5+b=8*b-5 by omega] at e
  have bound := count (10*b) b
  have less := Nat.pow_lt_pow_right (a := 2) (m := (10*b+5)*2^b)
    (n := 3*2^(8*b-5)) (by decide) (by
      have h : 0 < 2^(8*b-5) := by positivity
      omega)
  omega

/-- The precise diagonal in the reconstruction. No concentration
inequality is imported. The score here is the absolute signed sum. -/
theorem short (b : ℕ) (hb : 2 ≤ b) :
    ∃ f : Cube (10*b) → Bool, ∀ g : Formula (10*b), g.depth ≤ b →
      score f g.eval * 2^b ≤ Fintype.card (Cube (10*b)) := by
  let z := 2^b
  let k := 2^(8*b-5)
  let t : ℚ := 1/(8*z)
  have hz : 0 < z := by unfold z; positivity
  have ge : (1:ℚ) ≤ z := by exact_mod_cast hz
  have ht : t ≤ 1 := (div_le_iff₀ (by positivity : 0 < 8*(z:ℚ))).mpr (by linarith)
  obtain ⟨f,hf⟩ := existsTable t (by unfold t; positivity) ht _ k (sizeEnough b hb)
  refine ⟨f,?_⟩
  intro g dg
  obtain ⟨plus,minus⟩ := hf _ (included b g dg)
  let a := (univ.filter (fun x => f x = g.eval x)).card
  let c := (univ.filter (fun x => ¬ f x = g.eval x)).card
  have p (r : ℚ) : pot r f g.eval = (1+r)^a * (1-r)^c := by
    unfold pot weight
    rw [prod_ite,prod_const,prod_const]
  rw [p] at plus minus
  rw [show 1 + -t = 1 - t by ring,sub_neg_eq_add,mul_comm] at minus
  have total : a+c = Fintype.card (Cube (10*b)) :=
    (card_filter_add_card_filter_not (s := univ) (fun x => f x = g.eval x)).trans card_univ
  have size : Fintype.card (Cube (10*b)) = 32*z^2*k := by
    unfold Cube z k
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,← pow_mul,
      show 32 = 2^5 by decide,← pow_add,← pow_add]
    congr 1
    omega
  have ac : a < c+32*z*k := by
    by_contra! bad
    exact (not_le_of_gt plus) (penalty hz (total.trans size) bad)
  have ca : c < a+32*z*k := by
    by_contra! bad
    exact (not_le_of_gt minus) (penalty hz ((Nat.add_comm c a).trans (total.trans size)) bad)
  have sc : score f g.eval = ((a : ℤ) - c).natAbs := by
    unfold score
    rw [sum_ite,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    change ((a:ℤ)*1 + (c:ℤ)*(-1)).natAbs = _
    ring_nf
  rw [size]
  calc
    _ ≤ (32*z*k)*z := Nat.mul_le_mul_right z (by rw [sc]; omega)
    _ = _ := by ring
end NC1.Diagonal
end

/-! # Padding by unused variables -/
noncomputable section
namespace NC1
open Finset
namespace Formula
variable {m n : ℕ}

def embed (ρ : Fin n → Fin m ⊕ Bool) (x : Cube m) : Cube n :=
  fun i => Sum.elim x id (ρ i)

theorem fixBits (g : Formula n) (ρ : Fin n → Fin m ⊕ Bool) :
    ∃ h : Formula m, h.depth ≤ g.depth ∧ ∀ x, h.eval x = g.eval (embed ρ x) := by
  induction g with
  | const b => exact ⟨const b,le_rfl,fun _ => rfl⟩
  | lit i b =>
    cases he : ρ i with
    | inl j => exact ⟨lit j b,le_rfl,fun x => by simp [eval,embed,he]⟩
    | inr v => exact ⟨const (xor b v),le_rfl,fun x => by simp [eval,embed,he]⟩
  | gate op a b ha hb =>
    obtain ⟨c,hc,e⟩ := ha
    obtain ⟨d,hd,e'⟩ := hb
    refine ⟨gate op c d,?_,?_⟩
    · simp only [depth]; omega
    · intro x; simp only [eval,e,e']
end Formula

def Tiny {n : ℕ} (f : Cube n → Bool) (d q : ℕ) :=
  ∀ g : Formula n, g.depth ≤ d → score f g.eval * q ≤ Fintype.card (Cube n)

private theorem triangle {I : Type} (s : Finset I) (f : I → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- A bijective parametrization by data and padding bits. For every
fixed padding, input positions become variables or constants. -/
theorem padding {m n : ℕ} {Y : Type} [Fintype Y]
    (E : Y × Cube m ≃ Cube n) (ρ : Y → Fin n → Fin m ⊕ Bool)
    (fixes : ∀ y x, E (y,x) = Formula.embed (ρ y) x)
    (f : Cube m → Bool) (padded : Cube n → Bool) (same : ∀ y x, padded (E (y,x)) = f x)
    {d q : ℕ} (hard : Tiny f d q) : Tiny padded d q := by
  intro g hg
  let t := fun x => if padded x = g.eval x then (1:ℤ) else -1
  have e : score padded g.eval = (∑ y, ∑ x, t (E (y,x))).natAbs := by
    change (∑ x, t x).natAbs = _
    rw [← Equiv.sum_comp E t,Fintype.sum_prod_type]
  rw [e]
  calc
    _ ≤ (∑ y, (∑ x, t (E (y,x))).natAbs)*q := Nat.mul_le_mul_right _ (triangle _ _)
    _ = ∑ y, (∑ x, t (E (y,x))).natAbs*q := sum_mul _ _ _
    _ ≤ ∑ _ : Y, Fintype.card (Cube m) := by
      apply sum_le_sum
      intro y _
      obtain ⟨h,hh,ev⟩ := g.fixBits (ρ y)
      have eq (x) : g.eval (E (y,x)) = h.eval x := by rw [ev,fixes]
      unfold t
      simp_rw [same,eq]
      exact hard h (hh.trans hg)
    _ = Fintype.card (Cube n) := by
      rw [← Fintype.card_congr E,Fintype.card_prod,sum_const,card_univ,smul_eq_mul]

/-- The short diagonal with arbitrary padding, in exactly the form
needed by Inputs.diagonal once its parameters have been checked. -/
theorem paddedShort {n b d a : ℕ} {Y : Type} [Fintype Y]
    (E : Y × Cube (10*b) ≃ Cube n) (ρ : Y → Fin n → Fin (10*b) ⊕ Bool)
    (fixes : ∀ y x, E (y,x) = Formula.embed (ρ y) x)
    (hb : 2 ≤ b) (hd : d ≤ b) (ha : n^a ≤ 2^b) :
    ∃ f : Cube (10*b) → Bool,
      AgainstDepth (fun x => f (E.symm x).2) d a := by
  obtain ⟨f,h⟩ := Diagonal.short b hb
  let g : Cube n → Bool := fun x => f (E.symm x).2
  have hg := padding E ρ fixes f g (by intro y x; simp [g]) (d := b) (q := 2^b) h
  exact ⟨f,fun p hp => (Nat.mul_le_mul_left _ ha).trans (hg p (hp.trans hd))⟩

namespace Diagonal

/-- Scan the supplied order and return the first passing table. All tests
in the scan range over a specified finite set of Boolean functions. -/
def findTable (b : ℕ) : List (Cube (10*b) → Bool) → (Cube (10*b) → Bool)
  | [] => fun _ => false
  | f :: l =>
    if ∀ g ∈ family (10*b) b, score f g * 2^b ≤ Fintype.card (Cube (10*b))
    then f else findTable b l

theorem findSpec (b : ℕ) (hb : 2 ≤ b)
    (l : List (Cube (10*b) → Bool)) (full : ∀ f, f ∈ l) :
    Tiny (findTable b l) b (2^b) := by
  let ok := fun f : Cube (10*b) → Bool =>
    ∀ g ∈ family (10*b) b, score f g * 2^b ≤ Fintype.card (Cube (10*b))
  have repr (j : ℕ) (g : Cube (10*b) → Bool) (hg : g ∈ family (10*b) j) :
      ∃ p : Formula (10*b), p.depth ≤ j ∧ p.eval = g := by
    induction j generalizing g with
    | zero =>
      rw [family] at hg
      obtain ⟨⟨i,v⟩,_,rfl⟩ := mem_image.mp hg
      cases i with
      | none => exact ⟨.const v,le_rfl,rfl⟩
      | some k => exact ⟨.lit k v,le_rfl,rfl⟩
    | succ j ih =>
      rw [family] at hg
      obtain ⟨⟨op,a,c⟩,h,rfl⟩ := mem_image.mp hg
      obtain ⟨ha,hc⟩ := mem_product.mp (mem_product.mp h).2
      obtain ⟨u,hu,eu⟩ := ih a ha
      obtain ⟨v,hv,ev⟩ := ih c hc
      refine ⟨.gate op u v,by simp only [Formula.depth]; omega,?_⟩
      subst a; subst c; rfl
  have ex : ∃ f ∈ l, ok f := by
    obtain ⟨f,h⟩ := short b hb
    refine ⟨f,full f,?_⟩
    intro g hg
    obtain ⟨p,hp,rfl⟩ := repr _ _ hg
    exact h p hp
  clear full
  have win : ok (findTable b l) := by
    induction l with
    | nil => simp at ex
    | cons f l ih =>
      rw [findTable]
      split
      next yes => exact yes
      next no =>
        apply ih
        obtain ⟨g,hg,good⟩ := ex
        rcases List.mem_cons.mp hg with e|e
        · subst g; exact (no good).elim
        · exact ⟨g,e,good⟩
  exact fun p hp => win p.eval (included _ _ hp)

/-- The short target is a padded output of a full search. This hypothesis
specifies its construction and the numerical room, without assuming hardness. -/
def Source {n : ℕ} (target : Cube n → Bool) (d a : ℕ) : Prop :=
  ∃ b : ℕ, 2 ≤ b ∧ d ≤ b ∧ n^a ≤ 2^b ∧
    ∃ l : List (Cube (10*b) → Bool), (∀ f, f ∈ l) ∧
    ∃ k : ℕ, ∃ E : Cube k × Cube (10*b) ≃ Cube n,
    ∃ ρ : Cube k → Fin n → Fin (10*b) ⊕ Bool,
    (∀ y x, E (y,x) = Formula.embed (ρ y) x) ∧
    (∀ y x, target (E (y,x)) = findTable b l x)

theorem sourceHard {n d a : ℕ} {target : Cube n → Bool}
    (source : Source target d a) : AgainstDepth target d a := by
  obtain ⟨b,hb,hd,ha,l,full,k,E,ρ,fixes,same⟩ := source
  have h := padding E ρ fixes _ _ same (findSpec b hb l full)
  exact fun g hg => (Nat.mul_le_mul_left _ ha).trans (h g (hg.trans hd))

end Diagonal

end NC1
end

/-! # Tagged lengths. The values a and b may vary arbitrarily with h. -/
namespace NC1
structure Schedule where
  a : ℕ → ℕ
  b : ℕ → ℕ
  C : ℕ
  J : ℕ
  last : ℕ → ℕ
  start : ℕ

namespace Schedule
variable (S : Schedule)
def N (h i : ℕ) : ℕ :=
  if i = 0 then 2*(2^S.a h+h)
  else 2*(2^(S.J*S.b h)+h*2^(S.C*S.b h)+i)+1

def Fits : Prop := 0 < S.J ∧ ∀ h ≥ S.start, h < 2^S.a h ∧
  S.last h < 2^(S.C*S.b h) ∧ h*2^(S.C*S.b h)+S.last h < 2^(S.J*S.b h)

theorem lower (h i : ℕ) : h ≤ S.N h i := by
  unfold N
  split
  · have : 0 < 2^S.a h := by positivity
    omega
  · have pt : 0 < 2^(S.J*S.b h) := by positivity
    have pos : 0 < 2^(S.C*S.b h) := by positivity
    have : h ≤ h*2^(S.C*S.b h) := Nat.le_mul_of_pos_right h pos
    omega

theorem leading {a b x y : ℕ} (hx : x < 2^a) (hy : y < 2^b)
    (eq : 2^a + x = 2^b + y) : a = b ∧ x = y := by
  have lt {a b : ℕ} (h : a < b) : 2^a * 2 ≤ 2^b := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) h
  rcases lt_trichotomy a b with h|h|h
  · have := lt h; omega
  · subst b; omega
  · have := lt h; omega

theorem unique (fit : S.Fits) {h k i j : ℕ}
    (hs : S.start ≤ h) (ks : S.start ≤ k) (hi : i ≤ S.last h) (kj : j ≤ S.last k)
    (eq : S.N h i = S.N k j) : h = k ∧ i = j := by
  obtain ⟨p,f⟩ := fit
  obtain ⟨ha,hb,hc⟩ := f h hs
  obtain ⟨ka,kb,kc⟩ := f k ks
  unfold N at eq
  split at eq <;> split at eq
  · have hh := leading ha ka (by omega)
    omega
  · omega
  · omega
  · obtain ⟨top,rest⟩ := leading
      (show h*2^(S.C*S.b h)+i < 2^(S.J*S.b h) by omega)
      (show k*2^(S.C*S.b k)+j < 2^(S.J*S.b k) by omega) (by omega)
    have e := Nat.eq_of_mul_eq_mul_left p top
    rw [e] at hb rest
    have lower {x y m : ℕ} (hx : x < y) : x*m + m ≤ y*m := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hx
    rcases lt_trichotomy h k with lt|e'|lt
    · have := lower (m := 2^(S.C*S.b k)) lt; omega
    · subst h; omega
    · have := lower (m := 2^(S.C*S.b k)) lt; omega
end Schedule
end NC1

/-!
# Polynomial suffix checker

Round indices count down. An arbitrary state records the starting point
and the previous coins. No independence of the proposed descriptions
from the witness is required. They must be fixed before the next coin.
-/
noncomputable section
namespace NC1.Checker
open Finset Polynomial
variable {K Z : Type} [Field K] [Fintype K] [DecidableEq K]

theorem collisions (p q : K[X]) {s : ℕ} (hp : p.natDegree ≤ s)
    (hq : q.natDegree ≤ s) (ne : p ≠ q) :
    (∑ x : K, if p.eval x = q.eval x then 1 else 0 : ℕ) ≤ s := by
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  have nz := sub_ne_zero.mpr ne
  have h : univ.filter (fun x => p.eval x = q.eval x) ⊆ (p-q).roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, mem_roots nz, IsRoot.def, eval_sub, sub_eq_zero]
    exact (mem_filter.mp hx).2
  exact (card_le_card h).trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans ((natDegree_sub_le p q).trans (max_le hp hq))))

structure Game (K Z : Type) [Field K] where
  truth : ℕ → Z → K
  claim : ℕ → Z → K
  line : ℕ → Z → K[X]
  guess : ℕ → Z → K[X]
  op : ℕ → Z → K → K → K
  next : ℕ → Z → K → Z

namespace Game
variable (G : Game K Z)

structure Rules (s : ℕ) : Prop where
  left : ∀ j z, (G.line j z).natDegree ≤ s
  right : ∀ j z, (G.guess j z).natDegree ≤ s
  step : ∀ j z, G.truth (j+1) z = G.op j z ((G.line j z).eval 0) ((G.line j z).eval 1)
  along : ∀ j z x, G.truth j (G.next j z x) = (G.line j z).eval x

def localValue (j : ℕ) (z : Z) :=
  G.op j z ((G.guess j z).eval 0) ((G.guess j z).eval 1)

def passes : ℕ → Z → (ℕ → K) → Prop
  | 0, z, _ => G.claim 0 z = G.truth 0 z
  | j+1, z, c => G.claim (j+1) z = G.localValue j z ∧
      G.claim j (G.next j z (c 0)) = (G.guess j z).eval (c 0) ∧
      passes j (G.next j z (c 0)) (fun i => c (i+1))

/-- Exact count by branching on the first field coin. -/
def count : ℕ → Z → ℕ
  | 0, z => if G.claim 0 z = G.truth 0 z then 1 else 0
  | j+1, z => if G.claim (j+1) z = G.localValue j z then
      ∑ x : K, if G.claim j (G.next j z x) = (G.guess j z).eval x
        then count j (G.next j z x) else 0
    else 0

theorem bound (n : ℕ) (z : Z) : G.count n z ≤ Fintype.card K ^ n := by
  induction n generalizing z with
  | zero => simp only [count, pow_zero]; split <;> omega
  | succ j ih =>
    rw [count, pow_succ']
    split
    · calc
        _ ≤ ∑ _x : K, Fintype.card K ^ j := by
          apply sum_le_sum
          intro x _
          split
          · apply ih
          · exact Nat.zero_le _
        _ = _ := by simp
    · exact Nat.zero_le _


def push (x : K) (c : ℕ → K) : ℕ → K
  | 0 => x
  | i+1 => c i

/-- Sum over all length-n strings with the unused tail set to zero. -/
def total : ℕ → ((ℕ → K) → ℕ) → ℕ
  | 0, f => f (fun _ => 0)
  | n+1, f => ∑ x : K, total n (fun c => f (push x c))

omit [DecidableEq K] in
theorem uniform (n v : ℕ) :
    total n (fun _ : ℕ → K => v) = Fintype.card K ^ n * v := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,pow_succ']
    simp only [ih,sum_const,card_univ,smul_eq_mul,mul_assoc]

open scoped Classical in
theorem exactCount (n : ℕ) (z : Z) :
    total n (fun c => if G.passes n z c then 1 else 0) = G.count n z := by
  induction n generalizing z with
  | zero => by_cases h : G.claim 0 z = G.truth 0 z <;> simp [total,passes,count,h]
  | succ n ih =>
    rw [total,count]
    split
    next h =>
      apply sum_congr rfl
      intro x _
      by_cases test : G.claim n (G.next n z x) = (G.guess n z).eval x
      · simpa only [passes,push,h,test,true_and,if_true] using
          (show total n (fun c => if G.passes (n+1) z (push x c) then 1 else 0) =
            G.count n (G.next n z x) by
              simp only [passes,push,h,test,true_and]
              exact ih _)
      · simp only [passes,push,h,test,true_and,false_and,if_false,uniform,mul_zero]
    next h =>
      simp only [passes,h,false_and,if_false,uniform,mul_zero,sum_const_zero]

omit [Fintype K] [DecidableEq K] in
theorem complete {s : ℕ} (h : G.Rules s)
    (truthful : ∀ j z, G.claim j z = G.truth j z)
    (honest : ∀ j z, G.guess j z = G.line j z)
    (n : ℕ) (z : Z) (c : ℕ → K) : G.passes n z c := by
  induction n generalizing z c with
  | zero => exact truthful 0 z
  | succ j ih =>
    rw [passes, truthful, h.step, localValue, honest, truthful, h.along]
    exact ⟨rfl,rfl,ih _ _⟩

/-- A wrong value passes on at most n*s / |K| of the uniform coin strings.
No division or rounding convention is needed. -/
theorem sound {s : ℕ} (h : G.Rules s) (n : ℕ) (z : Z)
    (bad : G.claim n z ≠ G.truth n z) :
    Fintype.card K * G.count n z ≤ n * s * Fintype.card K ^ n := by
  induction n generalizing z with
  | zero => simp [count,bad]
  | succ j ih =>
    let q := Fintype.card K
    rw [count]
    split
    next test =>
      have ne : G.guess j z ≠ G.line j z := by
        intro he
        apply bad
        rw [test,localValue,he,h.step]
      have hc := collisions _ _ (h.right j z) (h.left j z) ne
      let err := fun x => if (G.guess j z).eval x = (G.line j z).eval x then 1 else (0 : ℕ)
      rw [mul_sum]
      calc
        _ ≤ ∑ x : K, (j*s*q^j + err x * (q*q^j)) := by
          apply sum_le_sum
          intro x _
          split
          next ok =>
            by_cases eq : (G.guess j z).eval x = (G.line j z).eval x
            · have hb := Nat.mul_le_mul_left q (G.bound j (G.next j z x))
              simpa only [err, if_pos eq, one_mul] using
                (hb.trans (Nat.le_add_left _ (j*s*q^j)))
            · have wrong : G.claim j (G.next j z x) ≠ G.truth j (G.next j z x) := by
                rw [ok,h.along]; exact eq
              exact (ih _ wrong).trans (Nat.le_add_right _ _)
          next => simp
        _ = q * (j*s*q^j) + (∑ x : K, err x)*(q*q^j) := by
          rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, sum_mul]
        _ ≤ q * (j*s*q^j) + s*(q*q^j) := Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _
        _ = _ := by change _ = (j+1)*s*q^(j+1); rw [pow_succ]; ring
    next => simp

/-- An interface to the sampler. Only the implication from a distinguishing
test to a small witness is assumed. -/
theorem sampled {s : ℕ} (h : G.Rules s) (n : ℕ) (z : Z)
    (large : 2*n*s ≤ Fintype.card K)
    (samples : Set (ℕ → K)) (all : ∀ c ∈ samples, G.passes n z c)
    (wDepth cap : ℕ) (hard : cap < wDepth)
    (reconstruct : (∀ c ∈ samples, G.passes n z c) →
      2 * G.count n z ≤ Fintype.card K ^ n → wDepth ≤ cap) :
    G.claim n z = G.truth n z := by
  by_contra wrong
  apply (Nat.not_le_of_gt hard)
  apply reconstruct all
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := K))
  calc
    _ = 2 * (Fintype.card K * G.count n z) := by ring
    _ ≤ 2 * (n*s*Fintype.card K ^ n) := Nat.mul_le_mul_left _ (G.sound h n z wrong)
    _ = (2*n*s)*Fintype.card K ^ n := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ large

end Game
end NC1.Checker
end

/-! # Finite rational averaging, XOR amplification and the hybrid argument -/
noncomputable section
namespace NC1.Average
open Finset
variable {X Y : Type} [Fintype X] [Fintype Y]

structure Law (X : Type) [Fintype X] where
  w : X → ℚ
  pos : ∀ x, 0 ≤ w x
  mass : ∑ x, w x = 1

def avg (u : Law X) (f : X → ℚ) := ∑ x, u.w x * f x

theorem bounded (u : Law X) {f : X → ℚ} {b : ℚ}
    (h : ∀ x, |f x| ≤ b) : |avg u f| ≤ b := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x, u.w x * b := by
      apply sum_le_sum
      intro x _
      rw [abs_mul,abs_of_nonneg (u.pos x)]
      exact mul_le_mul_of_nonneg_left (h x) (u.pos x)
    _ = b := by rw [← sum_mul,u.mass,one_mul]

theorem swap (u : Law X) (v : Law Y) (f : X → Y → ℚ) :
    avg u (fun x => avg v (f x)) = avg v (fun y => avg u (fun x => f x y)) := by
  unfold avg
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  ring

def iid (u : Law X) : ℕ → (List X → ℚ) → ℚ
  | 0, f => f []
  | n+1, f => avg u fun x => iid u n (fun l => f (x::l))

theorem boundedIID (u : Law X) (n : ℕ) (f : List X → ℚ) (b : ℚ)
    (h : ∀ l, l.length = n → |f l| ≤ b) : |iid u n f| ≤ b := by
  induction n generalizing f with
  | zero => exact h [] rfl
  | succ n ih =>
    rw [iid]
    apply bounded
    intro x
    apply ih
    exact fun l hl => h (x::l) (by simp [hl])

theorem pull (u : Law X) (v : Law Y) (n : ℕ) (f : Y → List X → ℚ) :
    avg v (fun y => iid u n (f y)) = iid u n (fun l => avg v (fun y => f y l)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [iid]
    rw [swap v u]
    exact congrArg (avg u) (funext fun x => ih (fun y l => f y (x::l)))

/-- The function f stands for the product of the prediction sign and
the target signs. Every one-block restriction has small advantage on h. -/
theorem xorBound (u h r : Law X) (p η : ℚ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (he : 0 ≤ η) (mix : ∀ x, u.w x = p*h.w x + (1-p)*r.w x)
    (n : ℕ) (f : List X → ℚ)
    (unit : ∀ l, l.length = n → |f l| ≤ 1)
    (hard : ∀ a b : List X, a.length + b.length + 1 = n →
      |avg h (fun x => f (a ++ x::b))| ≤ η) :
    |iid u n f| ≤ η + (1-p)^n := by
  have q : 0 ≤ 1-p := by linarith
  induction n generalizing f with
  | zero =>
    rw [iid,pow_zero]
    exact (unit [] rfl).trans (by linarith)
  | succ n ih =>
    let g := fun x => iid u n (fun l => f (x::l))
    have head : |avg h g| ≤ η := by
      unfold g
      rw [pull u h n (fun x l => f (x::l))]
      apply boundedIID
      exact fun l hl => hard [] l (by simp [hl])
    have tail : |avg r g| ≤ η+(1-p)^n := by
      apply bounded
      intro x
      apply ih
      · intro l hl; exact unit _ (by simp [hl])
      · intro a b hab; exact hard (x::a) b (by simp only [List.length_cons]; omega)
    have eq : iid u (n+1) f = p*avg h g + (1-p)*avg r g := by
      change avg u g = _
      unfold avg
      rw [mul_sum,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      rw [mix]; ring
    rw [eq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonneg q]
    calc
      _ ≤ p*η + (1-p)*(η+(1-p)^n) := add_le_add
        (mul_le_mul_of_nonneg_left head hp) (mul_le_mul_of_nonneg_left tail q)
      _ ≤ _ := by rw [pow_succ]; nlinarith [mul_nonneg hp he]

/-- A dominated probability measure gives the required residual law. -/
theorem residual (u h : Law X) (p : ℚ) (hp : p < 1)
    (dom : ∀ x, p*h.w x ≤ u.w x) :
    ∃ r : Law X, ∀ x, u.w x = p*h.w x + (1-p)*r.w x := by
  have q : 0 < 1-p := by linarith
  let w := fun x => (u.w x-p*h.w x)/(1-p)
  have mw : ∑ x, w x = 1 := by
    unfold w
    rw [← sum_div,sum_sub_distrib,← mul_sum,u.mass,h.mass,mul_one,div_self q.ne']
  refine ⟨⟨w,fun x => div_nonneg (sub_nonneg.mpr (dom x)) q.le,mw⟩,?_⟩
  intro x
  change u.w x = p*h.w x + (1-p)*((u.w x-p*h.w x)/(1-p))
  rw [mul_div_cancel₀ _ q.ne']
  ring

/-- Nisan--Wigderson bit substitution. The two fixed-bit tests have
predictions in {0,1}, represented by rationals. -/
def sign (b : Bool) : ℚ := if b then -1 else 1
def bit (b : Bool) : ℚ := if b then 1 else 0

theorem pointGap (b a c : Bool) :
    4 * (bit (if b then c else a) - (bit a + bit c)/2) =
      sign b * sign c - sign b * sign a := by
  cases b <;> cases a <;> cases c <;> norm_num [sign,bit]

theorem hybrid (p : ℕ → ℚ) (n : ℕ) (ε : ℚ) (h : |p n - p 0| > n*ε) :
    ∃ j < n, |p (j+1) - p j| > ε := by
  by_contra! each
  apply (not_le.mpr h)
  clear h
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun j hj => each j (by omega))
    have last := each n (by omega)
    rw [show p (n+1)-p 0 = (p (n+1)-p n)+(p n-p 0) by ring]
    refine (abs_add_le _ _).trans ?_
    push_cast
    linarith

theorem predict (u : Law X) (b a c : X → Bool) (ε : ℚ)
    (big : ε < |avg u (fun x =>
      bit (if b x then c x else a x) - (bit (a x)+bit (c x))/2)|) :
    2*ε < |avg u (fun x => sign (b x)*sign (a x))| ∨
    2*ε < |avg u (fun x => sign (b x)*sign (c x))| := by
  let gap := fun x => bit (if b x then c x else a x) - (bit (a x)+bit (c x))/2
  let A := fun x => sign (b x)*sign (a x)
  let B := fun x => sign (b x)*sign (c x)
  have eq : 4 * avg u gap = avg u B - avg u A := by
    unfold avg
    rw [mul_sum,← sum_sub_distrib]
    refine sum_congr rfl ?_
    intro x _
    rw [mul_left_comm]
    unfold gap A B
    rw [pointGap,mul_sub]
  change ε < |avg u gap| at big
  change 2*ε < |avg u A| ∨ 2*ε < |avg u B|
  have h := abs_sub (avg u B) (avg u A)
  rw [← eq, abs_mul, abs_of_pos (by norm_num : (0:ℚ)<4)] at h
  by_contra! small
  linarith [small.1,small.2]

theorem fixContext (u : Law X) (f : X → ℚ) (ε : ℚ) (h : ε < |avg u f|) :
    ∃ x, ε < |f x| := by
  by_contra! no
  exact (not_le.mpr h) (bounded u no)

theorem hybridPredict (p : ℕ → ℚ) (n : ℕ) (u : Law X) (v : Law Y)
    (b : X → Bool) (a c : ℕ → Y → X → Bool) (ε : ℚ)
    (big : |p n - p 0| > n*ε)
    (model : ∀ j < n, p (j+1) - p j = avg v (fun y => avg u (fun x =>
      bit (if b x then c j y x else a j y x) - (bit (a j y x)+bit (c j y x))/2))) :
    ∃ j < n, ∃ y, ∃ pred ∈ ({a j y, c j y} : Set (X → Bool)),
       2*ε < |avg u (fun x => sign (b x)*sign (pred x))| := by
  obtain ⟨j,lt,h⟩ := hybrid p n ε big
  rw [model j lt] at h
  obtain ⟨y,hy⟩ := fixContext _ _ _ h
  refine ⟨j,lt,y,?_⟩
  rcases predict u b (a j y) (c j y) ε hy with ha|hc
  · exact ⟨a j y,by simp,ha⟩
  · exact ⟨c j y,by simp,hc⟩

end NC1.Average
end

/-!
# Conditional transfer

The conclusion is a concrete language of Boolean slices with an unbounded
set of hard lengths. It has no formal running time assertion. The explicitly
quantified hypotheses below are obligations for the outstanding constructions.
-/
noncomputable section
namespace NC1
open Finset

/-- One suffix description, queried at possibly many starting points.
The same description is used across all the samples. -/
structure Batch where
  K : Type
  [field : Field K]
  [finiteK : Fintype K]
  [eqK : DecidableEq K]
  Z : Type
  J : Type
  G : Checker.Game K Z
  rounds : ℕ
  point : J → Z
  read : (J → K) → Bool
  sample : Set (ℕ → K)

attribute [instance] Batch.field Batch.finiteK Batch.eqK

namespace Batch
variable (b : Batch)
def output := b.read fun j => b.G.claim b.rounds (b.point j)
def correct := b.read fun j => b.G.truth b.rounds (b.point j)
def Pass := ∀ j, ∀ c ∈ b.sample, b.G.passes b.rounds (b.point j) c
def Honest := (∀ k z, b.G.claim k z = b.G.truth k z) ∧
    ∀ k z, b.G.guess k z = b.G.line k z

/-- The sampler implication is the unproved complexity input here.
The root bound, error propagation and simultaneous soundness are proved. -/
def Ready (wDepth cap : ℕ) : Prop :=
  ∃ s, b.G.Rules s ∧ 2*b.rounds*s ≤ Fintype.card b.K ∧
    ∀ j, (∀ c ∈ b.sample, b.G.passes b.rounds (b.point j) c) →
      2 * b.G.count b.rounds (b.point j) ≤ Fintype.card b.K ^ b.rounds → wDepth ≤ cap

theorem honestPass {w c : ℕ} (h : b.Ready w c) (a : b.Honest) : b.Pass := by
  obtain ⟨_,rules,_⟩ := h
  exact fun _ x _ => b.G.complete rules a.1 a.2 _ _ x

theorem agree {w c : ℕ} (h : b.Ready w c) (hard : c < w) (pass : b.Pass) :
    b.output = b.correct := by
  obtain ⟨_,rules,large,recon⟩ := h
  unfold output correct
  apply congrArg b.read
  funext j
  exact b.G.sampled rules _ _ large b.sample (pass j) w c hard (recon j)
end Batch

abbrev Language := (n : ℕ) → Cube n → Bool

/-- Index zero encodes the short diagonal. Positive i encodes the XOR
target at polynomial i. Indices 0..last count the polynomials from zero. -/
structure Plan extends Schedule where
  W : ℕ → Type
  wDepth : ∀ h, W h → ℕ
  cap : ℕ → ℕ
  cheap : ∀ h, W h → Prop
  depth : ℕ → ℕ → ℕ
  limit : ℕ → ℕ
  loss : ℕ → ℕ
  rate : ℕ → ℕ
  target : ∀ h i, Cube (toSchedule.N h i) → Bool
  allowed : ∀ h i, Cube (toSchedule.N h i) → W h → Batch → Prop

namespace Plan
variable (P : Plan)
def Easy (h i : ℕ) : Prop :=
  ∀ j, i ≤ j → j ≤ P.last h → P.depth h j ≤ P.limit h

def Good (h : ℕ) := Nonempty (P.W h) ∧ ∀ w, P.cap h < P.wDepth h w


/-- The bounded machines are indexed by naturals. Their acceptance
relations already incorporate the timeout. The two semantic requirements
refer to the delayed diagonal construction and the verification algorithm. -/
def DiagonalSchedule (P : Plan) (accept : ℕ → ℕ → Prop) : Prop :=
  ∀ m H, ∃ v e, H ≤ v ∧ v ≤ e ∧
    (∀ i, v ≤ i → i < e → (Nonempty (P.W i) ↔ accept m (i+1))) ∧
    (Nonempty (P.W e) ↔ ¬ accept m v)

theorem delayed {accept : ℕ → ℕ → Prop} (diag : P.DiagonalSchedule accept)
    (m H : ℕ) (fast : ∀ h ≥ H, Nonempty (P.W h) ↔ accept m h) : False := by
  obtain ⟨v,e,hv,he,shift,last⟩ := diag m H
  have chain (j : ℕ) (lo : v ≤ j) (hi : j ≤ e) : accept m v ↔ accept m j := by
    induction j,lo using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      exact (ih (by omega)).trans ((fast j (by omega)).symm.trans (shift j hj hi))
  have neg : accept m v ↔ ¬accept m v :=
    (chain e he le_rfl).trans ((fast e (by omega)).symm.trans last)
  have no : ¬accept m v := fun p => (neg.mp p) p
  exact no (neg.mpr no)

structure Engine : Prop where
  simulation : ∃ accept : ℕ → ℕ → Prop, P.DiagonalSchedule accept ∧
    ∃ m H, ∀ h ≥ H, (∃ w, P.cheap h w) ↔ accept m h
  protocol : ∀ h ≥ P.start, ∀ w, P.wDepth h w ≤ P.cap h → P.cheap h w

theorem Engine.exclusion {P : Plan} (eng : P.Engine) :
    ¬ ∃ H, ∀ h ≥ H, Nonempty (P.W h) → ∃ w, P.cheap h w := by
  obtain ⟨accept,diag,m,H,sim⟩ := eng.simulation
  rintro ⟨N,short⟩
  apply P.delayed diag m (N+H)
  intro h hh
  rw [← sim h (by omega)]
  exact ⟨short h (by omega),fun ⟨w,_⟩ => ⟨w⟩⟩

structure Inputs : Prop where
  fits : P.toSchedule.Fits
  grows : ∀ a, ∃ H, ∀ h ≥ H, a ≤ P.rate h
  terminal : ∀ h ≥ P.start, P.depth h (P.last h) ≤ P.limit h
  adjacent : ∀ h ≥ P.start, ∀ i < P.last h,
    P.depth h i ≤ P.depth h (i+1) + P.loss h
  diagonal : ∀ h ≥ P.start, Diagonal.Source (P.target h 0)
    (8*(P.rate h * width (P.N h 0))) (P.rate h)
  amplify : ∀ h ≥ P.start, ∀ i, 0 < i → i ≤ P.last h →
    ¬ AgainstDepth (P.target h i) (8*(P.rate h * width (P.N h i))) (P.rate h) →
       P.depth h i + P.loss h ≤ P.limit h
  valid : ∀ h ≥ P.start, ∀ i ≤ P.last h, ∀ x w b,
    P.allowed h i x w b → b.correct = P.target h i x ∧ b.Ready (P.wDepth h w) (P.cap h)
  describe : ∀ h ≥ P.start, ∀ i ≤ P.last h, P.Easy h i →
    ∀ x w, ∃ b, P.allowed h i x w b ∧ b.Honest

theorem unbounded (h : P.Engine) (a : ℕ) : ∃ n ≥ a, P.Good n := by
  classical
  by_contra fail
  apply h.exclusion
  refine ⟨max a P.start,?_⟩
  intro n hn yes
  by_contra no
  apply fail
  refine ⟨n,by omega,yes,?_⟩
  intro w
  exact Nat.lt_of_not_ge fun e => no ⟨w,h.protocol n (by omega) w e⟩

/-- Choose the suffix *after* the final hard member. -/
theorem suffixChoice (h : P.Inputs) (n : ℕ) (hn : P.start ≤ n) :
    ∃ i ≤ P.last n, P.Easy n i ∧ AgainstDepth (P.target n i)
      (8*(P.rate n * width (P.N n i))) (P.rate n) := by
  classical
  let bad := (range (P.last n + 1)).filter fun i => P.limit n < P.depth n i
  by_cases someBad : bad.Nonempty
  · let j := bad.max' someBad
    have inBad : j ∈ bad := max'_mem bad someBad
    have high := (mem_filter.mp inBad).2
    have le := mem_range.mp (mem_filter.mp inBad).1
    have last := h.terminal n hn
    have lt : j < P.last n := by
      by_contra e
      have eq : j = P.last n := by omega
      rw [eq] at high
      omega
    refine ⟨j+1,lt,?_,?_⟩
    · intro k hk kl
      by_contra large
      have mem : k ∈ bad := mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩
      have : k ≤ j := le_max' bad _ mem
      omega
    · by_contra weak
      have x := h.amplify n hn (j+1) (by omega) lt weak
      have y := h.adjacent n hn j lt
      omega
  · refine ⟨0,Nat.zero_le _,?_,Diagonal.sourceHard (h.diagonal n hn)⟩
    intro k _ kl
    exact Nat.le_of_not_gt fun e => someBad ⟨k,mem_filter.mpr ⟨mem_range.mpr (by omega),e⟩⟩

def Branch (h i : ℕ) (x : Cube (P.N h i)) (a : Bool) : Prop :=
  ∃ w b, P.allowed h i x w b ∧ b.Pass ∧ b.output = a

theorem exactBranch (rules : P.Inputs) {h i : ℕ} (hs : P.start ≤ h) (hi : i ≤ P.last h)
    (good : P.Good h) (easy : P.Easy h i) (x : Cube (P.N h i)) (a : Bool) :
    P.Branch h i x a ↔ P.target h i x = a := by
  constructor
  · rintro ⟨w,b,ok,pass,e⟩
    obtain ⟨t,r⟩ := rules.valid h hs i hi x w b ok
    exact t.symm.trans ((b.agree r (good.2 w) pass).symm.trans e)
  · intro e
    obtain ⟨w⟩ := good.1
    obtain ⟨b,ok,hon⟩ := rules.describe h hs i hi easy x w
    obtain ⟨t,r⟩ := rules.valid h hs i hi x w b ok
    have pass := b.honestPass r hon
    exact ⟨w,b,ok,pass,(b.agree r (good.2 w) pass).trans (t.trans e)⟩

/-- This definition never consults the hard-length predicate or the
choice of a last hard polynomial. Invalid lengths reject. -/
def Accept (n : ℕ) (x : Cube n) : Prop :=
  ∃ h i, P.start ≤ h ∧ i ≤ P.last h ∧
    ∃ e : n = P.N h i, P.Branch h i (e ▸ x) true

open scoped Classical in
def language : Language := fun n x => decide (P.Accept n x)

theorem slice (rules : P.Inputs) {h i : ℕ} (hs : P.start ≤ h) (hi : i ≤ P.last h)
    (good : P.Good h) (easy : P.Easy h i) :
    P.language (P.N h i) = P.target h i := by
  classical
  funext x
  have iff' : P.Accept (P.N h i) x ↔ P.target h i x = true := by
    constructor
    · rintro ⟨k,j,ks,kj,e,br⟩
      obtain ⟨rfl,rfl⟩ := P.toSchedule.unique rules.fits hs ks hi kj e
      exact (P.exactBranch rules hs hi good easy x true).mp br
    · intro yes
      exact ⟨h,i,hs,hi,rfl,(P.exactBranch rules hs hi good easy x true).mpr yes⟩
  unfold language
  by_cases test : P.Accept (P.N h i) x
  · rw [decide_eq_true test,iff'.mp test]
  · rw [decide_eq_false test, Bool.eq_false_iff.mpr (mt iff'.mpr test)]

theorem arbitrarilyStrong (rules : P.Inputs) (eng : P.Engine) (a : ℕ) :
    ∃ n, a ≤ n ∧ 2 ≤ n ∧ Secure (P.language n) a := by
  obtain ⟨H,big⟩ := rules.grows a
  obtain ⟨h,hh,good⟩ := P.unbounded eng (H+P.start+a+2)
  have hs : P.start ≤ h := by omega
  obtain ⟨i,hi,easy,hard⟩ := P.suffixChoice rules h hs
  have le := P.toSchedule.lower h i
  have rate := big h (by omega)
  refine ⟨P.N h i,by omega,by omega,?_⟩
  rw [P.slice rules hs hi good easy]
  apply convertDepth hard (by omega) rate
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ rate)

end Plan

def Common (L : Language) (I : Set ℕ) : Prop :=
  (∀ k, ∃ n ∈ I, k ≤ n) ∧ ∀ a, ∃ N, ∀ n ∈ I, N ≤ n → Secure (L n) a

def NCOne (L : Language) : Prop :=
  ∃ a N : ℕ, ∀ n ≥ N, ∃ g : Formula n, g.depth ≤ a*width n ∧ g.eval = L n

theorem weaken {n a b : ℕ} {f : Cube n → Bool} (hn : 1 ≤ n) (ab : a ≤ b)
    (h : Secure f b) : Secure f a := by
  intro g hg
  have p := Nat.pow_le_pow_right hn ab
  have sm : g.leaves ≤ n^b ∨ g.depth ≤ b * width n :=
    hg.imp (fun e => e.trans p) (fun e => e.trans (Nat.mul_le_mul_right _ ab))
  exact (Nat.mul_le_mul_left _ p).trans (h g sm)

/-- A *single* infinite set, independent of the desired exponent. -/
theorem commonSet (P : Plan) (rules : P.Inputs) (eng : P.Engine) :
    ∃ I, Common P.language I := by
  choose pick hp using P.arbitrarilyStrong rules eng
  refine ⟨Set.range pick,?_,?_⟩
  · intro k
    exact ⟨pick k,⟨k,rfl⟩,(hp k).1⟩
  · intro a
    have bounded : ∃ M, ∀ k < a, pick k < M := by
      induction a with
      | zero => exact ⟨0,fun _ h => (Nat.not_lt_zero _ h).elim⟩
      | succ j ih =>
        obtain ⟨M,bnd⟩ := ih
        refine ⟨M+pick j+1,?_⟩
        intro k lt
        by_cases e : k = j
        · subst k; omega
        · have := bnd k (by omega); omega
    obtain ⟨M,bnd⟩ := bounded
    refine ⟨M,?_⟩
    rintro _ ⟨k,rfl⟩ hm
    have hk := hp k
    have ak : a ≤ k := Nat.le_of_not_gt fun e => (Nat.not_lt_of_ge hm) (bnd _ e)
    exact weaken (by omega) ak hk.2.2

theorem excludesNCOne {L : Language} {I : Set ℕ} (h : Common L I) : ¬ NCOne L := by
  rintro ⟨a,N,small⟩
  obtain ⟨M,bound⟩ := h.2 (a+1)
  obtain ⟨n,mem,big⟩ := h.1 (N+M+2)
  obtain ⟨g,dep,e⟩ := small n (by omega)
  exact noExact (bound n mem (by omega)) (by omega) (by omega) g
    (Or.inr (dep.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))) e

theorem conditionalSeparation (P : Plan) (rules : P.Inputs) (eng : P.Engine) :
    (∃ I, Common P.language I) ∧ ¬ NCOne P.language := by
  obtain ⟨I,h⟩ := commonSet P rules eng
  exact ⟨⟨I,h⟩,excludesNCOne h⟩
end NC1
end
#print axioms NC1.Matching.matching
#print axioms NC1.Matching.recover
#print axioms NC1.Teams.assemble
#print axioms NC1.Teams.goodPoint
#print axioms NC1.Referee.determinant
#print axioms NC1.Transcript.countOnce
#print axioms NC1.Selector.correct
#print axioms NC1.Selector.slack
#print axioms NC1.Checker.Game.exactCount
#print axioms NC1.Checker.Game.sound
#print axioms NC1.Formula.balance
#print axioms NC1.Schedule.unique
#print axioms NC1.Plan.exactBranch
#print axioms NC1.Average.xorBound
#print axioms NC1.Average.hybridPredict
#print axioms NC1.Diagonal.short
#print axioms NC1.paddedShort
#print axioms NC1.Diagonal.sourceHard
#print axioms NC1.Plan.delayed
#print axioms NC1.conditionalSeparation

