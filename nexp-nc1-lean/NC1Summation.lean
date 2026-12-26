import NC1Elementary
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Section 3 of `NC1-elementary.tex`: the summation lemma (Lemma B)

This file extends `NC1.Convolution` (in `NC1Elementary.lean`) with further
verified ingredients of the proof of Lemma 2.2 (lines 381-497 of the paper).

* `Transforms` ("Two transforms"): the coordinate by coordinate transform is the
  zeta transform, it is inverted by subtraction in reverse order, the Moebius
  transform `mu` is an explicit two-sided inverse of `zeta`, and so all values of a
  union convolution are recovered from the pointwise product of the transforms.
  Also the transform algorithm of the case `K = 1` ("Instances").
* `Code` ("Encoding the index and the selector", "Pairing"): the distance bound
  `Pr[X < ℓ/4] ≤ 2^(-ℓ/8)`, the greedy choice, the sets `W_λ`, the selectors and the
  swap strings `σ_C`, with the parameters of the paper.
* `Node` ("Pairing", "Three families of recursive calls"): one node of the recursion
  (`Node`, `Node.out`), its correctness (`Node.node_correct`), the positions omitted by
  the factors of the children, and the whole recursion (`Solved`) with its correctness
  by induction on the depth (`Solved.correct`).
* `Cost` ("Cost"): the parameter arithmetic and the cost recurrence (`cost_closed`).
* `Invariant`: every child of a node of the paper is again an instance satisfying the
  invariant (`Node.children_invariant`); the recursion with the sizes of the paper
  exists on every instance satisfying the invariant (`paper_recursion`); and
  Lemma 2.2 without its running time (`lemmaB`).

What is *not* here: a machine model. Running times are not formalized; only the
recurrence the paper uses and the mathematics of the recursion are.
-/
noncomputable section
namespace NC1
open Finset
namespace Summation
open Convolution

/-! ## Two transforms -/
section Transforms
variable {D R : Type} [DecidableEq D] [CommRing R]

/-- The Moebius transform on subsets. It is the explicit inverse of `Convolution.zeta`
(`mu_zeta`, `zeta_mu`). The paper does not write this formula; it inverts the
transform by subtraction, one coordinate at a time (`foldl_unstep`). -/
def mu (B : Finset D → R) (C : Finset D) : R :=
  ∑ U ∈ C.powerset, (-1) ^ (C \ U).card * B U

/-- The zeta transform at a set with one more element. -/
theorem zeta_insert (A : Finset D → R) {a : D} {U : Finset D} (ha : a ∉ U) :
    zeta A (insert a U) = zeta A U + zeta (fun V => A (insert a V)) U := by
  unfold zeta
  rw [sum_powerset_insert ha]

/-- The Moebius transform at a set with one more element. -/
theorem mu_insert (B : Finset D → R) {a : D} {s : Finset D} (ha : a ∉ s) :
    mu B (insert a s) = mu (fun U => B (insert a U) - B U) s := by
  unfold mu
  rw [sum_powerset_insert ha, ← sum_add_distrib]
  apply sum_congr rfl
  intro U hU
  have hUs := mem_powerset.mp hU
  have haU : a ∉ U := fun h => ha (hUs h)
  have e1 : insert a s \ U = insert a (s \ U) := insert_sdiff_of_notMem _ haU
  have e2 : insert a s \ insert a U = s \ U := by
    ext x
    simp only [mem_sdiff, mem_insert, not_or]
    constructor
    · rintro ⟨h1 | h1, h2, h3⟩
      · exact (h2 h1).elim
      · exact ⟨h1, h3⟩
    · rintro ⟨h1, h2⟩
      exact ⟨Or.inr h1, fun h => ha (h ▸ h1), h2⟩
  rw [e1, e2, card_insert_of_notMem (fun h => ha (mem_sdiff.mp h).1), pow_succ]
  ring

/-- `mu B C` only reads `B` on subsets of `C`. -/
theorem mu_congr {B B' : Finset D → R} {C : Finset D} (h : ∀ U, U ⊆ C → B U = B' U) :
    mu B C = mu B' C := by
  unfold mu
  exact sum_congr rfl fun U hU => by rw [h U (mem_powerset.mp hU)]

/-- **Moebius inversion**: `mu` undoes the zeta transform. -/
theorem mu_zeta (A : Finset D → R) (C : Finset D) : mu (zeta A) C = A C := by
  induction C using Finset.induction_on generalizing A with
  | empty => simp [mu, zeta]
  | insert a s ha ih =>
    rw [mu_insert _ ha, mu_congr (B' := zeta (fun V => A (insert a V)))]
    · exact ih _
    · intro U hU
      rw [zeta_insert A (fun h => ha (hU h))]
      ring

/-- Moebius inversion, the other composition. -/
theorem zeta_mu (B : Finset D → R) (C : Finset D) : zeta (mu B) C = B C := by
  induction C using Finset.induction_on generalizing B with
  | empty => simp [mu, zeta]
  | insert a s ha ih =>
    rw [zeta_insert _ ha]
    have e : zeta (fun V => mu B (insert a V)) s =
        zeta (mu (fun U => B (insert a U) - B U)) s := by
      unfold zeta
      exact sum_congr rfl fun V hV => mu_insert B (fun h => ha (mem_powerset.mp hV h))
    rw [e, ih, ih]
    ring

/-- "Thus all `H(C)` cost `O(d 2^d)` operations as well": every value of the union
convolution is the Moebius transform of the pointwise product of the two zeta
transforms. -/
theorem conv_eq_mu [Fintype D] (A A' : Finset D → R) (C : Finset D) :
    conv A A' C = mu (fun U => zeta A U * zeta A' U) C := by
  rw [← mu_zeta (conv A A') C]
  exact mu_congr fun U _ => zeta_conv A A' U

/-- One step of the transform: "add the entry without it to the corresponding entry
with it", for the coordinate `a`. -/
def step (a : D) (A : Finset D → R) (C : Finset D) : R :=
  if a ∈ C then A C + A (C.erase a) else A C

/-- The inverse step: subtract instead of add. -/
def unstep (a : D) (B : Finset D → R) (C : Finset D) : R :=
  if a ∈ C then B C - B (C.erase a) else B C

/-- Subtraction inverts one step. -/
theorem unstep_step (a : D) (A : Finset D → R) : unstep a (step a A) = A := by
  funext C
  unfold unstep step
  by_cases h : a ∈ C
  · simp [h]
  · simp [h]

/-- Addition inverts one subtraction step. -/
theorem step_unstep (a : D) (B : Finset D → R) : step a (unstep a B) = B := by
  funext C
  unfold unstep step
  by_cases h : a ∈ C
  · simp [h]
  · simp [h]

/-- After the steps for the coordinates of a list without repetitions, the entry at `C`
is the sum of the entries obtained by deleting listed coordinates from `C`. -/
theorem foldr_step (L : List D) (nd : L.Nodup) (A : Finset D → R) (C : Finset D) :
    L.foldr step A C = ∑ T ∈ (C ∩ L.toFinset).powerset, A (C \ T) := by
  induction L generalizing C with
  | nil => simp
  | cons a L ih =>
    have ha : a ∉ L := (List.nodup_cons.mp nd).1
    have nd' := (List.nodup_cons.mp nd).2
    rw [List.foldr_cons]
    change (if a ∈ C then L.foldr step A C + L.foldr step A (C.erase a)
      else L.foldr step A C) = _
    by_cases h : a ∈ C
    · rw [if_pos h, ih nd', ih nd']
      have e1 : C ∩ (a :: L).toFinset = insert a (C ∩ L.toFinset) := by
        ext x
        simp only [mem_inter, List.mem_toFinset, List.mem_cons, mem_insert]
        constructor
        · rintro ⟨h1, h2 | h2⟩
          · exact Or.inl h2
          · exact Or.inr ⟨h1, h2⟩
        · rintro (h1 | ⟨h1, h2⟩)
          · exact ⟨h1 ▸ h, Or.inl h1⟩
          · exact ⟨h1, Or.inr h2⟩
      have e2 : C.erase a ∩ L.toFinset = C ∩ L.toFinset := by
        ext x
        simp only [mem_inter, List.mem_toFinset, mem_erase]
        constructor
        · rintro ⟨⟨_, h1⟩, h2⟩
          exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨fun e => ha (e ▸ h2), h1⟩, h2⟩
      have na : a ∉ C ∩ L.toFinset := fun h' => ha (List.mem_toFinset.mp (mem_inter.mp h').2)
      rw [e1, e2, sum_powerset_insert na]
      congr 1
      apply sum_congr rfl
      intro T _
      congr 1
      ext x
      simp only [mem_sdiff, mem_erase, mem_insert, not_or]
      tauto
    · rw [if_neg h, ih nd']
      have e1 : C ∩ (a :: L).toFinset = C ∩ L.toFinset := by
        ext x
        simp only [mem_inter, List.mem_toFinset, List.mem_cons]
        constructor
        · rintro ⟨h1, h2 | h2⟩
          · exact (h (h2 ▸ h1)).elim
          · exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨h1, Or.inr h2⟩
      rw [e1]

/-- "For each coordinate in turn, add the entry without it to the corresponding entry
with it": doing this for all coordinates, in any order, computes the zeta transform.
These are `d` steps on an array of `2^d` entries. -/
theorem foldr_step_univ [Fintype D] (L : List D) (nd : L.Nodup) (all : ∀ a, a ∈ L)
    (A : Finset D → R) : L.foldr step A = zeta A := by
  funext C
  have e : C ∩ L.toFinset = C := by
    ext x
    simp [all x]
  rw [foldr_step L nd, e]
  unfold zeta
  refine sum_nbij' (fun T => C \ T) (fun U => C \ U) ?_ ?_ ?_ ?_ ?_
  · intro T _
    exact mem_powerset.mpr sdiff_subset
  · intro T _
    exact mem_powerset.mpr sdiff_subset
  · intro T hT
    exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp hT)
  · intro T hT
    exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp hT)
  · intro T _
    rfl

/-- "Subtraction in reverse order inverts it." -/
theorem foldl_unstep (L : List D) (A : Finset D → R) :
    L.foldl (fun B a => unstep a B) (L.foldr step A) = A := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.foldr_cons, List.foldl_cons, unstep_step]; exact ih

/-- The single array of the case `K = 1` of "Instances": the inverse coefficients of
all factors, each on its visible coordinates `vis l`, added into one array. -/
def baseArray {Λ : Type} [Fintype Λ] (vis : Λ → Finset D) (g : Λ → Finset D → R)
    (U : Finset D) : R :=
  ∑ l, if U ⊆ vis l then mu (g l) U else 0

/-- **The case `K = 1`.** Words are identified with subsets `x` of the positions. The
factor of the index `l` reads only the visible part `x ∩ vis l` of the word (in the
paper `vis l` is the complement of `S_λ`). "An inverse coefficient at `U` contributes
precisely when `U` is contained in the input": one transform of the single array
gives the whole table `F(x) = ∑_λ X(x, λ)`. -/
theorem base_correct {Λ : Type} [Fintype Λ] (vis : Λ → Finset D) (g : Λ → Finset D → R)
    (x : Finset D) : zeta (baseArray vis g) x = ∑ l, g l (x ∩ vis l) := by
  unfold zeta baseArray
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  rw [← zeta_mu (g l) (x ∩ vis l), ← sum_filter]
  unfold zeta
  apply sum_congr _ (fun _ _ => rfl)
  ext U
  simp only [mem_filter, mem_powerset, subset_inter_iff]

end Transforms

/-! ## Encoding the index and the selector; the swap strings -/
section Code
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The number of positions of `E` at which two binary strings differ. -/
def distOn (E : Finset ι) (x y : ι → Bool) : ℕ := (E.filter fun i => x i ≠ y i).card

omit [Fintype ι] [DecidableEq ι] in
theorem distOn_comm (E : Finset ι) (x y : ι → Bool) : distOn E x y = distOn E y x := by
  unfold distOn
  congr 1
  apply filter_congr
  intro i _
  exact ne_comm

omit [Fintype ι] [DecidableEq ι] in
theorem distOn_self (E : Finset ι) (x : ι → Bool) : distOn E x x = 0 := by
  simp [distOn]

omit [DecidableEq ι] in
/-- On all positions `distOn` is the Hamming distance. -/
theorem distOn_univ (x y : ι → Bool) : distOn univ x y = hammingDist x y := rfl

/-- `2^|E| · E[2^(-X)] = (3/2)^|E|`, without denominators: the sum over all strings `y`
of `2^(number of positions of E where x and y agree)`. -/
theorem sum_agree (E : Finset ι) (x : ι → Bool) :
    ∑ y : ι → Bool, ∏ i ∈ E, (if x i = y i then 2 else 1 : ℕ) =
      3 ^ E.card * 2 ^ (Fintype.card ι - E.card) := by
  have e : ∀ y : ι → Bool, ∏ i ∈ E, (if x i = y i then 2 else 1 : ℕ) =
      ∏ i, (if i ∈ E then (if x i = y i then 2 else 1) else 1 : ℕ) := fun y =>
    (Fintype.prod_ite_mem E _).symm
  simp_rw [e]
  rw [← Fintype.prod_sum (fun i b => (if i ∈ E then (if x i = b then 2 else 1) else 1 : ℕ))]
  have h : ∀ i, ∑ b : Bool, (if i ∈ E then (if x i = b then 2 else 1) else 1 : ℕ) =
      if i ∈ E then 3 else 2 := by
    intro i
    by_cases hi : i ∈ E
    · simp only [if_pos hi]
      cases x i <;> simp
    · simp [hi]
  rw [prod_congr rfl fun i _ => h i, prod_ite, prod_const, prod_const]
  have k := card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun i => i ∈ E)
  have k1 : (univ.filter fun i => i ∈ E) = E := by
    ext i
    simp
  rw [k1, card_univ] at k
  rw [k1]
  congr 2
  omega

omit [Fintype ι] [DecidableEq ι] in
/-- The weight of `y` is `2^(|E| - distance)`. -/
theorem prod_agree (E : Finset ι) (x y : ι → Bool) :
    ∏ i ∈ E, (if x i = y i then 2 else 1 : ℕ) = 2 ^ (E.card - distOn E x y) := by
  rw [prod_ite, prod_const, prod_const_one, mul_one]
  congr 1
  have key : (E.filter fun i => x i = y i).card + (E.filter fun i => x i ≠ y i).card =
      E.card := card_filter_add_card_filter_not _
  unfold distOn
  omega

/-- Markov's inequality for `2^(-X)`: the strings within distance `|E|/4` of `x` on `E`. -/
theorem near_card (E : Finset ι) (x : ι → Bool) :
    (univ.filter fun y : ι → Bool => 4 * distOn E x y < E.card).card *
        2 ^ (E.card - E.card / 4) ≤ 3 ^ E.card * 2 ^ (Fintype.card ι - E.card) := by
  rw [← sum_agree E x, card_eq_sum_ones, sum_mul]
  calc ∑ y ∈ univ.filter (fun y : ι → Bool => 4 * distOn E x y < E.card),
        1 * 2 ^ (E.card - E.card / 4)
      ≤ ∑ y ∈ univ.filter (fun y : ι → Bool => 4 * distOn E x y < E.card),
          ∏ i ∈ E, (if x i = y i then 2 else 1 : ℕ) := sum_le_sum fun y hy => by
        rw [prod_agree, one_mul]
        have := (mem_filter.mp hy).2
        exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ ∑ y : ι → Bool, ∏ i ∈ E, (if x i = y i then 2 else 1 : ℕ) :=
        sum_le_sum_of_subset (filter_subset _ _)

/-- **The distance bound** `Pr[X < ℓ/4] ≤ 2^(ℓ/4) (3/4)^ℓ ≤ 2^(-ℓ/8)` of the paper, with
`ℓ = |E|`, as a count of strings and raised to the eighth power to avoid fractional
exponents: `N^8 ≤ (2^n)^8 · 2^(-ℓ)` where `n` is the length of the strings. The
numerical fact used is `3^8 ≤ 2^13`. -/
theorem near_pow (E : Finset ι) (x : ι → Bool) :
    (univ.filter fun y : ι → Bool => 4 * distOn E x y < E.card).card ^ 8 ≤
      2 ^ (8 * Fintype.card ι - E.card) := by
  have le : E.card ≤ Fintype.card ι := card_le_univ E
  have h2 := Nat.pow_le_pow_left (near_card E x) 8
  have a : 2 ^ (6 * E.card) ≤ (2 ^ (E.card - E.card / 4)) ^ 8 := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have b : (3 ^ E.card * 2 ^ (Fintype.card ι - E.card)) ^ 8 ≤
      2 ^ (8 * Fintype.card ι - E.card) * 2 ^ (6 * E.card) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_add]
    calc 3 ^ (E.card * 8) * 2 ^ ((Fintype.card ι - E.card) * 8)
        ≤ 2 ^ (13 * E.card) * 2 ^ ((Fintype.card ι - E.card) * 8) :=
          Nat.mul_le_mul_right _ (by
            rw [mul_comm E.card 8, pow_mul, pow_mul 2 13]
            exact Nat.pow_le_pow_left (by norm_num) _)
      _ = 2 ^ (8 * Fintype.card ι - E.card + 6 * E.card) := by
          rw [← pow_add]
          congr 1
          omega
  apply Nat.le_of_mul_le_mul_right (c := 2 ^ (6 * E.card)) _ (by positivity)
  calc (univ.filter fun y : ι → Bool => 4 * distOn E x y < E.card).card ^ 8 *
        2 ^ (6 * E.card)
      ≤ (univ.filter fun y : ι → Bool => 4 * distOn E x y < E.card).card ^ 8 *
        (2 ^ (E.card - E.card / 4)) ^ 8 := Nat.mul_le_mul_left _ a
    _ = _ := (mul_pow _ _ _).symm
    _ ≤ _ := h2
    _ ≤ _ := b

/-- The distance bound as it is used: at most a `2^(-⌊ℓ/8⌋)` fraction of all strings is
within distance `ℓ/4` of a fixed one. -/
theorem near_le (E : Finset ι) (x : ι → Bool) :
    (univ.filter fun y : ι → Bool => 4 * distOn E x y < E.card).card ≤
      2 ^ (Fintype.card ι - E.card / 8) := by
  have le : E.card ≤ Fintype.card ι := card_le_univ E
  rw [← Nat.pow_le_pow_iff_left (n := 8) (by decide), ← pow_mul]
  exact (near_pow E x).trans (Nat.pow_le_pow_right (by decide) (by omega))

end Code

/-- Greedy choice by enumeration: if every element excludes at most `b` elements and
`n · b` is less than the number of all elements, one can choose `n + 1` elements none
of which excludes another. -/
theorem greedy {X : Type} [Fintype X] [DecidableEq X] (close : X → X → Prop)
    [DecidableRel close] (refl : ∀ x, close x x) (symm : ∀ x y, close x y → close y x)
    (b : ℕ) (ball : ∀ x, (univ.filter (close x)).card ≤ b) :
    ∀ n, n * b < Fintype.card X →
      ∃ S : Finset X, S.card = n + 1 ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ close x y := by
  intro n
  induction n with
  | zero =>
    intro h
    obtain ⟨x⟩ : Nonempty X := Fintype.card_pos_iff.mp (by omega)
    refine ⟨{x}, card_singleton x, ?_⟩
    intro a ha c hc ne
    rw [mem_singleton] at ha hc
    exact (ne (ha.trans hc.symm)).elim
  | succ n ih =>
    intro h
    obtain ⟨S, hS, far⟩ := ih (lt_of_le_of_lt (Nat.mul_le_mul_right b (Nat.le_succ n)) h)
    have cover : (S.biUnion fun x => univ.filter (close x)).card < Fintype.card X := by
      calc (S.biUnion fun x => univ.filter (close x)).card
          ≤ ∑ x ∈ S, (univ.filter (close x)).card := card_biUnion_le
        _ ≤ ∑ _x ∈ S, b := sum_le_sum fun x _ => ball x
        _ = (n + 1) * b := by rw [sum_const, hS, smul_eq_mul]
        _ < _ := h
    obtain ⟨y, hy⟩ : ∃ y, y ∉ S.biUnion fun x => univ.filter (close x) := by
      by_contra hcon
      push Not at hcon
      have e : (S.biUnion fun x => univ.filter (close x)) = univ := eq_univ_iff_forall.mpr hcon
      rw [e, card_univ] at cover
      exact lt_irrefl _ cover
    have hyfar : ∀ x ∈ S, ¬ close x y := fun x hx hc =>
      hy (mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨mem_univ _, hc⟩⟩)
    have hyS : y ∉ S := fun h => hyfar y h (refl y)
    refine ⟨insert y S, by rw [card_insert_of_notMem hyS, hS], ?_⟩
    intro a ha c hc ne
    rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hc with rfl | hc'
    · exact (ne rfl).elim
    · exact fun h => hyfar c hc' (symm _ _ h)
    · exact hyfar a ha'
    · exact far a ha' c hc' ne

/-- Strings that pairwise differ on at least a quarter of each of several sets of
positions `Es l`, each of size at least `m`: the greedy enumeration of the paper.
`n + 1` strings exist as soon as `n · |Λ| · 2^(-⌊m/8⌋) < 1`. -/
theorem farStrings {ι Λ : Type} [Fintype ι] [DecidableEq ι] [Fintype Λ] [Nonempty Λ]
    (Es : Λ → Finset ι) (m n : ℕ) (hm1 : 1 ≤ m) (hm : ∀ l, m ≤ (Es l).card)
    (room : n * (Fintype.card Λ * 2 ^ (Fintype.card ι - m / 8)) < 2 ^ Fintype.card ι) :
    ∃ S : Finset (ι → Bool), S.card = n + 1 ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ l, (Es l).card ≤ 4 * distOn (Es l) x y := by
  classical
  have ball : ∀ x : ι → Bool,
      (univ.filter fun y => ∃ l, 4 * distOn (Es l) x y < (Es l).card).card ≤
        Fintype.card Λ * 2 ^ (Fintype.card ι - m / 8) := by
    intro x
    have sub : (univ.filter fun y => ∃ l, 4 * distOn (Es l) x y < (Es l).card) ⊆
        (univ : Finset Λ).biUnion fun l =>
          univ.filter fun y => 4 * distOn (Es l) x y < (Es l).card := by
      intro y hy
      obtain ⟨l, hl⟩ := (mem_filter.mp hy).2
      exact mem_biUnion.mpr ⟨l, mem_univ _, mem_filter.mpr ⟨mem_univ _, hl⟩⟩
    calc (univ.filter fun y => ∃ l, 4 * distOn (Es l) x y < (Es l).card).card
        ≤ ((univ : Finset Λ).biUnion fun l =>
            univ.filter fun y => 4 * distOn (Es l) x y < (Es l).card).card := card_le_card sub
      _ ≤ ∑ l : Λ, (univ.filter fun y => 4 * distOn (Es l) x y < (Es l).card).card :=
          card_biUnion_le
      _ ≤ ∑ _l : Λ, 2 ^ (Fintype.card ι - m / 8) := sum_le_sum fun l _ =>
          (near_le (Es l) x).trans (Nat.pow_le_pow_right (by decide) (by
            have := hm l
            have : m / 8 ≤ (Es l).card / 8 := Nat.div_le_div_right this
            omega))
      _ = Fintype.card Λ * 2 ^ (Fintype.card ι - m / 8) := by
          rw [sum_const, card_univ, smul_eq_mul]
  have cardX : Fintype.card (ι → Bool) = 2 ^ Fintype.card ι := by simp
  obtain ⟨S, hS, far⟩ := greedy
    (fun x y : ι → Bool => ∃ l, 4 * distOn (Es l) x y < (Es l).card)
    (fun x => by
      obtain ⟨l⟩ := ‹Nonempty Λ›
      refine ⟨l, ?_⟩
      rw [distOn_self]
      have := hm l
      omega)
    (fun x y ⟨l, hl⟩ => ⟨l, by rw [distOn_comm]; exact hl⟩) _ ball n (by rw [cardX]; exact room)
  refine ⟨S, hS, fun x hx y hy ne l => ?_⟩
  exact not_lt.mp fun h => far x hx y hy ne ⟨l, h⟩

/-- "Thus we can choose the strings greedily by enumeration, as fewer than `2^β`
earlier strings each exclude at most a `2^(-3β)` fraction": `2^β` binary strings of
length `ℓ = 24β` with pairwise distance at least `ℓ/4 = 6β`. -/
theorem code (β : ℕ) (hβ : 1 ≤ β) :
    ∃ S : Finset (Fin (24 * β) → Bool), S.card = 2 ^ β ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 6 * β ≤ hammingDist x y := by
  have one : 1 ≤ 2 ^ β := Nat.one_le_two_pow
  have room : (2 ^ β - 1) * (Fintype.card Unit * 2 ^ (Fintype.card (Fin (24 * β)) - 24 * β / 8)) <
      2 ^ Fintype.card (Fin (24 * β)) := by
    rw [Fintype.card_unit, one_mul, Fintype.card_fin]
    calc (2 ^ β - 1) * 2 ^ (24 * β - 24 * β / 8) < 2 ^ β * 2 ^ (24 * β - 24 * β / 8) :=
          Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = 2 ^ (β + (24 * β - 24 * β / 8)) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (24 * β) := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨S, hS, far⟩ := farStrings (fun _ : Unit => (univ : Finset (Fin (24 * β))))
    (24 * β) (2 ^ β - 1) (by omega) (fun _ => by rw [card_univ, Fintype.card_fin]) room
  refine ⟨S, by rw [hS]; omega, fun x hx y hy ne => ?_⟩
  have := far x hx y hy ne ()
  rw [card_univ, Fintype.card_fin, distOn_univ] at this
  omega

/-- **The sets `W_λ`.** "Partition `[d]` into `24β` pairs and choose one element of each
pair for each `W_λ`", `d = 48β`: there are `2^β` sets `W_λ ⊆ [d]`, each of size `24β`,
with `|W_μ ∖ W_λ| ≥ 4β` for every ordered pair of distinct indices. (The construction
gives `6β`.) The ground set is any `D` with `48β` elements, identified with
`[24β] × {0,1}`, and the index set any `Λ` with `2^β` elements. -/
theorem indexSets (β : ℕ) (hβ : 1 ≤ β) {D Λ : Type} [Fintype D] [DecidableEq D] [Fintype Λ]
    (hD : Fintype.card D = 48 * β) (hΛ : Fintype.card Λ = 2 ^ β) :
    ∃ W : Λ → Finset D, (∀ l, (W l).card = 24 * β) ∧
      ∀ l m, l ≠ m → 4 * β ≤ (W m \ W l).card := by
  classical
  obtain ⟨S, hS, far⟩ := code β hβ
  have eS : Λ ≃ S := Fintype.equivOfCardEq (by rw [hΛ, Fintype.card_coe, hS])
  have eD : Fin (24 * β) × Bool ≃ D := Fintype.equivOfCardEq (by
    rw [hD, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring)
  let c : Λ → Fin (24 * β) → Bool := fun l => (eS l).1
  have cinj : ∀ l m, l ≠ m → c l ≠ c m := fun l m ne h => ne (eS.injective (Subtype.ext h))
  let g : Λ → Fin (24 * β) → D := fun l i => eD (i, c l i)
  have ginj : ∀ l, Function.Injective (g l) := fun l i j h =>
    (Prod.mk.inj (eD.injective h)).1
  refine ⟨fun l => univ.image (g l), fun l => by
    rw [card_image_of_injective _ (ginj l), card_univ, Fintype.card_fin], ?_⟩
  intro l m ne
  have sub : (univ.filter (fun i => c m i ≠ c l i)).image (g m) ⊆
      univ.image (g m) \ univ.image (g l) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    refine mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ _), fun h => ?_⟩
    obtain ⟨j, _, hj⟩ := mem_image.mp h
    obtain ⟨rfl, h2⟩ := Prod.mk.inj (eD.injective hj)
    exact (mem_filter.mp hi).2 h2.symm
  have le := card_le_card sub
  rw [card_image_of_injective _ (ginj m)] at le
  have d := far (c m) (eS m).2 (c l) (eS l).2 (cinj m l ne.symm)
  unfold hammingDist at d
  change 4 * β ≤ (univ.image (g m) \ univ.image (g l)).card
  omega

/-- **The selector family.** "Choose a family `𝒞` of `2^r` subsets `C` of `[d]` each of
which meets every such difference. Identify them in order with `r`-bit strings called
selectors", with `d = 48β` and `r = d - 1`. Here `sel` is the identification; it is
injective and every `sel c` is a selector for the sets `W_λ`. The count uses
`Convolution.halfSelectors`: "a uniform `C` misses some difference with probability at
most `2^(2β-4β) < 1/2`". -/
theorem selectorFamily (β : ℕ) (hβ : 1 ≤ β) {D Λ : Type} [Fintype D] [DecidableEq D]
    [Fintype Λ] (hD : Fintype.card D = 48 * β) (hΛ : Fintype.card Λ = 2 ^ β) :
    ∃ (W : Λ → Finset D) (sel : (Fin (48 * β - 1) → Bool) → Finset D),
      (∀ l m, l ≠ m → 4 * β ≤ (W m \ W l).card) ∧
      Function.Injective sel ∧ ∀ c, Meets W (sel c) := by
  classical
  obtain ⟨W, -, far⟩ := indexSets β hβ hD hΛ
  obtain ⟨bad, small, ok⟩ := halfSelectors W β hβ hΛ (by omega) far
  have two : 2 ^ (48 * β) = 2 * 2 ^ (48 * β - 1) := by
    rw [← pow_succ']; congr 1; omega
  have many : 2 ^ (48 * β - 1) ≤ (univ \ bad).card := by
    rw [card_univ_sdiff, Fintype.card_finset, hD]
    rw [hD] at small
    omega
  obtain ⟨𝒞, sub, card𝒞⟩ := exists_subset_card_eq many
  have e : (Fin (48 * β - 1) → Bool) ≃ 𝒞 := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, card𝒞]; simp)
  refine ⟨W, fun c => (e c).1, far, fun a b h => e.injective (Subtype.ext h), fun c => ?_⟩
  exact ok _ (mem_sdiff.mp (sub (e c).2)).2

/-- **The swap strings `σ_C`** of "Pairing": "On `I = [l] ∖ [r]` choose binary strings
`σ_C` so that any two differ on at least a quarter of each `E_λ = I ∩ S_λ`. By the same
distance bound, since `(s-r)/8 > r+β`, greedy enumeration works." Here `I` is any finite
set of positions, `Es l` is `E_λ`, and `s'` stands for `s - r`, a lower bound for all
`|E_λ|`. The hypothesis is `r + β ≤ ⌊s'/8⌋`, which follows from the paper's
`(s-r)/8 > r+β` (see `sigma_room`). -/
theorem swapStrings {I Λ : Type} [Fintype I] [DecidableEq I] [Fintype Λ]
    (Es : Λ → Finset I) (β r s' : ℕ) (hβ : 1 ≤ β) (hΛ : Fintype.card Λ = 2 ^ β)
    (hE : ∀ l, s' ≤ (Es l).card) (h : r + β ≤ s' / 8) :
    ∃ σ : (Fin r → Bool) → I → Bool, ∀ c c', c ≠ c' →
      ∀ l, (Es l).card ≤ 4 * distOn (Es l) (σ c) (σ c') := by
  have ne : Nonempty Λ := Fintype.card_pos_iff.mp (by rw [hΛ]; positivity)
  obtain ⟨l₀⟩ := ne
  have big : s' ≤ Fintype.card I := (hE l₀).trans (card_le_univ _)
  have one : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have room : (2 ^ r - 1) * (Fintype.card Λ * 2 ^ (Fintype.card I - s' / 8)) <
      2 ^ Fintype.card I := by
    rw [hΛ]
    calc (2 ^ r - 1) * (2 ^ β * 2 ^ (Fintype.card I - s' / 8))
        < 2 ^ r * (2 ^ β * 2 ^ (Fintype.card I - s' / 8)) :=
          Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = 2 ^ (r + (β + (Fintype.card I - s' / 8))) := by rw [pow_add, pow_add]
      _ ≤ 2 ^ Fintype.card I := Nat.pow_le_pow_right (by decide) (by omega)
  have : Nonempty Λ := ⟨l₀⟩
  obtain ⟨S, hS, far⟩ := farStrings Es s' (2 ^ r - 1) (by omega) hE room
  have e : (Fin r → Bool) ≃ S := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, hS]; simp; omega)
  refine ⟨fun c => (e c).1, fun c c' hc l => ?_⟩
  exact far _ (e c).2 _ (e c').2 (fun h => hc (e.injective (Subtype.ext h))) l

/-! ## The recursion -/
section Node
variable {R : Type} [CommRing R]

/-- An **instance** ("Instances"): words `x_i` indexed by `i : ι` (in the paper
`ι = [K]`, `K = 2^j`), each in `Wd` (in the paper `{0,1}^l`), an index `λ : Λ` (in the
paper `{0,1}^β`), and factors `X_i(x, λ)` that may depend on all words. The sets `S_λ`
of positions that a factor must not depend on are not part of this structure: they do
not matter for correctness, only for the size of the stored tables. They appear in
`Node.Omits`. -/
structure Inst (R : Type) where
  ι : Type
  Wd : Type
  Λ : Type
  [fι : Fintype ι]
  [fΛ : Fintype Λ]
  X : ι → (ι → Wd) → Λ → R

attribute [instance] Inst.fι Inst.fΛ

/-- "The task is the table `F(x) = ∑_λ ∏_i X_i(x, λ)`." -/
def Inst.want (I : Inst R) (x : I.ι → I.Wd) : R := ∑ l, ∏ i, I.X i x l

variable {ι Λ D P E : Type}

/-- The algebra of one node, with the selectors named by prefixes `c : P` through an
injective map `sel`. This is `Convolution.answer` for the family `𝒞 = range sel`:
at the selector `sel c`, the union convolution of the two arrays
`A(U) = ∑_{λ, C₁ : C₁ ∩ W_λ = U} F(C₁, λ)` and `A'(V) = ∑_{μ, C₂ : C₂ ∖ W_μ = V} G(C₂, μ)`
minus the sum over `(λ, C₁, C₂)` with `C₁ ≠ C₂`, `C₁ ∩ W_λ = C ∩ W_λ`,
`C₂ ∖ W_λ = C ∖ W_λ` is `∑_λ F(C, λ) G(C, λ)`. -/
theorem answerSel [Fintype Λ] [Fintype P] [DecidableEq P] [DecidableEq D] [Fintype D]
    (sel : P → Finset D) (inj : Function.Injective sel) (W : Λ → Finset D)
    (F G : P → Λ → R) (c : P) (meet : Meets W (sel c)) :
    conv (fun U => ∑ q : Λ × P, if sel q.2 ∩ W q.1 = U then F q.2 q.1 else 0)
        (fun V => ∑ q : Λ × P, if sel q.2 \ W q.1 = V then G q.2 q.1 else 0) (sel c)
      - ∑ q : Λ × P × P, (if q.2.1 ≠ q.2.2 ∧ sel q.2.1 ∩ W q.1 = sel c ∩ W q.1 ∧
            sel q.2.2 \ W q.1 = sel c \ W q.1 then F q.2.1 q.1 * G q.2.2 q.1 else 0)
      = ∑ l, F c l * G c l := by
  classical
  have : Nonempty P := ⟨c⟩
  let 𝒞 : Finset (Finset D) := univ.image sel
  let F' : Finset D → Λ → R := fun C l => F (Function.invFun sel C) l
  let G' : Finset D → Λ → R := fun C l => G (Function.invFun sel C) l
  have inv : ∀ p, Function.invFun sel (sel p) = p := Function.leftInverse_invFun inj
  have hl : (fun U => ∑ q : Λ × P, if sel q.2 ∩ W q.1 = U then F q.2 q.1 else 0) =
      left 𝒞 W F' := by
    funext U
    unfold left
    rw [sum_product, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro l _
    rw [sum_image (fun a _ b _ h => inj h)]
    apply sum_congr rfl
    intro p _
    simp only [F', inv]
  have hr : (fun V => ∑ q : Λ × P, if sel q.2 \ W q.1 = V then G q.2 q.1 else 0) =
      right 𝒞 W G' := by
    funext V
    unfold right
    rw [sum_product, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro l _
    rw [sum_image (fun a _ b _ h => inj h)]
    apply sum_congr rfl
    intro p _
    simp only [G', inv]
  have hc : (∑ q : Λ × P × P, (if q.2.1 ≠ q.2.2 ∧ sel q.2.1 ∩ W q.1 = sel c ∩ W q.1 ∧
            sel q.2.2 \ W q.1 = sel c \ W q.1 then F q.2.1 q.1 * G q.2.2 q.1 else 0)) =
      correction 𝒞 W F' G' (sel c) := by
    unfold correction
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro l _
    rw [Fintype.sum_prod_type, sum_image (fun a _ b _ h => inj h)]
    apply sum_congr rfl
    intro p₁ _
    rw [sum_image (fun a _ b _ h => inj h)]
    apply sum_congr rfl
    intro p₂ _
    simp only [F', G', inv, ne_eq, inj.eq_iff]
  rw [hl, hr, hc, answer 𝒞 W F' G' (mem_image_of_mem _ (mem_univ c)) meet]
  simp only [F', G', inv]

/-- **One node of the recursion** with `K ≥ 2` words. The `K` words are indexed by
`ι × Bool`: the pair `i : ι` consists of `x_i = (i, false)` and `y_i = (i, true)`
("Pair the words as `(x_i, y_i)`"). A word is a prefix in `P` (the `r`-bit strings)
and a suffix in `E → Bool`, where `E` is `I = [l] ∖ [r]`.

* `X` are the factors of the instance, with index set `Λ`.
* `W l ⊆ D` are the sets `W_λ ⊆ [d]`.
* `sel` identifies the `r`-bit strings with the selectors `C ∈ 𝒞`.
* `σ c` is the swap string `σ_C` on `I`.
* `(i₀, false)` is "the first word", whose prefix is used as the selector. -/
structure Node (R ι Λ D P E : Type) where
  X : ι × Bool → (ι × Bool → P × (E → Bool)) → Λ → R
  W : Λ → Finset D
  sel : P → Finset D
  σ : P → E → Bool
  i₀ : ι

namespace Node
variable [DecidableEq ι] (N : Node R ι Λ D P E)

/-- "Fix all other `r`-bit prefixes as an outer string `o`." -/
abbrev Outer (N : Node R ι Λ D P E) : Type := {w : ι × Bool // w ≠ (N.i₀, false)} → P

/-- The decoding of "Pairing": the words of the parent given by the selector `c` (the
prefix of the first word), the outer string `o`, and the new words `z_i` of length
`2(l - r)`, by `x_i(e) = z_i(e, σ_C(e))` and `y_i(e) = z_i(e, 1 - σ_C(e))`. -/
def dec (c : P) (o : N.Outer) (z : ι → E × Bool → Bool) : ι × Bool → P × (E → Bool) :=
  fun w => (if h : w = (N.i₀, false) then c else o ⟨w, h⟩,
    fun e => z w.1 (e, xor w.2 (N.σ c e)))

/-- The prefix of the first word. -/
def pre (x : ι × Bool → P × (E → Bool)) : P := (x (N.i₀, false)).1

/-- The prefixes of the other words. -/
def outer (x : ι × Bool → P × (E → Bool)) : N.Outer := fun w => (x w.1).1

/-- The new words `z_i` that encode the suffixes of `x`. -/
def enc (x : ι × Bool → P × (E → Bool)) : ι → E × Bool → Bool :=
  fun i p => (x (i, xor p.2 (N.σ (N.pre x) p.1))).2 p.1

omit [CommRing R] in
/-- "This is a bijection for each selector and outer string", one direction: every
tuple of words is decoded from its selector, its outer string and its new words. -/
theorem dec_enc (x : ι × Bool → P × (E → Bool)) :
    N.dec (N.pre x) (N.outer x) (N.enc x) = x := by
  funext w
  apply Prod.ext
  · by_cases h : w = (N.i₀, false)
    · subst h
      simp [dec, pre]
    · simp [dec, outer, h]
  · funext e
    obtain ⟨i, b⟩ := w
    have key : ∀ b s : Bool, xor (xor b s) s = b := by decide
    change (x (i, xor (xor b (N.σ (N.pre x) e)) (N.σ (N.pre x) e))).2 e = (x (i, b)).2 e
    rw [key]

omit [CommRing R] in
/-- "This is a bijection", the other direction. -/
theorem enc_dec (c : P) (o : N.Outer) (z : ι → E × Bool → Bool) :
    N.pre (N.dec c o z) = c ∧ N.outer (N.dec c o z) = o ∧ N.enc (N.dec c o z) = z := by
  have hp : N.pre (N.dec c o z) = c := by simp [dec, pre]
  refine ⟨hp, ?_, ?_⟩
  · funext w
    simp [dec, outer, w.2]
  · funext i p
    obtain ⟨e, t⟩ := p
    have key : ∀ t s : Bool, xor (xor t s) s = t := by decide
    change z i (e, xor (xor t (N.σ (N.pre (N.dec c o z)) e)) (N.σ c e)) = z i (e, t)
    rw [hp, key]

/-- `F(C, λ) = ∏_i F_i(C, λ)`, the product of the decoded factors of the words `x_i`,
at the outer string `o` and the new words `z`. -/
def F [Fintype ι] (o : N.Outer) (z : ι → E × Bool → Bool) (c : P) (l : Λ) : R :=
  ∏ i, N.X (i, false) (N.dec c o z) l

/-- `G(C, λ) = ∏_i G_i(C, λ)`, the product of the decoded factors of the words `y_i`. -/
def G [Fintype ι] (o : N.Outer) (z : ι → E × Bool → Bool) (c : P) (l : Λ) : R :=
  ∏ i, N.X (i, true) (N.dec c o z) l

variable [Fintype ι] [Fintype Λ] [Fintype P] [DecidableEq P] [DecidableEq D]

/-- The instance solved by the node. -/
@[reducible] def parent : Inst R := ⟨ι × Bool, P × (E → Bool), Λ, N.X⟩

/-- The first family of recursive calls, one for each `o` and `U ⊆ [d]`: `K/2` words
`z_i`, index `(λ, C₁)`, factors `F_i(C₁, λ)`, and "zero factors for invalid indices",
that is, unless `C₁ ∩ W_λ = U`. Its wanted table is `A(U)`. -/
@[reducible] def first (o : N.Outer) (U : Finset D) : Inst R :=
  ⟨ι, E × Bool → Bool, Λ × P, fun i z q =>
    if N.sel q.2 ∩ N.W q.1 = U then N.X (i, false) (N.dec q.2 o z) q.1 else 0⟩

/-- The second family, one for each `o` and `V ⊆ [d]`: index `(μ, C₂)`, factors
`G_i(C₂, μ)`, zero unless `C₂ ∖ W_μ = V`. Its wanted table is `A'(V)`. -/
@[reducible] def second (o : N.Outer) (V : Finset D) : Inst R :=
  ⟨ι, E × Bool → Bool, Λ × P, fun i z q =>
    if N.sel q.2 \ N.W q.1 = V then N.X (i, true) (N.dec q.2 o z) q.1 else 0⟩

/-- The third family, "one more recursive call per `C`, indexed by `(λ, C₁, C₂)` subject
to these two equalities and `C₁ ≠ C₂`, with factors `F_i(C₁, λ) G_i(C₂, λ)`". -/
@[reducible] def third (o : N.Outer) (c : P) : Inst R :=
  ⟨ι, E × Bool → Bool, Λ × P × P, fun i z q =>
    if q.2.1 ≠ q.2.2 ∧ N.sel q.2.1 ∩ N.W q.1 = N.sel c ∩ N.W q.1 ∧
        N.sel q.2.2 \ N.W q.1 = N.sel c \ N.W q.1
      then N.X (i, false) (N.dec q.2.1 o z) q.1 * N.X (i, true) (N.dec q.2.2 o z) q.1 else 0⟩

/-- **The value returned by the node** at the words `x`, from the tables `TA o U`,
`TA' o V`, `TC o C` returned by the three families of recursive calls: "at each `z`
compute the union convolution `H` of these arrays" and "subtract the remaining
terms". The selector, the outer string and `z` are read off from `x`. -/
def out [Fintype D] (TA TA' : N.Outer → Finset D → (ι → E × Bool → Bool) → R)
    (TC : N.Outer → P → (ι → E × Bool → Bool) → R) (x : ι × Bool → P × (E → Bool)) : R :=
  conv (fun U => TA (N.outer x) U (N.enc x)) (fun V => TA' (N.outer x) V (N.enc x))
    (N.sel (N.pre x)) - TC (N.outer x) (N.pre x) (N.enc x)

omit [Fintype P] [DecidableEq P] [DecidableEq D] in
/-- The wanted table of the node, in decoded form: `∑_λ F(C, λ) G(C, λ)`. -/
theorem parent_want (c : P) (o : N.Outer) (z : ι → E × Bool → Bool) :
    N.parent.want (N.dec c o z) = ∑ l, N.F o z c l * N.G o z c l := by
  change (∑ l, ∏ w : ι × Bool, N.X w (N.dec c o z) l) = _
  apply sum_congr rfl
  intro l _
  rw [Fintype.prod_prod_type]
  simp only [Fintype.prod_bool]
  rw [prod_mul_distrib, mul_comm]
  rfl

omit [DecidableEq P] in
/-- The wanted table of a child of the first family is `A(U)`. -/
theorem first_want (o : N.Outer) (U : Finset D) (z : ι → E × Bool → Bool) :
    (N.first o U).want z =
      ∑ q : Λ × P, if N.sel q.2 ∩ N.W q.1 = U then N.F o z q.2 q.1 else 0 := by
  change (∑ q : Λ × P, ∏ i : ι,
    (if N.sel q.2 ∩ N.W q.1 = U then N.X (i, false) (N.dec q.2 o z) q.1 else 0)) = _
  apply sum_congr rfl
  intro q _
  by_cases h : N.sel q.2 ∩ N.W q.1 = U
  · simp only [if_pos h]
    rfl
  · simp only [if_neg h]
    exact prod_eq_zero (mem_univ N.i₀) rfl

omit [DecidableEq P] in
/-- The wanted table of a child of the second family is `A'(V)`. -/
theorem second_want (o : N.Outer) (V : Finset D) (z : ι → E × Bool → Bool) :
    (N.second o V).want z =
      ∑ q : Λ × P, if N.sel q.2 \ N.W q.1 = V then N.G o z q.2 q.1 else 0 := by
  change (∑ q : Λ × P, ∏ i : ι,
    (if N.sel q.2 \ N.W q.1 = V then N.X (i, true) (N.dec q.2 o z) q.1 else 0)) = _
  apply sum_congr rfl
  intro q _
  by_cases h : N.sel q.2 \ N.W q.1 = V
  · simp only [if_pos h]
    rfl
  · simp only [if_neg h]
    exact prod_eq_zero (mem_univ N.i₀) rfl

/-- The wanted table of a child of the third family is the sum of the remaining terms. -/
theorem third_want (o : N.Outer) (c : P) (z : ι → E × Bool → Bool) :
    (N.third o c).want z =
      ∑ q : Λ × P × P, if q.2.1 ≠ q.2.2 ∧ N.sel q.2.1 ∩ N.W q.1 = N.sel c ∩ N.W q.1 ∧
        N.sel q.2.2 \ N.W q.1 = N.sel c \ N.W q.1
      then N.F o z q.2.1 q.1 * N.G o z q.2.2 q.1 else 0 := by
  change (∑ q : Λ × P × P, ∏ i : ι,
    (if q.2.1 ≠ q.2.2 ∧ N.sel q.2.1 ∩ N.W q.1 = N.sel c ∩ N.W q.1 ∧
        N.sel q.2.2 \ N.W q.1 = N.sel c \ N.W q.1
      then N.X (i, false) (N.dec q.2.1 o z) q.1 * N.X (i, true) (N.dec q.2.2 o z) q.1
      else 0)) = _
  apply sum_congr rfl
  intro q _
  by_cases h : q.2.1 ≠ q.2.2 ∧ N.sel q.2.1 ∩ N.W q.1 = N.sel c ∩ N.W q.1 ∧
        N.sel q.2.2 \ N.W q.1 = N.sel c \ N.W q.1
  · simp only [if_pos h]
    rw [prod_mul_distrib]
    rfl
  · simp only [if_neg h]
    exact prod_eq_zero (mem_univ N.i₀) rfl

/-- **One-step correctness.** If the three families of recursive calls return their
wanted tables, then the node returns its wanted table `F(x) = ∑_λ ∏_i X_i(x, λ)`.
The hypotheses are those of the paper: the selectors are distinct subsets of `[d]`
and each of them meets every directed difference `W_μ ∖ W_λ`. -/
theorem node_correct [Fintype D] (inj : Function.Injective N.sel)
    (meet : ∀ c, Meets N.W (N.sel c))
    (TA TA' : N.Outer → Finset D → (ι → E × Bool → Bool) → R)
    (TC : N.Outer → P → (ι → E × Bool → Bool) → R)
    (hA : ∀ o U, TA o U = (N.first o U).want)
    (hA' : ∀ o V, TA' o V = (N.second o V).want)
    (hC : ∀ o c, TC o c = (N.third o c).want) :
    N.out TA TA' TC = N.parent.want := by
  funext x
  have hx := N.dec_enc x
  conv_rhs => rw [← hx]
  rw [parent_want]
  unfold out
  simp only [hA, hA', hC, first_want, second_want, third_want]
  exact answerSel N.sel inj N.W (N.F (N.outer x) (N.enc x)) (N.G (N.outer x) (N.enc x))
    (N.pre x) (meet _)

end Node


namespace Node
variable [DecidableEq ι] (N : Node R ι Λ D P E)

/-- "Factors may depend on all words but not on the positions `S_λ` of [their own]
word", for the suffix positions `E_λ = I ∩ S_λ`: the factor of the word `w` takes the
same value on two tuples of words that agree everywhere except on the positions
`Es l` of the word `w`. -/
def Omits (Es : Λ → Finset E) : Prop :=
  ∀ (w : ι × Bool) (l : Λ) (x x' : ι × Bool → P × (E → Bool)),
    (∀ v, (x v).1 = (x' v).1) → (∀ v e, (v = w → e ∉ Es l) → (x v).2 e = (x' v).2 e) →
    N.X w x l = N.X w x' l

omit [CommRing R] in
/-- "In the first family each factor ignores `(e, σ_{C₁}(e))` of its own word for all
`e ∈ E_λ`." -/
theorem first_omits (Es : Λ → Finset E) (om : N.Omits Es) (i : ι) (c : P) (l : Λ)
    (o : N.Outer) (z z' : ι → E × Bool → Bool)
    (agree : ∀ j e t, (j = i → e ∈ Es l → t ≠ N.σ c e) → z j (e, t) = z' j (e, t)) :
    N.X (i, false) (N.dec c o z) l = N.X (i, false) (N.dec c o z') l := by
  apply om
  · intro v
    rfl
  · intro v e h
    change z v.1 (e, xor v.2 (N.σ c e)) = z' v.1 (e, xor v.2 (N.σ c e))
    apply agree
    intro hj he ht
    apply h ?_ he
    have hb : v.2 = false := by
      revert ht
      cases v.2 <;> cases N.σ c e <;> simp
    exact Prod.ext hj hb

omit [CommRing R] in
/-- "The second ignores `(e, 1 - σ_{C₂}(e))` for `e ∈ E_μ`." -/
theorem second_omits (Es : Λ → Finset E) (om : N.Omits Es) (i : ι) (c : P) (l : Λ)
    (o : N.Outer) (z z' : ι → E × Bool → Bool)
    (agree : ∀ j e t, (j = i → e ∈ Es l → t ≠ !N.σ c e) → z j (e, t) = z' j (e, t)) :
    N.X (i, true) (N.dec c o z) l = N.X (i, true) (N.dec c o z') l := by
  apply om
  · intro v
    rfl
  · intro v e h
    change z v.1 (e, xor v.2 (N.σ c e)) = z' v.1 (e, xor v.2 (N.σ c e))
    apply agree
    intro hj he ht
    apply h ?_ he
    have hb : v.2 = true := by
      revert ht
      cases v.2 <;> cases N.σ c e <;> simp
    exact Prod.ext hj hb

/-- The third family: "Where `e ∈ E_λ` and the swap bits differ, `(e, σ_{C₁}(e))` is
omitted by both factors." The factor `F_i(C₁,λ) G_i(C₂,λ)` of the child word `z_i`
does not depend on these positions of `z_i`. -/
theorem third_omits (Es : Λ → Finset E) (om : N.Omits Es) (i : ι) (c₁ c₂ : P) (l : Λ)
    (o : N.Outer) (z z' : ι → E × Bool → Bool)
    (agree : ∀ j e t, (j = i → e ∈ Es l → N.σ c₁ e ≠ N.σ c₂ e → t ≠ N.σ c₁ e) →
      z j (e, t) = z' j (e, t)) :
    N.X (i, false) (N.dec c₁ o z) l * N.X (i, true) (N.dec c₂ o z) l =
      N.X (i, false) (N.dec c₁ o z') l * N.X (i, true) (N.dec c₂ o z') l := by
  have h1 := N.first_omits Es om i c₁ l o z z' (fun j e t h =>
    agree j e t fun hj he _ => h hj he)
  have h2 := N.second_omits Es om i c₂ l o z z' (fun j e t h =>
    agree j e t fun hj he hne => by
      have := h hj he
      revert this hne
      cases t <;> cases N.σ c₁ e <;> cases N.σ c₂ e <;> simp)
  rw [h1, h2]

omit [CommRing R] [DecidableEq ι] in
/-- "These positions are common to all pairs of factors and number at least
`(s-r)/4`": the positions omitted in the third family are indexed by the `e ∈ E_λ`
where the two swap strings differ. Here `s'` stands for `s - r ≤ |E_λ|`. -/
theorem third_count (Es : Λ → Finset E) (s' : ℕ) (l : Λ) (c₁ c₂ : P)
    (hE : s' ≤ (Es l).card)
    (hσ : (Es l).card ≤ 4 * distOn (Es l) (N.σ c₁) (N.σ c₂)) :
    s' / 4 ≤ ((Es l).filter fun e => N.σ c₁ e ≠ N.σ c₂ e).card := by
  unfold distOn at hσ
  omega

omit [CommRing R] in
/-- "The total child volume is `2^((K-1)r) (2·2^d + 2^r) 2^(K(l-r)) = 5·2^(Kl)`", counted
in the model: the number of outer strings, times the number of children per outer
string (one for each `U ⊆ [d]`, one for each `V ⊆ [d]`, one for each selector), times
the volume of a child (the number of tuples `z`), is five times the volume of the
node (the number of tuples of words). Here `|P| = 2^r` and `|D| = d = r + 1`. -/
theorem children_volume [Fintype ι] [Fintype P] [DecidableEq P] [Fintype D] [Fintype E]
    [DecidableEq E] (r : ℕ) (hP : Fintype.card P = 2 ^ r) (hD : Fintype.card D = r + 1) :
    Fintype.card N.Outer * (2 * Fintype.card (Finset D) + Fintype.card P) *
        Fintype.card (ι → E × Bool → Bool) =
      5 * Fintype.card (ι × Bool → P × (E → Bool)) := by
  have k1 : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨N.i₀⟩
  have cO : Fintype.card N.Outer = 2 ^ ((2 * Fintype.card ι - 1) * r) := by
    rw [Fintype.card_fun, hP, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      Fintype.card_prod, Fintype.card_bool, ← pow_mul, mul_comm (Fintype.card ι) 2, mul_comm r]
  have cZ : Fintype.card (ι → E × Bool → Bool) =
      2 ^ (2 * Fintype.card ι * (r + Fintype.card E - r)) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, ← pow_mul,
      Nat.add_sub_cancel_left]
    congr 1
    ring
  have cX : Fintype.card (ι × Bool → P × (E → Bool)) =
      2 ^ (2 * Fintype.card ι * (r + Fintype.card E)) := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, hP,
      Fintype.card_bool, ← pow_add, ← pow_mul]
    congr 1
    ring
  rw [cO, cZ, cX, Fintype.card_finset, hD, hP]
  exact volume (2 * Fintype.card ι) (r + Fintype.card E) r (by omega) (by omega)

end Node

/-- **The whole recursion.** `Solved j I T` says that the table `T` is the output of the
recursion of depth `j` on the instance `I`.

* `base`: when `K = 1` the output is the plain sum over the index. (The paper computes
  this sum by one transform; that is `base_correct`.)
* `node`: a node with `K ≥ 2` words. Its three families of children are solved
  recursively, and its output is `Node.out`: convolve the first two families at each
  `z` and subtract the third.
* `recode`: between two levels the paper re-encodes an instance: the words are paired
  ("Pair the words as `(x_i, y_i)`", the bijection `eι`), each word is split into its
  `r`-bit prefix and its suffix (the bijection `eW`), and the index is re-encoded as a
  bit string, with "zero factors for invalid indices" (the injection `g`; for an
  index outside its range some factor is zero).

The constructor `node` asks for what correctness needs: `sel` is injective and all
`sel c` are selectors. The parameter `spec` is a condition on the sizes `|Λ|`, `|D|`,
`|P|` of every node; the sizes of the paper (`|Λ| = 2^β`, `d = 48β`, `|P| = 2^(d-1)`)
are `paperSpec`, and `paper_recursion` shows that the recursion with these sizes can
be run on every instance that satisfies the invariant. -/
inductive Solved (spec : ℕ → ℕ → ℕ → Prop) : ℕ → (I : Inst R) → ((I.ι → I.Wd) → R) → Prop
  | base (I : Inst R) [Unique I.ι] : Solved spec 0 I (fun x => ∑ l, I.X default x l)
  | node {j : ℕ} {ι Λ D P E : Type} [Fintype ι] [DecidableEq ι] [Fintype Λ] [Fintype P]
      [DecidableEq P] [Inhabited P] [DecidableEq D] [Fintype D]
      (N : Node R ι Λ D P E)
      (ok : spec (Fintype.card Λ) (Fintype.card D) (Fintype.card P))
      (inj : Function.Injective N.sel)
      (meet : ∀ c, Meets N.W (N.sel c))
      (TA TA' : N.Outer → Finset D → (ι → E × Bool → Bool) → R)
      (TC : N.Outer → P → (ι → E × Bool → Bool) → R)
      (hA : ∀ o U, Solved spec j (N.first o U) (TA o U))
      (hA' : ∀ o V, Solved spec j (N.second o V) (TA' o V))
      (hC : ∀ o c, Solved spec j (N.third o c) (TC o c)) :
      Solved spec (j + 1) N.parent (N.out TA TA' TC)
  | recode {j : ℕ} (I J : Inst R) (eι : I.ι ≃ J.ι) (eW : I.Wd ≃ J.Wd) (g : I.Λ → J.Λ)
      (ginj : Function.Injective g)
      (hX : ∀ i x l, J.X (eι i) (fun k => eW (x (eι.symm k))) (g l) = I.X i x l)
      (zero : ∀ l, l ∉ Set.range g → ∀ x, ∃ i, J.X i x l = 0)
      (T : (J.ι → J.Wd) → R) (h : Solved spec j J T) :
      Solved spec j I (fun x => T (fun k => eW (x (eι.symm k))))

/-- **Correctness of the whole recursion**, by induction on the depth: the output is
the table `F(x) = ∑_λ ∏_i X_i(x, λ)`. -/
theorem Solved.correct {spec : ℕ → ℕ → ℕ → Prop} {j : ℕ} {I : Inst R}
    {T : (I.ι → I.Wd) → R} (h : Solved spec j I T) :
    T = I.want := by
  induction h with
  | base I =>
    funext x
    unfold Inst.want
    apply sum_congr rfl
    intro l _
    rw [Fintype.prod_unique]
  | node N ok inj meet TA TA' TC _ _ _ ihA ihA' ihC =>
    exact N.node_correct inj meet TA TA' TC ihA ihA' ihC
  | recode I J eι eW g ginj hX zero T _ ih =>
    rw [ih]
    funext x
    unfold Inst.want
    symm
    apply sum_of_injOn g ginj.injOn (fun _ _ => mem_coe.mpr (mem_univ _))
    · intro l' _ hl'
      obtain ⟨i, hi⟩ := zero l' (fun ⟨l, hl⟩ => hl' ⟨l, mem_coe.mpr (mem_univ l), hl⟩)
        (fun k => eW (x (eι.symm k)))
      exact prod_eq_zero (mem_univ i) hi
    · intro l _
      rw [← Equiv.prod_comp eι]
      apply prod_congr rfl
      intro i _
      exact (hX i x l).symm

/-- An instance at depth `j` of the recursion has `K = 2^j` words. -/
theorem Solved.words {spec : ℕ → ℕ → ℕ → Prop} {j : ℕ} {I : Inst R}
    {T : (I.ι → I.Wd) → R} (h : Solved spec j I T) :
    Fintype.card I.ι = 2 ^ j := by
  induction h with
  | base I => simp [Fintype.card_unique]
  | node N ok inj meet TA TA' TC _ _ _ ihA ihA' ihC =>
    have := ihA (fun _ => default) ∅
    rw [pow_succ, ← this]
    simp [Fintype.card_prod]
  | recode I J eι eW g ginj hX zero T _ ih =>
    rw [← ih]
    exact Fintype.card_congr eι

/-- The recursion can be run on every instance with `2^j` words: `Solved j I T` holds for
some table `T`. This is a check that `Solved` is not an empty notion at any depth, so
that `Solved.correct` is not vacuous. The nodes built in this proof are *not* the
nodes of the paper: they use a trivial splitting of the words (the whole word is the
prefix, the suffix is empty) and a trivial family of selectors, and no condition on
the sizes. For the recursion with the sizes of the paper see `paper_recursion`. -/
theorem Solved.exists (j : ℕ) : ∀ (I : Inst R) [Fintype I.Wd] [Nonempty I.Wd],
    Fintype.card I.ι = 2 ^ j → ∃ T, Solved (fun _ _ _ => True) j I T := by
  classical
  induction j with
  | zero =>
    intro I _ _ hc
    obtain ⟨u⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp (by simpa using hc)
    exact ⟨_, Solved.base I⟩
  | succ j ih =>
    intro I _ _ hc
    have eι : I.ι ≃ Fin (2 ^ j) × Bool := Fintype.equivOfCardEq (by
      rw [hc, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, pow_succ])
    have : Inhabited I.Wd := Classical.inhabited_of_nonempty ‹_›
    let N : Node R (Fin (2 ^ j)) I.Λ (I.Λ ⊕ I.Wd) I.Wd Empty :=
      { X := fun w x l => I.X (eι.symm w) (fun k => (x (eι k)).1) l
        W := fun l => {Sum.inl l}
        sel := fun p => {Sum.inr p}ᶜ
        σ := fun _ _ => false
        i₀ := ⟨0, by positivity⟩ }
    have inj : Function.Injective N.sel := fun a b h =>
      Sum.inr_injective (singleton_injective (compl_injective h))
    have meet : ∀ c, Meets N.W (N.sel c) := by
      intro c l m ne
      rw [not_disjoint_iff]
      refine ⟨Sum.inl m, ?_, ?_⟩
      · simp [N]
      · simp [N, ne.symm]
    choose TA hTA using fun (o : N.Outer) (U : Finset (I.Λ ⊕ I.Wd)) =>
      ih (N.first o U) (Fintype.card_fin _)
    choose TA' hTA' using fun (o : N.Outer) (V : Finset (I.Λ ⊕ I.Wd)) =>
      ih (N.second o V) (Fintype.card_fin _)
    choose TC hTC using fun (o : N.Outer) (c : I.Wd) =>
      ih (N.third o c) (Fintype.card_fin _)
    have hN := Solved.node N trivial inj meet TA TA' TC hTA hTA' hTC
    exact ⟨_, Solved.recode I N.parent eι (Equiv.prodUnique I.Wd (Empty → Bool)).symm id
      Function.injective_id (fun i x l => by simp [N]) (fun l hl => (hl ⟨l, rfl⟩).elim) _ hN⟩

omit [CommRing R] in
/-- **A node with the parameters of the paper.** For an index of `β ≥ 1` bits
(`|Λ| = 2^β`), a ground set `D` of `d = 48β` elements, `r = d - 1` bit prefixes, suffix
positions `E`, sets `Es l = E_λ` of at least `s'` positions (`s' = s - r` in the
paper) with `r + β ≤ ⌊s'/8⌋`, and any table of factors `X`, there is a node whose index
sets have all directed differences of size at least `4β`, whose `2^r` selectors are
distinct and meet all differences, and whose swap strings pairwise differ on at least
a quarter of each `E_λ`. So `Node.node_correct` applies to it, and the third family
omits at least `s'/4` positions (`Node.third_count`). -/
theorem paperNode (β : ℕ) (hβ : 1 ≤ β) {ι Λ D E : Type} [Fintype D] [DecidableEq D]
    [Fintype Λ] [Fintype E] [DecidableEq E]
    (hD : Fintype.card D = 48 * β) (hΛ : Fintype.card Λ = 2 ^ β)
    (X : ι × Bool → (ι × Bool → (Fin (48 * β - 1) → Bool) × (E → Bool)) → Λ → R) (i₀ : ι)
    (Es : Λ → Finset E) (s' : ℕ) (hE : ∀ l, s' ≤ (Es l).card)
    (h : (48 * β - 1) + β ≤ s' / 8) :
    ∃ N : Node R ι Λ D (Fin (48 * β - 1) → Bool) E, N.X = X ∧ N.i₀ = i₀ ∧
      (∀ l m, l ≠ m → 4 * β ≤ (N.W m \ N.W l).card) ∧
      Function.Injective N.sel ∧ (∀ c, Meets N.W (N.sel c)) ∧
      ∀ c c', c ≠ c' → ∀ l, (Es l).card ≤ 4 * distOn (Es l) (N.σ c) (N.σ c') := by
  obtain ⟨W, sel, far, inj, meet⟩ := selectorFamily β hβ hD hΛ
  obtain ⟨σ, hσ⟩ := swapStrings Es β (48 * β - 1) s' hβ hΛ hE h
  exact ⟨⟨X, W, sel, σ, i₀⟩, rfl, rfl, far, inj, meet, hσ⟩

/-- The definition of an instance, for words that are bit strings on a set `L` of
positions: "factors `X_i(·, λ)` that may depend on all words but not on the positions
`S_λ` of word `x_i`". -/
def BitOmits {ι L Λ : Type} (X : ι → (ι → L → Bool) → Λ → R) (S : Λ → Finset L) : Prop :=
  ∀ (i : ι) (l : Λ) (x x' : ι → L → Bool),
    (∀ k p, (k = i → p ∉ S l) → x k p = x' k p) → X i x l = X i x' l

omit [CommRing R] in
/-- Splitting off a prefix on the positions `A` loses at most `|A|` omitted positions:
`|E_λ| ≥ |S_λ| - r` for `E_λ = I ∩ S_λ`. -/
theorem suffix_count {L A E : Type} [Fintype A] [Fintype E] (eL : L ≃ A ⊕ E)
    (S : Finset L) [DecidablePred fun e : E => eL.symm (Sum.inr e) ∈ S] :
    S.card ≤ Fintype.card A + (univ.filter fun e : E => eL.symm (Sum.inr e) ∈ S).card := by
  classical
  have sub : S ⊆ (univ : Finset A).image (fun a => eL.symm (Sum.inl a)) ∪
      (univ.filter fun e : E => eL.symm (Sum.inr e) ∈ S).image
        (fun e => eL.symm (Sum.inr e)) := by
    intro p hp
    rcases h : eL p with a | e
    · exact mem_union_left _ (mem_image.mpr ⟨a, mem_univ _, by
        rw [← h, Equiv.symm_apply_apply]⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, by
        rw [← h, Equiv.symm_apply_apply]; exact hp⟩, by rw [← h, Equiv.symm_apply_apply]⟩)
  calc S.card ≤ _ := card_le_card sub
    _ ≤ _ + _ := card_union_le _ _
    _ ≤ Fintype.card A + _ :=
        Nat.add_le_add (card_image_le.trans (le_of_eq card_univ)) card_image_le

namespace Node
variable {ι Λ D P E : Type} [DecidableEq ι] [Fintype ι] [Fintype Λ] [Fintype P]
  [DecidableEq P] [DecidableEq D] [DecidableEq E] (N : Node R ι Λ D P E)

omit [DecidableEq P] in
/-- A child of the first family is an instance on the positions `I × {0,1}`: its factor
for the index `(λ, C₁)` omits the positions `(e, σ_{C₁}(e))`, `e ∈ E_λ`, of its own
word. -/
theorem first_child_omits (Es : Λ → Finset E) (om : N.Omits Es) (o : N.Outer)
    (U : Finset D) :
    BitOmits (N.first o U).X (fun q : Λ × P => (Es q.1).image fun e => (e, N.σ q.2 e)) := by
  intro i q z z' agree
  have key := N.first_omits Es om i q.2 q.1 o z z' (by
    intro j e t h
    apply agree
    intro hj hmem
    obtain ⟨e', he', heq⟩ := mem_image.mp hmem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact h hj he' rfl)
  change (if N.sel q.2 ∩ N.W q.1 = U then N.X (i, false) (N.dec q.2 o z) q.1 else 0) =
    (if N.sel q.2 ∩ N.W q.1 = U then N.X (i, false) (N.dec q.2 o z') q.1 else 0)
  rw [key]

omit [DecidableEq P] in
/-- A child of the second family omits the positions `(e, 1 - σ_{C₂}(e))`, `e ∈ E_μ`. -/
theorem second_child_omits (Es : Λ → Finset E) (om : N.Omits Es) (o : N.Outer)
    (V : Finset D) :
    BitOmits (N.second o V).X (fun q : Λ × P => (Es q.1).image fun e => (e, !N.σ q.2 e)) := by
  intro i q z z' agree
  have key := N.second_omits Es om i q.2 q.1 o z z' (by
    intro j e t h
    apply agree
    intro hj hmem
    obtain ⟨e', he', heq⟩ := mem_image.mp hmem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact h hj he' rfl)
  change (if N.sel q.2 \ N.W q.1 = V then N.X (i, true) (N.dec q.2 o z) q.1 else 0) =
    (if N.sel q.2 \ N.W q.1 = V then N.X (i, true) (N.dec q.2 o z') q.1 else 0)
  rw [key]

/-- The positions omitted by a child of the third family, for the index `(λ, C₁, C₂)`:
the `(e, σ_{C₁}(e))` with `e ∈ E_λ` where the swap bits differ. For an invalid index
with `C₁ = C₂` the factors are zero and omit everything. -/
def thirdOmitted [Fintype E] (Es : Λ → Finset E) (q : Λ × P × P) : Finset (E × Bool) :=
  if q.2.1 ≠ q.2.2 then
    ((Es q.1).filter fun e => N.σ q.2.1 e ≠ N.σ q.2.2 e).image fun e => (e, N.σ q.2.1 e)
  else univ

/-- A child of the third family is an instance omitting `thirdOmitted`. -/
theorem third_child_omits [Fintype E] (Es : Λ → Finset E) (om : N.Omits Es) (o : N.Outer)
    (c : P) : BitOmits (N.third o c).X (N.thirdOmitted Es) := by
  intro i q z z' agree
  change (if q.2.1 ≠ q.2.2 ∧ N.sel q.2.1 ∩ N.W q.1 = N.sel c ∩ N.W q.1 ∧
        N.sel q.2.2 \ N.W q.1 = N.sel c \ N.W q.1
      then N.X (i, false) (N.dec q.2.1 o z) q.1 * N.X (i, true) (N.dec q.2.2 o z) q.1
      else 0) =
    (if q.2.1 ≠ q.2.2 ∧ N.sel q.2.1 ∩ N.W q.1 = N.sel c ∩ N.W q.1 ∧
        N.sel q.2.2 \ N.W q.1 = N.sel c \ N.W q.1
      then N.X (i, false) (N.dec q.2.1 o z') q.1 * N.X (i, true) (N.dec q.2.2 o z') q.1
      else 0)
  by_cases hne : q.2.1 ≠ q.2.2
  · have key := N.third_omits Es om i q.2.1 q.2.2 q.1 o z z' (by
      intro j e t h
      apply agree
      intro hj hmem
      unfold thirdOmitted at hmem
      rw [if_pos hne] at hmem
      obtain ⟨e', he', heq⟩ := mem_image.mp hmem
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact h hj (mem_filter.mp he').1 (mem_filter.mp he').2 rfl)
    rw [key]
  · have no : ¬ (q.2.1 ≠ q.2.2 ∧ N.sel q.2.1 ∩ N.W q.1 = N.sel c ∩ N.W q.1 ∧
        N.sel q.2.2 \ N.W q.1 = N.sel c \ N.W q.1) := fun h => hne h.1
    rw [if_neg no, if_neg no]

omit [CommRing R] [DecidableEq ι] [Fintype ι] [Fintype Λ] [Fintype P] [DecidableEq D] in
/-- "These positions ... number at least `(s-r)/4`", for every index of the third
family. Here `s'` stands for `s - r`. -/
theorem third_child_card [Fintype E] (Es : Λ → Finset E) (s' : ℕ)
    (hE : ∀ l, s' ≤ (Es l).card)
    (hσ : ∀ c c', c ≠ c' → ∀ l, (Es l).card ≤ 4 * distOn (Es l) (N.σ c) (N.σ c'))
    (q : Λ × P × P) : s' / 4 ≤ (N.thirdOmitted Es q).card := by
  unfold thirdOmitted
  have h1 := hE q.1
  by_cases hne : q.2.1 ≠ q.2.2
  · rw [if_pos hne, card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]
    have h2 := hσ _ _ hne q.1
    unfold distOn at h2
    omega
  · rw [if_neg hne, card_univ, Fintype.card_prod, Fintype.card_bool]
    have h2 := card_le_univ (Es q.1)
    omega

end Node

end Node

/-! ## Cost -/
section Cost

/-- `r = d - 1 < 48β`. -/
theorem r_lt (β : ℕ) (hβ : 1 ≤ β) : 48 * β - 1 < 48 * β := by omega

/-- "The new index length is `β + 2r ≤ 128β`." -/
theorem index_length (β : ℕ) : β + 2 * (48 * β - 1) ≤ 128 * β := by omega

/-- "The new omission bound is at least `s/8`": `(s - r)/4 ≥ s/8` under the invariant
`s ≥ 1024 K^10 β`. -/
theorem omission (K s β : ℕ) (hK : 1 ≤ K) (h : 1024 * K ^ 10 * β ≤ s) :
    s / 8 ≤ (s - (48 * β - 1)) / 4 := by
  have k1 : 1 ≤ K ^ 10 := Nat.one_le_pow _ _ hK
  have : 1024 * β ≤ s := by nlinarith
  omega

/-- "since `(s-r)/8 > r+β`", used for the swap strings. -/
theorem sigma_room (K s β : ℕ) (hK : 1 ≤ K) (hβ : 1 ≤ β) (h : 1024 * K ^ 10 * β ≤ s) :
    (48 * β - 1) + β < (s - (48 * β - 1)) / 8 := by
  have k1 : 1 ≤ K ^ 10 := Nat.one_le_pow _ _ hK
  have : 1024 * β ≤ s := by nlinarith
  omega

/-- "testing at most `2^r 2^(l-r) 2^(r+β) ≤ 2^(Kl)` triples" (`K ≥ 2`, `s ≤ l`). -/
theorem triples (K l s β r : ℕ) (hK : 2 ≤ K) (hs : s ≤ l) (h : 1024 * β ≤ s)
    (hr : r ≤ 48 * β) : 2 ^ r * 2 ^ (l - r) * 2 ^ (r + β) ≤ 2 ^ (K * l) := by
  rw [← pow_add, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have : 2 * l ≤ K * l := Nat.mul_le_mul_right l hK
  omega

/-- "There are at most `2^(β+l-s) ≤ 2^l` coefficients to insert" (`K = 1`), and also
"each child table of factors has at most `K` times its output volume in entries": a
table over `β` index bits and all but `s` of `L` word bits has at most `2^L` entries
when `β ≤ s`. -/
theorem stored (β L s : ℕ) (h : β ≤ s) : 2 ^ (β + L - s) ≤ 2 ^ L :=
  Nat.pow_le_pow_right (by decide) (by omega)

/-- "Total word length never increases": `K/2` words of length `2(l - r)`. -/
theorem word_length (K l r : ℕ) : K / 2 * (2 * (l - r)) ≤ K * l := by
  have h1 : K / 2 * 2 ≤ K := Nat.div_mul_le_self K 2
  calc K / 2 * (2 * (l - r)) = K / 2 * 2 * (l - r) := by ring
    _ ≤ K * (l - r) := Nat.mul_le_mul_right _ h1
    _ ≤ K * l := Nat.mul_le_mul_left _ (Nat.sub_le l r)

/-- **The invariant passes to all three families of children.** A child has `K` words
when its parent has `2K`; its index length `β'` is at most `128β` (`β + r` in the
first two families and `β + 2r` in the third, see `index_length`), and its omission
bound `s'` is at least `(s - r)/4` (`s - r` in the first two families, see
`Node.third_count` for the third). -/
theorem child_invariant (K s β β' s' : ℕ) (hK : 1 ≤ K) (h : 1024 * (2 * K) ^ 10 * β ≤ s)
    (hβ' : β' ≤ 128 * β) (hs' : (s - (48 * β - 1)) / 4 ≤ s') :
    1024 * K ^ 10 * β' ≤ s' :=
  (Nat.mul_le_mul_left _ hβ').trans
    ((invariant K s β (48 * β - 1) hK (by omega) h).trans hs')

/-- `1 + 5 + ... + 5^j = (5^(j+1) - 1)/4`. -/
theorem geom5 (j : ℕ) : 4 * ∑ t ∈ range (j + 1), 5 ^ t + 1 = 5 ^ (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ, pow_succ 5 (j + 1)]
    omega

/-- **The cost recurrence.** `T j v` bounds the running time on instances with `2^j`
words and volume `v`, and `p` bounds the local work per unit of volume (a polynomial
in `Kl` and `w`; it can be taken the same at all levels because the total word length
never increases). A leaf costs at most `p v`. A node costs at most `p v` plus the cost
of its children, whose volumes add up to at most `5 v` (`Convolution.volume`). Then
the cost is at most `p v (1 + 5 + ... + 5^j)`. -/
theorem cost_bound (p : ℕ) (T : ℕ → ℕ → ℕ) (leaf : ∀ v, T 0 v ≤ p * v)
    (node : ∀ j v, ∃ (n : ℕ) (vc : Fin n → ℕ), ∑ i, vc i ≤ 5 * v ∧
      T (j + 1) v ≤ p * v + ∑ i, T j (vc i)) :
    ∀ j v, T j v ≤ p * v * ∑ t ∈ range (j + 1), 5 ^ t := by
  intro j
  induction j with
  | zero =>
    intro v
    simpa using leaf v
  | succ j ih =>
    intro v
    obtain ⟨n, vc, hv, hT⟩ := node j v
    have step : ∑ t ∈ range (j + 1 + 1), 5 ^ t = 1 + 5 * ∑ t ∈ range (j + 1), 5 ^ t := by
      rw [sum_range_succ' _ (j + 1), mul_sum, add_comm]
      simp [pow_succ, mul_comm]
    calc T (j + 1) v ≤ p * v + ∑ i, T j (vc i) := hT
      _ ≤ p * v + ∑ i, p * vc i * ∑ t ∈ range (j + 1), 5 ^ t :=
          Nat.add_le_add_left (sum_le_sum fun i _ => ih (vc i)) _
      _ = p * v + p * (∑ t ∈ range (j + 1), 5 ^ t) * ∑ i, vc i := by
          rw [mul_sum]
          congr 1
          apply sum_congr rfl
          intro i _
          ring
      _ ≤ p * v + p * (∑ t ∈ range (j + 1), 5 ^ t) * (5 * v) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ hv) _
      _ = p * v * (1 + 5 * ∑ t ∈ range (j + 1), 5 ^ t) := by ring
      _ = p * v * ∑ t ∈ range (j + 1 + 1), 5 ^ t := by rw [step]

/-- **The closed form.** "Over `log K` levels the volume overhead is polynomial in `K`":
with `K = 2^j` words the cost is at most `2 K^3` times the local cost `p v` of the
root. With `v = 2^(KM)` and `p = (KMw)^(O(1))` this is the bound of Lemma 2.2. -/
theorem cost_closed (p : ℕ) (T : ℕ → ℕ → ℕ) (leaf : ∀ v, T 0 v ≤ p * v)
    (node : ∀ j v, ∃ (n : ℕ) (vc : Fin n → ℕ), ∑ i, vc i ≤ 5 * v ∧
      T (j + 1) v ≤ p * v + ∑ i, T j (vc i)) (j v : ℕ) :
    T j v ≤ 2 * (2 ^ j) ^ 3 * (p * v) := by
  have h := cost_bound p T leaf node j v
  have g := geom5 j
  have k : 5 ^ j ≤ (2 ^ j) ^ 3 := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) j
  have s : ∑ t ∈ range (j + 1), 5 ^ t ≤ 2 * (2 ^ j) ^ 3 := by
    rw [pow_succ] at g
    omega
  calc T j v ≤ p * v * ∑ t ∈ range (j + 1), 5 ^ t := h
    _ ≤ p * v * (2 * (2 ^ j) ^ 3) := Nat.mul_le_mul_left _ s
    _ = 2 * (2 ^ j) ^ 3 * (p * v) := by ring

end Cost

/-! ## The invariant in the model -/
section Invariant
namespace Node
variable {R : Type} [CommRing R] {ι Λ D P E : Type} [DecidableEq ι] [Fintype ι] [Fintype Λ]
  [Fintype P] [DecidableEq P] [DecidableEq D] [DecidableEq E] (N : Node R ι Λ D P E)

/-- **"Proving the invariant"**, in the model. Let a node with `2K` words satisfy the
invariant `s ≥ 1024 (2K)^10 β`, with `2^β` indices, `r = 48β - 1` bit prefixes, factors
omitting the suffix positions `E_λ` of their own word, `|E_λ| ≥ s - r`, and swap
strings that pairwise differ on a quarter of each `E_λ`. Then every child, in each of
the three families, is again an instance (`BitOmits`) with `K` words, with `2^β'`
indices and with at least `s'` omitted positions for every index, and
`s' ≥ 1024 K^10 β'`: here `β' = β + r`, `s' = s - r` in the first two families and
`β' = β + 2r`, `s' = (s - r)/4` in the third. -/
theorem children_invariant [Fintype E] (β s : ℕ)
    (inv : 1024 * (2 * Fintype.card ι) ^ 10 * β ≤ s)
    (hΛ : Fintype.card Λ = 2 ^ β) (hP : Fintype.card P = 2 ^ (48 * β - 1))
    (Es : Λ → Finset E) (om : N.Omits Es) (hE : ∀ l, s - (48 * β - 1) ≤ (Es l).card)
    (hσ : ∀ c c', c ≠ c' → ∀ l, (Es l).card ≤ 4 * distOn (Es l) (N.σ c) (N.σ c')) :
    (∀ o U, ∃ S' : Λ × P → Finset (E × Bool), BitOmits (N.first o U).X S' ∧
      (∀ q, s - (48 * β - 1) ≤ (S' q).card) ∧
      Fintype.card (Λ × P) = 2 ^ (β + (48 * β - 1)) ∧
      1024 * Fintype.card ι ^ 10 * (β + (48 * β - 1)) ≤ s - (48 * β - 1)) ∧
    (∀ o V, ∃ S' : Λ × P → Finset (E × Bool), BitOmits (N.second o V).X S' ∧
      (∀ q, s - (48 * β - 1) ≤ (S' q).card) ∧
      Fintype.card (Λ × P) = 2 ^ (β + (48 * β - 1)) ∧
      1024 * Fintype.card ι ^ 10 * (β + (48 * β - 1)) ≤ s - (48 * β - 1)) ∧
    (∀ o c, ∃ S' : Λ × P × P → Finset (E × Bool), BitOmits (N.third o c).X S' ∧
      (∀ q, (s - (48 * β - 1)) / 4 ≤ (S' q).card) ∧
      Fintype.card (Λ × P × P) = 2 ^ (β + 2 * (48 * β - 1)) ∧
      1024 * Fintype.card ι ^ 10 * (β + 2 * (48 * β - 1)) ≤ (s - (48 * β - 1)) / 4) := by
  have hK : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨N.i₀⟩
  have c2 : Fintype.card (Λ × P) = 2 ^ (β + (48 * β - 1)) := by
    rw [Fintype.card_prod, hΛ, hP, pow_add]
  have c3 : Fintype.card (Λ × P × P) = 2 ^ (β + 2 * (48 * β - 1)) := by
    rw [Fintype.card_prod, Fintype.card_prod, hΛ, hP, two_mul, pow_add, pow_add]
  have i2 : 1024 * Fintype.card ι ^ 10 * (β + (48 * β - 1)) ≤ s - (48 * β - 1) :=
    child_invariant _ s β _ _ hK inv (by omega) (Nat.div_le_self _ _)
  have i3 : 1024 * Fintype.card ι ^ 10 * (β + 2 * (48 * β - 1)) ≤ (s - (48 * β - 1)) / 4 :=
    child_invariant _ s β _ _ hK inv (by omega) le_rfl
  refine ⟨fun o U => ⟨_, N.first_child_omits Es om o U, fun q => ?_, c2, i2⟩,
    fun o V => ⟨_, N.second_child_omits Es om o V, fun q => ?_, c2, i2⟩,
    fun o c => ⟨_, N.third_child_omits Es om o c, N.third_child_card Es _ hE hσ, c3, i3⟩⟩
  · rw [card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]
    exact hE q.1
  · rw [card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]
    exact hE q.1

end Node

variable {R : Type} [CommRing R]

/-- Splitting a bit string on the positions `L` into its parts on `A` (the prefix) and
on `E` (the suffix), along a bijection of `L` with the disjoint union. -/
def splitEquiv {L A E : Type} (eL : L ≃ A ⊕ E) : (L → Bool) ≃ (A → Bool) × (E → Bool) where
  toFun f := (fun a => f (eL.symm (Sum.inl a)), fun e => f (eL.symm (Sum.inr e)))
  invFun ab := fun p => Sum.elim ab.1 ab.2 (eL p)
  left_inv f := by
    funext p
    change Sum.elim (fun a => f (eL.symm (Sum.inl a))) (fun e => f (eL.symm (Sum.inr e)))
      (eL p) = f p
    rcases h : eL p with a | e
    · simp only [Sum.elim_inl]
      rw [← h, Equiv.symm_apply_apply]
    · simp only [Sum.elim_inr]
      rw [← h, Equiv.symm_apply_apply]
  right_inv ab := by
    apply Prod.ext
    · funext a
      simp
    · funext e
      simp

/-- An instance as in "Instances": the words are bit strings on a set `L` of positions
(`|L| = l`), and `S l ⊆ L` is the set `S_λ`. -/
structure PInst (R : Type) where
  ι : Type
  L : Type
  Λ : Type
  [fι : Fintype ι]
  [fL : Fintype L]
  [dL : DecidableEq L]
  [fΛ : Fintype Λ]
  X : ι → (ι → L → Bool) → Λ → R
  S : Λ → Finset L

attribute [instance] PInst.fι PInst.fL PInst.dL PInst.fΛ

/-- The underlying instance. -/
@[reducible] def PInst.inst (I : PInst R) : Inst R := ⟨I.ι, I.L → Bool, I.Λ, I.X⟩

/-- The hypotheses the paper keeps on an instance with `K = 2^j` words and an index of
`β ≥ 1` bits: the factors do not depend on the positions `S_λ` of their own word, and
the invariant `s := min_λ |S_λ| ≥ 1024 K^10 β`. (Here `s` is any lower bound.) The
instance of Lemma 2.2 is the case `S_λ = L`, `s = M`. -/
def PInst.Good (I : PInst R) (j β s : ℕ) : Prop :=
  Fintype.card I.ι = 2 ^ j ∧ Fintype.card I.Λ = 2 ^ β ∧ 1 ≤ β ∧ (∀ l, s ≤ (I.S l).card) ∧
    1024 * (2 ^ j) ^ 10 * β ≤ s ∧ BitOmits I.X I.S

/-- **The case `K = 1` for bit strings.** The table returned at a leaf of the recursion
(`Solved.base`: the plain sum over the index) is what the transform algorithm of
"Instances" computes: identify the word `x` with the set of its one positions, let the
factor of the index `λ` be an array on the subsets of its visible positions `L ∖ S_λ`,
invert the transform on each factor, add the coefficients into one array
(`baseArray`) and transform it once. -/
theorem base_bits (I : PInst R) [Unique I.ι] (om : BitOmits I.X I.S)
    (x : I.ι → I.L → Bool) :
    ∑ l, I.X default x l =
      zeta (baseArray (fun l => univ \ I.S l)
        (fun l U => I.X default (fun _ p => decide (p ∈ U)) l))
        (univ.filter fun p => x default p = true) := by
  rw [base_correct]
  apply sum_congr rfl
  intro l _
  apply om
  intro k p hk
  have hk' : p ∉ I.S l := hk (Subsingleton.elim _ _)
  have hd : k = default := Subsingleton.elim _ _
  subst hd
  simp [hk']

/-- The sizes of a node of the paper: `2^β` indices with `β ≥ 1`, `d = 48β`, and
`2^r` selectors with `r = d - 1`. -/
def paperSpec (a d p : ℕ) : Prop :=
  ∃ β, 1 ≤ β ∧ a = 2 ^ β ∧ d = 48 * β ∧ p = 2 ^ (48 * β - 1)

/-- **The recursion of the paper can be run, and the invariant is maintained.** On
every instance that satisfies the hypotheses kept by the paper (`PInst.Good`), the
recursion exists with nodes of the sizes of the paper at every level. At each node the
words are split into an `r`-bit prefix and a suffix (possible because `r < s ≤ l`), the
sets `W_λ`, the selectors and the swap strings are those of `paperNode`, and every
child again satisfies the hypotheses, with `β' = β + r` or `β + 2r` and `s' = s - r` or
`(s - r)/4` (`Node.children_invariant`). By `Solved.correct` the table computed is
`F`. -/
theorem paper_recursion (j : ℕ) : ∀ (β s : ℕ) (I : PInst R), I.Good j β s →
    ∃ T, Solved paperSpec j I.inst T := by
  induction j with
  | zero =>
    intro β s I h
    obtain ⟨hι, -⟩ := h
    obtain ⟨u⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp (by simpa using hι)
    exact ⟨_, @Solved.base R _ paperSpec I.inst u⟩
  | succ j ih =>
    intro β s I h
    obtain ⟨hι, hΛ, hβ, hS, inv, om⟩ := h
    have k1 : 1 ≤ (2 ^ (j + 1)) ^ 10 := Nat.one_le_pow _ _ Nat.one_le_two_pow
    have s1 : 1024 * β ≤ s := by nlinarith
    obtain ⟨l₀⟩ : Nonempty I.Λ := Fintype.card_pos_iff.mp (by rw [hΛ]; positivity)
    have hL : s ≤ Fintype.card I.L := (hS l₀).trans (card_le_univ _)
    have eL : I.L ≃ Fin (48 * β - 1) ⊕ Fin (Fintype.card I.L - (48 * β - 1)) :=
      Fintype.equivOfCardEq (by
        rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega)
    have eι : I.ι ≃ Fin (2 ^ j) × Bool := Fintype.equivOfCardEq (by
      rw [hι, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, pow_succ])
    let Es : I.Λ → Finset (Fin (Fintype.card I.L - (48 * β - 1))) := fun l =>
      univ.filter fun e => eL.symm (Sum.inr e) ∈ I.S l
    have hE : ∀ l, s - (48 * β - 1) ≤ (Es l).card := by
      intro l
      have h1 := suffix_count eL (I.S l)
      rw [Fintype.card_fin] at h1
      have h2 := hS l
      change s - (48 * β - 1) ≤ (univ.filter fun e => eL.symm (Sum.inr e) ∈ I.S l).card
      omega
    have room : (48 * β - 1) + β ≤ (s - (48 * β - 1)) / 8 :=
      (sigma_room (2 ^ (j + 1)) s β Nat.one_le_two_pow hβ inv).le
    obtain ⟨N, hNX, -, -, inj, meet, hσ⟩ := paperNode (R := R) β hβ (D := Fin (48 * β))
      (by rw [Fintype.card_fin]) hΛ
      (fun w x l => I.X (eι.symm w) (fun k => (splitEquiv eL).symm (x (eι k))) l)
      (⟨0, by positivity⟩ : Fin (2 ^ j)) Es (s - (48 * β - 1)) hE room
    have omN : N.Omits Es := by
      intro w l x x' hpre hsuf
      rw [hNX]
      beta_reduce
      apply om
      intro k p hk
      change Sum.elim (x (eι k)).1 (x (eι k)).2 (eL p) =
        Sum.elim (x' (eι k)).1 (x' (eι k)).2 (eL p)
      rcases h : eL p with a | e
      · simp only [Sum.elim_inl]
        rw [hpre]
      · simp only [Sum.elim_inr]
        apply hsuf
        intro hv hmem
        have h3 : eL.symm (Sum.inr e) ∈ I.S l := (mem_filter.mp hmem).2
        rw [← h, Equiv.symm_apply_apply] at h3
        exact hk (by rw [← hv, Equiv.symm_apply_apply]) h3
    have inv' : 1024 * (2 * Fintype.card (Fin (2 ^ j))) ^ 10 * β ≤ s := by
      rw [Fintype.card_fin, ← pow_succ']
      exact inv
    have hP : Fintype.card (Fin (48 * β - 1) → Bool) = 2 ^ (48 * β - 1) := by simp
    obtain ⟨h1, h2, h3⟩ := N.children_invariant β s inv' hΛ hP Es omN hE hσ
    choose TA hTA using fun (o : N.Outer) (U : Finset (Fin (48 * β))) =>
      (show ∃ T, Solved paperSpec j (N.first o U) T from by
        obtain ⟨S', om', big, card', inv''⟩ := h1 o U
        rw [Fintype.card_fin] at inv''
        exact ih _ _ (⟨Fin (2 ^ j), Fin (Fintype.card I.L - (48 * β - 1)) × Bool,
          I.Λ × (Fin (48 * β - 1) → Bool), (N.first o U).X, S'⟩ : PInst R)
          ⟨Fintype.card_fin _, card', by omega, big, inv'', om'⟩)
    choose TA' hTA' using fun (o : N.Outer) (V : Finset (Fin (48 * β))) =>
      (show ∃ T, Solved paperSpec j (N.second o V) T from by
        obtain ⟨S', om', big, card', inv''⟩ := h2 o V
        rw [Fintype.card_fin] at inv''
        exact ih _ _ (⟨Fin (2 ^ j), Fin (Fintype.card I.L - (48 * β - 1)) × Bool,
          I.Λ × (Fin (48 * β - 1) → Bool), (N.second o V).X, S'⟩ : PInst R)
          ⟨Fintype.card_fin _, card', by omega, big, inv'', om'⟩)
    choose TC hTC using fun (o : N.Outer) (c : Fin (48 * β - 1) → Bool) =>
      (show ∃ T, Solved paperSpec j (N.third o c) T from by
        obtain ⟨S', om', big, card', inv''⟩ := h3 o c
        rw [Fintype.card_fin] at inv''
        exact ih _ _ (⟨Fin (2 ^ j), Fin (Fintype.card I.L - (48 * β - 1)) × Bool,
          I.Λ × (Fin (48 * β - 1) → Bool) × (Fin (48 * β - 1) → Bool),
          (N.third o c).X, S'⟩ : PInst R)
          ⟨Fintype.card_fin _, card', by omega, big, inv'', om'⟩)
    have hN := Solved.node N ⟨β, hβ, hΛ, Fintype.card_fin _, hP⟩ inj meet TA TA' TC
      hTA hTA' hTC
    refine ⟨_, Solved.recode I.inst N.parent eι (splitEquiv eL) id Function.injective_id
      (fun i x l => ?_) (fun l hl => (hl ⟨l, rfl⟩).elim) _ hN⟩
    change N.X (eι i) (fun k => splitEquiv eL (x (eι.symm k))) l = I.X i x l
    rw [hNX]
    simp

/-- **Lemma 2.2 (Summation), without the running time.** Let `K = 2^j`, `b ≥ 1` and
`M ≥ 1024 K^10 b`. Given tables `X_i` for `i ∈ [K]`, where `X_i` does not depend on the
word `x_i` (the words are in `{0,1}^M`, the index in a set of `2^b` elements), the
recursion of Section 3, with the sizes of the paper at every node, exists and computes
the whole table `F(x_1, ..., x_K) = ∑_λ ∏_i X_i(x_{-i}, λ)`. The ring is any commutative
ring; in the paper it is `ℤ/2^w`. The time bound `2^(KM) (KMw)^(O(1))` is not
formalized; see `cost_closed` for the recurrence. -/
theorem lemmaB {ι L Λ : Type} [Fintype ι] [Fintype L] [DecidableEq L] [Fintype Λ]
    (j b : ℕ) (hb : 1 ≤ b) (hι : Fintype.card ι = 2 ^ j) (hΛ : Fintype.card Λ = 2 ^ b)
    (hM : 1024 * (2 ^ j) ^ 10 * b ≤ Fintype.card L)
    (X : ι → (ι → L → Bool) → Λ → R)
    (indep : ∀ i l x x', (∀ k, k ≠ i → x k = x' k) → X i x l = X i x' l) :
    ∃ T, Solved paperSpec j (⟨ι, L → Bool, Λ, X⟩ : Inst R) T ∧
      ∀ x, T x = ∑ l, ∏ i, X i x l := by
  have good : (⟨ι, L, Λ, X, fun _ => univ⟩ : PInst R).Good j b (Fintype.card L) :=
    ⟨hι, hΛ, hb, fun _ => (card_univ (α := L)).ge, hM, fun i l x x' agree =>
      indep i l x x' (fun k hk => funext fun p => agree k p (fun h => (hk h).elim))⟩
  obtain ⟨T, hT⟩ := paper_recursion j b _ _ good
  exact ⟨T, hT, fun x => by rw [hT.correct]; rfl⟩

end Invariant

end Summation
end NC1

#print axioms NC1.Summation.mu_zeta
#print axioms NC1.Summation.zeta_mu
#print axioms NC1.Summation.conv_eq_mu
#print axioms NC1.Summation.foldr_step_univ
#print axioms NC1.Summation.foldl_unstep
#print axioms NC1.Summation.base_correct
#print axioms NC1.Summation.near_pow
#print axioms NC1.Summation.code
#print axioms NC1.Summation.indexSets
#print axioms NC1.Summation.selectorFamily
#print axioms NC1.Summation.swapStrings
#print axioms NC1.Summation.Node.node_correct
#print axioms NC1.Summation.Node.third_omits
#print axioms NC1.Summation.Solved.correct
#print axioms NC1.Summation.Solved.exists
#print axioms NC1.Summation.paperNode
#print axioms NC1.Summation.base_bits
#print axioms NC1.Summation.paper_recursion
#print axioms NC1.Summation.lemmaB
#print axioms NC1.Summation.Node.children_invariant
#print axioms NC1.Summation.Node.children_volume
#print axioms NC1.Summation.child_invariant
#print axioms NC1.Summation.cost_closed
