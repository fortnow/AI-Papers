/-
Adaptive query procedures (decision trees over oracle entries) and the value of a
bounded-error computation.  This is the abstract model used for the oracle construction
in `adaptive-oracle-draft-v2.md`: a probabilistic oracle machine on a fixed input is a
finite family of equiprobable paths, each path being a decision tree over the entries.
-/
import BPP.Prelude

namespace BPP

/-- A colouring (oracle): a bit for every entry. -/
abbrev Col (E : Type*) := E → Bool

/-- An adaptive query procedure: query an entry, branch on the answer, output a bit. -/
inductive DTree (E : Type*) where
  | leaf : Bool → DTree E
  | node : E → DTree E → DTree E → DTree E

namespace DTree

variable {E : Type*}

/-- Output of the procedure under the colouring `c` (`node w l r` goes to `r` on answer 1). -/
def eval (c : Col E) : DTree E → Bool
  | leaf b => b
  | node w l r => if c w then eval c r else eval c l

/-- Worst-case number of queries. -/
def depth : DTree E → ℕ
  | leaf _ => 0
  | node _ l r => max (depth l) (depth r) + 1

/-- The procedure with the output bit flipped. -/
def neg : DTree E → DTree E
  | leaf b => leaf (!b)
  | node w l r => node w (neg l) (neg r)

@[simp] theorem eval_neg (c : Col E) : ∀ T : DTree E, eval c (neg T) = !eval c T
  | leaf _ => rfl
  | node w l r => by
      simp only [neg, eval]
      split_ifs
      · exact eval_neg c r
      · exact eval_neg c l

@[simp] theorem depth_neg : ∀ T : DTree E, depth (neg T) = depth T
  | leaf _ => rfl
  | node _ l r => by simp [neg, depth, depth_neg l, depth_neg r]

variable [DecidableEq E]

/-- The entries queried on the run under `c`. -/
def queries (c : Col E) : DTree E → Finset E
  | leaf _ => ∅
  | node w l r => insert w (if c w then queries c r else queries c l)

@[simp] theorem queries_neg (c : Col E) : ∀ T : DTree E, queries c (neg T) = queries c T
  | leaf _ => rfl
  | node w l r => by
      simp only [neg, queries]
      split_ifs
      · rw [queries_neg c r]
      · rw [queries_neg c l]

theorem card_queries_le (c : Col E) : ∀ T : DTree E, (queries c T).card ≤ depth T
  | leaf _ => by simp [queries, depth]
  | node w l r => by
      simp only [queries, depth]
      refine (Finset.card_insert_le _ _).trans ?_
      split_ifs
      · have := card_queries_le c r; omega
      · have := card_queries_le c l; omega

/-- If `d` agrees with `c` on the queries of the `c`-run, the two runs give the same output. -/
theorem eval_congr {c d : Col E} :
    ∀ T : DTree E, (∀ w ∈ queries c T, d w = c w) → eval d T = eval c T
  | leaf _, _ => rfl
  | node w l r, h => by
      have hw : d w = c w := h w (by simp [queries])
      simp only [eval, hw]
      split_ifs with hc
      · exact eval_congr r (fun w' hw' => h w' (by simp [queries, hc, hw']))
      · exact eval_congr l (fun w' hw' => h w' (by simp [queries, hc, hw']))

end DTree

section Value

variable {E : Type*} {P : Type*} [Fintype P]

/-- Number of accepting paths of the computation `tree` under `c`. -/
def acc (tree : P → DTree E) (c : Col E) : ℕ :=
  (Finset.univ.filter fun p => (tree p).eval c = true).card

/-- Acceptance probability above 2/3. -/
def Accepts (tree : P → DTree E) (c : Col E) : Prop :=
  2 * Fintype.card P < 3 * acc tree c

/-- Acceptance probability below 1/3. -/
def Rejects (tree : P → DTree E) (c : Col E) : Prop :=
  3 * acc tree c < Fintype.card P

/-- The computation has a Monte Carlo value under `c`. -/
def Valued (tree : P → DTree E) (c : Col E) : Prop :=
  Accepts tree c ∨ Rejects tree c

theorem acc_le (tree : P → DTree E) (c : Col E) : acc tree c ≤ Fintype.card P := by
  unfold acc
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem not_accepts_and_rejects (tree : P → DTree E) (c : Col E) :
    ¬ (Accepts tree c ∧ Rejects tree c) := by
  unfold Accepts Rejects
  omega

theorem acc_neg (tree : P → DTree E) (c : Col E) :
    acc (fun p => (tree p).neg) c + acc tree c = Fintype.card P := by
  classical
  unfold acc
  have h : (Finset.univ.filter fun p => ((tree p).neg).eval c = true)
      = Finset.univ.filter fun p => ¬ ((tree p).eval c = true) := by
    ext p; simp
  rw [h, add_comm, Finset.card_filter_add_card_filter_not]
  simp

theorem accepts_neg_iff (tree : P → DTree E) (c : Col E) :
    Accepts (fun p => (tree p).neg) c ↔ Rejects tree c := by
  have := acc_neg tree c
  unfold Accepts Rejects
  omega

theorem rejects_neg_iff (tree : P → DTree E) (c : Col E) :
    Rejects (fun p => (tree p).neg) c ↔ Accepts tree c := by
  have := acc_neg tree c
  unfold Accepts Rejects
  omega

end Value

end BPP
