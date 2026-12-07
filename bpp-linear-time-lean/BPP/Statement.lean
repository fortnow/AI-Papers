/-
The combinatorial statement that the oracle construction of `adaptive-oracle-draft-v2.md`
is meant to prove, in the abstract model.  Nothing is proved in this file.

A family of clocked probabilistic oracle machines is modelled by its computations: for
machine `i` and input `x`, a finite type of equiprobable paths, each a decision tree over the
entries, of depth at most `|x|²` and querying only entries of length at most `|x|²`.
`MainStatement` says that some colouring makes every machine either improper on some input or
correctly coded, up to a quarter of each row, on all long inputs.  Reading a random entry of
row `(i, x)` then decides the language of machine `i` in linear time with error at most 1/4.
-/
import BPP.DTree

namespace BPP

/-- An entry `(i, x, u)`: machine index, input, and one of `8^|x|` values (`|u| = 3|x|`). -/
abbrev Entry := Σ (_ : ℕ) (x : List Bool), Fin (8 ^ x.length)

/-- The length of an entry is the length of its input. -/
def Entry.len (w : Entry) : ℕ := w.2.1.length

/-- All entries occurring in a tree, on any branch. -/
def DTree.support {E : Type*} [DecidableEq E] : DTree E → Finset E
  | .leaf _ => ∅
  | .node w l r => insert w (support l ∪ support r)

/-- The computations of a family of machines with clock `n²`. -/
structure MachineFamily where
  /-- paths (coin sequences) of machine `i` on input `x` -/
  P : ℕ → List Bool → Type
  [fin : ∀ i x, Fintype (P i x)]
  /-- the run of machine `i` on input `x` along a path -/
  tree : ∀ i x, P i x → DTree Entry
  depth_le : ∀ i x p, (tree i x p).depth ≤ x.length ^ 2
  len_le : ∀ i x p, ∀ w ∈ (tree i x p).support, w.len ≤ x.length ^ 2

attribute [instance] MachineFamily.fin

/-- The goal of section 1 of the draft. -/
def MainStatement (M : MachineFamily) : Prop :=
  ∃ c : Col Entry, ∀ i : ℕ,
    (∃ x, ¬ Valued (M.tree i x) c) ∨
    ∃ n₀, ∀ x : List Bool, n₀ ≤ x.length →
      ∃ b : Bool,
        (if b then Accepts (M.tree i x) c else Rejects (M.tree i x) c) ∧
        4 * (Finset.univ.filter fun u : Fin (8 ^ x.length) => c ⟨i, x, u⟩ ≠ b).card
          ≤ 8 ^ x.length

end BPP
