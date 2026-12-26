import NC1Elementary
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Section 2.1 and Section 7 of `NC1-elementary.tex`: protocols with hidden blocks,
# and the level protocol (Proposition 7.1)

Written by Claude (Fable 5.2); no human review. Line numbers refer to `NC1-elementary.tex`.

## Statements that are NOT proved here (they are `def … : Prop`)

* `Level.LemmaA`: Lemma 2.1 (lines 106-111).
* `Level.PropLevel`: Proposition 7.1 (lines 931-938).
* `Level.SplitLemma`: Lemma 5.1 (lines 761-773), in the model of this file.
* `Level.LevelStep`: the inductive step of Proposition 7.1 (lines 942-1086).

## What is proved

* Section 2.1 (lines 92-104): the model `Blocks`, `PTree`, `HasCost`; every input has exactly
  one transcript (`PTree.unique_transcript`); padding (`HasCost.mono`); a sanity bound
  (`trivial_cost`).
* Section 7, model (lines 919-929): `Sees`, `teamView`, `Published`, `PublishedFrom`, `Shared`,
  `Tower`.
* `lemmaA_of_propLevel`: Proposition 7.1 implies Lemma 2.1 (lines 911-917 and 1089-1097),
  including the grouping of the circuit into a tree (`Unfold.unfolding`), the conversion of a
  published list and shares into a protocol tree (`protocol_of_shared`), and the arithmetic.
* `level_bottom`: Lemma 5.1 implies the base of the induction (lines 941-942).
* `propLevel_of_step`, `lemmaA_of_step`: the induction on levels, with `SplitLemma` and
  `LevelStep` as hypotheses.
* Ingredients of the inductive step: teams and miss counts (`slotTeams_missed`), the identity
  of "Isolating one gate" and its expansion into the first and second sum
  (`Isolate.isolate`, `Isolate.exists_G_expanded`, `Isolate.isolate_expanded`), the keyed
  broadcast (`product_seen`, `broadcast`, `first_sum_public`), the projected teams
  (`assignBeta`, `projected_teams`, `coefficient_witness`, `exists_theta`), the reduction of
  the second sum to Lemma 5.1 (`family_shared`), sharing the gate outputs (`gate_shared`), and
  their assembly (`level_step`, `sequential`).
* "Cost of the induction" (lines 1066-1086): namespace `Cost`.

As in `NC1.Slots`, a label coordinate is given by the polynomials in `Y` obtained at `X = c`,
`Z = β`; see the docstrings for the hypotheses that encode the degree bounds.
-/

noncomputable section
namespace NC1
namespace Level
open Finset

/-! ## Section 2.1: protocols with hidden blocks -/

/-- `k` pairwise disjoint blocks `I_1, ..., I_k ⊆ [n]` (line 94). Coordinates are `Fin n`,
players are `Fin k`. -/
structure Blocks (n k : ℕ) where
  /-- The block hidden from player `i`. -/
  block : Fin k → Finset (Fin n)
  /-- Blocks are pairwise disjoint. -/
  disjoint : ∀ i j, i ≠ j → Disjoint (block i) (block j)

namespace Blocks
variable {n k : ℕ} (I : Blocks n k)

/-- The coordinates that player `i` sees: those outside `I_i`. -/
abbrev Visible (i : Fin k) : Type := {j : Fin n // j ∉ I.block i}

/-- The restriction `z|_{[n] \ I_i}`. -/
def restrict (i : Fin k) (z : Cube n) : I.Visible i → Bool := fun j => z j.1

/-- The set of coordinates seen by player `i`, as a finset. -/
def view (i : Fin k) : Finset (Fin n) := univ \ I.block i

/-- Every coordinate is missed by at most one of the original players (this is `Δ = 1`
in the application of Proposition 7.1, line 1089). -/
theorem missed_le_one (j : Fin n) : (univ.filter fun i => j ∉ I.view i).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  by_contra hab
  simp only [view, mem_filter, mem_univ, true_and, mem_sdiff, not_not] at ha hb
  exact Finset.disjoint_left.mp (I.disjoint a b hab) ha hb

end Blocks

/-- A protocol tree of depth `B` (lines 95-99): a complete binary tree of depth `B`; every
internal node carries a speaker `i` and a table `μ : {0,1}^{[n] \ I_i} → {0,1}`, every leaf
carries a bit. The table is literally a function of the restricted input, so a speaker cannot
depend on its hidden block. -/
inductive PTree {n k : ℕ} (I : Blocks n k) : ℕ → Type
  | leaf (out : Bool) : PTree I 0
  | node {B : ℕ} (speaker : Fin k) (table : (I.Visible speaker → Bool) → Bool)
      (zero one : PTree I B) : PTree I (B + 1)

namespace PTree
variable {n k : ℕ} {I : Blocks n k}

/-- The function computed: walk from the root, at a node move to the child
`μ(z|_{[n] \ I_i})`, output the bit at the leaf reached (lines 99-100). -/
def eval : {B : ℕ} → PTree I B → Cube n → Bool
  | _, leaf b, _ => b
  | _, node i μ t0 t1, z => if μ (I.restrict i z) then t1.eval z else t0.eval z

/-- The transcript of `z`: the sequence of `B` moves (line 101), first move first. -/
def transcript : {B : ℕ} → PTree I B → Cube n → List Bool
  | _, leaf _, _ => []
  | _, node i μ t0 t1, z =>
      if μ (I.restrict i z) then true :: t1.transcript z else false :: t0.transcript z

/-- The bit at the leaf reached by a sequence of moves. -/
def out : {B : ℕ} → PTree I B → List Bool → Bool
  | _, leaf b, _ => b
  | _, node _ _ t0 _, [] => t0.out []
  | _, node _ _ t0 t1, b :: t => if b then t1.out t else t0.out t

/-- A sequence of moves is consistent with `z` if every move is what the speaker's table
says on `z`. -/
def Consistent : {B : ℕ} → PTree I B → Cube n → List Bool → Prop
  | _, leaf _, _, t => t = []
  | _, node _ _ _ _, _, [] => False
  | _, node i μ t0 t1, z, b :: t =>
      b = μ (I.restrict i z) ∧ if b then t1.Consistent z t else t0.Consistent z t

theorem transcript_length {B : ℕ} (T : PTree I B) (z : Cube n) :
    (T.transcript z).length = B := by
  induction T with
  | leaf b => rfl
  | node i μ t0 t1 ih0 ih1 =>
    simp only [transcript]
    split <;> simp [ih0, ih1]

/-- The output is determined by the transcript (line 1095). -/
theorem eval_eq_out {B : ℕ} (T : PTree I B) (z : Cube n) :
    T.eval z = T.out (T.transcript z) := by
  induction T with
  | leaf b => rfl
  | node i μ t0 t1 ih0 ih1 =>
    simp only [transcript, eval]
    split <;> simp [out, ih0, ih1]

/-- "Every `z` has exactly one transcript" (line 102). -/
theorem unique_transcript {B : ℕ} (T : PTree I B) (z : Cube n) (t : List Bool) :
    T.Consistent z t ↔ t = T.transcript z := by
  induction T generalizing t with
  | leaf b => simp [Consistent, transcript]
  | node i μ t0 t1 ih0 ih1 =>
    cases t with
    | nil =>
      simp only [Consistent, transcript]
      split <;> simp
    | cons b t =>
      simp only [Consistent, transcript]
      cases hb : μ (I.restrict i z) <;> cases b <;> simp [ih0, ih1]

end PTree

/-- `f` has cost at most `B` for the blocks `I` (line 103): a protocol tree of depth `B`
computes it. -/
def HasCost {n k : ℕ} (I : Blocks n k) (f : Cube n → Bool) (B : ℕ) : Prop :=
  ∃ T : PTree I B, ∀ z, T.eval z = f z

/-- Sanity check of the model: cost `0` means constant. -/
theorem hasCost_zero {n k : ℕ} (I : Blocks n k) (f : Cube n → Bool) :
    HasCost I f 0 ↔ ∃ b, ∀ z, f z = b := by
  constructor
  · rintro ⟨T, hT⟩
    cases T with
    | leaf b => exact ⟨b, fun z => (hT z).symm⟩
  · rintro ⟨b, hb⟩
    exact ⟨PTree.leaf b, fun z => (hb z).symm⟩

/-- Padding (line 1097, "Padded to depth `⌊√n⌋`"): with at least one player, cost at most `B`
implies cost at most `B + 1`. -/
theorem HasCost.succ {n k : ℕ} {I : Blocks n k} (hk : 0 < k) {f : Cube n → Bool} {B : ℕ}
    (h : HasCost I f B) : HasCost I f (B + 1) := by
  obtain ⟨T, hT⟩ := h
  refine ⟨PTree.node ⟨0, hk⟩ (fun _ => false) T T, fun z => ?_⟩
  simp [PTree.eval, hT]

/-- Padding to any larger depth. -/
theorem HasCost.mono {n k : ℕ} {I : Blocks n k} (hk : 0 < k) {f : Cube n → Bool} {B B' : ℕ}
    (h : HasCost I f B) (hB : B ≤ B') : HasCost I f B' := by
  induction hB with
  | refl => exact h
  | step _ ih => exact ih.succ hk

/-- **Statement of Lemma 2.1** (lines 106-111). Not proved here.

Modelling choices. `log` is the binary logarithm, so `k = 2^⌊(log n)/32⌋` is
`2 ^ (Nat.log 2 n / 32)` (`⌊x/32⌋ = ⌊⌊x⌋/32⌋`). `⌊√n⌋` is `Nat.sqrt n`. The constant `a` ranges
over positive integers, which loses nothing because the claim is monotone in `a`. For an
integer depth `D`, `D ≤ a log n` is the same as `2 ^ D ≤ n ^ a`. A fan-in-two circuit of depth
`D` is represented by the fan-in-two formula `NC1.Formula n` of depth `D` obtained by
unfolding it (arbitrary binary gates, literals and constants at the leaves). -/
def LemmaA : Prop :=
  ∀ a : ℕ, 1 ≤ a → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ I : Blocks n (2 ^ (Nat.log 2 n / 32)),
    ∀ φ : Formula n, 2 ^ φ.depth ≤ n ^ a → HasCost I φ.eval (Nat.sqrt n)

/-! ## Section 7: players, teams, published lists, shares -/

/-- Functions `Ω = {0,1}^n → 𝔽₂`. -/
abbrev Fn (n : ℕ) := Cube n → Bit

/-- The bit of a Boolean. -/
def bit (b : Bool) : Bit := if b then 1 else 0

theorem bit_cases (x : Bit) : x = 0 ∨ x = 1 := by
  revert x; decide

/-- `g ∈ 𝒟(p, Ψ)` for a player that sees the variables `V` (lines 923-925, and
`𝒟(p,Ψ) = 𝒟(p)𝒟(Ψ)` at line 756): `g(z)` is determined by `z|_V` together with the values at
`z` of the functions published so far. This is the same as being a sum of products of a
function of `z|_V` and a function of `Ψ(z)`; see `sees_iff`. -/
def Sees {n : ℕ} (V : Finset (Fin n)) (Ψ : List (Fn n)) (g : Fn n) : Prop :=
  ∀ z z' : Cube n, (∀ j ∈ V, z j = z' j) → (∀ ψ ∈ Ψ, ψ z = ψ z') → g z = g z'

namespace Sees
variable {n : ℕ} {V V' : Finset (Fin n)} {Ψ Ψ' : List (Fn n)} {g g' : Fn n}

/-- Seeing more variables and more published functions only helps. -/
theorem mono (h : Sees V Ψ g) (hV : V ⊆ V') (hΨ : ∀ ψ ∈ Ψ, ψ ∈ Ψ') : Sees V' Ψ' g :=
  fun z z' a b => h z z' (fun j hj => a j (hV hj)) (fun ψ hψ => b ψ (hΨ ψ hψ))

theorem const (c : Bit) : Sees V Ψ (fun _ => c) := fun _ _ _ _ => rfl

theorem published (h : g ∈ Ψ) : Sees V Ψ g := fun _ _ _ b => b g h

theorem add (h : Sees V Ψ g) (h' : Sees V Ψ g') : Sees V Ψ (fun z => g z + g' z) :=
  fun z z' a b => congrArg₂ (· + ·) (h z z' a b) (h' z z' a b)

theorem mul (h : Sees V Ψ g) (h' : Sees V Ψ g') : Sees V Ψ (fun z => g z * g' z) :=
  fun z z' a b => congrArg₂ (· * ·) (h z z' a b) (h' z z' a b)

theorem sum {ι : Type} (s : Finset ι) (G : ι → Fn n) (h : ∀ i ∈ s, Sees V Ψ (G i)) :
    Sees V Ψ (fun z => ∑ i ∈ s, G i z) :=
  fun z z' a b => Finset.sum_congr rfl fun i hi => h i hi z z' a b

theorem prod {ι : Type} (s : Finset ι) (G : ι → Fn n) (h : ∀ i ∈ s, Sees V Ψ (G i)) :
    Sees V Ψ (fun z => ∏ i ∈ s, G i z) :=
  fun z z' a b => Finset.prod_congr rfl fun i hi => h i hi z z' a b

end Sees

/-- The variables seen by a team: those seen by all its members (lines 920-922). -/
def teamView {n : ℕ} {P : Type} (view : P → Finset (Fin n)) (T : Finset P) : Finset (Fin n) :=
  univ.filter fun j => ∀ p ∈ T, j ∈ view p

theorem teamView_subset {n : ℕ} {P : Type} (view : P → Finset (Fin n)) {T : Finset P} {p : P}
    (hp : p ∈ T) : teamView view T ⊆ view p := fun _ hj => (mem_filter.mp hj).2 p hp

/-- "A subteam sees at least as much" (line 922). -/
theorem teamView_anti {n : ℕ} {P : Type} (view : P → Finset (Fin n)) {T T' : Finset P}
    (h : T ⊆ T') : teamView view T' ⊆ teamView view T := fun _ hj =>
  mem_filter.mpr ⟨mem_univ _, fun p hp => (mem_filter.mp hj).2 p (h hp)⟩

/-- A protocol publishes functions one after another, each in `𝒟(p, Ψ)` for a player `p` and
the list `Ψ` of functions published before (lines 923-925). The most recent function is the
head of the list. The cost is the length of the list. -/
inductive Published {n : ℕ} {P : Type} (view : P → Finset (Fin n)) : List (Fn n) → Prop
  | nil : Published view []
  | cons {Ψ : List (Fn n)} {ψ : Fn n} (p : P) :
      Published view Ψ → Sees (view p) Ψ ψ → Published view (ψ :: Ψ)

/-- `g` is shared among the players: `g ∈ ∑_p 𝒟(p, Ψ)` (lines 928-929). -/
def Shared {n : ℕ} {P : Type} [Fintype P] (view : P → Finset (Fin n)) (Ψ : List (Fn n))
    (g : Fn n) : Prop :=
  ∃ part : P → Fn n, (∀ p, Sees (view p) Ψ (part p)) ∧ ∀ z, g z = ∑ p, part p z

/-- Further functions can be published, each by a player that sees it given `Ψ`. -/
theorem Published.append {n : ℕ} {P : Type} {view : P → Finset (Fin n)} {Ψ : List (Fn n)}
    (pub : Published view Ψ) :
    ∀ L : List (Fn n), (∀ φ ∈ L, ∃ p, Sees (view p) Ψ φ) → Published view (L ++ Ψ)
  | [], _ => pub
  | φ :: L, h => by
    obtain ⟨p, hp⟩ := h φ (by simp)
    exact Published.cons p (pub.append L fun φ' hφ' => h φ' (by simp [hφ']))
      (hp.mono subset_rfl fun ψ hψ => by simp [hψ])

/-- **Each team message can be sent by an original player** (lines 1096-1097): a list published
by teams is also published by the players, because a member sees everything its team sees. -/
theorem Published.ofTeams {n : ℕ} {P B : Type} (view : P → Finset (Fin n)) (team : B → Finset P)
    (ne : ∀ b, (team b).Nonempty) {Ψ : List (Fn n)}
    (pub : Published (fun b => teamView view (team b)) Ψ) : Published view Ψ := by
  induction pub with
  | nil => exact .nil
  | cons b _ see ih =>
    obtain ⟨p, hp⟩ := ne b
    exact .cons p ih (see.mono (teamView_subset view hp) fun _ h => h)

/-- `Ψ` extends `Ψ₀` by functions published one after another by the players `view`. Nothing
is assumed about who published the earlier list `Ψ₀`: this is "the views include the
transcript so far" (line 1043). -/
inductive PublishedFrom {n : ℕ} {P : Type} (view : P → Finset (Fin n)) (Ψ₀ : List (Fn n)) :
    List (Fn n) → Prop
  | base : PublishedFrom view Ψ₀ Ψ₀
  | cons {Ψ : List (Fn n)} {ψ : Fn n} (p : P) :
      PublishedFrom view Ψ₀ Ψ → Sees (view p) Ψ ψ → PublishedFrom view Ψ₀ (ψ :: Ψ)

/-- An extension of a published list by the same players is a published list. -/
theorem PublishedFrom.published {n : ℕ} {P : Type} {view : P → Finset (Fin n)}
    {Ψ₀ Ψ : List (Fn n)} (h₀ : Published view Ψ₀) (h : PublishedFrom view Ψ₀ Ψ) :
    Published view Ψ := by
  induction h with
  | base => exact h₀
  | cons p _ see ih => exact .cons p ih see

/-- Each team message can be sent by a member of the team (lines 1096-1097), for extensions
of an arbitrary earlier transcript. -/
theorem PublishedFrom.ofTeams {n : ℕ} {P B : Type} (view : P → Finset (Fin n))
    (team : B → Finset P) (ne : ∀ b, (team b).Nonempty) {Ψ₀ Ψ : List (Fn n)}
    (h : PublishedFrom (fun b => teamView view (team b)) Ψ₀ Ψ) : PublishedFrom view Ψ₀ Ψ := by
  induction h with
  | base => exact .base
  | cons b _ see ih =>
    obtain ⟨p, hp⟩ := ne b
    exact .cons p ih (see.mono (teamView_subset view hp) fun _ h => h)

/-! ## The tree of Section 7 -/

/-- A literal or a constant (line 917). -/
inductive Leaf (n : ℕ) where
  | const (b : Bit)
  | lit (j : Fin n) (neg : Bool)

/-- The value of a literal or constant. -/
def Leaf.val {n : ℕ} : Leaf n → Fn n
  | .const b, _ => b
  | .lit j neg, z => bit (xor neg (z j))

/-- The levelled tree of lines 913-917: `H` levels of gates, every gate an arbitrary function
of `m` arguments.

Modelling choices. Level `l` here is the paper's level `H - l`, so `Gate 0` is the bottom level
(arguments are literals or constants) and `Gate (H-1)` contains the root. Only levels `l < H`
matter. Every gate has exactly `m` argument positions; a gate with fewer arguments ignores
the others, which is the paper's "padding absent arguments" (lines 980-985). Arguments may be
shared between gates, so the structure is a layered circuit; the paper's tree is the special
case where `arg` is injective, and treeness is not used in the proof of Proposition 7.1. The
bound "each level has at most `n^H` gates" is the field `size`. -/
structure Tower (n m H : ℕ) where
  /-- The gates of each level. -/
  Gate : ℕ → Type
  /-- Each level is finite. -/
  fin : ∀ l, Fintype (Gate l)
  /-- The function of a gate. -/
  fn : ∀ l, Gate l → (Fin m → Bit) → Bit
  /-- The arguments of a bottom gate. -/
  leaf : Gate 0 → Fin m → Leaf n
  /-- The arguments of a gate above the bottom. -/
  arg : ∀ l, Gate (l + 1) → Fin m → Gate l
  /-- Each level has at most `n^H` gates. -/
  size : ∀ l, l < H → @Fintype.card (Gate l) (fin l) ≤ n ^ H

/-- The function computed at a gate. -/
def Tower.val {n m H : ℕ} (T : Tower n m H) : (l : ℕ) → T.Gate l → Fn n
  | 0, g => fun z => T.fn 0 g fun e => (T.leaf g e).val z
  | l + 1, g => fun z => T.fn (l + 1) g fun e => T.val l (T.arg l g e) z

/-- The argument list `x_ζ` of a gate above the bottom: position `e` is the function computed
by the `e`-th argument gate. -/
def Tower.args {n m H : ℕ} (T : Tower n m H) (l : ℕ) (g : T.Gate (l + 1)) (e : Fin m) : Fn n :=
  T.val l (T.arg l g e)

/-- **Statement of Proposition 7.1** (lines 931-938). Not proved here.

"Fix `δ, ε > 0` and `Δ ≥ 1`. For all sufficiently large `n`, given at least `n^δ` players with
each variable missed by at most `Δ` of them, all gates of any specified level can be shared at
cost at most `m n^ε`. The threshold depends only on `H, δ, ε, Δ` and is uniform over the trees
and player families."

Here `m = 2^⌊(log n)/8⌋` (line 912), the player family is an arbitrary finite indexed family
`P` with views `view p` (so identical views can occur repeatedly, line 927), "shared at cost
`c`" means there is a published list `Ψ` of length at most `c` such that every gate of the
level lies in `∑_p 𝒟(p, Ψ)`, and the uniformity is the order of the quantifiers. -/
def PropLevel : Prop :=
  ∀ (H : ℕ) (δ ε : ℝ) (Δ : ℕ), 0 < δ → 0 < ε → 1 ≤ Δ →
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (T : Tower n (2 ^ (Nat.log 2 n / 8)) H)
      (P : Type) [Fintype P] (view : P → Finset (Fin n)),
      (n : ℝ) ^ δ ≤ Fintype.card P →
      (∀ j : Fin n, (univ.filter fun p => j ∉ view p).card ≤ Δ) →
      ∀ l < H, ∃ Ψ : List (Fn n), Published view Ψ ∧
        (Ψ.length : ℝ) ≤ ((2 ^ (Nat.log 2 n / 8) : ℕ) : ℝ) * (n : ℝ) ^ ε ∧
        ∀ g : T.Gate l, Shared view Ψ (T.val l g)

/-! ## From shares to a protocol tree (lines 1089-1097) -/

/-- A published list of the original players is a protocol tree: for every continuation
`G`, which may depend on the published values, there is a tree of depth `|Ψ| + B` that first
produces the values of `Ψ` and then runs the continuation. This is "the order of the speakers
is fixed, each published bit depends on the view of its speaker and on the earlier bits"
(lines 1094-1096). -/
theorem tree_of_published {n k : ℕ} (I : Blocks n k) {Ψ : List (Fn n)}
    (pub : Published I.view Ψ) :
    ∀ (B D : ℕ), D = Ψ.length + B → ∀ G : List Bit → PTree I B,
      ∃ T : PTree I D, ∀ z, T.eval z = (G (Ψ.map fun ψ => ψ z)).eval z := by
  induction pub with
  | nil =>
    intro B D hD G
    obtain rfl : D = B := by simpa using hD
    exact ⟨G [], fun z => rfl⟩
  | @cons Ψ ψ p _ see ih =>
    intro B D hD G
    classical
    let μ : List Bit → (I.Visible p → Bool) → Bool := fun vals v =>
      if h : ∃ z, I.restrict p z = v ∧ Ψ.map (fun ψ' => ψ' z) = vals then
        decide (ψ h.choose = 1) else false
    obtain ⟨T, hT⟩ := ih (B + 1) D (by rw [hD, List.length_cons]; omega)
      (fun vals => PTree.node p (μ vals) (G (0 :: vals)) (G (1 :: vals)))
    refine ⟨T, fun z => ?_⟩
    rw [hT z]
    have ex : ∃ z₀, I.restrict p z₀ = I.restrict p z ∧
        Ψ.map (fun ψ' => ψ' z₀) = Ψ.map (fun ψ' => ψ' z) := ⟨z, rfl, rfl⟩
    have key : μ (Ψ.map fun ψ' => ψ' z) (I.restrict p z) = decide (ψ z = 1) := by
      dsimp only [μ]
      rw [dif_pos ex]
      have h1 := ex.choose_spec.1
      have h2 := ex.choose_spec.2
      have e : ψ ex.choose = ψ z := by
        apply see
        · intro j hj
          exact congrFun h1 ⟨j, by simpa [Blocks.view] using hj⟩
        · intro ψ' hψ'
          exact List.map_inj_left.mp h2 ψ' hψ'
      rw [e]
    have h01 : (0 : Bit) ≠ 1 := by decide
    simp only [PTree.eval, key, List.map_cons]
    rcases bit_cases (ψ z) with h | h <;> simp [h, h01]

/-- **The last paragraph of Section 7** (lines 1089-1097): if a list `Ψ` has been published by
the original `k` players and the output is shared among them, then the players announce their
shares, which costs `k` further bits, and the output is the sum. So the cost is at most
`|Ψ| + k`. -/
theorem protocol_of_shared {n k : ℕ} (I : Blocks n k) (f : Cube n → Bool) {Ψ : List (Fn n)}
    (pub : Published I.view Ψ) (sh : Shared I.view Ψ fun z => bit (f z)) :
    HasCost I f (Ψ.length + k) := by
  obtain ⟨part, sees, sum⟩ := sh
  have pub' : Published I.view (List.ofFn part ++ Ψ) :=
    pub.append _ fun φ hφ => by
      obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hφ
      exact ⟨p, sees p⟩
  obtain ⟨T, hT⟩ := tree_of_published I pub' 0 (Ψ.length + k)
    (by rw [List.length_append, List.length_ofFn]; omega)
    (fun vals => PTree.leaf (decide ((vals.take k).sum = 1)))
  refine ⟨T, fun z => ?_⟩
  rw [hT z]
  simp only [PTree.eval]
  have e : ((List.ofFn part ++ Ψ).map fun ψ => ψ z).take k = List.ofFn fun p => part p z := by
    rw [List.map_append, List.map_ofFn]
    exact List.take_left' (by simp)
  have h01 : (0 : Bit) ≠ 1 := by decide
  rw [e, List.sum_ofFn, ← sum z]
  cases h : f z <;> simp [bit, h, h01]


/-! ## "Labels" and "Getting shares of the arguments" (lines 947-985) -/

section TeamsOfPlayers
variable {n : ℕ} {P B : Type}

/-- If every player lies in at most `t` teams and every variable is missed by at most `Δ`
players, then every variable is missed by at most `Δ t` teams. (A team misses a variable as
soon as one member does.) -/
theorem teams_missed [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
    (view : P → Finset (Fin n)) (team : B → Finset P) (Δ t : ℕ)
    (few : ∀ p, (univ.filter fun b => p ∈ team b).card ≤ t)
    (miss : ∀ j, (univ.filter fun p => j ∉ view p).card ≤ Δ) (j : Fin n) :
    (univ.filter fun b => j ∉ teamView view (team b)).card ≤ Δ * t := by
  have sub : (univ.filter fun b => j ∉ teamView view (team b)) ⊆
      (univ.filter fun p => j ∉ view p).biUnion fun p => univ.filter fun b => p ∈ team b := by
    intro b hb
    simp only [teamView, mem_filter, mem_univ, true_and, not_forall] at hb
    obtain ⟨p, hp, hj⟩ := hb
    exact mem_biUnion.mpr ⟨p, by simp [hj], by simp [hp]⟩
  calc (univ.filter fun b => j ∉ teamView view (team b)).card
      ≤ ((univ.filter fun p => j ∉ view p).biUnion
          fun p => univ.filter fun b => p ∈ team b).card := card_le_card sub
    _ ≤ ∑ p ∈ univ.filter fun p => j ∉ view p, (univ.filter fun b => p ∈ team b).card :=
        card_biUnion_le
    _ ≤ ∑ _p ∈ univ.filter fun p => j ∉ view p, t := sum_le_sum fun p _ => few p
    _ = (univ.filter fun p => j ∉ view p).card * t := by rw [sum_const, smul_eq_mul]
    _ ≤ Δ * t := Nat.mul_le_mul_right _ (miss j)

open Polynomial in
/-- **"Each variable is missed by at most `Δ J R` teams"** (line 978), in the sharper form
`Δ J (R - 1)`. Players carry labels `(c p, f p)`; as in `Slots.Member`, `f p i β` is the
polynomial in `Y` of coordinate `i` at `Z = β`, and `s i c β` that of the slot label at
`X = c`, `Z = β`. The teams are `U_b(S, s)`, `b ∈ K`, for one fixed slot `S` (index type `ι`)
and restriction `s`. Hypothesis `deg` holds in the paper because all `Y`-degrees are below
`R`. Here `J = |𝒵|`. -/
theorem slotTeams_missed {K ι : Type} [Field K] [Fintype K] [DecidableEq K] [Fintype P]
    [DecidableEq P] (view : P → Finset (Fin n)) (c : P → K) (f : P → ι → K → K[X])
    (Z : Finset K) (s : ι → K → K → K[X]) (R Δ : ℕ)
    (deg : ∀ p i β, (f p i β - s i (c p) β).natDegree < R)
    (miss : ∀ j, (univ.filter fun p => j ∉ view p).card ≤ Δ)
    (team : K → Finset P) (hteam : ∀ b p, p ∈ team b ↔ Slots.Member Z s b (c p) (f p))
    (j : Fin n) :
    (univ.filter fun b => j ∉ teamView view (team b)).card ≤ Δ * (Z.card * (R - 1)) := by
  refine teams_missed view team Δ _ (fun p => ?_) miss j
  obtain ⟨Bad, small, mem⟩ := Slots.fewTeams Z s (c p) (f p) R (deg p)
  refine (card_le_card fun b hb => ?_).trans small
  exact mem b ((hteam b p).mp (mem_filter.mp hb).2)

end TeamsOfPlayers

/-! ## "Isolating one gate" (lines 987-1001) -/

namespace Isolate
variable {α I B Lab Lab' : Type} [Fintype α] [DecidableEq α] [Fintype I] [DecidableEq I]
  [Fintype B] [DecidableEq Lab] [DecidableEq Lab']

/-- `α_j = [ζ_j = ζ'_j]` for the target `t` (label `ζ t`) and a gate `i` (label `ζ i`). -/
def ind (ζ : I → α → Lab) (t i : I) : α → Bit := fun j => if ζ i j = ζ t j then 1 else 0

/-- `z_S = ∑_{b : ζ|_S(X,b,Z) = ζ'|_S(X,b,Z)} σ_{S,b}(ζ', e)` (line 991). The map `proj` sends a
coordinate label and `b` to the label with `b` substituted for `Y`. -/
def zS (ζ : I → α → Lab) (proj : Lab → B → Lab') (σ : I → Finset α → B → Bit) (t i : I)
    (S : Finset α) : Bit :=
  ∑ b ∈ univ.filter (fun b => ∀ j ∈ S, proj (ζ t j) b = proj (ζ i j) b), σ i S b

/-- `z'_S = z_S + x_{ζ'}[e] α^S` (line 993). -/
def zS' (ζ : I → α → Lab) (proj : Lab → B → Lab') (σ : I → Finset α → B → Bit) (x : I → Bit)
    (t i : I) : Finset α → Bit :=
  Matching.shift (zS ζ proj σ t i) (ind ζ t i) (x i)

variable (ζ : I → α → Lab) (proj : Lab → B → Lab') (σ : I → Finset α → B → Bit) (x : I → Bit)

omit [Fintype I] [DecidableEq I] in
/-- "When the whole slot agrees, `z_S = x_{ζ'}[e]` and `z'_S = 0`" (line 995). -/
theorem agree (t i : I) (S : Finset α) (h : ∀ j ∈ S, ζ i j = ζ t j)
    (share : ∑ b, σ i S b = x i) :
    zS ζ proj σ t i S = x i ∧ zS' ζ proj σ x t i S = 0 := by
  have hz : zS ζ proj σ t i S = x i := by
    unfold zS
    rw [filter_true_of_mem fun b _ j hj => by rw [h j hj]]
    exact share
  refine ⟨hz, ?_⟩
  have hm : Matching.mask S (ind ζ t i) = 1 :=
    prod_eq_one fun j hj => if_pos (h j hj)
  unfold zS' Matching.shift
  rw [hz, hm, mul_one, cancelBit]

omit [Fintype I] [DecidableEq I] in
/-- "Otherwise `z'_S = z_S`" (line 996). -/
theorem differ (t i : I) (S : Finset α) (h : ¬ ∀ j ∈ S, ζ i j = ζ t j) :
    zS' ζ proj σ x t i S = zS ζ proj σ t i S := by
  have hm : Matching.mask S (ind ζ t i) = 0 := by
    simp only [not_forall] at h
    obtain ⟨j, hj, ne⟩ := h
    exact prod_eq_zero hj (if_neg ne)
  unfold zS' Matching.shift
  rw [hm, mul_zero, add_zero]

/-- **The identity of "Isolating one gate"** (line 998):
`x_ζ[e] = ∑_{ζ'} G(z, α) + ∑_{ζ'} G(z', α)`, for distinct labels and any `G` satisfying the
matching identity on the full coordinate set. -/
theorem isolate {G : Matching.Vars α} (move : Matching.Moves univ G)
    (inj : Function.Injective ζ) (t : I) :
    x t = ∑ i, G (zS ζ proj σ t i) (ind ζ t i) + ∑ i, G (zS' ζ proj σ x t i) (ind ζ t i) := by
  have sep : ∀ i, Matching.mask univ (ind ζ t i) = if i = t then 1 else 0 := fun i =>
    Matching.separate univ ζ (fun i j h => inj (funext fun a => h a (mem_univ a))) t i
  have hrec := Matching.recover move t x (fun i => ind ζ t i) sep (fun i => zS ζ proj σ t i)
  unfold zS'
  rw [hrec, ← add_assoc, cancelBit, zero_add]

omit [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq Lab] [DecidableEq Lab'] in
/-- Lemma 6.1 with `r = D = R = 2^e` and `κ = R² + R - 1` (line 949) supplies `G`. -/
theorem exists_G (e : ℕ) (hα : Fintype.card α = (2 ^ e) ^ 2 + 2 ^ e - 1) :
    ∃ G : Matching.Vars α, Matching.Packed (2 ^ e) (2 ^ e) univ G ∧ Matching.Moves univ G := by
  apply Matching.matching
  rw [card_univ, hα]
  have h1 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  have h2 : (2 ^ e) ^ 2 + 2 ^ e - 1 + 1 = (2 ^ e) ^ 2 + 2 ^ e := by omega
  rw [h2]; ring

end Isolate

/-! ## "The first sum is public after a short broadcast" (lines 1003-1018) -/

section Broadcast
variable {n : ℕ} {P : Type}

open Polynomial in
/-- The player of lines 1012-1014: for a set `M` of pairwise disjoint nonempty slots, a gate
label `ζ'`, any `c`, and values `b_S`, put `f|_S = ζ'|_S(c, Y, Z)` plus `Y - b_S` in one
component of each slot. This player lies in `U_{b_S}(S, ζ'|_S)` for every `S ∈ M`. The
correction `add` is `0` or `Y - b` in each coordinate and does not depend on `Z`. -/
theorem keyPlayer {K α : Type} [Field K] [DecidableEq α] (Z : Finset K) (hZ : Z.Nonempty)
    (M : Finset (Finset α)) (disj : ∀ S ∈ M, ∀ S' ∈ M, S ≠ S' → Disjoint S S')
    (ne : ∀ S ∈ M, S.Nonempty) (ζ' : α → K → K → K[X]) (b : Finset α → K) (c : K) :
    ∃ add : α → K[X], (∀ j, add j = 0 ∨ ∃ b₀, add j = X - C b₀) ∧
      ∀ S ∈ M, Slots.Member Z (fun i : S => ζ' i.1) (b S) c
        (fun (i : S) β => ζ' i.1 c β + add i.1) := by
  classical
  obtain ⟨β₀, hβ₀⟩ := hZ
  choose first hfirst using fun S : {S // S ∈ M} => ne S.1 S.2
  let add : α → K[X] := fun j => ∑ S ∈ M.attach, if j = first S then X - C (b S.1) else 0
  have hadd : ∀ S (hS : S ∈ M), ∀ i ∈ S,
      add i = if i = first ⟨S, hS⟩ then X - C (b S) else 0 := by
    intro S hS i hi
    refine Finset.sum_eq_single (⟨S, hS⟩ : {S // S ∈ M}) ?_ ?_
    · intro S' _ hne
      rw [if_neg]
      intro h
      apply hne
      apply Subtype.ext
      by_contra hne'
      exact Finset.disjoint_left.mp (disj S'.1 S'.2 S hS hne') (by rw [h]; exact hfirst S') hi
    · intro h; exact (h (mem_attach _ _)).elim
  refine ⟨add, fun j => ?_, fun S hS => ?_⟩
  · by_cases h : ∃ S : {S // S ∈ M}, j = first S
    · obtain ⟨S, hj⟩ := h
      right
      exact ⟨b S.1, by rw [hadd S.1 S.2 j (by rw [hj]; exact hfirst S), if_pos hj]⟩
    · left
      exact Finset.sum_eq_zero fun S _ => if_neg fun hj => h ⟨S, hj⟩
  · unfold Slots.Member
    refine ⟨β₀, hβ₀, ⟨⟨first ⟨S, hS⟩, hfirst _⟩, ?_⟩, fun i => ?_⟩
    · simp [hadd S hS _ (hfirst ⟨S, hS⟩), X_sub_C_ne_zero]
    · simp only [add_sub_cancel_left]
      rw [hadd S hS i.1 i.2]
      split <;> simp

open Polynomial in
/-- **"A single player sees each product given `Ψ`"** (line 1012). The players carry labels
`(c p, f p)`, and there is one player for every `c` and every `f` in the admissible set `F`
(lines 959-962; in the paper `F` is the set of `κ`-tuples of polynomials in `Y, Z` of individual
degrees below `R`). Hypothesis `closed` says that `F` contains `ζ'(c₀, Y, Z)` corrected by `0`
or `Y - b` in each coordinate; in the paper this holds because `ζ'` has `Y`- and `Z`-degrees
below `R` and `R ≥ 2`. `team S` is any set of players containing `U_{b_S}(S, ζ'|_S)`, and
`σ S` is the share `σ_{S,b_S}(ζ', e)` seen by that team. -/
theorem product_seen {K α : Type} [Field K] [DecidableEq α]
    (view : P → Finset (Fin n)) (c : P → K) (f : P → α → K → K[X])
    (Z : Finset K) (hZ : Z.Nonempty) (F : Set (α → K → K[X]))
    (full : ∀ c₀, ∀ f₀ ∈ F, ∃ p, c p = c₀ ∧ f p = f₀)
    (M : Finset (Finset α)) (disj : ∀ S ∈ M, ∀ S' ∈ M, S ≠ S' → Disjoint S S')
    (ne : ∀ S ∈ M, S.Nonempty) (ζ' : α → K → K → K[X]) (b : Finset α → K) (c₀ : K)
    (closed : ∀ add : α → K[X], (∀ j, add j = 0 ∨ ∃ b₀, add j = X - C b₀) →
      (fun j β => ζ' j c₀ β + add j) ∈ F)
    (team : Finset α → Finset P)
    (hteam : ∀ S ∈ M, ∀ p, Slots.Member Z (fun i : S => ζ' i.1) (b S) (c p)
      (fun i : S => f p i.1) → p ∈ team S)
    (Ψ : List (Fn n)) (σ : Finset α → Fn n)
    (hσ : ∀ S ∈ M, Sees (teamView view (team S)) Ψ (σ S)) :
    ∃ p, Sees (view p) Ψ (fun z => ∏ S ∈ M, σ S z) := by
  obtain ⟨add, hadd, mem⟩ := keyPlayer Z hZ M disj ne ζ' b c₀
  obtain ⟨p, hc, hf⟩ := full c₀ _ (closed add hadd)
  refine ⟨p, Sees.prod M σ fun S hS =>
    (hσ S hS).mono (teamView_subset view (hteam S hS p ?_)) (fun _ h => h)⟩
  rw [hc, hf]
  exact mem S hS

/-- **Keyed broadcast** (lines 1015-1016): "Assign each product to one such player and have
each player announce its subtotal." If every function `π i`, `i ∈ s`, is seen by some player
given `Ψ`, then after `|P|` further published functions the sum `∑_{i ∈ s} π i` is public,
that is, a function of the published values alone. So one key and one position cost `|P|`
bits, which is `q^P` in the paper (line 1080: "each key at most `m q^P`"). -/
theorem broadcast [Fintype P] (view : P → Finset (Fin n)) {Ψ : List (Fn n)}
    (pub : Published view Ψ) {ι : Type} (s : Finset ι) (π : ι → Fn n)
    (h : ∀ i ∈ s, ∃ p, Sees (view p) Ψ (π i)) :
    ∃ L : List (Fn n), L.length = Fintype.card P ∧ Published view (L ++ Ψ) ∧
      Sees ∅ (L ++ Ψ) (fun z => ∑ i ∈ s, π i z) := by
  classical
  have h' : ∀ i : {i // i ∈ s}, ∃ p, Sees (view p) Ψ (π i.1) := fun i => h i.1 i.2
  choose owner hown using h'
  let sub : P → Fn n := fun p z => ∑ i ∈ s.attach.filter (fun i => owner i = p), π i.1 z
  refine ⟨(univ : Finset P).toList.map sub, by simp, pub.append _ fun φ hφ => ?_, ?_⟩
  · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hφ
    exact ⟨p, Sees.sum _ _ fun i hi => by
      have := hown i
      rwa [(mem_filter.mp hi).2] at this⟩
  · have tot : ∀ z, ∑ i ∈ s, π i z =
        (((univ : Finset P).toList.map sub).map fun ψ => ψ z).sum := by
      intro z
      rw [List.map_map, Finset.sum_map_toList, ← Finset.sum_attach s (fun i => π i z)]
      exact (Finset.sum_fiberwise s.attach owner fun i => π i.1 z).symm
    intro z z' _ hΨ
    show ∑ i ∈ s, π i z = ∑ i ∈ s, π i z'
    rw [tot z, tot z']
    congr 1
    exact List.map_inj_left.mpr fun ψ hψ => hΨ ψ (List.mem_append_left _ hψ)

end Broadcast


/-! ## "The second sum is shared using projected labels" (lines 1020-1048) -/

section SecondSum
variable {n : ℕ} {P : Type}

open Polynomial in
/-- **Assigning `β`** (lines 1022-1025): "Each slot forbids at most `R - 1` points by a nonzero
coefficient, and `J > R(R-1)`." Here `w S` is a nonzero coefficient of the slot difference
`(ζ - ζ')|_S`, a polynomial in `Z` of degree at most `R - 1`; the matching has `D = R` slots
and `|𝒵| = J = R(R-1) + 1`. Some `β ∈ 𝒵` keeps every coefficient nonzero, so every slot
difference stays nonzero as a tuple in `X, Y`. (The paper takes the first such `β`.) -/
theorem assignBeta {K α : Type} [Field K] [DecidableEq K] (M : Finset (Finset α)) (R : ℕ)
    (Z : Finset K) (hM : M.card = R) (hZ : Z.card = R * (R - 1) + 1) (w : Finset α → K[X])
    (ne : ∀ S ∈ M, w S ≠ 0) (deg : ∀ S ∈ M, (w S).natDegree ≤ R - 1) :
    ∃ β ∈ Z, ∀ S ∈ M, (w S).eval β ≠ 0 := by
  obtain ⟨β, hβ, h⟩ := Teams.goodPoint (I := {S // S ∈ M}) (fun S => w S.1) Z (R - 1)
    (by rw [Fintype.card_coe, hM, hZ]; omega) (fun S => ne S.1 S.2) (fun S => deg S.1 S.2)
  exact ⟨β, hβ, fun S hS => h ⟨S, hS⟩⟩

open Polynomial in
/-- **The miss bound for a product assigned to `β`** (lines 1034-1040). Labels are as in
`Slots.Member`: `ζ i c β` is the polynomial in `Y` of coordinate `i` at `X = c`, `Z = β`.

* `w S` is a nonzero coefficient, a polynomial in `X` of degree at most `d - 1`, of the slot
  difference at `Z = β`; `wit` says that where it does not vanish the difference at
  `(X, Z) = (c, β)` is not identically zero in `Y`.
* `key` is what the key gives at `Z = β`: the two labels agree at `Y = b_S`.
* `θ c` stands for `θ(c)_β`, the name of the projected team containing the players with
  first label `c`.

Conclusion: outside a set `Bad` of at most `|M| (d - 1)` names (`R(d-1)` in the paper), every
member `(c, f)` of `V_l(β, ζ(X,Y,β))` lies in each required team `U_{b_S}(S, ζ'|_S)`. -/
theorem projected_teams {K α L : Type} [Field K] [DecidableEq K] [DecidableEq L]
    (Z : Finset K) (β : K) (hβ : β ∈ Z) (θ : K → L) (M : Finset (Finset α)) (d : ℕ)
    (ζ ζ' : α → K → K → K[X]) (b : Finset α → K) (w : Finset α → K[X])
    (wne : ∀ S ∈ M, w S ≠ 0) (wdeg : ∀ S ∈ M, (w S).natDegree ≤ d - 1)
    (wit : ∀ S ∈ M, ∀ c, (w S).eval c ≠ 0 → ∃ i ∈ S, ζ i c β - ζ' i c β ≠ 0)
    (key : ∀ S ∈ M, ∀ i ∈ S, ∀ c, (ζ i c β).eval (b S) = (ζ' i c β).eval (b S)) :
    ∃ Bad : Finset L, Bad.card ≤ M.card * (d - 1) ∧
      ∀ l ∉ Bad, ∀ (c : K) (f : α → K → K[X]), θ c = l → (∀ i, f i β = ζ i c β) →
        ∀ S ∈ M, Slots.Member Z (fun i : S => ζ' i.1) (b S) c (fun i : S => f i.1) := by
  obtain ⟨Bad, small, good⟩ := Teams.missed (I := {S // S ∈ M}) (fun S => w S.1) θ (d - 1)
    (fun S => wne S.1 S.2) (fun S => wdeg S.1 S.2)
  refine ⟨Bad, by rwa [Fintype.card_coe] at small, fun l hl c f hc hf S hS => ?_⟩
  obtain ⟨i, hi, hne⟩ := wit S hS c (good l hl c hc ⟨S, hS⟩)
  exact Slots.projected Z (fun i : S => ζ i.1) (fun i : S => ζ' i.1) (b S) c β hβ
    (fun i : S => f i.1) (fun i => hf i.1) ⟨⟨i, hi⟩, hne⟩ (fun i => key S hS i.1 i.2 c)

/-- "Thus the whole team sees the product given `Ψ`" (line 1039): a team `V` all of whose
members lie in every required team sees the product of the shares. -/
theorem team_sees_product {α : Type} (view : P → Finset (Fin n)) (V : Finset P)
    (M : Finset (Finset α)) (team : Finset α → Finset P) (sub : ∀ S ∈ M, V ⊆ team S)
    (Ψ : List (Fn n)) (σ : Finset α → Fn n)
    (hσ : ∀ S ∈ M, Sees (teamView view (team S)) Ψ (σ S)) :
    Sees (teamView view V) Ψ (fun z => ∏ S ∈ M, σ S z) :=
  Sees.prod M σ fun S hS => (hσ S hS).mono (teamView_anti view (sub S hS)) fun _ h => h

end SecondSum

/-! ## Lemma 5.1 as a documented hypothesis, and the bottom level -/

/-- **Statement of Lemma 5.1 (simultaneous splitting)** (lines 761-773), in the model of this
file. It is *not* proved here; it is used below only as a named hypothesis.

"Fix constants `A, δ, Δ > 0`. Suppose `Q ≥ n^δ`, each atom is missed by at most `Δ` players,
and there are at most `n^A` lists of length `m ≤ n` whose entries are sums of atoms and
constants. One can publish `m n^{o(1)}` bits `Ψ` such that `𝒟(Γ) ⊆ ∑_p 𝒟(p, Ψ)` for every
list `Γ`."

Modelling choices. `m n^{o(1)}` is rendered as: for every `γ > 0` the cost is at most `m n^γ`
beyond a threshold depending only on `A, δ, Δ, γ`. The views "include the transcript so far"
(line 1043): `Ψ₀` is the list already published (by anyone), an atom is seen by the players
that do not miss it given `Ψ₀`, and the new list `Ψ` is published by the players after `Ψ₀`
(`PublishedFrom`). An entry of a list is a
finite set of atoms together with a constant. `𝒟(Γ)` is the set of functions `h ∘ Γ`. The last
sentence of the lemma, about the interpolation vectors, concerns its proof and is omitted. -/
def SplitLemma : Prop :=
  ∀ (A : ℕ) (δ γ : ℝ) (Δ : ℕ), 0 < δ → 0 < γ →
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (Q : Type) [Fintype Q] (view : Q → Finset (Fin n))
      (Ψ₀ : List (Fn n)) (Atom : Type) [Fintype Atom] (atom : Atom → Fn n)
      (miss : Atom → Finset Q) (Lst : Type) [Fintype Lst] (m : ℕ)
      (Γ : Lst → Fin m → Finset Atom × Bit),
      (n : ℝ) ^ δ ≤ Fintype.card Q →
      (∀ a, (miss a).card ≤ Δ) →
      (∀ a, ∀ p ∉ miss a, Sees (view p) Ψ₀ (atom a)) →
      Fintype.card Lst ≤ n ^ A → m ≤ n →
      ∃ Ψ : List (Fn n), PublishedFrom view Ψ₀ (Ψ ++ Ψ₀) ∧
        (Ψ.length : ℝ) ≤ (m : ℝ) * (n : ℝ) ^ γ ∧
        ∀ (ℓ : Lst) (h : (Fin m → Bit) → Bit),
          Shared view (Ψ ++ Ψ₀) fun z => h fun e => (Γ ℓ e).2 + ∑ a ∈ (Γ ℓ e).1, atom a z

/-- A literal or constant as a sum of atoms (variables) and a constant. -/
def Leaf.entry {n : ℕ} : Leaf n → Finset (Fin n) × Bit
  | .const b => (∅, b)
  | .lit j neg => ({j}, bit neg)

theorem Leaf.entry_val {n : ℕ} (ℓ : Leaf n) (z : Cube n) :
    ℓ.entry.2 + ∑ a ∈ ℓ.entry.1, bit (z a) = ℓ.val z := by
  cases ℓ with
  | const b => simp [Leaf.entry, Leaf.val]
  | lit j neg =>
    show bit neg + ∑ a ∈ {j}, bit (z a) = bit (xor neg (z j))
    rw [sum_singleton]
    cases neg <;> cases z j <;> decide

/-- **The base of the induction in Proposition 7.1** (lines 941-942): "Induct upwards from
level `H`, where Lemma 5.1 applied to the argument lists suffices." Assuming Lemma 5.1
(`SplitLemma`), the conclusion of `PropLevel` holds for the bottom level (`l = 0` here, the
paper's level `H`). The atoms are the variables, the lists are the argument lists of the
gates, there are at most `n^H` of them and `m ≤ n`. -/
theorem level_bottom (split : SplitLemma) (H : ℕ) (δ ε : ℝ) (Δ : ℕ) (hδ : 0 < δ)
    (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (T : Tower n (2 ^ (Nat.log 2 n / 8)) H)
      (P : Type) [Fintype P] (view : P → Finset (Fin n)),
      (n : ℝ) ^ δ ≤ Fintype.card P →
      (∀ j : Fin n, (univ.filter fun p => j ∉ view p).card ≤ Δ) → 0 < H →
      ∃ Ψ : List (Fn n), Published view Ψ ∧
        (Ψ.length : ℝ) ≤ ((2 ^ (Nat.log 2 n / 8) : ℕ) : ℝ) * (n : ℝ) ^ ε ∧
        ∀ g : T.Gate 0, Shared view Ψ (T.val 0 g) := by
  obtain ⟨n₀, h⟩ := split H δ ε Δ hδ hε
  refine ⟨max n₀ 1, fun n hn T P _ view big miss hH => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn0 : n ≠ 0 := by omega
  let := T.fin 0
  have hm : 2 ^ (Nat.log 2 n / 8) ≤ n :=
    (Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self _ _)).trans (Nat.pow_log_le_self 2 hn0)
  have seen : ∀ a : Fin n, ∀ p ∉ (univ.filter fun p => a ∉ view p),
      Sees (view p) [] (fun z => bit (z a)) := by
    intro a p hp z z' hz _
    have ha : a ∈ view p := by simpa using hp
    show bit (z a) = bit (z' a)
    rw [hz a ha]
  obtain ⟨Ψ, pub, len, sh⟩ := h n (le_trans (le_max_left _ _) hn) P view [] (Fin n)
    (fun j z => bit (z j)) (fun j => univ.filter fun p => j ∉ view p) (T.Gate 0) _
    (fun g e => (T.leaf g e).entry) big miss seen (T.size 0 hH) hm
  refine ⟨Ψ, by simpa only [List.append_nil] using pub.published Published.nil, len,
    fun g => ?_⟩
  obtain ⟨part, hs, tot⟩ := sh g (T.fn 0 g)
  refine ⟨part, by simpa only [List.append_nil] using hs, fun z => ?_⟩
  rw [← tot z]
  show T.fn 0 g (fun e => (T.leaf g e).val z) =
    T.fn 0 g fun e => (T.leaf g e).entry.2 + ∑ a ∈ (T.leaf g e).entry.1, bit (z a)
  congr 1
  funext e
  exact (Leaf.entry_val _ z).symm

/-! ## "Sharing the gate outputs" (lines 1050-1063) -/

/-- **Sharing the gate outputs.** Suppose `x_ζ = 𝖫_ζ + ∑_{β ∈ 𝒵} Γ_{β,ζ}` with `𝖫_ζ ∈ 𝒟(Ψ)^m`,
and for every `β` and `y ∈ {0,1}^m` the indicator `[Γ_{β,ζ} = y]` is `∑_{l ∈ [u]} h_{β,l,y}`.
Let `θ : K → [u]^𝒵` be onto, and suppose the player `named c` (in the paper
`(c, (ζ_j(c,Y,Z))_j)`, which belongs to `V_{θ(c)_β}(β, ζ(X,Y,β))` for every `β`) sees
`h_{β,θ(c)_β,y}` given `Ψ`. Then `g_ζ(x_ζ) ∈ ∑_p 𝒟(p, Ψ)`.

`Zi` is the index type of `𝒵`, `U` that of `[u]`, `T` that of the values `c`. The proof
splits according to the value of the public list `𝖫_ζ` and applies `Teams.assemble`. -/
theorem gate_shared {n m : ℕ} {P Zi U T : Type} [Fintype P] [DecidableEq P] [Fintype Zi]
    [DecidableEq Zi] [Fintype U] (view : P → Finset (Fin n)) (Ψ : List (Fn n))
    (θ : T → Zi → U) (onto : Function.Surjective θ) (named : T → P)
    (g : (Fin m → Bit) → Bit) (L : Fin m → Fn n) (hL : ∀ e, Sees ∅ Ψ (L e))
    (Γ : Zi → Fin m → Fn n) (h : Zi → (Fin m → Bit) → U → Fn n)
    (split : ∀ z β y, ∑ l, h β y l z = if (fun e => Γ β e z) = y then 1 else 0)
    (see : ∀ c β y, Sees (view (named c)) Ψ (h β y (θ c β))) :
    Shared view Ψ (fun z => g fun e => L e z + ∑ β, Γ β e z) := by
  have step : ∀ lam : Fin m → Bit, ∃ (who : (Zi → U) → P) (part : (Zi → U) → Fn n),
      (∀ t, Sees (view (who t)) Ψ (part t)) ∧
      ∀ z, ∑ t, part t z = g fun e => lam e + ∑ β, Γ β e z := by
    intro lam
    obtain ⟨who, part, loc, tot⟩ := Teams.assemble
      (fun (p : P) (a b : Cube n) => (∀ j ∈ view p, a j = b j) ∧ ∀ ψ ∈ Ψ, ψ a = ψ b)
      θ onto named (fun (z : Cube n) β e => Γ β e z)
      (fun y => g fun e => lam e + ∑ β, y β e) (fun β y l z => h β y l z)
      (fun z β y => split z β y) (fun c β y a b hab => see c β y a b hab.1 hab.2)
    exact ⟨who, part, fun t z z' a b => loc t z z' ⟨a, b⟩, tot⟩
  choose who part loc tot using step
  refine ⟨fun p z => ∑ lam : Fin m → Bit, (if (fun e => L e z) = lam then 1 else 0) *
      ∑ t ∈ univ.filter (fun t => who lam t = p), part lam t z, fun p => ?_, fun z => ?_⟩
  · refine Sees.sum _ _ fun lam _ => Sees.mul ?_ (Sees.sum _ _ fun t ht => ?_)
    · intro z z' _ hΨ
      have e : (fun e => L e z) = fun e => L e z' :=
        funext fun e => hL e z z' (fun _ hj => by simp at hj) hΨ
      show (if (fun e => L e z) = lam then (1 : Bit) else 0) =
        if (fun e => L e z') = lam then 1 else 0
      rw [e]
    · have := loc lam t
      rwa [(mem_filter.mp ht).2] at this
  · show (g fun e => L e z + ∑ β, Γ β e z) =
      ∑ p, ∑ lam : Fin m → Bit, (if (fun e => L e z) = lam then 1 else 0) *
        ∑ t ∈ univ.filter (fun t => who lam t = p), part lam t z
    have inner : ∀ lam, ∑ p, ∑ t ∈ univ.filter (fun t => who lam t = p), part lam t z =
        g fun e => lam e + ∑ β, Γ β e z := fun lam => by
      rw [Finset.sum_fiberwise, tot]
    rw [sum_comm]
    simp_rw [← mul_sum, inner]
    rw [Finset.sum_eq_single (fun e => L e z)]
    · simp
    · intro lam _ hne
      rw [if_neg (Ne.symm hne), zero_mul]
    · intro h
      exact (h (mem_univ _)).elim


/-! ## "Cost of the induction" (lines 1066-1086) and the parameters (lines 911-917,
947-962, 1089-1097): the arithmetic

Throughout, `log` is `Nat.log 2`, the small constant is `η = 1/t` for a positive integer `t`,
and the field has `q = 2^⌊η log n⌋ = 2 ^ (Nat.log 2 n / t)` elements. Statements about
`n^x` with a rational exponent `x = a/t` are given in the integer form `(·)^t ≤ n^a`;
`le_rpow_of_pow_le` and `rpow_le_of_le_pow` convert them to real powers. Asymptotic claims
carry an explicit threshold. -/

namespace Cost

/-- `2^⌊(log n)/t⌋ ≤ n^{1/t}`. With `t = 32` and `t = 8` this is `k ≤ n^{1/32}` (line 1093)
and `m ≤ n^{1/8}`. -/
theorem pow_floor_le (n t : ℕ) (hn : n ≠ 0) : (2 ^ (Nat.log 2 n / t)) ^ t ≤ n := by
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (by norm_num) (Nat.div_mul_le_self _ _)).trans
    (Nat.pow_log_le_self 2 hn)

/-- `n^{1/t} < 2 · 2^⌊(log n)/t⌋`. -/
theorem lt_pow_floor (n t : ℕ) (ht : 0 < t) : n < (2 * 2 ^ (Nat.log 2 n / t)) ^ t := by
  have h1 := Nat.div_add_mod (Nat.log 2 n) t
  have h2 := Nat.mod_lt (Nat.log 2 n) ht
  have h3 : Nat.log 2 n + 1 ≤ (Nat.log 2 n / t + 1) * t := by
    rw [Nat.add_mul, one_mul, Nat.mul_comm]; omega
  calc n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    _ ≤ 2 ^ ((Nat.log 2 n / t + 1) * t) := Nat.pow_le_pow_right (by norm_num) h3
    _ = (2 * 2 ^ (Nat.log 2 n / t)) ^ t := by rw [pow_mul, pow_succ']

/-- **Enough labels** (line 958): "There are `q^{κ d R²} ≥ n^H` choices for large `n`."
Here `d ≥ (H+1)/(η κ R²)` is the hypothesis `hd`, and "large `n`" is `q ≥ 2^H`. -/
theorem labels_enough (n t H κ d R : ℕ) (ht : 0 < t) (hd : (H + 1) * t ≤ κ * d * R ^ 2)
    (big : H ≤ Nat.log 2 n / t) : n ^ H ≤ (2 ^ (Nat.log 2 n / t)) ^ (κ * d * R ^ 2) := by
  have hn : n ≤ (2 * 2 ^ (Nat.log 2 n / t)) ^ t := (lt_pow_floor n t ht).le
  have hq1 : 1 ≤ 2 ^ (Nat.log 2 n / t) := Nat.one_le_two_pow
  have hqH : 2 ^ H ≤ 2 ^ (Nat.log 2 n / t) := Nat.pow_le_pow_right (by norm_num) big
  generalize 2 ^ (Nat.log 2 n / t) = q at hn hq1 hqH ⊢
  calc n ^ H ≤ ((2 * q) ^ t) ^ H := Nat.pow_le_pow_left hn H
    _ = (2 ^ H) ^ t * q ^ (t * H) := by ring
    _ ≤ q ^ t * q ^ (t * H) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hqH t)
    _ = q ^ ((H + 1) * t) := by ring
    _ ≤ q ^ (κ * d * R ^ 2) := Nat.pow_le_pow_right hq1 hd

/-- **Counting with the field size**: `q^e ≤ n^{η e}`, in the form `(q^e)^t ≤ n^e`.
With `e = 1 + κR²` this is the number of players `q^{1+κR²} ≤ n^{ηP}` (lines 959-962); with
`e = R d R²`, `R + (R-1) d R² + R² d R`, `κ d R` these are the three rows of the table
(lines 1070-1077), whose exponents are compared with `ε/3` in `rows`. -/
theorem count_le (n t e : ℕ) (hn : n ≠ 0) : ((2 ^ (Nat.log 2 n / t)) ^ e) ^ t ≤ n ^ e := by
  rw [← pow_mul, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (pow_floor_le n t hn) e

/-- **Enough teams for the recursive call** (line 979): `q ≥ n^{η/2}`, in the form
`n ≤ q^{2t}`, as soon as `q ≥ 2`. -/
theorem teams_many (n t : ℕ) (ht : 0 < t) (big : t ≤ Nat.log 2 n) :
    n ≤ (2 ^ (Nat.log 2 n / t)) ^ (2 * t) := by
  have hn : n ≤ (2 * 2 ^ (Nat.log 2 n / t)) ^ t := (lt_pow_floor n t ht).le
  have h2 : 2 ^ 1 ≤ 2 ^ (Nat.log 2 n / t) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.div_pos big ht)
  generalize 2 ^ (Nat.log 2 n / t) = q at hn h2 ⊢
  calc n ≤ (2 * q) ^ t := hn
    _ ≤ (q * q) ^ t := Nat.pow_le_pow_left (Nat.mul_le_mul_right q (by simpa using h2)) t
    _ = q ^ (2 * t) := by ring

/-- From `x^t ≤ n^a` to `x ≤ n^{a/t}`. -/
theorem le_rpow_of_pow_le (x n a t : ℕ) (ht : 0 < t) (h : x ^ t ≤ n ^ a) :
    (x : ℝ) ≤ (n : ℝ) ^ ((a : ℝ) / t) := by
  have h' : ((x : ℝ)) ^ t ≤ ((n : ℝ)) ^ a := by exact_mod_cast h
  calc (x : ℝ) = ((x : ℝ) ^ t) ^ ((t : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast (Nat.cast_nonneg x) ht.ne').symm
    _ ≤ ((n : ℝ) ^ a) ^ ((t : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h' (by positivity)
    _ = (n : ℝ) ^ ((a : ℝ) / t) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n), div_eq_mul_inv]

/-- From `n^a ≤ x^t` to `n^{a/t} ≤ x`. -/
theorem rpow_le_of_le_pow (x n a t : ℕ) (ht : 0 < t) (h : n ^ a ≤ x ^ t) :
    (n : ℝ) ^ ((a : ℝ) / t) ≤ (x : ℝ) := by
  have h' : ((n : ℝ)) ^ a ≤ ((x : ℝ)) ^ t := by exact_mod_cast h
  calc (n : ℝ) ^ ((a : ℝ) / t) = ((n : ℝ) ^ a) ^ ((t : ℝ)⁻¹) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n), div_eq_mul_inv]
    _ ≤ ((x : ℝ) ^ t) ^ ((t : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h' (by positivity)
    _ = (x : ℝ) := Real.pow_rpow_inv_natCast (Nat.cast_nonneg x) ht.ne'

/-- "This requires only `q^{1+κR²} ≤ n^δ` players by taking `η` small" (lines 961-962):
with `η = 1/t` and `ηP ≤ δ`, where `P = 1 + κR²`. -/
theorem players_few (n t κ R : ℕ) (δ : ℝ) (hn : n ≠ 0) (ht : 0 < t)
    (small : ((1 + κ * R ^ 2 : ℕ) : ℝ) / t ≤ δ) :
    (((2 ^ (Nat.log 2 n / t)) ^ (1 + κ * R ^ 2) : ℕ) : ℝ) ≤ (n : ℝ) ^ δ :=
  (le_rpow_of_pow_le _ n _ t ht (count_le n t _ hn)).trans
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) small)

/-- `q ≥ n^{η/2}` with real powers (line 979), `η = 1/t`. -/
theorem teams_many_real (n t : ℕ) (ht : 0 < t) (big : t ≤ Nat.log 2 n) :
    (n : ℝ) ^ ((1 : ℝ) / (2 * t)) ≤ ((2 ^ (Nat.log 2 n / t) : ℕ) : ℝ) := by
  have h := rpow_le_of_le_pow (2 ^ (Nat.log 2 n / t)) n 1 (2 * t) (by omega)
    (by simpa using teams_many n t ht big)
  simpa using h

/-- `ξ = η κ d R² ≤ H + 1 + η κ R²` (line 1067) for `d = ⌈(H+1)/(η κ R²)⌉` (line 953),
together with `H + 1 ≤ ξ`, which is what "enough labels" uses. -/
theorem xi_bounds (H η κ R : ℝ) (d : ℕ) (pos : 0 < η * κ * R ^ 2) (hH : 0 ≤ H)
    (hd : d = ⌈(H + 1) / (η * κ * R ^ 2)⌉₊) :
    H + 1 ≤ η * κ * d * R ^ 2 ∧ η * κ * d * R ^ 2 ≤ H + 1 + η * κ * R ^ 2 := by
  have ha : 0 ≤ (H + 1) / (η * κ * R ^ 2) := div_nonneg (by linarith) pos.le
  have h1 := Nat.le_ceil ((H + 1) / (η * κ * R ^ 2))
  have h2 := Nat.ceil_lt_add_one ha
  rw [← hd] at h1 h2
  have e : (H + 1) / (η * κ * R ^ 2) * (η * κ * R ^ 2) = H + 1 :=
    (eq_div_iff pos.ne').mp rfl
  have g1 := mul_le_mul_of_nonneg_right h1 pos.le
  have g2 := mul_le_mul_of_nonneg_right h2.le pos.le
  rw [e] at g1
  rw [add_mul, e] at g2
  constructor <;> linarith

/-- The exponents in the table of lines 1070-1077, as the paper writes them:
`q^{R d R²} = n^{ξR/κ}`, `q^{R+(R-1)dR²+R²dR} ≤ n^{ηR+2ξ/R}`, `q^{κ d R} = n^{ξ/R}`,
where `q = n^η` and `ξ = η κ d R²`. -/
theorem table (R η d κ ξ : ℝ) (hR : 1 ≤ R) (hη : 0 ≤ η) (hd : 0 ≤ d)
    (hκ : κ = R ^ 2 + R - 1) (hξ : ξ = η * κ * d * R ^ 2) :
    η * (R * d * R ^ 2) = ξ * R / κ ∧
    η * (R + (R - 1) * d * R ^ 2 + R ^ 2 * d * R) ≤ η * R + 2 * ξ / R ∧
    η * (κ * d * R) = ξ / R := by
  have hR0 : 0 < R := by linarith
  have hκ0 : 0 < κ := by rw [hκ]; nlinarith
  have e : 2 * ξ / R = 2 * η * κ * d * R := by
    rw [div_eq_iff hR0.ne', hξ]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [eq_div_iff hκ0.ne', hξ]; ring
  · rw [e, hκ]
    nlinarith [mul_nonneg (mul_nonneg hη hd) (show 0 ≤ 3 * R ^ 2 - 2 * R by nlinarith)]
  · rw [eq_div_iff hR0.ne', hξ]; ring

private theorem aux (R κ H ε w : ℝ) (hR : 0 < R) (hκ : R ^ 2 ≤ κ)
    (hw : κ * w ≤ (H + 1) * R) (hε : 12 * (H + 2) < ε * R) (hH : 0 ≤ H) : 12 * w < ε := by
  have hRw : R * w ≤ H + 1 := by
    rcases le_or_gt w 0 with h | h
    · nlinarith [mul_nonneg hR.le (neg_nonneg.mpr h)]
    · have h1 : R ^ 2 * w ≤ κ * w := mul_le_mul_of_nonneg_right hκ h.le
      have h2 : R * (R * w) ≤ R * (H + 1) := by linarith
      exact le_of_mul_le_mul_left h2 hR
  have h3 : R * (12 * w) < R * ε := by linarith
  exact lt_of_mul_lt_mul_left h3 hR.le

/-- **"Each row is `O(n^{ε/3})`"** (lines 1078-1079). With `κ = R² + R - 1`, `P = 1 + κR²`,
`ξ = η κ d R² ≤ H + 1 + η κ R²`, and the paper's choices `2(H+2)/R < ε/6` (hypothesis `hRε`)
and `ηP < ε/6` (hypothesis `hηε`), the three exponents of `n` in the table are below `ε/3`.
Only `R ≥ 2` is needed. -/
theorem rows (R H η ε d κ P : ℝ) (hR : 2 ≤ R) (hH : 0 ≤ H) (hη : 0 < η) (hd : 0 ≤ d)
    (hκ : κ = R ^ 2 + R - 1) (hP : P = 1 + κ * R ^ 2)
    (hξ : η * κ * d * R ^ 2 ≤ H + 1 + η * κ * R ^ 2)
    (hRε : 12 * (H + 2) < ε * R) (hηε : 6 * (η * P) < ε) :
    3 * (η * (R * d * R ^ 2)) < ε ∧
    3 * (η * (R + (R - 1) * d * R ^ 2 + R ^ 2 * d * R)) < ε ∧
    3 * (η * (κ * d * R)) < ε := by
  have hR0 : 0 < R := by linarith
  have hκ2 : R ^ 2 ≤ κ := by rw [hκ]; linarith
  have hκ0 : 0 < κ := lt_of_lt_of_le (by positivity) hκ2
  have hw1 : κ * (η * d * R ^ 3 - η * R ^ 3) ≤ (H + 1) * R := by
    have := mul_le_mul_of_nonneg_left hξ hR0.le
    linarith
  have a1 := aux R κ H ε _ hR0 hκ2 hw1 hRε hH
  have hP1 : R ^ 3 ≤ P := by
    rw [hP, hκ]; nlinarith [sq_nonneg (R ^ 2 - 1), sq_nonneg R]
  have hP2 : R + 2 * R ^ 3 ≤ P := by
    rw [hP, hκ]
    nlinarith [mul_nonneg (pow_nonneg hR0.le 3) (sub_nonneg.mpr hR),
      mul_nonneg (sq_nonneg (R - 1)) (show 0 ≤ R + 1 by linarith)]
  have hP3 : κ * R ≤ P := by
    rw [hP]
    nlinarith [mul_nonneg (mul_nonneg hκ0.le hR0.le) (show 0 ≤ R - 1 by linarith)]
  have m1 := mul_le_mul_of_nonneg_left hP1 hη.le
  have m2 := mul_le_mul_of_nonneg_left hP2 hη.le
  have m3 := mul_le_mul_of_nonneg_left hP3 hη.le
  have pos : 0 ≤ η * d * R ^ 2 := by positivity
  have h3 : R * (12 * (η * κ * d * R - η * κ * R)) < R * ε := by linarith
  have a3 := lt_of_mul_lt_mul_left h3 hR0.le
  have hε : 0 < ε := by
    by_contra h
    have := mul_nonneg (neg_nonneg.mpr (not_lt.mp h)) hR0.le
    linarith
  have e1 : η * (R * d * R ^ 2) = η * d * R ^ 3 := by ring
  have e3 : η * (κ * d * R) = η * κ * d * R := by ring
  have e3' : η * (κ * R) = η * κ * R := by ring
  rw [e3'] at m3
  rw [e1, e3]
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **"Their sum is at most `m n^ε` for large `n`"** (lines 1080-1082). `N₁, N₂, N₃` are the
numbers of recursive calls, of keys and of projections, each at most `C n^{ε/3}` by `rows`
(`C` is the constant factor); `c₁ ≤ m n^{ε/3}` is the cost of a recursive call, `c₂ ≤ m q^P`
with `q^P ≤ n^{ηP} ≤ n^{ε/6}` that of a key, and `c₃ ≤ m n^{o(1)} ≤ m n^{ε/6}` that of a
projection. "Large `n`" is `n^{ε/3} ≥ 3C`. -/
theorem cost_sum (n ε C m N₁ N₂ N₃ c₁ c₂ c₃ : ℝ) (hn : 1 ≤ n) (hε : 0 < ε) (hm : 0 ≤ m)
    (hC : 0 ≤ C)
    (hN₁ : N₁ ≤ C * n ^ (ε / 3)) (hN₂ : N₂ ≤ C * n ^ (ε / 3)) (hN₃ : N₃ ≤ C * n ^ (ε / 3))
    (hc₁ : c₁ ≤ m * n ^ (ε / 3)) (hc₂ : c₂ ≤ m * n ^ (ε / 6)) (hc₃ : c₃ ≤ m * n ^ (ε / 6))
    (c₁0 : 0 ≤ c₁) (c₂0 : 0 ≤ c₂) (c₃0 : 0 ≤ c₃)
    (big : 3 * C ≤ n ^ (ε / 3)) :
    N₁ * c₁ + N₂ * c₂ + N₃ * c₃ ≤ m * n ^ ε := by
  have hn0 : 0 ≤ n := by linarith
  have y1 : 1 ≤ n ^ (ε / 6) := Real.one_le_rpow hn (by positivity)
  have e3 : n ^ (ε / 3) = (n ^ (ε / 6)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]; congr 1; push_cast; ring
  have e1 : n ^ ε = (n ^ (ε / 6)) ^ 6 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]; congr 1; push_cast; ring
  rw [e3] at hN₁ hN₂ hN₃ hc₁ big
  rw [e1]
  generalize n ^ (ε / 6) = y at *
  have y0 : 0 ≤ y := by linarith
  have p1 : N₁ * c₁ ≤ (C * y ^ 2) * (m * y ^ 2) := mul_le_mul hN₁ hc₁ c₁0 (by positivity)
  have p2 : N₂ * c₂ ≤ (C * y ^ 2) * (m * y) := mul_le_mul hN₂ hc₂ c₂0 (by positivity)
  have p3 : N₃ * c₃ ≤ (C * y ^ 2) * (m * y) := mul_le_mul hN₃ hc₃ c₃0 (by positivity)
  have q1 : C * m * y ^ 3 ≤ C * m * y ^ 4 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ y1 (by norm_num)) (mul_nonneg hC hm)
  have q2 : 3 * C * (m * y ^ 4) ≤ y ^ 2 * (m * y ^ 4) :=
    mul_le_mul_of_nonneg_right big (by positivity)
  linarith

/-- **The tree has enough levels** (lines 911-917): with `H = 8a + 2` levels of
`⌊(log n)/8⌋` circuit levels each, a circuit of depth `D ≤ a log n` (that is `2^D ≤ n^a`) is
covered, for `log n ≥ 32a + 7`. -/
theorem levels_cover (n a D : ℕ) (ha : 1 ≤ a) (hD : 2 ^ D ≤ n ^ a)
    (big : 32 * a + 7 ≤ Nat.log 2 n) :
    D ≤ (8 * a + 2) * (Nat.log 2 n / 8) := by
  have h1 : n ^ a < 2 ^ ((Nat.log 2 n + 1) * a) := by
    rw [pow_mul]
    exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by norm_num) n) (by omega)
  have h2 : D < (Nat.log 2 n + 1) * a :=
    (Nat.pow_lt_pow_iff_right (by norm_num)).mp (lt_of_le_of_lt hD h1)
  have h3 := Nat.div_add_mod (Nat.log 2 n) 8
  have h4 := Nat.mod_lt (Nat.log 2 n) (by norm_num : 0 < 8)
  generalize Nat.log 2 n = L at *
  generalize L / 8 = s at *
  have hs : 4 * a ≤ s := by omega
  have h5 : (L + 1) * a ≤ (8 * a + 2) * s :=
    calc (L + 1) * a ≤ (8 * s + 8) * a := Nat.mul_le_mul_right a (by omega)
      _ = 8 * a * s + 8 * a := by ring
      _ ≤ 8 * a * s + 2 * s := by omega
      _ = (8 * a + 2) * s := by ring
  omega

/-- **Enough original players** (line 1089, `δ = 1/33`): `k = 2^⌊(log n)/32⌋ ≥ n^{1/33}` for
`log n ≥ 1055`. -/
theorem k_many (n : ℕ) (big : 1055 ≤ Nat.log 2 n) :
    (n : ℝ) ^ ((1 : ℝ) / 33) ≤ ((2 ^ (Nat.log 2 n / 32) : ℕ) : ℝ) := by
  have h1 : n ≤ (2 ^ (Nat.log 2 n / 32)) ^ 33 := by
    rw [← pow_mul]
    exact (Nat.lt_pow_succ_log_self (by norm_num) n).le.trans
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  simpa using rpow_le_of_le_pow (2 ^ (Nat.log 2 n / 32)) n 1 33 (by norm_num) (by simpa using h1)

/-- **The final cost** (line 1097): "The cost is at most `n^{1/4} + n^{1/32}`. Padded to
depth `⌊√n⌋`." If the published list has length at most `m n^{1/8}` with
`m = 2^⌊(log n)/8⌋`, and `k = 2^⌊(log n)/32⌋`, then `length + k ≤ ⌊√n⌋` for `n ≥ 16`. -/
theorem final_cost (n len : ℕ) (hn : 16 ≤ n)
    (hlen : (len : ℝ) ≤ ((2 ^ (Nat.log 2 n / 8) : ℕ) : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 8)) :
    len + 2 ^ (Nat.log 2 n / 32) ≤ Nat.sqrt n := by
  have hn0 : n ≠ 0 := by omega
  have hm := pow_floor_le n 8 hn0
  have hk := pow_floor_le n 32 hn0
  have hk1 : 1 ≤ 2 ^ (Nat.log 2 n / 32) := Nat.one_le_two_pow
  generalize 2 ^ (Nat.log 2 n / 8) = m at hm hlen
  generalize 2 ^ (Nat.log 2 n / 32) = k at hk hk1 ⊢
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hv0 : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 8) := Real.rpow_nonneg hnR _
  have hv8 : ((n : ℝ) ^ ((1 : ℝ) / 8)) ^ 8 = n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnR]; norm_num
  have hmR : ((m : ℝ)) ^ 8 ≤ n := by exact_mod_cast hm
  have hkR : ((k : ℝ)) ^ 32 ≤ n := by exact_mod_cast hk
  have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hn16 : (16 : ℝ) ≤ n := by exact_mod_cast hn
  generalize (n : ℝ) ^ ((1 : ℝ) / 8) = v at *
  have hmv : (m : ℝ) ≤ v := by
    by_contra h
    have := pow_lt_pow_left₀ (not_le.mp h) hv0 (by norm_num : (8 : ℕ) ≠ 0)
    linarith
  have hkv : (k : ℝ) ≤ v ^ 2 := by
    by_contra h
    have h1 := pow_lt_pow_left₀ (not_le.mp h) (by positivity) (by norm_num : (4 : ℕ) ≠ 0)
    have h2 : ((k : ℝ)) ^ 4 ≤ (k : ℝ) ^ 32 := pow_le_pow_right₀ hk1R (by norm_num)
    have h3 : (v ^ 2) ^ 4 = v ^ 8 := by ring
    linarith
  have hlen2 : (len : ℝ) ≤ v ^ 2 := by nlinarith
  have hv4 : 4 ≤ v ^ 4 := by
    by_contra h
    have h' := not_le.mp h
    have h0 : 0 ≤ v ^ 4 := by positivity
    have h1 : v ^ 4 * v ^ 4 < 4 * 4 := mul_lt_mul'' h' h' h0 h0
    have e : v ^ 4 * v ^ 4 = v ^ 8 := by ring
    linarith
  have hsq : ((len : ℝ) + k) ^ 2 ≤ n := by
    have hs : (len : ℝ) + k ≤ 2 * v ^ 2 := by linarith
    have hs0 : (0 : ℝ) ≤ (len : ℝ) + k := by positivity
    nlinarith [mul_le_mul hs hs hs0 (by positivity : (0:ℝ) ≤ 2 * v ^ 2)]
  rw [Nat.le_sqrt']
  exact_mod_cast hsq

end Cost


/-! ## The tree of lines 911-917: grouping `s` levels of a formula into one gate -/

namespace Unfold
variable {n : ℕ}

/-- A child of a formula: the left (`false`) or right (`true`) argument of a gate. A literal
or constant is its own child. -/
def child : Formula n → Bool → Formula n
  | .gate _ l r, b => if b then r else l
  | .lit i neg, _ => .lit i neg
  | .const c, _ => .const c

/-- The subformula `s` levels down, along the path given by the bits of `e` (lowest bit
first). -/
def descend : ℕ → Formula n → ℕ → Formula n
  | 0, φ, _ => φ
  | s + 1, φ, e => descend s (child φ (decide (e % 2 = 1))) (e / 2)

/-- The function computed by the top `s` levels of `φ`, in terms of the values `v e` of the
`2^s` subformulas `descend s φ e`. -/
def comb : ℕ → Formula n → (ℕ → Bool) → Bool
  | 0, _, v => v 0
  | s + 1, .gate op l r, v =>
      op (comb s l fun e => v (2 * e)) (comb s r fun e => v (2 * e + 1))
  | s + 1, .lit i neg, v => comb s (.lit i neg) fun e => v (2 * e)
  | s + 1, .const c, v => comb s (.const c) fun e => v (2 * e)

theorem descend_even (s : ℕ) (φ : Formula n) (e : ℕ) :
    descend (s + 1) φ (2 * e) = descend s (child φ false) e := by
  have h1 : 2 * e % 2 = 0 := by omega
  have h2 : 2 * e / 2 = e := by omega
  simp only [descend, h1, h2]
  rfl

theorem descend_odd (s : ℕ) (φ : Formula n) (e : ℕ) :
    descend (s + 1) φ (2 * e + 1) = descend s (child φ true) e := by
  have h1 : (2 * e + 1) % 2 = 1 := by omega
  have h2 : (2 * e + 1) / 2 = e := by omega
  simp only [descend, h1, h2]
  rfl

/-- Grouping `s` levels into one gate does not change the function. -/
theorem comb_eval (z : Cube n) : ∀ (s : ℕ) (φ : Formula n),
    comb s φ (fun e => (descend s φ e).eval z) = φ.eval z := by
  intro s
  induction s with
  | zero => intro φ; rfl
  | succ s ih =>
    intro φ
    cases φ with
    | gate op l r =>
      have hl : (fun e => (descend (s + 1) (.gate op l r) (2 * e)).eval z) =
          fun e => (descend s l e).eval z := funext fun e => by rw [descend_even]; rfl
      have hr : (fun e => (descend (s + 1) (.gate op l r) (2 * e + 1)).eval z) =
          fun e => (descend s r e).eval z := funext fun e => by rw [descend_odd]; rfl
      simp only [comb]
      rw [hl, hr, ih l, ih r]
      rfl
    | lit i neg =>
      have hl : (fun e => (descend (s + 1) (.lit i neg : Formula n) (2 * e)).eval z) =
          fun e => (descend s (.lit i neg : Formula n) e).eval z :=
        funext fun e => by rw [descend_even]; rfl
      simp only [comb]
      rw [hl, ih]
    | const c =>
      have hl : (fun e => (descend (s + 1) (.const c : Formula n) (2 * e)).eval z) =
          fun e => (descend s (.const c : Formula n) e).eval z :=
        funext fun e => by rw [descend_even]; rfl
      simp only [comb]
      rw [hl, ih]

/-- The grouped gate reads only its `2^s` arguments. -/
theorem comb_local : ∀ (s : ℕ) (φ : Formula n) (v v' : ℕ → Bool),
    (∀ e < 2 ^ s, v e = v' e) → comb s φ v = comb s φ v' := by
  intro s
  induction s with
  | zero => intro φ v v' h; exact h 0 (by norm_num)
  | succ s ih =>
    intro φ v v' h
    have he : ∀ e < 2 ^ s, v (2 * e) = v' (2 * e) := fun e he => h _ (by rw [pow_succ]; omega)
    have ho : ∀ e < 2 ^ s, v (2 * e + 1) = v' (2 * e + 1) :=
      fun e he => h _ (by rw [pow_succ]; omega)
    cases φ with
    | gate op l r =>
      simp only [comb]
      rw [ih l _ _ he, ih r _ _ ho]
    | lit i neg => simp only [comb]; exact ih _ _ _ he
    | const c => simp only [comb]; exact ih _ _ _ he

theorem child_depth (φ : Formula n) (b : Bool) : (child φ b).depth ≤ φ.depth - 1 := by
  cases φ with
  | gate op l r => cases b <;> simp only [child, Formula.depth] <;> simp
  | lit i neg => simp [child, Formula.depth]
  | const c => simp [child, Formula.depth]

theorem descend_depth : ∀ (s : ℕ) (φ : Formula n) (e : ℕ),
    (descend s φ e).depth ≤ φ.depth - s := by
  intro s
  induction s with
  | zero => intro φ e; exact le_rfl
  | succ s ih =>
    intro φ e
    have h1 := ih (child φ (decide (e % 2 = 1))) (e / 2)
    have h2 := child_depth φ (decide (e % 2 = 1))
    show (descend s (child φ (decide (e % 2 = 1))) (e / 2)).depth ≤ φ.depth - (s + 1)
    omega

/-- A formula of depth `0` as a literal or constant. -/
def toLeaf : Formula n → Leaf n
  | .lit i neg => .lit i neg
  | .const c => .const (bit c)
  | .gate _ _ _ => .const 0

theorem toLeaf_val (φ : Formula n) (h : φ.depth = 0) (z : Cube n) :
    (toLeaf φ).val z = bit (φ.eval z) := by
  cases φ with
  | lit i neg => rfl
  | const c => rfl
  | gate op l r => simp [Formula.depth] at h

/-- The subformula reached from `φ` after `j` blocks of `s` levels, along the path `p`. -/
def node (s : ℕ) (φ : Formula n) : ℕ → (ℕ → ℕ) → Formula n
  | 0, _ => φ
  | j + 1, p => descend s (node s φ j p) (p j)

theorem node_congr (s : ℕ) (φ : Formula n) : ∀ (j : ℕ) (p p' : ℕ → ℕ),
    (∀ i < j, p i = p' i) → node s φ j p = node s φ j p' := by
  intro j
  induction j with
  | zero => intro p p' _; rfl
  | succ j ih =>
    intro p p' h
    show descend s (node s φ j p) (p j) = descend s (node s φ j p') (p' j)
    rw [ih p p' fun i hi => h i (by omega), h j (by omega)]

theorem node_depth (s : ℕ) (φ : Formula n) : ∀ (j : ℕ) (p : ℕ → ℕ),
    (node s φ j p).depth ≤ φ.depth - j * s := by
  intro j
  induction j with
  | zero => intro p; simp [node]
  | succ j ih =>
    intro p
    have h1 := descend_depth s (node s φ j p) (p j)
    have h2 := ih p
    show (descend s (node s φ j p) (p j)).depth ≤ φ.depth - (j + 1) * s
    rw [Nat.add_mul, one_mul]
    omega

/-- A path through the tower as a sequence of argument positions. -/
def path {H m : ℕ} (p : Fin H → Fin m) : ℕ → ℕ := fun j => if h : j < H then (p ⟨j, h⟩).1 else 0

theorem path_update_ne {H m : ℕ} (p : Fin H → Fin m) (e : Fin m) (c i : ℕ) (hi : i ≠ c) :
    path (fun k : Fin H => if k.1 = c then e else p k) i = path p i := by
  unfold path
  by_cases h : i < H <;> simp [h, hi]

theorem path_update_eq {H m : ℕ} (p : Fin H → Fin m) (e : Fin m) (c : ℕ) (hc : c < H) :
    path (fun k : Fin H => if k.1 = c then e else p k) c = e.1 := by
  unfold path
  simp [hc]

/-- **The tree of lines 913-917** for a formula `φ` and blocks of `s` levels: `H` levels of
gates with `m = 2^s` arguments. A gate of any level is named by a path
`Fin H → Fin (2^s)`; at level `l` only the first `H - 1 - l` steps of the path matter. There
are `(2^s)^H ≤ n^H` paths. -/
def tower (s H : ℕ) (φ : Formula n) (hm : 2 ^ s ≤ n) : Tower n (2 ^ s) H where
  Gate := fun _ => Fin H → Fin (2 ^ s)
  fin := fun _ => inferInstance
  fn := fun l p x => bit (comb s (node s φ (H - 1 - l) (path p))
    fun e => if h : e < 2 ^ s then decide (x ⟨e, h⟩ = 1) else false)
  leaf := fun p e => toLeaf (descend s (node s φ (H - 1) (path p)) e.1)
  arg := fun l p e i => if i.1 = H - 2 - l then e else p i
  size := fun _ _ => by
    have h : Fintype.card (Fin H → Fin (2 ^ s)) = (2 ^ s) ^ H := by simp
    show Fintype.card (Fin H → Fin (2 ^ s)) ≤ n ^ H
    rw [h]
    exact Nat.pow_le_pow_left hm H

theorem decide_bit (b : Bool) : decide (bit b = 1) = b := by
  cases b <;> decide

private theorem block (s : ℕ) (N : Formula n) (z : Cube n) (w : Fin (2 ^ s) → Bit)
    (hw : ∀ e, w e = bit ((descend s N e.1).eval z)) :
    bit (comb s N fun e => if h : e < 2 ^ s then decide (w ⟨e, h⟩ = 1) else false) =
      bit (N.eval z) := by
  congr 1
  rw [← comb_eval z s N]
  apply comb_local
  intro e he
  rw [dif_pos he, hw, decide_bit]

/-- Every gate of the tower computes the subformula it stands for. -/
theorem tower_val (s H : ℕ) (φ : Formula n) (hm : 2 ^ s ≤ n) (hφ : φ.depth ≤ H * s) :
    ∀ l, l < H → ∀ (p : Fin H → Fin (2 ^ s)) (z : Cube n),
      (tower s H φ hm).val l p z = bit ((node s φ (H - 1 - l) (path p)).eval z) := by
  intro l
  induction l with
  | zero =>
    intro hH p z
    show (tower s H φ hm).fn 0 p (fun e => ((tower s H φ hm).leaf p e).val z) =
      bit ((node s φ (H - 1) (path p)).eval z)
    refine block s (node s φ (H - 1) (path p)) z
      (fun e => (toLeaf (descend s (node s φ (H - 1) (path p)) e.1)).val z) fun e => ?_
    have h1 := descend_depth s (node s φ (H - 1) (path p)) e.1
    have h2 := node_depth s φ (H - 1) (path p)
    have hH' : H = H - 1 + 1 := by omega
    have h3 : H * s = (H - 1) * s + s := by
      conv_lhs => rw [hH']
      ring
    exact toLeaf_val _ (by omega) z
  | succ l ih =>
    intro hH p z
    show (tower s H φ hm).fn (l + 1) p
        (fun e => (tower s H φ hm).val l ((tower s H φ hm).arg l p e) z) = _
    refine block s (node s φ (H - 1 - (l + 1)) (path p)) z
      (fun e => (tower s H φ hm).val l (fun i => if i.1 = H - 2 - l then e else p i) z)
      fun e => ?_
    show (tower s H φ hm).val l (fun i => if i.1 = H - 2 - l then e else p i) z = _
    rw [ih (by omega)]
    have hj : H - 1 - l = (H - 1 - (l + 1)) + 1 := by omega
    have hc : H - 2 - l = H - 1 - (l + 1) := by omega
    rw [hj, hc]
    show bit ((descend s (node s φ (H - 1 - (l + 1)) _) _).eval z) = _
    rw [path_update_eq p e _ (by omega),
      node_congr s φ _ _ (path p) fun i hi => path_update_ne p e _ i (by omega)]

/-- **Grouping and unfolding** (lines 911-917): a formula of depth at most `H s` is computed
at the top level of a tree with `H` levels of gates with `2^s` arguments. -/
theorem unfolding (s H : ℕ) (φ : Formula n) (hm : 2 ^ s ≤ n) (hH : 0 < H)
    (hφ : φ.depth ≤ H * s) :
    ∃ (T : Tower n (2 ^ s) H) (g : T.Gate (H - 1)), ∀ z, T.val (H - 1) g z = bit (φ.eval z) := by
  refine ⟨tower s H φ hm, fun _ => ⟨0, Nat.two_pow_pos s⟩, fun z => ?_⟩
  rw [tower_val s H φ hm hφ (H - 1) (by omega), Nat.sub_self]
  rfl

end Unfold

/-! ## Lemma 2.1 from Proposition 7.1 (lines 911-917 and 1089-1097) -/

/-- **Proposition 7.1 implies Lemma 2.1.** This is the reduction of lines 911-917 (the tree)
and 1089-1097 (the application): `H = 8a + 2`, `δ = 1/33`, `Δ = 1`, `ε = 1/8`, the original
family of `k` players, the `k` announcements, and the padding to depth `⌊√n⌋`. The threshold
is `n ≥ 2^{32a + 1055}` beyond the threshold of the proposition. Since `a` is an integer,
`⌈8a⌉ + 2 = 8a + 2`. -/
theorem lemmaA_of_propLevel (level : PropLevel) : LemmaA := by
  intro a ha
  obtain ⟨n₀, h⟩ := level (8 * a + 2) (1 / 33) (1 / 8) 1 (by norm_num) (by norm_num) le_rfl
  refine ⟨max n₀ (2 ^ (32 * a + 1055)), fun n hn I φ hφ => ?_⟩
  have hn1 : n₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ^ (32 * a + 1055) ≤ n := le_trans (le_max_right _ _) hn
  have hlog : 32 * a + 1055 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) hn2
  have h16 : 2 ^ 4 ≤ 2 ^ (32 * a + 1055) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hn16 : 16 ≤ n := le_trans (by simpa using h16) hn2
  have hn0 : n ≠ 0 := by omega
  have hm : 2 ^ (Nat.log 2 n / 8) ≤ n :=
    (Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self _ _)).trans (Nat.pow_log_le_self 2 hn0)
  have hdepth : φ.depth ≤ (8 * a + 2) * (Nat.log 2 n / 8) :=
    Cost.levels_cover n a _ ha hφ (by omega)
  obtain ⟨T, g, hg⟩ := Unfold.unfolding (Nat.log 2 n / 8) (8 * a + 2) φ hm (by omega) hdepth
  obtain ⟨Ψ, pub, len, sh⟩ := h n hn1 T (Fin (2 ^ (Nat.log 2 n / 32))) I.view
    (by rw [Fintype.card_fin]; exact Cost.k_many n (by omega))
    (fun j => I.missed_le_one j) (8 * a + 2 - 1) (by omega)
  have shared : Shared I.view Ψ fun z => bit (φ.eval z) := by
    have := sh g
    rwa [show T.val (8 * a + 2 - 1) g = fun z => bit (φ.eval z) from funext hg] at this
  exact (protocol_of_shared I φ.eval pub shared).mono (Nat.two_pow_pos _)
    (Cost.final_cost n Ψ.length hn16 len)


/-! ## Expanding `G`: the first and the second sum (lines 1003-1025) -/

namespace Isolate
variable {α I B Lab Lab' : Type} [Fintype α] [DecidableEq α] [Fintype I] [DecidableEq I]
  [Fintype B] [DecidableEq Lab] [DecidableEq Lab']

/-- One term `α^{[κ] \ ⋃M} ∏_{S ∈ M} z_S` of the polynomial `G` of Lemma 6.1. -/
def term (M : Finset (Finset α)) : Matching.Vars α :=
  fun z u => Matching.mask (univ \ M.biUnion id) u * ∏ A ∈ M, z A

omit [DecidableEq I] [DecidableEq Lab'] in
/-- **Expanding `G(w, α)`** (line 1016). `G` is a sum of terms, one for each matching `M k`
(the matchings with coefficient one, listed with repetition allowed). Suppose that for the
slots `A` of these matchings `w_A = ∑_b [c(i, A, b)] σ_{A,b}(i)`. Then the sum over all gates
`i` of `G(w, α)` is the sum, over the matchings and the tuples `(b_A)_{A ∈ M}`, of the sum of
the products `∏_{A ∈ M} σ_{A, b_A}(i)` over the gates `i` that agree with the target `t` on
`[κ] \ ⋃M` and satisfy `c(i, A, b_A)` in every slot. -/
theorem expand_sum {ι : Type} [Fintype ι] (ζ : I → α → Lab) (σ : I → Finset α → B → Bit)
    (G : Matching.Vars α) (M : ι → Finset (Finset α)) (hG : ∀ z u, G z u = ∑ k, term (M k) z u)
    (c : I → Finset α → B → Prop) [∀ i A b, Decidable (c i A b)] (w : I → Finset α → Bit)
    (hw : ∀ i k, ∀ A ∈ M k, w i A = ∑ b, if c i A b then σ i A b else 0) (t : I) :
    ∑ i, G (w i) (ind ζ t i) = ∑ k, ∑ b : {A // A ∈ M k} → B,
      ∑ i ∈ univ.filter (fun i => (∀ j ∈ univ \ (M k).biUnion id, ζ i j = ζ t j) ∧
        ∀ A : {A // A ∈ M k}, c i A.1 (b A)), ∏ A : {A // A ∈ M k}, σ i A.1 (b A) := by
  simp_rw [hG]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  have per : ∀ i, term (M k) (w i) (ind ζ t i) = ∑ b : {A // A ∈ M k} → B,
      if (∀ j ∈ univ \ (M k).biUnion id, ζ i j = ζ t j) ∧ ∀ A : {A // A ∈ M k}, c i A.1 (b A)
      then ∏ A : {A // A ∈ M k}, σ i A.1 (b A) else 0 := by
    intro i
    have h2 : ∏ A ∈ M k, w i A = ∑ b : {A // A ∈ M k} → B,
        if ∀ A : {A // A ∈ M k}, c i A.1 (b A)
        then ∏ A : {A // A ∈ M k}, σ i A.1 (b A) else 0 := by
      rw [← Finset.prod_coe_sort (M k) (w i),
        Finset.prod_congr rfl (fun (A : {A // A ∈ M k}) _ => hw i k A.1 A.2),
        Finset.prod_univ_sum (fun _ : {A // A ∈ M k} => (univ : Finset B))
          (fun A b => if c i A.1 b then σ i A.1 b else 0), Fintype.piFinset_univ]
      refine sum_congr rfl fun b _ => ?_
      rw [Fintype.prod_ite_zero]
    unfold term
    rw [h2]
    by_cases a1 : ∀ j ∈ univ \ (M k).biUnion id, ζ i j = ζ t j
    · have hm : Matching.mask (univ \ (M k).biUnion id) (ind ζ t i) = 1 :=
        prod_eq_one fun j hj => if_pos (a1 j hj)
      rw [hm, one_mul]
      refine sum_congr rfl fun b _ => ?_
      by_cases a2 : ∀ A : {A // A ∈ M k}, c i A.1 (b A)
      · rw [if_pos a2, if_pos ⟨a1, a2⟩]
      · rw [if_neg a2, if_neg fun h => a2 h.2]
    · have hm : Matching.mask (univ \ (M k).biUnion id) (ind ζ t i) = 0 := by
        simp only [not_forall] at a1
        obtain ⟨j, hj, ne⟩ := a1
        exact prod_eq_zero hj (if_neg ne)
      rw [hm, zero_mul]
      exact (sum_eq_zero fun b _ => if_neg fun h => a1 h.1).symm
  simp_rw [per]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_filter]

variable (ζ : I → α → Lab) (proj : Lab → B → Lab') (σ : I → Finset α → B → Bit) (x : I → Bit)

omit [DecidableEq I] in
/-- **The first sum** (lines 1003-1018): `∑_{ζ'} G(z, α)` is the sum over the matchings `M`
and the tuples `(b_S)_{S ∈ M}` of the sum of the products
`π = ∏_{S ∈ M} σ_{S,b_S}(ζ', e)` over the gates `ζ'` with the key of the target:
`ζ'|_I = ζ|_I` for `I = [κ] \ ⋃M`, and `ζ'|_S(X, b_S, Z) = ζ|_S(X, b_S, Z)` for `S ∈ M`. -/
theorem first_sum {ι : Type} [Fintype ι] (G : Matching.Vars α) (M : ι → Finset (Finset α))
    (hG : ∀ z u, G z u = ∑ k, term (M k) z u) (t : I) :
    ∑ i, G (zS ζ proj σ t i) (ind ζ t i) = ∑ k, ∑ b : {A // A ∈ M k} → B,
      ∑ i ∈ univ.filter (fun i => (∀ j ∈ univ \ (M k).biUnion id, ζ i j = ζ t j) ∧
        ∀ A : {A // A ∈ M k}, ∀ j ∈ A.1, proj (ζ t j) (b A) = proj (ζ i j) (b A)),
        ∏ A : {A // A ∈ M k}, σ i A.1 (b A) :=
  expand_sum ζ σ G M hG (fun i A b => ∀ j ∈ A, proj (ζ t j) b = proj (ζ i j) b)
    (fun i => zS ζ proj σ t i) (fun i _ A _ => by unfold zS; rw [sum_filter]) t

omit [DecidableEq I] in
/-- **The second sum** (lines 1021-1022): "The same products contribute with the additional
restriction that `ζ|_S ≠ ζ'|_S` in every slot of `M`." The hypothesis `share` is the outcome
of the recursive calls, `x_{ζ'}[e] = ∑_b σ_{S,b}(ζ', e)`, for the slots of the matchings. -/
theorem second_sum {ι : Type} [Fintype ι] (G : Matching.Vars α) (M : ι → Finset (Finset α))
    (hG : ∀ z u, G z u = ∑ k, term (M k) z u)
    (share : ∀ i k, ∀ A ∈ M k, ∑ b, σ i A b = x i) (t : I) :
    ∑ i, G (zS' ζ proj σ x t i) (ind ζ t i) = ∑ k, ∑ b : {A // A ∈ M k} → B,
      ∑ i ∈ univ.filter (fun i => (∀ j ∈ univ \ (M k).biUnion id, ζ i j = ζ t j) ∧
        ∀ A : {A // A ∈ M k}, (∀ j ∈ A.1, proj (ζ t j) (b A) = proj (ζ i j) (b A)) ∧
          ¬ ∀ j ∈ A.1, ζ i j = ζ t j),
        ∏ A : {A // A ∈ M k}, σ i A.1 (b A) :=
  expand_sum ζ σ G M hG
    (fun i A b => (∀ j ∈ A, proj (ζ t j) b = proj (ζ i j) b) ∧ ¬ ∀ j ∈ A, ζ i j = ζ t j)
    (fun i => zS' ζ proj σ x t i) (fun i k A hA => by
      by_cases h : ∀ j ∈ A, ζ i j = ζ t j
      · rw [(agree ζ proj σ x t i A h (share i k A hA)).2]
        exact (sum_eq_zero fun b _ => if_neg fun hc => hc.2 h).symm
      · rw [differ ζ proj σ x t i A h]
        unfold zS
        rw [sum_filter]
        refine sum_congr rfl fun b _ => ?_
        simp [h]) t

end Isolate


/-! ## Lemma 6.1 in the expanded form used in Section 7 -/

/-- A polynomial built as in the proof of Lemma 6.1 (`Matching.Packed`) is a sum of terms
`α^{S \ ⋃M} ∏_{A ∈ M} z_A`, one for each member `M k` of a finite family of sets of `d`
pairwise disjoint `r`-subsets of `S`. This is the form in which Lemma 6.1 states `G`
(lines 864-869); a matching may be listed several times, and its coefficient `c_M` is the
parity of the number of times. Needs `r ≥ 1`, as in the paper. -/
theorem Isolate.packed_rep {α : Type} [DecidableEq α] {r d : ℕ} {S : Finset α}
    {f : Matching.Vars α} (hr : 1 ≤ r) (h : Matching.Packed r d S f) :
    ∃ (ι : Type) (_ : Fintype ι) (M : ι → Finset (Finset α)),
      (∀ k, (M k).card = d ∧ (∀ A ∈ M k, A.card = r ∧ A ⊆ S) ∧
        ∀ A ∈ M k, ∀ A' ∈ M k, A ≠ A' → Disjoint A A') ∧
      ∀ z u, f z u = ∑ k, Matching.mask (S \ (M k).biUnion id) u * ∏ A ∈ M k, z A := by
  induction h with
  | @atom A size =>
    refine ⟨Unit, inferInstance, fun _ => {A}, fun _ => ⟨card_singleton A, ?_, ?_⟩,
      fun z u => ?_⟩
    · intro A' hA'
      rw [mem_singleton.mp hA']
      exact ⟨size, subset_rfl⟩
    · intro A' hA' A'' hA'' ne
      exact (ne ((mem_singleton.mp hA').trans (mem_singleton.mp hA'').symm)).elim
    · simp [Matching.mask]
  | zero =>
    exact ⟨Empty, inferInstance, fun k => k.elim, fun k => k.elim, fun z u => by simp⟩
  | @plus d S f g hf hg ihf ihg =>
    obtain ⟨ι₁, _, M₁, p₁, e₁⟩ := ihf
    obtain ⟨ι₂, _, M₂, p₂, e₂⟩ := ihg
    refine ⟨ι₁ ⊕ ι₂, inferInstance, Sum.elim M₁ M₂, ?_, fun z u => ?_⟩
    · rintro (k | k)
      · exact p₁ k
      · exact p₂ k
    · show f z u + g z u = _
      rw [e₁, e₂, Fintype.sum_sum_type]
      rfl
  | @pair d A B S f g hf hg ha hb hd ihf ihg =>
    obtain ⟨ι₁, _, M₁, p₁, e₁⟩ := ihf
    obtain ⟨ι₂, _, M₂, p₂, e₂⟩ := ihg
    have fam : ∀ k₁ k₂, Disjoint (M₁ k₁) (M₂ k₂) := by
      intro k₁ k₂
      rw [Finset.disjoint_left]
      intro A' h1 h2
      have c1 := (p₁ k₁).2.1 A' h1
      have c2 := (p₂ k₂).2.1 A' h2
      have ne : A'.Nonempty := card_pos.mp (by omega)
      obtain ⟨a, ha'⟩ := ne
      exact Finset.disjoint_left.mp hd (c1.2 ha') (c2.2 ha')
    have key : ∀ (z : Finset α → Bit) (u : α → Bit) k₁ k₂,
        Matching.mask (A \ (M₁ k₁).biUnion id) u * (∏ A' ∈ M₁ k₁, z A') *
          (Matching.mask (B \ (M₂ k₂).biUnion id) u * ∏ A' ∈ M₂ k₂, z A') *
          Matching.mask (S \ (A ∪ B)) u =
        Matching.mask (S \ (M₁ k₁ ∪ M₂ k₂).biUnion id) u * ∏ A' ∈ M₁ k₁ ∪ M₂ k₂, z A' := by
      intro z u k₁ k₂
      have hU₁ : (M₁ k₁).biUnion id ⊆ A := fun a ha' => by
        obtain ⟨A', hA', haA⟩ := mem_biUnion.mp ha'
        exact ((p₁ k₁).2.1 A' hA').2 haA
      have hU₂ : (M₂ k₂).biUnion id ⊆ B := fun a ha' => by
        obtain ⟨A', hA', haA⟩ := mem_biUnion.mp ha'
        exact ((p₂ k₂).2.1 A' hA').2 haA
      have hset : S \ (M₁ k₁ ∪ M₂ k₂).biUnion id =
          (A \ (M₁ k₁).biUnion id ∪ B \ (M₂ k₂).biUnion id) ∪ S \ (A ∪ B) := by
        rw [Finset.union_biUnion]
        ext a
        simp only [mem_sdiff, mem_union]
        have f1 := @hU₁ a
        have f2 := @hU₂ a
        have f3 := @ha a
        have f4 := @hb a
        have f5 : ¬ (a ∈ A ∧ a ∈ B) := fun h => Finset.disjoint_left.mp hd h.1 h.2
        tauto
      have d12 : Disjoint (A \ (M₁ k₁).biUnion id) (B \ (M₂ k₂).biUnion id) :=
        Finset.disjoint_left.mpr fun a h1 h2 =>
          Finset.disjoint_left.mp hd (mem_sdiff.mp h1).1 (mem_sdiff.mp h2).1
      have d123 : Disjoint (A \ (M₁ k₁).biUnion id ∪ B \ (M₂ k₂).biUnion id) (S \ (A ∪ B)) :=
        Finset.disjoint_left.mpr fun a h1 h2 => by
          have h3 := (mem_sdiff.mp h2).2
          rcases mem_union.mp h1 with h | h
          · exact h3 (mem_union_left _ (mem_sdiff.mp h).1)
          · exact h3 (mem_union_right _ (mem_sdiff.mp h).1)
      have hmask : Matching.mask (S \ (M₁ k₁ ∪ M₂ k₂).biUnion id) u =
          Matching.mask (A \ (M₁ k₁).biUnion id) u * Matching.mask (B \ (M₂ k₂).biUnion id) u *
            Matching.mask (S \ (A ∪ B)) u := by
        unfold Matching.mask
        rw [hset, prod_union d123, prod_union d12]
      rw [prod_union (fam k₁ k₂), hmask]
      ring
    refine ⟨ι₁ × ι₂, inferInstance, fun k => M₁ k.1 ∪ M₂ k.2, fun k => ⟨?_, ?_, ?_⟩,
      fun z u => ?_⟩
    · rw [card_union_of_disjoint (fam k.1 k.2), (p₁ k.1).1, (p₂ k.2).1]
    · intro A' hA'
      rcases mem_union.mp hA' with h | h
      · exact ⟨((p₁ k.1).2.1 A' h).1, ((p₁ k.1).2.1 A' h).2.trans ha⟩
      · exact ⟨((p₂ k.2).2.1 A' h).1, ((p₂ k.2).2.1 A' h).2.trans hb⟩
    · intro A' hA' A'' hA'' ne
      rcases mem_union.mp hA' with h | h <;> rcases mem_union.mp hA'' with h' | h'
      · exact (p₁ k.1).2.2 A' h A'' h' ne
      · exact hd.mono ((p₁ k.1).2.1 A' h).2 ((p₂ k.2).2.1 A'' h').2
      · exact (hd.mono ((p₁ k.1).2.1 A'' h').2 ((p₂ k.2).2.1 A' h).2).symm
      · exact (p₂ k.2).2.2 A' h A'' h' ne
    · show f z u * g z u * Matching.mask (S \ (A ∪ B)) u = _
      rw [e₁, e₂, Finset.sum_mul_sum, Fintype.sum_prod_type, Finset.sum_mul]
      exact sum_congr rfl fun k₁ _ => by
        rw [Finset.sum_mul]
        exact sum_congr rfl fun k₂ _ => key z u k₁ k₂

/-- **Lemma 6.1 with `r = D = R = 2^e`, `κ = R² + R - 1`** (lines 863-878 and 949), in the
form the paper states it: a polynomial `G` that is a sum of terms
`α^{[κ] \ ⋃M} ∏_{S ∈ M} z_S` over sets `M` of `R` pairwise disjoint `R`-subsets of `[κ]`, and
satisfies `G((z_S + σ α^S)_S, α) + G(z, α) = σ α^{[κ]}` (`Matching.Moves`). -/
theorem Isolate.exists_G_expanded {α : Type} [Fintype α] [DecidableEq α] (e : ℕ)
    (hα : Fintype.card α = (2 ^ e) ^ 2 + 2 ^ e - 1) :
    ∃ G : Matching.Vars α, Matching.Moves univ G ∧
      ∃ (ι : Type) (_ : Fintype ι) (M : ι → Finset (Finset α)),
        (∀ k, (M k).card = 2 ^ e ∧ (∀ A ∈ M k, A.card = 2 ^ e) ∧
          ∀ A ∈ M k, ∀ A' ∈ M k, A ≠ A' → Disjoint A A') ∧
        ∀ z u, G z u = ∑ k, Isolate.term (M k) z u := by
  obtain ⟨G, packed, move⟩ := Isolate.exists_G (α := α) e hα
  obtain ⟨ι, inst, M, p, rep⟩ := Isolate.packed_rep Nat.one_le_two_pow packed
  exact ⟨G, move, ι, inst, M,
    fun k => ⟨(p k).1, fun A hA => ((p k).2.1 A hA).1, (p k).2.2⟩,
    fun z u => (rep z u).trans (sum_congr rfl fun k _ => rfl)⟩

/-- **"Isolating one gate", fully expanded** (lines 987-1025). With distinct labels, shares
`x_{ζ'}[e] = ∑_b σ_{S,b}(ζ', e)` for the slots, and `G` as in Lemma 6.1, the argument
`x_ζ[e]` of the target is the sum of two sums of products `∏_{S ∈ M} σ_{S,b_S}(ζ', e)` over
matchings `M`, tuples `(b_S)` and gates `ζ'` with the key of the target; in the second sum
`ζ'` must moreover differ from `ζ` in every slot of `M`. -/
theorem Isolate.isolate_expanded {α I B Lab Lab' ι : Type} [Fintype α] [DecidableEq α]
    [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq Lab] [DecidableEq Lab'] [Fintype ι]
    (ζ : I → α → Lab) (proj : Lab → B → Lab') (σ : I → Finset α → B → Bit) (x : I → Bit)
    (G : Matching.Vars α) (move : Matching.Moves univ G) (M : ι → Finset (Finset α))
    (hG : ∀ z u, G z u = ∑ k, Isolate.term (M k) z u) (inj : Function.Injective ζ)
    (share : ∀ i k, ∀ A ∈ M k, ∑ b, σ i A b = x i) (t : I) :
    x t =
      (∑ k, ∑ b : {A // A ∈ M k} → B,
        ∑ i ∈ univ.filter (fun i => (∀ j ∈ univ \ (M k).biUnion id, ζ i j = ζ t j) ∧
          ∀ A : {A // A ∈ M k}, ∀ j ∈ A.1, proj (ζ t j) (b A) = proj (ζ i j) (b A)),
          ∏ A : {A // A ∈ M k}, σ i A.1 (b A)) +
      ∑ k, ∑ b : {A // A ∈ M k} → B,
        ∑ i ∈ univ.filter (fun i => (∀ j ∈ univ \ (M k).biUnion id, ζ i j = ζ t j) ∧
          ∀ A : {A // A ∈ M k}, (∀ j ∈ A.1, proj (ζ t j) (b A) = proj (ζ i j) (b A)) ∧
            ¬ ∀ j ∈ A.1, ζ i j = ζ t j),
          ∏ A : {A // A ∈ M k}, σ i A.1 (b A) := by
  rw [← Isolate.first_sum ζ proj σ G M hG t, ← Isolate.second_sum ζ proj σ x G M hG share t]
  exact Isolate.isolate ζ proj σ x move inj t


/-! ## The first sum is public: all keys together (lines 1003-1018) -/

section FirstSumPublic
variable {n : ℕ} {P : Type}

/-- Keyed broadcast for a whole family of sums: for each `q` in a finite set `S` of keys, a
sum of functions each seen by some player. After `|S| · |P|` further published functions
every one of the sums is public. -/
theorem broadcast_many [Fintype P] (view : P → Finset (Fin n)) {Ψ : List (Fn n)}
    (pub : Published view Ψ) {Q ι : Type} (S : Finset Q) (s : Q → Finset ι) (π : Q → ι → Fn n)
    (h : ∀ q ∈ S, ∀ i ∈ s q, ∃ p, Sees (view p) Ψ (π q i)) :
    ∃ L : List (Fn n), L.length = S.card * Fintype.card P ∧ Published view (L ++ Ψ) ∧
      ∀ q ∈ S, Sees ∅ (L ++ Ψ) (fun z => ∑ i ∈ s q, π q i z) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simpa using pub, fun q hq => by simp at hq⟩
  | insert q S hq ih =>
    obtain ⟨L, len, pubL, seen⟩ := ih fun q' hq' => h q' (mem_insert_of_mem hq')
    obtain ⟨L', len', pubL', seen'⟩ := broadcast view pubL (s q) (π q) fun i hi => by
      obtain ⟨p, hp⟩ := h q (mem_insert_self q S) i hi
      exact ⟨p, hp.mono subset_rfl fun ψ hψ => List.mem_append_right _ hψ⟩
    refine ⟨L' ++ L, ?_, by rwa [List.append_assoc], fun q' hq' => ?_⟩
    · rw [List.length_append, len, len', card_insert_of_notMem hq]
      ring
    · rw [List.append_assoc]
      rcases mem_insert.mp hq' with rfl | hq''
      · exact seen'
      · exact (seen q' hq'').mono subset_rfl fun ψ hψ => List.mem_append_right _ hψ

/-- **"The first sum is public after a short broadcast"** (lines 1003-1018), for all argument
positions `e : E` and all targets at once.

`σ e i S b` is the share `σ_{S,b}(ζ', e)` of gate `i`, now a function on `Ω`. `G` is the sum
of the terms of the matchings `M k`. `key k b i` is the key of gate `i` for the matching
`M k` and the tuple `b`; hypothesis `hkey` says that two gates have the same key exactly when
they agree on `I = [κ] \ ⋃M` and, for every slot `S ∈ M`, after substituting `b_S` for `Y`
(line 1007). Hypothesis `seenBy` is the conclusion of `product_seen`: a single player sees
each product given `Ψ`.

Conclusion: after `N · |P|` further published functions, where `N` is the number of
quadruples (position, matching, tuple, key value), the first sum `∑_{ζ'} G(z, α)` is public
for every position and target. In the paper `|E| = m` and `|P| = q^P`, which is the cost
"each key at most `m q^P`" of line 1080. -/
theorem first_sum_public {α I B Lab Lab' ι Key E : Type} [Fintype α] [DecidableEq α]
    [Fintype I] [Fintype B] [DecidableEq Lab] [DecidableEq Lab'] [Fintype ι] [Fintype Key]
    [DecidableEq Key] [Fintype E] [Fintype P] (view : P → Finset (Fin n)) {Ψ : List (Fn n)}
    (pub : Published view Ψ) (ζ : I → α → Lab) (proj : Lab → B → Lab')
    (σ : E → I → Finset α → B → Fn n) (G : Matching.Vars α) (M : ι → Finset (Finset α))
    (hG : ∀ z u, G z u = ∑ k, Isolate.term (M k) z u)
    (key : (k : ι) → ({A // A ∈ M k} → B) → I → Key)
    (hkey : ∀ k b i t, key k b i = key k b t ↔
      ((∀ j ∈ univ \ (M k).biUnion id, ζ i j = ζ t j) ∧
        ∀ A : {A // A ∈ M k}, ∀ j ∈ A.1, proj (ζ t j) (b A) = proj (ζ i j) (b A)))
    (seenBy : ∀ e k (b : {A // A ∈ M k} → B) i,
      ∃ p, Sees (view p) Ψ (fun z => ∏ A : {A // A ∈ M k}, σ e i A.1 (b A) z)) :
    ∃ L : List (Fn n),
      L.length =
        Fintype.card (E × ((k : ι) × ({A // A ∈ M k} → B) × Key)) * Fintype.card P ∧
      Published view (L ++ Ψ) ∧
      ∀ e t, Sees ∅ (L ++ Ψ) (fun z =>
        ∑ i, G (Isolate.zS ζ proj (fun i A b => σ e i A b z) t i) (Isolate.ind ζ t i)) := by
  obtain ⟨L, len, pubL, seen⟩ := broadcast_many view pub
    (univ : Finset (E × ((k : ι) × ({A // A ∈ M k} → B) × Key)))
    (fun q => univ.filter fun i => key q.2.1 q.2.2.1 i = q.2.2.2)
    (fun q i z => ∏ A : {A // A ∈ M q.2.1}, σ q.1 i A.1 (q.2.2.1 A) z)
    (fun q _ i _ => seenBy q.1 q.2.1 q.2.2.1 i)
  refine ⟨L, by rw [len, card_univ], pubL, fun e t => ?_⟩
  have eq : (fun z => ∑ i, G (Isolate.zS ζ proj (fun i A b => σ e i A b z) t i)
      (Isolate.ind ζ t i)) = fun z => ∑ k, ∑ b : {A // A ∈ M k} → B,
        ∑ i ∈ univ.filter (fun i => key k b i = key k b t),
          ∏ A : {A // A ∈ M k}, σ e i A.1 (b A) z := by
    funext z
    rw [Isolate.first_sum ζ proj (fun i A b => σ e i A b z) G M hG t]
    refine sum_congr rfl fun k _ => sum_congr rfl fun b _ => ?_
    rw [Finset.filter_congr fun i _ => (hkey k b i t).symm]
  rw [eq]
  exact Sees.sum _ _ fun k _ => Sees.sum _ _ fun b _ =>
    seen (e, ⟨k, b, key k b t⟩) (mem_univ _)

end FirstSumPublic


/-! ## The constants can be chosen (lines 947-962 and 1078-1079) -/

namespace Cost

/-- **Choice of the constants** (lines 948-954, 961-962, 1078-1079): "Choose `R` so
`2(H+2)/R < ε/6`, then `η` so `ηP < min(δ, ε/6, 1)`." For every `H` and `δ, ε > 0` there are
a power of two `R = 2^e ≥ 2`, a constant `η = 1/t` and `d = ⌈(H+1)/(ηκR²)⌉` such that, with
`κ = R² + R - 1`:

* `H + 1 ≤ η κ d R²`, which gives enough labels (`labels_enough`);
* `ηP ≤ δ` with `P = 1 + κR²`, which bounds the number of players (`players_few`);
* the three exponents of the table are below `ε/3` (`rows`). -/
theorem parameters (H : ℕ) (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ e t d : ℕ, 1 ≤ e ∧ 0 < t ∧
      ∀ R κ η D : ℝ, R = 2 ^ e → κ = R ^ 2 + R - 1 → η = 1 / t → D = d →
        (H : ℝ) + 1 ≤ η * κ * D * R ^ 2 ∧ η * (1 + κ * R ^ 2) ≤ δ ∧
        3 * (η * (R * D * R ^ 2)) < ε ∧
        3 * (η * (R + (R - 1) * D * R ^ 2 + R ^ 2 * D * R)) < ε ∧
        3 * (η * (κ * D * R)) < ε := by
  obtain ⟨e0, he0⟩ := pow_unbounded_of_one_lt (12 * ((H : ℝ) + 2) / ε) (one_lt_two (α := ℝ))
  have hR1 : (1 : ℝ) ≤ 2 ^ e0 := one_le_pow₀ (by norm_num)
  have hR2' : (2 : ℝ) ≤ 2 ^ (e0 + 1) := by rw [pow_succ]; linarith
  have hRε' : 12 * ((H : ℝ) + 2) < ε * 2 ^ (e0 + 1) := by
    have h1 := (div_lt_iff₀ hε).mp he0
    have h2 : 0 < ε * 2 ^ e0 := by positivity
    rw [pow_succ]
    linarith [mul_comm ((2 : ℝ) ^ e0) ε, mul_assoc ε ((2 : ℝ) ^ e0) 2]
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = 2 ^ (e0 + 1) := ⟨_, rfl⟩
  rw [← hRdef] at hR2' hRε'
  have hκ0 : 0 < R ^ 2 + R - 1 := by nlinarith
  have hP0 : 0 < 1 + (R ^ 2 + R - 1) * R ^ 2 := by positivity
  obtain ⟨t, ht⟩ := exists_nat_gt
    (max ((1 + (R ^ 2 + R - 1) * R ^ 2) / δ) (6 * (1 + (R ^ 2 + R - 1) * R ^ 2) / ε))
  have ht1 := lt_of_le_of_lt (le_max_left _ _) ht
  have ht2 := lt_of_le_of_lt (le_max_right _ _) ht
  have htpos : (0 : ℝ) < t := lt_trans (div_pos hP0 hδ) ht1
  have hη : (0 : ℝ) < 1 / t := one_div_pos.mpr htpos
  have pos : 0 < 1 / (t : ℝ) * (R ^ 2 + R - 1) * R ^ 2 := by positivity
  refine ⟨e0 + 1, t, ⌈((H : ℝ) + 1) / (1 / (t : ℝ) * (R ^ 2 + R - 1) * R ^ 2)⌉₊, by omega,
    by exact_mod_cast htpos, ?_⟩
  intro R' κ η D hR' hκ hη' hD
  obtain rfl : R = R' := hRdef.trans hR'.symm
  subst hκ hη' hD
  have xi := xi_bounds H (1 / t) (R ^ 2 + R - 1) R _ pos (Nat.cast_nonneg H) rfl
  have hηP : 6 * (1 / (t : ℝ) * (1 + (R ^ 2 + R - 1) * R ^ 2)) < ε := by
    have h1 := (div_lt_iff₀ hε).mp ht2
    have e : 6 * (1 / (t : ℝ) * (1 + (R ^ 2 + R - 1) * R ^ 2)) =
        6 * (1 + (R ^ 2 + R - 1) * R ^ 2) / t := by ring
    rw [e, div_lt_iff₀ htpos]
    linarith [mul_comm (t : ℝ) ε]
  have players : 1 / (t : ℝ) * (1 + (R ^ 2 + R - 1) * R ^ 2) ≤ δ := by
    have h1 := (div_lt_iff₀ hδ).mp ht1
    have e : 1 / (t : ℝ) * (1 + (R ^ 2 + R - 1) * R ^ 2) =
        (1 + (R ^ 2 + R - 1) * R ^ 2) / t := by ring
    rw [e, div_le_iff₀ htpos]
    linarith [mul_comm (t : ℝ) δ]
  have r := rows R H (1 / t) ε _ (R ^ 2 + R - 1) (1 + (R ^ 2 + R - 1) * R ^ 2) hR2'
    (Nat.cast_nonneg H) hη (Nat.cast_nonneg _) rfl rfl xi.2 hRε' hηP
  exact ⟨xi.1, players, r.1, r.2.1, r.2.2⟩

end Cost


/-! ## The induction step of Proposition 7.1, assembled (lines 987-1063) -/

/-- The part of the second sum assigned to `β` (lines 1022-1025, 1044-1045): the sum of the
products over matchings `M k`, tuples `b` and gates `i` that have the key of the target `t`,
differ from it in every slot of the matching, and whose occurrence is assigned to `β` by
`asg`. For the shares `σ` of one argument position this is the entry of the list
`Γ_{β,ζ}`. -/
def Isolate.secondPart {α I B Lab Lab' ι Zi : Type} [Fintype α] [DecidableEq α] [Fintype I]
    [Fintype B] [DecidableEq Lab] [DecidableEq Lab'] [Fintype ι] [DecidableEq Zi]
    (ζ : I → α → Lab) (proj : Lab → B → Lab') (M : ι → Finset (Finset α))
    (asg : (k : ι) → I → I → Zi) (σ : I → Finset α → B → Bit) (t : I) (β : Zi) : Bit :=
  ∑ k, ∑ b : {A // A ∈ M k} → B,
    ∑ i ∈ (univ.filter (fun i => (∀ j ∈ univ \ (M k).biUnion id, ζ i j = ζ t j) ∧
        ∀ A : {A // A ∈ M k}, (∀ j ∈ A.1, proj (ζ t j) (b A) = proj (ζ i j) (b A)) ∧
          ¬ ∀ j ∈ A.1, ζ i j = ζ t j)).filter (fun i => asg k i t = β),
      ∏ A : {A // A ∈ M k}, σ i A.1 (b A)

/-- The second sum is the sum of its parts over `β ∈ 𝒵` (line 1051). -/
theorem Isolate.second_split {α I B Lab Lab' ι Zi : Type} [Fintype α] [DecidableEq α]
    [Fintype I] [Fintype B] [DecidableEq Lab] [DecidableEq Lab'] [Fintype ι] [Fintype Zi]
    [DecidableEq Zi] (ζ : I → α → Lab) (proj : Lab → B → Lab') (M : ι → Finset (Finset α))
    (asg : (k : ι) → I → I → Zi) (σ : I → Finset α → B → Bit) (t : I) :
    ∑ β, Isolate.secondPart ζ proj M asg σ t β = ∑ k, ∑ b : {A // A ∈ M k} → B,
      ∑ i ∈ univ.filter (fun i => (∀ j ∈ univ \ (M k).biUnion id, ζ i j = ζ t j) ∧
        ∀ A : {A // A ∈ M k}, (∀ j ∈ A.1, proj (ζ t j) (b A) = proj (ζ i j) (b A)) ∧
          ¬ ∀ j ∈ A.1, ζ i j = ζ t j),
        ∏ A : {A // A ∈ M k}, σ i A.1 (b A) := by
  unfold Isolate.secondPart
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  exact Finset.sum_fiberwise _ _ _

/-- **The induction step of Proposition 7.1, assembled** (lines 987-1063). This theorem puts
together "Isolating one gate", "The first sum is public after a short broadcast" and "Sharing
the gate outputs". Its hypotheses are the outcomes of the other steps:

* `ζ`: distinct labels of the gates `I` of the current level; `x i e` is argument `e` of gate
  `i`; `G`, `M` as in Lemma 6.1 (`Isolate.exists_G_expanded`).
* `share`: the outcome of the recursive calls ("Getting shares of the arguments"),
  `x_{ζ'}[e] = ∑_b σ_{S,b}(ζ', e)` for the slots `S`.
* `seenBy`: a single player sees each product given `Ψ` (`product_seen`).
* `asg`: the assignment of the occurrences of the second sum to the points `β ∈ 𝒵`
  (`assignBeta`).
* `h`, `split`, `see`: the outcome of Lemma 5.1 for the projected families ("The second sum
  is shared using projected labels"): the indicator of each value of the list `Γ_{β,ζ}` is a
  sum of functions `h_{β,l,y}`, and the player `named t c` sees `h_{β,θ(c)_β,y}` given `Ψ`.

Here `Ψ` is everything published so far (by the recursive calls and by Lemma 5.1).
Conclusion: after the keyed broadcast, of `m · N · |P|` further bits where `N` is the number
of triples (matching, tuple, key value), the output of every gate of the level, with an
arbitrary gate function `g`, is shared among the players. -/
theorem level_step {n m : ℕ} {P α I B Lab Lab' ι Key Zi U T : Type} [Fintype α]
    [DecidableEq α] [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq Lab] [DecidableEq Lab']
    [Fintype ι] [Fintype Key] [DecidableEq Key] [Fintype P] [DecidableEq P] [Fintype Zi]
    [DecidableEq Zi] [Fintype U] (view : P → Finset (Fin n)) {Ψ : List (Fn n)}
    (pub : Published view Ψ) (x : I → Fin m → Fn n) (ζ : I → α → Lab)
    (inj : Function.Injective ζ) (proj : Lab → B → Lab') (G : Matching.Vars α)
    (move : Matching.Moves univ G) (M : ι → Finset (Finset α))
    (hG : ∀ z u, G z u = ∑ k, Isolate.term (M k) z u)
    (σ : Fin m → I → Finset α → B → Fn n)
    (share : ∀ e i k, ∀ A ∈ M k, ∀ z, ∑ b, σ e i A b z = x i e z)
    (key : (k : ι) → ({A // A ∈ M k} → B) → I → Key)
    (hkey : ∀ k b i t, key k b i = key k b t ↔
      ((∀ j ∈ univ \ (M k).biUnion id, ζ i j = ζ t j) ∧
        ∀ A : {A // A ∈ M k}, ∀ j ∈ A.1, proj (ζ t j) (b A) = proj (ζ i j) (b A)))
    (seenBy : ∀ e k (b : {A // A ∈ M k} → B) i,
      ∃ p, Sees (view p) Ψ (fun z => ∏ A : {A // A ∈ M k}, σ e i A.1 (b A) z))
    (asg : (k : ι) → I → I → Zi) (θ : T → Zi → U) (onto : Function.Surjective θ)
    (named : I → T → P) (h : I → Zi → (Fin m → Bit) → U → Fn n)
    (split : ∀ t z β y, ∑ l, h t β y l z =
      if (fun e => Isolate.secondPart ζ proj M asg (fun i A b => σ e i A b z) t β) = y
      then 1 else 0)
    (see : ∀ t c β y, Sees (view (named t c)) Ψ (h t β y (θ c β))) :
    ∃ L : List (Fn n),
      L.length =
        Fintype.card (Fin m × ((k : ι) × ({A // A ∈ M k} → B) × Key)) * Fintype.card P ∧
      Published view (L ++ Ψ) ∧
      ∀ (t : I) (g : (Fin m → Bit) → Bit), Shared view (L ++ Ψ) (fun z => g fun e => x t e z) := by
  obtain ⟨L, len, pubL, firstPub⟩ :=
    first_sum_public view pub ζ proj σ G M hG key hkey seenBy
  refine ⟨L, len, pubL, fun t g => ?_⟩
  have sh := gate_shared view (L ++ Ψ) θ onto (named t) g
    (fun e z => ∑ i, G (Isolate.zS ζ proj (fun i A b => σ e i A b z) t i) (Isolate.ind ζ t i))
    (fun e => firstPub e t)
    (fun β e z => Isolate.secondPart ζ proj M asg (fun i A b => σ e i A b z) t β)
    (h t) (fun z β y => split t z β y)
    (fun c β y => (see t c β y).mono subset_rfl fun ψ hψ => List.mem_append_right _ hψ)
  have eq : (fun z => g fun e => x t e z) = fun z => g fun e =>
      (∑ i, G (Isolate.zS ζ proj (fun i A b => σ e i A b z) t i) (Isolate.ind ζ t i)) +
        ∑ β, Isolate.secondPart ζ proj M asg (fun i A b => σ e i A b z) t β := by
    funext z
    congr 1
    funext e
    rw [Isolate.second_split, ← Isolate.second_sum ζ proj (fun i A b => σ e i A b z)
      (fun i => x i e z) G M hG (fun i k A hA => share e i k A hA z) t]
    exact Isolate.isolate ζ proj (fun i A b => σ e i A b z) (fun i => x i e z) move inj t
  rw [eq]
  exact sh



/-! ## The second sum: reduction to Lemma 5.1 for one projected family (lines 1042-1048) -/

/-- The gates `i` whose product occurs in the entry of `Γ_{β,ζ}` for the target `t`, the
matching `M k` and the tuple `b`: this is the index set of `Isolate.secondPart`. -/
def Isolate.secondSet {α I B Lab Lab' ι Zi : Type} [Fintype α] [DecidableEq α] [Fintype I]
    [DecidableEq Lab] [DecidableEq Lab'] [DecidableEq Zi]
    (ζ : I → α → Lab) (proj : Lab → B → Lab') (M : ι → Finset (Finset α))
    (asg : (k : ι) → I → I → Zi) (k : ι) (b : {A // A ∈ M k} → B) (t : I) (β : Zi) : Finset I :=
  (univ.filter (fun i => (∀ j ∈ univ \ (M k).biUnion id, ζ i j = ζ t j) ∧
      ∀ A : {A // A ∈ M k}, (∀ j ∈ A.1, proj (ζ t j) (b A) = proj (ζ i j) (b A)) ∧
        ¬ ∀ j ∈ A.1, ζ i j = ζ t j)).filter (fun i => asg k i t = β)

/-- **"For each `β, s̄` apply Lemma 5.1 to the gates with that projection"** (lines
1042-1048). Assuming Lemma 5.1 (`SplitLemma`), for one point `β` and one projected label:

* the players of the lemma are the teams `V l` (in the paper `V_l(β, s̄)`, `l ∈ [u]`), with
  `u ≥ n^δ`;
* the atoms are the products `∏_{S ∈ M} σ_{S,b_S}(ζ', e)`; each product that occurs in a list
  is seen, given the transcript `Ψ` so far, by all teams outside a set `miss` of at most `Δ`
  teams (this is `projected_teams` and `team_sees_product`, with `Δ = R(d-1)`);
* the lists are `Γ_{β,ζ}`, one for each target `ζ` in the family `fam` (the gates with the
  given projection), at most `n^A` of them, of length `m ≤ n`.

Conclusion: at cost `m n^γ` the teams publish a list `Ψ'` after which, for every target of
the family and every `y ∈ {0,1}^m`, the indicator `[Γ_{β,ζ} = y]` is a sum of functions
`h_l ∈ 𝒟(V_l, Ψ' ++ Ψ)`. These are the `h_{β,l,y}` of line 1058, as required by
`level_step`. -/
theorem family_shared (split : SplitLemma) (A : ℕ) (δ γ : ℝ) (Δ : ℕ) (hδ : 0 < δ)
    (hγ : 0 < γ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (m : ℕ) (P α I B Lab Lab' ι Zi U : Type) [Fintype α]
      [DecidableEq α] [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq Lab]
      [DecidableEq Lab'] [Fintype ι] [DecidableEq Zi] [Fintype U]
      (view : P → Finset (Fin n)) (Ψ : List (Fn n)) (ζ : I → α → Lab) (proj : Lab → B → Lab')
      (M : ι → Finset (Finset α)) (asg : (k : ι) → I → I → Zi)
      (σ : Fin m → I → Finset α → B → Fn n) (β : Zi) (V : U → Finset P) (fam : Finset I)
      (miss : (k : ι) → ({A // A ∈ M k} → B) → I → Finset U),
      (n : ℝ) ^ δ ≤ Fintype.card U →
      (∀ k b i, (miss k b i).card ≤ Δ) →
      (∀ e k b i, (∃ t ∈ fam, i ∈ Isolate.secondSet ζ proj M asg k b t β) →
        ∀ l ∉ miss k b i, Sees (teamView view (V l)) Ψ
          (fun z => ∏ A : {A // A ∈ M k}, σ e i A.1 (b A) z)) →
      fam.card ≤ n ^ A → m ≤ n →
      ∃ Ψ' : List (Fn n), PublishedFrom (fun l => teamView view (V l)) Ψ (Ψ' ++ Ψ) ∧
        (Ψ'.length : ℝ) ≤ (m : ℝ) * (n : ℝ) ^ γ ∧
        ∀ t ∈ fam, ∀ y : Fin m → Bit, ∃ h : U → Fn n,
          (∀ l, Sees (teamView view (V l)) (Ψ' ++ Ψ) (h l)) ∧
          ∀ z, ∑ l, h l z =
            if (fun e => Isolate.secondPart ζ proj M asg (fun i A b => σ e i A b z) t β) = y
            then 1 else 0 := by
  obtain ⟨n₀, H⟩ := split A δ γ Δ hδ hγ
  refine ⟨n₀, fun n hn m P α I B Lab Lab' ι Zi U _ _ _ _ _ _ _ _ _ _ view Ψ ζ proj M asg σ β V
    fam miss hU hmiss hseen hfam hm => ?_⟩
  classical
  obtain ⟨Ψ', pub, len, sh⟩ := H n hn U (fun l => teamView view (V l)) Ψ
    (Fin m × ((k : ι) × ({A // A ∈ M k} → B) × I))
    (fun a z => if (∃ t ∈ fam, a.2.2.2 ∈ Isolate.secondSet ζ proj M asg a.2.1 a.2.2.1 t β)
      then ∏ A : {A // A ∈ M a.2.1}, σ a.1 a.2.2.2 A.1 (a.2.2.1 A) z else 0)
    (fun a => miss a.2.1 a.2.2.1 a.2.2.2) {t // t ∈ fam} m
    (fun t e => ((univ.filter fun a : (k : ι) × ({A // A ∈ M k} → B) × I =>
      a.2.2 ∈ Isolate.secondSet ζ proj M asg a.1 a.2.1 t.1 β).image (Prod.mk e), 0))
    hU (fun a => hmiss _ _ _)
    (fun a l hl => by
      by_cases occ : ∃ t ∈ fam, a.2.2.2 ∈ Isolate.secondSet ζ proj M asg a.2.1 a.2.2.1 t β
      · simp only [if_pos occ]
        exact hseen a.1 a.2.1 a.2.2.1 a.2.2.2 occ l hl
      · simp only [if_neg occ]
        exact Sees.const 0)
    (by rw [Fintype.card_coe]; exact hfam) hm
  refine ⟨Ψ', pub, len, fun t ht y => ?_⟩
  obtain ⟨part, hs, tot⟩ := sh ⟨t, ht⟩ (fun v => if v = y then 1 else 0)
  refine ⟨part, hs, fun z => ?_⟩
  rw [← tot z]
  have entry : ∀ e : Fin m,
      Isolate.secondPart ζ proj M asg (fun i A b => σ e i A b z) t β =
      0 + ∑ a ∈ (univ.filter fun a : (k : ι) × ({A // A ∈ M k} → B) × I =>
          a.2.2 ∈ Isolate.secondSet ζ proj M asg a.1 a.2.1 t β).image (Prod.mk e),
        (if (∃ t ∈ fam, a.2.2.2 ∈ Isolate.secondSet ζ proj M asg a.2.1 a.2.2.1 t β)
          then ∏ A : {A // A ∈ M a.2.1}, σ a.1 a.2.2.2 A.1 (a.2.2.1 A) z else 0) := by
    intro e
    rw [zero_add, Finset.sum_image (fun a _ a' _ h => (Prod.mk.inj h).2)]
    rw [Finset.sum_congr rfl (fun a ha => if_pos ⟨t, ht, (mem_filter.mp ha).2⟩)]
    rw [sum_filter, Fintype.sum_sigma]
    simp_rw [Fintype.sum_prod_type]
    unfold Isolate.secondPart
    refine sum_congr rfl fun k _ => sum_congr rfl fun b _ => ?_
    rw [← sum_filter]
    exact Finset.sum_congr (by ext i; simp [Isolate.secondSet]) (fun _ _ => rfl)
  simp_rw [entry]


/-! ## "A nonzero coefficient" (lines 1024-1025 and 1034-1036) -/

open Polynomial in
/-- The witness polynomial used in `projected_teams` (hypotheses `w`, `wne`, `wdeg`, `wit`)
exists for genuine polynomials. Let the slot difference at `Z = β` be a tuple `D` of
polynomials in `Y` whose coefficients are polynomials in `X` of degree at most `d - 1`. If the
tuple is nonzero, some coefficient `w` is a nonzero polynomial in `X` of degree at most
`d - 1`, and wherever `w(c) ≠ 0` the tuple does not vanish identically in `Y` at `X = c`.
So "at most `d - 1` values of `c`" are lost per slot (line 1034). The same statement with `Z`
in the role of `X` gives the coefficient used in `assignBeta` (line 1024). -/
theorem coefficient_witness {K ι : Type} [Field K] (D : ι → K[X][X]) (d : ℕ)
    (ne : ∃ i, D i ≠ 0) (deg : ∀ i j, ((D i).coeff j).natDegree ≤ d - 1) :
    ∃ w : K[X], w ≠ 0 ∧ w.natDegree ≤ d - 1 ∧
      ∀ c : K, w.eval c ≠ 0 → ∃ i, (D i).map (evalRingHom c) ≠ 0 := by
  obtain ⟨i, hi⟩ := ne
  obtain ⟨j, hj⟩ : ∃ j, (D i).coeff j ≠ 0 := by
    by_contra h
    exact hi (Polynomial.ext fun j => by
      have := not_exists.mp h j
      simpa using this)
  refine ⟨(D i).coeff j, hj, deg i j, fun c hc => ⟨i, fun h0 => hc ?_⟩⟩
  have := congrArg (fun p => p.coeff j) h0
  simpa [coeff_map] using this


/-! ## The projected teams: `u` and `θ` (lines 1027, 1046) -/

/-- **"Put `u = ⌊q^{1/J}⌋` and fix a surjection `θ : K → [u]^𝒵`"** (line 1027): such a
surjection exists as soon as `u ≥ 1` and `u^J ≤ q`, where `J = |𝒵|` and `q = |K|`. -/
theorem exists_theta {K Zi : Type} [Fintype K] [Fintype Zi] [DecidableEq Zi] (u : ℕ)
    (hu : 0 < u) (h : u ^ Fintype.card Zi ≤ Fintype.card K) :
    ∃ θ : K → Zi → Fin u, Function.Surjective θ := by
  have hc : Fintype.card (Zi → Fin u) ≤ Fintype.card K := by simpa using h
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hc
  have : Nonempty (Zi → Fin u) := ⟨fun _ => ⟨0, hu⟩⟩
  exact ⟨Function.invFun emb, Function.invFun_surjective emb.injective⟩

/-- **"Use `u ≥ n^{η/(2J)}` for large `n`"** (line 1046). With `η = 1/t` and
`q = 2^⌊η log n⌋`, the power of two `u₀ = 2^⌊(log n)/(tJ)⌋` satisfies `u₀^J ≤ q`, so
`u₀ ≤ ⌊q^{1/J}⌋ = u`, and `u₀ ≥ n^{η/(2J)}` (in the form `n ≤ u₀^{2tJ}`) once
`log n ≥ tJ`. -/
theorem Cost.u_bounds (n t J : ℕ) (ht : 0 < t) (hJ : 0 < J) (big : t * J ≤ Nat.log 2 n) :
    (2 ^ (Nat.log 2 n / (t * J))) ^ J ≤ 2 ^ (Nat.log 2 n / t) ∧
    n ≤ (2 ^ (Nat.log 2 n / (t * J))) ^ (2 * (t * J)) := by
  refine ⟨?_, Cost.teams_many n (t * J) (Nat.mul_pos ht hJ) big⟩
  rw [← pow_mul, ← Nat.div_div_eq_div_mul]
  exact Nat.pow_le_pow_right (by norm_num) (Nat.div_mul_le_self _ _)


/-- The number of quadruples (position, matching, tuple, key value) in `first_sum_public` and
`level_step`, when every matching has `R` slots: `|E| · (number of matchings) · |B|^R · |Key|`.
In the paper `|E| = m`, `|B| = q`, and `|Key| ≤ q^{(R-1)dR² + R²dR}`, which gives the second
row of the table (line 1074) times `m`. -/
theorem card_keys {α ι B Key E : Type} [DecidableEq α] [Fintype ι] [Fintype B] [Fintype Key]
    [Fintype E] (M : ι → Finset (Finset α)) (R : ℕ) (hM : ∀ k, (M k).card = R) :
    Fintype.card (E × ((k : ι) × ({A // A ∈ M k} → B) × Key)) =
      Fintype.card E * (Fintype.card ι * (Fintype.card B ^ R * Fintype.card Key)) := by
  simp [Fintype.card_sigma, hM]


/-! ## Costs add up over the calls (lines 1080-1082) -/

theorem PublishedFrom.trans {n : ℕ} {P : Type} {view : P → Finset (Fin n)}
    {Ψ₀ Ψ₁ Ψ₂ : List (Fn n)} (h₁ : PublishedFrom view Ψ₀ Ψ₁) (h₂ : PublishedFrom view Ψ₁ Ψ₂) :
    PublishedFrom view Ψ₀ Ψ₂ := by
  induction h₂ with
  | base => exact h₁
  | cons p _ see ih => exact .cons p ih see

/-- **Running the calls one after the other** (lines 1080-1082, "Their sum is at most ..."):
if each of the calls `j ∈ S` (recursive calls, projected families) can be run after any
transcript that extends `Ψ₀`, costs at most `c`, and achieves a goal `Good j` that is
preserved when more is published, then all of them can be run in sequence at cost at most
`|S| · c`. -/
theorem sequential {n : ℕ} {P J : Type} (view : P → Finset (Fin n)) (S : Finset J) (c : ℕ)
    (Good : J → List (Fn n) → Prop) (Ψ₀ : List (Fn n))
    (mono : ∀ j Ψ Ψ', Good j Ψ → Good j (Ψ' ++ Ψ))
    (step : ∀ j ∈ S, ∀ Ψ₁ : List (Fn n), ∃ Ψ' : List (Fn n),
      PublishedFrom view (Ψ₁ ++ Ψ₀) (Ψ' ++ (Ψ₁ ++ Ψ₀)) ∧ Ψ'.length ≤ c ∧
        Good j (Ψ' ++ (Ψ₁ ++ Ψ₀))) :
    ∃ Ψ' : List (Fn n), PublishedFrom view Ψ₀ (Ψ' ++ Ψ₀) ∧ Ψ'.length ≤ S.card * c ∧
      ∀ j ∈ S, Good j (Ψ' ++ Ψ₀) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨[], .base, by simp, fun j hj => by simp at hj⟩
  | insert j S hj ih =>
    obtain ⟨Ψ₁, pub₁, len₁, good₁⟩ := ih fun j' hj' => step j' (mem_insert_of_mem hj')
    obtain ⟨Ψ', pub', len', good'⟩ := step j (mem_insert_self j S) Ψ₁
    refine ⟨Ψ' ++ Ψ₁, ?_, ?_, fun j' hj' => ?_⟩
    · rw [List.append_assoc]
      exact pub₁.trans pub'
    · rw [List.length_append, card_insert_of_notMem hj, Nat.add_mul, one_mul]
      omega
    · rw [List.append_assoc]
      rcases mem_insert.mp hj' with rfl | h
      · exact good'
      · exact mono j' _ _ (good₁ j' h)


/-! ## The induction on levels (lines 941-945 and 1082-1086) -/

/-- Proposition 7.1 for one level `l` of trees with `H` levels (`l = 0` is the paper's level
`H`), for all parameters `δ, ε, Δ`. `PropLevel` is `LevelAt H l` for all `l`, with a threshold
that does not depend on `l`. -/
def LevelAt (H l : ℕ) : Prop :=
  ∀ (δ ε : ℝ) (Δ : ℕ), 0 < δ → 0 < ε → 1 ≤ Δ →
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (T : Tower n (2 ^ (Nat.log 2 n / 8)) H)
      (P : Type) [Fintype P] (view : P → Finset (Fin n)),
      (n : ℝ) ^ δ ≤ Fintype.card P →
      (∀ j : Fin n, (univ.filter fun p => j ∉ view p).card ≤ Δ) → l < H →
      ∃ Ψ : List (Fn n), Published view Ψ ∧
        (Ψ.length : ℝ) ≤ ((2 ^ (Nat.log 2 n / 8) : ℕ) : ℝ) * (n : ℝ) ^ ε ∧
        ∀ g : T.Gate l, Shared view Ψ (T.val l g)

/-- A list published from scratch can be published after any earlier transcript. -/
theorem Published.toFrom {n : ℕ} {P : Type} {view : P → Finset (Fin n)} {Ψ : List (Fn n)}
    (pub : Published view Ψ) (Ψ₀ : List (Fn n)) : PublishedFrom view Ψ₀ (Ψ ++ Ψ₀) := by
  induction pub with
  | nil => exact .base
  | cons p _ see ih =>
    exact .cons p ih (see.mono subset_rfl fun ψ hψ => List.mem_append_left _ hψ)

/-- **"Getting shares of the arguments": the recursive call** (lines 977-985). "Run the
induction at the next level with the teams as players." Given the proposition for level `l`,
any family of nonempty teams `team b`, `b ∈ B`, with at least `n^δ` teams and each variable
missed by at most `Δ` teams (for the teams `U_b(S, s)` this is `slotTeams_missed`, and
`Cost.teams_many_real`), and any earlier transcript `Ψ₀`: the original players can publish a
list `Ψ` of cost at most `m n^ε` after which every gate `g` of level `l` is a sum of shares
`σ_b ∈ 𝒟(team b, Ψ ++ Ψ₀)`. For `g` the `e`-th argument of a gate `ζ'` of the level above this
is `x_{ζ'}[e] = ∑_b σ_{S,b}(ζ', e)` (lines 980-985). -/
theorem recursive_call {H l : ℕ} (ih : LevelAt H l) (δ ε : ℝ) (Δ : ℕ) (hδ : 0 < δ)
    (hε : 0 < ε) (hΔ : 1 ≤ Δ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (T : Tower n (2 ^ (Nat.log 2 n / 8)) H) (P B : Type) [Fintype B]
      (view : P → Finset (Fin n)) (team : B → Finset P) (Ψ₀ : List (Fn n)),
      (∀ b, (team b).Nonempty) → (n : ℝ) ^ δ ≤ Fintype.card B →
      (∀ j : Fin n, (univ.filter fun b => j ∉ teamView view (team b)).card ≤ Δ) → l < H →
      ∃ Ψ : List (Fn n), PublishedFrom view Ψ₀ (Ψ ++ Ψ₀) ∧
        (Ψ.length : ℝ) ≤ ((2 ^ (Nat.log 2 n / 8) : ℕ) : ℝ) * (n : ℝ) ^ ε ∧
        ∀ g : T.Gate l, ∃ σ : B → Fn n,
          (∀ b, Sees (teamView view (team b)) (Ψ ++ Ψ₀) (σ b)) ∧ ∀ z, T.val l g z = ∑ b, σ b z := by
  obtain ⟨n₀, h⟩ := ih δ ε Δ hδ hε hΔ
  refine ⟨n₀, fun n hn T P B _ view team Ψ₀ ne big miss hl => ?_⟩
  obtain ⟨Ψ, pub, len, sh⟩ := h n hn T B (fun b => teamView view (team b)) big miss hl
  refine ⟨Ψ, (pub.toFrom Ψ₀).ofTeams view team ne, len, fun g => ?_⟩
  obtain ⟨σ, hσ, tot⟩ := sh g
  exact ⟨σ, fun b => (hσ b).mono subset_rfl fun ψ hψ => List.mem_append_left _ hψ, tot⟩

/-- The base of the induction, from Lemma 5.1. -/
theorem levelAt_zero (split : SplitLemma) (H : ℕ) : LevelAt H 0 :=
  fun δ ε Δ hδ hε _ => level_bottom split H δ ε Δ hδ hε

/-- "Taking the maximum over the `H` levels proves the stated uniformity" (lines 1085-1086). -/
theorem propLevel_of_levels (h : ∀ H l, LevelAt H l) : PropLevel := by
  intro H δ ε Δ hδ hε hΔ
  choose n₀ hn₀ using fun l => h H l δ ε Δ hδ hε hΔ
  refine ⟨(Finset.range H).sup n₀, fun n hn T P _ view big miss l hl => ?_⟩
  exact hn₀ l n (le_trans (Finset.le_sup (mem_range.mpr hl)) hn) T P view big miss hl

/-- **The inductive step of Proposition 7.1 as a named statement** (lines 942-1086): if all
gates of a level can be shared, for all parameters, then so can all gates of the level above.
It is *not* proved in this file. Its ingredients are proved: `Isolate.isolate_expanded`,
`product_seen`, `first_sum_public`, `projected_teams`, `family_shared`, `level_step`,
`sequential` and the arithmetic in `Cost`. What is missing is the construction of the labels
(a field with `q` elements, polynomials of bounded degrees, the indexing of the players by
`(c, f)`) and the bookkeeping that combines the calls. -/
def LevelStep : Prop := ∀ H l, LevelAt H l → LevelAt H (l + 1)

/-- Proposition 7.1 by induction on the levels, from Lemma 5.1 and the inductive step. -/
theorem propLevel_of_step (split : SplitLemma) (step : LevelStep) : PropLevel :=
  propLevel_of_levels fun H l => by
    induction l with
    | zero => exact levelAt_zero split H
    | succ l ih => exact step H l ih

/-- **Lemma 2.1 from Lemma 5.1 and the inductive step of Proposition 7.1.** Both hypotheses
are named statements of the paper that are not proved in this file. -/
theorem lemmaA_of_step (split : SplitLemma) (step : LevelStep) : LemmaA :=
  lemmaA_of_propLevel (propLevel_of_step split step)


/-! ## The model of `𝒟(p, Ψ)` -/

/-- `Sees V Ψ g` says exactly that `g(z) = F(Ψ(z))(z)` for functions `F y` of the variables in
`V` alone. So `g = ∑_y [Ψ = y] · F_y` is a sum of products of a function of `Ψ` and a function
seen by the player, which is the paper's `𝒟(p, Ψ) = 𝒟(p)𝒟(Ψ)` (line 756). -/
theorem sees_iff {n : ℕ} (V : Finset (Fin n)) (Ψ : List (Fn n)) (g : Fn n) :
    Sees V Ψ g ↔ ∃ F : List Bit → Fn n, (∀ y, Sees V [] (F y)) ∧
      ∀ z, g z = F (Ψ.map fun ψ => ψ z) z := by
  constructor
  · intro h
    classical
    refine ⟨fun y z => if ex : ∃ w, (∀ j ∈ V, w j = z j) ∧ (Ψ.map fun ψ => ψ w) = y
      then g ex.choose else 0, fun y z z' hV _ => ?_, fun z => ?_⟩
    · by_cases ex : ∃ w, (∀ j ∈ V, w j = z j) ∧ (Ψ.map fun ψ => ψ w) = y
      · have ex' : ∃ w, (∀ j ∈ V, w j = z' j) ∧ (Ψ.map fun ψ => ψ w) = y := by
          obtain ⟨w, hw, hy⟩ := ex
          exact ⟨w, fun j hj => (hw j hj).trans (hV j hj), hy⟩
        simp only [dif_pos ex, dif_pos ex']
        apply h
        · intro j hj
          exact (ex.choose_spec.1 j hj).trans ((hV j hj).trans (ex'.choose_spec.1 j hj).symm)
        · exact List.map_inj_left.mp (ex.choose_spec.2.trans ex'.choose_spec.2.symm)
      · have ex' : ¬ ∃ w, (∀ j ∈ V, w j = z' j) ∧ (Ψ.map fun ψ => ψ w) = y := by
          rintro ⟨w, hw, hy⟩
          exact ex ⟨w, fun j hj => (hw j hj).trans (hV j hj).symm, hy⟩
        simp only [dif_neg ex, dif_neg ex']
    · have ex : ∃ w, (∀ j ∈ V, w j = z j) ∧
          (Ψ.map fun ψ => ψ w) = Ψ.map fun ψ => ψ z := ⟨z, fun _ _ => rfl, rfl⟩
      simp only [dif_pos ex]
      symm
      apply h
      · exact ex.choose_spec.1
      · exact List.map_inj_left.mp ex.choose_spec.2
  · rintro ⟨F, hF, hg⟩ z z' hV hΨ
    have e : (Ψ.map fun ψ => ψ z) = Ψ.map fun ψ => ψ z' := List.map_inj_left.mpr hΨ
    rw [hg z, hg z', e]
    exact hF _ z z' hV (fun _ h => by simp at h)

/-! ## A sanity check of the model -/

/-- With at least two players every function has cost at most `n + k`: every coordinate is
seen by some player, who announces it. So `LemmaA`, which asks for cost `⌊√n⌋`, is neither
vacuous nor trivial in this model. -/
theorem trivial_cost {n k : ℕ} (I : Blocks n k) (hk : 2 ≤ k) (f : Cube n → Bool) :
    HasCost I f (n + k) := by
  have inj : ∀ a b : Bool, bit a = bit b → a = b := by decide
  have seen : ∀ j : Fin n, ∃ p, Sees (I.view p) [] (fun z => bit (z j)) := by
    intro j
    have h := I.missed_le_one j
    by_cases h0 : j ∈ I.view ⟨0, by omega⟩
    · exact ⟨⟨0, by omega⟩, fun z z' hz _ => by
        show bit (z j) = bit (z' j)
        rw [hz j h0]⟩
    · have h1 : j ∈ I.view ⟨1, by omega⟩ := by
        by_contra h1
        have e := Finset.card_le_one.mp h ⟨0, by omega⟩ (by simp [h0]) ⟨1, by omega⟩
          (by simp [h1])
        simp [Fin.ext_iff] at e
      exact ⟨⟨1, by omega⟩, fun z z' hz _ => by
        show bit (z j) = bit (z' j)
        rw [hz j h1]⟩
  have pub : Published I.view (List.ofFn fun j : Fin n => (fun z => bit (z j) : Fn n)) := by
    simpa using Published.nil.append (List.ofFn fun j : Fin n => (fun z => bit (z j) : Fn n))
      fun φ hφ => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hφ
        exact seen j
  have sh : Shared I.view (List.ofFn fun j : Fin n => (fun z => bit (z j) : Fn n))
      (fun z => bit (f z)) := by
    refine ⟨fun p z => if p = ⟨0, by omega⟩ then bit (f z) else 0, fun p z z' _ hΨ => ?_,
      fun z => ?_⟩
    · have e : z = z' := funext fun j =>
        inj _ _ (hΨ (fun z => bit (z j)) (List.mem_ofFn.mpr ⟨j, rfl⟩))
      rw [e]
    · simp
  have cost := protocol_of_shared I f pub sh
  rwa [List.length_ofFn] at cost

end Level
end NC1

#print axioms NC1.Level.lemmaA_of_propLevel
#print axioms NC1.Level.protocol_of_shared
#print axioms NC1.Level.level_bottom
#print axioms NC1.Level.level_step
#print axioms NC1.Level.Isolate.isolate_expanded
#print axioms NC1.Level.Isolate.exists_G_expanded
#print axioms NC1.Level.first_sum_public
#print axioms NC1.Level.product_seen
#print axioms NC1.Level.projected_teams
#print axioms NC1.Level.slotTeams_missed
#print axioms NC1.Level.gate_shared
#print axioms NC1.Level.Cost.parameters
#print axioms NC1.Level.Cost.cost_sum
#print axioms NC1.Level.Cost.labels_enough
#print axioms NC1.Level.Cost.final_cost
#print axioms NC1.Level.trivial_cost
#print axioms NC1.Level.family_shared
#print axioms NC1.Level.lemmaA_of_step
