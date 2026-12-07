/-
The abstract system and all definitions of the oracle construction
(`adaptive-oracle-draft-v2.md`, sections 1-7).  This file contains definitions only.

Differences from the draft, all harmless for the argument and convenient for Lean:
* every pair (machine, input) is a row; a survivor's rows are obligated beyond its threshold;
* rows of the same length are processed simultaneously by a pass, not one after another;
* `Force` is specified by its result (a small set `Z` on which the value is determined)
  instead of by its rounds;
* Lemma A is stated for obligated rows only;
* the bound `Cb` is a closed formula.
-/
import BPP.LemmaA
import BPP.Force
import BPP.Params

open Finset Classical

namespace BPP

/-- The abstract system: entries, rows, and the computation attached to each row. -/
structure Sys where
  /-- oracle entries -/
  E : Type
  /-- rows: pairs (machine, input) -/
  Row : Type
  [decE : DecidableEq E]
  [decRow : DecidableEq Row]
  /-- the row of an entry -/
  rowOf : E → Row
  /-- machine index of a row -/
  idx : Row → ℕ
  /-- length of a row (length of the input) -/
  len : Row → ℕ
  /-- the entries of a row -/
  ent : Row → Finset E
  mem_ent : ∀ w R, w ∈ ent R ↔ rowOf w = R
  card_ent : ∀ R, (ent R).card = 8 ^ len R
  /-- the rows of a given index and length -/
  rows : ℕ → ℕ → Finset Row
  mem_rows : ∀ R i ℓ, R ∈ rows i ℓ ↔ idx R = i ∧ len R = ℓ
  card_rows : ∀ i ℓ, (rows i ℓ).card ≤ 2 ^ ℓ
  /-- paths of the computation of a row -/
  P : Row → Type
  [finP : ∀ R, Fintype (P R)]
  [decP : ∀ R, DecidableEq (P R)]
  /-- the run along a path -/
  tree : ∀ R, P R → DTree E
  depth_le : ∀ R p, (tree R p).depth ≤ len R ^ 2
  qlen : ∀ R p (c : Col E), ∀ w ∈ (tree R p).queries c, len (rowOf w) ≤ len R ^ 2

attribute [instance] Sys.decE Sys.decRow Sys.finP Sys.decP

namespace Sys

variable (S : Sys)

/-- The value bit of a row under a colouring (meaningful when the row has a value). -/
noncomputable def valB (R : S.Row) (d : Col S.E) : Bool := decide (Accepts (S.tree R) d)

/-- The wrong entries of a row. -/
noncomputable def wrongSet (d : Col S.E) (R : S.Row) : Finset S.E :=
  (S.ent R).filter fun w => d w ≠ S.valB R d

/-- `w` is long for `R`: its row has at least half the length of `R`. -/
def long (w : S.E) (R : S.Row) : Prop := S.len R ≤ 2 * S.len (S.rowOf w)

end Sys

/-- Stage data: the frozen part, the prefix length, and the survivors. -/
structure Data (S : Sys) where
  /-- frozen entries -/
  dom : Set S.E
  /-- their bits (only the values on `dom` matter) -/
  pi : Col S.E
  /-- every entry of length `≤ m` is frozen -/
  m : ℕ
  /-- number of survivors; positions are `1, …, r` -/
  r : ℕ
  /-- machine index of the survivor at a position -/
  sidx : ℕ → ℕ
  /-- threshold of the survivor at a position -/
  thr : ℕ → ℕ

namespace Data

variable {S : Sys} (D : Data S)

/-- Robustness bound of the survivor at position `i`. -/
noncomputable def rho (i : ℕ) : ℚ := eta (D.sidx i)

/-- The smallest robustness bound among the survivors (1 if there are none). -/
noncomputable def rhoMin : ℚ := if D.r = 0 then 1 else D.rho D.r

/-- Position of a row: the `i ∈ [1, r]` with `sidx i = idx R` and `thr i < len R`; 0 if the row
is not obligated. -/
noncomputable def pos (R : S.Row) : ℕ :=
  if h : ∃ i, 1 ≤ i ∧ i ≤ D.r ∧ D.sidx i = S.idx R ∧ D.thr i < S.len R then Nat.find h else 0

/-- Rows processed by a pass at level `t`: active (beyond the prefix) and of position in `[1, t]`. -/
def proc (t : ℕ) (R : S.Row) : Prop := D.m < S.len R ∧ 1 ≤ D.pos R ∧ D.pos R ≤ t

/-- Members: colourings extending the frozen part in which every obligated row of position
`≤ t` has a value and every active one has at most a `β` fraction of wrong entries. -/
def Mem (t : ℕ) (β : ℚ) : Set (Col S.E) :=
  {d | (∀ w ∈ D.dom, d w = D.pi w) ∧
    ∀ R, 1 ≤ D.pos R → D.pos R ≤ t →
      Valued (S.tree R) d ∧
      (D.m < S.len R → ((S.wrongSet d R).card : ℚ) ≤ β * 8 ^ S.len R)}

/-- Closure at level `t` of a row.  The heavy set of the row is computed from the sets
`V` (queries plus closures at level `pos R - 1` of the queried active rows of lower position);
the closure adds the closures of the rows of the short heavy entries. -/
noncomputable def clo (d : Col S.E) : ℕ → S.Row → Finset S.E
  | t, R =>
    if h : 1 ≤ D.pos R ∧ D.pos R ≤ t then
      let H : Finset S.E := heavySet (fun p : S.P R =>
        (S.tree R p).queries d ∪ ((S.tree R p).queries d).biUnion fun w =>
          if h' : D.m < S.len (S.rowOf w) ∧ 1 ≤ D.pos (S.rowOf w) ∧
              D.pos (S.rowOf w) < D.pos R
          then clo d (D.pos R - 1) (S.rowOf w) else ∅) (vb (D.pos R) (S.len R))
      H ∪ H.biUnion fun w =>
        if h'' : 2 * S.len (S.rowOf w) < S.len R ∧ D.m < S.len (S.rowOf w) ∧
            1 ≤ D.pos (S.rowOf w) ∧ D.pos (S.rowOf w) ≤ t
        then clo d t (S.rowOf w) else ∅
    else ∅
termination_by t R => (t, S.len R)
decreasing_by
  all_goals simp_wf
  · apply Prod.Lex.left; omega
  · apply Prod.Lex.right; omega

/-- The set attached to a path of a row: its queries, and the closures at level `pos R - 1` of
the queried active rows of lower position. -/
noncomputable def V (d : Col S.E) (R : S.Row) (p : S.P R) : Finset S.E :=
  (S.tree R p).queries d ∪ ((S.tree R p).queries d).biUnion fun w =>
    if D.m < S.len (S.rowOf w) ∧ 1 ≤ D.pos (S.rowOf w) ∧ D.pos (S.rowOf w) < D.pos R
    then D.clo d (D.pos R - 1) (S.rowOf w) else ∅

/-- The heavy set of a row (at its own position). -/
noncomputable def Hf (d : Col S.E) (R : S.Row) : Finset S.E :=
  heavy (fun d' p => D.V d' R p) (vb (D.pos R) (S.len R)) d

/-- Long-claimed entries at level `t`: long entries of heavy sets of processed rows. -/
def LC (t : ℕ) (d : Col S.E) : Set S.E :=
  {w | ∃ R, D.proc t R ∧ w ∈ D.Hf d R ∧ S.long w R}

/-! ### Force -/

/-- The class over which Force quantifies for a row of position `i`: lower members agreeing
with the state `a` on `Z`. -/
def G (i : ℕ) (a : Col S.E) (Z : Finset S.E) : Set (Col S.E) :=
  {g | g ∈ D.Mem (i - 1) (D.rho i / 8) ∧ ∀ w ∈ Z, g w = a w}

/-- What Force must return: a small set on which the value of the row is determined. -/
def ForceSpec (R : S.Row) (a : Col S.E) (Z : Finset S.E) : Prop :=
  Z.card ≤ 2 * (hb (D.pos R) (S.len R)) ^ 2 ∧
  ∀ g ∈ D.G (D.pos R) a Z, ∀ g' ∈ D.G (D.pos R) a Z, S.valB R g = S.valB R g'

/-- The certificate set returned by Force. -/
noncomputable def forceZ (R : S.Row) (a : Col S.E) : Finset S.E :=
  if h : ∃ Z, D.ForceSpec R a Z then Classical.choose h else ∅

/-- The value returned by Force (`false` if the class is empty, which does not happen). -/
noncomputable def forceB (R : S.Row) (a : Col S.E) : Bool :=
  if h : ∃ g, g ∈ D.G (D.pos R) a (D.forceZ R a) then S.valB R (Classical.choose h) else false

end Data

/-! ### The generic pass process -/

/-- State of a pass: the current colouring and the frozen set. -/
structure PState (S : Sys) where
  col : Col S.E
  fr : Set S.E

/-- A rule tells a pass, for each processed row and state, the value, the certificate set whose
long entries are to be frozen, and whether the row is rewritten. -/
structure Rule (S : Sys) where
  proc : S.Row → Prop
  b : PState S → S.Row → Bool
  Z : PState S → S.Row → Finset S.E
  rw : PState S → S.Row → Prop

/-- One step: all processed rows of length `ℓ` at once.  First the long entries of their
certificate sets are frozen, then the rows to be rewritten are rewritten outside the frozen set. -/
noncomputable def stepP {S : Sys} (ρ : Rule S) (ℓ : ℕ) (σ : PState S) : PState S where
  fr := σ.fr ∪ {w | ∃ R, ρ.proc R ∧ S.len R = ℓ ∧ w ∈ ρ.Z σ R ∧ S.long w R}
  col := fun w =>
    if ρ.proc (S.rowOf w) ∧ S.len (S.rowOf w) = ℓ ∧ ρ.rw σ (S.rowOf w) ∧
        w ∉ σ.fr ∪ {w | ∃ R, ρ.proc R ∧ S.len R = ℓ ∧ w ∈ ρ.Z σ R ∧ S.long w R}
    then ρ.b σ (S.rowOf w) else σ.col w

/-- State before processing length `n`. -/
noncomputable def stateP {S : Sys} (ρ : Rule S) (σ₀ : PState S) : ℕ → PState S
  | 0 => σ₀
  | n+1 => stepP ρ n (stateP ρ σ₀ n)

/-- Output of a pass: each entry is read after its row has been processed. -/
noncomputable def outP {S : Sys} (ρ : Rule S) (σ₀ : PState S) : Col S.E :=
  fun w => (stateP ρ σ₀ (S.len (S.rowOf w) + 1)).col w

namespace Data

variable {S : Sys} (D : Data S)

/-- The rule of the hybrid pass (section 5.1): cases 1, 2, 3; rewrite only if the value differs
from that under `d`. -/
noncomputable def hybRule (t : ℕ) (d c : Col S.E) (F : Set S.E) : Rule S where
  proc := D.proc t
  b := fun σ R =>
    if (↑(D.Hf c R) : Set S.E) ⊆ F then S.valB R c
    else if ∀ w ∈ D.Hf d R, σ.col w = d w then S.valB R d
    else D.forceB R σ.col
  Z := fun σ R =>
    if (↑(D.Hf c R) : Set S.E) ⊆ F ∨ ∀ w ∈ D.Hf d R, σ.col w = d w then ∅
    else D.forceZ R σ.col
  rw := fun σ R =>
    (if (↑(D.Hf c R) : Set S.E) ⊆ F then S.valB R c
     else if ∀ w ∈ D.Hf d R, σ.col w = d w then S.valB R d
     else D.forceB R σ.col) ≠ S.valB R d

/-- Initial state of the hybrid pass: `d` overwritten by `c` on `F`; `F` and the long-claimed
entries of `d` are frozen. -/
noncomputable def hybInit (t : ℕ) (d c : Col S.E) (F : Set S.E) : PState S where
  col := fun w => if w ∈ F then c w else d w
  fr := F ∪ D.LC t d

/-- The hybrid pass. -/
noncomputable def pass (t : ℕ) (d c : Col S.E) (F : Set S.E) : Col S.E :=
  outP (D.hybRule t d c F) (D.hybInit t d c F)

/-- The rule of the normalization pass (section 6): always Force, always rewrite. -/
noncomputable def normRule (t : ℕ) : Rule S where
  proc := D.proc t
  b := fun σ R => D.forceB R σ.col
  Z := fun σ R => D.forceZ R σ.col
  rw := fun _ _ => True

/-- The normalization pass, from an arbitrary colouring. -/
noncomputable def norm (t : ℕ) (d : Col S.E) : Col S.E :=
  outP (D.normRule t) ⟨d, D.dom⟩

/-! ### Standing assumptions -/

/-- Well-formedness of the stage data. -/
structure WF : Prop where
  sidx_lt : ∀ i j, 1 ≤ i → i < j → j ≤ D.r → D.sidx i < D.sidx j
  thr_le : ∀ i, 1 ≤ i → i ≤ D.r → D.thr i ≤ D.m
  r_le : D.r ≤ D.m
  hsq : ∀ i, 1 ≤ i → i ≤ D.r → ∀ L, D.thr i < L → (hb i L) ^ 2 ≤ 2 ^ (L / 16)
  pre : ∀ w, S.len (S.rowOf w) ≤ D.m → w ∈ D.dom

/-- The standing assumptions (S1)-(S4) of section 3. -/
structure Std : Prop extends D.WF where
  /-- (S1) robustness -/
  S1 : ∀ R, 1 ≤ D.pos R →
    ∀ d ∈ D.Mem (D.pos R - 1) (D.rho (D.pos R) / 2), Valued (S.tree R) d
  /-- (S2) numerical condition -/
  S2 : ∀ ℓ, D.m < ℓ → 64 * (Cb ℓ : ℚ) ≤ D.rhoMin * 8 ^ ℓ
  /-- (S3) frozen entries beyond the prefix come from heavy sets of rows inside the prefix -/
  S3 : ∃ Zs : S.Row → Finset S.E,
    (∀ R, (Zs R).card ≤ hb (D.pos R) (S.len R)) ∧
    ∀ w ∈ D.dom, D.m < S.len (S.rowOf w) → ∃ R, 1 ≤ D.pos R ∧ S.len R ≤ D.m ∧ w ∈ Zs R
  /-- (S4) obligated rows inside the prefix have one value under all members, and at most a
  quarter of their frozen bits differ from it -/
  S4 : ∀ R, 1 ≤ D.pos R → S.len R ≤ D.m →
    ∃ b : Bool, (∀ d ∈ D.Mem (D.pos R - 1) (D.rho (D.pos R) / 3), S.valB R d = b) ∧
      4 * ((S.ent R).filter fun w => D.pi w ≠ b).card ≤ 8 ^ S.len R

/-! ### The statements proved level by level -/

/-- Lemma A at position `i`. -/
def LemA (i : ℕ) : Prop :=
  ∀ R, D.pos R = i →
    ∀ c ∈ D.Mem (i - 1) (D.rho i / 8), ∀ d ∈ D.Mem (i - 1) (D.rho i / 3),
      (∀ w ∈ D.Hf c R, d w = c w) → S.valB R d = S.valB R c

/-- The conflict lemma at position `i`. -/
def Conf (i : ℕ) : Prop :=
  ∀ R, D.pos R = i →
    ∀ g ∈ D.Mem (i - 1) (D.rho i / 8), ∀ h ∈ D.Mem (i - 1) (D.rho i / 8),
      S.valB R g ≠ S.valB R h → ∃ w, w ∈ D.Hf g R ∧ w ∈ D.Hf h R ∧ g w ≠ h w

/-- Requirements of the hybrid pass at level `t` with parameter `β`. -/
structure PassReq (t : ℕ) (β : ℚ) (d c : Col S.E) (F : Set S.E) : Prop where
  hβ : ∀ i, 1 ≤ i → i ≤ t → β ≤ D.rho i / 9
  hC : ∀ ℓ, D.m < ℓ → 16 * (Cb ℓ : ℚ) ≤ β * 8 ^ ℓ
  hd : d ∈ D.Mem t (β / 2)
  hc : c ∈ D.Mem t (β / 2)
  hF : D.dom ⊆ F
  hcl : ∀ w ∈ F, w ∉ D.dom → D.proc t (S.rowOf w) → w ∉ D.LC t c →
    (↑(D.clo c t (S.rowOf w)) : Set S.E) ⊆ F

/-- Lemma P at level `t`: properties (P1)-(P3) of the output of every admissible hybrid pass. -/
def PassOK (t : ℕ) : Prop :=
  ∀ (β : ℚ) (d c : Col S.E) (F : Set S.E), D.PassReq t β d c F →
    -- (P1)
    D.pass t d c F ∈ D.Mem t (9 * β / 8) ∧
    (∀ R, D.proc t R → S.valB R (D.pass t d c F) = S.valB R d →
      ∀ w ∈ S.ent R, D.pass t d c F w ≠ S.valB R (D.pass t d c F) →
        d w ≠ S.valB R d ∨ c w ≠ S.valB R c ∨ w ∈ D.LC t c ∨ w ∈ D.dom) ∧
    (∀ R, D.proc t R → S.valB R (D.pass t d c F) ≠ S.valB R d →
      ∃ Λ : Finset S.E, Λ.card ≤ 2 * Cb (S.len R) ∧
        ∀ w ∈ S.ent R, D.pass t d c F w ≠ S.valB R (D.pass t d c F) →
          c w ≠ S.valB R c ∨ w ∈ D.LC t c ∨ w ∈ D.dom ∨ w ∈ Λ) ∧
    -- (P2)
    (∀ w ∈ F, D.pass t d c F w = c w) ∧
    -- (P3)
    (∀ w, D.pass t d c F w ≠ d w →
      (w ∈ F ∧ d w ≠ c w) ∨
      (D.proc t (S.rowOf w) ∧ w ∉ D.LC t d ∧
        ∃ w' ∈ D.clo d t (S.rowOf w), w' ∈ F ∧ d w' ≠ c w'))

end Data

end BPP
