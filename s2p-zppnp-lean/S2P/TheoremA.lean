/-
Theorem A of `s2p-zppnp-round4.md`: the query lower bound for symmetric alternation.

STATUS: compiles with Lean 4.36.0 and Mathlib v4.36.0, no errors, no linter warnings, no `sorry`.
`#print axioms S2P.no_S2_protocol` (see `Axioms.lean`) reports only `propext`,
`Classical.choice` and `Quot.sound`.

Build: `lake exe cache get && lake build`, then `lake env lean Axioms.lean`.

Contents
* `DTree`                  decision trees (`eval`, `path`, `depth`)
* `card_caught_le`         the counting form of the incompressibility argument (Lemma 3)
* `exists_cover`           pigeonhole over (q+1)-tuples and the greedy cover (Lemma 2)
* `no_S2_protocol`         Theorem A

Differences from the prose proof, none of which change the argument:
* Lemma 1 is used through its conclusion. "Evades" asks that the erased input and the
  base get the same value from the relevant trees, not that the probed rows avoid S.
* Certificates are arbitrary finite types `Y`, `Z` of size at most `2 ^ q`.
* The hypothesis is multiplicative, so no logarithm appears:
  `2 ^ (q (q+1) + 1) * ((q+1) k) ^ (w+1) < M' ^ (w+1)` with `w = M - m`.
* `Y(x)`, `Z(x)` are any valid certificate (chosen classically), not the least one.
-/
import Mathlib

open Finset
open scoped Classical

noncomputable section

namespace S2P

/-! ## Decision trees -/

/-- A Boolean decision tree over variables indexed by `ι`. -/
inductive DTree (ι : Type*) where
  | leaf : Bool → DTree ι
  | node : ι → DTree ι → DTree ι → DTree ι

namespace DTree

variable {ι : Type*}

/-- Value of the tree on input `x`. -/
def eval : DTree ι → (ι → Bool) → Bool
  | leaf b, _ => b
  | node i t₀ t₁, x => if x i then t₁.eval x else t₀.eval x

/-- The variables probed on input `x`, in order. -/
def path : DTree ι → (ι → Bool) → List ι
  | leaf _, _ => []
  | node i t₀ t₁, x => i :: (if x i then t₁.path x else t₀.path x)

def depth : DTree ι → ℕ
  | leaf _ => 0
  | node _ t₀ t₁ => max t₀.depth t₁.depth + 1

theorem length_path_le (t : DTree ι) (x : ι → Bool) : (t.path x).length ≤ t.depth := by
  induction t with
  | leaf c => simp [path, depth]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [path, depth, List.length_cons]
    split_ifs
    · exact Nat.succ_le_succ (le_trans ih₁ (le_max_right _ _))
    · exact Nat.succ_le_succ (le_trans ih₀ (le_max_left _ _))

/-- If `b` agrees with `x` on every variable probed on input `x`, the tree gives the same
value on both. This is Lemma 1, and also the "first differing probe" step of Lemma 3. -/
theorem eval_eq_of_agree (t : DTree ι) (x b : ι → Bool) :
    (∀ p ∈ t.path x, x p = b p) → t.eval b = t.eval x := by
  induction t with
  | leaf c => intro _; rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    intro h
    have hi : x i = b i := h i (by simp [path])
    cases hxi : x i with
    | false =>
      have hb : b i = false := by rw [← hi]; exact hxi
      have h' : ∀ p ∈ t₀.path x, x p = b p := fun p hp => h p (by simp [path, hxi, hp])
      simp [eval, hxi, hb, ih₀ h']
    | true =>
      have hb : b i = true := by rw [← hi]; exact hxi
      have h' : ∀ p ∈ t₁.path x, x p = b p := fun p hp => h p (by simp [path, hxi, hp])
      simp [eval, hxi, hb, ih₁ h']

end DTree

/-! ## Counting (Lemma 3, abstract form)

`cand D u` is the decoder's list of candidate (row, column) pairs when it knows `u` on
`D`. If every `D` of size at most `w` has a correct candidate, then `u` is determined by
`w + 1` hints and its values on the other rows. -/

section Counting

variable {R C : Type*} [Fintype R] [Fintype C]

theorem card_agree_le (D : Finset R) (v : R → C) :
    (univ.filter fun u : R → C => ∀ r ∈ D, u r = v r).card
      ≤ Fintype.card C ^ (Fintype.card R - D.card) := by
  have hcard : Fintype.card ({r // r ∉ D} → C)
      = Fintype.card C ^ (Fintype.card R - D.card) := by
    rw [Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_coe]
  rw [← hcard, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun u r => u r.1) (by intro u _; simp) ?_
  intro u hu u' hu' h
  have hu : ∀ r ∈ D, u r = v r := by simpa using hu
  have hu' : ∀ r ∈ D, u' r = v r := by simpa using hu'
  funext r
  by_cases hr : r ∈ D
  · rw [hu r hr, hu' r hr]
  · exact congrFun h ⟨r, hr⟩

/-- `u` is caught `j` times in a row, starting from the known set `D`. -/
def Caught (cand : Finset R → (R → C) → Finset (R × C)) (u : R → C) : ℕ → Finset R → Prop
  | 0, _ => True
  | j + 1, D => ∃ p ∈ cand D u, u p.1 = p.2 ∧ Caught cand u j (insert p.1 D)

omit [Fintype R] [Fintype C] in
theorem caught_zero {cand : Finset R → (R → C) → Finset (R × C)} {u : R → C}
    {D : Finset R} : Caught cand u 0 D ↔ True := Iff.rfl

omit [Fintype R] [Fintype C] in
theorem caught_succ {cand : Finset R → (R → C) → Finset (R × C)} {u : R → C}
    {D : Finset R} {j : ℕ} :
    Caught cand u (j + 1) D ↔
      ∃ p ∈ cand D u, u p.1 = p.2 ∧ Caught cand u j (insert p.1 D) := Iff.rfl

/-- Functions that agree with `v` on `D` and are caught `j` times from `D`. -/
def AgreeCaught (cand : Finset R → (R → C) → Finset (R × C)) (D : Finset R) (v : R → C)
    (j : ℕ) : Finset (R → C) :=
  univ.filter fun u => (∀ r ∈ D, u r = v r) ∧ Caught cand u j D

theorem mem_agreeCaught {cand : Finset R → (R → C) → Finset (R × C)} {D : Finset R}
    {v : R → C} {j : ℕ} {u : R → C} :
    u ∈ AgreeCaught cand D v j ↔ (∀ r ∈ D, u r = v r) ∧ Caught cand u j D := by
  unfold AgreeCaught
  rw [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

theorem card_agreeCaught_le (cand : Finset R → (R → C) → Finset (R × C)) (H : ℕ)
    (hloc : ∀ D u u', (∀ r ∈ D, u r = u' r) → cand D u = cand D u')
    (hnew : ∀ D u, ∀ p ∈ cand D u, p.1 ∉ D)
    (hH : ∀ D u, (cand D u).card ≤ H) :
    ∀ (j : ℕ) (D : Finset R) (v : R → C), D.card + j ≤ Fintype.card R →
      (AgreeCaught cand D v j).card
        ≤ H ^ j * Fintype.card C ^ (Fintype.card R - D.card - j) := by
  intro j
  induction j with
  | zero =>
    intro D v _
    have h : AgreeCaught cand D v 0 = univ.filter fun u : R → C => ∀ r ∈ D, u r = v r := by
      ext u
      rw [mem_agreeCaught, mem_filter]
      exact ⟨fun h => ⟨mem_univ _, h.1⟩, fun h => ⟨h.2, caught_zero.mpr trivial⟩⟩
    rw [h, pow_zero, one_mul, Nat.sub_zero]
    exact card_agree_le D v
  | succ j ih =>
    intro D v hD
    -- one of the candidates computed from `v` is correct for `u`
    have hsub : AgreeCaught cand D v (j + 1) ⊆
        (cand D v).biUnion fun p =>
          AgreeCaught cand (insert p.1 D) (Function.update v p.1 p.2) j := by
      intro u hu
      obtain ⟨hagree, hch⟩ := mem_agreeCaught.mp hu
      obtain ⟨p, hp, hup, hch'⟩ := caught_succ.mp hch
      rw [mem_biUnion]
      refine ⟨p, by rw [← hloc D u v hagree]; exact hp, ?_⟩
      rw [mem_agreeCaught]
      refine ⟨?_, hch'⟩
      intro r hr
      rw [Function.update_apply]
      by_cases hrp : r = p.1
      · rw [ite_eq_left hrp, hrp]; exact hup
      · rw [ite_eq_right hrp]
        rcases mem_insert.mp hr with h | h
        · exact absurd h hrp
        · exact hagree r h
    have hstep : ∀ p ∈ cand D v,
        (AgreeCaught cand (insert p.1 D) (Function.update v p.1 p.2) j).card
          ≤ H ^ j * Fintype.card C ^ (Fintype.card R - D.card - (j + 1)) := by
      intro p hp
      have hpD : p.1 ∉ D := hnew D v p hp
      have hc : (insert p.1 D).card = D.card + 1 := by simp [hpD]
      have h := ih (insert p.1 D) (Function.update v p.1 p.2) (by rw [hc]; omega)
      rw [hc] at h
      have e : Fintype.card R - (D.card + 1) - j = Fintype.card R - D.card - (j + 1) := by
        omega
      rw [e] at h
      exact h
    calc (AgreeCaught cand D v (j + 1)).card
        ≤ ((cand D v).biUnion fun p =>
            AgreeCaught cand (insert p.1 D) (Function.update v p.1 p.2) j).card :=
          card_le_card hsub
      _ ≤ ∑ p ∈ cand D v,
            (AgreeCaught cand (insert p.1 D) (Function.update v p.1 p.2) j).card :=
          card_biUnion_le
      _ ≤ ∑ _p ∈ cand D v,
            H ^ j * Fintype.card C ^ (Fintype.card R - D.card - (j + 1)) :=
          sum_le_sum hstep
      _ = (cand D v).card *
            (H ^ j * Fintype.card C ^ (Fintype.card R - D.card - (j + 1))) := by
          rw [sum_const, smul_eq_mul]
      _ ≤ H * (H ^ j * Fintype.card C ^ (Fintype.card R - D.card - (j + 1))) :=
          Nat.mul_le_mul_right _ (hH D v)
      _ = H ^ (j + 1) * Fintype.card C ^ (Fintype.card R - D.card - (j + 1)) := by ring

omit [Fintype R] [Fintype C] in
theorem caught_of_bad (cand : Finset R → (R → C) → Finset (R × C))
    (hnew : ∀ D u, ∀ p ∈ cand D u, p.1 ∉ D) (w : ℕ) (u : R → C)
    (hbad : ∀ D : Finset R, D.card ≤ w → ∃ p ∈ cand D u, u p.1 = p.2) :
    ∀ (j : ℕ) (D : Finset R), D.card + j ≤ w + 1 → Caught cand u j D := by
  intro j
  induction j with
  | zero => intro D _; exact caught_zero.mpr trivial
  | succ j ih =>
    intro D hD
    obtain ⟨p, hp, hup⟩ := hbad D (by omega)
    have hc : (insert p.1 D).card = D.card + 1 := by simp [hnew D u p hp]
    exact caught_succ.mpr ⟨p, hp, hup, ih _ (by rw [hc]; omega)⟩

/-- **Lemma 3, abstract form.** -/
theorem card_caught_le (cand : Finset R → (R → C) → Finset (R × C)) (H w : ℕ)
    (hloc : ∀ D u u', (∀ r ∈ D, u r = u' r) → cand D u = cand D u')
    (hnew : ∀ D u, ∀ p ∈ cand D u, p.1 ∉ D)
    (hH : ∀ D u, (cand D u).card ≤ H)
    (hw : w + 1 ≤ Fintype.card R) :
    (univ.filter fun u : R → C =>
        ∀ D : Finset R, D.card ≤ w → ∃ p ∈ cand D u, u p.1 = p.2).card
      ≤ H ^ (w + 1) * Fintype.card C ^ (Fintype.card R - (w + 1)) := by
  rcases isEmpty_or_nonempty (R → C) with hE | ⟨⟨v⟩⟩
  · simp
  · have h := card_agreeCaught_le cand H hloc hnew hH (w + 1) ∅ v
      (by rw [card_empty, zero_add]; exact hw)
    rw [card_empty, Nat.sub_zero] at h
    refine le_trans (card_le_card ?_) h
    intro u hu
    rw [mem_agreeCaught]
    refine ⟨fun r hr => by simp at hr, ?_⟩
    exact caught_of_bad cand hnew w u (mem_filter.mp hu).2 (w + 1) ∅
      (by rw [card_empty, zero_add])

end Counting

/-! ## Covering (Lemma 2, abstract form) -/

section Covering

variable {Y Z : Type*} [Fintype Y] [Fintype Z]

omit [Fintype Z] in
/-- If every (q+1)-tuple of points lies in a common block and there are at most `2 ^ q`
blocks, some block contains at least half of any nonempty set `U`. -/
theorem exists_half (q : ℕ) (hY : Fintype.card Y ≤ 2 ^ q) (B : Y → Finset Z)
    (h : ∀ f : Fin (q + 1) → Z, ∃ y, ∀ i, f i ∈ B y) (U : Finset Z) (hU : U.Nonempty) :
    ∃ y, 2 * (U \ B y).card ≤ U.card := by
  by_contra hcon
  push Not at hcon
  have hsmall : ∀ y, 2 * (U ∩ B y).card ≤ U.card := by
    intro y
    have h1 := card_sdiff_add_card_inter U (B y)
    have h2 := hcon y
    omega
  have hpi : ∀ V : Finset Z,
      (Fintype.piFinset fun _ : Fin (q + 1) => V).card = V.card ^ (q + 1) := by
    intro V
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
  have hcover : (Fintype.piFinset fun _ : Fin (q + 1) => U)
      ⊆ univ.biUnion fun y => Fintype.piFinset fun _ : Fin (q + 1) => U ∩ B y := by
    intro f hf
    rw [Fintype.mem_piFinset] at hf
    obtain ⟨y, hy⟩ := h f
    rw [mem_biUnion]
    exact ⟨y, mem_univ _, Fintype.mem_piFinset.mpr fun i => mem_inter.mpr ⟨hf i, hy i⟩⟩
  have hcount : U.card ^ (q + 1) ≤ ∑ y : Y, (U ∩ B y).card ^ (q + 1) := by
    have h1 := card_le_card hcover
    have h2 : (univ.biUnion fun y => Fintype.piFinset fun _ : Fin (q + 1) => U ∩ B y).card
        ≤ ∑ y : Y, (Fintype.piFinset fun _ : Fin (q + 1) => U ∩ B y).card :=
      card_biUnion_le
    rw [hpi] at h1
    simp only [hpi] at h2
    exact le_trans h1 h2
  have hsum : ∑ y : Y, (2 * (U ∩ B y).card) ^ (q + 1)
      ≤ Fintype.card Y * U.card ^ (q + 1) := by
    calc ∑ y : Y, (2 * (U ∩ B y).card) ^ (q + 1)
        ≤ ∑ _y : Y, U.card ^ (q + 1) :=
          sum_le_sum fun y _ => Nat.pow_le_pow_left (hsmall y) _
      _ = Fintype.card Y * U.card ^ (q + 1) := by
          rw [sum_const, card_univ, smul_eq_mul]
  have hpos : 0 < U.card ^ (q + 1) := pow_pos (card_pos.mpr hU) _
  have key : 2 ^ (q + 1) * U.card ^ (q + 1) ≤ 2 ^ q * U.card ^ (q + 1) := by
    calc 2 ^ (q + 1) * U.card ^ (q + 1)
        ≤ 2 ^ (q + 1) * ∑ y : Y, (U ∩ B y).card ^ (q + 1) :=
          Nat.mul_le_mul_left _ hcount
      _ = ∑ y : Y, (2 * (U ∩ B y).card) ^ (q + 1) := by
          rw [mul_sum]
          exact sum_congr rfl fun y _ => (mul_pow _ _ _).symm
      _ ≤ Fintype.card Y * U.card ^ (q + 1) := hsum
      _ ≤ 2 ^ q * U.card ^ (q + 1) := Nat.mul_le_mul_right _ hY
  have e : 2 ^ (q + 1) * U.card ^ (q + 1) = 2 * (2 ^ q * U.card ^ (q + 1)) := by ring
  rw [e] at key
  have hb : 0 < 2 ^ q * U.card ^ (q + 1) := Nat.mul_pos (pow_pos (by norm_num) _) hpos
  omega

/-- **Lemma 2, abstract form.** `q + 1` blocks cover everything. -/
theorem exists_cover [Nonempty Y] (q : ℕ) (hY : Fintype.card Y ≤ 2 ^ q)
    (hZ : Fintype.card Z ≤ 2 ^ q) (B : Y → Finset Z)
    (h : ∀ f : Fin (q + 1) → Z, ∃ y, ∀ i, f i ∈ B y) :
    ∃ g : Fin (q + 1) → Y, ∀ z, ∃ i, z ∈ B (g i) := by
  have step : ∀ U : Finset Z, ∃ y, 2 * (U \ B y).card ≤ U.card := by
    intro U
    rcases U.eq_empty_or_nonempty with rfl | hU
    · exact ⟨Classical.arbitrary Y, by simp⟩
    · exact exists_half q hY B h U hU
  have iter : ∀ j : ℕ, ∃ g : Fin j → Y,
      2 ^ j * (univ.filter fun z : Z => ∀ i, z ∉ B (g i)).card ≤ Fintype.card Z := by
    intro j
    induction j with
    | zero =>
      refine ⟨Fin.elim0, ?_⟩
      rw [pow_zero, one_mul]
      exact card_le_univ _
    | succ j ih =>
      obtain ⟨g, hg⟩ := ih
      obtain ⟨U, hUdef⟩ : ∃ U : Finset Z, U = univ.filter fun z : Z => ∀ i, z ∉ B (g i) :=
        ⟨_, rfl⟩
      rw [← hUdef] at hg
      obtain ⟨y, hy⟩ := step U
      refine ⟨@Fin.snoc j (fun _ => Y) g y, ?_⟩
      have hsub : (univ.filter fun z : Z =>
          ∀ i, z ∉ B (@Fin.snoc j (fun _ => Y) g y i)) ⊆ U \ B y := by
        intro z hz
        have hz' := (mem_filter.mp hz).2
        rw [hUdef]
        refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩, ?_⟩
        · have h := hz' (Fin.castSucc i)
          simpa using h
        · have h := hz' (Fin.last j)
          simpa using h
      calc _ ≤ 2 ^ (j + 1) * (U \ B y).card := Nat.mul_le_mul_left _ (card_le_card hsub)
        _ = 2 ^ j * (2 * (U \ B y).card) := by ring
        _ ≤ 2 ^ j * U.card := Nat.mul_le_mul_left _ hy
        _ ≤ Fintype.card Z := hg
  obtain ⟨g, hg⟩ := iter (q + 1)
  refine ⟨g, fun z => ?_⟩
  by_contra hz
  push Not at hz
  have hmem : z ∈ univ.filter fun z : Z => ∀ i, z ∉ B (g i) :=
    mem_filter.mpr ⟨mem_univ _, hz⟩
  have hpos : 1 ≤ (univ.filter fun z : Z => ∀ i, z ∉ B (g i)).card :=
    card_pos.mpr ⟨z, hmem⟩
  have h1 : 2 ^ (q + 1) * 1 ≤ 2 ^ q :=
    le_trans (le_trans (Nat.mul_le_mul_left _ hpos) hg) hZ
  have h2 : 2 ^ (q + 1) = 2 * 2 ^ q := by ring
  have h3 : 0 < 2 ^ q := pow_pos (by norm_num) _
  omega

end Covering

/-! ## The problem F and symmetric-alternation protocols -/

section Protocol

variable {R C : Type*} [Fintype R] [Fintype C]

/-- A cell `(b, r, c)`: matrix `b`, row `r`, column `c`. -/
abbrev Cell (R C : Type*) := Bool × R × C

/-- An input: two `R × C` 0/1 matrices. -/
abbrev Inp (R C : Type*) := Cell R C → Bool

/-- A base: one column per row in each matrix. -/
abbrev Base (R C : Type*) := Bool → R → C

/-- The base read as an input: row `r` of matrix `b` has its single 1 in column `u b r`. -/
def baseInput (u : Base R C) : Inp R C
  | (b, r, c) => decide (c = u b r)

/-- The base with the rows `S` of matrix `b₀` set to zero. -/
def eraseRows (b₀ : Bool) (S : Finset R) (u : Base R C) : Inp R C
  | (b, r, c) => if b = b₀ ∧ r ∈ S then false else decide (c = u b r)

omit [Fintype R] [Fintype C] in
theorem baseInput_apply (u : Base R C) (b : Bool) (r : R) (c : C) :
    baseInput u (b, r, c) = decide (c = u b r) := rfl

omit [Fintype R] [Fintype C] in
theorem eraseRows_apply (b₀ : Bool) (S : Finset R) (u : Base R C) (b : Bool) (r : R)
    (c : C) :
    eraseRows b₀ S u (b, r, c) = if b = b₀ ∧ r ∈ S then false else decide (c = u b r) :=
  rfl

/-- The base whose matrix `b₀` is `u₀` and whose other matrix is `v`. -/
def mkBase (b₀ : Bool) (u₀ v : R → C) (b : Bool) : R → C := if b = b₀ then u₀ else v

/-- Side `b₀` of the promise: matrix `!b₀` is full and matrix `b₀` has at least `m`
all-zero rows. Yes-inputs are side `false`, no-inputs are side `true`. -/
def IsSide (m : ℕ) (b₀ : Bool) (x : Inp R C) : Prop :=
  (∀ r, ∃ c, x (!b₀, r, c) = true) ∧
    m ≤ (univ.filter fun r : R => ∀ c, x (b₀, r, c) = false).card

/-- A correct S2 protocol for F: every yes-input has a row accepting against all columns,
every no-input has a column rejecting against all rows. -/
def Correct {Y Z : Type*} (m : ℕ) (T : Y → Z → DTree (Cell R C)) : Prop :=
  (∀ x, IsSide m false x → ∃ y, ∀ z, (T y z).eval x = true) ∧
    (∀ x, IsSide m true x → ∃ z, ∀ y, (T y z).eval x = false)

theorem isSide_eraseRows (m : ℕ) (b₀ : Bool) (S : Finset R) (u : Base R C)
    (hS : m ≤ S.card) : IsSide m b₀ (eraseRows b₀ S u) := by
  refine ⟨fun r => ⟨u (!b₀) r, ?_⟩, le_trans hS (card_le_card fun r hr => ?_)⟩
  · have hne : ¬ ((!b₀) = b₀ ∧ r ∈ S) := by
      intro h
      have h1 := h.1
      cases b₀ <;> simp at h1
    rw [eraseRows_apply, ite_eq_right hne]
    exact decide_eq_true rfl
  · refine mem_filter.mpr ⟨mem_univ _, fun c => ?_⟩
    rw [eraseRows_apply, ite_eq_left ⟨rfl, hr⟩]

omit [Fintype R] [Fintype C] in
/-- Where the erased input differs from the base. -/
theorem eraseRows_ne_base {b₀ : Bool} {S : Finset R} {u : Base R C} {b : Bool} {r : R}
    {c : C} (h : eraseRows b₀ S u (b, r, c) ≠ baseInput u (b, r, c)) :
    b = b₀ ∧ r ∈ S ∧ c = u b₀ r := by
  rw [eraseRows_apply, baseInput_apply] at h
  by_cases hc : b = b₀ ∧ r ∈ S
  · rw [ite_eq_left hc] at h
    refine ⟨hc.1, hc.2, ?_⟩
    by_contra hne
    apply h
    have hne' : ¬ c = u b r := by rw [hc.1]; exact hne
    exact (decide_eq_false hne').symm
  · rw [ite_eq_right hc] at h
    exact absurd rfl h

omit [Fintype C] in
/-- The erased input depends only on the un-erased rows of the erased matrix. -/
theorem eraseRows_congr (b₀ : Bool) (D : Finset R) (v u₀ u₀' : R → C)
    (h : ∀ r ∈ D, u₀ r = u₀' r) :
    eraseRows b₀ Dᶜ (mkBase b₀ u₀ v) = eraseRows b₀ Dᶜ (mkBase b₀ u₀' v) := by
  funext p
  obtain ⟨b, r, c⟩ := p
  rw [eraseRows_apply, eraseRows_apply]
  by_cases hc : b = b₀ ∧ r ∈ Dᶜ
  · rw [ite_eq_left hc, ite_eq_left hc]
  · rw [ite_eq_right hc, ite_eq_right hc]
    by_cases hb : b = b₀
    · have hr : r ∈ D := by
        by_contra hr
        exact hc ⟨hb, mem_compl.mpr hr⟩
      simp only [mkBase, ite_eq_left hb, h r hr]
    · simp only [mkBase, ite_eq_right hb]

variable {A B : Type*}

/-- One side of evasiveness for one tuple `f`: some legal erasure `S` is not noticed by any
of the trees `Tr (sel x̃) (f i)`, where `x̃` is the erased input. For side `false` take
`Tr = T`, `sel = Y(·)`; for side `true` take `Tr z y = T y z`, `sel = Z(·)`. -/
def Evades (b₀ : Bool) (Tr : A → B → DTree (Cell R C)) (sel : Inp R C → A) (m : ℕ)
    {t : ℕ} (u : Base R C) (f : Fin t → B) : Prop :=
  ∃ S : Finset R, m ≤ S.card ∧ ∀ i,
    (Tr (sel (eraseRows b₀ S u)) (f i)).eval (eraseRows b₀ S u)
      = (Tr (sel (eraseRows b₀ S u)) (f i)).eval (baseInput u)

/-- The decoder's candidates: probes of the `t` trees, on the erased input, into matrix
`b₀` at rows outside `D`. -/
def candSet (b₀ : Bool) (Tr : A → B → DTree (Cell R C)) (sel : Inp R C → A) {t : ℕ}
    (f : Fin t → B) (v : R → C) (D : Finset R) (u₀ : R → C) : Finset (R × C) :=
  (univ : Finset (Fin t)).biUnion fun i =>
    ((((Tr (sel (eraseRows b₀ Dᶜ (mkBase b₀ u₀ v))) (f i)).path
        (eraseRows b₀ Dᶜ (mkBase b₀ u₀ v))).toFinset.filter
      fun p => p.1 = b₀ ∧ p.2.1 ∉ D).image Prod.snd)

omit [Fintype C] in
theorem candSet_congr (b₀ : Bool) (Tr : A → B → DTree (Cell R C)) (sel : Inp R C → A)
    {t : ℕ} (f : Fin t → B) (v : R → C) (D : Finset R) (u₀ u₀' : R → C)
    (h : ∀ r ∈ D, u₀ r = u₀' r) :
    candSet b₀ Tr sel f v D u₀ = candSet b₀ Tr sel f v D u₀' := by
  unfold candSet
  rw [eraseRows_congr b₀ D v u₀ u₀' h]

omit [Fintype C] in
theorem candSet_new (b₀ : Bool) (Tr : A → B → DTree (Cell R C)) (sel : Inp R C → A)
    {t : ℕ} (f : Fin t → B) (v : R → C) (D : Finset R) (u₀ : R → C) (p : R × C)
    (hp : p ∈ candSet b₀ Tr sel f v D u₀) : p.1 ∉ D := by
  simp only [candSet, mem_biUnion, mem_image, mem_filter, List.mem_toFinset] at hp
  obtain ⟨i, -, p', ⟨-, -, hD⟩, rfl⟩ := hp
  exact hD

omit [Fintype C] in
theorem candSet_card (b₀ : Bool) (Tr : A → B → DTree (Cell R C)) (sel : Inp R C → A)
    {t : ℕ} (f : Fin t → B) (v : R → C) (D : Finset R) (u₀ : R → C) (k : ℕ)
    (hk : ∀ a b, (Tr a b).depth ≤ k) :
    (candSet b₀ Tr sel f v D u₀).card ≤ t * k := by
  unfold candSet
  refine le_trans card_biUnion_le ?_
  refine le_trans (sum_le_sum (g := fun _ => k) ?_)
    (le_of_eq (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]))
  intro i _
  refine le_trans card_image_le (le_trans (card_filter_le _ _) ?_)
  exact le_trans (List.toFinset_card_le _) (le_trans (DTree.length_path_le _ _) (hk _ _))

/-- **Lemma 3, one side, other matrix fixed.** -/
theorem card_not_evades_le (b₀ : Bool) (Tr : A → B → DTree (Cell R C))
    (sel : Inp R C → A) (m k : ℕ) (hk : ∀ a b, (Tr a b).depth ≤ k) (hm : 1 ≤ m)
    (hmR : m ≤ Fintype.card R) {t : ℕ} (f : Fin t → B) (v : R → C) :
    (univ.filter fun u₀ : R → C => ¬ Evades b₀ Tr sel m (mkBase b₀ u₀ v) f).card
      ≤ (t * k) ^ (Fintype.card R - m + 1) * Fintype.card C ^ (m - 1) := by
  have hw : Fintype.card R - m + 1 ≤ Fintype.card R := by omega
  have h := card_caught_le (candSet b₀ Tr sel f v) (t * k) (Fintype.card R - m)
    (fun D u u' h => candSet_congr b₀ Tr sel f v D u u' h)
    (fun D u p hp => candSet_new b₀ Tr sel f v D u p hp)
    (fun D u => candSet_card b₀ Tr sel f v D u k hk) hw
  have e : Fintype.card R - (Fintype.card R - m + 1) = m - 1 := by omega
  rw [e] at h
  refine le_trans (card_le_card ?_) h
  intro u₀ hu
  refine mem_filter.mpr ⟨mem_univ _, fun D hD => ?_⟩
  have hbad := (mem_filter.mp hu).2
  have hS : m ≤ (Dᶜ : Finset R).card := by rw [card_compl]; omega
  unfold Evades at hbad
  push Not at hbad
  obtain ⟨i, hi⟩ := hbad Dᶜ hS
  -- some probe on the erased input's path lands on an erased 1
  have hex : ∃ p ∈ (Tr (sel (eraseRows b₀ Dᶜ (mkBase b₀ u₀ v))) (f i)).path
        (eraseRows b₀ Dᶜ (mkBase b₀ u₀ v)),
      eraseRows b₀ Dᶜ (mkBase b₀ u₀ v) p ≠ baseInput (mkBase b₀ u₀ v) p := by
    by_contra hno
    push Not at hno
    exact hi (DTree.eval_eq_of_agree _ _ _ hno).symm
  obtain ⟨p, hp, hne⟩ := hex
  obtain ⟨b, r, c⟩ := p
  obtain ⟨h1, h2, h3⟩ := eraseRows_ne_base hne
  refine ⟨(r, c), ?_, ?_⟩
  · simp only [candSet, mem_biUnion, mem_image, mem_filter, List.mem_toFinset]
    exact ⟨i, mem_univ _, (b, r, c), ⟨hp, h1, mem_compl.mp h2⟩, rfl⟩
  · show u₀ r = c
    rw [h3]
    simp [mkBase]

/-- **Lemma 3, one side, one tuple.** -/
theorem card_bad_base_le (b₀ : Bool) (Tr : A → B → DTree (Cell R C)) (sel : Inp R C → A)
    (m k : ℕ) (hk : ∀ a b, (Tr a b).depth ≤ k) (hm : 1 ≤ m) (hmR : m ≤ Fintype.card R)
    {t : ℕ} (f : Fin t → B) :
    (univ.filter fun u : Base R C => ¬ Evades b₀ Tr sel m u f).card
      ≤ Fintype.card C ^ Fintype.card R *
          ((t * k) ^ (Fintype.card R - m + 1) * Fintype.card C ^ (m - 1)) := by
  have hsub : (univ.filter fun u : Base R C => ¬ Evades b₀ Tr sel m u f)
      ⊆ (univ : Finset (R → C)).biUnion fun v =>
          (univ.filter fun u₀ : R → C => ¬ Evades b₀ Tr sel m (mkBase b₀ u₀ v) f).image
            fun u₀ => mkBase b₀ u₀ v := by
    intro u hu
    have hu' := (mem_filter.mp hu).2
    have hmk : mkBase b₀ (u b₀) (u (!b₀)) = u := by
      funext b
      cases b <;> cases b₀ <;> simp [mkBase]
    rw [mem_biUnion]
    refine ⟨u (!b₀), mem_univ _, ?_⟩
    rw [mem_image]
    refine ⟨u b₀, mem_filter.mpr ⟨mem_univ _, ?_⟩, hmk⟩
    rw [hmk]
    exact hu'
  refine le_trans (card_le_card hsub) (le_trans card_biUnion_le ?_)
  refine le_trans
    (sum_le_sum (g := fun _ =>
      (t * k) ^ (Fintype.card R - m + 1) * Fintype.card C ^ (m - 1)) ?_)
    (le_of_eq (by rw [sum_const, card_univ, Fintype.card_fun, smul_eq_mul]))
  intro v _
  exact le_trans card_image_le (card_not_evades_le b₀ Tr sel m k hk hm hmR f v)

/-- The arithmetic at the end of the union bound. -/
theorem arith_aux {P Hw aw am : ℕ} (hpos : 0 < aw * am * am) (hnum : 2 * P * Hw < aw)
    (hc : (aw * am) * (aw * am)
      ≤ P * ((aw * am) * (Hw * am)) + P * ((aw * am) * (Hw * am))) : False := by
  have h1 : P * ((aw * am) * (Hw * am)) + P * ((aw * am) * (Hw * am))
      = (aw * am * am) * (2 * P * Hw) := by ring
  have h2 : (aw * am * am) * (2 * P * Hw) < (aw * am * am) * aw :=
    mul_lt_mul_of_pos_left hnum hpos
  have h3 : (aw * am * am) * aw = (aw * am) * (aw * am) := by ring
  rw [h1] at hc
  rw [h3] at h2
  exact lt_irrefl _ (lt_of_le_of_lt hc h2)

/-- **Theorem A.** With `M = |R|` rows, `M' = |C|` columns, `w = M - m`, certificates from
sets of size at most `2 ^ q` and trees of depth at most `k`: if
`2 ^ (q (q+1) + 1) * ((q+1) k) ^ (w+1) < M' ^ (w+1)` then no protocol is correct. -/
theorem no_S2_protocol {Y Z : Type*} [Fintype Y] [Fintype Z] (m k q : ℕ)
    (T : Y → Z → DTree (Cell R C))
    (hY : Fintype.card Y ≤ 2 ^ q) (hZ : Fintype.card Z ≤ 2 ^ q)
    (hk : ∀ y z, (T y z).depth ≤ k) (hm : 1 ≤ m) (hmR : m ≤ Fintype.card R)
    (hnum : 2 ^ (q * (q + 1) + 1) * ((q + 1) * k) ^ (Fintype.card R - m + 1)
      < Fintype.card C ^ (Fintype.card R - m + 1)) :
    ¬ Correct m T := by
  rintro ⟨hyes, hno⟩
  -- there is at least one column
  have hCpos : 0 < Fintype.card C := by
    by_contra h0
    have h00 : Fintype.card C = 0 := by omega
    rw [h00, zero_pow (by omega)] at hnum
    exact Nat.not_lt_zero _ hnum
  have : Nonempty C := Fintype.card_pos_iff.mp hCpos
  -- default certificates
  obtain ⟨udef⟩ : Nonempty (Base R C) := inferInstance
  have hfull : m ≤ (univ : Finset R).card := by rw [card_univ]; exact hmR
  obtain ⟨y₀, -⟩ := hyes _ (isSide_eraseRows m false univ udef hfull)
  obtain ⟨z₀, -⟩ := hno _ (isSide_eraseRows m true univ udef hfull)
  have : Nonempty Y := ⟨y₀⟩
  -- the certificates Y(x), Z(x)
  have hY' : ∀ x : Inp R C, ∃ y : Y, IsSide m false x → ∀ z, (T y z).eval x = true := by
    intro x
    by_cases h : IsSide m false x
    · obtain ⟨y, hy⟩ := hyes x h
      exact ⟨y, fun _ => hy⟩
    · exact ⟨y₀, fun h' => absurd h' h⟩
  have hZ' : ∀ x : Inp R C, ∃ z : Z, IsSide m true x → ∀ y, (T y z).eval x = false := by
    intro x
    by_cases h : IsSide m true x
    · obtain ⟨z, hz⟩ := hno x h
      exact ⟨z, fun _ => hz⟩
    · exact ⟨z₀, fun h' => absurd h' h⟩
  choose Ysel hYsel using hY'
  choose Zsel hZsel using hZ'
  -- Lemma 3: an evasive base exists
  have hbad0 : ∀ f : Fin (q + 1) → Z,
      (univ.filter fun u : Base R C => ¬ Evades false T Ysel m u f).card
        ≤ Fintype.card C ^ Fintype.card R *
            (((q + 1) * k) ^ (Fintype.card R - m + 1) * Fintype.card C ^ (m - 1)) :=
    fun f => card_bad_base_le false T Ysel m k hk hm hmR f
  have hbad1 : ∀ g : Fin (q + 1) → Y,
      (univ.filter fun u : Base R C =>
          ¬ Evades true (fun z y => T y z) Zsel m u g).card
        ≤ Fintype.card C ^ Fintype.card R *
            (((q + 1) * k) ^ (Fintype.card R - m + 1) * Fintype.card C ^ (m - 1)) :=
    fun g => card_bad_base_le true (fun z y => T y z) Zsel m k (fun z y => hk y z) hm hmR g
  have hex : ∃ u : Base R C, (∀ f : Fin (q + 1) → Z, Evades false T Ysel m u f) ∧
      (∀ g : Fin (q + 1) → Y, Evades true (fun z y => T y z) Zsel m u g) := by
    by_contra hnone
    push Not at hnone
    have hcov : (univ : Finset (Base R C)) ⊆
        ((univ : Finset (Fin (q + 1) → Z)).biUnion fun f =>
            univ.filter fun u : Base R C => ¬ Evades false T Ysel m u f)
        ∪ ((univ : Finset (Fin (q + 1) → Y)).biUnion fun g =>
            univ.filter fun u : Base R C =>
              ¬ Evades true (fun z y => T y z) Zsel m u g) := by
      intro u _
      by_cases h0 : ∀ f : Fin (q + 1) → Z, Evades false T Ysel m u f
      · obtain ⟨g, hg⟩ := hnone u h0
        exact mem_union_right _
          (mem_biUnion.mpr ⟨g, mem_univ _, mem_filter.mpr ⟨mem_univ _, hg⟩⟩)
      · push Not at h0
        obtain ⟨f, hf⟩ := h0
        exact mem_union_left _
          (mem_biUnion.mpr ⟨f, mem_univ _, mem_filter.mpr ⟨mem_univ _, hf⟩⟩)
    have hZt : Fintype.card (Fin (q + 1) → Z) ≤ 2 ^ (q * (q + 1)) := by
      rw [Fintype.card_fun, Fintype.card_fin, pow_mul]
      exact Nat.pow_le_pow_left hZ _
    have hYt : Fintype.card (Fin (q + 1) → Y) ≤ 2 ^ (q * (q + 1)) := by
      rw [Fintype.card_fun, Fintype.card_fin, pow_mul]
      exact Nat.pow_le_pow_left hY _
    have hU : (univ : Finset (Base R C)).card
        ≤ 2 ^ (q * (q + 1)) * (Fintype.card C ^ Fintype.card R *
              (((q + 1) * k) ^ (Fintype.card R - m + 1) * Fintype.card C ^ (m - 1)))
          + 2 ^ (q * (q + 1)) * (Fintype.card C ^ Fintype.card R *
              (((q + 1) * k) ^ (Fintype.card R - m + 1) * Fintype.card C ^ (m - 1))) := by
      refine le_trans (card_le_card hcov)
        (le_trans (card_union_le _ _) (Nat.add_le_add ?_ ?_))
      · refine le_trans card_biUnion_le (le_trans (sum_le_sum fun f _ => hbad0 f) ?_)
        rw [sum_const, card_univ, smul_eq_mul]
        exact Nat.mul_le_mul_right _ hZt
      · refine le_trans card_biUnion_le (le_trans (sum_le_sum fun g _ => hbad1 g) ?_)
        rw [sum_const, card_univ, smul_eq_mul]
        exact Nat.mul_le_mul_right _ hYt
    have hN : (univ : Finset (Base R C)).card
        = Fintype.card C ^ Fintype.card R * Fintype.card C ^ Fintype.card R := by
      rw [card_univ]
      show Fintype.card (Bool → R → C) = _
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, pow_two]
    have hsplit : Fintype.card C ^ Fintype.card R
        = Fintype.card C ^ (Fintype.card R - m + 1) * Fintype.card C ^ (m - 1) := by
      rw [← pow_add]
      congr 1
      omega
    have h2 : 2 ^ (q * (q + 1) + 1) = 2 * 2 ^ (q * (q + 1)) := by ring
    rw [h2] at hnum
    rw [hN, hsplit] at hU
    exact arith_aux
      (Nat.mul_pos (Nat.mul_pos (pow_pos hCpos _) (pow_pos hCpos _)) (pow_pos hCpos _))
      hnum hU
  obtain ⟨u, hE0, hE1⟩ := hex
  -- Lemma 2: blocks, cover, and the fooling pair
  obtain ⟨Bset, hBset⟩ : ∃ Bset : Y → Finset Z, ∀ y z, z ∈ Bset y ↔
      ∃ S : Finset R, m ≤ S.card ∧ Ysel (eraseRows false S u) = y ∧
        (T y z).eval (eraseRows false S u) = (T y z).eval (baseInput u) :=
    ⟨fun y => univ.filter fun z =>
        ∃ S : Finset R, m ≤ S.card ∧ Ysel (eraseRows false S u) = y ∧
          (T y z).eval (eraseRows false S u) = (T y z).eval (baseInput u),
      fun y z => by simp⟩
  have hB : ∀ f : Fin (q + 1) → Z, ∃ y, ∀ i, f i ∈ Bset y := by
    intro f
    obtain ⟨S, hS, hSf⟩ := hE0 f
    exact ⟨Ysel (eraseRows false S u), fun i => (hBset _ _).mpr ⟨S, hS, rfl, hSf i⟩⟩
  obtain ⟨g, hg⟩ := exists_cover q hY hZ Bset hB
  obtain ⟨S', hS', hS'g⟩ := hE1 g
  obtain ⟨i, hi⟩ := hg (Zsel (eraseRows true S' u))
  obtain ⟨S, hS, hSy, hSe⟩ := (hBset _ _).mp hi
  -- the yes-input is accepted by row `g i` against the column of the no-input
  have h1 : (T (g i) (Zsel (eraseRows true S' u))).eval (eraseRows false S u) = true := by
    have h := hYsel (eraseRows false S u) (isSide_eraseRows m false S u hS)
      (Zsel (eraseRows true S' u))
    rwa [hSy] at h
  -- the no-input is rejected by its column against row `g i`
  have h2 : (T (g i) (Zsel (eraseRows true S' u))).eval (eraseRows true S' u) = false :=
    hZsel (eraseRows true S' u) (isSide_eraseRows m true S' u hS') (g i)
  -- both agree with the base on this tree
  have h3 : (T (g i) (Zsel (eraseRows true S' u))).eval (eraseRows true S' u)
      = (T (g i) (Zsel (eraseRows true S' u))).eval (baseInput u) := hS'g i
  rw [hSe, ← h3, h2] at h1
  exact Bool.noConfusion h1

end Protocol

end S2P
