import NC1Summation
import NC1Referee4
import NC1Splitting
import NC1Level
import NC1Classical
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Bridges between the files that formalize `NC1-elementary.tex`

`NC1Referee4`, `NC1Splitting`, `NC1Level` and `NC1Classical` were written independently.
Each states the lemmas it takes as hypotheses in its own model. This file proves that the
statements fit, without changing any of them.

* `splitLemma_of_splitting`: Lemma 5.1 as proved in `NC1Splitting` implies Lemma 5.1 as used
  in `NC1Level`.
* `refereeIdentity_of_reducing`, `refereeLemma_of_maps`: Lemma 4.4 as proved in `NC1Referee4`
  implies Lemma 4.5 as used in `NC1Splitting`, given the reducing maps of the first sentence
  of its proof (`ReducingMaps`).
* `maps_of_short`: Lemma 4.2 (`ShortLemma`, a statement, not proved) gives those maps, by
  Lemma 4.3 and the restriction remarks.
* `lemmaA_of_short_and_step`: Lemma 2.1 from Lemma 4.2 and the inductive step of
  Proposition 7.1.
* `protocol_of_lemmaA`, `contradiction`: Lemma 2.1 is the hypothesis `protocol` of the
  skeleton of Section 2.3, and the resulting conditional form of Theorem 1.1.

Written by Claude (Fable 5.2); no human review. Line numbers refer to `NC1-elementary.tex`.
-/

noncomputable section
namespace NC1
namespace Bridge
open Finset

/-! ## Lemma 5.1: from the model of `NC1Splitting` to the model of `NC1Level` -/

/-- An element of a finite sum of subspaces is a sum of elements of the subspaces. -/
theorem mem_iSup_sum {F M ι : Type} [Field F] [AddCommGroup M] [Module F M] [Fintype ι]
    (S : ι → Submodule F M) {x : M} (hx : x ∈ ⨆ i, S i) :
    ∃ part : ι → M, (∀ i, part i ∈ S i) ∧ x = ∑ i, part i := by
  classical
  refine Submodule.iSup_induction S
    (motive := fun x => ∃ part : ι → M, (∀ i, part i ∈ S i) ∧ x = ∑ i, part i) hx ?_ ?_ ?_
  · intro i x hx
    refine ⟨Pi.single i x, fun j => ?_, by simp⟩
    by_cases h : j = i
    · subst h; simpa using hx
    · simp [Pi.single_eq_of_ne h]
  · exact ⟨0, fun _ => zero_mem _, by simp⟩
  · rintro x y ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    exact ⟨p + q, fun i => add_mem (hp i) (hq i), by simp [sum_add_distrib]⟩

/-- What a player of `NC1Level` knows about a point of the cube: its variables and the
values of the earlier transcript. This is the map `α_p` of the Setting of Section 5. -/
def viewMap {n : ℕ} {Q : Type} (view : Q → Finset (Fin n)) (Ψ₀ : List (Level.Fn n)) (p : Q) :
    Cube n → (Fin n → Bool) × List Bit :=
  fun z => (fun j => if j ∈ view p then z j else false, Ψ₀.map fun ψ => ψ z)

theorem viewMap_eq {n : ℕ} {Q : Type} (view : Q → Finset (Fin n)) (Ψ₀ : List (Level.Fn n))
    (p : Q) (z z' : Cube n) :
    viewMap view Ψ₀ p z = viewMap view Ψ₀ p z' ↔
      (∀ j ∈ view p, z j = z' j) ∧ ∀ ψ ∈ Ψ₀, ψ z = ψ z' := by
  unfold viewMap
  rw [Prod.mk.injEq, List.map_inj_left]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun j hj => ?_, h2⟩
    have := congrFun h1 j
    simpa [hj] using this
  · rintro ⟨h1, h2⟩
    refine ⟨funext fun j => ?_, h2⟩
    by_cases hj : j ∈ view p
    · simp [hj, h1 j hj]
    · simp [hj]

/-- The polynomial with the single monomial `μ`. -/
def single {V : Type} [DecidableEq V] (μ : Finset V) : Splitting.Poly V Bit := Pi.single μ 1

theorem eval_single {V Ω : Type} [Fintype V] [DecidableEq V] (val : V → Ω → Bit)
    (μ : Finset V) (ω : Ω) : Splitting.eval val (single μ) ω = ∏ a ∈ μ, val a ω := by
  rw [Splitting.eval_apply]
  simp [single, Pi.single_apply]

theorem single_deg {V : Type} [DecidableEq V] (μ : Finset V) {d : ℕ} (h : μ.card ≤ d) :
    Splitting.DegLE d (single μ) := by
  intro μ' hne
  have : μ' = μ := by
    by_contra hd
    exact hne (Pi.single_eq_of_ne hd 1)
  rw [this]; exact h

/-- A sum of atoms and a constant, as a polynomial. -/
def entry {V : Type} [DecidableEq V] (e : Finset V × Bit) : Splitting.Poly V Bit :=
  e.2 • single ∅ + ∑ a ∈ e.1, single {a}

theorem eval_entry {V Ω : Type} [Fintype V] [DecidableEq V] (val : V → Ω → Bit)
    (e : Finset V × Bit) (ω : Ω) :
    Splitting.eval val (entry e) ω = e.2 + ∑ a ∈ e.1, val a ω := by
  unfold entry
  rw [map_add, map_smul, map_sum]
  simp [eval_single, Finset.sum_apply]

theorem entry_deg {V : Type} [DecidableEq V] (e : Finset V × Bit) :
    Splitting.DegLE 1 (entry e) :=
  Splitting.DegLE.add (Splitting.DegLE.smul _ (single_deg ∅ (by simp)))
    (Splitting.DegLE.sum _ _ fun a _ => single_deg {a} (by simp))

/-- Functions seen by single players given `Ψ₀` can be published after `Ψ₀`. -/
theorem publishedFrom_append {n : ℕ} {P : Type} {view : P → Finset (Fin n)}
    (Ψ₀ : List (Level.Fn n)) :
    ∀ L : List (Level.Fn n), (∀ φ ∈ L, ∃ p, Level.Sees (view p) Ψ₀ φ) →
      Level.PublishedFrom view Ψ₀ (L ++ Ψ₀)
  | [], _ => .base
  | φ :: L, h => by
    obtain ⟨p, hp⟩ := h φ (by simp)
    exact .cons p (publishedFrom_append Ψ₀ L fun φ' hφ' => h φ' (by simp [hφ']))
      (hp.mono subset_rfl fun ψ hψ => by simp [hψ])

/-- **Lemma 5.1 of `NC1Splitting` gives Lemma 5.1 of `NC1Level`.** The set `Ω` is the cube,
the map `α_p` of a player records its variables and the earlier transcript `Ψ₀`, the atoms
and the players that miss them are those given, and an entry of a list is the polynomial
`entry`. A published polynomial becomes the function it evaluates to. -/
theorem splitLemma_of_splitting (h : Splitting.SimultaneousSplitting) : Level.SplitLemma := by
  intro A δ γ Δ hδ hγ
  obtain ⟨n₀, hn₀⟩ := h ((A : ℝ) + 1) δ Δ γ (by positivity) hδ hγ
  refine ⟨max n₀ 1, fun n hn Q _ view Ψ₀ Atom _ atom miss Lst _ m Γ hQ hmiss hsee hLst hm => ?_⟩
  classical
  have hn0 : n₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  let σ : Splitting.Setting (Cube n) ((Fin n → Bool) × List Bit) Atom Q Bit :=
    { view := viewMap view Ψ₀
      val := atom
      miss := miss
      seen := fun a p hp ω ω' hv =>
        hsee a p hp ω ω' ((viewMap_eq view Ψ₀ p ω ω').mp hv).1 ((viewMap_eq view Ψ₀ p ω ω').mp hv).2 }
  have hcard : (Fintype.card Lst : ℝ) ≤ (n : ℝ) ^ ((A : ℝ) + 1) := by
    calc (Fintype.card Lst : ℝ) ≤ ((n ^ A : ℕ) : ℝ) := by exact_mod_cast hLst
      _ = (n : ℝ) ^ (A : ℝ) := by rw [Nat.cast_pow, Real.rpow_natCast]
      _ ≤ (n : ℝ) ^ ((A : ℝ) + 1) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
  obtain ⟨ℓ, Ψ, owner, hℓ, hown, hincl⟩ := hn₀ n hn0 (Cube n) _ Atom Q σ hQ hmiss Lst m
    (fun l e => entry (Γ l e)) hcard hm (fun l e => entry_deg _)
  have seenΨ : ∀ j, Level.Sees (view (owner j)) Ψ₀ (Splitting.eval atom (Ψ j)) := by
    intro j z z' hV hΨ
    rw [Splitting.eval_apply, Splitting.eval_apply]
    refine sum_congr rfl fun μ _ => ?_
    by_cases hc : Ψ j μ = 0
    · simp [hc]
    · congr 1
      refine prod_congr rfl fun a ha => ?_
      refine hsee a (owner j) (fun hmem => ?_) z z' hV hΨ
      exact hown j μ hc (mem_biUnion.mpr ⟨a, ha, hmem⟩)
  refine ⟨List.ofFn fun j => Splitting.eval atom (Ψ j), ?_, ?_, ?_⟩
  · refine publishedFrom_append Ψ₀ _ fun φ hφ => ?_
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hφ
    exact ⟨owner j, seenΨ j⟩
  · rw [List.length_ofFn]; exact hℓ
  · intro l hfun
    have mem : (fun z => hfun fun e => (Γ l e).2 + ∑ a ∈ (Γ l e).1, atom a z) ∈
        Splitting.DL (Set.range fun e => Splitting.eval σ.val (entry (Γ l e))) := by
      intro ω ω' hr
      show hfun _ = hfun _
      congr 1
      funext e
      have : Splitting.eval σ.val (entry (Γ l e)) ω = Splitting.eval σ.val (entry (Γ l e)) ω' :=
        hr _ ⟨e, rfl⟩
      rw [eval_entry, eval_entry] at this
      exact this
    obtain ⟨part, hpart, hsum⟩ := mem_iSup_sum _ (hincl l mem)
    refine ⟨part, fun p z z' hV hΨ => ?_, fun z => by rw [hsum]; simp [Finset.sum_apply]⟩
    refine hpart p z z' ⟨(viewMap_eq view Ψ₀ p z z').mpr
      ⟨hV, fun ψ hψ => hΨ ψ (List.mem_append_right _ hψ)⟩, ?_⟩
    rintro f ⟨j, rfl⟩
    exact hΨ _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩))

/-! ## Lemma 4.5: from the model of `NC1Referee4` to the model of `NC1Splitting` -/

/-- `𝒟(α)` of `NC1Referee4` lies in `𝒟(S)` of `NC1Splitting` when the functions in `S`
determine `α`. -/
theorem det_le_DL {Ω A : Type} (α : Ω → A) (S : Set (Ω → Bit))
    (h : ∀ ω ω', (∀ f ∈ S, f ω = f ω') → α ω = α ω') :
    Referee4.Det α ≤ Splitting.DL S := by
  rintro φ ⟨f, hf⟩ ω ω' hr
  rw [hf ω, hf ω', h ω ω' hr]

/-- `𝒟(S)` of `NC1Splitting` lies in `𝒟(α)` of `NC1Referee4` when `α` determines the
functions in `S`. -/
theorem DL_le_det {Ω A : Type} (α : Ω → A) (S : Set (Ω → Bit))
    (h : ∀ ω ω', α ω = α ω' → ∀ f ∈ S, f ω = f ω') :
    Splitting.DL S ≤ Referee4.Det α := by
  intro φ hφ
  classical
  refine ⟨fun a => if e : ∃ ω, α ω = a then φ e.choose else 0, fun ω => ?_⟩
  have e : ∃ ω', α ω' = α ω := ⟨ω, rfl⟩
  show φ ω = if e : ∃ ω', α ω' = α ω then φ e.choose else 0
  rw [dif_pos e]
  exact hφ ω e.choose (h _ _ e.choose_spec.symm)

/-- **The inclusion (4.1) in the form of `NC1Splitting`**, from Lemma 4.4 as proved in
`NC1Referee4` (`Referee4.divide`), for two bilinear `g`-reducing maps given by their
coefficients. -/
theorem refereeIdentity_of_reducing {I K O O' : Type} [Fintype I] [Fintype K] [Fintype O]
    [Fintype O'] (b : O → I → (K × I) → Bit) (b' : O' → I → (I ⊕ O) → Bit) {g l : ℕ}
    (hg : 1 ≤ g) (hl : 1 ≤ l)
    (hred : Referee4.Reducing (fun (x : I → Bit) (y : K × I → Bit) (o : O) =>
      ∑ i, ∑ p, b o i p * x i * y p) g)
    (hred' : Referee4.Reducing (fun (x : I → Bit) (y : I ⊕ O → Bit) (o : O') =>
      ∑ i, ∑ p, b' o i p * x i * y p) g)
    (hk : 18 * g ^ 2 * l ^ 2 ≤ Fintype.card K)
    (hJ : Fintype.card K * Fintype.card I < 2 ^ l)
    (hIO : Fintype.card I + Fintype.card O < 2 ^ l) :
    Splitting.RefereeIdentity b b' := by
  classical
  intro Ω _ x y w ws
  have key := Referee4.divide
    (fun (x : I → Bit) (y : K × I → Bit) (o : O) => ∑ i, ∑ p, b o i p * x i * y p)
    (fun (x : I → Bit) (y : I ⊕ O → Bit) (o : O') => ∑ i, ∑ p, b' o i p * x i * y p)
    (fun ω i => x i ω) (fun ω k j => y k j ω) (fun ω o => w o ω) (fun ω k o => ws k o ω)
    b (fun _ _ _ => rfl) hg hl hred hred' hk hJ hIO
  have hz : ∀ ω o, Referee4.zeta
      (fun (x : I → Bit) (y : K × I → Bit) (o : O) => ∑ i, ∑ p, b o i p * x i * y p)
      (fun ω i => x i ω) (fun ω k j => y k j ω) (fun ω o => w o ω) ω o =
      (w o + Splitting.bilF b x (fun kj : K × I => y kj.1 kj.2) o) ω := by
    intro ω o
    simp [Referee4.zeta, Referee4.flat, Splitting.bilF, Finset.sum_apply, mul_assoc]
  have hzs : ∀ ω k o', Referee4.zetas
      (fun (x : I → Bit) (y : I ⊕ O → Bit) (o : O') => ∑ i, ∑ p, b' o i p * x i * y p)
      (fun ω i => x i ω) (fun ω k j => y k j ω) (fun ω o => w o ω) (fun ω k o => ws k o ω)
      ω k o' = (ws k o' + Splitting.bilF b' (y k) (Sum.elim x w) o') ω := by
    intro ω k o'
    have hu : ∀ q : I ⊕ O, Referee4.ups (fun ω i => x i ω) (fun ω o => w o ω) ω q =
        Sum.elim x w q ω := by
      intro q; cases q <;> rfl
    simp [Referee4.zetas, hu, Splitting.bilF, Finset.sum_apply, mul_assoc]
  refine le_trans (DL_le_det (fun ω => ((fun i => x i ω), (fun k j => y k j ω))) _ ?_)
    (le_trans key (sup_le_sup (det_le_DL _ _ ?_) (iSup_mono fun i => det_le_DL _ _ ?_)))
  · rintro ω ω' h f (⟨i, rfl⟩ | ⟨k, j, rfl⟩)
    · exact congrFun (congrArg Prod.fst h) i
    · exact congrFun (congrFun (congrArg Prod.snd h) k) j
  · intro ω ω' hr
    refine Prod.ext (funext fun k => funext fun j => ?_)
      (Prod.ext (funext fun o => ?_) (funext fun k => funext fun o' => ?_))
    · exact hr _ (Or.inl (Or.inl ⟨k, j, rfl⟩))
    · exact (hz ω o).trans ((hr _ (Or.inl (Or.inr ⟨o, rfl⟩))).trans (hz ω' o).symm)
    · exact (hzs ω k o').trans ((hr _ (Or.inr ⟨k, o', rfl⟩)).trans (hzs ω' k o').symm)
  · intro ω ω' hr
    refine Prod.ext (funext fun i' => ?_) (Prod.ext (funext fun o => ?_)
      (Prod.ext (funext fun k => funext fun o' => ?_) (funext fun k => funext fun j => ?_)))
    · exact hr _ (Or.inl (Or.inl (Or.inl ⟨i', rfl⟩)))
    · exact hr _ (Or.inl (Or.inl (Or.inr ⟨o, rfl⟩)))
    · exact hr _ (Or.inl (Or.inr ⟨k, o', rfl⟩))
    · exact hr _ (Or.inr ⟨k.1, j, k.2, rfl⟩)

/-- **The first sentence of the proof of Lemma 4.5** (lines 730-735), as a proposition:
"For every `λ₀ ≤ n⁴` we can use a `g`-reducing map on two strings of length at most `λ₀`
with at most `λ₀ δ` outputs, for common `g, δ = n^{o(1)}`." The maps are bilinear and given
by their coefficients. The index sets are arbitrary finite types with at most `λ₀` elements,
and only `λ₀ ≥ 1` is asked for.
`n^{o(1)}` is rendered as: for every `ε > 0`, at most `n^ε` for all large `n`. -/
def ReducingMaps : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ g δ : ℕ, 1 ≤ g ∧ (g : ℝ) ≤ (n : ℝ) ^ ε ∧
    (δ : ℝ) ≤ (n : ℝ) ^ ε ∧
    ∀ N, 1 ≤ N → N ≤ n ^ 4 → ∀ (I J : Type) [Fintype I] [Fintype J],
      Fintype.card I ≤ N → Fintype.card J ≤ N →
      ∃ (O : Type) (_ : Fintype O) (b : O → I → J → Bit),
        Referee4.Reducing (fun (x : I → Bit) (y : J → Bit) (o : O) =>
          ∑ i, ∑ j, b o i j * x i * y j) g ∧
        Fintype.card O ≤ δ * N

/-- `18 l² = n^{o(1)}` for `l = ⌊log₂ n⁴⌋ + 1`. -/
theorem log_sq_le (η : ℝ) (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 18 * ((Nat.log 2 (n ^ 4) : ℝ) + 1) ^ 2 ≤ (n : ℝ) ^ η := by
  have lo := (isLittleO_log_rpow_atTop (half_pos hη)).bound (show (0 : ℝ) < 1 / 100 by norm_num)
  obtain ⟨n₁, h₁⟩ := Filter.eventually_atTop.mp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually lo)
  obtain ⟨n₂, h₂⟩ := Splitting.ev_pow 10 (η / 2) (half_pos hη)
  refine ⟨max (max n₁ n₂) 1, fun n hn => ?_⟩
  have hn1 : n₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : n₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn3
  have hlog := h₁ n hn1
  have hG := h₂ n hn2
  have G0 : 0 ≤ (n : ℝ) ^ (η / 2) := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_of_nonneg (Real.log_nonneg n1), Real.norm_of_nonneg G0] at hlog
  have hL : (Nat.log 2 (n ^ 4) : ℝ) ≤ 8 * Real.log n := by
    have p : 2 ^ Nat.log 2 (n ^ 4) ≤ n ^ 4 := Nat.pow_log_le_self 2 (by positivity)
    have p' : ((2 : ℝ) ^ Nat.log 2 (n ^ 4)) ≤ (n : ℝ) ^ 4 := by exact_mod_cast p
    have q := Real.log_le_log (by positivity) p'
    rw [Real.log_pow, Real.log_pow] at q
    have l2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have L0 : (0 : ℝ) ≤ Nat.log 2 (n ^ 4) := Nat.cast_nonneg _
    push_cast at q
    nlinarith
  have e : (n : ℝ) ^ η = (n : ℝ) ^ (η / 2) * (n : ℝ) ^ (η / 2) := by
    rw [← Real.rpow_add (by linarith)]
    congr 1
    ring
  rw [e]
  have L0 : (0 : ℝ) ≤ Nat.log 2 (n ^ 4) := Nat.cast_nonneg _
  have b : (Nat.log 2 (n ^ 4) : ℝ) + 1 ≤ 18 / 100 * (n : ℝ) ^ (η / 2) := by linarith
  have sq := mul_self_le_mul_self (by linarith) b
  nlinarith

/-- **Lemma 4.5 in the form of `NC1Splitting`** from the reducing maps: the choice
`l = ⌊log₂ n⁴⌋ + 1`, `k = 18 g² l²` of the paper, the maps used first at `λ₀ = kλ` and then at
`λ₀ = λ + |O| ≤ λ(1 + δk)`, and the check that all bounds are `n^{o(1)}` and both lengths
are at most `n⁴`. -/
theorem refereeLemma_of_maps (h : ReducingMaps) : Splitting.RefereeLemma := by
  intro ε hε
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = min ε 1 / 8 := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηdef]; exact div_pos (lt_min hε one_pos) (by norm_num)
  have η8 : 8 * η ≤ ε := by rw [hηdef]; linarith [min_le_left ε 1]
  have η1 : 8 * η ≤ 1 := by rw [hηdef]; linarith [min_le_right ε 1]
  obtain ⟨n₁, h₁⟩ := h η hη
  obtain ⟨n₂, h₂⟩ := log_sq_le η hη
  obtain ⟨n₃, h₃⟩ := Splitting.ev_pow 2 η hη
  refine ⟨max (max n₁ n₂) (max n₃ 2), fun n hn I _ hI1 hI2 => ?_⟩
  have hn1 : n₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : n₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : n₃ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have n2 : 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  obtain ⟨g, δ, hg, hgG, hδG, maps⟩ := h₁ n hn1
  have nR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have n0 : (0 : ℝ) ≤ n := by linarith
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = (n : ℝ) ^ η := ⟨_, rfl⟩
  rw [← hG] at hgG hδG
  have G2 : 2 ≤ G := by rw [hG]; exact h₃ n hn3
  have G1 : 1 ≤ G := by linarith
  have G8 : G ^ 8 = (n : ℝ) ^ (8 * η) := by
    rw [hG, ← Real.rpow_natCast, ← Real.rpow_mul n0]
    congr 1
    push_cast
    ring
  have G8n : G ^ 8 ≤ n := by
    rw [G8]
    calc (n : ℝ) ^ (8 * η) ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le nR η1
      _ = n := Real.rpow_one _
  have G8ε : G ^ 8 ≤ (n : ℝ) ^ ε := by
    rw [G8]; exact Real.rpow_le_rpow_of_exponent_le nR η8
  have Gle : ∀ j : ℕ, j ≤ 8 → G ^ j ≤ G ^ 8 := fun j hj => pow_le_pow_right₀ G1 hj
  obtain ⟨l, hl⟩ : ∃ l, l = Nat.log 2 (n ^ 4) + 1 := ⟨_, rfl⟩
  have l1 : 1 ≤ l := by omega
  have hlG : 18 * (l : ℝ) ^ 2 ≤ G := by
    have := h₂ n hn2
    rw [hl, hG]; push_cast; exact this
  have big : n ^ 4 < 2 ^ l := by
    rw [hl]; exact Nat.lt_pow_succ_log_self (by norm_num) _
  obtain ⟨k, hk⟩ : ∃ k, k = 18 * g ^ 2 * l ^ 2 := ⟨_, rfl⟩
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = Fintype.card I := ⟨_, rfl⟩
  rw [← hlam] at hI1 hI2
  have g0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have δ0 : (0 : ℝ) ≤ δ := Nat.cast_nonneg _
  have kR : (k : ℝ) ≤ G ^ 3 := by
    calc (k : ℝ) = (18 * (l : ℝ) ^ 2) * (g : ℝ) ^ 2 := by rw [hk]; push_cast; ring
      _ ≤ G * G ^ 2 := mul_le_mul hlG (pow_le_pow_left₀ g0 hgG 2) (by positivity) (by linarith)
      _ = G ^ 3 := by ring
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have δkR : (δ : ℝ) * k ≤ G ^ 4 := by
    calc (δ : ℝ) * k ≤ G * G ^ 3 := mul_le_mul hδG kR k0 (by linarith)
      _ = G ^ 4 := by ring
  have k1 : 1 ≤ k := by
    rw [hk]
    have : 0 < g ^ 2 * l ^ 2 := by positivity
    nlinarith
  have kn : k ≤ n := by
    have : (k : ℝ) ≤ n := le_trans kR (le_trans (Gle 3 (by norm_num)) G8n)
    exact_mod_cast this
  have δkn : δ * k ≤ n := by
    have : ((δ * k : ℕ) : ℝ) ≤ n := by
      push_cast; exact le_trans δkR (le_trans (Gle 4 (by norm_num)) G8n)
    exact_mod_cast this
  have N1 : k * lam ≤ n ^ 4 := by
    calc k * lam ≤ n * n ^ 2 := Nat.mul_le_mul kn hI2
      _ = n ^ 3 := by ring
      _ ≤ n ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have N2 : lam * (1 + δ * k) ≤ n ^ 4 := by
    have : 1 + δ * k ≤ n ^ 2 := by nlinarith
    calc lam * (1 + δ * k) ≤ n ^ 2 * n ^ 2 := Nat.mul_le_mul hI2 this
      _ = n ^ 4 := by ring
  obtain ⟨O, fO, b, hred, hO⟩ := maps (k * lam) (Nat.mul_pos k1 hI1) N1 I (Fin k × I)
    (by rw [← hlam]; exact Nat.le_mul_of_pos_left _ k1)
    (by rw [Fintype.card_prod, Fintype.card_fin, ← hlam])
  have cIO : Fintype.card (I ⊕ O) ≤ lam * (1 + δ * k) := by
    rw [Fintype.card_sum, ← hlam]
    have : lam * (1 + δ * k) = lam + δ * (k * lam) := by ring
    omega
  obtain ⟨O', fO', b', hred', hO'⟩ := maps (lam * (1 + δ * k))
    (Nat.mul_pos hI1 (by omega)) N2 I (I ⊕ O)
    (by rw [← hlam]; exact Nat.le_mul_of_pos_right _ (by omega)) cIO
  have lamR0 : (0 : ℝ) ≤ lam := Nat.cast_nonneg _
  refine ⟨Fin k, O, O', inferInstance, fO, fO', b, b', ?_, ?_, ?_,
    refereeIdentity_of_reducing b b' hg l1 hred hred' ?_ ?_ ?_⟩
  · rw [Fintype.card_fin]
    exact le_trans kR (le_trans (Gle 3 (by norm_num)) G8ε)
  · rw [← hlam]
    calc (Fintype.card O : ℝ) ≤ ((δ * (k * lam) : ℕ) : ℝ) := by exact_mod_cast hO
      _ = (δ * k) * lam := by push_cast; ring
      _ ≤ G ^ 4 * lam := mul_le_mul_of_nonneg_right δkR lamR0
      _ ≤ (n : ℝ) ^ ε * lam :=
        mul_le_mul_of_nonneg_right (le_trans (Gle 4 (by norm_num)) G8ε) lamR0
      _ = lam * (n : ℝ) ^ ε := mul_comm _ _
  · rw [← hlam]
    have G4 : (1 : ℝ) ≤ G ^ 4 := one_le_pow₀ G1
    have s : (δ : ℝ) * (1 + δ * k) ≤ G ^ 6 := by
      calc (δ : ℝ) * (1 + δ * k) ≤ G * (1 + G ^ 4) :=
            mul_le_mul hδG (by linarith) (by nlinarith) (by linarith)
        _ ≤ G * (G * G ^ 4) := by
            apply mul_le_mul_of_nonneg_left _ (by linarith)
            nlinarith
        _ = G ^ 6 := by ring
    calc (Fintype.card O' : ℝ) ≤ ((δ * (lam * (1 + δ * k)) : ℕ) : ℝ) := by exact_mod_cast hO'
      _ = (δ * (1 + δ * k)) * lam := by push_cast; ring
      _ ≤ G ^ 6 * lam := mul_le_mul_of_nonneg_right s lamR0
      _ ≤ (n : ℝ) ^ ε * lam :=
        mul_le_mul_of_nonneg_right (le_trans (Gle 6 (by norm_num)) G8ε) lamR0
      _ = lam * (n : ℝ) ^ ε := mul_comm _ _
  · rw [Fintype.card_fin, hk]
  · rw [Fintype.card_fin, ← hlam]; omega
  · have : Fintype.card I + Fintype.card O ≤ lam * (1 + δ * k) := by
      rw [← Fintype.card_sum]; exact cIO
    omega

/-! ## Lemma 4.2 gives the reducing maps -/

/-- **Statement of Lemma 4.2 (Short exposing maps)**, lines 529-532. Not proved.
"For each sufficiently large `λ₀` there is a `γ`-exposing map on two `λ₀`-bit inputs with
`λ₀^{1+o(1)}` output bits and `γ = λ₀^{o(1)}`." The map is bilinear (Definition 4.1) and given
by its coefficients; `γ` is an integer `≥ 1`; the `o(1)` are rendered as: for every `ε > 0`
the bounds `λ₀^ε` and `λ₀^{1+ε}` hold for all large `λ₀`. -/
def ShortLemma : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℕ, ∀ N ≥ L₀,
    ∃ (γ : ℕ) (O : Type) (_ : Fintype O) (b : O → Fin N → Fin N → Bit),
      1 ≤ γ ∧ (γ : ℝ) ≤ (N : ℝ) ^ ε ∧ (Fintype.card O : ℝ) ≤ (N : ℝ) ^ (1 + ε) ∧
      Referee4.Exposing (fun (x : Fin N → Bit) (y : Fin N → Bit) (o : O) =>
        ∑ i, ∑ j, b o i j * x i * y j) γ

theorem sum_extend {α β : Type} [Fintype α] [Fintype β] (e : α ↪ β) (x : α → Bit)
    (f : β → Bit) : ∑ c, f c * Function.extend e x 0 c = ∑ a, f (e a) * x a := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [e.injective.extend_apply]
  · intro c _ hc
    rw [Function.extend_apply', Pi.zero_apply, mul_zero]
    rintro ⟨a, rfl⟩
    exact hc (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩)

/-- Restricting a bilinear map to subsets of the inputs ("both properties survive
restricting `I, J` to subsets", line 525) is again bilinear, with the restricted coefficients. -/
theorem bil_restrict {N : ℕ} {O I J : Type} [Fintype I] [Fintype J]
    (b : O → Fin N → Fin N → Bit) (eI : I ↪ Fin N) (eJ : J ↪ Fin N) :
    (fun (x : I → Bit) (y : J → Bit) (o : O) =>
        ∑ i, ∑ j, b o i j * Function.extend eI x 0 i * Function.extend eJ y 0 j) =
      fun (x : I → Bit) (y : J → Bit) (o : O) => ∑ i, ∑ j, b o (eI i) (eJ j) * x i * y j := by
  funext x y o
  have inner : ∀ a : Fin N, ∑ c, b o a c * Function.extend eI x 0 a * Function.extend eJ y 0 c =
      ∑ j, b o a (eJ j) * Function.extend eI x 0 a * y j :=
    fun a => sum_extend eJ y fun c => b o a c * Function.extend eI x 0 a
  simp_rw [inner]
  rw [Finset.sum_comm]
  rw [Finset.sum_comm (f := fun i j => b o (eI i) (eJ j) * x i * y j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := sum_extend eI x fun a => b o a (eJ j) * y j
  calc ∑ a, b o a (eJ j) * Function.extend eI x 0 a * y j
      = ∑ a, b o a (eJ j) * y j * Function.extend eI x 0 a :=
        Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ i, b o (eI i) (eJ j) * y j * x i := this
    _ = ∑ i, b o (eI i) (eJ j) * x i * y j := Finset.sum_congr rfl fun i _ => by ring

/-- A `γ`-exposing bilinear map on two `N`-bit inputs gives a `32γ'`-reducing bilinear map
on any index sets with at most `N` elements, with the same outputs, for any `γ' ≥ γ`. This is
Lemma 4.3 together with the remarks at lines 525-527. -/
theorem reducing_of_exposing {N : ℕ} {O I J : Type} [Fintype I] [Fintype J]
    (b : O → Fin N → Fin N → Bit) {γ γ' : ℕ} (hγ : 1 ≤ γ) (le : γ ≤ γ')
    (h : Referee4.Exposing (fun (x : Fin N → Bit) (y : Fin N → Bit) (o : O) =>
      ∑ i, ∑ j, b o i j * x i * y j) γ)
    (hI : Fintype.card I ≤ N) (hJ : Fintype.card J ≤ N) :
    ∃ b' : O → I → J → Bit, Referee4.Reducing (fun (x : I → Bit) (y : J → Bit) (o : O) =>
      ∑ i, ∑ j, b' o i j * x i * y j) (32 * γ') := by
  classical
  obtain ⟨eI⟩ := Function.Embedding.nonempty_of_card_le (α := I) (β := Fin N)
    (by rw [Fintype.card_fin]; exact hI)
  obtain ⟨eJ⟩ := Function.Embedding.nonempty_of_card_le (α := J) (β := Fin N)
    (by rw [Fintype.card_fin]; exact hJ)
  refine ⟨fun o i j => b o (eI i) (eJ j), ?_⟩
  have r := h.restrict eI eJ
  rw [bil_restrict b eI eJ] at r
  exact (r.mono_gamma hγ le).reducing (le_trans hγ le)

/-- **Lemma 4.2 gives the reducing maps used for Lemma 4.5** (lines 730-735): the running
maximum of `γ` up to `n⁴`, and bounded lengths padded to a fixed length. -/
theorem maps_of_short (h : ShortLemma) : ReducingMaps := by
  intro ε hε
  obtain ⟨L₀, hL₀⟩ := h (ε / 8) (by positivity)
  obtain ⟨L, hL⟩ : ∃ L, L = max L₀ 1 := ⟨_, rfl⟩
  have LL₀ : L₀ ≤ L := by rw [hL]; exact le_max_left _ _
  obtain ⟨γ₀, O₀, fO₀, b₀, hγ₀, -, -, hexp₀⟩ := hL₀ L LL₀
  obtain ⟨n₁, h₁⟩ := Splitting.ev_pow (max 32 γ₀) (ε / 2) (by positivity)
  obtain ⟨n₂, h₂⟩ := Splitting.ev_pow (Fintype.card O₀) ε hε
  refine ⟨max (max n₁ n₂) 1, fun n hn => ?_⟩
  have hn1 : n₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : n₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have nR : (1 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
  have n0 : (0 : ℝ) ≤ n := by linarith
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = (n : ℝ) ^ (ε / 2) := ⟨_, rfl⟩
  have G32 : 32 ≤ G := by rw [hG]; exact le_trans (le_max_left _ _) (h₁ n hn1)
  have Gγ : (γ₀ : ℝ) ≤ G := by rw [hG]; exact le_trans (le_max_right _ _) (h₁ n hn1)
  have GG : G * G = (n : ℝ) ^ ε := by
    rw [hG, ← Real.rpow_add (by linarith)]
    congr 1
    ring
  have G0 : 0 ≤ G := by linarith
  have fl : ((⌊G⌋₊ : ℕ) : ℝ) ≤ G := Nat.floor_le G0
  have γstar : γ₀ ≤ ⌊G⌋₊ := Nat.le_floor Gγ
  have ce : ((⌈G⌉₊ : ℕ) : ℝ) ≤ G + 1 := (Nat.ceil_lt_add_one G0).le
  refine ⟨32 * ⌊G⌋₊, max ⌈G⌉₊ (Fintype.card O₀), by omega, ?_, ?_, ?_⟩
  · rw [← GG]; push_cast; nlinarith
  · rw [← GG, Nat.cast_max]
    refine max_le (by nlinarith) ?_
    rw [GG]; exact h₂ n hn2
  · intro N hN1 hN4 I J _ _ hI hJ
    by_cases small : N < L
    · obtain ⟨b', hb'⟩ := reducing_of_exposing b₀ hγ₀ γstar hexp₀ (le_trans hI small.le)
        (le_trans hJ small.le)
      refine ⟨O₀, fO₀, b', hb', ?_⟩
      calc Fintype.card O₀ ≤ max ⌈G⌉₊ (Fintype.card O₀) := le_max_right _ _
        _ ≤ max ⌈G⌉₊ (Fintype.card O₀) * N := Nat.le_mul_of_pos_right _ hN1
    · have hNL : L₀ ≤ N := le_trans LL₀ (by omega)
      obtain ⟨γ, O, fO, b, hγ, hγN, hON, hexp⟩ := hL₀ N hNL
      have NR : (N : ℝ) ≤ (n : ℝ) ^ (4 : ℝ) := by
        rw [show ((4 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact_mod_cast hN4
      have N0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      have Npow : (N : ℝ) ^ (ε / 8) ≤ G := by
        calc (N : ℝ) ^ (ε / 8) ≤ ((n : ℝ) ^ (4 : ℝ)) ^ (ε / 8) :=
              Real.rpow_le_rpow N0 NR (by positivity)
          _ = G := by
              rw [hG, ← Real.rpow_mul n0]
              congr 1
              ring
      have γle : γ ≤ ⌊G⌋₊ := Nat.le_floor (le_trans hγN Npow)
      obtain ⟨b', hb'⟩ := reducing_of_exposing b hγ γle hexp hI hJ
      refine ⟨O, fO, b', hb', ?_⟩
      have N1R : (0 : ℝ) < N := by exact_mod_cast hN1
      have : (Fintype.card O : ℝ) ≤ ((max ⌈G⌉₊ (Fintype.card O₀) * N : ℕ) : ℝ) := by
        calc (Fintype.card O : ℝ) ≤ (N : ℝ) ^ (1 + ε / 8) := hON
          _ = N * (N : ℝ) ^ (ε / 8) := by rw [Real.rpow_add N1R, Real.rpow_one]
          _ ≤ N * G := mul_le_mul_of_nonneg_left Npow N0
          _ ≤ N * ((⌈G⌉₊ : ℕ) : ℝ) := mul_le_mul_of_nonneg_left (Nat.le_ceil G) N0
          _ ≤ N * ((max ⌈G⌉₊ (Fintype.card O₀) : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast le_max_left _ _) N0
          _ = ((max ⌈G⌉₊ (Fintype.card O₀) * N : ℕ) : ℝ) := by push_cast; ring
      exact_mod_cast this

/-! ## The chain -/

/-- Lemma 4.2 implies Lemma 4.5, in the form used by Lemma 5.1. -/
theorem refereeLemma_of_short (h : ShortLemma) : Splitting.RefereeLemma :=
  refereeLemma_of_maps (maps_of_short h)

/-- Lemma 4.2 implies Lemma 5.1, in the form used by Proposition 7.1. -/
theorem splitLemma_of_short (h : ShortLemma) : Level.SplitLemma :=
  splitLemma_of_splitting (Splitting.simultaneous_splitting (refereeLemma_of_short h))

/-- **Lemma 2.1 from Lemma 4.2 and the inductive step of Proposition 7.1.** These are the
two statements of Sections 3-7 that are not proved in Lean. Everything between them is:
Lemma 4.3 and Lemma 4.4 (`NC1Referee4`), Lemma 4.5 (this file), Lemma 5.1 (`NC1Splitting`),
the base of Proposition 7.1 and the passage from Proposition 7.1 to Lemma 2.1 (`NC1Level`). -/
theorem lemmaA_of_short_and_step (short : ShortLemma) (step : Level.LevelStep) : Level.LemmaA :=
  Level.lemmaA_of_step (splitLemma_of_short short) step

/-! ## Lemma 2.1 as the hypothesis `protocol` of the skeleton of Section 2.3 -/

/-- The objects of Section 2.3 with the protocol side made concrete. For the input `1^h`
there are `n = nOf h` address bits and `C h` columns. A labeling is a tuple of columns
`{0,1}^n → {0,1}`. The machine guesses one protocol tree of depth `⌊√n⌋` per column, for the
blocks `I h` (Step 2). A labeling is shallow if every column is computed by a fan-in-two
formula of depth at most `a log n` (display (2.1)). Which labelings are valid, and the
language, stay abstract. -/
def protoSetup (a : ℕ) (nOf C : ℕ → ℕ)
    (I : ∀ h, Level.Blocks (nOf h) (2 ^ (Nat.log 2 (nOf h) / 32)))
    (valid : ∀ h, (Fin (C h) → Cube (nOf h) → Bool) → Prop) (yes : ℕ → Prop) :
    Elementary.Setup where
  Label h := Fin (C h) → Cube (nOf h) → Bool
  Guess h := Fin (C h) → Level.PTree (I h) (Nat.sqrt (nOf h))
  valid := valid
  shallow h w := ∀ j, ∃ φ : Formula (nOf h), 2 ^ φ.depth ≤ nOf h ^ a ∧ ∀ z, φ.eval z = w j z
  table _ P := fun j => (P j).eval
  yes := yes

/-- **Lemma 2.1 gives the hypothesis `protocol`**: for all large `h`, every shallow labeling
is the labeling computed by some guess of protocol trees. -/
theorem protocol_of_lemmaA (A : Level.LemmaA) (a : ℕ) (ha : 1 ≤ a) (nOf C : ℕ → ℕ)
    (I : ∀ h, Level.Blocks (nOf h) (2 ^ (Nat.log 2 (nOf h) / 32)))
    (valid : ∀ h, (Fin (C h) → Cube (nOf h) → Bool) → Prop) (yes : ℕ → Prop)
    (grow : ∀ n₀, ∃ H, ∀ h ≥ H, n₀ ≤ nOf h) :
    ∃ H, ∀ h ≥ H, ∀ w, (protoSetup a nOf C I valid yes).shallow h w →
      ∃ P, (protoSetup a nOf C I valid yes).table h P = w := by
  obtain ⟨n₀, hn₀⟩ := A a ha
  obtain ⟨H, hH⟩ := grow n₀
  refine ⟨H, fun h hh w sh => ?_⟩
  have : ∀ j, ∃ T : Level.PTree (I h) (Nat.sqrt (nOf h)), ∀ z, T.eval z = w j z := by
    intro j
    obtain ⟨φ, hd, hφ⟩ := sh j
    obtain ⟨T, hT⟩ := hn₀ (nOf h) (hH h hh) (I h) φ hd
    exact ⟨T, fun z => (hT z).trans (hφ z)⟩
  choose P hP using this
  exact ⟨P, funext fun j => funext fun z => hP j z⟩

/-- **The proof of Theorem 1.1 with Sections 3-7 reduced to two statements.** A contradiction
follows from:

* `short`: Lemma 4.2 (not proved in Lean);
* `step`: the inductive step of Proposition 7.1 (not proved in Lean);
* `encode`: Lemma 2.5, the diagonal language is the existence of a valid labeling;
* `easy`: Step 1, which is where `NEXP ⊆ NC¹/poly` and Lemma 2.4 enter: for large `h` in the
  language some valid labeling has all columns of depth at most `a log n`;
* `machine`: Steps 2-3: some machine accepts exactly when some guess of protocol trees gives a
  valid labeling, within time `2^{n - 2⌈log n⌉²} n^c`, `n = h + c₁`. Lemma 2.2 and the counting
  identity of Step 2 are what the paper uses to build this machine; that construction is not
  formalized.

The language is the diagonal language of `NC1Classical`, for an abstract machine model. -/
theorem contradiction (short : ShortLemma) (step : Level.LevelStep) (M : Hierarchy.Model)
    (a : ℕ) (ha : 1 ≤ a) (nOf C : ℕ → ℕ)
    (I : ∀ h, Level.Blocks (nOf h) (2 ^ (Nat.log 2 (nOf h) / 32)))
    (valid : ∀ h, (Fin (C h) → Cube (nOf h) → Bool) → Prop)
    (grow : ∀ n₀, ∃ H, ∀ h ≥ H, n₀ ≤ nOf h)
    (encode : ∀ h, Hierarchy.diag M h ↔ ∃ w, valid h w)
    (easy : ∃ H, ∀ h ≥ H, Hierarchy.diag M h → ∃ w, valid h w ∧
      ∀ j, ∃ φ : Formula (nOf h), 2 ^ φ.depth ≤ nOf h ^ a ∧ ∀ z, φ.eval z = w j z)
    (machine : ∃ m c₁ c, ∀ h,
      (M.accepts m h ↔ ∃ P : Fin (C h) → Level.PTree (I h) (Nat.sqrt (nOf h)),
        valid h fun j => (P j).eval) ∧
      M.halts m h ⌊(2 : ℚ) ^ (((h + c₁ : ℕ) : ℤ) - 2 * (Nat.clog 2 (h + c₁) : ℤ) ^ 2) *
        ((h + c₁ : ℕ) : ℚ) ^ c⌋₊) : False :=
  Skeleton.theorem_one M (protoSetup a nOf C I valid (Hierarchy.diag M)) (fun _ => Iff.rfl)
    encode easy
    (protocol_of_lemmaA (lemmaA_of_short_and_step short step) a ha nOf C I valid _ grow)
    machine

end Bridge
end NC1
end

#print axioms NC1.Bridge.splitLemma_of_splitting
#print axioms NC1.Bridge.refereeIdentity_of_reducing
#print axioms NC1.Bridge.refereeLemma_of_maps
#print axioms NC1.Bridge.maps_of_short
#print axioms NC1.Bridge.lemmaA_of_short_and_step
#print axioms NC1.Bridge.contradiction
