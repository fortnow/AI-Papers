import CircuitsOverSets.Mul

/-!
# Tagged systems (Section 4)

A tuple `x` indexed by a set `T` of tags `< M` is coded by `enc M T x = ∑ τ ∈ T, 2^(M·x τ + τ)`.
`System.formula` is the formula `F_S` of Proposition 10 and `System.mem_formula` is that
proposition: the value of `F_S` is the set of codes of solutions.
-/

namespace Circ

open Formula

/-- The code of the tuple `x` restricted to the tag set `T`. -/
def enc (M : ℕ) (T : Finset ℕ) (x : ℕ → ℕ) : ℕ := ∑ τ ∈ T, 2 ^ (M * x τ + τ)

theorem enc_congr {M : ℕ} {T : Finset ℕ} {x y : ℕ → ℕ} (h : ∀ τ ∈ T, x τ = y τ) :
    enc M T x = enc M T y :=
  Finset.sum_congr rfl fun τ hτ => by rw [h τ hτ]

theorem enc_list {M : ℕ} {L : List ℕ} (hL : L.Nodup) (x : ℕ → ℕ) :
    enc M L.toFinset x = (L.map fun τ => 2 ^ (M * x τ + τ)).sum :=
  List.sum_toFinset _ hL

theorem enc_split {M : ℕ} {T J : Finset ℕ} (hJ : J ⊆ T) (x : ℕ → ℕ) :
    enc M T x = enc M J x + enc M (T \ J) x := by
  unfold enc
  rw [add_comm, Finset.sum_sdiff hJ]

theorem tag_unique {M a b τ τ' : ℕ} (hτ : τ < M) (hτ' : τ' < M)
    (h : M * a + τ = M * b + τ') : τ = τ' ∧ a = b := by
  have h1 : (M * a + τ) % M = (M * b + τ') % M := by rw [h]
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hτ, Nat.mod_eq_of_lt hτ'] at h1
  subst h1
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega) (by omega : M * a = M * b)⟩

/-- A tuple is determined by its code (no two positions share a residue class). -/
theorem enc_inj {M : ℕ} {T : Finset ℕ} (hT : ∀ τ ∈ T, τ < M) {x y : ℕ → ℕ}
    (h : enc M T x = enc M T y) : ∀ τ ∈ T, x τ = y τ := by
  have img : ∀ z : ℕ → ℕ, enc M T z = ∑ i ∈ T.image (fun τ => M * z τ + τ), 2 ^ i := by
    intro z
    rw [Finset.sum_image]
    · rfl
    · intro a ha b hb hab
      exact (tag_unique (hT a ha) (hT b hb) hab).1
  rw [img x, img y] at h
  have him := Finset.geomSum_injective (le_refl 2) h
  intro τ hτ
  have hmem : M * x τ + τ ∈ T.image (fun τ => M * y τ + τ) := by
    rw [← him]; exact Finset.mem_image_of_mem _ hτ
  obtain ⟨τ', hτ', heq⟩ := Finset.mem_image.mp hmem
  obtain ⟨h1, h2⟩ := tag_unique (hT τ' hτ') (hT τ hτ) heq
  subst h1
  exact h2.symm

/-- `OneBit(L) = P_{τ₁} + ... + P_{τ_k}` -/
def fOneBit (M : ℕ) : List ℕ → Formula
  | [] => .const 0
  | τ :: L => .add (fP τ M) (fOneBit M L)

theorem mem_fOneBit {M : ℕ} (hM : 2 ≤ M) {L : List ℕ} (hL : L.Nodup) (hLM : ∀ τ ∈ L, τ < M)
    {n : ℕ} : n ∈ eval (fOneBit M L) ↔ ∃ x, n = enc M L.toFinset x := by
  induction L generalizing n with
  | nil => simp [fOneBit, enc]
  | cons τ L ih =>
    have hτL : τ ∉ L := (List.nodup_cons.mp hL).1
    have hL' : L.Nodup := (List.nodup_cons.mp hL).2
    have hLM' : ∀ σ ∈ L, σ < M := fun σ hσ => hLM σ (List.mem_cons_of_mem _ hσ)
    have hτM : τ < M := hLM τ List.mem_cons_self
    have hins : ∀ x, enc M (τ :: L).toFinset x = 2 ^ (M * x τ + τ) + enc M L.toFinset x := by
      intro x
      rw [List.toFinset_cons]
      unfold enc
      rw [Finset.sum_insert (by simpa using hτL)]
    simp only [fOneBit, mem_add, mem_fP hM hτM, ih hL' hLM']
    constructor
    · rintro ⟨a, ⟨q, rfl⟩, b, ⟨x, rfl⟩, rfl⟩
      refine ⟨Function.update x τ q, ?_⟩
      rw [hins, Function.update_self]
      congr 1
      apply enc_congr
      intro σ hσ
      have : σ ≠ τ := by
        rintro rfl; exact hτL (List.mem_toFinset.mp hσ)
      rw [Function.update_of_ne this]
    · rintro ⟨x, rfl⟩
      exact ⟨_, ⟨x τ, rfl⟩, _, ⟨x, rfl⟩, (hins x).symm⟩

/-- Lemma 7 (restriction). -/
theorem restriction {M : ℕ} {T J : Finset ℕ} (hJ : J ⊆ T) {P : ℕ → Prop}
    (hP : ∀ p, P p → ∃ y, p = enc M J y) (n : ℕ) :
    (∃ p, P p ∧ ∃ r, (∃ z, r = enc M (T \ J) z) ∧ p + r = n) ↔
      ∃ x, n = enc M T x ∧ P (enc M J x) := by
  constructor
  · rintro ⟨p, hp, r, ⟨z, rfl⟩, rfl⟩
    obtain ⟨y, rfl⟩ := hP p hp
    refine ⟨fun τ => if τ ∈ J then y τ else z τ, ?_, ?_⟩
    · rw [enc_split hJ]
      congr 1
      · exact enc_congr fun τ hτ => by simp [hτ]
      · exact enc_congr fun τ hτ => by simp [(Finset.mem_sdiff.mp hτ).2]
    · have : enc M J (fun τ => if τ ∈ J then y τ else z τ) = enc M J y :=
        enc_congr fun τ hτ => by simp [hτ]
      rw [this]; exact hp
  · rintro ⟨x, rfl, hp⟩
    exact ⟨_, hp, _, ⟨x, rfl⟩, (enc_split hJ x).symm⟩

/-- The four kinds of constraints of Definition 8. -/
inductive Constraint : Type
  | K (τ k : ℕ)
  | E (σ τ : ℕ)
  | A (t0 t1 t2 : ℕ)
  | G (θ : ℕ)

namespace Constraint

def tags : Constraint → List ℕ
  | K τ _ => [τ]
  | E σ τ => [σ, τ]
  | A t0 t1 t2 => [t0, t1, t2, t1 + t2 - t0]
  | G θ => [θ, θ + 5, θ + 7, θ + 12, θ + 35, θ + 40, θ + 42, θ + 47]

def WF (M : ℕ) : Constraint → Prop
  | K τ _ => τ < M
  | E σ τ => σ < τ ∧ τ < M
  | A t0 t1 t2 => t0 < t1 ∧ t0 < t2 ∧ t1 ≠ t2 ∧ t1 + t2 - t0 < M
  | G θ => θ + 47 < M

/-- The relation a constraint imposes on an assignment `x` of naturals to tags. -/
def Sat (M : ℕ) (x : ℕ → ℕ) : Constraint → Prop
  | K τ k => x τ = k
  | E σ τ => x σ = x τ
  | A t0 t1 t2 => x t0 = 0 ∧ x (t1 + t2 - t0) = x t1 + x t2
  | G θ => x θ = 0 ∧ (M * x (θ + 5) + 5).Prime ∧ (M * x (θ + 7) + 7).Prime ∧
      M * x (θ + 12) + 12 = (M * x (θ + 5) + 5) + (M * x (θ + 7) + 7) ∧
      M * x (θ + 35) + 35 = (M * x (θ + 5) + 5) * (M * x (θ + 7) + 7) ∧
      M * x (θ + 40) + 40 = (M * x (θ + 5) + 5) * (M * x (θ + 7) + 7) + (M * x (θ + 5) + 5) ∧
      M * x (θ + 42) + 42 = (M * x (θ + 5) + 5) * (M * x (θ + 7) + 7) + (M * x (θ + 7) + 7) ∧
      M * x (θ + 47) + 47 = (M * x (θ + 5) + 5) * (M * x (θ + 7) + 7) + (M * x (θ + 5) + 5)
        + (M * x (θ + 7) + 7)

/-- The pattern formula of Lemma 9. -/
def pat (M : ℕ) : Constraint → Formula
  | K τ k => .const (2 ^ (M * k + τ))
  | E σ τ => .mul (fP σ M) (.const (1 + 2 ^ (τ - σ)))
  | A t0 t1 t2 => .mul (.mul (.const (2 ^ t0)) (.add (fP (t1 - t0) M) (.const 1)))
      (.add (fP (t2 - t0) M) (.const 1))
  | G θ => .mul (.const (2 ^ θ)) (fMUL M)

theorem tags_nodup {M : ℕ} {c : Constraint} (h : c.WF M) : c.tags.Nodup := by
  cases c <;> simp only [tags, WF] at * <;>
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false,
      not_false_eq_true, and_true, not_or] <;> omega

theorem tags_lt {M : ℕ} {c : Constraint} (h : c.WF M) : ∀ τ ∈ c.tags, τ < M := by
  cases c <;> simp only [tags, WF, List.mem_cons, List.not_mem_nil, or_false] at * <;>
    intro τ hτ <;> omega

theorem sat_congr {M : ℕ} {c : Constraint} {x y : ℕ → ℕ} (h : ∀ τ ∈ c.tags, x τ = y τ) :
    c.Sat M x ↔ c.Sat M y := by
  cases c <;> simp only [tags, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at h <;> simp only [Sat]
  · rw [h]
  · rw [h.1, h.2]
  · rw [h.1, h.2.1, h.2.2.1, h.2.2.2]
  · rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2]

/-- Lemma 9: the value of the pattern formula is the set of codes of the assignments (to the
tags of the constraint) that satisfy it. -/
theorem mem_pat {M : ℕ} (hM : 48 ≤ M) {c : Constraint} (h : c.WF M) {n : ℕ} :
    n ∈ eval (c.pat M) ↔ ∃ x, n = enc M c.tags.toFinset x ∧ c.Sat M x := by
  have hnd := tags_nodup h
  simp only [enc_list hnd]
  cases c with
  | K τ k =>
    simp only [pat, mem_const, tags, Sat, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    constructor
    · rintro rfl; exact ⟨fun _ => k, rfl, rfl⟩
    · rintro ⟨x, rfl, rfl⟩; rfl
  | E σ τ =>
    obtain ⟨hστ, hτM⟩ := h
    obtain ⟨e, rfl⟩ : ∃ e, τ = σ + e := ⟨τ - σ, by omega⟩
    simp only [pat, mem_mul, mem_fP (show 2 ≤ M by omega) (show σ < M by omega), mem_const,
      tags, Sat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Nat.add_sub_cancel_left]
    constructor
    · rintro ⟨a, ⟨q, rfl⟩, b, rfl, rfl⟩
      exact ⟨fun _ => q, by ring, rfl⟩
    · rintro ⟨x, rfl, hx⟩
      exact ⟨_, ⟨x σ, rfl⟩, _, rfl, by rw [← hx]; ring⟩
  | A t0 t1 t2 =>
    obtain ⟨h1, h2, h12, h3⟩ := h
    obtain ⟨a, rfl⟩ : ∃ a, t1 = t0 + a := ⟨t1 - t0, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, t2 = t0 + b := ⟨t2 - t0, by omega⟩
    have e3 : t0 + a + (t0 + b) - t0 = t0 + a + b := by omega
    simp only [pat, mem_mul, mem_add, mem_const, tags, Sat, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, Nat.add_sub_cancel_left, e3,
      mem_fP (show 2 ≤ M by omega) (show a < M by omega),
      mem_fP (show 2 ≤ M by omega) (show b < M by omega)]
    constructor
    · rintro ⟨u, ⟨v, rfl, w, ⟨p, ⟨q1, rfl⟩, o, rfl, rfl⟩, rfl⟩, w', ⟨p', ⟨q2, rfl⟩, o', rfl, rfl⟩, rfl⟩
      let x : ℕ → ℕ := fun τ => if τ = t0 then 0 else if τ = t0 + a then q1
        else if τ = t0 + b then q2 else q1 + q2
      have x0 : x t0 = 0 := by simp only [x]; split_ifs <;> rfl
      have x1 : x (t0 + a) = q1 := by simp only [x]; split_ifs <;> first | rfl | omega
      have x2 : x (t0 + b) = q2 := by simp only [x]; split_ifs <;> first | rfl | omega
      have x3 : x (t0 + a + b) = q1 + q2 := by
        simp only [x]; split_ifs <;> first | rfl | omega
      refine ⟨x, ?_, ?_⟩
      · rw [x0, x1, x2, x3]; ring
      · rw [x0, x1, x2, x3]; exact ⟨rfl, rfl⟩
    · rintro ⟨x, rfl, hx0, hx3⟩
      refine ⟨_, ⟨2 ^ t0, rfl, _, ⟨_, ⟨x (t0 + a), rfl⟩, 1, rfl, rfl⟩, rfl⟩, _,
        ⟨_, ⟨x (t0 + b), rfl⟩, 1, rfl, rfl⟩, ?_⟩
      rw [hx0, hx3]; ring
  | G θ =>
    have hθ : θ + 47 < M := h
    simp only [pat, mem_mul, mem_const, mem_fMUL (show 8 ≤ M by omega), tags, Sat,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    constructor
    · rintro ⟨u, rfl, v, ⟨a, b, ha, ha5, hb, hb7, rfl⟩, rfl⟩
      obtain ⟨qa, rfl⟩ : ∃ qa, a = M * qa + 5 := ⟨a / M, by rw [← ha5, Nat.div_add_mod]⟩
      obtain ⟨qb, rfl⟩ : ∃ qb, b = M * qb + 7 := ⟨b / M, by rw [← hb7, Nat.div_add_mod]⟩
      obtain ⟨qc, hqc⟩ : ∃ qc, qc = M * qa * qb + 7 * qa + 5 * qb := ⟨_, rfl⟩
      let x : ℕ → ℕ := fun τ => if τ = θ then 0 else if τ = θ + 5 then qa
        else if τ = θ + 7 then qb else if τ = θ + 12 then qa + qb else if τ = θ + 35 then qc
        else if τ = θ + 40 then qa + qc else if τ = θ + 42 then qb + qc else qa + qb + qc
      have x0 : x θ = 0 := by simp only [x]; split_ifs <;> rfl
      have x5 : x (θ + 5) = qa := by simp only [x]; split_ifs <;> first | rfl | omega
      have x7 : x (θ + 7) = qb := by simp only [x]; split_ifs <;> first | rfl | omega
      have x12 : x (θ + 12) = qa + qb := by simp only [x]; split_ifs <;> first | rfl | omega
      have x35 : x (θ + 35) = qc := by simp only [x]; split_ifs <;> first | rfl | omega
      have x40 : x (θ + 40) = qa + qc := by simp only [x]; split_ifs <;> first | rfl | omega
      have x42 : x (θ + 42) = qb + qc := by simp only [x]; split_ifs <;> first | rfl | omega
      have x47 : x (θ + 47) = qa + qb + qc := by
        simp only [x]; split_ifs <;> first | rfl | omega
      refine ⟨x, ?_, ?_⟩
      · rw [x0, x5, x7, x12, x35, x40, x42, x47, hqc]; unfold d; ring
      · rw [x0, x5, x7, x12, x35, x40, x42, x47, hqc]
        exact ⟨rfl, ha, hb, by ring, by ring, by ring, by ring, by ring⟩
    · rintro ⟨x, hn, hx0, ha, hb, h12, h35, h40, h42, h47⟩
      refine ⟨2 ^ θ, rfl, _, ⟨M * x (θ + 5) + 5, M * x (θ + 7) + 7, ha, ?_, hb, ?_, rfl⟩, ?_⟩
      · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      · have e5 : M * x (θ + 5) + (θ + 5) = θ + (M * x (θ + 5) + 5) := by omega
        have e7 : M * x (θ + 7) + (θ + 7) = θ + (M * x (θ + 7) + 7) := by omega
        have e12 : M * x (θ + 12) + (θ + 12) = θ + (M * x (θ + 12) + 12) := by omega
        have e35 : M * x (θ + 35) + (θ + 35) = θ + (M * x (θ + 35) + 35) := by omega
        have e40 : M * x (θ + 40) + (θ + 40) = θ + (M * x (θ + 40) + 40) := by omega
        have e42 : M * x (θ + 42) + (θ + 42) = θ + (M * x (θ + 42) + 42) := by omega
        have e47 : M * x (θ + 47) + (θ + 47) = θ + (M * x (θ + 47) + 47) := by omega
        rw [hn, hx0, e5, e7, e12, e35, e40, e42, e47, h12, h35, h40, h42, h47]
        unfold d
        ring

end Constraint

/-- An `M`-system: a list of tags and a list of constraints. -/
structure System where
  M : ℕ
  T : List ℕ
  cs : List Constraint

namespace System

def WF (S : System) : Prop :=
  48 ≤ S.M ∧ S.T.Nodup ∧ (∀ τ ∈ S.T, τ < S.M) ∧
    ∀ c ∈ S.cs, c.WF S.M ∧ ∀ τ ∈ c.tags, τ ∈ S.T

/-- An assignment satisfies all constraints. -/
def Sol (S : System) (x : ℕ → ℕ) : Prop := ∀ c ∈ S.cs, c.Sat S.M x

/-- `F_S = OneBit(T) ∩ ⋂_C (Pat(C) + OneBit(T \ J(C)))`. -/
def formulaAux (M : ℕ) (T : List ℕ) : List Constraint → Formula
  | [] => fOneBit M T
  | c :: cs => .inter (.add (c.pat M) (fOneBit M (T.filter fun τ => τ ∉ c.tags)))
      (formulaAux M T cs)

def formula (S : System) : Formula := formulaAux S.M S.T S.cs

theorem mem_constraint {M : ℕ} (hM : 48 ≤ M) {T : List ℕ} (hT : T.Nodup)
    (hTM : ∀ τ ∈ T, τ < M) {c : Constraint} (hc : c.WF M) (hcT : ∀ τ ∈ c.tags, τ ∈ T)
    {n : ℕ} :
    n ∈ eval (.add (c.pat M) (fOneBit M (T.filter fun τ => τ ∉ c.tags))) ↔
      ∃ x, n = enc M T.toFinset x ∧ c.Sat M x := by
  have hfilter : (T.filter fun τ => τ ∉ c.tags).toFinset = T.toFinset \ c.tags.toFinset := by
    ext τ; simp
  have hsub : c.tags.toFinset ⊆ T.toFinset := by
    intro τ hτ
    exact List.mem_toFinset.mpr (hcT τ (List.mem_toFinset.mp hτ))
  rw [mem_add]
  simp only [Constraint.mem_pat hM hc,
    mem_fOneBit (show 2 ≤ M by omega) (hT.filter _)
      (fun τ hτ => hTM τ (List.mem_filter.mp hτ).1), hfilter]
  have key := restriction (M := M) hsub
    (P := fun p => ∃ x, p = enc M c.tags.toFinset x ∧ c.Sat M x)
    (fun p ⟨x, hx, _⟩ => ⟨x, hx⟩) n
  rw [key]
  constructor
  · rintro ⟨x, rfl, y, hxy, hy⟩
    refine ⟨x, rfl, ?_⟩
    have := enc_inj (Constraint.tags_lt hc |> fun h τ hτ => h τ (List.mem_toFinset.mp hτ)) hxy
    exact (Constraint.sat_congr fun τ hτ => this τ (List.mem_toFinset.mpr hτ)).mpr hy
  · rintro ⟨x, rfl, hx⟩
    exact ⟨x, rfl, x, rfl, hx⟩

theorem mem_formulaAux {M : ℕ} (hM : 48 ≤ M) {T : List ℕ} (hT : T.Nodup)
    (hTM : ∀ τ ∈ T, τ < M) {cs : List Constraint}
    (hcs : ∀ c ∈ cs, c.WF M ∧ ∀ τ ∈ c.tags, τ ∈ T) {n : ℕ} :
    n ∈ eval (formulaAux M T cs) ↔
      ∃ x, n = enc M T.toFinset x ∧ ∀ c ∈ cs, c.Sat M x := by
  induction cs generalizing n with
  | nil =>
    simp only [formulaAux, mem_fOneBit (show 2 ≤ M by omega) hT hTM, List.not_mem_nil,
      false_imp_iff, implies_true, and_true]
  | cons c cs ih =>
    have hc := hcs c List.mem_cons_self
    have hcs' : ∀ c' ∈ cs, c'.WF M ∧ ∀ τ ∈ c'.tags, τ ∈ T :=
      fun c' h => hcs c' (List.mem_cons_of_mem _ h)
    simp only [formulaAux, mem_inter, mem_constraint hM hT hTM hc.1 hc.2, ih hcs']
    constructor
    · rintro ⟨⟨x, rfl, hx⟩, y, hxy, hy⟩
      refine ⟨x, rfl, ?_⟩
      have hag := enc_inj (fun τ hτ => hTM τ (List.mem_toFinset.mp hτ)) hxy
      intro c' hc'
      rcases List.mem_cons.mp hc' with rfl | hmem
      · exact hx
      · have hw := hcs' c' hmem
        exact (Constraint.sat_congr fun τ hτ =>
          hag τ (List.mem_toFinset.mpr (hw.2 τ hτ))).mpr (hy c' hmem)
    · rintro ⟨x, rfl, hx⟩
      exact ⟨⟨x, rfl, hx c List.mem_cons_self⟩, x, rfl,
        fun c' h => hx c' (List.mem_cons_of_mem _ h)⟩

/-- **Proposition 10.** -/
theorem mem_formula {S : System} (hS : S.WF) {n : ℕ} :
    n ∈ eval S.formula ↔ ∃ x, n = enc S.M S.T.toFinset x ∧ S.Sol x :=
  mem_formulaAux hS.1 hS.2.1 hS.2.2.1 hS.2.2.2

theorem nonempty_iff {S : System} (hS : S.WF) :
    (eval S.formula).Nonempty ↔ ∃ x, S.Sol x := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨x, -, hx⟩ := (mem_formula hS).mp hn
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨_, (mem_formula hS).mpr ⟨x, rfl, hx⟩⟩

end System

end Circ
