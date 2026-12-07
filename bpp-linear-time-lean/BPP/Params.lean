/-
Size bounds and numerical parameters (section 8 of `adaptive-oracle-draft-v2.md`).

* `vb i ℓ` bounds the set `V` attached to a path of a row of position `i` and length `ℓ`;
* `hb i ℓ = 12 (vb i ℓ)²` bounds its heavy set;
* `gb t ℓ` bounds the closure at level `t` of a row of length `ℓ`;
* `Cb ℓ` bounds the number of entries of a row of length `ℓ` that can be frozen from outside;
* `eta k = 16^{-(k+2)}` is the robustness bound of machine index `k`.
-/
import BPP.Prelude

namespace BPP

/-- Closure bound: level `t`, length `ℓ`. -/
def gb : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t+1, ℓ =>
    if ℓ = 0 then 12 * (ℓ ^ 2 * (1 + gb t (ℓ ^ 2))) ^ 2
    else 12 * (ℓ ^ 2 * (1 + gb t (ℓ ^ 2))) ^ 2 * (1 + gb (t+1) ((ℓ - 1) / 2))
termination_by t ℓ => (t, ℓ)
decreasing_by
  all_goals simp_wf
  · exact Prod.Lex.left _ _ (Nat.lt_succ_self t)
  · exact Prod.Lex.left _ _ (Nat.lt_succ_self t)
  · apply Prod.Lex.right; omega

/-- Bound on the set attached to a path: position `i`, length `ℓ`. -/
def vb (i ℓ : ℕ) : ℕ := ℓ ^ 2 * (1 + gb (i - 1) (ℓ ^ 2))

/-- Bound on a heavy set: position `i`, length `ℓ`. -/
def hb (i ℓ : ℕ) : ℕ := 12 * (vb i ℓ) ^ 2

/-- Bound on the entries of a row of length `ℓ` frozen from outside. -/
def Cb (ℓ : ℕ) : ℕ := ℓ * 2 ^ (2 * ℓ + 2 + ℓ / 8)

/-- Robustness bound of machine index `k`. -/
def eta (k : ℕ) : ℚ := (1 / 16 : ℚ) ^ (k + 2)

theorem gb_zero (ℓ : ℕ) : gb 0 ℓ = 0 := by
  rw [gb]

theorem gb_succ (t ℓ : ℕ) :
    gb (t+1) ℓ = if ℓ = 0 then hb (t+1) ℓ else hb (t+1) ℓ * (1 + gb (t+1) ((ℓ - 1) / 2)) := by
  conv_lhs => rw [gb]
  simp only [hb, vb, Nat.add_sub_cancel]

/-- Monotonicity of `hb i` in the length, from monotonicity of `gb (i-1)`. -/
theorem hb_mono_of {i : ℕ} (hg : ∀ a b, a ≤ b → gb (i - 1) a ≤ gb (i - 1) b) {ℓ ℓ' : ℕ}
    (h : ℓ ≤ ℓ') : hb i ℓ ≤ hb i ℓ' := by
  unfold hb vb
  have h2 : ℓ ^ 2 ≤ ℓ' ^ 2 := Nat.pow_le_pow_left h 2
  have h3 := hg _ _ h2
  exact Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.mul_le_mul h2 (Nat.add_le_add_left h3 1)) 2)

theorem gb_mono_len (t : ℕ) {ℓ ℓ' : ℕ} (h : ℓ ≤ ℓ') : gb t ℓ ≤ gb t ℓ' := by
  induction t generalizing ℓ ℓ' with
  | zero => rw [gb_zero, gb_zero]
  | succ t ih =>
    have hh : ∀ {a b : ℕ}, a ≤ b → hb (t+1) a ≤ hb (t+1) b := fun hab =>
      hb_mono_of (fun a b hab' => by simpa only [Nat.add_sub_cancel] using ih hab') hab
    induction ℓ' using Nat.strong_induction_on generalizing ℓ with
    | _ ℓ' ih2 =>
      rw [gb_succ t ℓ, gb_succ t ℓ']
      by_cases h0 : ℓ = 0
      · by_cases h1 : ℓ' = 0
        · rw [if_pos h0, if_pos h1]; exact hh h
        · rw [if_pos h0, if_neg h1]
          exact (hh h).trans (Nat.le_mul_of_pos_right _ (by omega))
      · have h1 : ℓ' ≠ 0 := by omega
        rw [if_neg h0, if_neg h1]
        have h2 := ih2 ((ℓ' - 1) / 2) (by omega) (ℓ := (ℓ - 1) / 2) (by omega)
        exact Nat.mul_le_mul (hh h) (Nat.add_le_add_left h2 1)

theorem gb_le_succ (t ℓ : ℕ) : gb t ℓ ≤ gb (t+1) ℓ := by
  induction t generalizing ℓ with
  | zero => rw [gb_zero]; exact Nat.zero_le _
  | succ t ih =>
    have hh : ∀ a, hb (t+1) a ≤ hb (t+1+1) a := by
      intro a
      unfold hb vb
      simp only [Nat.add_sub_cancel]
      exact Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left (ih (a ^ 2)) 1)) 2)
    induction ℓ using Nat.strong_induction_on with
    | _ ℓ ih2 =>
      rw [gb_succ t ℓ, gb_succ (t+1) ℓ]
      by_cases h0 : ℓ = 0
      · rw [if_pos h0, if_pos h0]; exact hh ℓ
      · rw [if_neg h0, if_neg h0]
        exact Nat.mul_le_mul (hh ℓ) (Nat.add_le_add_left (ih2 _ (by omega)) 1)

theorem gb_mono_lvl {t t' : ℕ} (h : t ≤ t') (ℓ : ℕ) : gb t ℓ ≤ gb t' ℓ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact le_refl _
  | succ d ih => exact (ih (Nat.le_add_right _ _)).trans (gb_le_succ _ _)

theorem vb_mono_len (i : ℕ) {ℓ ℓ' : ℕ} (h : ℓ ≤ ℓ') : vb i ℓ ≤ vb i ℓ' := by
  unfold vb
  have h2 : ℓ ^ 2 ≤ ℓ' ^ 2 := Nat.pow_le_pow_left h 2
  exact Nat.mul_le_mul h2 (Nat.add_le_add_left (gb_mono_len _ h2) 1)

theorem vb_mono_pos {i j : ℕ} (h : i ≤ j) (ℓ : ℕ) : vb i ℓ ≤ vb j ℓ := by
  unfold vb
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (gb_mono_lvl (by omega) _) 1)

theorem hb_mono_len (i : ℕ) {ℓ ℓ' : ℕ} (h : ℓ ≤ ℓ') : hb i ℓ ≤ hb i ℓ' :=
  hb_mono_of (fun _ _ hab => gb_mono_len _ hab) h

theorem hb_mono_pos {i j : ℕ} (h : i ≤ j) (ℓ : ℕ) : hb i ℓ ≤ hb j ℓ := by
  unfold hb
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (vb_mono_pos h ℓ) 2)

/-- `ℓ² ≤ vb i ℓ`: the queries of a path fit. -/
theorem sq_le_vb (i ℓ : ℕ) : ℓ ^ 2 ≤ vb i ℓ := by
  unfold vb
  exact Nat.le_mul_of_pos_right _ (by omega)

/-- `vb (i+1) ℓ = ℓ² + ℓ² · gb i (ℓ²)`. -/
theorem vb_succ (i ℓ : ℕ) : vb (i+1) ℓ = ℓ ^ 2 + ℓ ^ 2 * gb i (ℓ ^ 2) := by
  unfold vb
  simp only [Nat.add_sub_cancel]
  rw [Nat.mul_add, Nat.mul_one]

/-- The closure recurrence, in the form used to bound closures: for `1 ≤ t`,
`hb t ℓ + hb t ℓ * gb t ℓ' ≤ gb t ℓ` whenever `2 ℓ' < ℓ`. -/
theorem gb_rec {t ℓ ℓ' : ℕ} (ht : 1 ≤ t) (h : 2 * ℓ' < ℓ) :
    hb t ℓ + hb t ℓ * gb t ℓ' ≤ gb t ℓ := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have h1 : gb (s+1) ℓ = hb (s+1) ℓ * (1 + gb (s+1) ((ℓ - 1) / 2)) := by
    rw [gb_succ s ℓ, if_neg (by omega)]
  have h2 : gb (s+1) ℓ' ≤ gb (s+1) ((ℓ - 1) / 2) := gb_mono_len (s+1) (by omega)
  rw [h1]
  calc hb (s+1) ℓ + hb (s+1) ℓ * gb (s+1) ℓ'
      = hb (s+1) ℓ * (1 + gb (s+1) ℓ') := by rw [Nat.mul_add, Nat.mul_one]
    _ ≤ hb (s+1) ℓ * (1 + gb (s+1) ((ℓ - 1) / 2)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left h2 1)

/-- `hb t ℓ ≤ gb t ℓ` for `1 ≤ t`. -/
theorem hb_le_gb {t : ℕ} (ht : 1 ≤ t) (ℓ : ℕ) : hb t ℓ ≤ gb t ℓ := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rw [gb_succ s ℓ]
  by_cases h0 : ℓ = 0
  · rw [if_pos h0]
  · rw [if_neg h0]
    exact Nat.le_mul_of_pos_right _ (by omega)

/-! ### Subexponential growth of the heavy-set bounds -/

/-- Binary length: `lg L = ⌊log₂ L⌋ + 1`. -/
def lg (L : ℕ) : ℕ := Nat.log 2 L + 1

theorem lg_pos (L : ℕ) : 1 ≤ lg L := by unfold lg; omega

theorem lt_two_pow_lg (L : ℕ) : L < 2 ^ lg L := Nat.lt_pow_succ_log_self (by norm_num) L

theorem lg_mono {a b : ℕ} (h : a ≤ b) : lg a ≤ lg b := by
  unfold lg
  have := Nat.log_mono_right (b := 2) h
  omega

theorem lg_sq (L : ℕ) : lg (L ^ 2) ≤ 2 * lg L := by
  unfold lg
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  · have h1 : L < 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self (by norm_num) L
    have h2 : L ^ 2 < 2 ^ ((Nat.log 2 L + 1) * 2) := by
      rw [pow_mul]; exact Nat.pow_lt_pow_left h1 (by norm_num)
    have h3 : L ^ 2 ≠ 0 := by positivity
    have := Nat.log_lt_of_lt_pow h3 h2
    omega

theorem one_le_lg_pow (L k : ℕ) : 1 ≤ lg L ^ k := Nat.one_le_pow _ _ (lg_pos L)

theorem lg_pow_le {k m : ℕ} (h : k ≤ m) (L : ℕ) : lg L ^ k ≤ lg L ^ m :=
  Nat.pow_le_pow_right (lg_pos L) h

/-- Quasi-polynomially bounded functions. -/
def Tame (f : ℕ → ℕ) : Prop := ∃ a k, ∀ L, f L ≤ 2 ^ (a * lg L ^ k)

theorem Tame.mono {f g : ℕ → ℕ} (hg : Tame g) (h : ∀ L, f L ≤ g L) : Tame f := by
  obtain ⟨a, k, H⟩ := hg
  exact ⟨a, k, fun L => (h L).trans (H L)⟩

theorem tame_const (c : ℕ) : Tame (fun _ => c) :=
  ⟨c, 0, fun L => by
    simp only [pow_zero, mul_one]; exact Nat.lt_two_pow_self.le⟩

theorem tame_id : Tame (fun L => L) :=
  ⟨1, 1, fun L => by
    simp only [pow_one, one_mul]; exact (lt_two_pow_lg L).le⟩

theorem Tame.mul {f g : ℕ → ℕ} (hf : Tame f) (hg : Tame g) : Tame (fun L => f L * g L) := by
  obtain ⟨a, k, F⟩ := hf
  obtain ⟨b, m, G⟩ := hg
  refine ⟨a + b, k + m, fun L => ?_⟩
  calc f L * g L ≤ 2 ^ (a * lg L ^ k) * 2 ^ (b * lg L ^ m) := Nat.mul_le_mul (F L) (G L)
    _ = 2 ^ (a * lg L ^ k + b * lg L ^ m) := (pow_add _ _ _).symm
    _ ≤ 2 ^ ((a + b) * lg L ^ (k + m)) := by
      apply Nat.pow_le_pow_right (by norm_num)
      rw [Nat.add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (lg_pow_le (by omega) L))
        (Nat.mul_le_mul_left _ (lg_pow_le (by omega) L))

theorem Tame.one_add {f : ℕ → ℕ} (hf : Tame f) : Tame (fun L => 1 + f L) := by
  obtain ⟨a, k, F⟩ := hf
  refine ⟨a + 1, k, fun L => ?_⟩
  have h1 := one_le_lg_pow L k
  have h2 : 1 ≤ 2 ^ (a * lg L ^ k) := Nat.one_le_two_pow
  calc 1 + f L ≤ 1 + 2 ^ (a * lg L ^ k) := Nat.add_le_add_left (F L) 1
    _ ≤ 2 ^ (a * lg L ^ k + 1) := by rw [pow_succ]; omega
    _ ≤ 2 ^ ((a + 1) * lg L ^ k) := by
      apply Nat.pow_le_pow_right (by norm_num)
      rw [Nat.add_mul, Nat.one_mul]; omega

theorem Tame.comp_sq {f : ℕ → ℕ} (hf : Tame f) : Tame (fun L => f (L ^ 2)) := by
  obtain ⟨a, k, F⟩ := hf
  refine ⟨a * 2 ^ k, k, fun L => ?_⟩
  calc f (L ^ 2) ≤ 2 ^ (a * lg (L ^ 2) ^ k) := F _
    _ ≤ 2 ^ (a * 2 ^ k * lg L ^ k) := by
      apply Nat.pow_le_pow_right (by norm_num)
      rw [Nat.mul_assoc, ← Nat.mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (lg_sq L) k)

/-- A monotone majorant used in `Tame.rec`. -/
def maj (a k L : ℕ) : ℕ := 2 * 2 ^ (a * lg L ^ k)

theorem maj_mono (a k : ℕ) {x y : ℕ} (h : x ≤ y) : maj a k x ≤ maj a k y :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (lg_mono h) k)))

theorem maj_pos (a k L : ℕ) : 1 ≤ maj a k L := by
  have : 1 ≤ 2 ^ (a * lg L ^ k) := Nat.one_le_two_pow
  unfold maj; omega

theorem Tame.rec {g h : ℕ → ℕ} (hh : Tame h) (h0 : g 0 ≤ h 0)
    (hrec : ∀ L, 1 ≤ L → g L ≤ h L * (1 + g ((L - 1) / 2))) : Tame g := by
  obtain ⟨a, k, H⟩ := hh
  have key : ∀ L, g L ≤ maj a k L ^ (Nat.log 2 (L + 1) + 1) := by
    intro L
    induction L using Nat.strong_induction_on with
    | _ L ih =>
      by_cases hL : L = 0
      · subst hL
        simp only [zero_add, Nat.log_one_right, pow_one]
        have := H 0
        unfold maj; omega
      · have ih' := ih ((L - 1) / 2) (by omega)
        have hele : Nat.log 2 ((L - 1) / 2 + 1) + 1 ≤ Nat.log 2 (L + 1) := by
          apply Nat.le_log_of_pow_le (by norm_num)
          have := Nat.pow_log_le_self 2 (x := (L - 1) / 2 + 1) (by omega)
          rw [pow_succ]; omega
        generalize Nat.log 2 ((L - 1) / 2 + 1) + 1 = e at ih' hele
        have h2 : g ((L - 1) / 2) ≤ maj a k L ^ e :=
          ih'.trans (Nat.pow_le_pow_left (maj_mono a k (by omega)) e)
        have h3 : 1 ≤ maj a k L ^ e := Nat.one_le_pow _ _ (maj_pos a k L)
        calc g L ≤ h L * (1 + g ((L - 1) / 2)) := hrec L (by omega)
          _ ≤ 2 ^ (a * lg L ^ k) * (2 * maj a k L ^ e) := Nat.mul_le_mul (H L) (by omega)
          _ = maj a k L ^ (e + 1) := by
            rw [pow_succ]
            generalize maj a k L ^ e = Y
            unfold maj; ring
          _ ≤ maj a k L ^ (Nat.log 2 (L + 1) + 1) :=
            Nat.pow_le_pow_right (maj_pos a k L) (by omega)
  refine ⟨2 * (a + 1), k + 1, fun L => ?_⟩
  have hlog : Nat.log 2 (L + 1) + 1 ≤ 2 * lg L := by
    have h1 := lt_two_pow_lg L
    have h2 : L + 1 < 2 ^ (lg L + 1) := by rw [pow_succ]; omega
    have := Nat.log_lt_of_lt_pow (by omega) h2
    have := lg_pos L
    omega
  have hML : maj a k L ≤ 2 ^ ((a + 1) * lg L ^ k) := by
    have e1 : maj a k L = 2 ^ (a * lg L ^ k + 1) := by unfold maj; rw [pow_succ, Nat.mul_comm]
    rw [e1]
    apply Nat.pow_le_pow_right (by norm_num)
    have := one_le_lg_pow L k
    rw [Nat.add_mul, Nat.one_mul]; omega
  calc g L ≤ maj a k L ^ (Nat.log 2 (L + 1) + 1) := key L
    _ ≤ maj a k L ^ (2 * lg L) := Nat.pow_le_pow_right (maj_pos a k L) hlog
    _ ≤ (2 ^ ((a + 1) * lg L ^ k)) ^ (2 * lg L) := Nat.pow_le_pow_left hML _
    _ = 2 ^ (2 * (a + 1) * lg L ^ (k + 1)) := by
      rw [← pow_mul]; congr 1; rw [pow_succ]; ring

theorem tame_hb_of {i : ℕ} (h : Tame (gb (i - 1))) : Tame (hb i) := by
  have hv : Tame (vb i) :=
    ((tame_id.mul tame_id).mul h.comp_sq.one_add).mono (fun L => by
      show vb i L ≤ L * L * (1 + gb (i - 1) (L ^ 2))
      unfold vb; rw [sq])
  exact ((tame_const 12).mul (hv.mul hv)).mono (fun L => by
    show hb i L ≤ 12 * (vb i L * vb i L)
    unfold hb; rw [sq])

theorem tame_gb (t : ℕ) : Tame (gb t) := by
  induction t with
  | zero => exact (tame_const 0).mono (fun L => by rw [gb_zero])
  | succ t ih =>
    have hh : Tame (hb (t+1)) := tame_hb_of (by simpa only [Nat.add_sub_cancel] using ih)
    refine hh.rec ?_ ?_
    · rw [gb_succ t 0, if_pos rfl]
    · intro L hL
      rw [gb_succ t L, if_neg (by omega)]

theorem tame_hb (i : ℕ) : Tame (hb i) := tame_hb_of (tame_gb (i - 1))

/-- Exponentials beat polynomials. -/
theorem poly_le_two_pow (k : ℕ) : ∀ C : ℕ, ∃ N, ∀ n, N ≤ n → C * (n + 1) ^ k ≤ 2 ^ n := by
  induction k with
  | zero =>
    intro C
    exact ⟨C, fun n hn => by
      simp only [pow_zero, mul_one]; exact hn.trans Nat.lt_two_pow_self.le⟩
  | succ k ih =>
    intro C
    obtain ⟨N, hN⟩ := ih (C * 2 ^ (k + 1))
    refine ⟨2 * N, fun n hn => ?_⟩
    have h1 := hN (n / 2) (by omega)
    have h2 : n / 2 + 1 ≤ 2 ^ (n / 2) := Nat.lt_two_pow_self
    have h3 : n + 1 ≤ 2 * (n / 2 + 1) := by omega
    have hm : n / 2 + n / 2 ≤ n := by omega
    generalize n / 2 = m at h1 h2 h3 hm
    calc C * (n + 1) ^ (k + 1) ≤ C * (2 * (m + 1)) ^ (k + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 _)
      _ = (C * 2 ^ (k + 1) * (m + 1) ^ k) * (m + 1) := by
          rw [Nat.mul_pow, pow_succ (m + 1) k]; ring
      _ ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul h1 h2
      _ = 2 ^ (m + m) := (pow_add _ _ _).symm
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hm

theorem Tame.eventually {f : ℕ → ℕ} (hf : Tame f) :
    ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → f L ≤ 2 ^ (L / 16) := by
  obtain ⟨a, k, F⟩ := hf
  obtain ⟨N, hN⟩ := poly_le_two_pow k (16 * a)
  refine ⟨2 ^ N, fun L hL => (F L).trans (Nat.pow_le_pow_right (by norm_num) ?_)⟩
  have hLpos : L ≠ 0 := by
    have : 1 ≤ 2 ^ N := Nat.one_le_two_pow
    omega
  have hlog : N ≤ Nat.log 2 L := Nat.le_log_of_pow_le (by norm_num) hL
  have h1 := hN _ hlog
  have h2 := Nat.pow_log_le_self 2 hLpos
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  unfold lg
  calc a * (Nat.log 2 L + 1) ^ k * 16 = 16 * a * (Nat.log 2 L + 1) ^ k := by ring
    _ ≤ L := h1.trans h2

/-- Heavy-set bounds are subexponential: for each position there is a threshold beyond which
`hb i L ^ 2 ≤ 2 ^ (L / 16)`. -/
theorem exists_thr (i : ℕ) : ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → (hb i L) ^ 2 ≤ 2 ^ (L / 16) := by
  have ht : Tame (fun L => hb i L ^ 2) :=
    ((tame_hb i).mul (tame_hb i)).mono (fun L => le_of_eq (sq _))
  obtain ⟨L₀, h⟩ := ht.eventually
  exact ⟨L₀, fun L hL => h L hL⟩

/-! ### The robustness bounds and the stage arithmetic -/

theorem eta_pos (k : ℕ) : 0 < eta k := by
  unfold eta; positivity

theorem eta_succ (k : ℕ) : eta (k+1) = eta k / 16 := by
  unfold eta
  rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ]
  ring

theorem eta_anti {j k : ℕ} (h : j ≤ k) : eta k ≤ eta j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact le_refl _
  | succ d ih =>
    have h1 := ih (Nat.le_add_right _ _)
    have h2 := eta_pos (j + d)
    rw [← Nat.add_assoc, eta_succ]
    linarith

theorem eta_le_of_lt {j k : ℕ} (h : j < k) : eta k ≤ eta j / 16 := by
  have := eta_anti (show j + 1 ≤ k from h)
  rwa [eta_succ] at this

theorem eta_le (k : ℕ) : eta k ≤ 1 / 256 := by
  have h1 := eta_anti (Nat.zero_le k)
  have h2 : eta 0 = 1 / 256 := by unfold eta; norm_num
  rwa [h2] at h1

/-- The natural-number core of `numeric`. -/
theorem numeric_nat (k ℓ : ℕ) (h : 8 * k + 40 ≤ ℓ) :
    ℓ * 2 ^ (ℓ / 8 + 4 * k + 16) ≤ 2 ^ ℓ := by
  have h1 : ℓ ≤ 2 ^ (ℓ / 8 + 3) := by
    have h2 : ℓ / 8 + 1 ≤ 2 ^ (ℓ / 8) := Nat.lt_two_pow_self
    have h3 : (2:ℕ) ^ (ℓ / 8 + 3) = 2 ^ (ℓ / 8) * 8 := by rw [pow_add]; norm_num
    rw [h3]; omega
  calc ℓ * 2 ^ (ℓ / 8 + 4 * k + 16)
      ≤ 2 ^ (ℓ / 8 + 3) * 2 ^ (ℓ / 8 + 4 * k + 16) := Nat.mul_le_mul_right _ h1
    _ = 2 ^ (ℓ / 8 + 3 + (ℓ / 8 + 4 * k + 16)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem numeric_nat' (k ℓ : ℕ) (h : 8 * k + 40 ≤ ℓ) : 64 * Cb ℓ * 16 ^ (k + 2) ≤ 8 ^ ℓ := by
  have e1 : (16:ℕ) ^ (k + 2) = 2 ^ (4 * k + 8) := by
    have h16 : (16:ℕ) = 2 ^ 4 := by norm_num
    rw [h16, ← pow_mul, show 4 * (k + 2) = 4 * k + 8 by omega]
  have e2 : (8:ℕ) ^ ℓ = 2 ^ ℓ * 2 ^ (2 * ℓ) := by
    have h8 : (8:ℕ) = 2 ^ 3 := by norm_num
    rw [h8, ← pow_mul, ← pow_add, show 3 * ℓ = ℓ + 2 * ℓ by omega]
  have e3 : 64 * Cb ℓ * 2 ^ (4 * k + 8) = ℓ * 2 ^ (ℓ / 8 + 4 * k + 16) * 2 ^ (2 * ℓ) := by
    unfold Cb
    generalize ℓ / 8 = m
    ring
  rw [e1, e2, e3]
  exact Nat.mul_le_mul_right _ (numeric_nat k ℓ h)

/-- The stage condition: beyond length `8k + 40`, `64 · Cb ℓ ≤ eta k · 8^ℓ`. -/
theorem numeric (k ℓ : ℕ) (h : 8 * k + 40 ≤ ℓ) : 64 * (Cb ℓ : ℚ) ≤ eta k * 8 ^ ℓ := by
  have hn := numeric_nat' k ℓ h
  have hq : (64 * (Cb ℓ : ℚ)) * 16 ^ (k + 2) ≤ 8 ^ ℓ := by exact_mod_cast hn
  have hp : (0:ℚ) < 16 ^ (k + 2) := by positivity
  have he : eta k = 1 / 16 ^ (k + 2) := by unfold eta; rw [one_div_pow]
  rw [he, one_div_mul_eq_div, le_div_iff₀ hp]
  exact hq

/-- Counting: `r` survivors, rows of length at most `2ℓ`, at most `2 · 2^(ℓ/8)` entries each. -/
theorem count_arith {r ℓ : ℕ} (h : r ≤ ℓ) :
    r * 2 ^ (2 * ℓ + 1) * (2 * 2 ^ (ℓ / 8)) ≤ Cb ℓ := by
  unfold Cb
  have e : r * 2 ^ (2 * ℓ + 1) * (2 * 2 ^ (ℓ / 8)) = r * 2 ^ (2 * ℓ + 2 + ℓ / 8) := by
    generalize ℓ / 8 = m
    ring
  rw [e]
  exact Nat.mul_le_mul_right _ h

end BPP
