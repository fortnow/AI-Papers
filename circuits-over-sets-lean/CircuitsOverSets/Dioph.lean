import CircuitsOverSets.Tags

/-!
# From Diophantine systems to abstract constraints (Section 5, first half)

`compileAux m b D` is the list of abstract constraints (`u = 1`, `u = v + w`, `PM(u,v,z)`)
attached to the Diophantine system `D`, with modulus `M = 2^m` and fresh variables starting at
`b`; here `PM(u,v,z)` says that `Mu+5`, `Mv+7` are prime and `(Mu+5)(Mv+7) = Mz+3`.
`compile_sound` holds for every `m`.  `compile_complete` is for `m = 4` (modulus `16`, where
`35 ≡ 3`) and uses the six-primes statement `SixPrimes 16 r` (Corollary 12 of the paper) as a
hypothesis.
-/

namespace Circ

/-! ## Diophantine systems -/

/-- The three kinds of equations: `y_i = 1`, `y_i = y_j + y_k`, `y_i = y_j * y_k`. -/
inductive DEq : Type
  | one (i : ℕ)
  | add (i j k : ℕ)
  | mul (i j k : ℕ)

namespace DEq

def Holds (y : ℕ → ℕ) : DEq → Prop
  | one i => y i = 1
  | add i j k => y i = y j + y k
  | mul i j k => y i = y j * y k

def vars : DEq → List ℕ
  | one i => [i]
  | add i j k => [i, j, k]
  | mul i j k => [i, j, k]

theorem holds_congr {e : DEq} {y y' : ℕ → ℕ} (h : ∀ u ∈ e.vars, y u = y' u) :
    e.Holds y ↔ e.Holds y' := by
  cases e <;> simp only [vars, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at h <;> simp only [Holds]
  · rw [h]
  · rw [h.1, h.2.1, h.2.2]
  · rw [h.1, h.2.1, h.2.2]

end DEq

/-- A system of equations has a solution in the natural numbers. -/
def DSolvable (D : List DEq) : Prop := ∃ y : ℕ → ℕ, ∀ e ∈ D, e.Holds y

/-! ## Abstract constraints -/

/-- `u = 1`, `u = v + w`, and `PM(u,v,z)`. -/
inductive AC : Type
  | one (u : ℕ)
  | add (u v w : ℕ)
  | pm (u v z : ℕ)

namespace AC

def Holds (M : ℕ) (val : ℕ → ℕ) : AC → Prop
  | one u => val u = 1
  | add u v w => val u = val v + val w
  | pm u v z => (M * val u + 5).Prime ∧ (M * val v + 7).Prime ∧
      (M * val u + 5) * (M * val v + 7) = M * val z + 3

def vars : AC → List ℕ
  | one u => [u]
  | add u v w => [u, v, w]
  | pm u v z => [u, v, z]

theorem holds_congr {M : ℕ} {c : AC} {val val' : ℕ → ℕ} (h : ∀ u ∈ c.vars, val u = val' u) :
    c.Holds M val ↔ c.Holds M val' := by
  cases c <;> simp only [vars, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at h <;> simp only [Holds]
  · rw [h]
  · rw [h.1, h.2.1, h.2.2]
  · rw [h.1, h.2.1, h.2.2]

end AC

def AllHold (M : ℕ) (val : ℕ → ℕ) (L : List AC) : Prop := ∀ c ∈ L, c.Holds M val

section

variable {M : ℕ} {val val' : ℕ → ℕ}

theorem allHold_nil : AllHold M val [] := fun _ hc => absurd hc List.not_mem_nil

theorem allHold_cons {c : AC} {L : List AC} :
    AllHold M val (c :: L) ↔ c.Holds M val ∧ AllHold M val L := List.forall_mem_cons

theorem allHold_append {L1 L2 : List AC} :
    AllHold M val (L1 ++ L2) ↔ AllHold M val L1 ∧ AllHold M val L2 := List.forall_mem_append

theorem allHold_congr {L : List AC} (h : ∀ c ∈ L, ∀ u ∈ c.vars, val u = val' u) :
    AllHold M val L ↔ AllHold M val' L :=
  forall₂_congr fun c hc => AC.holds_congr (h c hc)

/-! ### Triangular lists of definitions -/

/-- `L` defines the variables `base, base+1, ...` one after the other as sums of earlier
variables. -/
def Tri : ℕ → List AC → Prop
  | _, [] => True
  | base, c :: L => (∃ v w, c = AC.add base v w ∧ v < base ∧ w < base) ∧ Tri (base + 1) L

theorem tri_append {L1 L2 : List AC} : ∀ {base : ℕ}, Tri base L1 → ∀ {base' : ℕ},
    base' = base + L1.length → Tri base' L2 → Tri base (L1 ++ L2) := by
  induction L1 with
  | nil =>
    intro base _ base' hb h2
    simp only [List.length_nil, add_zero] at hb
    subst hb
    exact h2
  | cons c L ih =>
    intro base h1 base' hb h2
    show (∃ v w, c = AC.add base v w ∧ v < base ∧ w < base) ∧ Tri (base + 1) (L ++ L2)
    exact ⟨h1.1, ih h1.2 (by simp only [List.length_cons] at hb; omega) h2⟩

/-- A triangular list can be satisfied by changing an assignment only from `base` on. -/
theorem tri_extend (M : ℕ) {L : List AC} : ∀ {base : ℕ}, Tri base L → ∀ val : ℕ → ℕ,
    ∃ val' : ℕ → ℕ, (∀ u < base, val' u = val u) ∧ AllHold M val' L := by
  induction L with
  | nil => exact fun _ val => ⟨val, fun _ _ => rfl, allHold_nil⟩
  | cons c L ih =>
    intro base h val
    obtain ⟨⟨v, w, rfl, hv, hw⟩, hL⟩ := h
    obtain ⟨val', hag, hall⟩ := ih hL (Function.update val base (val v + val w))
    refine ⟨val', fun u hu => ?_, allHold_cons.mpr ⟨?_, hall⟩⟩
    · rw [hag u (by omega), Function.update_of_ne (by omega)]
    · show val' base = val' v + val' w
      rw [hag base (by omega), hag v (by omega), hag w (by omega), Function.update_self,
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

theorem tri_vars {L : List AC} : ∀ {base : ℕ}, Tri base L →
    ∀ c ∈ L, ∀ u ∈ c.vars, u < base + L.length := by
  induction L with
  | nil => exact fun _ c hc => absurd hc List.not_mem_nil
  | cons c L ih =>
    intro base h c' hc' u hu
    obtain ⟨⟨v, w, rfl, hv, hw⟩, hL⟩ := h
    rcases List.mem_cons.mp hc' with rfl | hmem
    · simp only [AC.vars, List.mem_cons, List.not_mem_nil, or_false] at hu
      simp only [List.length_cons]; omega
    · have := ih hL c' hmem u hu
      simp only [List.length_cons]; omega

/-! ### Running sums and doublings -/

/-- `base = acc + x₁`, `base+1 = base + x₂`, ... -/
def chain : ℕ → ℕ → List ℕ → List AC
  | _, _, [] => []
  | acc, base, x :: xs => AC.add base acc x :: chain base (base + 1) xs

theorem chain_length : ∀ (xs : List ℕ) (acc base : ℕ), (chain acc base xs).length = xs.length
  | [], _, _ => rfl
  | _ :: xs, _, base => by simp only [chain, List.length_cons, chain_length xs]

theorem tri_chain : ∀ (xs : List ℕ) {acc base : ℕ}, acc < base → (∀ x ∈ xs, x < base) →
    Tri base (chain acc base xs)
  | [], _, _, _, _ => trivial
  | x :: xs, acc, base, ha, hx =>
    ⟨⟨acc, x, rfl, ha, hx x List.mem_cons_self⟩,
      tri_chain xs (Nat.lt_succ_self base) fun y hy =>
        Nat.lt_succ_of_lt (hx y (List.mem_cons_of_mem _ hy))⟩

/-- The last variable of a chain holds the total. -/
theorem chain_sound : ∀ (xs : List ℕ) {acc base e : ℕ}, xs ≠ [] → e + 1 = base + xs.length →
    AllHold M val (chain acc base xs) → val e = val acc + (xs.map val).sum
  | [], _, _, _, h, _, _ => absurd rfl h
  | [x], acc, base, e, _, he, h => by
    have he' : e = base := by simpa using he
    subst he'
    have h1 : val e = val acc + val x := (allHold_cons.mp h).1
    simpa using h1
  | x :: x' :: xs, acc, base, e, _, he, h => by
    obtain ⟨h1, h2⟩ := allHold_cons.mp h
    have ih := chain_sound (x' :: xs) (acc := base) (base := base + 1) (e := e)
      (List.cons_ne_nil _ _) (by simp only [List.length_cons] at he ⊢; omega) h2
    have h1' : val base = val acc + val x := h1
    rw [ih, h1']
    simp only [List.map_cons, List.sum_cons]
    omega

/-- `base = u + u`, `base+1 = base + base`, ... (`k` doublings). -/
def dbl : ℕ → ℕ → ℕ → List AC
  | _, _, 0 => []
  | u, base, k + 1 => AC.add base u u :: dbl base (base + 1) k

/-- The variable holding `2^k * u` after `k` doublings. -/
def dblEnd (u base : ℕ) : ℕ → ℕ
  | 0 => u
  | k + 1 => base + k

theorem dbl_length : ∀ (k u base : ℕ), (dbl u base k).length = k
  | 0, _, _ => rfl
  | k + 1, _, base => by simp only [dbl, List.length_cons, dbl_length k]

theorem tri_dbl : ∀ (k : ℕ) {u base : ℕ}, u < base → Tri base (dbl u base k)
  | 0, _, _, _ => trivial
  | k + 1, u, base, hu => ⟨⟨u, u, rfl, hu, hu⟩, tri_dbl k (Nat.lt_succ_self base)⟩

theorem dblEnd_lt {u base : ℕ} (hu : u < base) (k : ℕ) : dblEnd u base k < base + k := by
  cases k with
  | zero => simpa [dblEnd] using hu
  | succ k => simp only [dblEnd]; omega

theorem dbl_sound : ∀ (k : ℕ) {u base : ℕ}, AllHold M val (dbl u base k) →
    val (dblEnd u base k) = 2 ^ k * val u
  | 0, _, _, _ => by simp [dblEnd]
  | k + 1, u, base, h => by
    obtain ⟨h1, h2⟩ := allHold_cons.mp h
    have ih := dbl_sound k h2
    have h1' : val base = val u + val u := h1
    have he : dblEnd u base (k + 1) = dblEnd base (base + 1) k := by
      cases k with
      | zero => rfl
      | succ k => simp only [dblEnd]; omega
    rw [he, ih, h1', pow_succ]; ring

end

/-! ### The product gadget -/

/-- The variable `Z_{st}` of the block starting at `b`. -/
def Zv (b s t : ℕ) : ℕ := b + 12 + 6 * s + t

/-- all pairs `(s,t)` with `s,t < 6` -/
def allP : List (ℕ × ℕ) :=
  [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5)]

/-- pairs with `ε_s ε_t = -1` -/
def negP : List (ℕ × ℕ) :=
  [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (3, 0), (3, 1), (3, 2), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (5, 2)]

/-- pairs with `ε_s ε_t = +1` -/
def posP : List (ℕ × ℕ) :=
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2), (3, 3), (3, 4), (3, 5), (4, 3), (4, 4), (4, 5), (5, 3), (5, 4), (5, 5)]

/-- `posP` without its first element `(0,0)` and its last element `(5,5)` -/
def posMidP : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2), (3, 3), (3, 4), (3, 5), (4, 3), (4, 4), (4, 5), (5, 3), (5, 4)]

theorem allP_mem : ∀ s < 6, ∀ t < 6, (s, t) ∈ allP := by
  intro s hs t ht
  interval_cases s <;> interval_cases t <;> simp [allP]

theorem allP_lt : ∀ p ∈ allP, p.1 < 6 ∧ p.2 < 6 := by decide

theorem negP_lt : ∀ p ∈ negP, p.1 < 6 ∧ p.2 < 6 := by decide

theorem posMidP_lt : ∀ p ∈ posMidP, p.1 < 6 ∧ p.2 < 6 := by decide

def psum (P : List (ℕ × ℕ)) (Z : ℕ → ℕ → ℕ) : ℕ := (P.map fun p => Z p.1 p.2).sum

def zlist (b : ℕ) (P : List (ℕ × ℕ)) : List ℕ := P.map fun p => Zv b p.1 p.2

theorem sum_zlist (val : ℕ → ℕ) (b : ℕ) (P : List (ℕ × ℕ)) :
    ((zlist b P).map val).sum = psum P fun s t => val (Zv b s t) := by
  unfold zlist psum
  rw [List.map_map]
  rfl

theorem zlist_lt {b : ℕ} {P : List (ℕ × ℕ)} (hP : ∀ p ∈ P, p.1 < 6 ∧ p.2 < 6) :
    ∀ x ∈ zlist b P, x < b + 48 := by
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  obtain ⟨h1, h2⟩ := hP p hp
  unfold Zv; omega

theorem psum_posP (Z : ℕ → ℕ → ℕ) : psum posP Z = Z 0 0 + psum posMidP Z + Z 5 5 := by
  simp only [psum, posP, posMidP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- The signed-sum identity: under the `PM` constraints and the two linear equations, the
equation `M·y_i + Σ₋ Z = Σ₊ Z` says `y_i = y_j·y_k`.  (The constant `3` of the `PM`
constraints cancels because `Σ_s ε_s = 0`.) -/
theorem signed_sum {M : ℕ} (hM : 0 < M) {A B : ℕ → ℕ} {Z : ℕ → ℕ → ℕ} {yi yj yk : ℕ}
    (hZ : ∀ s < 6, ∀ t < 6, (M * A s + 5) * (M * B t + 7) = M * Z s t + 3)
    (hA : yj + A 3 + A 4 + A 5 = A 0 + A 1 + A 2)
    (hB : yk + B 3 + B 4 + B 5 = B 0 + B 1 + B 2) :
    M * yi + psum negP Z = psum posP Z ↔ yi = yj * yk := by
  have h' : ∀ s < 6, ∀ t < 6,
      ((M : ℤ) * A s + 5) * (M * B t + 7) = M * Z s t + 3 :=
    fun s hs t ht => by exact_mod_cast hZ s hs t ht
  have hA' : (yj : ℤ) + A 3 + A 4 + A 5 = A 0 + A 1 + A 2 := by exact_mod_cast hA
  have hB' : (yk : ℤ) + B 3 + B 4 + B 5 = B 0 + B 1 + B 2 := by exact_mod_cast hB
  have hN : psum negP Z = Z 0 3 + Z 0 4 + Z 0 5 + Z 1 3 + Z 1 4 + Z 1 5 + Z 2 3 + Z 2 4 + Z 2 5 + Z 3 0 + Z 3 1 + Z 3 2 + Z 4 0 + Z 4 1 + Z 4 2 + Z 5 0 + Z 5 1 + Z 5 2 := by
    simp only [psum, negP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  have hP : psum posP Z = Z 0 0 + Z 0 1 + Z 0 2 + Z 1 0 + Z 1 1 + Z 1 2 + Z 2 0 + Z 2 1 + Z 2 2 + Z 3 3 + Z 3 4 + Z 3 5 + Z 4 3 + Z 4 4 + Z 4 5 + Z 5 3 + Z 5 4 + Z 5 5 := by
    simp only [psum, posP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  have key : (M : ℤ) * ((psum posP Z : ℕ) : ℤ) =
      M * ((psum negP Z + M * (yj * yk) : ℕ) : ℤ) := by
    rw [hN, hP]
    push_cast
    linear_combination (-1) * h' 0 (by norm_num) 0 (by norm_num) + (-1) * h' 0 (by norm_num) 1 (by norm_num) + (-1) * h' 0 (by norm_num) 2 (by norm_num) + (1) * h' 0 (by norm_num) 3 (by norm_num) + (1) * h' 0 (by norm_num) 4 (by norm_num) + (1) * h' 0 (by norm_num) 5 (by norm_num) + (-1) * h' 1 (by norm_num) 0 (by norm_num) + (-1) * h' 1 (by norm_num) 1 (by norm_num) + (-1) * h' 1 (by norm_num) 2 (by norm_num) + (1) * h' 1 (by norm_num) 3 (by norm_num) + (1) * h' 1 (by norm_num) 4 (by norm_num) + (1) * h' 1 (by norm_num) 5 (by norm_num) + (-1) * h' 2 (by norm_num) 0 (by norm_num) + (-1) * h' 2 (by norm_num) 1 (by norm_num) + (-1) * h' 2 (by norm_num) 2 (by norm_num) + (1) * h' 2 (by norm_num) 3 (by norm_num) + (1) * h' 2 (by norm_num) 4 (by norm_num) + (1) * h' 2 (by norm_num) 5 (by norm_num) + (1) * h' 3 (by norm_num) 0 (by norm_num) + (1) * h' 3 (by norm_num) 1 (by norm_num) + (1) * h' 3 (by norm_num) 2 (by norm_num) + (-1) * h' 3 (by norm_num) 3 (by norm_num) + (-1) * h' 3 (by norm_num) 4 (by norm_num) + (-1) * h' 3 (by norm_num) 5 (by norm_num) + (1) * h' 4 (by norm_num) 0 (by norm_num) + (1) * h' 4 (by norm_num) 1 (by norm_num) + (1) * h' 4 (by norm_num) 2 (by norm_num) + (-1) * h' 4 (by norm_num) 3 (by norm_num) + (-1) * h' 4 (by norm_num) 4 (by norm_num) + (-1) * h' 4 (by norm_num) 5 (by norm_num) + (1) * h' 5 (by norm_num) 0 (by norm_num) + (1) * h' 5 (by norm_num) 1 (by norm_num) + (1) * h' 5 (by norm_num) 2 (by norm_num) + (-1) * h' 5 (by norm_num) 3 (by norm_num) + (-1) * h' 5 (by norm_num) 4 (by norm_num) + (-1) * h' 5 (by norm_num) 5 (by norm_num)
      + (-(M : ℤ) ^ 2 * (B 0 + B 1 + B 2 - B 3 - B 4 - B 5)) * hA' + (-(M : ℤ) ^ 2 * yj) * hB'
  have key2 : psum posP Z = psum negP Z + M * (yj * yk) :=
    Nat.eq_of_mul_eq_mul_left hM (by exact_mod_cast key)
  rw [key2]
  constructor
  · intro h
    exact Nat.eq_of_mul_eq_mul_left hM (by omega)
  · intro h
    rw [h]; omega

/-- The 36 constraints `PM(A_s, B_t, Z_{st})`. -/
def pmList (b : ℕ) : List AC := allP.map fun p => AC.pm (b + p.1) (b + 6 + p.2) (Zv b p.1 p.2)

/-- The auxiliary variables `b+48, ..., b+89+m` and their definitions. -/
def defs (m b i j k : ℕ) : List AC :=
  chain j (b + 48) [b + 3, b + 4, b + 5] ++ ([AC.add (b + 51) b (b + 1)] ++
  (chain k (b + 52) [b + 9, b + 10, b + 11] ++ ([AC.add (b + 55) (b + 6) (b + 7)] ++
  (dbl i (b + 56) m ++ (chain (dblEnd i (b + 56) m) (b + 56 + m) (zlist b negP) ++
  chain (Zv b 0 0) (b + 74 + m) (zlist b posMidP))))))

/-- The three equations between the auxiliary variables. -/
def checks (m b : ℕ) : List AC :=
  [AC.add (b + 50) (b + 51) (b + 2), AC.add (b + 54) (b + 55) (b + 8),
   AC.add (b + 73 + m) (b + 89 + m) (Zv b 5 5)]

/-- The constraints for `y_i = y_j * y_k`, with fresh variables `b, ..., b+89+m`. -/
def mulGadget (m b i j k : ℕ) : List AC := pmList b ++ (defs m b i j k ++ checks m b)

theorem defs_length (m b i j k : ℕ) : (defs m b i j k).length = 42 + m := by
  simp only [defs, List.length_append, chain_length, dbl_length, zlist, List.length_map, negP,
    posMidP, List.length_cons, List.length_nil]
  omega

theorem mulGadget_length (m b i j k : ℕ) : (mulGadget m b i j k).length = 81 + m := by
  simp only [mulGadget, List.length_append, defs_length, pmList, checks, List.length_map, allP,
    List.length_cons, List.length_nil]
  omega

theorem tri_defs {m b i j k : ℕ} (hi : i < b) (hj : j < b) (hk : k < b) :
    Tri (b + 48) (defs m b i j k) := by
  have hlen : ∀ (P : List (ℕ × ℕ)), (zlist b P).length = P.length := fun P => List.length_map _
  refine tri_append (tri_chain _ (by omega) ?_) (base' := b + 51) ?_ <|
    tri_append (L1 := [AC.add (b + 51) b (b + 1)]) ⟨⟨_, _, rfl, by omega, by omega⟩, trivial⟩
      (base' := b + 52) ?_ <|
    tri_append (tri_chain _ (by omega) ?_) (base' := b + 55) ?_ <|
    tri_append (L1 := [AC.add (b + 55) (b + 6) (b + 7)])
      ⟨⟨_, _, rfl, by omega, by omega⟩, trivial⟩ (base' := b + 56) ?_ <|
    tri_append (tri_dbl m (by omega)) (base' := b + 56 + m) ?_ <|
    tri_append (tri_chain _ (dblEnd_lt (by omega) m) ?_) (base' := b + 74 + m) ?_ <|
    tri_chain _ (by unfold Zv; omega) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    omega
  · simp only [chain_length, List.length_cons, List.length_nil]
  · simp only [List.length_cons, List.length_nil]
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    omega
  · simp only [chain_length, List.length_cons, List.length_nil]
  · simp only [List.length_cons, List.length_nil]
  · rw [dbl_length]
  · intro x hx
    have := zlist_lt negP_lt x hx
    omega
  · rw [chain_length, hlen]
    simp only [negP, List.length_cons, List.length_nil]
    omega
  · intro x hx
    have := zlist_lt posMidP_lt x hx
    omega

theorem pm_eq {M b : ℕ} {val : ℕ → ℕ} (hpm : AllHold M val (pmList b)) :
    ∀ s < 6, ∀ t < 6,
      (M * val (b + s) + 5) * (M * val (b + 6 + t) + 7) = M * val (Zv b s t) + 3 := by
  intro s hs t ht
  have hmem : AC.pm (b + s) (b + 6 + t) (Zv b s t) ∈ pmList b :=
    List.mem_map.mpr ⟨(s, t), allP_mem s hs t ht, rfl⟩
  exact (hpm _ hmem).2.2

/-- Given the definitions, the three checks say exactly: the two linear equations (3) and the
product equation (4) of the paper. -/
theorem checks_iff {m b i j k : ℕ} {val : ℕ → ℕ} (hd : AllHold (2 ^ m) val (defs m b i j k)) :
    AllHold (2 ^ m) val (checks m b) ↔
      (val j + val (b + 3) + val (b + 4) + val (b + 5) = val b + val (b + 1) + val (b + 2)) ∧
      (val k + val (b + 9) + val (b + 10) + val (b + 11) =
        val (b + 6) + val (b + 7) + val (b + 8)) ∧
      (2 ^ m * val i + psum negP (fun s t => val (Zv b s t)) =
        psum posP fun s t => val (Zv b s t)) := by
  simp only [defs, allHold_append, allHold_cons, allHold_nil, and_true] at hd
  obtain ⟨hA, hRA, hB, hRB, hdbl, hl, hr⟩ := hd
  have h50 := chain_sound [b + 3, b + 4, b + 5] (e := b + 50) (List.cons_ne_nil _ _)
    (by simp only [List.length_cons, List.length_nil]) hA
  have h51 : val (b + 51) = val b + val (b + 1) := hRA
  have h54 := chain_sound [b + 9, b + 10, b + 11] (e := b + 54) (List.cons_ne_nil _ _)
    (by simp only [List.length_cons, List.length_nil]) hB
  have h55 : val (b + 55) = val (b + 6) + val (b + 7) := hRB
  have hD := dbl_sound m hdbl
  have h73 := chain_sound (zlist b negP) (e := b + 73 + m)
    (by simp [zlist, negP])
    (by simp only [zlist, negP, List.length_map, List.length_cons, List.length_nil]; omega) hl
  have h89 := chain_sound (zlist b posMidP) (e := b + 89 + m)
    (by simp [zlist, posMidP])
    (by simp only [zlist, posMidP, List.length_map, List.length_cons, List.length_nil]; omega) hr
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h50 h54
  rw [hD, sum_zlist] at h73
  rw [sum_zlist] at h89
  have hc : AllHold (2 ^ m) val (checks m b) ↔
      val (b + 50) = val (b + 51) + val (b + 2) ∧ val (b + 54) = val (b + 55) + val (b + 8) ∧
        val (b + 73 + m) = val (b + 89 + m) + val (Zv b 5 5) := by
    simp only [checks, allHold_cons, allHold_nil, and_true, AC.Holds]
  rw [hc, h50, h51, h54, h55, h73, h89, psum_posP]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by omega, by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by omega, by omega, by omega⟩

theorem mulGadget_sound {m b i j k : ℕ} {val : ℕ → ℕ}
    (h : AllHold (2 ^ m) val (mulGadget m b i j k)) : val i = val j * val k := by
  obtain ⟨hpm, hd, hc⟩ : AllHold (2 ^ m) val (pmList b) ∧ AllHold (2 ^ m) val (defs m b i j k) ∧
      AllHold (2 ^ m) val (checks m b) := by
    simpa only [mulGadget, allHold_append] using h
  obtain ⟨hA, hB, hP⟩ := (checks_iff hd).mp hc
  exact (signed_sum (by positivity) (A := fun s => val (b + s)) (B := fun t => val (b + 6 + t))
    (Z := fun s t => val (Zv b s t)) (pm_eq hpm) hA hB).mp hP

/-- Corollary 12 of the paper for the modulus `M` and the residue `r`: every multiple `M·v` is
`p₀+p₁+p₂-p₃-p₄-p₅` with primes `p_s ≡ r (mod M)`. -/
def SixPrimes (M r : ℕ) : Prop :=
  ∀ v : ℕ, ∃ p : ℕ → ℕ, (∀ s < 6, (p s).Prime ∧ p s % M = r) ∧
    p 0 + p 1 + p 2 = p 3 + p 4 + p 5 + M * v

theorem mulGadget_complete {m b i j k : ℕ} (hm : m = 4) (h5 : SixPrimes (2 ^ m) 5)
    (h7 : SixPrimes (2 ^ m) 7)
    (hi : i < b) (hj : j < b) (hk : k < b) (y : ℕ → ℕ) (hy : y i = y j * y k) :
    ∃ val : ℕ → ℕ, (∀ u < b, val u = y u) ∧ AllHold (2 ^ m) val (mulGadget m b i j k) := by
  have h16 : 2 ^ m = 16 := by rw [hm]; norm_num
  have hMpos : 0 < 2 ^ m := by positivity
  obtain ⟨a, ha, hasum⟩ := h5 (y j)
  obtain ⟨c, hc, hcsum⟩ := h7 (y k)
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℕ, ∀ s, A s = a s / 2 ^ m := ⟨_, fun _ => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ → ℕ, ∀ t, B t = c t / 2 ^ m := ⟨_, fun _ => rfl⟩
  have haA : ∀ s < 6, 2 ^ m * A s + 5 = a s := fun s hs => by
    have := Nat.div_add_mod (a s) (2 ^ m)
    rw [(ha s hs).2] at this
    rw [hA]; exact this
  have hcB : ∀ t < 6, 2 ^ m * B t + 7 = c t := fun t ht => by
    have := Nat.div_add_mod (c t) (2 ^ m)
    rw [(hc t ht).2] at this
    rw [hB]; exact this
  obtain ⟨Z, hZ⟩ : ∃ Z : ℕ → ℕ → ℕ, ∀ s t, Z s t = 2 ^ m * A s * B t + 7 * A s + 5 * B t + 2 :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨val1, hval1⟩ : ∃ val1 : ℕ → ℕ, ∀ u, val1 u = if u < b then y u else
      if u < b + 6 then A (u - b) else if u < b + 12 then B (u - b - 6) else
      if u < b + 48 then Z ((u - b - 12) / 6) ((u - b - 12) % 6) else 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨val, hag, hd⟩ := tri_extend (2 ^ m) (tri_defs (m := m) hi hj hk) val1
  have v_lt : ∀ u < b, val u = y u := fun u hu => by
    rw [hag u (by omega), hval1, ite_eq_left hu]
  have vA : ∀ s < 6, val (b + s) = A s := fun s hs => by
    rw [hag _ (by omega), hval1, ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 1; omega
  have vB : ∀ t < 6, val (b + 6 + t) = B t := fun t ht => by
    rw [hag _ (by omega), hval1, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 1; omega
  have vZ : ∀ s < 6, ∀ t < 6, val (Zv b s t) = Z s t := fun s hs t ht => by
    unfold Zv
    rw [hag _ (by omega), hval1, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega)]
    have e1 : (b + 12 + 6 * s + t - b - 12) / 6 = s := by omega
    have e2 : (b + 12 + 6 * s + t - b - 12) % 6 = t := by omega
    rw [e1, e2]
  have hpm : AllHold (2 ^ m) val (pmList b) := by
    intro c' hc'
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc'
    obtain ⟨hs, ht⟩ := allP_lt p hp
    show (2 ^ m * val (b + p.1) + 5).Prime ∧ (2 ^ m * val (b + 6 + p.2) + 7).Prime ∧
      (2 ^ m * val (b + p.1) + 5) * (2 ^ m * val (b + 6 + p.2) + 7) =
        2 ^ m * val (Zv b p.1 p.2) + 3
    rw [vA _ hs, vB _ ht, vZ _ hs _ ht, hZ]
    refine ⟨by rw [haA _ hs]; exact (ha _ hs).1, by rw [hcB _ ht]; exact (hc _ ht).1, by rw [h16]; ring⟩
  have h0 := haA 0 (by norm_num)
  have h1 := haA 1 (by norm_num)
  have h2 := haA 2 (by norm_num)
  have h3 := haA 3 (by norm_num)
  have h4 := haA 4 (by norm_num)
  have h5' := haA 5 (by norm_num)
  have g0 := hcB 0 (by norm_num)
  have g1 := hcB 1 (by norm_num)
  have g2 := hcB 2 (by norm_num)
  have g3 := hcB 3 (by norm_num)
  have g4 := hcB 4 (by norm_num)
  have g5 := hcB 5 (by norm_num)
  have hlinA : val j + val (b + 3) + val (b + 4) + val (b + 5) =
      val b + val (b + 1) + val (b + 2) := by
    rw [v_lt j hj, vA 3 (by norm_num), vA 4 (by norm_num), vA 5 (by norm_num),
      show val b = A 0 from vA 0 (by norm_num), vA 1 (by norm_num), vA 2 (by norm_num)]
    apply Nat.eq_of_mul_eq_mul_left hMpos
    simp only [Nat.mul_add]
    omega
  have hlinB : val k + val (b + 9) + val (b + 10) + val (b + 11) =
      val (b + 6) + val (b + 7) + val (b + 8) := by
    rw [v_lt k hk, show val (b + 9) = B 3 from vB 3 (by norm_num),
      show val (b + 10) = B 4 from vB 4 (by norm_num),
      show val (b + 11) = B 5 from vB 5 (by norm_num),
      show val (b + 6) = B 0 from vB 0 (by norm_num),
      show val (b + 7) = B 1 from vB 1 (by norm_num),
      show val (b + 8) = B 2 from vB 2 (by norm_num)]
    apply Nat.eq_of_mul_eq_mul_left hMpos
    simp only [Nat.mul_add]
    omega
  have hprod : 2 ^ m * val i + psum negP (fun s t => val (Zv b s t)) =
      psum posP fun s t => val (Zv b s t) :=
    (signed_sum hMpos (A := fun s => val (b + s)) (B := fun t => val (b + 6 + t))
      (Z := fun s t => val (Zv b s t)) (pm_eq hpm) hlinA hlinB).mpr
      (by rw [v_lt i hi, v_lt j hj, v_lt k hk]; exact hy)
  refine ⟨val, v_lt, ?_⟩
  simp only [mulGadget, allHold_append]
  exact ⟨hpm, hd, (checks_iff hd).mpr ⟨hlinA, hlinB, hprod⟩⟩

/-! ### The whole system -/

/-- Number of fresh variables reserved for each equation. -/
def blk (m : ℕ) : ℕ := 90 + m

def eqGadget (m b : ℕ) : DEq → List AC
  | .one i => [AC.one i]
  | .add i j k => [AC.add i j k]
  | .mul i j k => mulGadget m b i j k

def compileAux (m : ℕ) : ℕ → List DEq → List AC
  | _, [] => []
  | b, e :: D => eqGadget m b e ++ compileAux m (b + blk m) D

theorem eqGadget_sound {m b : ℕ} {e : DEq} {val : ℕ → ℕ}
    (h : AllHold (2 ^ m) val (eqGadget m b e)) : e.Holds val := by
  cases e with
  | one i => exact h _ List.mem_cons_self
  | add i j k => exact h _ List.mem_cons_self
  | mul i j k => exact mulGadget_sound h

theorem eqGadget_complete {m b : ℕ} (hm : m = 4) (h5 : SixPrimes (2 ^ m) 5)
    (h7 : SixPrimes (2 ^ m) 7)
    {e : DEq} (hv : ∀ u ∈ e.vars, u < b) (y : ℕ → ℕ) (hy : e.Holds y) :
    ∃ val : ℕ → ℕ, (∀ u < b, val u = y u) ∧ AllHold (2 ^ m) val (eqGadget m b e) := by
  cases e with
  | one i => exact ⟨y, fun _ _ => rfl, allHold_cons.mpr ⟨hy, allHold_nil⟩⟩
  | add i j k => exact ⟨y, fun _ _ => rfl, allHold_cons.mpr ⟨hy, allHold_nil⟩⟩
  | mul i j k =>
    simp only [DEq.vars, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hv
    exact mulGadget_complete hm h5 h7 hv.1 hv.2.1 hv.2.2 y hy

theorem eqGadget_vars {m b : ℕ} {e : DEq} (hv : ∀ u ∈ e.vars, u < b) :
    ∀ c ∈ eqGadget m b e, ∀ u ∈ c.vars, u < b + blk m := by
  cases e with
  | one i =>
    intro c hc u hu
    simp only [eqGadget, List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    exact Nat.lt_add_right _ (hv u hu)
  | add i j k =>
    intro c hc u hu
    simp only [eqGadget, List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    exact Nat.lt_add_right _ (hv u hu)
  | mul i j k =>
    simp only [DEq.vars, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hv
    intro c hc u hu
    simp only [eqGadget, mulGadget, List.mem_append] at hc
    unfold blk
    rcases hc with hc | hc | hc
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
      obtain ⟨hs, ht⟩ := allP_lt p hp
      simp only [AC.vars, Zv, List.mem_cons, List.not_mem_nil, or_false] at hu
      omega
    · have := tri_vars (tri_defs (m := m) hv.1 hv.2.1 hv.2.2) c hc u hu
      rw [defs_length] at this
      omega
    · simp only [checks, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;>
        simp only [AC.vars, Zv, List.mem_cons, List.not_mem_nil, or_false] at hu <;> omega

theorem eqGadget_length (m b : ℕ) (e : DEq) : (eqGadget m b e).length ≤ 81 + m := by
  cases e with
  | one i => simp only [eqGadget, List.length_cons, List.length_nil]; omega
  | add i j k => simp only [eqGadget, List.length_cons, List.length_nil]; omega
  | mul i j k => simp only [eqGadget, mulGadget_length]; exact le_refl _

theorem compile_sound {m : ℕ} {val : ℕ → ℕ} : ∀ (D : List DEq) (b : ℕ),
    AllHold (2 ^ m) val (compileAux m b D) → ∀ e ∈ D, e.Holds val
  | [], _, _ => fun _ he => absurd he List.not_mem_nil
  | e :: D, b, h => by
    obtain ⟨h1, h2⟩ := allHold_append.mp h
    intro e' he'
    rcases List.mem_cons.mp he' with rfl | hmem
    · exact eqGadget_sound h1
    · exact compile_sound D _ h2 e' hmem

theorem compile_complete {m : ℕ} (hm : m = 4) (h5 : SixPrimes (2 ^ m) 5)
    (h7 : SixPrimes (2 ^ m) 7) :
    ∀ (D : List DEq) (b : ℕ) (y : ℕ → ℕ), (∀ e ∈ D, ∀ u ∈ e.vars, u < b) →
      (∀ e ∈ D, e.Holds y) →
      ∃ val : ℕ → ℕ, (∀ u < b, val u = y u) ∧ AllHold (2 ^ m) val (compileAux m b D)
  | [], _, y, _, _ => ⟨y, fun _ _ => rfl, allHold_nil⟩
  | e :: D, b, y, hv, hy => by
    obtain ⟨val1, hag1, hg⟩ :=
      eqGadget_complete hm h5 h7 (hv e List.mem_cons_self) y (hy e List.mem_cons_self)
    have hv' : ∀ e' ∈ D, ∀ u ∈ e'.vars, u < b + blk m := fun e' he' u hu =>
      Nat.lt_add_right _ (hv e' (List.mem_cons_of_mem _ he') u hu)
    have hy' : ∀ e' ∈ D, e'.Holds val1 := fun e' he' =>
      (DEq.holds_congr fun u hu => hag1 u (hv e' (List.mem_cons_of_mem _ he') u hu)).mpr
        (hy e' (List.mem_cons_of_mem _ he'))
    obtain ⟨val, hag, hall⟩ := compile_complete hm h5 h7 D (b + blk m) val1 hv' hy'
    refine ⟨val, fun u hu => by rw [hag u (by omega), hag1 u hu], allHold_append.mpr ⟨?_, hall⟩⟩
    exact (allHold_congr fun c hc u hu =>
      hag u (eqGadget_vars (hv e List.mem_cons_self) c hc u hu)).mpr hg

theorem compile_vars {m : ℕ} : ∀ (D : List DEq) (b : ℕ), (∀ e ∈ D, ∀ u ∈ e.vars, u < b) →
    ∀ c ∈ compileAux m b D, ∀ u ∈ c.vars, u < b + blk m * D.length
  | [], _, _ => fun _ hc => absurd hc List.not_mem_nil
  | e :: D, b, hv => by
    intro c hc u hu
    simp only [List.length_cons, Nat.mul_succ]
    rcases List.mem_append.mp hc with h | h
    · have := eqGadget_vars (hv e List.mem_cons_self) c h u hu
      omega
    · have := compile_vars D (b + blk m) (fun e' he' u hu =>
        Nat.lt_add_right _ (hv e' (List.mem_cons_of_mem _ he') u hu)) c h u hu
      omega

theorem compile_length (m : ℕ) : ∀ (D : List DEq) (b : ℕ),
    (compileAux m b D).length ≤ (81 + m) * D.length
  | [], _ => by simp [compileAux]
  | e :: D, b => by
    simp only [compileAux, List.length_append, List.length_cons, Nat.mul_succ]
    have h1 := eqGadget_length m b e
    have h2 := compile_length m D (b + blk m)
    omega

end Circ
