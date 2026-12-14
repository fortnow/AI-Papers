import CircuitsOverSets.Main

/-!
# Inputs `{0}` and `{1}` suffice

Every constant `{n}` is the value of a formula over `{0}`, `{1}`, `+`, `×` with `O(log n)`
nodes (`numeral`), so the reduction can be normalised to use only the inputs `{0}` and `{1}`.
-/

namespace Circ

namespace Formula

/-- `{n}` from `{0}` and `{1}` by binary expansion. -/
def numeral : ℕ → Formula
  | 0 => const 0
  | 1 => const 1
  | n + 2 =>
    if (n + 2) % 2 = 0 then mul (add (const 1) (const 1)) (numeral ((n + 2) / 2))
    else add (mul (add (const 1) (const 1)) (numeral ((n + 2) / 2))) (const 1)
decreasing_by all_goals omega

theorem eval_two : eval (add (const 1) (const 1)) = {2} := by
  ext k
  simp only [mem_add, mem_const, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, rfl, y, rfl, rfl⟩; rfl
  · rintro rfl; exact ⟨1, rfl, 1, rfl, rfl⟩

theorem eval_numeral : ∀ n : ℕ, eval (numeral n) = {n}
  | 0 => by rw [numeral]; rfl
  | 1 => by rw [numeral]; rfl
  | n + 2 => by
    have ih := eval_numeral ((n + 2) / 2)
    rw [numeral]
    split_ifs with h
    · ext k
      rw [mem_mul, eval_two, ih]
      simp only [Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, rfl, y, rfl, rfl⟩; omega
      · intro hk; exact ⟨2, rfl, _, rfl, by omega⟩
    · ext k
      rw [mem_add]
      simp only [mem_mul, eval_two, ih, mem_const, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, ⟨u, rfl, v, rfl, rfl⟩, y, rfl, rfl⟩; omega
      · intro hk; exact ⟨_, ⟨2, rfl, _, rfl, rfl⟩, 1, rfl, by omega⟩

/-- Replace every constant by its numeral. -/
def expand : Formula → Formula
  | const n => numeral n
  | union a b => union (expand a) (expand b)
  | inter a b => inter (expand a) (expand b)
  | compl a => compl (expand a)
  | add a b => add (expand a) (expand b)
  | mul a b => mul (expand a) (expand b)

theorem eval_expand : ∀ F : Formula, eval (expand F) = eval F
  | const n => eval_numeral n
  | union a b => by simp only [expand, eval, eval_expand a, eval_expand b]
  | inter a b => by simp only [expand, eval, eval_expand a, eval_expand b]
  | compl a => by simp only [expand, eval, eval_expand a]
  | add a b => by simp only [expand, eval, eval_expand a, eval_expand b]
  | mul a b => by simp only [expand, eval, eval_expand a, eval_expand b]

/-- All input gates are `{0}` or `{1}`. -/
def Std01 : Formula → Prop
  | const n => n = 0 ∨ n = 1
  | union a b => Std01 a ∧ Std01 b
  | inter a b => Std01 a ∧ Std01 b
  | compl a => Std01 a
  | add a b => Std01 a ∧ Std01 b
  | mul a b => Std01 a ∧ Std01 b

theorem std01_numeral : ∀ n : ℕ, Std01 (numeral n)
  | 0 => by rw [numeral]; exact Or.inl rfl
  | 1 => by rw [numeral]; exact Or.inr rfl
  | n + 2 => by
    have ih := std01_numeral ((n + 2) / 2)
    rw [numeral]
    split_ifs with h
    · exact ⟨⟨Or.inr rfl, Or.inr rfl⟩, ih⟩
    · exact ⟨⟨⟨Or.inr rfl, Or.inr rfl⟩, ih⟩, Or.inr rfl⟩

theorem std01_expand : ∀ F : Formula, Std01 (expand F)
  | const n => std01_numeral n
  | union a b => ⟨std01_expand a, std01_expand b⟩
  | inter a b => ⟨std01_expand a, std01_expand b⟩
  | compl a => std01_expand a
  | add a b => ⟨std01_expand a, std01_expand b⟩
  | mul a b => ⟨std01_expand a, std01_expand b⟩

/-- Number of nodes. -/
def size : Formula → ℕ
  | const _ => 1
  | union a b => size a + size b + 1
  | inter a b => size a + size b + 1
  | compl a => size a + 1
  | add a b => size a + size b + 1
  | mul a b => size a + size b + 1

end Formula

open Formula

/-- The reduction with inputs `{0}`, `{1}` only. -/
def reduce01 (D : List DEq) : Formula := expand (reduce D)

/-- **Theorem 1 with inputs `{0}` and `{1}`.** -/
theorem main_reduction01 (h5 : ThreePrimesMod16 5) (h7 : ThreePrimesMod16 7) (D : List DEq) :
    Std01 (reduce01 D) ∧ ((eval (reduce01 D)).Nonempty ↔ DSolvable D) :=
  ⟨std01_expand _, by rw [reduce01, eval_expand]; exact main_reduction h5 h7 D⟩

end Circ
