import S2P.TheoremA

/-! Axiom audit, and a concrete instance showing the hypotheses can be met. -/

#print axioms S2P.no_S2_protocol
#print axioms S2P.card_caught_le
#print axioms S2P.exists_cover

open S2P in
/-- 2 x 8 matrices, m = 1, one-bit certificates, depth-1 trees: no protocol. -/
example (T : Bool → Bool → DTree (Cell (Fin 2) (Fin 8))) (hk : ∀ y z, (T y z).depth ≤ 1) :
    ¬ Correct 1 T :=
  no_S2_protocol 1 1 1 T (by simp) (by simp) hk (by norm_num) (by simp) (by simp)

open S2P Finset in
/-- `Correct` is satisfiable: with one row and one column, reading the single cell of the
second matrix is a correct protocol. -/
example : Correct (R := Fin 1) (C := Fin 1) (Y := Unit) (Z := Unit) 1
    (fun _ _ => DTree.node (true, 0, 0) (DTree.leaf false) (DTree.leaf true)) := by
  constructor
  · intro x hx
    refine ⟨(), fun _ => ?_⟩
    obtain ⟨c, hc⟩ := hx.1 0
    have hc0 : c = 0 := Subsingleton.elim _ _
    subst hc0
    have hc' : x (true, 0, 0) = true := by simpa using hc
    simp [DTree.eval, hc']
  · intro x hx
    refine ⟨(), fun _ => ?_⟩
    obtain ⟨r, hr⟩ := card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hx.2)
    have h0 : r = 0 ∧ x (true, r, 0) = false := by simpa using hr
    obtain ⟨hr0, hx0⟩ := h0
    subst hr0
    simp [DTree.eval, hx0]
