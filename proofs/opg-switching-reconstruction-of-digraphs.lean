import OMAStatements.S_opg_switching_reconstruction_of_digraphs

-- The certificate is from @marcusbuffett and @Cameron-Lyons.
-- Vertex 2 has a cyclic out-neighborhood in the first digraph.
-- Pull back the universal quantifier along the alleged isomorphism.
open OMA.S_opg_switching_reconstruction_of_digraphs in
set_option maxRecDepth 8192 in
theorem OMA.solution : type_of% @OMA.S_opg_switching_reconstruction_of_digraphs.main := by
  let G (m : ℕ) (a b : Fin 12) : Prop :=
    a.1 < 11 ∧ b.1 < 11 ∧ a ≠ b ∧ ((1476 : ℕ).testBit ((b.1 + 11 - a.1) % 11) != (m.testBit a.1 != m.testBit b.1))
  let mc : Fin 12 → Fin 12 := ![2, 0, 6, 4, 3, 11, 1, 8, 5, 9, 7, 10]
  let rl (v x : Fin 12) : Fin 12 :=
    if x.1 < 11 then ⟨((![5, 3, 4, 1, 1, 9, 9, 4, 9, 3, 5, 9] v : ℕ) * x.1 + ![7, 6, 0, 0, 0, 9, 6, 0, 6, 6, 7, 9] v) % 11, by omega⟩ else 11
  let eqv (f : Fin 12 → Fin 12) (h : ∀ x y, f x = f y → x = y) : Fin 12 ≃ Fin 12 :=
    Equiv.ofBijective f ⟨fun _ _ => h _ _, Finite.injective_iff_surjective.1 fun _ _ => h _ _⟩
  refine ⟨12, le_rfl, G 79, by unfold Oriented; decide, fun H => ?_⟩
  have ⟨f, hf⟩ := H (G 87) (by unfold Oriented; decide)
    ⟨eqv mc (by decide), fun v => ⟨eqv (rl v) (by revert v; decide), by unfold switch; revert v; decide⟩⟩
  have no : ¬ ∃ v a b c, G 87 v a ∧ G 87 v b ∧ G 87 v c ∧ G 87 a b ∧ G 87 b c ∧ G 87 c a ∧
      ∀ z, G 87 v z → z = a ∨ z = b ∨ z = c := by decide
  apply no
  refine ⟨f 2, f 1, f 5, f 7, ?_⟩
  simp only [← hf]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  rw [f.surjective.forall]
  simp only [← hf, f.injective.eq_iff]
  decide
