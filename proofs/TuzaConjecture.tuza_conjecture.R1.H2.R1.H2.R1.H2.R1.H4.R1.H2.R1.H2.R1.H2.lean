import OMAReductions.R_TuzaConjecture_tuza_conjecture_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1

-- Step TuzaConjecture.tuza_conjecture.R1.H2.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction TuzaConjecture.tuza_conjecture.R1.H2.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1
-- Credit: @doncan-orozco
-- H2 := ∀ (V : Type) [Fintype V] (G : SimpleGraph V), ¬ Nonempty V → 10 < Fintype.card V → 5 ≤ trianglePackingNumber G →     (∀ (k : ℕ) (F : Finset (Sym2 V)), 1 ≤ k → k < trianglePackingNumber G → F.card ≤ 2 * k →       trianglePackingNumber G < trianglePackingNumber (G.deleteEdges (F : Set (Sym2 V))) + k) →     (¬ ∃ m n : ℕ, 0 < m ∧ 0 < n ∧       ∃ f : Fin m ⊕ Fin n ≃ V, ∀ i j, G.Adj (f (.inl i)) (f (.inr j))) →     triangleCoverNumber G ≤ 2 * trianglePackingNumber G

theorem OMA.solution : OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro V _ G hn hc
  exact absurd (Fintype.card_pos_iff.mp (by omega)) hn

