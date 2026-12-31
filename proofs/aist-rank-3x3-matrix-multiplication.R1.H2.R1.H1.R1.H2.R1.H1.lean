import OMAReductions.R_aist_rank_3x3_matrix_multiplication_R1_H2_R1_H1_R1_H2_R1

-- Step aist-rank-3x3-matrix-multiplication.R1.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction aist-rank-3x3-matrix-multiplication.R1.H2.R1.H1.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ (V : Type) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]     (S T : Submodule ℚ V), finrank ℚ T ≤ 9 → ∀ Z : Set V, 0 ∈ Z →     span ℚ Z = S ⊔ T →     ∃ f : Fin 9 → V, (∀ i, f i ∈ Z) ∧ S ⊔ T ≤ span ℚ (Set.range f) ⊔ S

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7edee2b01a4cc8ce3a40c2f0c0e27c8e18295c39/reductions/aist-rank-3x3-matrix-multiplication.R1.H2.R1.H1.R1.H2.R1.lean#L52-L89
-- Credit: @neurofoo (extractNine)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/375705
-- Credit: @nobody519 (rank-nullity and basis extraction)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/402810
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/405028
-- Credit: @iKzN (parent formulation, slice coordinates and related normalization)
theorem OMA.solution : OMA.R_aist_rank_3x3_matrix_multiplication_R1_H2_R1_H1_R1_H2_R1.H1 := by
  exact OMA.R_aist_rank_3x3_matrix_multiplication_R1_H2_R1_H1_R1_H2_R1.extractNine
