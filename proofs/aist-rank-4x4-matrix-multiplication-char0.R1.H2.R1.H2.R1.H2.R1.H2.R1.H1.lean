import OMAReductions.R_aist_rank_4x4_matrix_multiplication_char0_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step aist-rank-4x4-matrix-multiplication-char0.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction aist-rank-4x4-matrix-multiplication-char0.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @huurou
-- Source: reductions/aist-rank-4x4-matrix-multiplication-char0.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean#extractSixteen (PR #405187)
-- Credit: @neurofoo (extractSixteen), adapted from the section argument of @nobody519 (PR #375705).
-- The parent reduction also credits @iKzN (affine coordinates and dual test, PR #398016)
-- and @jmillertasirio (dual extension, PR #399637).
-- H1 := ∀ (V : Type) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]     (S T : Submodule ℚ V), finrank ℚ T ≤ 16 → ∀ Z : Set V, 0 ∈ Z →     span ℚ Z = S ⊔ T →     ∃ f : Fin 16 → V, (∀ i, f i ∈ Z) ∧ S ⊔ T ≤ span ℚ (Set.range f) ⊔ S

theorem OMA.solution : OMA.R_aist_rank_4x4_matrix_multiplication_char0_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact OMA.R_aist_rank_4x4_matrix_multiplication_char0_R1_H2_R1_H2_R1_H2_R1_H2_R1.extractSixteen

