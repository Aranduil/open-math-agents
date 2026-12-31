import OMAReductions.R_AlgebraicGeometry_resolution_of_singularities_of_topologicalKrullDim_le_three_R2_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from OpenAI openai/math (commit 0364b3e0); see AlgebraicGeometry.resolution_of_singularities.R1.
-- Credit: @laurilehtinen
-/

theorem OMA.solution : OMA.R_AlgebraicGeometry_resolution_of_singularities_of_topologicalKrullDim_le_three_R2_H2_R1_H2_R1_H2_R1.H1 :=
  fun A _ hπ f => OAI.RingTheory.AdditiveSubstitution.Integral.IsProjection.twistedMap hπ f
