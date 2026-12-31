import OMAReductions.R_SerreUniformity_serre_uniformity_R1_H3_R1_H3_R1_H1_R1

-- Step SerreUniformity.serre_uniformity.R1.H3.R1.H3.R1.H1.R1.H2: hypothesis H2 of reduction SerreUniformity.serre_uniformity.R1.H3.R1.H3.R1.H1.R1
-- Credit: @doncan-orozco
-- The curve E witnesses that WeierstrassCurve is nonempty, contradicting the hypothesis.

theorem OMA.solution : OMA.R_SerreUniformity_serre_uniformity_R1_H3_R1_H3_R1_H1_R1.H2 :=
  fun E _ h => absurd ⟨E⟩ h
