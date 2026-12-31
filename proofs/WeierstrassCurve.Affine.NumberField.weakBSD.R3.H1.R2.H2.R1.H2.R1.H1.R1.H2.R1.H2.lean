import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1

/-
Vacuous degree-split branch: the hypotheses `2 < Module.finrank ℚ K` and
`Module.finrank ℚ K = 1` are contradictory. This resolves
`WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H2.R1.H2.R1.H1.R1.H2.R1.H2`.

Author: Xavier Butler (with AI research assistance).
-/

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro K _ _ _ E _ F G n hgt _ _ heq
  omega
