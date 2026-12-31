import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R3_H2_R1_H1_R1

/-
Vacuous degree-split branch: the hypotheses `2 < Module.finrank ℚ K` and
`Module.finrank ℚ K = 1` are contradictory. This resolves
`WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R2.H1.R3.H2.R1.H1.R1.H2`.

Author: Xavier Butler (with AI research assistance).
-/

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R3_H2_R1_H1_R1.H2 := by
  intro K _ _ _ E _ hgt heq
  omega
