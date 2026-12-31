-- Credit: @GusEllerm
import OMAReductions.R_mo_78026_R2_H2_R1_H2_R1_H2_R1_H2_R1

open scoped Manifold ContDiff

theorem OMA.solution : OMA.R_mo_78026_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  fun _ _ _ _ _ _ _ _ _ _ hF r => (contMDiff_const (I' := 𝓘(ℝ)) (c := r)).smul hF
