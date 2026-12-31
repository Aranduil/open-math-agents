-- Credit: @GusEllerm

import OMAReductions.R_mo_409550_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_mo_409550_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m c y x hne
  by_cases hy : y = 1
  · rcases hne with hne | ⟨i, hi⟩
    · exact absurd hy hne
    · refine ⟨i.succ, ?_⟩
      simp only [OAI.PiExponent.FormalBranchEvaluation.branchCoordinates, Fin.cases_succ, hy, sub_self,
        PowerSeries.subst_zero_of_constantCoeff_zero PowerSeries.constantCoeff_log, sub_zero]
      exact sub_ne_zero.mpr hi
  · refine ⟨0, ?_⟩
    simp only [OAI.PiExponent.FormalBranchEvaluation.branchCoordinates, Fin.cases_zero]
    exact sub_ne_zero.mpr hy
