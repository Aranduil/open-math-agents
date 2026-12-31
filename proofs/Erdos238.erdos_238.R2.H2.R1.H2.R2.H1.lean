import OMAReductions.R_Erdos238_erdos_238_R2_H2_R1_H2_R2

-- Credit: @sashaMSU
-- Every window is empty, hence all 2^n weights are one.
theorem OMA.solution : OMA.R_Erdos238_erdos_238_R2_H2_R1_H2_R2.H1 := by
  intro b
  refine ⟨1, fun t _ => ⟨0, fun n _ => ?_⟩⟩
  simp
