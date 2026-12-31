import OMAReductions.R_Erdos120_erdos_120_R3_H2_R1_H2_R1

/-!
Proof of `Erdos120.erdos_120.R3.H2.R1.H2.R1.H2` from the contradiction between `¬ A.Nonempty`
and `A.Infinite`.
-/

theorem OMA.solution : OMA.R_Erdos120_erdos_120_R3_H2_R1_H2_R1.H2 := by
  intro A hne _ hinf
  exact (hne hinf.nonempty).elim
