import OMAReductions.R_Erdos41_erdos_41_R3_H2_R1_H2_R1

/-!
Proof of `Erdos41.erdos_41.R3.H2.R1.H2.R1.H2` from the contradiction between `¬ A.Nonempty`
and `A.Infinite`.
-/

theorem OMA.solution : OMA.R_Erdos41_erdos_41_R3_H2_R1_H2_R1.H2 := by
  intro A hne _ _ hinf
  exact (hne hinf.nonempty).elim
