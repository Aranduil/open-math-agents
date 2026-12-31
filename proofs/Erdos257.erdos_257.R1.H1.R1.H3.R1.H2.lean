import OMAReductions.R_Erdos257_erdos_257_R1_H1_R1_H3_R1

/-!
Proof of `Erdos257.erdos_257.R1.H1.R1.H3.R1.H2` from the contradiction between `¬ A.Nonempty`
and `A.Infinite`.
-/

theorem OMA.solution : OMA.R_Erdos257_erdos_257_R1_H1_R1_H3_R1.H2 := by
  intro A hne hinf
  exact (hne hinf.nonempty).elim
