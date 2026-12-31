import OMAReductions.R_mse_468037_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-!
Contradiction between q <= 300 and 1009 <= q.
-/

theorem OMA.solution : OMA.R_mse_468037_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro q m _ h1 _ _ h2
  omega
