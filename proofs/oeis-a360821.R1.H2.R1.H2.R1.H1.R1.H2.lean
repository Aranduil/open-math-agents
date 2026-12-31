import OMAReductions.R_oeis_a360821_R1_H2_R1_H2_R1_H1_R1

/-!
Contradiction between a <= 300 and 887 <= a.
-/

theorem OMA.solution : OMA.R_oeis_a360821_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro a b _ h1 h2
  omega
