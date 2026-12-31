import OMAReductions.R_oeis_a360821_R1_H2_R1_H2_R1_H1_R1

/-!
Contradiction between a <= 150 and 887 <= a.
-/

theorem OMA.solution : OMA.R_oeis_a360821_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro a b h1 h2
  omega
