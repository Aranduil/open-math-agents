import OMAReductions.R_oeis_a393024_R1_H3_R1_H3_R1_H1_R1

/-!
Contradiction between q <= 150 and 9882673 < q.
-/

theorem OMA.solution : OMA.R_oeis_a393024_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro q r h1 h2
  omega
