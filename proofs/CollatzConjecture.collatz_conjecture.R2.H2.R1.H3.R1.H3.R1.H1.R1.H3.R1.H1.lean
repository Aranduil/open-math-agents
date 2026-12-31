import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro n h2 _ hmem
  have hall : ∀ r ∈ ([463, 487, 495, 623, 719, 839, 927, 1023] : List ℕ), r % 2 = 1 := by
    decide
  have hodd := hall _ hmem
  omega
