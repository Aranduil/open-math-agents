import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1

theorem OMA.solution :
    OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro n k h2 _ hmem
  exfalso
  have hodd : ∀ x ∈ ([6427, 6527, 6623, 6759, 6811, 6887, 6895, 6911, 6975, 7163, 7359, 7407, 7423, 7451, 7551, 7647, 7783, 7835, 7839, 7919, 7935, 7999, 8187] : List ℕ), x % 2 = 1 := by decide
  have hx := hodd (n % 8192) hmem
  omega
