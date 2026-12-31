import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1

theorem OMA.solution :
    OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n k h2 _ hmem
  exfalso
  have hodd : ∀ x ∈ ([63, 91, 111, 167, 327, 415, 447, 511, 763, 795, 859, 895, 1007, 1115, 1255, 1351, 1439, 1471, 1535, 1819, 1883, 1919, 2111, 2139] : List ℕ), x % 2 = 1 := by decide
  have hx := hodd (n % 8192) hmem
  omega
