import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1

theorem OMA.solution :
    OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro n k h2 _ hmem
  exfalso
  have hodd : ∀ x ∈ ([4187, 4207, 4263, 4423, 4511, 4543, 4607, 4635, 4775, 4891, 4991, 5211, 5231, 5287, 5351, 5447, 5535, 5567, 5631, 5659, 5915, 6015, 6207] : List ℕ), x % 2 = 1 := by decide
  have hx := hodd (n % 8192) hmem
  omega
