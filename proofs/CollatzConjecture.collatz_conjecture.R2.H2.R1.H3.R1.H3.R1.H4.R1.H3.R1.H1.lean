import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1

theorem OMA.solution :
    OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1.H1 := by
  intro n h2 _ hmem
  exfalso
  have hodd : ∀ x ∈ ([4287, 4303, 4415, 4511, 4543, 4699, 4863, 4891, 4967, 4991, 5211, 5231, 5311, 5503, 5535, 5567, 5735, 5887, 5915, 5991, 6015, 6055, 6139, 6235, 6255] : List ℕ), x % 2 = 1 := by decide
  have hx := hodd (n % 8192) hmem
  omega
