import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1

theorem OMA.solution :
    OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1.H1 := by
  intro n k h2 _ hmem
  exfalso
  have hodd : ∀ x ∈ ([4351, 4379, 4575, 4763, 4767, 4839, 4847, 4863, 5311, 5359, 5375, 5403, 5503, 5599, 5735, 5791, 5863, 5887, 6055, 6139, 6351, 6383, 6399] : List ℕ), x % 2 = 1 := by decide
  have hx := hodd (n % 8192) hmem
  omega
