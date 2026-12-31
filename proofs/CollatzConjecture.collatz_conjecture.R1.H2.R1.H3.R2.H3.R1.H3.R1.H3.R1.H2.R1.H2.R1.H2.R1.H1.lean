import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution :
    OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n k h2 _ hmem
  exfalso
  have hodd : ∀ x ∈ ([2159, 2215, 2279, 2375, 2463, 2495, 2559, 2727, 2811, 2843, 2943, 3055, 3163, 3183, 3239, 3303, 3399, 3487, 3519, 3583, 3611, 3751, 3867, 3931] : List ℕ), x % 2 = 1 := by decide
  have hx := hodd (n % 8192) hmem
  omega
