import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1

theorem OMA.solution :
    OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro n h2 _ hmem
  exfalso
  have hodd : ∀ x ∈ ([2159, 2255, 2367, 2463, 2495, 2651, 2815, 2843, 2879, 2919, 2943, 2983, 3163, 3183, 3263, 3279, 3391, 3487, 3519, 3839, 3867, 3943, 4007, 4187, 4207] : List ℕ), x % 2 = 1 := by decide
  have hx := hodd (n % 8192) hmem
  omega
