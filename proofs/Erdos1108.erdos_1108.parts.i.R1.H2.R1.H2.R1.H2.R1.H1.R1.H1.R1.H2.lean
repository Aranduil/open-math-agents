import OMAReductions.R_Erdos1108_erdos_1108_parts_i_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

-- Step Erdos1108.erdos_1108.parts.i.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction Erdos1108.erdos_1108.parts.i.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1
-- Credit: @huurou
-- H2 := ∀ p : ℕ, 150 < p → p ≤ 300 → (p = 5 ∨ p = 7) →     Set.Finite {m : ℕ | 10^15 ≤ m ∧ 2 ∣ m ∧ m^p % 24 = 8 ∧       ∀ j : ℕ, 4 ≤ j → m^p / j.factorial % (j+1) ≤ 1}

theorem OMA.solution : OMA.R_Erdos1108_erdos_1108_parts_i_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro p hp _ h
  exfalso
  omega
