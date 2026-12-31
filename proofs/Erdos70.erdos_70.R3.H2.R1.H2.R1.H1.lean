import OMAReductions.R_Erdos70_erdos_70_R3_H2_R1_H2_R1

-- Step Erdos70.erdos_70.R3.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos70.erdos_70.R3.H2.R1.H2.R1
-- Credit: @s618392
-- H1 := ∀ (n : ℕ), n % 2 = 0 → 2 ≤ n → Odd n → Erdos70.RealCardinalRamsey3 (ω * 2) n

theorem OMA.solution : OMA.R_Erdos70_erdos_70_R3_H2_R1_H2_R1.H1 := by
  intro n h0 _ hodd
  rcases hodd with ⟨k, rfl⟩
  omega

