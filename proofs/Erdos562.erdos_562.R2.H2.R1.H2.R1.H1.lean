import OMAReductions.R_Erdos562_erdos_562_R2_H2_R1_H2_R1

-- Step Erdos562.erdos_562.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos562.erdos_562.R2.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ (r : ℕ), r % 2 = 0 → r % 2 ≠ 0 → Odd r → 3 ≤ r → (fun n ↦ log^[r - 1] (hypergraphRamsey r n)) =Θ[atTop] (fun n ↦ (n : ℝ))

theorem OMA.solution : OMA.R_Erdos562_erdos_562_R2_H2_R1_H2_R1.H1 := by
  intro r h0 h1
  exact absurd h0 h1
