import OMAReductions.R_Erdos70_erdos_70_R2_H2_R1_H2_R2_H2_R1

-- Step Erdos70.erdos_70.R2.H2.R1.H2.R2.H2.R1.H2: hypothesis H2 of reduction Erdos70.erdos_70.R2.H2.R1.H2.R2.H2.R1
-- Credit: @doncan-orozco
-- H2 := ∀ (β : Ordinal.{0}) (n : ℕ), ¬ Nonempty (Ordinal.{0}) → n % 4 ≠ 0 → Ordinal.omega0 * 2 + 1 < β →     β.card ≤ Cardinal.aleph0 → 4 ≤ n → Odd n →     Erdos70.OrdinalCardinalRamsey3 (Cardinal.aleph 1).ord β n

theorem OMA.solution : OMA.R_Erdos70_erdos_70_R2_H2_R1_H2_R2_H2_R1.H2 := by
  intro β n hn
  exact absurd ⟨β⟩ hn

