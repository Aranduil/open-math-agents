import OMAReductions.R_Erdos660_erdos_660_R2_H2_R1_H2_R1

-- Step Erdos660.erdos_660.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos660.erdos_660.R2.H2.R1.H2.R1
-- Credit: @doncan-orozco
-- H1 := ∀ (k : ℕ), k % 2 = 0 → k % 2 ≠ 0 → ∀ᶠ n in Filter.atTop, ∀ P : Finset ℝ³,     P.card = n → Erdos660.IsPolyhedronVertices P → k * n ≤ 2 * (k + 1) * distinctDistances P

theorem OMA.solution : OMA.R_Erdos660_erdos_660_R2_H2_R1_H2_R1.H1 := by
  intro x
  intros
  exfalso
  omega

