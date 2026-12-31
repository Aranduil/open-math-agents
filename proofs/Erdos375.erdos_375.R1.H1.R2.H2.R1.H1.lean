import OMAReductions.R_Erdos375_erdos_375_R1_H1_R2_H2_R1

-- Step Erdos375.erdos_375.R1.H1.R2.H2.R1.H1: hypothesis H1 of reduction Erdos375.erdos_375.R1.H1.R2.H2.R1
-- Credit: @leonardofz
-- H1 := ∀ p q : ℕ, p ≤ 300 → 4 * 10^18 < p → p.Prime → q.Prime → p < q →     (∀ r, p < r → r < q → ¬ r.Prime) → q ≤ p + p.sqrt + 1

theorem OMA.solution : OMA.R_Erdos375_erdos_375_R1_H1_R2_H2_R1.H1 := by
  intro p q h1 h2 _ _ _ _
  omega
