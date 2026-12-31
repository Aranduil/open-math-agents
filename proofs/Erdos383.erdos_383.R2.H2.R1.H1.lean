import OMAReductions.R_Erdos383_erdos_383_R2_H2_R1

-- Step Erdos383.erdos_383.R2.H2.R1.H1: hypothesis H1 of reduction Erdos383.erdos_383.R2.H2.R1
-- Credit: @doncan-orozco
-- H1 := ∀ (k : ℕ), k % 2 = 0 → k % 2 ≠ 0 →     {p : ℕ | p.Prime ∧ Nat.maxPrimeFac (∏ i ∈ Finset.Icc 0 k, (p ^ 2 + i)) = p}.Infinite

theorem OMA.solution : OMA.R_Erdos383_erdos_383_R2_H2_R1.H1 := by
  intro x
  intros
  exfalso
  omega

