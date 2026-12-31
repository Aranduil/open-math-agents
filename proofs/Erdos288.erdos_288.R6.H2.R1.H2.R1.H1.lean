import OMAReductions.R_Erdos288_erdos_288_R6_H2_R1_H2_R1

-- Step Erdos288.erdos_288.R6.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos288.erdos_288.R6.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ m : ℕ, ∀ᶠ b : ℕ in atTop, ∀ d : ℕ, b^2 < d →     (∀ p ∈ (Ioc (b/2) b).filter Nat.Prime,       ∃ y : ℕ, y ≤ d ∧ d ≤ y+b ∧ p^2 ∣ y+p) → b^m < d

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/426b418f6e2c4e5b0bb72bc181a01236c23b23c7/reductions/Erdos288.erdos_288.R6.H2.R1.H2.R1.lean#L632
-- Credit: @kumagi (H1_holds, proved by escape)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/426b418f6e2c4e5b0bb72bc181a01236c23b23c7/reductions/Erdos288.erdos_288.R6.H2.R1.lean
-- Credit: @Ho2ru (parent reduction and dyadic prime estimate)
theorem OMA.solution : OMA.R_Erdos288_erdos_288_R6_H2_R1_H2_R1.H1 := by
  exact OMA.R_Erdos288_erdos_288_R6_H2_R1_H2_R1.H1_holds
