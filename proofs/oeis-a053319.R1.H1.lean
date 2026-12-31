import OMAReductions.R_oeis_a053319_R1

-- Step oeis-a053319.R1.H1: hypothesis H1 of reduction oeis-a053319.R1
-- Credit: @PythonProgrammer77
-- H1 := ∀ (p : ℕ), p % 2 = 0 → IsTwinLower p → 11 ≤ p →     ∃ q : ℕ, IsTwinLower q ∧ p < q ∧ ((q - p : ℕ) : ℝ) < Real.log ((p : ℝ) + 1) ^ 3

theorem OMA.solution : OMA.R_oeis_a053319_R1.H1 := by
  intro p he hp h
  have e := hp.1.eq_two_or_odd
  omega
