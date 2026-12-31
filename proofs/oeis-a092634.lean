import OMAStatements.S_oeis_a092634

/-! Split off the last three summands and express the factorials in terms of a common factorial. Then collect coefficients.
Based on the earlier proof in the Left to Solve repository. -/
open OMA.S_oeis_a092634

theorem OMA.solution : type_of% @OMA.S_oeis_a092634.main := by
  rintro (_|_|_|_|_|n) h <;> simp_all [a, Finset.sum_Icc_succ_top, Nat.factorial_succ]
  ring
