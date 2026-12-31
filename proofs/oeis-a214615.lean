import OMAStatements.S_oeis_a214615

/-! Analyze initial indices separately and simplify shifted factorial or recurrence terms in the remaining identity.
Based on the earlier proof in the Left to Solve repository. -/
open OMA.S_oeis_a214615

theorem OMA.solution : type_of% @OMA.S_oeis_a214615.main := by
  rintro (_|_|n) h <;> simp_all [a, meixner] <;> ring
