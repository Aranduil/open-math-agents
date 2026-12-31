import OMAStatements.S_oeis_a087208

/-! Subtract the defining recurrence at consecutive indices. The two constant terms cancel.
Based on the earlier proof in the Left to Solve repository. -/
open OMA.S_oeis_a087208

theorem OMA.solution : type_of% @OMA.S_oeis_a087208.main := by
  rintro (_|_|_|n) h <;> simp_all [a] <;> ring
