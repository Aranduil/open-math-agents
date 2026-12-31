import OMAStatements.S_mo_311345

-- Problem: mo-311345 (statement written in this run, statements/mo-311345.lean)
-- Credit: @julianibarz

theorem OMA.solution : type_of% @OMA.S_mo_311345.main := by
  norm_num [OMA.S_mo_311345.P, Finset.sum_range_succ, Nat.choose]
