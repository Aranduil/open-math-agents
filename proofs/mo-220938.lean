import OMAStatements.S_mo_220938

-- Problem: mo-220938 (statement written in this run, statements/mo-220938.lean)
-- Credit: @julianibarz

theorem OMA.solution : type_of% @OMA.S_mo_220938.main := by
  intro n
  exact_mod_cast
    (succ_mul_catalan_eq_centralBinom n).trans (Nat.centralBinom_eq_two_mul_choose n)
