import OMAStatements.S_oeis_a004257

theorem OMA.solution : type_of% @OMA.S_oeis_a004257.main := by
  intro n _
  simp [-Int.log_natCast, OMA.S_oeis_a004257.a, round_eq_div,
    ← Int.log_natCast (R := ℝ), ← Real.floor_logb_natCast, Real.logb_pow, two_mul]
  generalize Real.logb 2 n = x
  have := Int.le_floor_add x x
  have := Int.le_floor_add_floor x x
  omega
