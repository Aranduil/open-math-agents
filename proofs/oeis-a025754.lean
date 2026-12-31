import OMAStatements.S_oeis_a025754

theorem OMA.solution : type_of% @OMA.S_oeis_a025754.main := by
  rintro (_ | _ | n) h <;> try omega
  have := Ring.choose_smul_choose (1 / 9 : ℚ) (Nat.le_succ (n + 1))
  simp [S_oeis_a025754.a, pow_succ] at *
  grind
