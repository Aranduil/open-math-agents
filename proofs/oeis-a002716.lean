import OMAStatements.S_oeis_a002716

open OMA.S_oeis_a002716

theorem OMA.solution : type_of% @OMA.S_oeis_a002716.main :=
  Nat.rec rfl (fun n ih => by
    simp [a, mul_add, pow_succ, pow_mul, ih]
    ring)
