import OMAStatements.S_oeis_a007484

open OMA.S_oeis_a007484

theorem OMA.solution : type_of% @OMA.S_oeis_a007484.main :=
  Nat.twoStepInduction rfl rfl (fun n i j => by
    simp only [a, b, c] at *; omega)
