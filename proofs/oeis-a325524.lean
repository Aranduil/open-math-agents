import OMAStatements.S_oeis_a325524

open OMA.S_oeis_a325524

-- Every skipped number must be a multiple of 3 or 4.
theorem OMA.solution : type_of% @OMA.S_oeis_a325524.main := by
  rintro x y ⟨h, -, -, e⟩
  have h1 := e (x + 1)
  have h2 := e (x + 2)
  have h3 := e (x + 3)
  unfold Mem selected at *
  grind
