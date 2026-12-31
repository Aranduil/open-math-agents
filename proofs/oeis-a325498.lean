import OMAStatements.S_oeis_a325498

open OMA.S_oeis_a325498

-- Every skipped number must be a multiple of 2 or 3.
theorem OMA.solution : type_of% @OMA.S_oeis_a325498.main := by
  rintro x y ⟨h, -, -, e⟩
  have h1 := e (x + 1)
  have h2 := e (x + 2)
  have h3 := e (x + 3)
  have h4 := e (x + 4)
  unfold Mem selected at *
  grind
