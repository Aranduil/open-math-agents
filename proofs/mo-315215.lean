import OMAStatements.S_mo_315215

theorem OMA.solution : type_of% @OMA.S_mo_315215.main := by
  intro n A B V W hVW hWV
  have hprod : ∀ X Y : Matrix (Fin n) (Fin n) ℂ,
      (V*X*W)*(V*Y*W) = V*(X*Y)*W := by
    intro X Y
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc W V, hWV, Matrix.one_mul]
  rw [hprod, hprod]
  constructor
  · intro h
    have hh := congrArg (fun X : Matrix (Fin n) (Fin n) ℂ => W*X*V) h
    simp only [← Matrix.mul_assoc, hWV, hVW, Matrix.one_mul, Matrix.mul_one] at hh
    simp only [Matrix.mul_assoc, hWV, Matrix.mul_one] at hh
    exact hh
  · intro h
    rw [h]