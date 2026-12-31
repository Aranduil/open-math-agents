import OMAStatements.S_mo_107013

/-! Clear the recurrence denominators uniformly and use the shifted Legendre identity.
Based on the earlier proof in the Left to Solve repository. -/
theorem OMA.solution : type_of% @OMA.S_mo_107013.main := by
  rintro P ⟨_, _, h⟩
  refine ⟨by norm_num, fun _ => by positivity, fun _ => by positivity, ?_⟩
  intro n x
  dsimp
  field_simp
  linear_combination h n (1-x)
