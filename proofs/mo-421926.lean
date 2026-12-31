import OMAStatements.S_mo_421926
theorem OMA.solution : type_of% @OMA.S_mo_421926.main := by
  refine ⟨by decide, ?_⟩
  intro x y h
  have hx : x ^ 2 ≤ 5 := by nlinarith [sq_nonneg y]
  have hy : y ^ 2 ≤ 5 := by nlinarith [sq_nonneg x]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
