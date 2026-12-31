import OMAStatements.S_mo_349265

/-! Use the explicit outer product and check all the finite matrix conditions in a single decision.
Based on the earlier proof in the Left to Solve repository. -/
theorem OMA.solution : type_of% @OMA.S_mo_349265.main := by
  refine ⟨![![15,36,39], ![20,48,52], ![25,60,65]], ?_⟩
  decide
