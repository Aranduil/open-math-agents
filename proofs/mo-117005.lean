import OMAStatements.S_mo_117005

/-! Represent each integer as a difference of consecutive squares corrected by the binary residue of its complement.
Based on the earlier proof in the Left to Solve repository. -/
theorem OMA.solution : type_of% @OMA.S_mo_117005.main := by
  intro a
  refine ⟨a/2+1, a/2, 1-a%2, 2, 2, 2, le_rfl, le_rfl, le_rfl, -1, -1, .inr rfl, .inr rfl, ?_⟩
  have : a % 2 = 0 ∨ a % 2 = 1 := by omega
  grind
