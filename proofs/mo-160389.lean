import OMAStatements.S_mo_160389

/-! Use a constant triple of coefficients and produce the required vector at every index.
Based on the earlier proof in the Left to Solve repository. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_160389.main) := by
  intro h
  obtain ⟨k, e, -⟩ := h 1 (by simp) rfl ⟨1, by decide⟩
  exact e ⟨Pi.single 1 k, by simp⟩
