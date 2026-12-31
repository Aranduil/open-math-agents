import OMAStatements.S_mo_158836

theorem OMA.solution : type_of% @OMA.S_mo_158836.main := by
  intro p k hp hk x
  simp only [Algebra.trace_self_apply]
  constructor
  · exact And.left
  · intro hx
    subst x
    exact ⟨rfl, zero_pow (by omega)⟩