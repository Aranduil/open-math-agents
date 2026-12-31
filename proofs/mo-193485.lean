import OMAStatements.S_mo_193485

theorem OMA.solution : type_of% @OMA.S_mo_193485.main := by
  constructor
  · intro c r hr ⟨h₀, h₁⟩
    have h₀ := abs_lt.mp h₀
    have h₁ := abs_lt.mp h₁
    linarith
  · intro r hr
    exact ⟨0, 1, by simpa using hr, by simpa using hr⟩