import OMAStatements.S_mo_158836

theorem OMA.solution : type_of% @OMA.S_mo_158836.main := by
  intro p k hp hk x
  letI : Fact p.Prime := ⟨hp⟩
  simp only [Algebra.trace_self_apply]
  constructor
  · exact And.left
  · rintro rfl
    exact ⟨rfl, zero_pow (Nat.ne_of_gt hk)⟩
