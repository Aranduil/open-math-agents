import OMAStatements.S_mo_373923

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_373923.main) := by
  intro H
  obtain ⟨P, hP, hh, -⟩ := H ℚ ⊤ 1 (by simp)
  rcases Ideal.eq_bot_or_top P with h | h
  · rw [h, Ideal.height_bot] at hh
    simp at hh
  · exact hP.ne_top h
