import OMAStatements.S_mo_331875

-- Credit: @Qwert-ly (shorter proof)
-- Source: https://mathoverflow.net/questions/331875 (Pietro Majer, logarithmic substitution)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/77246 (@marcusbuffett)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/285256 (@MatthewTomas)

open Real

theorem OMA.solution : type_of% @OMA.S_mo_331875.main := by
  intro f h
  simp only [exp_neg, exp_add]
  constructor
  · intro H s hs t ht
    field_simp
    exact H _ ⟨(exp_pos s).le, exp_le_one_iff.mpr hs⟩
      _ ⟨(exp_pos t).le, exp_le_one_iff.mpr ht⟩
  · rintro H x ⟨hx, X⟩ y ⟨hy, Y⟩
    rcases hx.eq_or_lt with rfl | hx
    · simp [h]
    rcases hy.eq_or_lt with rfl | hy
    · simp [h]
    specialize H _ (log_nonpos hx.le X) _ (log_nonpos hy.le Y)
    rw [exp_log hx, exp_log hy] at H
    field_simp at H
    exact H
