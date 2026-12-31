import OMAStatements.S_mo_139299

-- Problem: Sum of product maximum
-- Upstream: formal-conjectures statements/mo-139299.lean:0 (declaration OMA.S_mo_139299.main)
-- Credit: @huddster2000 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_139299.main := by
  refine ⟨Real.sqrt 2 / 2, ?_, ?_⟩
  · have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    nlinarith [h]
  · intro x y hxy
    have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    have ht : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by nlinarith [h]
    have ht2 : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by nlinarith [ht]
    rw [ht, ht2]
    nlinarith [sq_nonneg (x - y)]

