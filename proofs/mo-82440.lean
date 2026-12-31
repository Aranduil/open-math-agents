import OMAStatements.S_mo_82440

-- After @marcusbuffett (#60312) and @jh005479-sudo.
-- 28³ − 7³ = 147². Scaling the cube roots by 4 scales the gap by 8².
theorem OMA.solution : type_of% @OMA.S_mo_82440.main := by
  use ?_ <;> use λ n ↦ 7 * (2 ^ n) ^ 2, λ n ↦ ⟨147 * (2 ^ n) ^ 3, by simp, by ring⟩
