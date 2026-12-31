import OMAReductions.R_OeisA303656_conjecture_R1

-- Step: OeisA303656.conjecture.R1.H1
-- Method: a bounded witness search for every n, decided by the kernel.

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_OeisA303656_conjecture_R1.H1 := by
  intro n h k
  have : ∃ a < 23, ∃ b < 23, ∃ c < 6, ∃ d < 4, n = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d := by
    interval_cases n <;> decide +kernel
  obtain ⟨a, -, b, -, c, -, d, -, h⟩ := this
  exact ⟨a, b, c, d, h⟩
