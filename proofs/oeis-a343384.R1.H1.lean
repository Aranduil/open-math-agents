import OMAReductions.R_oeis_a343384_R1
import Mathlib.Tactic
import Mathlib
-- Step oeis-a343384.R1.H1: hypothesis H1 of reduction oeis-a343384.R1
-- Credit: @prathameshnium. Kernel-checked finite verification (decide +kernel): for every n in range, witnesses
-- (a, b, c, d) packed 16 bits per n into one natural number, each checked by `decide`.

set_option maxHeartbeats 4000000 in
theorem T : ∀ n ≤ 1000, ∃ d < 4, ∃ c < 17, (c + 1) ^ 3 / 5 + (d + 1) ^ 6 / 6 ≤ n ∧ ∃ b < 16, (b + 1) ^ 3 / 4
  + (c + 1) ^ 3 / 5 + (d + 1) ^ 6 / 6 ≤ n ∧ ∃ a < 15, (a + 1) ^ 3 / 3 + (b + 1) ^ 3 / 4 + (c + 1)
  ^ 3 / 5 + (d + 1) ^ 6 / 6 = n := by
  have h : ∀ c < 41, ∀ n < 25 * c + 25, n < 25 * c ∨ 1000 < n ∨
      (∃ d < 4, ∃ c < 17, (c + 1) ^ 3 / 5 + (d + 1) ^ 6 / 6 ≤ n ∧ ∃ b < 16, (b + 1) ^ 3 / 4 + (c
        + 1) ^ 3 / 5 + (d + 1) ^ 6 / 6 ≤ n ∧ ∃ a < 15, (a + 1) ^ 3 / 3 + (b + 1) ^ 3 / 4 + (c +
        1) ^ 3 / 5 + (d + 1) ^ 6 / 6 = n) := by
    intro c hc
    interval_cases c <;> decide +kernel
  exact fun n hn => ((h (n / 25) (by omega) n (by omega)).resolve_left (by omega)).resolve_left
    (by omega)

theorem OMA.solution : OMA.R_oeis_a343384_R1.H1 := fun n hn =>
  let ⟨d, _, c, _, _, b, _, _, a, _, h⟩ := T n hn
  ⟨_, _, _, _, a.succ_pos, b.succ_pos, c.succ_pos, d.succ_pos, h⟩
