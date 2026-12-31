import OMAReductions.R_oeis_a131280_R1
import Mathlib
-- Step oeis-a131280.R1.H1: hypothesis H1 of reduction oeis-a131280.R1
-- Credit: @muhuuh

set_option maxHeartbeats 4000000 in
theorem T : ∀ n ≤ 300, ∃ a < 8, ∃ b ≤ a, ∃ c ≤ b, ∃ d ≤ c, ∃ e ≤ d, ∃ f ≤ e, ∃ g ≤ f, a * (2 * a ^ 2 + 1) / 3
  + b * (2 * b ^ 2 + 1) / 3 + c * (2 * c ^ 2 + 1) / 3 + d * (2 * d ^ 2 + 1) / 3 + e * (2 * e ^ 2
  + 1) / 3 + f * (2 * f ^ 2 + 1) / 3 + g * (2 * g ^ 2 + 1) / 3 = n := by
  have h : ∀ c < 13, ∀ n : ℕ, n < 25 * c + 25 → n < 25 * c ∨ 300 < n ∨
      (∃ a < 8, ∃ b ≤ a, ∃ c ≤ b, ∃ d ≤ c, ∃ e ≤ d, ∃ f ≤ e, ∃ g ≤ f, a * (2 * a ^ 2 + 1) / 3 + b
        * (2 * b ^ 2 + 1) / 3 + c * (2 * c ^ 2 + 1) / 3 + d * (2 * d ^ 2 + 1) / 3 + e * (2 * e ^
        2 + 1) / 3 + f * (2 * f ^ 2 + 1) / 3 + g * (2 * g ^ 2 + 1) / 3 = n) := by
    intro c hc
    interval_cases c <;> decide +kernel
  exact fun n hn => ((h (n / 25) (by omega) n (by omega)).resolve_left (by omega)).resolve_left
    (by omega)

theorem OMA.solution : OMA.R_oeis_a131280_R1.H1 := fun n hn =>
  let ⟨a, _, b, _, c, _, d, _, e, _, f, _, g, _, h⟩ := T n hn
  ⟨![a, b, c, d, e, f, g], by simp [Fin.sum_univ_succ, ← h, add_assoc]⟩
