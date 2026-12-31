import OMAReductions.R_oeis_a343897_R1
import Mathlib

set_option maxHeartbeats 4000000 in
theorem T : ∀ n ≤ 250, 3 < n → ∃ x ∈ List.range' 1 125, ∃ y ∈ List.range' 1 250, 0 < x ∧ 0 < y ∧ 2 * x + y <
  n ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * (n - 2 * x - y) ^ 2 + 29 * (n - 2 * x - y) ^ 2
  * x ^ 2) := by
  have h : ∀ c < 51, ∀ n : ℕ, n < 5 * c + 5 → n < 5 * c ∨ 250 < n ∨
      (3 < n → ∃ x ∈ List.range' 1 125, ∃ y ∈ List.range' 1 250, 0 < x ∧ 0 < y ∧ 2 * x + y < n ∧
        IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * (n - 2 * x - y) ^ 2 + 29 * (n - 2 * x - y) ^
        2 * x ^ 2)) := by
    intro c hc
    interval_cases c <;> decide +kernel
  exact fun n hn => ((h (n / 5) (by omega) n (by omega)).resolve_left (by omega)).resolve_left
    (by omega)

theorem OMA.solution : OMA.R_oeis_a343897_R1.H1 := fun n hn h3 =>
  let ⟨x, _, y, _, a, b, c, d⟩ := T n hn h3
  ⟨x, y, _, a, b, by omega, by omega, d⟩
