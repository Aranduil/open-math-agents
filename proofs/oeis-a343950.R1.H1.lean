import OMAReductions.R_oeis_a343950_R1
import Mathlib
-- Step oeis-a343950.R1.H1: finite range 8 <= n <= 150.  A table of explicit
-- witnesses (x, y, z, k, s) is checked by kernel evaluation; each row satisfies
-- x + y + z = n, one of y,z is 2^k, and x^2 + 4y^2 + 5z^2 = s^2.
-- Credit: @chenran818

set_option synthInstance.maxSize 4096 in

set_option maxHeartbeats 4000000 in
theorem T : ∀ n ≤ 150, 7 < n → ∃ k < 8, 1 ≤ k ∧ ∃ t < 150, 0 < t ∧ 2 ^ k + t < n ∧ (IsSquare ((n - 2 ^ k - t)
  ^ 2 + 4 * (2 ^ k) ^ 2 + 5 * t ^ 2) ∨ IsSquare ((n - 2 ^ k - t) ^ 2 + 4 * t ^ 2 + 5 * (2 ^ k) ^
  2)) := by
  have h : ∀ c < 7, ∀ n : ℕ, n < 25 * c + 25 → n < 25 * c ∨ 150 < n ∨
      (7 < n → ∃ k < 8, 1 ≤ k ∧ ∃ t < 150, 0 < t ∧ 2 ^ k + t < n ∧ (IsSquare ((n - 2 ^ k - t) ^ 2
        + 4 * (2 ^ k) ^ 2 + 5 * t ^ 2) ∨ IsSquare ((n - 2 ^ k - t) ^ 2 + 4 * t ^ 2 + 5 * (2 ^ k)
        ^ 2))) := by
    intro c hc
    interval_cases c <;> decide +kernel
  exact fun n hn => ((h (n / 25) (by omega) n (by omega)).resolve_left (by omega)).resolve_left
    (by omega)

theorem OMA.solution : OMA.R_oeis_a343950_R1.H1 := fun n hn h7 => by
  obtain ⟨k, _, hk, t, _, h0, h, c | c⟩ := T n hn h7
  · exact ⟨_, _, t, by omega, by positivity, h0, by omega, ⟨k, hk, .inl rfl⟩, c⟩
  · exact ⟨_, t, _, by omega, h0, by positivity, by omega, ⟨k, hk, .inr rfl⟩, c⟩
