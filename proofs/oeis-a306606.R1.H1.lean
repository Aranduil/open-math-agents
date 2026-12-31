import OMAReductions.R_oeis_a306606_R1
import Mathlib

set_option maxHeartbeats 4000000 in
theorem T : ∀ n : ℕ, n ≤ 300 → 0 < n → ∃ w ∈ List.range 18, ∃ x ∈ List.range 6, ∃ y ∈ ([0, 1, -1, 2, -2, 3,
  -3] : List ℤ), ∃ z ∈ ([0, 1, -1, 2, -2, 3] : List ℤ), 0 < w ∧ (w : ℤ) ^ 2 + ((x : ℤ) * (x + 1)
  / 2) ^ 2 + (y * (3 * y - 1) / 2) ^ 2 + 2 * (z * (3 * z - 1) / 2) ^ 2 = (n : ℤ) := by
  have h : ∀ c < 13, ∀ n : ℕ, n < 25 * c + 25 → n < 25 * c ∨ 300 < n ∨
      (0 < n → ∃ w ∈ List.range 18, ∃ x ∈ List.range 6, ∃ y ∈ ([0, 1, -1, 2, -2, 3, -3] : List
        ℤ), ∃ z ∈ ([0, 1, -1, 2, -2, 3] : List ℤ), 0 < w ∧ (w : ℤ) ^ 2 + ((x : ℤ) * (x + 1) / 2)
        ^ 2 + (y * (3 * y - 1) / 2) ^ 2 + 2 * (z * (3 * z - 1) / 2) ^ 2 = (n : ℤ)) := by
    intro c hc
    interval_cases c <;> decide +kernel
  exact fun n hn => ((h (n / 25) (by omega) n (by omega)).resolve_left (by omega)).resolve_left
    (by omega)

theorem OMA.solution : OMA.R_oeis_a306606_R1.H1 := fun n hn h0 =>
  let ⟨w, _, x, _, y, _, z, _, a, c⟩ := T n hn h0
  ⟨w, x, y, z, a, c⟩
