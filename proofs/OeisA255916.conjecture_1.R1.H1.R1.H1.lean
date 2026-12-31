import OMAReductions.R_OeisA255916_conjecture_1_R1_H1_R1
import Mathlib

set_option maxHeartbeats 4000000 in
theorem T : ∀ n ≤ 1000, ∃ v < 56, ∃ c < 21, ∃ e ∈ [3, 7], 21 * (10 * c + e) ^ 2 + 280 * v ^ 2 ≤ 840 * n + 844
  ∧ 15 * ((840 * n + 844 - 21 * (10 * c + e) ^ 2 - 280 * v ^ 2) / 15).sqrt ^ 2 = 840 * n + 844 -
  21 * (10 * c + e) ^ 2 - 280 * v ^ 2 := by
  have h : ∀ c < 41, ∀ n < 25 * c + 25, n < 25 * c ∨ 1000 < n ∨
      (∃ v < 56, ∃ c < 21, ∃ e ∈ [3, 7], 21 * (10 * c + e) ^ 2 + 280 * v ^ 2 ≤ 840 * n + 844 ∧ 15
        * ((840 * n + 844 - 21 * (10 * c + e) ^ 2 - 280 * v ^ 2) / 15).sqrt ^ 2 = 840 * n + 844 -
        21 * (10 * c + e) ^ 2 - 280 * v ^ 2) := by
    intro c hc
    interval_cases c <;> decide +kernel
  exact fun n hn => ((h (n / 25) (by omega) n (by omega)).resolve_left (by omega)).resolve_left
    (by omega)

theorem OMA.solution : OMA.R_OeisA255916_conjecture_1_R1_H1_R1.H1 := fun n hn => by
  obtain ⟨v, _, c, _, e, he, a, b⟩ := T n hn
  generalize ((840 * n + 844 - 21 * (10 * c + e) ^ 2 - 280 * v ^ 2) / 15).sqrt = w at b
  simp at he
  exact ⟨(10 * c + e : ℕ), v, w, by exact_mod_cast
    (by omega : 21 * (10 * c + e) ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * n + 844), by omega⟩
