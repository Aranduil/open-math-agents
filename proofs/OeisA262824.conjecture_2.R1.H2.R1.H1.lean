import OMAReductions.R_OeisA262824_conjecture_2_R1_H2_R1
import Mathlib

def rt : ℕ → ℕ → ℕ → ℕ
  | 0, l, _ => l
  | f + 1, l, m => if (l + 2 ^ f) ^ 2 ≤ m then rt f (l + 2 ^ f) m else rt f l m

set_option maxHeartbeats 4000000 in
theorem T : ∀ c < 161, ∀ i < 50, 50 * c + i ≤ 4999 ∨ ∃ z < 10, ∃ y < 16, ∃ x < 21,
    x ^ 3 + 2 * y ^ 3 + z ^ 4 ≤ 50 * c + i ∧
      rt 7 0 (50 * c + i - (x ^ 3 + 2 * y ^ 3 + z ^ 4)) ^ 2 = 50 * c + i - (x ^ 3 + 2 * y ^ 3 + z ^ 4) := by
  intro c hc
  interval_cases c <;> decide +kernel

theorem OMA.solution : OMA.R_OeisA262824_conjecture_2_R1_H2_R1.H1 := fun n h1 h2 => by
  have t := T (n / 50) (by omega) (n % 50) (Nat.mod_lt _ (by norm_num))
  rw [Nat.div_add_mod] at t
  obtain ⟨z, -, y, -, x, -, a, b⟩ := t.resolve_left (by omega)
  generalize rt 7 0 _ = w at b
  exact ⟨w, x, y, z, by omega⟩
