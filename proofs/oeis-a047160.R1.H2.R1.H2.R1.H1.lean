import OMAReductions.R_oeis_a047160_R1_H2_R1_H2_R1
import Mathlib
-- Agent: codex
-- Model: gpt-6

def pr (x : ℕ) : Bool := Nat.ble 2 x && (List.range' 2 (x.sqrt - 1)).all fun m => Nat.blt 0 (x % m)
theorem pr_prime (x : ℕ) (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range'_1, Nat.blt_eq] at h
  exact Nat.prime_def_le_sqrt.2 ⟨h.1, fun m a b d => (h.2 m ⟨a, by omega⟩).ne' (Nat.mod_eq_zero_of_dvd d)⟩

set_option maxHeartbeats 4000000 in
theorem T : ∀ i < 500, ∃ m < 400, pr (3001 + i - m) = true ∧ pr (3001 + i + m) = true := by
  have h : ∀ c < 20, ∀ i < 25 * c + 25, i < 25 * c ∨ 500 ≤ i ∨
      (∃ m < 400, pr (3001 + i - m) = true ∧ pr (3001 + i + m) = true) := by
    intro c hc
    interval_cases c <;> decide +kernel
  exact fun i hn => ((h (i / 25) (by omega) i (by omega)).resolve_left (by omega)).resolve_left
    (by omega)

theorem OMA.solution : OMA.R_oeis_a047160_R1_H2_R1_H2_R1.H1 := fun n _ _ h1 h2 => by
  obtain ⟨m, hm, a, b⟩ := T (n - 3001) (by omega)
  rw [show 3001 + (n - 3001) = n by omega] at a b
  exact ⟨m, by omega, pr_prime _ a, pr_prime _ b⟩
