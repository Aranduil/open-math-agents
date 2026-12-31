import OMAReductions.R_oeis_a307213_R1
import Mathlib

def pr (x : ℕ) : Bool := Nat.ble 2 x && (List.range' 2 (x.sqrt - 1)).all fun m => Nat.blt 0 (x % m)
theorem pr_prime (x : ℕ) (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range'_1, Nat.blt_eq] at h
  exact Nat.prime_def_le_sqrt.2 ⟨h.1, fun m a b d => (h.2 m ⟨a, by omega⟩).ne' (Nat.mod_eq_zero_of_dvd d)⟩




set_option maxHeartbeats 4000000 in
theorem T : ∀ j ≤ 300, ∃ k < j + 3, pr (OMA.S_oeis_a307213.start j + k) = true := by
  have h : ∀ c < 13, ∀ j : ℕ, j < 25 * c + 25 → j < 25 * c ∨ 300 < j ∨
      (∃ k < j + 3, pr (OMA.S_oeis_a307213.start j + k) = true) := by
    intro c hc
    interval_cases c <;> decide +kernel
  exact fun j hn => ((h (j / 25) (by omega) j (by omega)).resolve_left (by omega)).resolve_left
    (by omega)

theorem OMA.solution : OMA.R_oeis_a307213_R1.H1 := fun j h => by
  obtain ⟨k, a, b⟩ := T j h
  exact ⟨_, pr_prime _ b, by omega, by omega⟩
