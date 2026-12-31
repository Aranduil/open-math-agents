import OMAReductions.R_oeis_a008621_R1
import Mathlib

def pr (x : ℕ) : Bool := Nat.ble 2 x && (List.range' 2 (x.sqrt - 1)).all fun m => Nat.blt 0 (x % m)
theorem pr_prime (x : ℕ) (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range'_1, Nat.blt_eq] at h
  exact Nat.prime_def_le_sqrt.2 ⟨h.1, fun m a b d => (h.2 m ⟨a, by omega⟩).ne' (Nat.mod_eq_zero_of_dvd d)⟩

set_option maxHeartbeats 4000000 in
theorem T : ∀ n ≤ 300, 1 < n → (∃ i < n, pr (n ^ 2 - i) = true ∧ n * (n - 1) < n ^ 2 - i ∧ n ^ 2 - i < n ^ 2)
  ∧ ∃ i < n, pr (n ^ 2 + i) = true ∧ n ^ 2 < n ^ 2 + i ∧ n ^ 2 + i < n * (n + 1) := by
  have h : ∀ c < 13, ∀ n < 25 * c + 25, n < 25 * c ∨ 300 < n ∨
      (1 < n → (∃ i < n, pr (n ^ 2 - i) = true ∧ n * (n - 1) < n ^ 2 - i ∧ n ^ 2 - i < n ^ 2) ∧ ∃
        i < n, pr (n ^ 2 + i) = true ∧ n ^ 2 < n ^ 2 + i ∧ n ^ 2 + i < n * (n + 1)) := by
    intro c hc
    interval_cases c <;> decide +kernel
  exact fun n hn => ((h (n / 25) (by omega) n (by omega)).resolve_left (by omega)).resolve_left
    (by omega)

theorem OMA.solution : OMA.R_oeis_a008621_R1.H1 := fun n hn h1 =>
  let ⟨⟨i, _, a, b, c⟩, j, _, d, e, f⟩ := T n hn h1
  ⟨⟨_, pr_prime _ a, b, c⟩, _, pr_prime _ d, e, f⟩
