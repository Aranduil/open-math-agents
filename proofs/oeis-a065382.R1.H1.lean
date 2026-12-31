import OMAReductions.R_oeis_a065382_R1
import Mathlib
-- Step oeis-a065382.R1.H1: for n <= 250 the kernel finds a prime between consecutive triangular numbers. Checked in 2 kernel chunks.

def pr (x : ℕ) : Bool := Nat.ble 2 x && (List.range' 2 (x.sqrt - 1)).all fun m => Nat.blt 0 (x % m)
theorem pr_prime (x : ℕ) (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range'_1, Nat.blt_eq] at h
  exact Nat.prime_def_le_sqrt.2 ⟨h.1, fun m a b d => (h.2 m ⟨a, by omega⟩).ne' (Nat.mod_eq_zero_of_dvd d)⟩

theorem OMA.solution : OMA.R_oeis_a065382_R1.H1 := fun n h1 hn =>
  let ⟨_, _, a, b⟩ := (by decide +kernel : ∀ n ≤ 250, 1 ≤ n → ∃ i < n + 2,
    pr (n * (n + 1) / 2 + i) = true ∧ n * (n + 1) / 2 < n * (n + 1) / 2 + i ∧
      n * (n + 1) / 2 + i ≤ (n + 1) * (n + 2) / 2) n hn h1
  ⟨_, pr_prime _ a, b⟩
