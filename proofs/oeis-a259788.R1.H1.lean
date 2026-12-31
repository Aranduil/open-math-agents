import OMAReductions.R_oeis_a259788_R1
import Mathlib
-- Step oeis-a259788.R1.H1: hypothesis H1 of reduction oeis-a259788.R1

def pr (x : ℕ) : Bool := Nat.ble 2 x && (List.range' 2 (x.sqrt - 1)).all fun m => Nat.blt 0 (x % m)
theorem pr_prime (x : ℕ) (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range'_1, Nat.blt_eq] at h
  exact Nat.prime_def_le_sqrt.2 ⟨h.1, fun m a b d => (h.2 m ⟨a, by omega⟩).ne' (Nat.mod_eq_zero_of_dvd d)⟩




theorem OMA.solution : OMA.R_oeis_a259788_R1.H1 := fun n h h1 => by
  obtain ⟨k, -, a, b, c, d⟩ := ((by decide +kernel : ∀ n ≤ 300, n < 24 ∨ ∃ k < 43, n < 2 * (n / 2 + k) + 1 ∧
    2 * (n / 2 + k) + 1 < 2 * n ∧ pr (n / 2 + k) = true ∧
      pr (2 * (n / 2 + k) + 1) = true) n h).resolve_left (by omega)
  exact ⟨_, a, b, _, pr_prime _ c, rfl, pr_prime _ d⟩
