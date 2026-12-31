import OMAReductions.R_oeis_a269329_R1
import Mathlib
-- Step oeis-a269329.R1.H1: hypothesis H1 of reduction oeis-a269329.R1
-- Credit: @muhuuh

def pr (x : ℕ) : Bool := Nat.ble 2 x && (List.range' 2 (x.sqrt - 1)).all fun m => Nat.blt 0 (x % m)
theorem pr_prime (x : ℕ) (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range'_1, Nat.blt_eq] at h
  exact Nat.prime_def_le_sqrt.2 ⟨h.1, fun m a b d => (h.2 m ⟨a, by omega⟩).ne' (Nat.mod_eq_zero_of_dvd d)⟩



theorem OMA.solution : OMA.R_oeis_a269329_R1.H1 := fun n h h1 => by
  obtain ⟨p, -, a, b, c, d⟩ := ((by decide +kernel : ∀ n ≤ 300, n ≤ 6 ∨ ∃ p < 24, 2 * p < n ∧ pr p = true ∧
    pr (n - (1 + n % 2) * p) = true ∧ n - (1 + n % 2) * p ≠ p) n h).resolve_left (by omega)
  constructor <;> intro e
  · rw [Nat.even_iff.1 e] at c d
    exact ⟨p, _, pr_prime _ b, pr_prime _ c, by omega, by omega⟩
  · rw [Nat.odd_iff.1 e] at c d
    exact ⟨p, _, pr_prime _ b, pr_prime _ c, by omega, by omega⟩
