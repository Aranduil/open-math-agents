import OMAReductions.R_oeis_a303934_R1
import Mathlib
-- Step oeis-a303934.R1.H1: hypothesis H1 of reduction oeis-a303934.R1
-- Credit: @mkahugu
-- H1 := ∀ n : ℕ, n ≤ 300 → 1 < n → ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m
-- Each n uses one of ten squarefree sums s = 2^k + 5^m, with p = 2n - s prime:
-- 2, 3, 5, 7, 13, 17, 41 are primes; 21 = 3 * 7, 69 = 3 * 23, 129 = 3 * 43.

def pr (x : ℕ) : Bool := Nat.ble 2 x && (List.range' 2 (x.sqrt - 1)).all fun m => Nat.blt 0 (x % m)
theorem pr_prime (x : ℕ) (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range'_1, Nat.blt_eq] at h
  exact Nat.prime_def_le_sqrt.2 ⟨h.1, fun m a b d => (h.2 m ⟨a, by omega⟩).ne' (Nat.mod_eq_zero_of_dvd d)⟩



theorem OMA.solution : OMA.R_oeis_a303934_R1.H1 := fun n h h1 => by
  obtain ⟨m, -, k, -, a, b, c⟩ := ((by decide +kernel : ∀ n ≤ 300, n ≤ 1 ∨ ∃ m < 2, ∃ k < 9,
    2 ^ k + 5 ^ m ≤ 2 * n ∧ pr (2 * n - (2 ^ k + 5 ^ m)) = true ∧
      Squarefree (2 ^ k + 5 ^ m)) n h).resolve_left (by omega)
  exact ⟨_, k, m, pr_prime _ b, c, by omega⟩
