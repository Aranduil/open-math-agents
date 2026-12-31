import OMAReductions.R_oeis_a263977_R1
import Mathlib
-- Step oeis-a263977.R1.H1: hypothesis H1 of reduction oeis-a263977.R1
-- Credit: @MMace31
-- H1 := ∀ k ≤ 300, 0 < k → Even k → ∃ p, p.Prime ∧ (k ^ 2 + p ^ 2).Prime
-- For every even 0 < k ≤ 300 a prime p ≤ 59 works (checked numerically); the kernel checks the
-- witnesses with trial division up to the square root, proved sound by tdiv_spec.

def pr (x : ℕ) : Bool := Nat.ble 2 x && (List.range' 2 (x.sqrt - 1)).all fun m => Nat.blt 0 (x % m)
theorem pr_prime (x : ℕ) (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range'_1, Nat.blt_eq] at h
  exact Nat.prime_def_le_sqrt.2 ⟨h.1, fun m a b d => (h.2 m ⟨a, by omega⟩).ne' (Nat.mod_eq_zero_of_dvd d)⟩



theorem OMA.solution : OMA.R_oeis_a263977_R1.H1 := fun k h h1 e => by
  obtain ⟨p, -, a, b⟩ := (((by decide +kernel : ∀ k ≤ 300, k = 0 ∨ k % 2 = 1 ∨ ∃ p < 60, pr p = true ∧
    pr (k ^ 2 + p ^ 2) = true) k h).resolve_left h1.ne').resolve_left
      (by have := Nat.even_iff.1 e; omega)
  exact ⟨p, pr_prime _ a, pr_prime _ b⟩
