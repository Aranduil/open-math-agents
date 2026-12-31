import OMAReductions.R_oeis_a090530_R1
import Mathlib
-- Step oeis-a090530.R1.H1: hypothesis H1 of reduction oeis-a090530.R1
-- Credit: @MMace31
-- H1 := ∀ p ≤ 300, p.Prime → ∃ k, 0 < k ∧ p ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime
-- For every 1 ≤ p ≤ 300 some multiple k = p * j with j ≤ 258 has k - 1 and k + 1 prime (checked
-- numerically); the kernel checks it with trial division up to the square root (tdiv_spec).

def pr (x : ℕ) : Bool := Nat.ble 2 x && (List.range' 2 (x.sqrt - 1)).all fun m => Nat.blt 0 (x % m)
theorem pr_prime (x : ℕ) (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range'_1, Nat.blt_eq] at h
  exact Nat.prime_def_le_sqrt.2 ⟨h.1, fun m a b d => (h.2 m ⟨a, by omega⟩).ne' (Nat.mod_eq_zero_of_dvd d)⟩



set_option maxHeartbeats 4000000 in
theorem T : ∀ p ≤ 300, p = 0 ∨ ∃ j < 259, 0 < j ∧ pr (p * j - 1) = true ∧ pr (p * j + 1) = true := by
  have h : ∀ c < 13, ∀ p : ℕ, p < 25 * c + 25 → p < 25 * c ∨ 300 < p ∨
      (p = 0 ∨ ∃ j < 259, 0 < j ∧ pr (p * j - 1) = true ∧ pr (p * j + 1) = true) := by
    intro c hc
    interval_cases c <;> decide +kernel
  exact fun p hn => ((h (p / 25) (by omega) p (by omega)).resolve_left (by omega)).resolve_left
    (by omega)

theorem OMA.solution : OMA.R_oeis_a090530_R1.H1 := fun p h hp => by
  obtain ⟨j, -, a, b, c⟩ := (T p h).resolve_left hp.pos.ne'
  exact ⟨_, Nat.mul_pos hp.pos a, Dvd.intro _ rfl, pr_prime _ b, pr_prime _ c⟩
