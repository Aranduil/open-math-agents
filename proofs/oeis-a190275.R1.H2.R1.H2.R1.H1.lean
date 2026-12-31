import OMAReductions.R_oeis_a190275_R1_H2_R1_H2_R1
import Mathlib
-- Step oeis-a190275.R1.H2.R1.H2.R1.H1: A primality test by trial division, a divisor search and a search through a fixed list of primes q with q * (p - 1) - 1 prime are defined as computations with soundness lemmas; the kernel evaluates the combined test at every p from 551 to 8550 in eight blocks, and each outcome gives the two primes or contradicts the primality of p.
-- Credit: @jacobtop-tcg

def pr (x : ℕ) : Bool := Nat.ble 2 x && (List.range' 2 (x.sqrt - 1)).all fun m => Nat.blt 0 (x % m)
theorem pr_prime (x : ℕ) (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range'_1, Nat.blt_eq] at h
  exact Nat.prime_def_le_sqrt.2 ⟨h.1, fun m a b d => (h.2 m ⟨a, by omega⟩).ne' (Nat.mod_eq_zero_of_dvd d)⟩

set_option maxHeartbeats 4000000 in
theorem T : ∀ a < 86, ∀ b < 100, 100 * a + b ≤ 550 ∨ (∃ d < 93, 1 < d ∧ d < 100 * a + b ∧ (100 * a + b) % d =
  0) ∨ ∃ q ∈ List.range' 2 300, pr q = true ∧ pr ((100 * a + b) * q - q - 1) = true ∧ q < (100 *
  a + b) * q - q - 1 := by
  intro a h
  interval_cases a <;> decide +kernel

theorem OMA.solution : OMA.R_oeis_a190275_R1_H2_R1_H2_R1.H1 := fun p h1 hp hpp _ => by
  have h := T
    (p / 100) (by omega) (p % 100) (by omega)
  rw [Nat.div_add_mod] at h
  obtain h | ⟨d, _, a, b, c⟩ | ⟨q, _, a, b, c⟩ := h
  · omega
  · exact ((hpp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero c)).elim (by omega) (by omega))
  · exact ⟨q, _, pr_prime _ a, pr_prime _ b, c, by omega⟩
