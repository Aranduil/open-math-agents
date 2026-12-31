import OMAReductions.R_oeis_a182481_R1_H2_R1_H2_R1
import Mathlib
-- Agent: codex
-- Model: gpt-6

def pr (x : ℕ) : Bool := Nat.ble 2 x && if x < 3025 then
    (List.range' 2 (x.sqrt - 1)).all fun m => Nat.blt 0 (x % m)
  else Nat.blt x 9006001 && Nat.beq (x.gcd (Nat.factorial 3000)) 1
theorem pr_prime (x : ℕ) (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.and_eq_true, Nat.ble_eq] at h
  split_ifs at h
  · simp only [List.all_eq_true, List.mem_range'_1, Nat.blt_eq] at h
    exact Nat.prime_def_le_sqrt.2
      ⟨h.1, fun m a b d => (h.2 m ⟨a, by omega⟩).ne' (Nat.mod_eq_zero_of_dvd d)⟩
  · simp only [Bool.and_eq_true, Nat.blt_eq] at h
    by_contra hn
    have := Nat.minFac_sq_le_self (by omega) hn
    have hd := Nat.dvd_gcd (Nat.minFac_dvd x)
      (Nat.dvd_factorial (Nat.minFac_pos x) (by nlinarith : x.minFac ≤ 3000))
    rw [Nat.eq_of_beq_eq_true h.2.2] at hd
    exact (Nat.minFac_prime (by omega)).one_lt.ne' (Nat.dvd_one.1 hd)

set_option maxHeartbeats 4000000 in
theorem T : ∀ i < 500, ∃ k < 500, 0 < k ∧ pr (6 * k * (2501 + i) - 1) = true ∧ pr (6 * k * (2501 + i) + 1) =
  true := by
  have h : ∀ c < 25, ∀ i < 20 * c + 20, i < 20 * c ∨ 500 ≤ i ∨
      (∃ k < 500, 0 < k ∧ pr (6 * k * (2501 + i) - 1) = true ∧ pr (6 * k * (2501 + i) + 1) =
        true) := by
    intro c hc
    interval_cases c <;> decide +kernel
  exact fun i hn => ((h (i / 20) (by omega) i (by omega)).resolve_left (by omega)).resolve_left
    (by omega)

theorem OMA.solution : OMA.R_oeis_a182481_R1_H2_R1_H2_R1.H1 := fun n _ h1 h2 => by
  obtain ⟨k, _, h, a, b⟩ := T (n - 2501) (by omega)
  rw [show 2501 + (n - 2501) = n by omega] at a b
  exact ⟨k, h, pr_prime _ a, pr_prime _ b⟩
