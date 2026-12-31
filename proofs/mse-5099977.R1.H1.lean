import OMAReductions.R_mse_5099977_R1
import Mathlib.Tactic
import Mathlib
-- Step mse-5099977.R1.H1: hypothesis H1 of reduction mse-5099977.R1
-- Credit: @prathameshnium. Kernel-checked finite verification (decide +kernel): for every n in range, witnesses
-- (k) packed 7 bits per n into one natural number, each checked by `decide`.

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
theorem T : ∀ n ≤ 1000, 2 ≤ n → ∃ k ∈ List.range' 1 n, 1 ≤ k ∧ k ≤ n ∧ pr (n + k) = true ∧ pr (n * k + 1) =
  true := by
  have h : ∀ c < 41, ∀ n < 25 * c + 25, n < 25 * c ∨ 1000 < n ∨
      (2 ≤ n → ∃ k ∈ List.range' 1 n, 1 ≤ k ∧ k ≤ n ∧ pr (n + k) = true ∧ pr (n * k + 1) = true) := by
    intro c hc
    interval_cases c <;> decide +kernel
  exact fun n hn => ((h (n / 25) (by omega) n (by omega)).resolve_left (by omega)).resolve_left
    (by omega)

theorem OMA.solution : OMA.R_mse_5099977_R1.H1 := fun n h1 h2 =>
  let ⟨k, _, a, b, c, d⟩ := T n h2 h1
  ⟨k, a, b, pr_prime _ c, pr_prime _ d⟩
