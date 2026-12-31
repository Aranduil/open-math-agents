import OMAReductions.R_oeis_a227909_R1_H2_R1
import Mathlib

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
theorem T : ∀ a < 26, ∀ b < 100, 100 * a + b ≤ 1001 ∨ 2500 < 100 * a + b ∨ ∃ c < 50, ∃ d < 100, 100 * c + d ≤
  2 * (100 * a + b) ∧ pr (100 * c + d) = true ∧ pr (2 * (100 * a + b) - (100 * c + d)) = true ∧
  pr ((100 * c + d - 1) * (2 * (100 * a + b) - (100 * c + d) + 1) - 1) = true := by
  intro a h
  interval_cases a <;> decide +kernel

theorem OMA.solution : OMA.R_oeis_a227909_R1_H2_R1.H1 := fun n _ h1 h2 => by
  have h := T
    (n / 100) (by omega) (n % 100) (by omega)
  rw [Nat.div_add_mod] at h
  obtain ⟨c, _, d, _, hp, a, b, e⟩ := (h.resolve_left (by omega)).resolve_left (by omega)
  exact ⟨_, _, by omega, pr_prime _ a, pr_prime _ b, pr_prime _ e⟩
