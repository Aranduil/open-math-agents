import OMAReductions.R_oeis_a241535_R1
import Mathlib

def pr (x : ℕ) : Bool := Nat.ble 2 x && (List.range' 2 (x.sqrt - 1)).all fun m => Nat.blt 0 (x % m)
theorem pr_prime (x : ℕ) (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range'_1, Nat.blt_eq] at h
  exact Nat.prime_def_le_sqrt.2 ⟨h.1, fun m a b d => (h.2 m ⟨a, by omega⟩).ne' (Nat.mod_eq_zero_of_dvd d)⟩



set_option maxHeartbeats 4000000 in
theorem T : ∀ n ≤ 600, n ≤ 22 ∨ n % 2 = 1 ∨ ∃ p < 6, ∃ q < 30, ∃ r < 8, pr p = true ∧ pr q = true ∧ pr r =
  true ∧ p * q + r ≤ n ∧ (n - p * q) % r = 0 ∧ pr ((n - p * q) / r) = true := by
  have h : ∀ c < 25, ∀ n : ℕ, n < 25 * c + 25 → n < 25 * c ∨ 600 < n ∨
      (n ≤ 22 ∨ n % 2 = 1 ∨ ∃ p < 6, ∃ q < 30, ∃ r < 8, pr p = true ∧ pr q = true ∧ pr r = true ∧
        p * q + r ≤ n ∧ (n - p * q) % r = 0 ∧ pr ((n - p * q) / r) = true) := by
    intro c hc
    interval_cases c <;> decide +kernel
  exact fun n hn => ((h (n / 25) (by omega) n (by omega)).resolve_left (by omega)).resolve_left
    (by omega)

theorem OMA.solution : OMA.R_oeis_a241535_R1.H1 := fun n h _ e h1 => by
  obtain ⟨p, -, q, -, r, -, a, b, c, d, f, g⟩ := ((T n h).resolve_left (by omega)).resolve_left
        (by have := Nat.even_iff.1 e; omega)
  exact ⟨p * q, n - p * q, ⟨p, q, pr_prime _ a, pr_prime _ b, rfl⟩,
    ⟨r, _, pr_prime _ c, pr_prime _ g, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero f)).symm⟩, by omega⟩
