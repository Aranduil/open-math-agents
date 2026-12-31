import OMAReductions.R_oeis_a391038_R1
import Mathlib

def pr (x : ℕ) : Bool := Nat.ble 2 x && (List.range' 2 (x.sqrt - 1)).all fun m => Nat.blt 0 (x % m)
theorem pr_prime (x : ℕ) (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range'_1, Nat.blt_eq] at h
  exact Nat.prime_def_le_sqrt.2 ⟨h.1, fun m a b d => (h.2 m ⟨a, by omega⟩).ne' (Nat.mod_eq_zero_of_dvd d)⟩



set_option synthInstance.maxSize 4096 in

set_option maxHeartbeats 4000000 in
theorem T : ∀ n ≤ 300, 0 < n → ∃ p < 8, (p = 1 ∨ pr p = true ∧ p % 2 = 1) ∧ ∃ q < 36, (q = 1 ∨ pr q = true ∧
  q % 2 = 1) ∧ ∃ r < 36, (r = 1 ∨ pr r = true ∧ r % 2 = 1) ∧ ∃ s < 34, (s = 1 ∨ pr s = true ∧ s %
  2 = 1) ∧ n = (p - 1) ^ 4 / 8 + (q - 1) ^ 2 / 4 + (r - 1) ^ 2 / 4 + (s + 1) ^ 2 / 4 := by
  have h : ∀ c < 13, ∀ n : ℕ, n < 25 * c + 25 → n < 25 * c ∨ 300 < n ∨
      (0 < n → ∃ p < 8, (p = 1 ∨ pr p = true ∧ p % 2 = 1) ∧ ∃ q < 36, (q = 1 ∨ pr q = true ∧ q %
        2 = 1) ∧ ∃ r < 36, (r = 1 ∨ pr r = true ∧ r % 2 = 1) ∧ ∃ s < 34, (s = 1 ∨ pr s = true ∧ s
        % 2 = 1) ∧ n = (p - 1) ^ 4 / 8 + (q - 1) ^ 2 / 4 + (r - 1) ^ 2 / 4 + (s + 1) ^ 2 / 4) := by
    intro c hc
    interval_cases c <;> decide +kernel
  exact fun n hn => ((h (n / 25) (by omega) n (by omega)).resolve_left (by omega)).resolve_left
    (by omega)

theorem OMA.solution : OMA.R_oeis_a391038_R1.H1 := fun n hn h0 =>
  have o {x : ℕ} (h : x = 1 ∨ pr x = true ∧ x % 2 = 1) : x = 1 ∨ x.Prime ∧ Odd x :=
    h.imp_right fun h => ⟨pr_prime _ h.1, Nat.odd_iff.2 h.2⟩
  let ⟨p, _, a, q, _, b, r, _, c, s, _, d, e⟩ := T n hn h0
  ⟨p, q, r, s, o a, o b, o c, o d, e⟩
