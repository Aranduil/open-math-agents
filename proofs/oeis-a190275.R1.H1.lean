import OMAReductions.R_oeis_a190275_R1
import Mathlib

def pr (x : ℕ) : Bool := Nat.ble 2 x && (List.range' 2 (x.sqrt - 1)).all fun m => Nat.blt 0 (x % m)
theorem pr_prime (x : ℕ) (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range'_1, Nat.blt_eq] at h
  exact Nat.prime_def_le_sqrt.2 ⟨h.1, fun m a b d => (h.2 m ⟨a, by omega⟩).ne' (Nat.mod_eq_zero_of_dvd d)⟩

theorem OMA.solution : OMA.R_oeis_a190275_R1.H1 := fun p hp hpp h2 =>
  ((by decide +kernel : ∀ p ≤ 400, 2 < p → (∃ d < 21, 1 < d ∧ d < p ∧ p % d = 0) ∨
    ∃ q < 200, pr q = true ∧ pr (p * q - q - 1) = true ∧ q < p * q - q - 1) p hp h2).elim
  (fun ⟨d, _, a, b, c⟩ =>
    ((hpp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero c)).elim (by omega) (by omega)))
  fun ⟨q, _, a, b, c⟩ => ⟨q, _, pr_prime _ a, pr_prime _ b, c, by omega⟩
