import OMAReductions.R_oeis_a155904_R1
import Mathlib

def pr (x : ℕ) : Bool := Nat.ble 2 x && (List.range' 2 (x.sqrt - 1)).all fun m => Nat.blt 0 (x % m)
theorem pr_prime (x : ℕ) (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range'_1, Nat.blt_eq] at h
  exact Nat.prime_def_le_sqrt.2 ⟨h.1, fun m a b d => (h.2 m ⟨a, by omega⟩).ne' (Nat.mod_eq_zero_of_dvd d)⟩

theorem OMA.solution : OMA.R_oeis_a155904_R1.H1 := fun m hm h15 ho =>
  let ⟨x, _, y, _, a, b, c, d, e⟩ := (by decide +kernel : ∀ m ≤ 500, 15 ≤ m → m % 2 = 1 →
    ∃ x < 10, ∃ y < 10, 1 ≤ x ∧ 1 ≤ y ∧ 2 ^ x + 5 * 2 ^ y ≤ m ∧
      pr (m - 2 ^ x - 5 * 2 ^ y) = true ∧ m - 2 ^ x - 5 * 2 ^ y ≠ 2) m hm h15 (Nat.odd_iff.1 ho)
  ⟨_, x, y, pr_prime _ d, e, a, b, by omega⟩
