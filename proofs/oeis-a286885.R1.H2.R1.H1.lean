import OMAReductions.R_oeis_a286885_R1_H2_R1
import Mathlib

def pr (x : ℕ) : Bool := Nat.ble 2 x && (List.range' 2 (x.sqrt - 1)).all fun m => Nat.blt 0 (x % m)
theorem pr_prime (x : ℕ) (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range'_1, Nat.blt_eq] at h
  exact Nat.prime_def_le_sqrt.2 ⟨h.1, fun m a b d => (h.2 m ⟨a, by omega⟩).ne' (Nat.mod_eq_zero_of_dvd d)⟩


set_option maxHeartbeats 4000000 in
theorem T : ∀ a < 21, ∀ b < 100, 2000 < 100 * a + b ∨ pr (6 * (100 * a + b) + 1) = true ∨ ∃ z < 15, ∃ y < 64,
  3 * y ^ 2 + 54 * z ^ 2 ≤ 6 * (100 * a + b) + 1 ∧ (6 * (100 * a + b) + 1 - (3 * y ^ 2 + 54 * z ^
  2)).sqrt ^ 2 = 6 * (100 * a + b) + 1 - (3 * y ^ 2 + 54 * z ^ 2) := by
  intro a h
  interval_cases a <;> decide +kernel

theorem OMA.solution : OMA.R_oeis_a286885_R1_H2_R1.H1 := fun n _ hp hn => by
  have h := T (n / 100) (by omega) (n % 100) (by omega)
  rw [Nat.div_add_mod] at h
  obtain ⟨z, _, y, _, h, e⟩ := (h.resolve_left (by omega)).resolve_left fun c => hp (pr_prime _ c)
  generalize (6 * n + 1 - (3 * y ^ 2 + 54 * z ^ 2)).sqrt = x at e
  exact ⟨x, y, z, by omega⟩
