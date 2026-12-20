import OMAReductions.R_oeis_a361930_R1
import Mathlib

def pr (x : ℕ) : Bool := Nat.ble 2 x && (List.range' 2 (x.sqrt - 1)).all fun m => Nat.blt 0 (x % m)
theorem pr_prime (x : ℕ) (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range'_1, Nat.blt_eq] at h
  exact Nat.prime_def_le_sqrt.2 ⟨h.1, fun m a b d => (h.2 m ⟨a, by omega⟩).ne' (Nat.mod_eq_zero_of_dvd d)⟩

theorem OMA.solution : OMA.R_oeis_a361930_R1.H1 := fun P hP hp h5 =>
  ((by decide +kernel : ∀ P ≤ 100, 5 ≤ P → (∃ d < 11, 1 < d ∧ d < P ∧ P % d = 0) ∨
    ∃ q < 40, ∃ r < 40, pr q = true ∧ pr r = true ∧ q ^ 2 + r ^ 3 ≤ P ^ 4 ∧
      pr (P ^ 4 - q ^ 2 - r ^ 3) = true) P hP h5).elim
  (fun ⟨d, _, a, b, c⟩ =>
    ((hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero c)).elim (by omega) (by omega)))
  fun ⟨q, _, r, _, a, b, c, d⟩ => ⟨_, q, r, pr_prime _ d, pr_prime _ a, pr_prime _ b, by omega⟩
