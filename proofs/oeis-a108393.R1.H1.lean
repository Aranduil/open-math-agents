import OMAReductions.R_oeis_a108393_R1
import Mathlib
-- Step oeis-a108393.R1.H1: hypothesis H1 of reduction oeis-a108393.R1
-- Credit: @ehsanmok

def pr (x : ℕ) : Bool := Nat.ble 2 x && (List.range' 2 (x.sqrt - 1)).all fun m => Nat.blt 0 (x % m)
theorem pr_prime (x : ℕ) (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range'_1, Nat.blt_eq] at h
  exact Nat.prime_def_le_sqrt.2 ⟨h.1, fun m a b d => (h.2 m ⟨a, by omega⟩).ne' (Nat.mod_eq_zero_of_dvd d)⟩

theorem OMA.solution : OMA.R_oeis_a108393_R1.H1 := fun p hp hpp hex =>
  ((by decide +kernel : ∀ p ≤ 500, 2 ≤ p → p ∈ ({23, 83, 113, 811} : Finset ℕ) ∨
    (∃ d < 23, 1 < d ∧ d < p ∧ p % d = 0) ∨ ∃ k < 32, 1 ≤ k ∧
      pr (p ^ 2 + k ^ 2) = true ∧ p ^ 2 + k ^ 2 < (p + 1) ^ 2) p hp hpp.two_le).elim
  (fun h => (hex h).elim) fun h => h.elim
  (fun ⟨d, _, a, b, c⟩ =>
    ((hpp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero c)).elim (by omega) (by omega)))
  fun ⟨k, _, a, b, c⟩ => ⟨k, a, pr_prime _ b, c⟩
