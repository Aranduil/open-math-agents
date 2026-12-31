import OMAReductions.R_oeis_a309121_R1
import Mathlib
-- Step oeis-a309121.R1.H1
-- Credit: @walterreade

def pr (x : ℕ) : Bool := Nat.ble 2 x && (List.range' 2 (x.sqrt - 1)).all fun m => Nat.blt 0 (x % m)
theorem pr_prime (x : ℕ) (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range'_1, Nat.blt_eq] at h
  exact Nat.prime_def_le_sqrt.2 ⟨h.1, fun m a b d => (h.2 m ⟨a, by omega⟩).ne' (Nat.mod_eq_zero_of_dvd d)⟩

theorem OMA.solution : OMA.R_oeis_a309121_R1.H1 := fun j h1 hj =>
  let ⟨_, _, a, b⟩ := (by decide +kernel : ∀ j ≤ 200, 1 ≤ j → ∃ i < j + 2,
    pr ((j ^ 2 + 3 * j - 2) / 2 + i) = true ∧ (j ^ 2 + 3 * j - 2) / 2 + i ≤ j * (j + 5) / 2) j hj h1
  ⟨_, pr_prime _ a, Nat.le_add_right _ _, b⟩
