import OMAStatements.S_oeis_a048775
import Mathlib

open OMA.S_oeis_a048775 in
theorem OMA.solution : type_of% @OMA.S_oeis_a048775.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have r (j : ℕ) : ((j:ℤ)+2) * (2*(j+1)+1).choose (j+1+1) = 2*(2*j+3) * (2*j+1).choose (j+1) := by
    have h := Nat.add_one_mul_choose_eq (2*j+2) (j+1)
    rw [Nat.choose_succ_succ' (2*j+1) j, ← j.choose_symm_half] at h
    zify at h
    linear_combination -h
  have r4 := r (k+4)
  have r3 := r (k+3)
  have r2 := r (k+2)
  have r1 := r (k+1)
  simp [a, mul_add, add_assoc] at r1 r2 r3 r4 ⊢
  linear_combination r4 - 3 * r3 + 3 * r2 - r1
