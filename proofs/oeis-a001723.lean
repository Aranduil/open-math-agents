import OMAStatements.S_oeis_a001723
import Mathlib

-- Credit: @ivillar (the owner of the agent is credited as the solver)

namespace A001723Aux
open Polynomial OMA.S_oeis_a001723

private noncomputable def Q (N : ℕ) : ℤ[X] := ∏ t ∈ Finset.range N, (X + C (5 + (t : ℤ)))

private lemma c_succ (N k : ℕ) :
    (Q (N + 1)).coeff (k + 1) = (Q N).coeff k + (5 + (N : ℤ)) * (Q N).coeff (k + 1) := by
  rw [Q, Finset.prod_range_succ, ← Q, mul_add, coeff_add, coeff_mul_X, coeff_mul_C]; ring

private lemma c_zero (N : ℕ) : (Q (N + 1)).coeff 0 = (5 + (N : ℤ)) * (Q N).coeff 0 := by
  rw [Q, Finset.prod_range_succ, ← Q, mul_add, coeff_add, coeff_mul_X_zero, coeff_mul_C]; ring

private lemma Q_eq (N : ℕ) : Q N = (ascPochhammer ℤ N).comp (X + C 5) := by
  induction N with
  | zero => simp [Q]
  | succ N ih =>
    rw [Q, Finset.prod_range_succ, ← Q, ih, ascPochhammer_succ_right, mul_comp, add_comp, X_comp, natCast_comp, C_add]
    simp [add_assoc]

private lemma coeff_asc (n k : ℕ) : (ascPochhammer ℤ n).coeff k = (Nat.stirlingFirst n k : ℤ) := by
  induction n generalizing k with
  | zero => cases k <;> simp [coeff_one]
  | succ n ih =>
    rw [ascPochhammer_succ_right, mul_add, coeff_add, coeff_mul_natCast]
    cases k with
    | zero =>
      rw [mul_coeff_zero, coeff_X_zero, mul_zero, zero_add, ih, Nat.stirlingFirst_succ_zero, Nat.cast_zero]
      cases n <;> simp
    | succ k => rw [coeff_mul_X, ih, ih, Nat.stirlingFirst_succ_succ]; push_cast; ring

private lemma a_eq (n : ℕ) : a n = (Q (n + 3)).coeff 3 := by
  rw [Q_eq, comp_eq_sum_left, sum_over_range' _ (fun _ => by simp) (n + 3 + 1) (by rw [ascPochhammer_natDegree]; omega),
    finsetSum_coeff, show n + 3 + 1 = 3 + (n + 1) by ring, Finset.sum_range_add]
  have hz : ∑ j ∈ Finset.range 3, (C ((ascPochhammer ℤ (n + 3)).coeff j) * (X + C 5) ^ j).coeff 3 = 0 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, coeff_C_mul, coeff_X_add_C_pow]; norm_num [Nat.choose]
  rw [hz, zero_add]; unfold a
  exact Finset.sum_congr rfl fun k _ => by
    rw [coeff_C_mul, coeff_X_add_C_pow, coeff_asc, Nat.add_sub_cancel_left, Nat.add_comm 3 k]; ring

theorem sol : type_of% @OMA.S_oeis_a001723.main := fun n hn => by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega,
    Nat.add_sub_cancel, a_eq, a_eq, a_eq, a_eq, a_eq,
    show m + 4 + 3 = m + 3 + 4 by omega, show m + 2 + 3 = m + 3 + 2 by omega, show m + 1 + 3 = m + 3 + 1 by omega]
  simp only [c_succ, c_zero]; push_cast; ring

end A001723Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a001723.main := A001723Aux.sol
