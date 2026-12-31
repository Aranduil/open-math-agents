import OMAStatements.S_oeis_a295317
import Mathlib

open OMA.S_oeis_a295317 in
theorem OMA.solution : type_of% @OMA.S_oeis_a295317.main := fun n hn => by
  have ps (x m : ℕ) (hm : m ≤ x) :
      ((∑ i ∈ Finset.Icc 1 m, i * (x - i) * (i % 2) : ℕ) : ℚ) =
        (x : ℚ) * (((m + 1) / 2 : ℕ) : ℚ) ^ 2 - (((m + 1) / 2 : ℕ) : ℚ) * (4 * (((m + 1) / 2 : ℕ) : ℚ) ^ 2 - 1) / 3 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Nat.cast_add, ih (by omega), Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)]
      rcases Nat.mod_two_eq_zero_or_one m with h | h
      · have e : (m : ℚ) + 1 = 2 * (((m + 1) / 2 : ℕ) : ℚ) + 1 := by exact_mod_cast (show m + 1 = 2 * ((m + 1) / 2) + 1 by omega)
        rw [show (m + 1) % 2 = 1 by omega, show (m + 1 + 1) / 2 = (m + 1) / 2 + 1 by omega]
        generalize (m + 1) / 2 = K at e ⊢; push_cast; rw [e]; ring
      · rw [show (m + 1) % 2 = 0 by omega, show (m + 1 + 1) / 2 = (m + 1) / 2 by omega]
        generalize (m + 1) / 2 = K; push_cast; ring
  have cl (x : ℕ) : (a x : ℚ) = (x : ℚ) * (((x - 1) / 2 + 1) / 2 : ℕ) ^ 2 -
      (((x - 1) / 2 + 1) / 2 : ℕ) * (4 * ((((x - 1) / 2 + 1) / 2 : ℕ) : ℚ) ^ 2 - 1) / 3 := ps x ((x - 1) / 2) (by omega)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 13 := ⟨n - 13, by omega⟩
  simp only [Nat.reduceSubDiff]
  have key : ((a (m + 13) : ℤ) : ℚ) = (((a (m + 12) : ℤ) + 3 * a (m + 9) - 3 * a (m + 8) -
      3 * a (m + 5) + 3 * a (m + 4) + a (m + 1) - a m : ℤ) : ℚ) := by
    push_cast; simp only [cl]
    rw [show ((m + 13 - 1) / 2 + 1) / 2 = ((m + 1 - 1) / 2 + 1) / 2 + 3 by omega,
      show ((m + 9 - 1) / 2 + 1) / 2 = ((m + 1 - 1) / 2 + 1) / 2 + 2 by omega,
      show ((m + 5 - 1) / 2 + 1) / 2 = ((m + 1 - 1) / 2 + 1) / 2 + 1 by omega,
      show ((m + 12 - 1) / 2 + 1) / 2 = ((m - 1) / 2 + 1) / 2 + 3 by omega,
      show ((m + 8 - 1) / 2 + 1) / 2 = ((m - 1) / 2 + 1) / 2 + 2 by omega,
      show ((m + 4 - 1) / 2 + 1) / 2 = ((m - 1) / 2 + 1) / 2 + 1 by omega]
    generalize ((m + 1 - 1) / 2 + 1) / 2 = A; generalize ((m - 1) / 2 + 1) / 2 = B; push_cast; ring
  exact_mod_cast key
