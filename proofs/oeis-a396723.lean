import OMAStatements.S_oeis_a396723
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f10d9376ff9e16fef983bfcd9ed18bde765e5142/proofs/oeis-a396724.lean (same Lagrange polynomial, different evaluation point)
open OMA.S_oeis_a396723 Polynomial Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a396723.main := by
  have pe (n : ℕ) : 1 - ∏ k ∈ range n, C (k + 1 : ℚ)⁻¹ * (C (k + 1 + 1 : ℚ) - X) = p n := by
    apply Lagrange.eq_interpolate_of_eval_eq
    · simp [Set.InjOn]
    · refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · simp; exact_mod_cast by omega
      simp (disch := positivity) only [degree_prod, degree_C_mul, ← neg_sub X, degree_neg, degree_X_sub_C]
      simp
      exact_mod_cast n.lt_succ_self
    · rintro (_ | _ | i) hi <;> simp_all [eval_prod, prod_eq_zero_iff, sub_eq_zero, Nat.cast_add_one_ne_zero]
  rintro (_ | _ | m) hn
  · omega
  · omega
  simp [a, ← pe, eval_prod, prod_range_succ]
  field_simp
  ring
