import OMAReductions.R_oeis_a398403_R2
import Mathlib

section
open Polynomial

/-- Eisenstein at 2 after the substitution X ↦ 18 X + b. -/
theorem OMA.A398403aux.eis (m : ℕ) (q : ℤ[X]) (hq : q.degree ≤ m) (h0 : q.eval 0 % 2 = 1) (f : ℚ[X]) (b d : ℚ) (hd : d ≠ 0)
    (hf : C d * f = ((X ^ (m + 1) + C 2 * q).map (Int.castRingHom ℚ)).comp (C 18 * X + C b)) :
    Irreducible f := by
  have hl : (C 2 * q).degree < (X ^ (m + 1) : ℤ[X]).degree := by
    rw [degree_C_mul two_ne_zero, degree_X_pow]
    exact hq.trans_lt (Nat.cast_lt.mpr m.lt_succ_self)
  have hm : (X ^ (m + 1) + C 2 * q).Monic := (monic_X_pow _).add_of_left hl
  have hn := natDegree_eq_of_degree_eq_some ((degree_add_eq_left_of_degree_lt hl).trans (degree_X_pow _))
  have h2 : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime two_ne_zero).mpr Int.prime_two
  have := invertibleOfNonzero (show (18 : ℚ) ≠ 0 by norm_num)
  apply (irreducible_isUnit_mul (isUnit_C.mpr hd.isUnit)).mp
  rw [hf]
  apply (MulEquiv.irreducible_iff (algEquivCMulXAddC (18 : ℚ) b)).mpr
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp
  apply (hm.isEisensteinAt_of_mem_of_notMem h2.ne_top ?_ ?_).irreducible h2 hm.isPrimitive (by omega)
  · intro n h
    rw [hn] at h
    simp [coeff_X_pow, h.ne, Ideal.mem_span_singleton]
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    simp [coeff_zero_eq_eval_zero]
    omega

theorem OMA.solution : OMA.R_oeis_a398403_R2.H2 := by
  intro i
  apply OMA.A398403aux.eis (![0, 1, 1, 3, 3] i) (![1, 1, X + 1, 2 * X ^ 3 + 5 * X ^ 2 + 6 * X + 9, 2 * X ^ 2 + 11] i)
    (b := ![-1, 1, 0, 0, 1] i) (d := ![1, 3, 2, 18, 27] i)
  all_goals fin_cases i
  all_goals first | exact Polynomial.funext fun x => by simp; ring | norm_num
  all_goals compute_degree!

end
