import OMAStatements.S_mo_277864
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.Trigonometric

-- Problem: |1 + w^k + ... + w^((l-1)k)|^2 = (sin(pi l k/n)/sin(pi k/n))^2 (MathOverflow 277864)
-- Credit: @yhay81
-- w^k = exp(i x) with x = 2 pi k / n is not 1, so the geometric sum is (exp(i x l) - 1)/(exp(i x) - 1),
-- and |exp(i t) - 1| = |2 sin(t/2)|.

open Complex in
theorem OMA.solution : type_of% @OMA.S_mo_277864.main := by
  intro n k ℓ hk hkn
  have hn : n ≠ 0 := by omega
  have hprim := Complex.isPrimitiveRoot_exp n hn
  have hne : Complex.exp (2 * Real.pi * I / n) ^ k ≠ 1 := hprim.pow_ne_one_of_pos_of_lt hk.ne' hkn
  set x : ℝ := 2 * Real.pi * k / n with hx
  have hwk : Complex.exp (2 * Real.pi * I / n) ^ k = Complex.exp (I * (x : ℂ)) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    rw [hx]; push_cast; ring
  have hsum : ∑ j ∈ Finset.range ℓ, Complex.exp (2 * Real.pi * I / n) ^ (j * k) =
      ∑ j ∈ Finset.range ℓ, (Complex.exp (2 * Real.pi * I / n) ^ k) ^ j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← pow_mul, Nat.mul_comm j k]
  rw [hsum, geom_sum_eq hne, hwk, ← Complex.exp_nat_mul]
  have e : (ℓ : ℂ) * (I * (x : ℂ)) = I * ((x * ℓ : ℝ) : ℂ) := by push_cast; ring
  rw [e, norm_div, Complex.norm_exp_I_mul_ofReal_sub_one, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, Real.norm_eq_abs, div_pow, sq_abs, sq_abs]
  have e1 : x * ℓ / 2 = Real.pi * ℓ * k / n := by rw [hx]; ring
  have e2 : x / 2 = Real.pi * k / n := by rw [hx]; ring
  rw [e1, e2]
  ring
