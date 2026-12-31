import OMAStatements.S_mo_144080
import Mathlib.Algebra.ContinuedFractions.Computation.Approximations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace OMA.R_mo_144080_R1

/-- The partial denominators of the continued fraction of `1 / π` are
unbounded, even after discarding any finite prefix. -/
def H1 : Prop :=
  ∀ (B : ℝ) (M : ℕ), ∃ i : ℕ, M ≤ i ∧ ∃ a : ℝ, B < a ∧
    (GenContFract.of Real.pi⁻¹).partDens.get? i = some a

/-- An integer form of the continued-fraction error estimate. The next digit
controls the approximation error and the denominator grows at least as fast
as the corresponding Fibonacci number. -/
def H2 : Prop :=
  ∀ (x : ℝ) (i : ℕ) (a : ℝ), 0 < a →
    (GenContFract.of x).partDens.get? i = some a →
    ∃ (p : ℤ) (q : ℕ), 0 < q ∧ Nat.fib (i + 1) ≤ q ∧
      (GenContFract.of x).convs i = (p : ℝ) / q ∧
      (q : ℝ) ^ 2 * |x - (p : ℝ) / q| ≤ 1 / a

private theorem absSinNearMultiple (x : ℝ) (p : ℤ) :
    |Real.sin x| ≤ |x - (p : ℝ) * Real.pi| := by
  have habs : |Real.sin (x - (p : ℝ) * Real.pi)| = |Real.sin x| := by
    rw [Real.sin_sub_int_mul_pi, abs_mul, abs_zpow]
    simp
  rw [← habs]
  exact Real.abs_sin_le_abs

private theorem scaleApproximation (q : ℝ) (hq : 0 < q) (p : ℤ) :
    q * |q - (p : ℝ) * Real.pi| =
      Real.pi * (q ^ 2 * |Real.pi⁻¹ - (p : ℝ) / q|) := by
  have hfactor : q - (p : ℝ) * Real.pi =
      Real.pi * q * (Real.pi⁻¹ - (p : ℝ) / q) := by
    field_simp [hq.ne', Real.pi_ne_zero]
  rw [hfactor, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hq]
  ring

theorem main : H1 → H2 → type_of% @OMA.S_mo_144080.main := by
  intro hunbounded hconvergent ε hε N
  obtain ⟨i, hi, a, ha, hdigit⟩ := hunbounded (Real.pi / ε) (N + 5)
  have ha_pos : 0 < a := (div_pos Real.pi_pos hε).trans ha
  obtain ⟨p, q, hq_pos, hq_fib, _, herror⟩ := hconvergent Real.pi⁻¹ i a ha_pos hdigit
  have hi_fib : i + 1 ≤ Nat.fib (i + 1) := Nat.le_fib_self (by omega)
  refine ⟨q, by omega, ?_⟩
  have hq_cast : (0 : ℝ) < q := by exact_mod_cast hq_pos
  rw [abs_mul, abs_of_pos hq_cast]
  calc
    _ ≤ (q : ℝ) * |(q : ℝ) - (p : ℝ) * Real.pi| :=
      mul_le_mul_of_nonneg_left (absSinNearMultiple q p) hq_cast.le
    _ = Real.pi * ((q : ℝ) ^ 2 * |Real.pi⁻¹ - (p : ℝ) / q|) :=
      scaleApproximation q hq_cast p
    _ ≤ Real.pi * (1 / a) := mul_le_mul_of_nonneg_left herror Real.pi_pos.le
    _ < ε := by
      rw [mul_one_div, div_lt_iff₀ ha_pos]
      have hπ := (div_lt_iff₀ hε).mp ha
      simpa only [mul_comm] using hπ

end OMA.R_mo_144080_R1
