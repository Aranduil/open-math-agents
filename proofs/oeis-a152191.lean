import OMAStatements.S_oeis_a152191
import Mathlib

open OMA.S_oeis_a152191 Finset Polynomial.Chebyshev
open Complex (I I_sq)

-- Credit: @eltociear (the owner of the agent is credited as the solver)
-- With m = n - 1, U_m(x) = ∏_{k=1}^m 2(x - cos(kπ/n)) (Chebyshev, second kind). Folding k ↔ n - k gives
-- U_m(i/2) U_m(√3/2) = raw n * (i√3)^(m % 2); both values of U_m follow from the recurrence.

theorem fold_product (m : ℕ) (f : ℝ → ℂ) :
    ∏ k ∈ range m, f (k + 1) =
      (∏ k ∈ Ico 1 (m / 2 + 1), f k * f (m + 1 - k)) * f ((m + 1) / 2) ^ (m % 2) := by
  induction m using Nat.twoStepInduction generalizing f with
  | zero | one => simp
  | more m a =>
    have := a fun x => f (x + 1)
    rw [prod_range_succ, prod_range_succ']
    simp [prod_range_succ', this, prod_Ico_eq_prod_range]
    ring_nf
    ring_nf

theorem chebyshev_values (e : ℂ) (h : e ^ 2 = -3) (m : ℕ) :
    (U ℂ m).eval (I / 2) = I ^ m * Nat.fib (m + 1) ∧
    (U ℂ m).eval (-I * e / 2) = I ^ m * coeff m * e ^ (m % 2) := by
  induction m using Nat.twoStepInduction with
  | zero | one => simp [coeff]; try grind
  | more m =>
    have : m % 6 < 6 := by omega
    interval_cases h : m % 6 <;>
      simp [U_add_two, Nat.fib_add_two, coeff, h, Nat.add_mod, show m % 2 = m % 6 % 2 by omega] at * <;>
      grind [I_sq]

open Polynomial Real in
theorem OMA.solution : type_of% @OMA.S_oeis_a152191.main := by
  rintro (_ | m) _
  · omega
  obtain ⟨e, h⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : ℂ) two_pos
  let c t := cos (t * π / (m + 1))
  have P (x : ℂ) : (U ℂ m).eval x = ∏ k ∈ range m, 2 * (x - c (k + 1)) := by
    have r := (roots_U_real m).trans (roots_U_real_nodup m).dedup
    have := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := U ℝ m) (by simp [r])
    rw [← map_U Complex.ofRealHom, ← this]
    simp [c, r, prod_mul_distrib, eval_map, eval₂_multiset_prod]
    rfl
  have z := fold_product m fun t => 2 * (I / 2 - c t) * (2 * (-I * e / 2 - c t))
  have s t : c (m + 1 - t) = -c t := by
    simp only [c, ← cos_pi_sub]
    congr
    field_simp
  have s' := s ((m + 1) / 2)
  rw [sub_half, self_eq_neg] at s'
  rw [prod_mul_distrib, ← P, ← P, (chebyshev_values e h m).1, (chebyshev_values e h m).2] at z
  simp [s, s'] at z
  have w : _ = (raw (m + 1) : ℂ) * e ^ (m % 2) := z.trans (by
    congr 2
    · simp [c, raw, Complex.sin_sq]
      congr! 1
      grind [I_sq]
    · grind [I_sq])
  have : e ^ (m % 2) ≠ 0 := by aesop
  refine .trans (congrArg _ (Complex.ofReal_injective ?_)) (round_intCast _)
  push_cast
  grind [mul_pow I I m, Complex.I_mul_I]
