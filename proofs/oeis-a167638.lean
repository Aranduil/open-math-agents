import OMAStatements.S_oeis_a167638
import Mathlib
open Polynomial (aeval_C aeval_X coeff_X_mul coeff_sub)
open Nat (cast_mul cast_one cast_sub choose_eq_zero_of_lt choose_self factorial factorial_succ)
open Finset (Icc mem_Icc mem_coe mem_filter mem_product mem_range mem_sigma range sum_congr sum_empty sum_eq_zero sum_mul sum_nbij sum_range_succ' sum_sigma' sum_subset)

namespace OMA.S_oeis_a167638

open PowerSeries BigOperators

/-! ### Part 1: Legendre-Delannoy Polynomials and 3-Term Recurrence in `ℚ[T]` -/

private noncomputable def legPoly (n : ℕ) : Polynomial ℚ :=
  ∑ k ∈ range (n + 1), Polynomial.C ((Nat.choose n k : ℚ) ^ 2) * Polynomial.X ^ k

private lemma coeff_legPoly (n k : ℕ) :
    (legPoly n).coeff k = (Nat.choose n k : ℚ) ^ 2 := by
  simp only [legPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hkn : k ≤ n
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hne; simp [hne.symm]
    · intro h; exact absurd (mem_range.mpr (by omega)) h
  · rw [choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_pow (by norm_num)]
    refine sum_eq_zero fun b hb => ?_
    have hbn : b ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hb)
    simp [show k ≠ b by omega]

private lemma legPoly_recurrence (n : ℕ) (hn : 1 ≤ n) :
    Polynomial.C ((n + 1 : ℕ) : ℚ) * legPoly (n + 1) =
      Polynomial.C ((2 * n + 1 : ℕ) : ℚ) * (1 + Polynomial.X) * legPoly n -
      Polynomial.C (n : ℚ) * (1 - Polynomial.X) ^ 2 * legPoly (n - 1) := by
  ext k
  have h1X : (1 + Polynomial.X : Polynomial ℚ) * legPoly n =
      legPoly n + Polynomial.X * legPoly n := by ring
  have hsq : (1 - Polynomial.X : Polynomial ℚ) ^ 2 * legPoly (n - 1) =
      legPoly (n - 1) - Polynomial.C 2 * (Polynomial.X * legPoly (n - 1)) +
        Polynomial.X ^ 2 * legPoly (n - 1) := by
    simp only [map_ofNat]; ring
  rw [Polynomial.coeff_C_mul, coeff_sub, mul_assoc, Polynomial.coeff_C_mul,
      mul_assoc, Polynomial.coeff_C_mul, h1X, hsq,
      Polynomial.coeff_add, Polynomial.coeff_add, coeff_sub, Polynomial.coeff_C_mul]
  cases k with
  | zero =>
      simp only [Polynomial.coeff_X_mul_zero, Polynomial.coeff_X_pow_mul', show ¬ 2 ≤ 0 by omega,
        ↓reduceIte, coeff_legPoly, Nat.choose_zero_right, cast_one, one_pow]
      push_cast; ring
  | succ k =>
      cases k with
      | zero =>
          simp only [coeff_X_mul, Polynomial.coeff_X_pow_mul', show ¬ 2 ≤ 1 by omega,
            ↓reduceIte, coeff_legPoly, zero_add, Nat.choose_one_right, Nat.choose_zero_right, cast_one, one_pow]
          have hnm : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
            rw [cast_sub hn, cast_one]
          rw [hnm]; push_cast; ring
      | succ j =>
          simp only [coeff_X_mul, Polynomial.coeff_X_pow_mul', show 2 ≤ j + 2 by omega,
            ↓reduceIte, show j + 2 - 2 = j by omega, coeff_legPoly]
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
          simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
          by_cases hgt : m + 2 < j + 2
          · rw [choose_eq_zero_of_lt (by omega : m + 2 < j + 2),
                choose_eq_zero_of_lt (by omega : m + 1 < j + 2),
                choose_eq_zero_of_lt (by omega : m + 1 < j + 1),
                choose_eq_zero_of_lt (by omega : m < j + 2),
                choose_eq_zero_of_lt (by omega : m < j + 1),
                choose_eq_zero_of_lt (by omega : m < j)]
            push_cast; ring
          · by_cases heq1 : j + 2 = m + 2
            · have hjm : m = j := by omega
              rw [hjm]
              rw [choose_self, choose_eq_zero_of_lt (by omega : j + 1 < j + 2),
                  choose_self, choose_eq_zero_of_lt (by omega : j < j + 2),
                  choose_eq_zero_of_lt (by omega : j < j + 1), choose_self]
              push_cast; ring
            · by_cases heq2 : j + 2 = m + 1
              · have hjm : m = j + 1 := by omega
                subst hjm
                have h1 : Nat.choose (j + 3) (j + 2) = j + 3 := Nat.choose_succ_self_right (j + 2)
                have h2 : Nat.choose (j + 2) (j + 1) = j + 2 := Nat.choose_succ_self_right (j + 1)
                have h3 : Nat.choose (j + 1) j = j + 1 := Nat.choose_succ_self_right j
                rw [show j + 1 + 1 + 1 = j + 3 by omega, show j + 1 + 1 = j + 2 by omega,
                    h1, choose_self, h2, choose_eq_zero_of_lt (by omega : j + 1 < j + 2),
                    choose_self, h3]
                push_cast; ring
              · -- General case: `j + 2 ≤ m`!
                have hjm : j + 2 ≤ m := by omega
                set D : ℚ := ((factorial (j + 2) : ℕ) : ℚ) * ((factorial (m - j) : ℕ) : ℚ)
                have hD0 : D ≠ 0 := mul_ne_zero
                  (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
                  (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
                have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD0
                apply mul_left_cancel₀ hD2
                -- Express `D * C(...)` in terms of `m!` for all 6 binomial coefficients!
                have hc1 : D * (Nat.choose (m + 2) (j + 2) : ℚ) =
                    ((m + 2 : ℕ) : ℚ) * ((m + 1 : ℕ) : ℚ) * ((factorial m : ℕ) : ℚ) := by
                  have h := Nat.choose_mul_factorial_mul_factorial (show j + 2 ≤ m + 2 by omega)
                  have hsub : m + 2 - (j + 2) = m - j := by omega
                  rw [hsub] at h
                  have hq : (Nat.choose (m + 2) (j + 2) : ℚ) * D = ((factorial (m + 2) : ℕ) : ℚ) := by
                    simpa [D, mul_assoc] using (show ((Nat.choose (m + 2) (j + 2) * factorial (j + 2) * factorial (m - j) : ℕ) : ℚ) =
                      ((factorial (m + 2) : ℕ) : ℚ) by exact_mod_cast h)
                  rw [mul_comm, hq, factorial_succ, factorial_succ]
                  push_cast; ring
                have hc2 : D * (Nat.choose (m + 1) (j + 2) : ℚ) =
                    ((m + 1 : ℕ) : ℚ) * ((m - j : ℕ) : ℚ) * ((factorial m : ℕ) : ℚ) := by
                  have h := Nat.choose_mul_factorial_mul_factorial (show j + 2 ≤ m + 1 by omega)
                  have hsub : m + 1 - (j + 2) = m - j - 1 := by omega
                  have hf : factorial (m - j) = (m - j) * factorial (m - j - 1) := by
                    rw [show m - j = (m - j - 1) + 1 by omega, factorial_succ, show m - j - 1 + 1 = m - j by omega]
                  rw [hsub] at h
                  have hq : (Nat.choose (m + 1) (j + 2) : ℚ) * ((factorial (j + 2) : ℕ) : ℚ) *
                      ((factorial (m - j - 1) : ℕ) : ℚ) = ((factorial (m + 1) : ℕ) : ℚ) :=
                    mod_cast h
                  calc D * (Nat.choose (m + 1) (j + 2) : ℚ)
                    _ = ((m - j : ℕ) : ℚ) * ((Nat.choose (m + 1) (j + 2) : ℚ) *
                          ((factorial (j + 2) : ℕ) : ℚ) * ((factorial (m - j - 1) : ℕ) : ℚ)) := by
                          simp only [D, hf, cast_mul]; ring
                    _ = ((m - j : ℕ) : ℚ) * ((factorial (m + 1) : ℕ) : ℚ) := by rw [hq]
                    _ = ((m + 1 : ℕ) : ℚ) * ((m - j : ℕ) : ℚ) * ((factorial m : ℕ) : ℚ) := by
                          rw [factorial_succ]; push_cast; ring
                have hc3 : D * (Nat.choose (m + 1) (j + 1) : ℚ) =
                    ((j + 2 : ℕ) : ℚ) * ((m + 1 : ℕ) : ℚ) * ((factorial m : ℕ) : ℚ) := by
                  have h := Nat.choose_mul_factorial_mul_factorial (show j + 1 ≤ m + 1 by omega)
                  have hsub : m + 1 - (j + 1) = m - j := by omega
                  rw [hsub] at h
                  have hq : (Nat.choose (m + 1) (j + 1) : ℚ) * ((factorial (j + 1) : ℕ) : ℚ) *
                      ((factorial (m - j) : ℕ) : ℚ) = ((factorial (m + 1) : ℕ) : ℚ) :=
                    mod_cast h
                  calc D * (Nat.choose (m + 1) (j + 1) : ℚ)
                    _ = ((j + 2 : ℕ) : ℚ) * ((Nat.choose (m + 1) (j + 1) : ℚ) *
                          ((factorial (j + 1) : ℕ) : ℚ) * ((factorial (m - j) : ℕ) : ℚ)) := by
                          simp only [D, factorial_succ (j + 1), cast_mul]; ring
                    _ = ((j + 2 : ℕ) : ℚ) * ((factorial (m + 1) : ℕ) : ℚ) := by rw [hq]
                    _ = ((j + 2 : ℕ) : ℚ) * ((m + 1 : ℕ) : ℚ) * ((factorial m : ℕ) : ℚ) := by
                          rw [factorial_succ]; push_cast; ring
                have hc4 : D * (Nat.choose m (j + 2) : ℚ) =
                    ((m - j : ℕ) : ℚ) * ((m - j - 1 : ℕ) : ℚ) * ((factorial m : ℕ) : ℚ) := by
                  have h := Nat.choose_mul_factorial_mul_factorial hjm
                  have hsub : m - (j + 2) = m - j - 2 := by omega
                  have hf : factorial (m - j) = (m - j) * ((m - j - 1) * factorial (m - j - 2)) := by
                    have h1 : m - j = (m - j - 1) + 1 := by omega
                    have h2 : m - j - 1 = (m - j - 2) + 1 := by omega
                    conv_lhs => rw [h1, factorial_succ, ← h1]
                    conv_lhs => rw [h2, factorial_succ, ← h2]
                  rw [hsub] at h
                  have hq : (Nat.choose m (j + 2) : ℚ) * ((factorial (j + 2) : ℕ) : ℚ) *
                      ((factorial (m - j - 2) : ℕ) : ℚ) = ((factorial m : ℕ) : ℚ) :=
                    mod_cast h
                  calc D * (Nat.choose m (j + 2) : ℚ)
                    _ = ((m - j : ℕ) : ℚ) * ((m - j - 1 : ℕ) : ℚ) * ((Nat.choose m (j + 2) : ℚ) *
                          ((factorial (j + 2) : ℕ) : ℚ) * ((factorial (m - j - 2) : ℕ) : ℚ)) := by
                          simp only [D, hf, cast_mul]; ring
                    _ = ((m - j : ℕ) : ℚ) * ((m - j - 1 : ℕ) : ℚ) * ((factorial m : ℕ) : ℚ) := by rw [hq]
                have hc5 : D * (Nat.choose m (j + 1) : ℚ) =
                    ((j + 2 : ℕ) : ℚ) * ((m - j : ℕ) : ℚ) * ((factorial m : ℕ) : ℚ) := by
                  have h := Nat.choose_mul_factorial_mul_factorial (show j + 1 ≤ m by omega)
                  have hsub : m - (j + 1) = m - j - 1 := by omega
                  have hf : factorial (m - j) = (m - j) * factorial (m - j - 1) := by
                    rw [show m - j = (m - j - 1) + 1 by omega, factorial_succ, show m - j - 1 + 1 = m - j by omega]
                  rw [hsub] at h
                  have hq : (Nat.choose m (j + 1) : ℚ) * ((factorial (j + 1) : ℕ) : ℚ) *
                      ((factorial (m - j - 1) : ℕ) : ℚ) = ((factorial m : ℕ) : ℚ) :=
                    mod_cast h
                  calc D * (Nat.choose m (j + 1) : ℚ)
                    _ = ((j + 2 : ℕ) : ℚ) * ((m - j : ℕ) : ℚ) * ((Nat.choose m (j + 1) : ℚ) *
                          ((factorial (j + 1) : ℕ) : ℚ) * ((factorial (m - j - 1) : ℕ) : ℚ)) := by
                          simp only [D, factorial_succ (j + 1), hf, cast_mul]; ring
                    _ = ((j + 2 : ℕ) : ℚ) * ((m - j : ℕ) : ℚ) * ((factorial m : ℕ) : ℚ) := by rw [hq]
                have hc6 : D * (Nat.choose m j : ℚ) =
                    ((j + 2 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ) * ((factorial m : ℕ) : ℚ) := by
                  have h := Nat.choose_mul_factorial_mul_factorial (show j ≤ m by omega)
                  have hq : (Nat.choose m j : ℚ) * ((factorial j : ℕ) : ℚ) *
                      ((factorial (m - j) : ℕ) : ℚ) = ((factorial m : ℕ) : ℚ) :=
                    mod_cast h
                  calc D * (Nat.choose m j : ℚ)
                    _ = ((j + 2 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ) * ((Nat.choose m j : ℚ) *
                          ((factorial j : ℕ) : ℚ) * ((factorial (m - j) : ℕ) : ℚ)) := by
                          simp only [D, factorial_succ (j + 1), factorial_succ j, cast_mul]; ring
                    _ = ((j + 2 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ) * ((factorial m : ℕ) : ℚ) := by rw [hq]
                have hmj : ((m - j : ℕ) : ℚ) = (m : ℚ) - (j : ℚ) := by rw [cast_sub (by omega)]
                have hmj1 : ((m - j - 1 : ℕ) : ℚ) = (m : ℚ) - (j : ℚ) - 1 := by
                  rw [cast_sub (by omega), hmj, cast_one]
                rw [show m + 1 + 1 = m + 2 by omega]
                have hL : D ^ 2 * (((m + 2 : ℕ) : ℚ) * (Nat.choose (m + 2) (j + 2) : ℚ) ^ 2) =
                    ((m + 2 : ℕ) : ℚ) * (D * (Nat.choose (m + 2) (j + 2) : ℚ)) ^ 2 := by ring
                have hR : D ^ 2 * (((2 * (m + 1) + 1 : ℕ) : ℚ) *
                      ((Nat.choose (m + 1) (j + 2) : ℚ) ^ 2 + (Nat.choose (m + 1) (j + 1) : ℚ) ^ 2) -
                      ((m + 1 : ℕ) : ℚ) * ((Nat.choose m (j + 2) : ℚ) ^ 2 -
                        2 * (Nat.choose m (j + 1) : ℚ) ^ 2 + (Nat.choose m j : ℚ) ^ 2)) =
                    ((2 * (m + 1) + 1 : ℕ) : ℚ) *
                      ((D * (Nat.choose (m + 1) (j + 2) : ℚ)) ^ 2 + (D * (Nat.choose (m + 1) (j + 1) : ℚ)) ^ 2) -
                    ((m + 1 : ℕ) : ℚ) * ((D * (Nat.choose m (j + 2) : ℚ)) ^ 2 -
                      2 * (D * (Nat.choose m (j + 1) : ℚ)) ^ 2 + (D * (Nat.choose m j : ℚ)) ^ 2) := by ring
                rw [hL, hR, hc1, hc2, hc3, hc4, hc5, hc6, hmj1, hmj]
                push_cast; ring

/-! ### Part 2: Algebraic Identity in `PowerSeries (Polynomial ℚ)` -/

private lemma eq_of_derivative_eq_zero {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (f : PowerSeries R) (hf0 : coeff 0 f = 0) (hd : derivative R f = 0) :
    f = 0 := by
  apply ext; intro n
  cases n with
  | zero => simpa using hf0
  | succ n =>
      have h := congrArg (coeff n) hd
      rw [coeff_derivative, map_zero] at h
      have hne : ((n : R) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      exact (mul_eq_zero.mp h).resolve_right hne

private noncomputable def Pseries : PowerSeries (Polynomial ℚ) :=
  mk legPoly

private noncomputable def Dpoly : PowerSeries (Polynomial ℚ) :=
  1 - C (Polynomial.C 2 * (1 + Polynomial.X)) * X +
    C ((1 - Polynomial.X) ^ 2) * X ^ 2

private lemma ps_deriv_mul (f g : PowerSeries (Polynomial ℚ)) :
    derivative (Polynomial ℚ) (f * g) =
      f * derivative (Polynomial ℚ) g + g * derivative (Polynomial ℚ) f := by
  simp [Derivation.leibniz]

private lemma ps_deriv_pow (f : PowerSeries (Polynomial ℚ)) (k : ℕ) :
    derivative (Polynomial ℚ) (f ^ k) =
      (k : PowerSeries (Polynomial ℚ)) * f ^ (k - 1) * derivative (Polynomial ℚ) f := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, ps_deriv_mul, ih]
      cases k with
      | zero => simp
      | succ k =>
          simp only [Nat.add_sub_cancel, Nat.cast_add, cast_one, pow_succ]
          ring

private lemma Dpoly_mul_Pseries_sq : Dpoly * Pseries ^ 2 = 1 := by
  -- First prove `Dpoly * Pseries' = (C (1 + T) - C ((1 - T)^2) * Y) * Pseries`!
  have hode : Dpoly * derivative (Polynomial ℚ) Pseries =
      (C (1 + Polynomial.X) - C ((1 - Polynomial.X) ^ 2) * X) * Pseries := by
    apply ext; intro n
    rw [Dpoly, add_mul, sub_mul, one_mul, mul_assoc, mul_assoc, sub_mul, mul_assoc,
        map_add, map_sub, map_sub, coeff_C_mul, coeff_C_mul,
        coeff_C_mul, coeff_C_mul, coeff_derivative]
    cases n with
    | zero =>
        rw [coeff_zero_X_mul, coeff_zero_X_mul, coeff_X_pow_mul']
        simp only [show ¬ 2 ≤ 0 by omega, ↓reduceIte, mul_zero, sub_zero, add_zero,
          Pseries, coeff_mk, legPoly, Finset.sum_range_succ, Finset.range_zero,
          sum_empty, zero_add, choose_self, Nat.choose_zero_right,
          cast_one, one_pow, pow_zero, pow_one, mul_one, map_one]
        ring
    | succ n =>
        rw [coeff_succ_X_mul, coeff_succ_X_mul, coeff_X_pow_mul']
        cases n with
        | zero =>
            simp only [show ¬ 2 ≤ 1 by omega, ↓reduceIte, mul_zero, add_zero,
              coeff_derivative, Pseries, coeff_mk]
            have hrec := legPoly_recurrence 1 (by omega)
            simp only [Nat.sub_self] at hrec
            have hleg0 : legPoly 0 = 1 := by simp [legPoly]
            have hleg1 : legPoly 1 = 1 + Polynomial.X := by
              simp [legPoly, Finset.sum_range_succ]
            rw [hleg1, hleg0] at hrec
            have h2 : Polynomial.C ((1 + 1 : ℕ) : ℚ) = 2 := by rw [map_natCast]; norm_num
            have h3 : Polynomial.C ((2 * 1 + 1 : ℕ) : ℚ) = 3 := by rw [map_natCast]; norm_num
            have h1 : Polynomial.C ((1 : ℕ) : ℚ) = 1 := by simp
            have hc2 : Polynomial.C (2 : ℚ) = 2 := by rw [map_ofNat]
            rw [h2, h3, h1] at hrec
            rw [hleg1, hleg0, hc2]
            push_cast
            linear_combination hrec
        | succ m =>
            simp only [show 2 ≤ m + 2 by omega, ↓reduceIte, show m + 2 - 2 = m by omega,
              coeff_derivative, Pseries, coeff_mk]
            have hrec := legPoly_recurrence (m + 2) (by omega)
            simp only [show m + 2 - 1 = m + 1 by omega] at hrec
            have hc1 : Polynomial.C (((m + 2) + 1 : ℕ) : ℚ) = ((m + 3 : ℕ) : Polynomial ℚ) := by
              rw [map_natCast]
            have hc2 : Polynomial.C ((2 * (m + 2) + 1 : ℕ) : ℚ) = ((2 * m + 5 : ℕ) : Polynomial ℚ) := by
              rw [map_natCast]; congr 1
            have hc3 : Polynomial.C ((m + 2 : ℕ) : ℚ) = ((m + 2 : ℕ) : Polynomial ℚ) := by
              rw [map_natCast]
            rw [hc1, hc2, hc3] at hrec
            have hc2' : Polynomial.C (2 : ℚ) = 2 := by rw [map_ofNat]
            rw [hc2']
            push_cast at hrec ⊢
            linear_combination hrec
  have hd1 : derivative (Polynomial ℚ) (1 : PowerSeries (Polynomial ℚ)) = 0 := by
    simp
  have hdD : derivative (Polynomial ℚ) Dpoly =
      -C (Polynomial.C 2) *
        (C (1 + Polynomial.X) - C ((1 - Polynomial.X) ^ 2) * X) := by
    simp only [Dpoly, map_add, map_sub, hd1, ps_deriv_mul,
      derivative_C, derivative_X, ps_deriv_pow,
      mul_one, mul_zero, add_zero, zero_sub, Nat.reduceSub, pow_one]
    have h2 : ((2 : ℕ) : PowerSeries (Polynomial ℚ)) = C (Polynomial.C 2) := by
      rw [← map_natCast C, ← map_natCast Polynomial.C]
      norm_num
    rw [h2, map_mul C, map_add C, map_one]
    ring
  have hd0 : derivative (Polynomial ℚ) (Dpoly * Pseries ^ 2 - 1) = 0 := by
    have hdp : derivative (Polynomial ℚ) (Pseries ^ 2) =
        C (Polynomial.C 2) * Pseries * derivative (Polynomial ℚ) Pseries := by
      rw [sq, ps_deriv_mul]
      have h2 : (2 : PowerSeries (Polynomial ℚ)) = C (Polynomial.C 2) := by
        rw [show (2 : PowerSeries (Polynomial ℚ)) = ((2 : ℕ) : PowerSeries (Polynomial ℚ)) by norm_num,
            ← map_natCast C, ← map_natCast Polynomial.C]; norm_num
      rw [← h2]; ring
    rw [map_sub, hd1, sub_zero, ps_deriv_mul, hdp, hdD]
    linear_combination C (Polynomial.C 2) * Pseries * hode
  have h0 : coeff 0 (Dpoly * Pseries ^ 2 - 1) = 0 := by
    rw [map_sub, coeff_zero_eq_constantCoeff, map_mul, map_pow, map_one]
    have hD0 : constantCoeff Dpoly = 1 := by
      simp [Dpoly, map_add, map_sub, map_mul, map_pow, constantCoeff_X]
    have hP0 : constantCoeff Pseries = 1 := by
      rw [← coeff_zero_eq_constantCoeff]
      simp [Pseries, legPoly]
    rw [hD0, hP0]; ring
  exact sub_eq_zero.mp (eq_of_derivative_eq_zero _ h0 hd0)

/-! ### Part 3: Substitution Homomorphism `T ↦ 1 + X`, `Y ↦ X^2` and Exponential Matching -/

private noncomputable abbrev evalPoly (p : Polynomial ℚ) : PowerSeries ℚ :=
  Polynomial.aeval (1 + X) p

private noncomputable def evalSub (F : PowerSeries (Polynomial ℚ)) : PowerSeries ℚ :=
  mk fun m =>
    ∑ n ∈ range (m / 2 + 1), coeff (m - 2 * n) (evalPoly (coeff n F))

private lemma coeff_evalSub (F : PowerSeries (Polynomial ℚ)) (m : ℕ) :
    coeff m (evalSub F) =
      ∑ n ∈ range (m / 2 + 1), coeff (m - 2 * n) (evalPoly (coeff n F)) := by
  simp [evalSub]

private lemma evalSub_add (F G : PowerSeries (Polynomial ℚ)) :
    evalSub (F + G) = evalSub F + evalSub G := by
  apply ext; intro m
  simp only [map_add, coeff_evalSub, evalPoly, Finset.sum_add_distrib]

private lemma evalSub_sub (F G : PowerSeries (Polynomial ℚ)) :
    evalSub (F - G) = evalSub F - evalSub G := by
  apply ext; intro m
  simp only [map_sub, coeff_evalSub, evalPoly, Finset.sum_sub_distrib]

private lemma evalSub_one : evalSub 1 = 1 := by
  apply ext; intro m
  rw [coeff_evalSub, PowerSeries.coeff_one, sum_range_succ']
  have hrest : ∑ n ∈ range (m / 2),
      coeff (m - 2 * (n + 1)) (evalPoly (coeff (n + 1) 1)) = 0 := by
    refine sum_eq_zero fun n _ => ?_
    rw [PowerSeries.coeff_one, if_neg (by omega)]; simp [evalPoly]
  rw [hrest, zero_add, PowerSeries.coeff_one, if_pos rfl, mul_zero, Nat.sub_zero]
  simp [evalPoly, PowerSeries.coeff_one]

private lemma evalSub_C (p : Polynomial ℚ) : evalSub (C p) = evalPoly p := by
  apply ext; intro m
  rw [coeff_evalSub, sum_range_succ']
  have hrest : ∑ n ∈ range (m / 2),
      coeff (m - 2 * (n + 1)) (evalPoly (coeff (n + 1) (C p))) = 0 := by
    refine sum_eq_zero fun n _ => ?_
    rw [coeff_C, if_neg (by omega)]; simp [evalPoly]
  rw [hrest, zero_add, coeff_zero_C, mul_zero, Nat.sub_zero]

private lemma evalSub_X : evalSub X = X ^ 2 := by
  apply ext; intro m
  rw [coeff_evalSub, coeff_X_pow]
  by_cases hm : 2 ≤ m
  · rw [Finset.sum_eq_single 1]
    · simp only [coeff_one_X, evalPoly, map_one, mul_one, PowerSeries.coeff_one]
      by_cases hm2 : m = 2
      · subst hm2; simp
      · rw [if_neg (by omega), if_neg (by omega)]
    · intro n _ hne
      rw [coeff_X, if_neg hne]; simp [evalPoly]
    · intro h; exact absurd (mem_range.mpr (by omega)) h
  · rw [if_neg (by omega)]
    refine sum_eq_zero fun n hn => ?_
    have hn0 : n = 0 := by have := mem_range.mp hn; omega
    subst hn0; simp [evalPoly]

private lemma evalSub_mul (F G : PowerSeries (Polynomial ℚ)) :
    evalSub (F * G) = evalSub F * evalSub G := by
  apply ext; intro m
  rw [coeff_evalSub, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a (evalSub F) * coeff b (evalSub G))]
  -- Expand both sides as double sums over `(n1, n2)` and `(i, j)` with `2*(n1+n2) + i + j = m`!
  have hL : ∑ n ∈ range (m / 2 + 1),
      coeff (m - 2 * n) (evalPoly (coeff n (F * G))) =
      ∑ p ∈ (range (m / 2 + 1)).sigma (fun n => range (n + 1)),
        ∑ i ∈ range (m - 2 * p.1 + 1),
          coeff i (evalPoly (coeff p.2 F)) *
            coeff (m - 2 * p.1 - i) (evalPoly (coeff (p.1 - p.2) G)) := by
    rw [← sum_sigma' (range (m / 2 + 1)) (fun n => range (n + 1))
      (fun n n1 => ∑ i ∈ range (m - 2 * n + 1),
        coeff i (evalPoly (coeff n1 F)) *
          coeff (m - 2 * n - i) (evalPoly (coeff (n - n1) G)))]
    refine sum_congr rfl fun n _ => ?_
    rw [PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a F * coeff b G)]
    dsimp only [evalPoly]
    rw [map_sum, map_sum]
    refine sum_congr rfl fun n1 _ => ?_
    rw [map_mul, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => coeff i (evalPoly (coeff n1 F)) *
            coeff j (evalPoly (coeff (n - n1) G)))]
  -- Flatten LHS to a triple sum over `n1, n2, i` with `2*n1 + 2*n2 + i ≤ m`:
  let S : Finset (ℕ × ℕ × ℕ) :=
    ((range (m / 2 + 1)) ×ˢ ((range (m / 2 + 1)) ×ˢ (range (m + 1)))).filter
      (fun t => 2 * t.1 + 2 * t.2.1 + t.2.2 ≤ m)
  let term (t : ℕ × ℕ × ℕ) : ℚ :=
    coeff t.2.2 (evalPoly (coeff t.1 F)) *
      coeff (m - 2 * t.1 - 2 * t.2.1 - t.2.2) (evalPoly (coeff t.2.1 G))
  have hLHS_eq : ∑ n ∈ range (m / 2 + 1),
      coeff (m - 2 * n) (evalPoly (coeff n (F * G))) = ∑ t ∈ S, term t := by
    have hL2 : ∑ p ∈ (range (m / 2 + 1)).sigma (fun n => range (n + 1)),
        ∑ i ∈ range (m - 2 * p.1 + 1),
          coeff i (evalPoly (coeff p.2 F)) *
            coeff (m - 2 * p.1 - i) (evalPoly (coeff (p.1 - p.2) G)) =
        ∑ x ∈ ((range (m / 2 + 1)).sigma (fun n => range (n + 1))).sigma
            (fun p => range (m - 2 * p.1 + 1)),
          coeff x.2 (evalPoly (coeff x.1.2 F)) *
            coeff (m - 2 * x.1.1 - x.2) (evalPoly (coeff (x.1.1 - x.1.2) G)) :=
      sum_sigma' _ _ _
    rw [hL, hL2]
    refine sum_nbij (fun x => (x.1.2, x.1.1 - x.1.2, x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_sigma, mem_range] at hx
      simp only [S, mem_filter, mem_product, mem_range]
      refine ⟨⟨by omega, by omega, by omega⟩, by omega⟩
    · intro x hx y hy hxy
      simp only [mem_coe, mem_sigma, mem_range] at hx hy
      have h1 : x.1.2 = y.1.2 := congrArg Prod.fst hxy
      have h2 : x.1.1 - x.1.2 = y.1.1 - y.1.2 := congrArg (fun p => p.2.1) hxy
      have h3 : x.2 = y.2 := congrArg (fun p => p.2.2) hxy
      have h11 : x.1.1 = y.1.1 := by omega
      exact Sigma.ext (Sigma.ext h11 (heq_of_eq h1)) (heq_of_eq h3)
    · intro t ht
      simp only [S, mem_coe, mem_filter, mem_product, mem_range] at ht
      refine ⟨⟨⟨t.1 + t.2.1, t.1⟩, t.2.2⟩, ?_, ?_⟩
      · simp only [mem_coe, mem_sigma, mem_range]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · refine Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)
    · intro x hx
      simp only [mem_sigma, mem_range] at hx
      simp only [term]
      congr 2; congr 1; omega
  have hRHS_eq : ∑ a ∈ range (m + 1),
      coeff a (evalSub F) * coeff (m - a) (evalSub G) = ∑ t ∈ S, term t := by
    have hR : ∑ a ∈ range (m + 1),
        coeff a (evalSub F) * coeff (m - a) (evalSub G) =
        ∑ x ∈ ((range (m + 1)).sigma (fun a => range (a / 2 + 1))).sigma
            (fun y => range ((m - y.1) / 2 + 1)),
          coeff (x.1.1 - 2 * x.1.2) (evalPoly (coeff x.1.2 F)) *
            coeff (m - x.1.1 - 2 * x.2) (evalPoly (coeff x.2 G)) := by
      have hR1 : ∑ a ∈ range (m + 1),
          coeff a (evalSub F) * coeff (m - a) (evalSub G) =
          ∑ a ∈ range (m + 1), ∑ n1 ∈ range (a / 2 + 1), ∑ n2 ∈ range ((m - a) / 2 + 1),
            coeff (a - 2 * n1) (evalPoly (coeff n1 F)) *
              coeff (m - a - 2 * n2) (evalPoly (coeff n2 G)) := by
        refine sum_congr rfl fun a _ => ?_
        rw [coeff_evalSub, coeff_evalSub, sum_mul]
        refine sum_congr rfl fun n1 _ => ?_
        rw [Finset.mul_sum]
      rw [hR1]
      rw [sum_sigma' (range (m + 1)) (fun a => range (a / 2 + 1))
        (fun a n1 => ∑ n2 ∈ range ((m - a) / 2 + 1),
          coeff (a - 2 * n1) (evalPoly (coeff n1 F)) *
            coeff (m - a - 2 * n2) (evalPoly (coeff n2 G)))]
      exact sum_sigma' _ _ _
    rw [hR]
    refine sum_nbij (fun x => (x.1.2, x.2, x.1.1 - 2 * x.1.2)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_sigma, mem_range] at hx
      simp only [S, mem_filter, mem_product, mem_range]
      refine ⟨⟨by omega, by omega, by omega⟩, by omega⟩
    · intro x hx y hy hxy
      simp only [mem_coe, mem_sigma, mem_range] at hx hy
      have h1 : x.1.2 = y.1.2 := congrArg Prod.fst hxy
      have h2 : x.2 = y.2 := congrArg (fun p => p.2.1) hxy
      have h3 : x.1.1 - 2 * x.1.2 = y.1.1 - 2 * y.1.2 := congrArg (fun p => p.2.2) hxy
      have h11 : x.1.1 = y.1.1 := by omega
      exact Sigma.ext (Sigma.ext h11 (heq_of_eq h1)) (heq_of_eq h2)
    · intro t ht
      simp only [S, mem_coe, mem_filter, mem_product, mem_range] at ht
      refine ⟨⟨⟨2 * t.1 + t.2.2, t.1⟩, t.2.1⟩, ?_, ?_⟩
      · simp only [mem_coe, mem_sigma, mem_range]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · refine Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
    · intro x hx
      simp only [mem_sigma, mem_range] at hx
      simp only [term]
      congr 2; congr 1; omega
  rw [hLHS_eq, hRHS_eq]

private lemma evalSub_pow (F : PowerSeries (Polynomial ℚ)) (k : ℕ) :
    evalSub (F ^ k) = (evalSub F) ^ k := by
  induction k with
  | zero => simp [evalSub_one]
  | succ k ih => rw [pow_succ, pow_succ, evalSub_mul, ih]

private lemma evalSub_sum {ι : Type*} (s : Finset ι) (f : ι → PowerSeries (Polynomial ℚ)) :
    evalSub (∑ i ∈ s, f i) = ∑ i ∈ s, evalSub (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [sum_empty]
      apply ext; intro m; simp [coeff_evalSub]
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha, evalSub_add, ih]

private lemma evalPoly_legPoly (n : ℕ) : evalPoly (legPoly n) = gPoly n := by
  simp only [evalPoly, legPoly, gPoly, map_sum, map_mul, map_pow, aeval_C, aeval_X]
  refine sum_congr rfl fun k _ => ?_
  rfl

/-! ### Part 4: Constructing `E_poly = Q⁻¹ = exp(L_poly)` and Finishing A167638 -/

private noncomputable def Lpoly : PowerSeries (Polynomial ℚ) :=
  mk fun n => if n = 0 then 0 else Polynomial.C ((1 : ℚ) / (n : ℚ)) * legPoly n

private lemma evalSub_Lpoly : evalSub Lpoly = balaLog := by
  apply ext; intro m
  rw [coeff_evalSub, balaLog, coeff_mk, balaLogTrunc, map_sum]
  -- Trim `Icc 1 m` to `Icc 1 (m / 2)` since for `n > m / 2`, `2 * n > m`!
  have htrim : ∑ n ∈ Icc 1 m,
      coeff m (C ((1 : ℚ) / (n : ℚ)) * (gPoly n * X ^ (2 * n))) =
      ∑ n ∈ Icc 1 (m / 2),
        coeff m (C ((1 : ℚ) / (n : ℚ)) * (gPoly n * X ^ (2 * n))) := by
    symm
    refine sum_subset (by intro n hn; simp only [mem_Icc] at hn ⊢; exact ⟨hn.1, by omega⟩) ?_
    intro n hn hnot
    simp only [mem_Icc] at hn hnot
    rw [coeff_C_mul, mul_comm (gPoly n), coeff_X_pow_mul', if_neg (by omega), mul_zero]
  rw [htrim, sum_range_succ']
  simp only [Lpoly, coeff_mk, ↓reduceIte, map_zero, add_zero]
  refine sum_nbij (fun n => n + 1) ?_ ?_ ?_ ?_
  · intro n hn; simp only [mem_range, mem_Icc] at hn ⊢; omega
  · intro a _ b _ hab; dsimp only at hab; omega
  · intro n hn; simp only [mem_coe, mem_Icc] at hn
    exact ⟨n - 1, mem_coe.mpr (mem_range.mpr (by omega)), by dsimp only; omega⟩
  · intro n hn
    simp only [mem_range] at hn
    rw [if_neg (by omega), coeff_C_mul, mul_comm (gPoly (n + 1)),
        coeff_X_pow_mul', if_pos (by omega)]
    simp only [evalPoly, map_mul, aeval_C]
    rw [show Polynomial.aeval (1 + X) (legPoly (n + 1)) = gPoly (n + 1) from evalPoly_legPoly (n + 1)]
    change coeff (m - 2 * (n + 1)) (C ((1 : ℚ) / ((n + 1 : ℕ) : ℚ)) * gPoly (n + 1)) = _
    rw [coeff_C_mul]

private noncomputable def Etrunc (N : ℕ) : PowerSeries (Polynomial ℚ) :=
  ∑ k ∈ range (N + 1),
    C (Polynomial.C ((1 : ℚ) / (factorial k : ℚ))) * Lpoly ^ k

private lemma Lpoly_pow_lt (k n : ℕ) (h : n < k) : coeff n (Lpoly ^ k) = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
      rw [pow_succ, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a (Lpoly ^ k) * coeff b Lpoly)]
      refine sum_eq_zero fun a ha => ?_
      have han : a ≤ n := Nat.lt_succ_iff.mp (mem_range.mp ha)
      by_cases hlt : a < k
      · rw [ih a hlt, zero_mul]
      · rw [show n - a = 0 by omega]; simp [Lpoly]

private lemma Etrunc_agree (N₁ N₂ n : ℕ) (h1 : n ≤ N₁) (h2 : n ≤ N₂) :
    coeff n (Etrunc N₁) = coeff n (Etrunc N₂) := by
  have htrim : ∀ N, n ≤ N → coeff n (Etrunc N) = coeff n (Etrunc n) := by
    intro N hN
    simp only [Etrunc, map_sum, coeff_C_mul]
    symm
    refine sum_subset (Finset.range_mono (by omega : n + 1 ≤ N + 1)) ?_
    intro k hk hnot
    simp only [mem_range] at hk hnot
    rw [Lpoly_pow_lt k n (by omega), mul_zero]
  rw [htrim N₁ h1, htrim N₂ h2]

private noncomputable def Epoly : PowerSeries (Polynomial ℚ) :=
  mk fun n => coeff n (Etrunc n)

private lemma coeff_Epoly_eq_Etrunc (N n : ℕ) (hn : n ≤ N) :
    coeff n Epoly = coeff n (Etrunc N) := by
  rw [Epoly, coeff_mk]
  exact Etrunc_agree n N n (le_refl n) hn

private lemma Epoly_ode :
    X * derivative (Polynomial ℚ) Epoly = Epoly * (Pseries - 1) := by
  have hdL : X * derivative (Polynomial ℚ) Lpoly = Pseries - 1 := by
    apply ext; intro n
    cases n with
    | zero =>
        rw [coeff_zero_X_mul, map_sub, PowerSeries.coeff_one, if_pos rfl]
        simp [Pseries, legPoly]
    | succ n =>
        rw [coeff_succ_X_mul, coeff_derivative, map_sub,
            PowerSeries.coeff_one, if_neg (by omega), sub_zero]
        simp only [Lpoly, Pseries, coeff_mk, Nat.succ_ne_zero, ↓reduceIte]
        have hpos : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        rw [show ((n : Polynomial ℚ) + 1) = Polynomial.C ((n + 1 : ℕ) : ℚ) by rw [map_natCast]; push_cast; ring,
            mul_comm (Polynomial.C ((1 : ℚ) / ((n + 1 : ℕ) : ℚ)) * legPoly (n + 1)), ← mul_assoc,
            ← map_mul, mul_one_div_cancel hpos, map_one, one_mul]
  apply ext; intro n
  -- Compare with `Etrunc n`!
  have hdE : X * derivative (Polynomial ℚ) (Etrunc n) =
      (Etrunc n - C (Polynomial.C ((1 : ℚ) / (factorial n : ℚ))) * Lpoly ^ n) * (Pseries - 1) := by
    have hderiv : derivative (Polynomial ℚ) (Etrunc n) =
        (∑ k ∈ range n, C (Polynomial.C ((1 : ℚ) / (factorial k : ℚ))) * Lpoly ^ k) *
          derivative (Polynomial ℚ) Lpoly := by
      simp only [Etrunc, map_sum]
      rw [sum_range_succ']
      have hd1 : derivative (Polynomial ℚ) (1 : PowerSeries (Polynomial ℚ)) = 0 := by
        simp
      simp only [pow_zero, Nat.factorial_zero, cast_one, div_one, map_one, one_mul,
        hd1, add_zero, sum_mul]
      refine sum_congr rfl fun k _ => ?_
      rw [ps_deriv_mul, derivative_C, mul_zero, add_zero,
          ps_deriv_pow, Nat.add_sub_cancel]
      have hc : C (Polynomial.C ((1 : ℚ) / (factorial (k + 1) : ℚ))) *
          ((k + 1 : ℕ) : PowerSeries (Polynomial ℚ)) =
          C (Polynomial.C ((1 : ℚ) / (factorial k : ℚ))) := by
        rw [show ((k + 1 : ℕ) : PowerSeries (Polynomial ℚ)) = C (Polynomial.C ((k + 1 : ℕ) : ℚ)) by
          rw [map_natCast, map_natCast], ← map_mul, ← map_mul]
        congr 2
        rw [factorial_succ, cast_mul]
        have hpos : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        field_simp [hpos]
      calc C (Polynomial.C ((1 : ℚ) / (factorial (k + 1) : ℚ))) *
            (((k + 1 : ℕ) : PowerSeries (Polynomial ℚ)) * Lpoly ^ k * derivative (Polynomial ℚ) Lpoly)
        _ = (C (Polynomial.C ((1 : ℚ) / (factorial (k + 1) : ℚ))) *
              ((k + 1 : ℕ) : PowerSeries (Polynomial ℚ))) * (Lpoly ^ k * derivative (Polynomial ℚ) Lpoly) := by ring
        _ = C (Polynomial.C ((1 : ℚ) / (factorial k : ℚ))) * Lpoly ^ k *
              derivative (Polynomial ℚ) Lpoly := by rw [hc]; ring
    have hsplit : ∑ k ∈ range n, C (Polynomial.C ((1 : ℚ) / (factorial k : ℚ))) * Lpoly ^ k =
        Etrunc n - C (Polynomial.C ((1 : ℚ) / (factorial n : ℚ))) * Lpoly ^ n := by
      rw [Etrunc, Finset.sum_range_succ]; ring
    rw [hderiv, hsplit]
    calc X * ((Etrunc n - C (Polynomial.C ((1 : ℚ) / (factorial n : ℚ))) * Lpoly ^ n) *
            derivative (Polynomial ℚ) Lpoly)
      _ = (Etrunc n - C (Polynomial.C ((1 : ℚ) / (factorial n : ℚ))) * Lpoly ^ n) *
            (X * derivative (Polynomial ℚ) Lpoly) := by ring
      _ = (Etrunc n - C (Polynomial.C ((1 : ℚ) / (factorial n : ℚ))) * Lpoly ^ n) * (Pseries - 1) := by
            rw [hdL]
  have hLHS : coeff n (X * derivative (Polynomial ℚ) Epoly) =
      coeff n (X * derivative (Polynomial ℚ) (Etrunc n)) := by
    cases n with
    | zero => simp [coeff_zero_X_mul]
    | succ m =>
        rw [coeff_succ_X_mul, coeff_succ_X_mul,
            coeff_derivative, coeff_derivative,
            coeff_Epoly_eq_Etrunc (m + 1) (m + 1) (le_refl _)]
  have hRHS : coeff n (Epoly * (Pseries - 1)) =
      coeff n (Etrunc n * (Pseries - 1)) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a Epoly * coeff b (Pseries - 1)),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a (Etrunc n) * coeff b (Pseries - 1))]
    refine sum_congr rfl fun a ha => ?_
    rw [coeff_Epoly_eq_Etrunc n a (Nat.lt_succ_iff.mp (mem_range.mp ha))]
  have htail0 : coeff n
      ((C (Polynomial.C ((1 : ℚ) / (factorial n : ℚ))) * Lpoly ^ n) * (Pseries - 1)) = 0 := by
    rw [mul_assoc, coeff_C_mul, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a (Lpoly ^ n) * coeff b (Pseries - 1))]
    have hsum : ∑ a ∈ range (n + 1), coeff a (Lpoly ^ n) * coeff (n - a) (Pseries - 1) = 0 := by
      refine sum_eq_zero fun a ha => ?_
      have han : a ≤ n := Nat.lt_succ_iff.mp (mem_range.mp ha)
      by_cases heq : a = n
      · subst heq; rw [Nat.sub_self, map_sub, PowerSeries.coeff_one, if_pos rfl]
        simp [Pseries, legPoly]
      · rw [Lpoly_pow_lt n a (by omega), zero_mul]
    rw [hsum, mul_zero]
  rw [hLHS, hdE, sub_mul, map_sub, htail0, sub_zero, hRHS]

private lemma Epoly_quad :
    C Polynomial.X * X ^ 2 * Epoly ^ 2 -
      (1 - C (1 + Polynomial.X) * X) * Epoly + 1 = 0 := by
  set R : PowerSeries (Polynomial ℚ) := Dpoly * Pseries
  have hRP : R * Pseries = 1 := by
    calc R * Pseries = Dpoly * Pseries ^ 2 := by simp only [R]; ring
      _ = 1 := Dpoly_mul_Pseries_sq
  have hR2 : R ^ 2 = Dpoly := by
    calc R ^ 2 = Dpoly * (Dpoly * Pseries ^ 2) := by simp only [R]; ring
      _ = Dpoly := by rw [Dpoly_mul_Pseries_sq, mul_one]
  set Q : PowerSeries (Polynomial ℚ) :=
    C (Polynomial.C (1 / 2 : ℚ)) * (1 - C (1 + Polynomial.X) * X + R)
  have h2half : C (Polynomial.C (2 : ℚ)) * C (Polynomial.C (1 / 2 : ℚ)) = 1 := by
    rw [← map_mul, ← map_mul]; norm_num
  have h2Q : C (Polynomial.C (2 : ℚ)) * Q =
      1 - C (1 + Polynomial.X) * X + R := by
    simp only [Q, ← mul_assoc, h2half, one_mul]
  -- Prove `X * Q' = -Q * (Pseries - 1)` by multiplying by `2 * R` (whose inverse is `(1/2) * Pseries`)!
  have hd1 : derivative (Polynomial ℚ) (1 : PowerSeries (Polynomial ℚ)) = 0 := by
    simp
  have hR_deriv : C (Polynomial.C (2 : ℚ)) * (R * derivative (Polynomial ℚ) R) =
      -C (Polynomial.C (2 : ℚ)) *
        (C (1 + Polynomial.X) - C ((1 - Polynomial.X) ^ 2) * X) := by
    have hd := congrArg (derivative (Polynomial ℚ)) hR2
    rw [ps_deriv_pow, show 2 - 1 = 1 by rfl, pow_one] at hd
    have h2 : ((2 : ℕ) : PowerSeries (Polynomial ℚ)) = C (Polynomial.C 2) := by
      rw [← map_natCast C, ← map_natCast Polynomial.C]; norm_num
    rw [h2] at hd
    have hRmul : C (Polynomial.C 2) * (R * derivative (Polynomial ℚ) R) =
        C (Polynomial.C 2) * R * derivative (Polynomial ℚ) R := by ring
    rw [hRmul, hd]
    simp only [Dpoly, map_add, map_sub, hd1, ps_deriv_mul,
      derivative_C, derivative_X, ps_deriv_pow,
      mul_one, mul_zero, add_zero, zero_sub, Nat.reduceSub, pow_one, h2,
      map_mul C, map_add C, map_one]
    ring
  have hRR' : R * derivative (Polynomial ℚ) R =
      -(C (1 + Polynomial.X) - C ((1 - Polynomial.X) ^ 2) * X) := by
    have h := congrArg (fun z => C (Polynomial.C (1 / 2 : ℚ)) * z) hR_deriv
    linear_combination h - (R * derivative (Polynomial ℚ) R) * h2half -
      (C (1 + Polynomial.X) - C ((1 - Polynomial.X) ^ 2) * X) * h2half
  have h2Q' : C (Polynomial.C (2 : ℚ)) * derivative (Polynomial ℚ) Q =
      -C (1 + Polynomial.X) + derivative (Polynomial ℚ) R := by
    have h := congrArg (derivative (Polynomial ℚ)) h2Q
    rw [ps_deriv_mul (C (Polynomial.C (2 : ℚ))) Q, derivative_C, mul_zero, add_zero,
        map_add, map_sub, hd1, zero_sub,
        ps_deriv_mul (C (1 + Polynomial.X)) X, derivative_C,
        derivative_X, mul_one, mul_zero, add_zero] at h
    exact h
  have hQ_ode_mul : C (Polynomial.C (2 : ℚ)) * R * (X * derivative (Polynomial ℚ) Q) =
      C (Polynomial.C (2 : ℚ)) * R * (-Q * (Pseries - 1)) := by
    have hLHS : C (Polynomial.C (2 : ℚ)) * R * (X * derivative (Polynomial ℚ) Q) =
        X * (R * (-C (1 + Polynomial.X) + derivative (Polynomial ℚ) R)) := by
      rw [← h2Q']; ring
    have hRHS : C (Polynomial.C (2 : ℚ)) * R * (-Q * (Pseries - 1)) =
        -(1 - C (1 + Polynomial.X) * X + R) * (1 - R) := by
      calc C (Polynomial.C (2 : ℚ)) * R * (-Q * (Pseries - 1))
        _ = -(C (Polynomial.C (2 : ℚ)) * Q) * (R * Pseries - R) := by ring
        _ = -(1 - C (1 + Polynomial.X) * X + R) * (1 - R) := by rw [h2Q, hRP]
    rw [hLHS, hRHS, mul_add, hRR']
    have hD_exp : Dpoly = 1 - C (Polynomial.C 2) * C (1 + Polynomial.X) * X +
        C ((1 - Polynomial.X) ^ 2) * X ^ 2 := by
      simp only [Dpoly, map_mul]
    have h2eq : C (Polynomial.C (2 : ℚ)) = 2 := by
      rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, map_natCast, map_natCast]; norm_num
    rw [h2eq] at hD_exp
    have hR2' : R ^ 2 = 1 - 2 * C (1 + Polynomial.X) * X +
        C ((1 - Polynomial.X) ^ 2) * X ^ 2 := hR2.trans hD_exp
    linear_combination -hR2'
  have hQ_ode : X * derivative (Polynomial ℚ) Q = -Q * (Pseries - 1) := by
    have h := congrArg (fun z => C (Polynomial.C (1 / 2 : ℚ)) * Pseries * z) hQ_ode_mul
    have hinv : C (Polynomial.C (1 / 2 : ℚ)) * Pseries * (C (Polynomial.C (2 : ℚ)) * R) = 1 := by
      calc C (Polynomial.C (1 / 2 : ℚ)) * Pseries * (C (Polynomial.C (2 : ℚ)) * R)
        _ = (C (Polynomial.C (2 : ℚ)) * C (Polynomial.C (1 / 2 : ℚ))) * (R * Pseries) := by ring
        _ = 1 := by rw [h2half, hRP, mul_one]
    linear_combination h - (X * derivative (Polynomial ℚ) Q) * hinv +
      (-Q * (Pseries - 1)) * hinv
  have hQE : Q * Epoly = 1 := by
    have hd : X * derivative (Polynomial ℚ) (Q * Epoly - 1) = 0 := by
      rw [map_sub, hd1, sub_zero, ps_deriv_mul, mul_add]
      calc X * (Q * derivative (Polynomial ℚ) Epoly) +
            X * (Epoly * derivative (Polynomial ℚ) Q)
        _ = Q * (X * derivative (Polynomial ℚ) Epoly) +
            Epoly * (X * derivative (Polynomial ℚ) Q) := by ring
        _ = Q * (Epoly * (Pseries - 1)) + Epoly * (-Q * (Pseries - 1)) := by rw [hQ_ode, Epoly_ode]
        _ = 0 := by ring
    have hd0 : derivative (Polynomial ℚ) (Q * Epoly - 1) = 0 := by
      apply ext; intro n
      have h := congrArg (coeff (n + 1)) hd
      rw [coeff_succ_X_mul, map_zero] at h
      exact h
    have h0 : coeff 0 (Q * Epoly - 1) = 0 := by
      rw [map_sub, coeff_zero_eq_constantCoeff, map_mul, map_one]
      have hD0 : constantCoeff Dpoly = 1 := by
        simp [Dpoly, map_add, map_sub, map_mul, map_pow, constantCoeff_X]
      have hP0 : constantCoeff Pseries = 1 := by
        rw [← coeff_zero_eq_constantCoeff]; simp [Pseries, legPoly]
      have hQ0 : constantCoeff Q = 1 := by
        simp only [Q, R, map_mul, map_add, map_sub, map_one, constantCoeff_C,
          constantCoeff_X, hD0, hP0, mul_zero, sub_zero, mul_one]
        have : (1 : Polynomial ℚ) + 1 = Polynomial.C 2 := by rw [map_ofNat]; ring
        rw [this, ← map_mul]; norm_num
      have hE0 : constantCoeff Epoly = 1 := by
        rw [← coeff_zero_eq_constantCoeff, coeff_Epoly_eq_Etrunc 0 0 (le_refl 0)]
        simp [Etrunc]
      rw [hQ0, hE0]; ring
    exact sub_eq_zero.mp (eq_of_derivative_eq_zero _ h0 hd0)
  -- Finally deduce the quadratic `C T * Y^2 * Epoly^2 - (1 - C (1 + T) * Y) * Epoly + 1 = 0`!
  have hdiff_sq : (1 - C (1 + Polynomial.X) * X) ^ 2 - R ^ 2 =
      C (Polynomial.C (4 : ℚ)) * C Polynomial.X * X ^ 2 := by
    rw [hR2, Dpoly]
    have h2 : C (Polynomial.C (2 : ℚ) * (1 + Polynomial.X)) =
        C (Polynomial.C (2 : ℚ)) * C (1 + Polynomial.X) := map_mul _ _ _
    have h4 : C (Polynomial.C (4 : ℚ)) * C Polynomial.X =
        C ((1 + Polynomial.X) ^ 2 - (1 - Polynomial.X) ^ 2) := by
      rw [← map_mul]; congr 1
      have : Polynomial.C (4 : ℚ) = 4 := by rw [map_ofNat]
      rw [this]; ring
    have h2eq : C (Polynomial.C (2 : ℚ)) = 2 := by
      rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, map_natCast, map_natCast]; norm_num
    rw [h2, h2eq, h4, map_sub, map_pow, map_pow]
    ring
  have h2eq : C (Polynomial.C (2 : ℚ)) = 2 := by
    rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, map_natCast, map_natCast]; norm_num
  have h4eq : C (Polynomial.C (4 : ℚ)) = 4 := by
    rw [show (4 : ℚ) = ((4 : ℕ) : ℚ) by norm_num, map_natCast, map_natCast]; norm_num
  rw [h2eq] at h2Q
  rw [h4eq] at hdiff_sq
  have hQE2 : (1 - C (1 + Polynomial.X) * X + R) * Epoly = 2 := by
    linear_combination -Epoly * h2Q + 2 * hQE
  have h4quad : 4 * (C Polynomial.X * X ^ 2 * Epoly ^ 2 -
      (1 - C (1 + Polynomial.X) * X) * Epoly + 1) = 0 := by
    linear_combination -Epoly ^ 2 * hdiff_sq +
      ((1 - C (1 + Polynomial.X) * X - R) * Epoly - 2) * hQE2
  have h4ne : (4 : PowerSeries (Polynomial ℚ)) ≠ 0 := by
    intro h
    have h0 := congrArg (coeff 0) h
    rw [coeff_zero_eq_constantCoeff, map_ofNat, map_zero] at h0
    exact absurd h0 (by norm_num)
  exact (mul_eq_zero.mp h4quad).resolve_left h4ne

private lemma evalSub_Epoly_eq_balaExp : evalSub Epoly = balaExp := by
  have hL0 : coeff 0 balaLog = 0 := by
    rw [← evalSub_Lpoly, coeff_evalSub]
    simp [Lpoly]
  have hL_pow_lt : ∀ k m, m < k → coeff m (balaLog ^ k) = 0 := by
    intro k; induction k with
    | zero => intro m hm; omega
    | succ k ih =>
        intro m hm
        rw [pow_succ, PowerSeries.coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a (balaLog ^ k) * coeff b balaLog)]
        refine sum_eq_zero fun a ha => ?_
        have ham : a ≤ m := Nat.lt_succ_iff.mp (mem_range.mp ha)
        by_cases hlt : a < k
        · rw [ih a hlt, zero_mul]
        · rw [show m - a = 0 by omega, hL0, mul_zero]
  have hE_ode : X * derivative ℚ balaExp =
      balaExp * (X * derivative ℚ balaLog) := by
    apply ext; intro n
    cases n with
    | zero =>
        rw [coeff_zero_X_mul, coeff_zero_eq_constantCoeff, map_mul,
            ← coeff_zero_eq_constantCoeff, coeff_zero_X_mul, mul_zero]
    | succ n =>
        rw [coeff_succ_X_mul, coeff_derivative, PowerSeries.coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun a b => coeff a balaExp * coeff b (X * derivative ℚ balaLog))]
        rw [Finset.sum_range_succ, Nat.sub_self, coeff_zero_X_mul, mul_zero, add_zero]
        simp only [balaExp, coeff_mk, expCoeffs]
        have hpos : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        rw [show ((n : ℚ) + 1) = ((n + 1 : ℕ) : ℚ) by push_cast; ring, div_mul_cancel₀ _ hpos,
            Fin.sum_univ_eq_sum_range (fun k =>
          ((k + 1 : ℕ) : ℚ) * coeff (k + 1) balaLog * expCoeffs balaLog (n - k))]
        refine sum_nbij (fun k => n - k) ?_ ?_ ?_ ?_
        · intro k hk; simp only [mem_range] at hk ⊢; omega
        · intro a ha b hb hab
          simp only [mem_coe, mem_range] at ha hb
          dsimp only at hab; omega
        · intro j hj
          simp only [mem_coe, mem_range] at hj
          exact ⟨n - j, mem_coe.mpr (mem_range.mpr (by omega)), by dsimp only; omega⟩
        · intro k hk
          simp only [mem_range] at hk
          rw [show n + 1 - (n - k) = k + 1 by omega, coeff_succ_X_mul,
              coeff_derivative]
          push_cast; ring
  -- Show `evalSub (Etrunc m)` agrees with `balaExp` through degree `m`, AND with `evalSub Epoly` at degree `m`!
  apply ext; intro m
  have h1 : coeff m (evalSub Epoly) = coeff m (evalSub (Etrunc m)) := by
    rw [coeff_evalSub, coeff_evalSub]
    refine sum_congr rfl fun n hn => ?_
    have hnm : n ≤ m := by have := mem_range.mp hn; omega
    rw [coeff_Epoly_eq_Etrunc m n hnm]
  rw [h1]
  have heval_trunc : evalSub (Etrunc m) =
      ∑ k ∈ range (m + 1), C ((1 : ℚ) / (factorial k : ℚ)) * balaLog ^ k := by
    simp only [Etrunc, evalSub_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [evalSub_mul, evalSub_C, evalSub_pow, evalSub_Lpoly]
    simp only [evalPoly, aeval_C]
    rfl
  set T := ∑ k ∈ range (m + 1), C ((1 : ℚ) / (factorial k : ℚ)) * balaLog ^ k
  have hT_ode : ∀ r ≤ m,
      coeff r (X * derivative ℚ T) =
      coeff r (T * (X * derivative ℚ balaLog)) := by
    have hdT : X * derivative ℚ T =
        (T - C ((1 : ℚ) / (factorial m : ℚ)) * balaLog ^ m) *
          (X * derivative ℚ balaLog) := by
      have hderiv : derivative ℚ T =
          (∑ k ∈ range m, C ((1 : ℚ) / (factorial k : ℚ)) * balaLog ^ k) *
            derivative ℚ balaLog := by
        simp only [T, map_sum]
        rw [sum_range_succ']
        simp only [pow_zero, Nat.factorial_zero, cast_one, div_one, map_one, one_mul,
          Derivation.map_one_eq_zero, add_zero, sum_mul]
        refine sum_congr rfl fun k _ => ?_
        rw [Derivation.leibniz, derivative_C, smul_eq_mul, smul_eq_mul,
            mul_zero, add_zero, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel]
        have hc : C ((1 : ℚ) / (factorial (k + 1) : ℚ)) * ((k + 1 : ℕ) : PowerSeries ℚ) =
            C ((1 : ℚ) / (factorial k : ℚ)) := by
          rw [show ((k + 1 : ℕ) : PowerSeries ℚ) = C ((k + 1 : ℕ) : ℚ) by rw [map_natCast],
              ← map_mul]
          congr 1; rw [factorial_succ, cast_mul]
          have hpos : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
          field_simp [hpos]
        calc C ((1 : ℚ) / (factorial (k + 1) : ℚ)) *
              (((k + 1 : ℕ) : PowerSeries ℚ) * (balaLog ^ k * derivative ℚ balaLog))
          _ = (C ((1 : ℚ) / (factorial (k + 1) : ℚ)) * ((k + 1 : ℕ) : PowerSeries ℚ)) *
                (balaLog ^ k * derivative ℚ balaLog) := by ring
          _ = C ((1 : ℚ) / (factorial k : ℚ)) * balaLog ^ k *
                derivative ℚ balaLog := by rw [hc]; ring
      have hsplit : ∑ k ∈ range m, C ((1 : ℚ) / (factorial k : ℚ)) * balaLog ^ k =
          T - C ((1 : ℚ) / (factorial m : ℚ)) * balaLog ^ m := by
        dsimp only [T]; rw [Finset.sum_range_succ]; ring
      rw [hderiv, hsplit]; ring
    intro r hr
    rw [hdT, sub_mul, map_sub]
    have htail : coeff r
        ((C ((1 : ℚ) / (factorial m : ℚ)) * balaLog ^ m) *
          (X * derivative ℚ balaLog)) = 0 := by
      rw [mul_assoc, coeff_C_mul, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun a b => coeff a (balaLog ^ m) * coeff b (X * derivative ℚ balaLog))]
      have hsum : ∑ a ∈ range (r + 1),
          coeff a (balaLog ^ m) * coeff (r - a) (X * derivative ℚ balaLog) = 0 := by
        refine sum_eq_zero fun a ha => ?_
        have har : a ≤ r := Nat.lt_succ_iff.mp (mem_range.mp ha)
        by_cases hlt : a < m
        · rw [hL_pow_lt m a hlt, zero_mul]
        · rw [show r - a = 0 by omega, coeff_zero_X_mul, mul_zero]
      rw [hsum, mul_zero]
    rw [htail, sub_zero]
  have hT_eq : ∀ r ≤ m, coeff r T = coeff r balaExp := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro hr
      cases r with
      | zero =>
          simp only [T, map_sum, coeff_C_mul]
          rw [sum_range_succ']
          have hrest : ∑ k ∈ range m, ((1 : ℚ) / (factorial (k + 1) : ℚ)) *
              coeff 0 (balaLog ^ (k + 1)) = 0 := by
            refine sum_eq_zero fun k _ => by rw [hL_pow_lt (k + 1) 0 (by omega), mul_zero]
          rw [hrest, zero_add]
          simp [balaExp, expCoeffs]
      | succ r =>
          have h1 := hT_ode (r + 1) hr
          have h2 := congrArg (coeff (r + 1)) hE_ode
          rw [coeff_succ_X_mul, coeff_derivative] at h1 h2
          have hmul_eq : coeff (r + 1) (T * (X * derivative ℚ balaLog)) =
              coeff (r + 1) (balaExp * (X * derivative ℚ balaLog)) := by
            rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
                Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                  (fun a b => coeff a T * coeff b (X * derivative ℚ balaLog)),
                Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                  (fun a b => coeff a balaExp * coeff b (X * derivative ℚ balaLog))]
            refine sum_congr rfl fun a ha => ?_
            have har : a ≤ r + 1 := Nat.lt_succ_iff.mp (mem_range.mp ha)
            by_cases heq : a = r + 1
            · subst heq; rw [Nat.sub_self, coeff_zero_X_mul, mul_zero, mul_zero]
            · rw [ih a (by omega) (by omega)]
          have hpos : ((r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
          have hr1 : ((r : ℚ) + 1) = ((r + 1 : ℕ) : ℚ) := by push_cast; ring
          rw [hr1] at h1 h2
          have heq : coeff (r + 1) T * ((r + 1 : ℕ) : ℚ) =
              coeff (r + 1) balaExp * ((r + 1 : ℕ) : ℚ) := by
            rw [h1, h2, hmul_eq]
          exact mul_right_cancel₀ hpos heq
  rw [heval_trunc]
  exact hT_eq m (le_refl m)

theorem main_proof :
    ∀ A : PowerSeries ℚ,
      coeff 0 A = 1 →
      X * (1 + X) * A ^ 2 -
        (1 + C 2 * X - X ^ 3) * A +
        (1 + X - X ^ 2) = 0 →
      A = 1 + X ^ 3 * balaExp := by
  intro A hA0 hAeq
  -- First show `A₀ := 1 + X^3 * balaExp` satisfies the EXACT SAME quadratic equation!
  have hEquad : (1 + X) * X ^ 4 * balaExp ^ 2 -
      (1 - (C 2 + X) * X ^ 2) * balaExp + 1 = 0 := by
    have h := congrArg evalSub Epoly_quad
    rw [evalSub_add, evalSub_sub, evalSub_one, evalSub_mul, evalSub_mul, evalSub_mul,
        evalSub_sub, evalSub_one, evalSub_mul, evalSub_C, evalSub_C, evalSub_pow, evalSub_pow,
        evalSub_X, evalSub_Epoly_eq_balaExp] at h
    have h0 : evalSub 0 = 0 := by
      apply ext; intro m; simp [coeff_evalSub]
    rw [h0] at h
    have hT : evalPoly Polynomial.X = 1 + X := by simp [evalPoly]
    have h1T : evalPoly (1 + Polynomial.X) = C 2 + X := by
      simp only [evalPoly, map_add, map_one, aeval_X]
      have h2 : C (2 : ℚ) = 2 := by rw [map_ofNat]
      rw [h2]; ring
    rw [hT, h1T, ← pow_mul] at h
    exact h
  set A₀ : PowerSeries ℚ := 1 + X ^ 3 * balaExp
  have hA₀0 : coeff 0 A₀ = 1 := by
    simp only [A₀, map_add, PowerSeries.coeff_one, coeff_X_pow_mul',
      show ¬ 3 ≤ 0 by omega, ↓reduceIte, add_zero]
  have hA₀eq : X * (1 + X) * A₀ ^ 2 -
      (1 + C 2 * X - X ^ 3) * A₀ +
      (1 + X - X ^ 2) = 0 := by
    have h2 : C (2 : ℚ) = 2 := by rw [map_ofNat]
    simp only [A₀, h2] at hEquad ⊢
    linear_combination X ^ 3 * hEquad
  -- Uniqueness of formal power series solution with `coeff 0 = 1`:
  -- `(A - A₀) * (1 + 2X - X^3 - X(1+X)(A + A₀)) = 0`!
  have hfactor : (A - A₀) * (1 + C 2 * X - X ^ 3 -
      X * (1 + X) * (A + A₀)) = 0 := by
    linear_combination hA₀eq - hAeq
  set U : PowerSeries ℚ := 1 + C 2 * X - X ^ 3 -
      X * (1 + X) * (A + A₀)
  have hU0 : coeff 0 U = 1 := by
    simp only [U, map_sub, map_add, PowerSeries.coeff_one,
      coeff_C_mul, coeff_zero_X, mul_zero, add_zero,
      coeff_X_pow, show (0 : ℕ) ≠ 3 by omega, ↓reduceIte, sub_zero,
      mul_assoc, coeff_zero_X_mul]
  have hdiff0 : ∀ n : ℕ, coeff n (A - A₀) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have h := congrArg (coeff n) hfactor
      rw [map_zero, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a (A - A₀) * coeff b U),
          Finset.sum_range_succ, Nat.sub_self, hU0, mul_one] at h
      have hrest : ∑ a ∈ range n, coeff a (A - A₀) * coeff (n - a) U = 0 :=
        sum_eq_zero fun a ha => by rw [ih a (mem_range.mp ha), zero_mul]
      rw [hrest, zero_add] at h
      exact h
  apply ext; intro n
  exact sub_eq_zero.mp (by simpa using hdiff0 n)

end OMA.S_oeis_a167638

theorem OMA.solution : type_of% @OMA.S_oeis_a167638.main :=
  OMA.S_oeis_a167638.main_proof
