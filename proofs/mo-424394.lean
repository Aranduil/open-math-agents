import OMAStatements.S_mo_424394
import Mathlib

open PowerSeries OMA.S_mo_424394

noncomputable def D (k : ℕ) (g : PowerSeries R) : PowerSeries R :=
  mk fun n => MvPolynomial.pderiv k (coeff n g)

theorem coeff_D (k n : ℕ) (g : PowerSeries R) :
    coeff n (D k g) = MvPolynomial.pderiv k (coeff n g) := by
  simp [D, coeff_mk]

theorem D_sub (k : ℕ) (g h : PowerSeries R) : D k (g - h) = D k g - D k h := by
  ext n; simp [coeff_D]

theorem D_one (k : ℕ) : D k (1 : PowerSeries R) = 0 := by
  ext n
  rw [coeff_D, coeff_one]
  split_ifs <;> simp

theorem D_mul (k : ℕ) (g h : PowerSeries R) : D k (g * h) = D k g * h + g * D k h := by
  refine PowerSeries.ext (fun n => ?_)
  rw [coeff_D, coeff_mul, map_add, coeff_mul, coeff_mul, map_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [Derivation.leibniz, coeff_D, coeff_D, smul_eq_mul, smul_eq_mul]
  ring

theorem D_pow (k : ℕ) (g : PowerSeries R) (d : ℕ) :
    D k (g ^ (d + 1)) = ((d + 1 : ℕ) : PowerSeries R) * g ^ d * D k g := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, D_mul, ih]
    push_cast
    ring

theorem pow_coeff_zero (g : PowerSeries R) (hg : constantCoeff g = 0) (d n : ℕ) (hn : n < d)
    (u : PowerSeries R) : coeff n (g ^ d * u) = 0 := by
  obtain ⟨v, hv⟩ := (X_dvd_iff).2 hg
  rw [hv, mul_pow, mul_assoc, coeff_X_pow_mul']
  simp [show ¬ d ≤ n by omega]

theorem f_cc : constantCoeff f = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, f, coeff_mk]
  simp [mom]

theorem g_cc : constantCoeff (f - 1) = 0 := by
  simp [f_cc]

theorem Df_eq (k : ℕ) (hk : 1 ≤ k) :
    D k f = C (MvPolynomial.C (1 / (k.factorial : ℚ))) * X ^ k := by
  ext n
  rw [coeff_D, f, coeff_mk, coeff_C_mul, coeff_X_pow]
  rw [Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, smul_eq_mul]
  by_cases hn : n = 0
  · subst hn
    have hk0 : (0 : ℕ) ≠ k := by omega
    simp [mom, hk0]
  · simp only [mom, hn, if_false, MvPolynomial.pderiv_X]
    by_cases hnk : n = k
    · subst hnk; simp
    · simp [hnk]

theorem inv_coeff (m N : ℕ) (hN : m < N) :
    coeff m (invOfUnit f 1) = ∑ e ∈ Finset.range N, (-1) ^ e * coeff m ((f - 1) ^ e) := by
  have hinv : f * invOfUnit f 1 = 1 := mul_invOfUnit f 1 (by rw [Units.val_one]; exact f_cc)
  have key : invOfUnit f 1 =
      (∑ i ∈ Finset.range N, (-(f - 1)) ^ i) + (-(f - 1)) ^ N * invOfUnit f 1 := by
    linear_combination (-invOfUnit f 1) * geom_sum_mul_neg (-(f - 1)) N +
      (∑ i ∈ Finset.range N, (-(f - 1)) ^ i) * hinv
  rw [key, map_add, map_sum, pow_coeff_zero (-(f - 1)) (by rw [map_neg, g_cc, neg_zero]) N m hN _,
    add_zero]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [neg_pow, show ((-1 : PowerSeries R) ^ e) = C ((-1 : R) ^ e) by simp, coeff_C_mul]

theorem cum_eq (n : ℕ) :
    coeff n (logOf f) = ∑ d ∈ Finset.range (n + 1),
      coeff d (log R) * coeff n ((f - 1) ^ d) := by
  rw [logOf_eq, coeff_subst' (HasSubst.of_constantCoeff_zero' g_cc)]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (n + 1))]
  · rfl
  · intro d hd
    simp only [Function.mem_support] at hd
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hdn
    apply hd
    have := pow_coeff_zero _ g_cc d n (by omega) 1
    rw [mul_one] at this
    rw [this, smul_zero]

theorem OMA.solution : type_of% @OMA.S_mo_424394.main := by
  intro n k hk
  have hDg : D k (f - 1) =
      C (MvPolynomial.C (1 / (k.factorial : ℚ))) * X ^ k := by
    rw [D_sub, D_one, sub_zero, Df_eq k hk]
  have hlogc : ∀ d, MvPolynomial.pderiv k (coeff d (log R)) = 0 := by
    intro d; rw [coeff_log]; split_ifs <;> simp
  have hterm : ∀ e : ℕ, MvPolynomial.pderiv k (coeff (e + 1) (log R) *
      coeff n ((f - 1) ^ (e + 1))) =
      (-1) ^ e * (MvPolynomial.C (1 / (k.factorial : ℚ)) *
        (if k ≤ n then coeff (n - k) ((f - 1) ^ e) else 0)) := by
    intro e
    rw [Derivation.leibniz, hlogc, smul_zero, add_zero, smul_eq_mul, ← coeff_D, D_pow, hDg]
    rw [show ((e + 1 : ℕ) : PowerSeries R) * (f - 1) ^ e *
        (C (MvPolynomial.C (1 / (k.factorial : ℚ))) * X ^ k)
        = C (((e + 1 : ℕ) : R) * MvPolynomial.C (1 / (k.factorial : ℚ))) *
          ((f - 1) ^ e * X ^ k) by simp; ring]
    rw [coeff_C_mul, coeff_mul_X_pow', coeff_log, if_neg (by omega)]
    have hc : algebraMap ℚ R ((-1 : ℚ) ^ (e + 1 + 1) / ((e + 1 : ℕ) : ℚ)) * ((e + 1 : ℕ) : R)
        = (-1) ^ e := by
      rw [← map_natCast (algebraMap ℚ R), ← map_mul]
      rw [show ((-1 : ℚ) ^ (e + 1 + 1) / ((e + 1 : ℕ) : ℚ)) * ((e + 1 : ℕ) : ℚ) = (-1) ^ e by
        field_simp; ring]
      simp
    calc _ = (algebraMap ℚ R ((-1 : ℚ) ^ (e + 1 + 1) / ((e + 1 : ℕ) : ℚ)) * ((e + 1 : ℕ) : R)) *
          (MvPolynomial.C (1 / (k.factorial : ℚ)) *
            (if k ≤ n then coeff (n - k) ((f - 1) ^ e) else 0)) := by
          push_cast; ring
      _ = _ := by rw [hc]
  have hcum : MvPolynomial.pderiv k (cum n) = (n.factorial : R) *
      ∑ e ∈ Finset.range n, (-1) ^ e * (MvPolynomial.C (1 / (k.factorial : ℚ)) *
        (if k ≤ n then coeff (n - k) ((f - 1) ^ e) else 0)) := by
    rw [cum, Derivation.leibniz, Derivation.map_natCast, smul_zero, add_zero,
      smul_eq_mul, cum_eq, map_sum, Finset.sum_range_succ']
    simp only [hterm]
    rw [show coeff 0 (log R) = 0 by simp, zero_mul, map_zero, add_zero]
  rw [hcum, p]
  by_cases hkn : k ≤ n
  · rw [inv_coeff (n - k) n (by omega)]
    simp only [if_pos hkn]
    have hq : ((n.factorial : ℚ) * (1 / (k.factorial : ℚ))) =
        (n.choose k : ℚ) * ((n - k).factorial : ℚ) := by
      rw [← Nat.choose_mul_factorial_mul_factorial hkn]
      push_cast
      field_simp
    have hfac : (n.factorial : R) * MvPolynomial.C (1 / (k.factorial : ℚ)) =
        (n.choose k : R) * ((n - k).factorial : R) := by
      have := congrArg (MvPolynomial.C (σ := ℕ)) hq
      simpa [map_mul, map_natCast] using this
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    linear_combination ((-1) ^ e * coeff (n - k) ((f - 1) ^ e)) * hfac
  · simp [hkn, Nat.choose_eq_zero_of_lt (by omega : n < k)]
