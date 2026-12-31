/-
Reduction of `WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R3.H2.R2.H2.R1.H2`:
Modularity of non-zero `(A, B)` rational Weierstrass curves `y^2 = x^3 + A x + B`.

Mathematical architecture:
1. Unconditional isomorphism invariance of `WeierstrassCurve.LFunction` over `ℚ` across all
   finite places (including `p = 2, 3`, and good, split multiplicative, non-split multiplicative,
   and additive reduction), proved via:
   - Universal DVR integrality of unit-scaling Weierstrass variable changes (Silverman VII.1.3(b));
   - Point-count invariance under variable change on the residue field (good reduction);
   - Exact polynomial composition identity for the nodal tangent quadratic (split multiplicative
     reduction).
2. Unconditional well-founded `(4, 6)`-minimal scaling descent reducing arbitrary `(A, B)` to
   models with `∀ p, p.Prime → ¬ ((p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B)` and identical `LFunction`.
3. Complete 3-way partition into the three classical pillars of the Modularity Theorem:
   - `H1`: Remaining 11 rational CM `j`-invariants (all class-number-1 imaginary quadratic orders
     with `A ≠ 0 ∧ B ≠ 0`, i.e., `D ∈ {-7, -8, -11, -12, -16, -19, -27, -28, -43, -67, -163}` —
     Deuring 1953 / Hecke 1926);
   - `H2`: Semistable non-CM elliptic curves over `ℚ` (Wiles 1995 / Taylor-Wiles 1995);
   - `H3`: Non-semistable non-CM elliptic curves over `ℚ` (Breuil-Conrad-Diamond-Taylor 2001).

Author: Xavier Butler (with AI research assistance).
-/

import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H2_R2_H2_R1

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H2_R2_H2_R1_H2_R1

open Polynomial

private lemma dvr_val_nat_le_one {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] (n : ℕ) :
    (IsDiscreteValuationRing.maximalIdeal R).valuation K (n : K) ≤ 1 := by
  have h : (algebraMap R K) (n : R) = (n : K) := map_natCast (algebraMap R K) n
  rw [← h]
  exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _

private lemma dvr_val_eq_one_of_pow_eq_one {a : WithZero (Multiplicative ℤ)} {n : ℕ}
    (hn : 0 < n) (ha : a ^ n = 1) : a = 1 := by
  rcases lt_trichotomy a 1 with hlt | heq | hgt
  · exfalso
    have hpow : a ^ n < 1 := by
      calc a ^ n < 1 ^ n := pow_lt_pow_left₀ hlt zero_le hn.ne'
        _ = 1 := one_pow n
    exact hpow.ne ha
  · exact heq
  · exfalso
    have hpow : 1 < a ^ n := by
      calc (1 : WithZero (Multiplicative ℤ)) = 1 ^ n := (one_pow n).symm
        _ < a ^ n := pow_lt_pow_left₀ hgt zero_le hn.ne'
    exact hpow.ne' ha

private lemma variableChange_integral_of_val_u_eq_one
    {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (W₀ : WeierstrassCurve K) (D : WeierstrassCurve.VariableChange K)
    [W₀.IsIntegral R] [(D • W₀).IsIntegral R]
    (hDu : (IsDiscreteValuationRing.maximalIdeal R).valuation K (D.u : K) = 1) :
    (IsDiscreteValuationRing.maximalIdeal R).valuation K D.r ≤ 1 ∧
    (IsDiscreteValuationRing.maximalIdeal R).valuation K D.s ≤ 1 ∧
    (IsDiscreteValuationRing.maximalIdeal R).valuation K D.t ≤ 1 := by
  set v := (IsDiscreteValuationRing.maximalIdeal R).valuation K
  have h0_1 : v W₀.a₁ ≤ 1 := by
    rw [← WeierstrassCurve.integralModel_a₁_eq R W₀]
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
  have h0_2 : v W₀.a₂ ≤ 1 := by
    rw [← WeierstrassCurve.integralModel_a₂_eq R W₀]
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
  have h0_3 : v W₀.a₃ ≤ 1 := by
    rw [← WeierstrassCurve.integralModel_a₃_eq R W₀]
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
  have h0_4 : v W₀.a₄ ≤ 1 := by
    rw [← WeierstrassCurve.integralModel_a₄_eq R W₀]
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
  have h0_6 : v W₀.a₆ ≤ 1 := by
    rw [← WeierstrassCurve.integralModel_a₆_eq R W₀]
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
  have hDu_inv : v ((D.u⁻¹ : Kˣ) : K) = 1 := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hDu, inv_one]
  have hd_1 : v (W₀.a₁ + 2 * D.s) ≤ 1 := by
    have h : v (D • W₀).a₁ ≤ 1 := by
      rw [← WeierstrassCurve.integralModel_a₁_eq R (D • W₀)]
      exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
    rw [WeierstrassCurve.variableChange_a₁, map_mul, hDu_inv, one_mul] at h
    exact h
  have hd_2 : v (W₀.a₂ - D.s * W₀.a₁ + 3 * D.r - D.s ^ 2) ≤ 1 := by
    have h : v (D • W₀).a₂ ≤ 1 := by
      rw [← WeierstrassCurve.integralModel_a₂_eq R (D • W₀)]
      exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
    rw [WeierstrassCurve.variableChange_a₂, map_mul, map_pow, hDu_inv, one_pow, one_mul] at h
    exact h
  have hd_3 : v (W₀.a₃ + D.r * W₀.a₁ + 2 * D.t) ≤ 1 := by
    have h : v (D • W₀).a₃ ≤ 1 := by
      rw [← WeierstrassCurve.integralModel_a₃_eq R (D • W₀)]
      exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
    rw [WeierstrassCurve.variableChange_a₃, map_mul, map_pow, hDu_inv, one_pow, one_mul] at h
    exact h
  have hd_4 : v (W₀.a₄ - D.s * W₀.a₃ + 2 * D.r * W₀.a₂ - (D.t + D.r * D.s) * W₀.a₁ +
      3 * D.r ^ 2 - 2 * D.s * D.t) ≤ 1 := by
    have h : v (D • W₀).a₄ ≤ 1 := by
      rw [← WeierstrassCurve.integralModel_a₄_eq R (D • W₀)]
      exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
    rw [WeierstrassCurve.variableChange_a₄, map_mul, map_pow, hDu_inv, one_pow, one_mul] at h
    exact h
  have hd_6 : v (W₀.a₆ + D.r * W₀.a₄ + D.r ^ 2 * W₀.a₂ + D.r ^ 3 - D.t * W₀.a₃ - D.t ^ 2 -
      D.r * D.t * W₀.a₁) ≤ 1 := by
    have h : v (D • W₀).a₆ ≤ 1 := by
      rw [← WeierstrassCurve.integralModel_a₆_eq R (D • W₀)]
      exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
    rw [WeierstrassCurve.variableChange_a₆, map_mul, map_pow, hDu_inv, one_pow, one_mul] at h
    exact h
  have hv2_le : v (2 : K) ≤ 1 := by simpa using dvr_val_nat_le_one (R := R) (K := K) 2
  rcases eq_or_lt_of_le hv2_le with hv2 | hv2
  · have hvs : v D.s ≤ 1 := by
      have h2s : v (2 * D.s) ≤ 1 := by
        have heq : 2 * D.s = (W₀.a₁ + 2 * D.s) + (-W₀.a₁) := by ring
        rw [heq]
        exact (Valuation.map_add _ _ _).trans (max_le hd_1 (by rw [Valuation.map_neg]; exact h0_1))
      rwa [map_mul, hv2, one_mul] at h2s
    have hvt_le : v D.t ≤ max 1 (v D.r) := by
      have h2t : v (2 * D.t) ≤ max 1 (v D.r) := by
        have heq : 2 * D.t = (W₀.a₃ + D.r * W₀.a₁ + 2 * D.t) + (-W₀.a₃ + -(D.r * W₀.a₁)) := by ring
        rw [heq]
        refine (Valuation.map_add _ _ _).trans (max_le (hd_3.trans (le_max_left _ _)) ?_)
        refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
        · rw [Valuation.map_neg]; exact h0_3.trans (le_max_left _ _)
        · rw [Valuation.map_neg, map_mul]
          exact (mul_le_mul' le_rfl h0_1).trans (by rw [mul_one]; exact le_max_right _ _)
      rwa [map_mul, hv2, one_mul] at h2t
    have hvr : v D.r ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have hvt_r : v D.t ≤ v D.r := by rwa [max_eq_right hgt.le] at hvt_le
      set ρ := v D.r
      have hρ1 : 1 < ρ := hgt
      have hρ2 : ρ < ρ ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_right (lt_trans zero_lt_one hρ1) hρ1
      have hρ3 : ρ ^ 2 < ρ ^ 3 := by
        conv_rhs => rw [pow_succ]
        exact lt_mul_of_one_lt_right (lt_trans zero_lt_one (lt_trans hρ1 hρ2)) hρ1
      have hrest : v (W₀.a₆ + D.r * W₀.a₄ + D.r ^ 2 * W₀.a₂ - D.t * W₀.a₃ - D.t ^ 2 -
          D.r * D.t * W₀.a₁) < ρ ^ 3 := by
        have h1 : v W₀.a₆ < ρ ^ 3 := lt_of_le_of_lt h0_6 (lt_trans hρ1 (lt_trans hρ2 hρ3))
        have h2 : v (D.r * W₀.a₄) < ρ ^ 3 := by
          rw [map_mul]
          exact lt_of_le_of_lt ((mul_le_mul' le_rfl h0_4).trans (by rw [mul_one])) (lt_trans hρ2 hρ3)
        have h3 : v (D.r ^ 2 * W₀.a₂) < ρ ^ 3 := by
          rw [map_mul, map_pow]
          exact lt_of_le_of_lt ((mul_le_mul' le_rfl h0_2).trans (by rw [mul_one])) hρ3
        have h4 : v (D.t * W₀.a₃) < ρ ^ 3 := by
          rw [map_mul]
          exact lt_of_le_of_lt ((mul_le_mul' hvt_r h0_3).trans (by rw [mul_one])) (lt_trans hρ2 hρ3)
        have h5 : v (D.t ^ 2) < ρ ^ 3 := by
          rw [map_pow]; exact lt_of_le_of_lt (pow_le_pow_left' hvt_r 2) hρ3
        have h6 : v (D.r * D.t * W₀.a₁) < ρ ^ 3 := by
          rw [map_mul, map_mul]
          have hrt : ρ * v D.t ≤ ρ ^ 2 := by rw [sq]; exact mul_le_mul' le_rfl hvt_r
          exact lt_of_le_of_lt ((mul_le_mul' hrt h0_1).trans (by rw [mul_one])) hρ3
        refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ h6)
        refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ h5)
        refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ h4)
        refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ h3)
        exact (Valuation.map_add _ _ _).trans_lt (max_lt h1 h2)
      have htot : v (W₀.a₆ + D.r * W₀.a₄ + D.r ^ 2 * W₀.a₂ + D.r ^ 3 - D.t * W₀.a₃ - D.t ^ 2 -
          D.r * D.t * W₀.a₁) = ρ ^ 3 := by
        have heq : W₀.a₆ + D.r * W₀.a₄ + D.r ^ 2 * W₀.a₂ + D.r ^ 3 - D.t * W₀.a₃ - D.t ^ 2 -
            D.r * D.t * W₀.a₁ =
            (W₀.a₆ + D.r * W₀.a₄ + D.r ^ 2 * W₀.a₂ - D.t * W₀.a₃ - D.t ^ 2 -
              D.r * D.t * W₀.a₁) + D.r ^ 3 := by ring
        rw [heq, Valuation.map_add_eq_of_lt_right]
        · rw [map_pow]
        · rw [map_pow]; exact hrest
      rw [htot] at hd_6
      exact not_lt_of_ge hd_6 (lt_trans hρ1 (lt_trans hρ2 hρ3))
    exact ⟨hvr, hvs, hvt_le.trans (max_le le_rfl hvr)⟩
  · have hv3 : v (3 : K) = 1 := by
      have h3eq : (3 : K) = (2 : K) + (1 : K) := by norm_num
      rw [h3eq, Valuation.map_add_eq_of_lt_right, map_one]
      rwa [map_one]
    have hvs : v D.s ≤ 1 := by
      by_contra hgt
      push Not at hgt
      set σ := v D.s
      have hσ1 : 1 < σ := hgt
      have hσ_pos : 0 < σ := lt_trans zero_lt_one hσ1
      have hσ12 : σ < σ ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_right hσ_pos hσ1
      have hσ2 : 1 < σ ^ 2 := lt_trans hσ1 hσ12
      have hσ23 : σ ^ 2 < σ ^ 3 := by
        conv_rhs => rw [pow_succ]
        exact lt_mul_of_one_lt_right (lt_trans zero_lt_one hσ2) hσ1
      have hσ3 : 1 < σ ^ 3 := lt_trans hσ2 hσ23
      have hσ34 : σ ^ 3 < σ ^ 4 := by
        conv_rhs => rw [pow_succ]
        exact lt_mul_of_one_lt_right (lt_trans zero_lt_one hσ3) hσ1
      have hσ4 : 1 < σ ^ 4 := lt_trans hσ3 hσ34
      have hσ46 : σ ^ 4 < σ ^ 6 := by
        rw [show (6 : ℕ) = 4 + 2 by rfl, pow_add]
        exact lt_mul_of_one_lt_right (lt_trans zero_lt_one hσ4) hσ2
      have hσ36 : σ ^ 3 < σ ^ 6 := lt_trans hσ34 hσ46
      have hσ6 : 1 < σ ^ 6 := lt_trans hσ4 hσ46
      have hvr : v D.r = σ ^ 2 := by
        have h3r : v (3 * D.r) = σ ^ 2 := by
          have heq : 3 * D.r = ((W₀.a₂ - D.s * W₀.a₁ + 3 * D.r - D.s ^ 2) - W₀.a₂ +
              D.s * W₀.a₁) + D.s ^ 2 := by ring
          have hrest : v ((W₀.a₂ - D.s * W₀.a₁ + 3 * D.r - D.s ^ 2) - W₀.a₂ + D.s * W₀.a₁) <
              σ ^ 2 := by
            have hs1 : v (D.s * W₀.a₁) < σ ^ 2 := by
              rw [map_mul]
              exact lt_of_le_of_lt ((mul_le_mul' le_rfl h0_1).trans (by rw [mul_one])) hσ12
            refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ hs1)
            exact (Valuation.map_sub _ _ _).trans_lt
              (max_lt (lt_of_le_of_lt hd_2 hσ2) (lt_of_le_of_lt h0_2 hσ2))
          rw [heq, Valuation.map_add_eq_of_lt_right]
          · rw [map_pow]
          · rw [map_pow]; exact hrest
        rwa [map_mul, hv3, one_mul] at h3r
      have hvt : v D.t = σ ^ 3 := by
        set τ := v D.t
        rcases lt_trichotomy τ (σ ^ 3) with hlt | heq | hgt'
        · exfalso
          have hrest : v (W₀.a₆ + D.r * W₀.a₄ + D.r ^ 2 * W₀.a₂ - D.t * W₀.a₃ - D.t ^ 2 -
              D.r * D.t * W₀.a₁) < σ ^ 6 := by
            have h1 : v W₀.a₆ < σ ^ 6 := lt_of_le_of_lt h0_6 hσ6
            have h2 : v (D.r * W₀.a₄) < σ ^ 6 := by
              rw [map_mul, hvr]
              exact lt_of_le_of_lt ((mul_le_mul' le_rfl h0_4).trans (by rw [mul_one]))
                (lt_trans hσ23 hσ36)
            have h3 : v (D.r ^ 2 * W₀.a₂) < σ ^ 6 := by
              rw [map_mul, map_pow, hvr, ← pow_mul]
              exact lt_of_le_of_lt ((mul_le_mul' le_rfl h0_2).trans (by rw [mul_one])) hσ46
            have h4 : v (D.t * W₀.a₃) < σ ^ 6 := by
              rw [map_mul]
              exact lt_of_le_of_lt ((mul_le_mul' le_rfl h0_3).trans (by rw [mul_one]))
                (lt_trans hlt hσ36)
            have h5 : v (D.t ^ 2) < σ ^ 6 := by
              rw [map_pow, show σ ^ 6 = (σ ^ 3) ^ 2 by rw [← pow_mul]]
              exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
            have h6 : v (D.r * D.t * W₀.a₁) < σ ^ 6 := by
              rw [map_mul, map_mul, hvr]
              have hrt : σ ^ 2 * τ < σ ^ 6 := by
                calc σ ^ 2 * τ < σ ^ 2 * σ ^ 3 :=
                    mul_lt_mul_of_pos_left hlt (lt_trans zero_lt_one hσ2)
                  _ = σ ^ 5 := by rw [← pow_add]
                  _ < σ ^ 6 := by
                    conv_rhs => rw [pow_succ]
                    exact lt_mul_of_one_lt_right (by
                      rw [show (5 : ℕ) = 2 + 3 by rfl, pow_add]
                      exact mul_pos (lt_trans zero_lt_one hσ2) (lt_trans zero_lt_one hσ3)) hσ1
              exact lt_of_le_of_lt ((mul_le_mul' le_rfl h0_1).trans (by rw [mul_one])) hrt
            refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ h6)
            refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ h5)
            refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ h4)
            refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ h3)
            exact (Valuation.map_add _ _ _).trans_lt (max_lt h1 h2)
          have htot : v (W₀.a₆ + D.r * W₀.a₄ + D.r ^ 2 * W₀.a₂ + D.r ^ 3 - D.t * W₀.a₃ - D.t ^ 2 -
              D.r * D.t * W₀.a₁) = σ ^ 6 := by
            have he : W₀.a₆ + D.r * W₀.a₄ + D.r ^ 2 * W₀.a₂ + D.r ^ 3 - D.t * W₀.a₃ - D.t ^ 2 -
                D.r * D.t * W₀.a₁ =
                (W₀.a₆ + D.r * W₀.a₄ + D.r ^ 2 * W₀.a₂ - D.t * W₀.a₃ - D.t ^ 2 -
                  D.r * D.t * W₀.a₁) + D.r ^ 3 := by ring
            rw [he, Valuation.map_add_eq_of_lt_right]
            · rw [map_pow, hvr, ← pow_mul]
            · rw [map_pow, hvr, ← pow_mul]; exact hrest
          rw [htot] at hd_6
          exact not_lt_of_ge hd_6 hσ6
        · exact heq
        · exfalso
          have hτ1 : 1 < τ := lt_trans hσ3 hgt'
          have hτ_pos : 0 < τ := lt_trans zero_lt_one hτ1
          have hτ2 : τ < τ ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_right hτ_pos hτ1
          have h1τ2 : 1 < τ ^ 2 := lt_trans hτ1 hτ2
          have hσ6_lt : σ ^ 6 < τ ^ 2 := by
            rw [show σ ^ 6 = (σ ^ 3) ^ 2 by rw [← pow_mul]]
            exact pow_lt_pow_left₀ hgt' zero_le (by norm_num)
          have hrest : v (W₀.a₆ + D.r * W₀.a₄ + D.r ^ 2 * W₀.a₂ + D.r ^ 3 - D.t * W₀.a₃ -
              D.r * D.t * W₀.a₁) < τ ^ 2 := by
            have h1 : v W₀.a₆ < τ ^ 2 := lt_of_le_of_lt h0_6 h1τ2
            have h2 : v (D.r * W₀.a₄) < τ ^ 2 := by
              rw [map_mul, hvr]
              exact lt_of_le_of_lt ((mul_le_mul' le_rfl h0_4).trans (by rw [mul_one]))
                (lt_trans (lt_trans hσ23 hσ36) hσ6_lt)
            have h3 : v (D.r ^ 2 * W₀.a₂) < τ ^ 2 := by
              rw [map_mul, map_pow, hvr, ← pow_mul]
              exact lt_of_le_of_lt ((mul_le_mul' le_rfl h0_2).trans (by rw [mul_one]))
                (lt_trans hσ46 hσ6_lt)
            have h4 : v (D.r ^ 3) < τ ^ 2 := by rw [map_pow, hvr, ← pow_mul]; exact hσ6_lt
            have h5 : v (D.t * W₀.a₃) < τ ^ 2 := by
              rw [map_mul]
              exact lt_of_le_of_lt ((mul_le_mul' le_rfl h0_3).trans (by rw [mul_one])) hτ2
            have h6 : v (D.r * D.t * W₀.a₁) < τ ^ 2 := by
              rw [map_mul, map_mul, hvr]
              have hrt : σ ^ 2 * τ < τ ^ 2 := by
                conv_rhs => rw [sq]
                exact mul_lt_mul_of_pos_right (lt_trans hσ23 hgt') hτ_pos
              exact lt_of_le_of_lt ((mul_le_mul' le_rfl h0_1).trans (by rw [mul_one])) hrt
            refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ h6)
            refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ h5)
            refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ h4)
            refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ h3)
            exact (Valuation.map_add _ _ _).trans_lt (max_lt h1 h2)
          have htot : v (W₀.a₆ + D.r * W₀.a₄ + D.r ^ 2 * W₀.a₂ + D.r ^ 3 - D.t * W₀.a₃ - D.t ^ 2 -
              D.r * D.t * W₀.a₁) = τ ^ 2 := by
            have he : W₀.a₆ + D.r * W₀.a₄ + D.r ^ 2 * W₀.a₂ + D.r ^ 3 - D.t * W₀.a₃ - D.t ^ 2 -
                D.r * D.t * W₀.a₁ =
                (W₀.a₆ + D.r * W₀.a₄ + D.r ^ 2 * W₀.a₂ + D.r ^ 3 - D.t * W₀.a₃ -
                  D.r * D.t * W₀.a₁) + (-D.t ^ 2) := by ring
            rw [he, Valuation.map_add_eq_of_lt_right]
            · rw [Valuation.map_neg, map_pow]
            · rw [Valuation.map_neg, map_pow]; exact hrest
          rw [htot] at hd_6
          exact not_lt_of_ge hd_6 h1τ2
      have hrest4 : v (W₀.a₄ - D.s * W₀.a₃ + 2 * D.r * W₀.a₂ - (D.t + D.r * D.s) * W₀.a₁ -
          2 * D.s * D.t) < σ ^ 4 := by
        have h1 : v W₀.a₄ < σ ^ 4 := lt_of_le_of_lt h0_4 hσ4
        have h2 : v (D.s * W₀.a₃) < σ ^ 4 := by
          rw [map_mul]
          exact lt_of_le_of_lt ((mul_le_mul' le_rfl h0_3).trans (by rw [mul_one]))
            (lt_trans hσ12 (lt_trans hσ23 hσ34))
        have h3 : v (2 * D.r * W₀.a₂) < σ ^ 4 := by
          rw [map_mul, map_mul, hvr]
          have h2r : v (2 : K) * σ ^ 2 ≤ σ ^ 2 := by
            exact (mul_le_mul' hv2.le le_rfl).trans (by rw [one_mul])
          exact lt_of_le_of_lt ((mul_le_mul' h2r h0_2).trans (by rw [mul_one])) (lt_trans hσ23 hσ34)
        have h4 : v ((D.t + D.r * D.s) * W₀.a₁) < σ ^ 4 := by
          rw [map_mul]
          have htrs : v (D.t + D.r * D.s) ≤ σ ^ 3 := by
            refine (Valuation.map_add _ _ _).trans (max_le hvt.le ?_)
            rw [map_mul, hvr, ← pow_succ]
          exact lt_of_le_of_lt ((mul_le_mul' htrs h0_1).trans (by rw [mul_one])) hσ34
        have h5 : v (2 * D.s * D.t) < σ ^ 4 := by
          rw [map_mul, map_mul, hvt, mul_assoc, ← pow_succ']
          exact mul_lt_of_lt_one_left (lt_trans zero_lt_one hσ4) hv2
        refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ h5)
        refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ h4)
        refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ h3)
        exact (Valuation.map_sub _ _ _).trans_lt (max_lt h1 h2)
      have htot4 : v (W₀.a₄ - D.s * W₀.a₃ + 2 * D.r * W₀.a₂ - (D.t + D.r * D.s) * W₀.a₁ +
          3 * D.r ^ 2 - 2 * D.s * D.t) = σ ^ 4 := by
        have he : W₀.a₄ - D.s * W₀.a₃ + 2 * D.r * W₀.a₂ - (D.t + D.r * D.s) * W₀.a₁ +
            3 * D.r ^ 2 - 2 * D.s * D.t =
            (W₀.a₄ - D.s * W₀.a₃ + 2 * D.r * W₀.a₂ - (D.t + D.r * D.s) * W₀.a₁ -
              2 * D.s * D.t) + 3 * D.r ^ 2 := by ring
        rw [he, Valuation.map_add_eq_of_lt_right]
        · rw [map_mul, hv3, one_mul, map_pow, hvr, ← pow_mul]
        · rw [map_mul, hv3, one_mul, map_pow, hvr, ← pow_mul]; exact hrest4
      rw [htot4] at hd_4
      exact not_lt_of_ge hd_4 hσ4
    have hvr : v D.r ≤ 1 := by
      have h3r : v (3 * D.r) ≤ 1 := by
        have heq : 3 * D.r = ((W₀.a₂ - D.s * W₀.a₁ + 3 * D.r - D.s ^ 2) - W₀.a₂ +
            D.s * W₀.a₁) + D.s ^ 2 := by ring
        rw [heq]
        refine (Valuation.map_add _ _ _).trans
          (max_le ?_ (by rw [map_pow]; exact pow_le_one₀ zero_le hvs))
        refine (Valuation.map_add _ _ _).trans
          (max_le ((Valuation.map_sub _ _ _).trans (max_le hd_2 h0_2)) ?_)
        rw [map_mul]; exact (mul_le_mul' hvs h0_1).trans (by rw [one_mul])
      rwa [map_mul, hv3, one_mul] at h3r
    have hvt : v D.t ≤ 1 := by
      by_contra hgt
      push Not at hgt
      set τ := v D.t
      have hτ2 : τ < τ ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_right (lt_trans zero_lt_one hgt) hgt
      have h1τ2 : 1 < τ ^ 2 := lt_trans hgt hτ2
      have hrest : v (W₀.a₆ + D.r * W₀.a₄ + D.r ^ 2 * W₀.a₂ + D.r ^ 3 - D.t * W₀.a₃ -
          D.r * D.t * W₀.a₁) < τ ^ 2 := by
        have h1 : v W₀.a₆ < τ ^ 2 := lt_of_le_of_lt h0_6 h1τ2
        have h2 : v (D.r * W₀.a₄) < τ ^ 2 := by
          rw [map_mul]
          exact lt_of_le_of_lt ((mul_le_mul' hvr h0_4).trans (by rw [one_mul])) h1τ2
        have h3 : v (D.r ^ 2 * W₀.a₂) < τ ^ 2 := by
          rw [map_mul, map_pow]
          exact lt_of_le_of_lt
            ((mul_le_mul' (pow_le_one₀ zero_le hvr) h0_2).trans (by rw [one_mul])) h1τ2
        have h4 : v (D.r ^ 3) < τ ^ 2 := by
          rw [map_pow]; exact lt_of_le_of_lt (pow_le_one₀ zero_le hvr) h1τ2
        have h5 : v (D.t * W₀.a₃) < τ ^ 2 := by
          rw [map_mul]
          exact lt_of_le_of_lt ((mul_le_mul' le_rfl h0_3).trans (by rw [mul_one])) hτ2
        have h6 : v (D.r * D.t * W₀.a₁) < τ ^ 2 := by
          rw [map_mul, map_mul]
          have hrt : v D.r * τ ≤ τ := (mul_le_mul' hvr le_rfl).trans (by rw [one_mul])
          exact lt_of_le_of_lt ((mul_le_mul' hrt h0_1).trans (by rw [mul_one])) hτ2
        refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ h6)
        refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ h5)
        refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ h4)
        refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ h3)
        exact (Valuation.map_add _ _ _).trans_lt (max_lt h1 h2)
      have htot : v (W₀.a₆ + D.r * W₀.a₄ + D.r ^ 2 * W₀.a₂ + D.r ^ 3 - D.t * W₀.a₃ - D.t ^ 2 -
          D.r * D.t * W₀.a₁) = τ ^ 2 := by
        have he : W₀.a₆ + D.r * W₀.a₄ + D.r ^ 2 * W₀.a₂ + D.r ^ 3 - D.t * W₀.a₃ - D.t ^ 2 -
            D.r * D.t * W₀.a₁ =
            (W₀.a₆ + D.r * W₀.a₄ + D.r ^ 2 * W₀.a₂ + D.r ^ 3 - D.t * W₀.a₃ -
              D.r * D.t * W₀.a₁) + (-D.t ^ 2) := by ring
        rw [he, Valuation.map_add_eq_of_lt_right]
        · rw [Valuation.map_neg, map_pow]
        · rw [Valuation.map_neg, map_pow]; exact hrest
      rw [htot] at hd_6
      exact not_lt_of_ge hd_6 h1τ2
    exact ⟨hvr, hvs, hvt⟩

private lemma card_points_variableChange {F : Type*} [Field F]
    (W : WeierstrassCurve F) [W.IsElliptic] (C : WeierstrassCurve.VariableChange F) :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point := by
  let _ : (C • W).toAffine.IsElliptic := inferInstance
  let _ : W.toAffine.IsElliptic := inferInstance
  rw [Nat.card_congr (C • W).toAffine.pointEquiv, Nat.card_congr W.toAffine.pointEquiv]
  refine Nat.card_congr (Equiv.optionCongr ?_)
  let f : F × F → F × F := fun p =>
    ((C.u : F) ^ 2 * p.1 + C.r, (C.u : F) ^ 3 * p.2 + (C.u : F) ^ 2 * C.s * p.1 + C.t)
  let g : F × F → F × F := fun q =>
    ((C.u⁻¹ : F) ^ 2 * (q.1 - C.r),
      (C.u⁻¹ : F) ^ 3 * (q.2 - C.s * (q.1 - C.r) - C.t))
  have hfg : ∀ p : F × F, g (f p) = p := fun ⟨x, y⟩ => by
    dsimp only [f, g]
    have hu : (C.u : F)⁻¹ * (C.u : F) = 1 := inv_mul_cancel₀ C.u.ne_zero
    ext
    · linear_combination x * pow_mul_pow_eq_one 2 hu
    · linear_combination y * pow_mul_pow_eq_one 3 hu
  have hgf : ∀ q : F × F, f (g q) = q := fun ⟨x, y⟩ => by
    dsimp only [f, g]
    have hu : (C.u : F) * (C.u : F)⁻¹ = 1 := mul_inv_cancel₀ C.u.ne_zero
    ext
    · linear_combination (x - C.r) * pow_mul_pow_eq_one 2 hu
    · linear_combination (y - C.s * (x - C.r) - C.t) * pow_mul_pow_eq_one 3 hu +
        C.s * (x - C.r) * pow_mul_pow_eq_one 2 hu
  have heq : ∀ x y : F,
      (C • W).toAffine.Equation x y ↔ W.toAffine.Equation (f (x, y)).1 (f (x, y)).2 := by
    intro x y
    rw [WeierstrassCurve.Affine.equation_iff', WeierstrassCurve.Affine.equation_iff']
    dsimp only [f]
    have hu_ne : ((C.u : F) ^ 6) ≠ 0 := pow_ne_zero 6 C.u.ne_zero
    have hpoly : (C.u : F) ^ 6 *
        (y ^ 2 + (C • W).a₁ * x * y + (C • W).a₃ * y -
          (x ^ 3 + (C • W).a₂ * x ^ 2 + (C • W).a₄ * x + (C • W).a₆)) =
        ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) ^ 2 +
          W.a₁ * ((C.u : F) ^ 2 * x + C.r) * ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) +
          W.a₃ * ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) -
          (((C.u : F) ^ 2 * x + C.r) ^ 3 + W.a₂ * ((C.u : F) ^ 2 * x + C.r) ^ 2 +
            W.a₄ * ((C.u : F) ^ 2 * x + C.r) + W.a₆) := by
      simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
        WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
        WeierstrassCurve.variableChange_a₆, Units.val_inv_eq_inv_val]
      have hu : (C.u : F) * (C.u : F)⁻¹ = 1 := mul_inv_cancel₀ C.u.ne_zero
      linear_combination
        (W.a₁ + 2 * C.s) * x * y * (C.u : F) ^ 5 * hu +
        -(W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) * x ^ 2 * (C.u : F) ^ 4 * pow_mul_pow_eq_one 2 hu +
        (W.a₃ + C.r * W.a₁ + 2 * C.t) * y * (C.u : F) ^ 3 * pow_mul_pow_eq_one 3 hu +
        -(W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ + 3 * C.r ^ 2 -
            2 * C.s * C.t) * x * (C.u : F) ^ 2 * pow_mul_pow_eq_one 4 hu +
        -(W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
            C.r * C.t * W.a₁) * pow_mul_pow_eq_one 6 hu
    constructor
    · intro h; rw [← hpoly, h, mul_zero]
    · intro h; rw [← hpoly] at h; exact (mul_eq_zero.mp h).resolve_left hu_ne
  exact
    { toFun := fun ⟨p, hp⟩ => ⟨f p, (heq p.1 p.2).mp hp⟩
      invFun := fun ⟨q, hq⟩ => ⟨g q, (heq (g q).1 (g q).2).mpr (by rw [hgf]; exact hq)⟩
      left_inv := fun ⟨p, _⟩ => Subtype.ext (hfg p)
      right_inv := fun ⟨q, _⟩ => Subtype.ext (hgf q) }

private lemma splits_splitMultPoly_variableChange {F : Type*} [Field F]
    (W : WeierstrassCurve F) (V : WeierstrassCurve.VariableChange F) :
    (C (V • W).c₄ * X ^ 2 + C ((V • W).a₁ * (V • W).c₄) * X -
        C (54 * (V • W).b₆ - 3 * (V • W).b₂ * (V • W).b₄ + (V • W).a₂ * (V • W).c₄)).Splits ↔
      (C W.c₄ * X ^ 2 + C (W.a₁ * W.c₄) * X -
        C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)).Splits := by
  let Q₁ : F[X] := C W.c₄ * X ^ 2 + C (W.a₁ * W.c₄) * X -
    C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)
  let Q₂ : F[X] := C (V • W).c₄ * X ^ 2 + C ((V • W).a₁ * (V • W).c₄) * X -
    C (54 * (V • W).b₆ - 3 * (V • W).b₂ * (V • W).b₄ + (V • W).a₂ * (V • W).c₄)
  let uinv : F := (V.u⁻¹ : Fˣ)
  let g : F[X] := C uinv * X + C (-(uinv * V.s))
  have huinv : uinv ≠ 0 := (V.u⁻¹ : Fˣ).ne_zero
  have hg_deg : g.natDegree = 1 := by
    show (C uinv * X + C (-(uinv * V.s))).natDegree = 1
    rw [natDegree_add_C, natDegree_C_mul_X _ huinv]
  have hcomp : Q₂.comp g = C (uinv ^ 6) * Q₁ := by
    dsimp only [Q₁, Q₂, g]
    simp only [sub_comp, add_comp, mul_comp, pow_comp, C_comp, X_comp]
    simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
      WeierstrassCurve.variableChange_b₂, WeierstrassCurve.variableChange_b₄,
      WeierstrassCurve.variableChange_b₆, WeierstrassCurve.c₄,
      map_sub, map_add, map_mul, map_pow, map_neg, map_ofNat]
    ring
  change Q₂.Splits ↔ Q₁.Splits
  rw [Polynomial.splits_iff_comp_splits_of_natDegree_eq_one hg_deg, hcomp]
  exact Polynomial.splits_mul_iff_right (C_ne_zero.mpr (pow_ne_zero 6 huinv)) (Polynomial.Splits.C _)

open Classical in
private lemma localPolynomial_eq_of_variableChange
    {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (W₁ W₂ : WeierstrassCurve K) (V : WeierstrassCurve.VariableChange K)
    (hV : V • W₁ = W₂) (hΔ₁ : W₁.Δ ≠ 0) :
    W₁.localPolynomial R = W₂.localPolynomial R := by
  let M₁ := W₁.minimal R
  let M₂ := W₂.minimal R
  let C₁ := (W₁.exists_isMinimal R).choose
  let C₂ := (W₂.exists_isMinimal R).choose
  have hM₁ : M₁ = C₁ • W₁ := rfl
  have hM₂ : M₂ = C₂ • W₂ := rfl
  let D : WeierstrassCurve.VariableChange K := C₂ * V * C₁⁻¹
  have hDM : D • M₁ = M₂ := by
    rw [hM₁, hM₂, ← hV]
    simp only [D, mul_smul, inv_smul_smul]
  have hDinvM : D⁻¹ • M₂ = M₁ := by
    rw [← hDM, inv_smul_smul]
  set v := (IsDiscreteValuationRing.maximalIdeal R).valuation K
  have hval_le₁ : v M₂.Δ ≤ v M₁.Δ := by
    have hmax := (inferInstance : M₁.IsMinimal R).val_Δ_maximal
    have h1 := hmax.2 (j := D) (by dsimp only; rw [hDM]; exact inferInstance)
    have h2 : WeierstrassCurve.valuation_Δ_aux R (D • M₁) ≤
        WeierstrassCurve.valuation_Δ_aux R ((1 : WeierstrassCurve.VariableChange K) • M₁) :=
      not_lt.mp fun hlt => hlt.not_ge (h1 hlt.le)
    rw [hDM, one_smul] at h2
    have h3 : (WeierstrassCurve.valuation_Δ_aux R M₂ : WithZero (Multiplicative ℤ)) ≤
        (WeierstrassCurve.valuation_Δ_aux R M₁ : WithZero (Multiplicative ℤ)) := h2
    rwa [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R M₂,
      WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R M₁] at h3
  have hval_le₂ : v M₁.Δ ≤ v M₂.Δ := by
    have hmax := (inferInstance : M₂.IsMinimal R).val_Δ_maximal
    have h1 := hmax.2 (j := D⁻¹) (by dsimp only; rw [hDinvM]; exact inferInstance)
    have h2 : WeierstrassCurve.valuation_Δ_aux R (D⁻¹ • M₂) ≤
        WeierstrassCurve.valuation_Δ_aux R ((1 : WeierstrassCurve.VariableChange K) • M₂) :=
      not_lt.mp fun hlt => hlt.not_ge (h1 hlt.le)
    rw [hDinvM, one_smul] at h2
    have h3 : (WeierstrassCurve.valuation_Δ_aux R M₁ : WithZero (Multiplicative ℤ)) ≤
        (WeierstrassCurve.valuation_Δ_aux R M₂ : WithZero (Multiplicative ℤ)) := h2
    rwa [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R M₁,
      WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R M₂] at h3
  have hval_Δ : v M₁.Δ = v M₂.Δ := le_antisymm hval_le₂ hval_le₁
  have hM₁_Δ : M₁.Δ ≠ 0 := by
    rw [hM₁, WeierstrassCurve.variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero 12 (C₁.u⁻¹ : Kˣ).ne_zero) hΔ₁
  have hDu : v (D.u : K) = 1 := by
    have hEq : v M₂.Δ = (v (D.u : K))⁻¹ ^ 12 * v M₁.Δ := by
      rw [← hDM, WeierstrassCurve.variableChange_Δ, map_mul, map_pow, Units.val_inv_eq_inv_val,
        map_inv₀]
    rw [← hval_Δ] at hEq
    have hvM₁ : v M₁.Δ ≠ 0 := (Valuation.ne_zero_iff v).mpr hM₁_Δ
    have hpow_inv : (v (D.u : K))⁻¹ ^ 12 = 1 :=
      mul_right_cancel₀ hvM₁ (by rw [one_mul]; exact hEq.symm)
    have hpow : (v (D.u : K)) ^ 12 = 1 := by
      rw [inv_pow, inv_eq_one] at hpow_inv; exact hpow_inv
    exact dvr_val_eq_one_of_pow_eq_one (by decide : 0 < 12) hpow
  have hDu_inv : v ((D.u⁻¹ : Kˣ) : K) = 1 := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hDu, inv_one]
  have hval_c₄ : v M₁.c₄ = v M₂.c₄ := by
    rw [← hDM, WeierstrassCurve.variableChange_c₄, map_mul, map_pow, hDu_inv, one_pow, one_mul]
  have hgood_iff : M₁.HasGoodReduction R ↔ M₂.HasGoodReduction R := by
    rw [WeierstrassCurve.hasGoodReduction_iff, WeierstrassCurve.hasGoodReduction_iff]
    exact ⟨fun ⟨_, h⟩ => ⟨inferInstance, hval_Δ ▸ h⟩, fun ⟨_, h⟩ => ⟨inferInstance, hval_Δ.symm ▸ h⟩⟩
  have hmult_iff : M₁.HasMultiplicativeReduction R ↔ M₂.HasMultiplicativeReduction R := by
    rw [WeierstrassCurve.hasMultiplicativeReduction_iff,
      WeierstrassCurve.hasMultiplicativeReduction_iff]
    exact ⟨fun ⟨_, h1, h2⟩ => ⟨inferInstance, hval_Δ ▸ h1, hval_c₄ ▸ h2⟩,
      fun ⟨_, h1, h2⟩ => ⟨inferInstance, hval_Δ.symm ▸ h1, hval_c₄.symm ▸ h2⟩⟩
  have hDM_int : (D • M₁).IsIntegral R := by
    rw [hDM]; exact inferInstance
  obtain ⟨hDr, hDs, hDt⟩ := variableChange_integral_of_val_u_eq_one (R := R) M₁ D hDu
  obtain ⟨uR, huR_unit, huR_eq⟩ : ∃ u : R, IsUnit u ∧ algebraMap R K u = (D.u : K) := by
    have hmem : (D.u : K) ∈ (IsUnit.submonoid R).map (algebraMap R K) := by
      rw [← IsDiscreteValuationRing.mker_valuation_eq_isUnitSubmonoid]
      exact hDu
    exact Submonoid.mem_map.mp hmem
  obtain ⟨rR, hrR⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hDr
  obtain ⟨sR, hsR⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hDs
  obtain ⟨tR, htR⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hDt
  let D_R : WeierstrassCurve.VariableChange R := ⟨huR_unit.unit, rR, sR, tR⟩
  have hD_map : D_R.map (algebraMap R K) = D := by
    ext
    · simp only [D_R, WeierstrassCurve.VariableChange.map_u, Units.coe_map, MonoidHom.coe_coe,
        IsUnit.unit_spec, huR_eq]
    · exact hrR
    · exact hsR
    · exact htR
  have hI_eq : M₂.integralModel R = D_R • M₁.integralModel R := by
    have hinj := IsFractionRing.injective R K
    have hbc : (M₂.integralModel R).map (algebraMap R K) =
        (D_R • M₁.integralModel R).map (algebraMap R K) := by
      rw [← WeierstrassCurve.map_variableChange, hD_map]
      exact (WeierstrassCurve.baseChange_integralModel_eq R M₂).trans
        (hDM.symm.trans (congrArg (D • ·) (WeierstrassCurve.baseChange_integralModel_eq R M₁).symm))
    ext
    · exact hinj (by simpa [WeierstrassCurve.map_a₁] using congrArg WeierstrassCurve.a₁ hbc)
    · exact hinj (by simpa [WeierstrassCurve.map_a₂] using congrArg WeierstrassCurve.a₂ hbc)
    · exact hinj (by simpa [WeierstrassCurve.map_a₃] using congrArg WeierstrassCurve.a₃ hbc)
    · exact hinj (by simpa [WeierstrassCurve.map_a₄] using congrArg WeierstrassCurve.a₄ hbc)
    · exact hinj (by simpa [WeierstrassCurve.map_a₆] using congrArg WeierstrassCurve.a₆ hbc)
  have hmap_Q : ∀ I : WeierstrassCurve R,
      Polynomial.map (algebraMap R (IsLocalRing.ResidueField R))
        (C I.c₄ * X ^ 2 + C (I.a₁ * I.c₄) * X -
          C (54 * I.b₆ - 3 * I.b₂ * I.b₄ + I.a₂ * I.c₄)) =
      C (I.map (algebraMap R (IsLocalRing.ResidueField R))).c₄ * X ^ 2 +
        C ((I.map (algebraMap R (IsLocalRing.ResidueField R))).a₁ *
          (I.map (algebraMap R (IsLocalRing.ResidueField R))).c₄) * X -
        C (54 * (I.map (algebraMap R (IsLocalRing.ResidueField R))).b₆ -
          3 * (I.map (algebraMap R (IsLocalRing.ResidueField R))).b₂ *
            (I.map (algebraMap R (IsLocalRing.ResidueField R))).b₄ +
          (I.map (algebraMap R (IsLocalRing.ResidueField R))).a₂ *
            (I.map (algebraMap R (IsLocalRing.ResidueField R))).c₄) := fun I => by
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X]
    simp only [map_sub, map_add, map_mul, map_ofNat,
      WeierstrassCurve.map_c₄, WeierstrassCurve.map_a₁, WeierstrassCurve.map_b₆,
      WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄, WeierstrassCurve.map_a₂]
  have hsplit_iff : M₁.HasSplitMultiplicativeReduction R ↔ M₂.HasSplitMultiplicativeReduction R := by
    rw [WeierstrassCurve.hasSplitMultiplicativeReduction_iff,
      WeierstrassCurve.hasSplitMultiplicativeReduction_iff]
    refine ⟨fun ⟨hm, hs⟩ => ⟨hmult_iff.mp hm, ?_⟩, fun ⟨hm, hs⟩ => ⟨hmult_iff.mpr hm, ?_⟩⟩
    · rw [hmap_Q] at hs ⊢
      rw [hI_eq, ← WeierstrassCurve.map_variableChange]
      exact (splits_splitMultPoly_variableChange _ _).mpr hs
    · rw [hmap_Q] at hs ⊢
      rw [hI_eq, ← WeierstrassCurve.map_variableChange] at hs
      exact (splits_splitMultPoly_variableChange _ _).mp hs
  unfold WeierstrassCurve.localPolynomial
  change (if M₁.HasGoodReduction R then _ else _) = (if M₂.HasGoodReduction R then _ else _)
  by_cases hg : M₁.HasGoodReduction R
  · have hg₂ : M₂.HasGoodReduction R := hgood_iff.mp hg
    rw [if_pos hg, if_pos hg₂]
    have hell₁ : (M₁.reduction R).IsElliptic :=
      (WeierstrassCurve.hasGoodReduction_iff_isElliptic_reduction R).mp hg
    have hred_eq : M₂.reduction R =
        (D_R.map (IsLocalRing.residue R)) • (M₁.reduction R) := by
      rw [WeierstrassCurve.reduction, WeierstrassCurve.reduction, hI_eq,
        ← WeierstrassCurve.map_variableChange]
    rw [hred_eq, card_points_variableChange (M₁.reduction R) (D_R.map (IsLocalRing.residue R))]
  · have hg₂ : ¬ M₂.HasGoodReduction R := mt hgood_iff.mpr hg
    rw [if_neg hg, if_neg hg₂]
    by_cases hs : M₁.HasSplitMultiplicativeReduction R
    · rw [if_pos hs, if_pos (hsplit_iff.mp hs)]
    · rw [if_neg hs, if_neg (mt hsplit_iff.mpr hs)]
      by_cases hm : M₁.HasMultiplicativeReduction R
      · rw [if_pos hm, if_pos (hmult_iff.mp hm)]
      · rw [if_neg hm, if_neg (mt hmult_iff.mpr hm)]

private lemma LFunction_eq_of_variableChange (W₁ W₂ : WeierstrassCurve ℚ)
    (V : WeierstrassCurve.VariableChange ℚ) (hV : V • W₁ = W₂) (hΔ₁ : W₁.Δ ≠ 0) :
    W₁.LFunction = W₂.LFunction := by
  unfold WeierstrassCurve.LFunction
  congr 1
  funext v
  unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
  have hVv : V.map (algebraMap ℚ (v.adicCompletion ℚ)) • W₁.baseChange (v.adicCompletion ℚ) =
      W₂.baseChange (v.adicCompletion ℚ) := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_variableChange, hV]
  have hΔv : (W₁.baseChange (v.adicCompletion ℚ)).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (map_ne_zero_iff (algebraMap ℚ (v.adicCompletion ℚ))
      (algebraMap ℚ (v.adicCompletion ℚ)).injective).mpr hΔ₁
  rw [localPolynomial_eq_of_variableChange (R := v.adicCompletionIntegers ℚ)
    (W₁.baseChange (v.adicCompletion ℚ)) (W₂.baseChange (v.adicCompletion ℚ))
    (V.map (algebraMap ℚ (v.adicCompletion ℚ))) hVv hΔv]

private lemma shortWeierstrass_LFunction_scale (A B : ℤ) (d : ℕ) (hd : 0 < d)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    let E₁ : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    let E₂ : WeierstrassCurve ℚ :=
      ⟨0, 0, 0, (((d : ℤ) ^ 4 * A : ℤ) : ℚ), (((d : ℤ) ^ 6 * B : ℤ) : ℚ)⟩
    E₁.LFunction = E₂.LFunction := by
  intro E₁ E₂
  have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  let C : WeierstrassCurve.VariableChange ℚ := ⟨Units.mk0 (d : ℚ)⁻¹ (inv_ne_zero hdQ), 0, 0, 0⟩
  have hC : C • E₁ = E₂ := by
    ext
    · simp [C, E₁, E₂, WeierstrassCurve.variableChange_a₁]
    · simp [C, E₁, E₂, WeierstrassCurve.variableChange_a₂]
    · simp [C, E₁, E₂, WeierstrassCurve.variableChange_a₃]
    · simp [C, E₁, E₂, WeierstrassCurve.variableChange_a₄, mul_comm]
    · simp [C, E₁, E₂, WeierstrassCurve.variableChange_a₆, mul_comm]
  have hΔ₁ : E₁.Δ ≠ 0 := by
    have hΔ_eq : E₁.Δ = -16 * (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) := by
      simp only [E₁, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    rw [hΔ_eq]
    have hnz : (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) ≠ 0 := by
      exact_mod_cast hΔ
    exact mul_ne_zero (by norm_num) hnz
  exact LFunction_eq_of_variableChange E₁ E₂ C hC hΔ₁

private lemma exists_minimal_scaling_AB :
    ∀ n : ℕ, ∀ A B : ℤ, A.natAbs = n → 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 → A ≠ 0 → B ≠ 0 →
      ∃ (d : ℕ) (A₀ B₀ : ℤ), 0 < d ∧
        A = (d : ℤ) ^ 4 * A₀ ∧ B = (d : ℤ) ^ 6 * B₀ ∧
        4 * A₀ ^ 3 + 27 * B₀ ^ 2 ≠ 0 ∧ A₀ ≠ 0 ∧ B₀ ≠ 0 ∧
        (∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 4 ∣ A₀ ∧ (p : ℤ) ^ 6 ∣ B₀)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A B hn hΔ hA hB
    by_cases hmin : ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B)
    · exact ⟨1, A, B, Nat.one_pos, by simp, by simp, hΔ, hA, hB, hmin⟩
    · push Not at hmin
      obtain ⟨p, hp, ⟨A', hA'⟩, ⟨B', hB'⟩⟩ := hmin
      have hp_pos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp.pos
      have hA'_ne : A' ≠ 0 := fun h0 => hA (by rw [hA', h0, mul_zero])
      have hB'_ne : B' ≠ 0 := fun h0 => hB (by rw [hB', h0, mul_zero])
      have hΔ' : 4 * A' ^ 3 + 27 * B' ^ 2 ≠ 0 := by
        intro h0
        apply hΔ
        rw [hA', hB']
        have : 4 * ((p : ℤ) ^ 4 * A') ^ 3 + 27 * ((p : ℤ) ^ 6 * B') ^ 2 =
            (p : ℤ) ^ 12 * (4 * A' ^ 3 + 27 * B' ^ 2) := by ring
        rw [this, h0, mul_zero]
      have hlt : A'.natAbs < n := by
        rw [← hn, hA', Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
        have hpos : 0 < A'.natAbs := Int.natAbs_pos.mpr hA'_ne
        have hp4 : 1 < p ^ 4 := one_lt_pow₀ hp.one_lt (by decide)
        exact lt_mul_of_one_lt_left hpos hp4
      obtain ⟨d, A₀, B₀, hd, hA₀, hB₀, hΔ₀, hA₀_ne, hB₀_ne, hmin₀⟩ :=
        ih A'.natAbs hlt A' B' rfl hΔ' hA'_ne hB'_ne
      refine ⟨p * d, A₀, B₀, Nat.mul_pos hp.pos hd, ?_, ?_, hΔ₀, hA₀_ne, hB₀_ne, hmin₀⟩
      · rw [hA', hA₀]; push_cast; ring
      · rw [hB', hB₀]; push_cast; ring

def H1 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 → A ≠ 0 → B ≠ 0 →
    (∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B)) →
    (∃ j ∈ ([-3375, 8000, -32768, 54000, 287496, -884736, -12288000, 16581375,
        -884736000, -147197952000, -262537412640768000] : List ℤ),
      6912 * A ^ 3 = j * (4 * A ^ 3 + 27 * B ^ 2)) →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1 ∧
        (∀ m n : ℕ, m.Coprime n →
          (UpperHalfPlane.qExpansion 1 f).coeff (m * n) =
            (UpperHalfPlane.qExpansion 1 f).coeff m * (UpperHalfPlane.qExpansion 1 f).coeff n) ∧
        (∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k →
          (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k) = (E.LFunction (p ^ k) : ℂ))

def H2 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 → A ≠ 0 → B ≠ 0 →
    (∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B)) →
    (∀ j ∈ ([-3375, 8000, -32768, 54000, 287496, -884736, -12288000, 16581375,
        -884736000, -147197952000, -262537412640768000] : List ℤ),
      6912 * A ^ 3 ≠ j * (4 * A ^ 3 + 27 * B ^ 2)) →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    (∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      ((E.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
        (v.adicCompletionIntegers ℚ) ∨
      ((E.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasMultiplicativeReduction
        (v.adicCompletionIntegers ℚ)) →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1 ∧
        (∀ m n : ℕ, m.Coprime n →
          (UpperHalfPlane.qExpansion 1 f).coeff (m * n) =
            (UpperHalfPlane.qExpansion 1 f).coeff m * (UpperHalfPlane.qExpansion 1 f).coeff n) ∧
        (∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k →
          (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k) = (E.LFunction (p ^ k) : ℂ))

def H3 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 → A ≠ 0 → B ≠ 0 →
    (∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B)) →
    (∀ j ∈ ([-3375, 8000, -32768, 54000, 287496, -884736, -12288000, 16581375,
        -884736000, -147197952000, -262537412640768000] : List ℤ),
      6912 * A ^ 3 ≠ j * (4 * A ^ 3 + 27 * B ^ 2)) →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    (∃ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      ((E.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasAdditiveReduction
        (v.adicCompletionIntegers ℚ)) →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1 ∧
        (∀ m n : ℕ, m.Coprime n →
          (UpperHalfPlane.qExpansion 1 f).coeff (m * n) =
            (UpperHalfPlane.qExpansion 1 f).coeff m * (UpperHalfPlane.qExpansion 1 f).coeff n) ∧
        (∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k →
          (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k) = (E.LFunction (p ^ k) : ℂ))

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H2_R2_H2_R1.H2 := by
  intro h1 h2 h3 A B hΔ hA hB
  obtain ⟨d, A₀, B₀, hd, hAd, hBd, hΔ₀, hA₀, hB₀, hmin₀⟩ :=
    exists_minimal_scaling_AB A.natAbs A B rfl hΔ hA hB
  have hLF : (⟨0, 0, 0, (A₀ : ℚ), (B₀ : ℚ)⟩ : WeierstrassCurve ℚ).LFunction =
      (⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ : WeierstrassCurve ℚ).LFunction := by
    have h := shortWeierstrass_LFunction_scale A₀ B₀ d hd hΔ₀
    simpa only [← hAd, ← hBd] using h
  suffices h0 :
      let E₀ : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A₀ : ℚ), (B₀ : ℚ)⟩
      ∃ N : ℕ, 0 < N ∧
        ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
          (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1 ∧
          (∀ m n : ℕ, m.Coprime n →
            (UpperHalfPlane.qExpansion 1 f).coeff (m * n) =
              (UpperHalfPlane.qExpansion 1 f).coeff m * (UpperHalfPlane.qExpansion 1 f).coeff n) ∧
          (∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k →
            (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k) = (E₀.LFunction (p ^ k) : ℂ)) by
    obtain ⟨N, hN, f, hf1, hfmul, hfL⟩ := h0
    refine ⟨N, hN, f, hf1, hfmul, fun p hp k hk => ?_⟩
    rw [hfL p hp k hk]
    rw [hLF]
  by_cases hcm :
      ∃ j ∈ ([-3375, 8000, -32768, 54000, 287496, -884736, -12288000, 16581375,
          -884736000, -147197952000, -262537412640768000] : List ℤ),
        6912 * A₀ ^ 3 = j * (4 * A₀ ^ 3 + 27 * B₀ ^ 2)
  · exact h1 A₀ B₀ hΔ₀ hA₀ hB₀ hmin₀ hcm
  · have hncm :
        ∀ j ∈ ([-3375, 8000, -32768, 54000, 287496, -884736, -12288000, 16581375,
            -884736000, -147197952000, -262537412640768000] : List ℤ),
          6912 * A₀ ^ 3 ≠ j * (4 * A₀ ^ 3 + 27 * B₀ ^ 2) := by
      intro j hj heq
      exact hcm ⟨j, hj, heq⟩
    let E₀ : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A₀ : ℚ), (B₀ : ℚ)⟩
    by_cases hadd :
        ∃ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
          ((E₀.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasAdditiveReduction
            (v.adicCompletionIntegers ℚ)
    · exact h3 A₀ B₀ hΔ₀ hA₀ hB₀ hmin₀ hncm hadd
    · refine h2 A₀ B₀ hΔ₀ hA₀ hB₀ hmin₀ hncm fun v => ?_
      have htri := WeierstrassCurve.hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction
        (R := v.adicCompletionIntegers ℚ)
        (W := (E₀.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ))
      rcases htri with hg | hm | ha
      · exact Or.inl hg
      · exact Or.inr hm
      · exact absurd ⟨v, ha⟩ hadd

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H2_R2_H2_R1_H2_R1
