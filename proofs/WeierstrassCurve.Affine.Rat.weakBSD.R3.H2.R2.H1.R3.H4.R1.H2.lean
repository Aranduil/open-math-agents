-- Full proof of WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H1.R3.H4.R1.H2:
-- Mattuck-Lutz theorem for elliptic curves over Q_q: for every elliptic curve E/Q
-- and prime q, there exists a group homomorphism i : Z_q ->+ E(Q_q) and m > 0
-- such that m * E(Q_q) is contained in the image of i.
--
-- Proof in stock Mathlib (0 external deps):
-- (1) Scale E_Qq to an integral Weierstrass model with ||a_j|| <= 1 via an explicit AddEquiv;
-- (2) Construct the Lutz subgroup E_2 of points with ||x|| >= q^4, ||y|| >= q^6 via
--     Banach fixed-point iteration for w = W(z) in (z, w) = (-x/y, -1/y) coordinates,
--     and prove the universal Vieta formal-group bound ||z(P1 + P2) - (z1 + z2)|| <= max(||z1||, ||z2||)^2;
-- (3) Define the p-adic logarithm log_E(P) = lim_{n -> infty} z(q^n * P) / q^n as an
--     isometric additive isomorphism E_2 ~=+ q^2 Z_q (surjectivity via Newton iteration),
--     yielding i : Z_q ->+ E(Q_q) with range E_2;
-- (4) Show every point outside E_2 satisfies ||x|| <= q^2, ||y|| <= q^3 (landing in a
--     compact subset K of Z_q x Z_q), and each coset of E_2 is open in K by slope blowup,
--     so E(Q_q) / E_2 is finite of order m > 0, giving m * Q in E_2 = range i.
--
-- Author: Xavier Butler (with AI research assistance).

import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R3_H4_R1
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Analysis.SpecificLimits.Basic

namespace RatWeakBSDLutz

open WeierstrassCurve WeierstrassCurve.Affine Filter Topology
open scoped Classical

/- ==========================================================================
   SECTION 1: Scaling a Weierstrass curve over Q_q to integral coefficients
   ========================================================================== -/

section IntegralRescale

variable {q : ℕ} [Fact q.Prime]

lemma padic_q_pos : (0 : ℝ) < (q : ℝ) := by
  exact_mod_cast (Fact.out : q.Prime).pos

lemma padic_q_ge_two : (2 : ℝ) ≤ (q : ℝ) := by
  exact_mod_cast (Fact.out : q.Prime).two_le

lemma padic_q_ne_zero : (q : ℚ_[q]) ≠ 0 := by
  exact_mod_cast (Fact.out : q.Prime).ne_zero

lemma padic_norm_sub_le (x y : ℚ_[q]) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]
  simpa [norm_neg] using Padic.nonarchimedean x (-y)

lemma padic_norm_sum_three_le (x y z : ℚ_[q]) :
    ‖x + y + z‖ ≤ max (max ‖x‖ ‖y‖) ‖z‖ :=
  (Padic.nonarchimedean (x + y) z).trans (max_le_max_right _ (Padic.nonarchimedean x y))

lemma padic_norm_add_eq_left_of_lt {x y : ℚ_[q]} (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  have h1 : ‖(x + y) + (-x)‖ < ‖-x‖ := by simpa [norm_neg] using h
  have h2 := Padic.norm_eq_of_norm_add_lt_right h1
  simpa [norm_neg] using h2

lemma padic_norm_nat_le_one (n : ℕ) : ‖(n : ℚ_[q])‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (Padic.nonarchimedean _ _).trans (max_le ih (by simp))

noncomputable def scaledCurve (W : WeierstrassCurve.Affine ℚ_[q]) (u : ℚ_[q]) : WeierstrassCurve.Affine ℚ_[q] where
  a₁ := u * W.a₁
  a₂ := u ^ 2 * W.a₂
  a₃ := u ^ 3 * W.a₃
  a₄ := u ^ 4 * W.a₄
  a₆ := u ^ 6 * W.a₆

lemma scaledCurve_equation (W : WeierstrassCurve.Affine ℚ_[q]) {u : ℚ_[q]} (hu : u ≠ 0) (x y : ℚ_[q]) :
    (scaledCurve W u).Equation (u ^ 2 * x) (u ^ 3 * y) ↔ W.Equation x y := by
  rw [WeierstrassCurve.Affine.equation_iff, WeierstrassCurve.Affine.equation_iff]
  simp only [scaledCurve]
  constructor
  · intro h
    have h6 : u ^ 6 * (y ^ 2 + W.a₁ * x * y + W.a₃ * y) =
        u ^ 6 * (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) := by
      linear_combination h
    exact mul_left_cancel₀ (pow_ne_zero 6 hu) h6
  · intro h
    linear_combination u ^ 6 * h

lemma scaledCurve_nonsingular (W : WeierstrassCurve.Affine ℚ_[q]) {u : ℚ_[q]} (hu : u ≠ 0) (x y : ℚ_[q]) :
    (scaledCurve W u).Nonsingular (u ^ 2 * x) (u ^ 3 * y) ↔ W.Nonsingular x y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.nonsingular_iff',
    scaledCurve_equation W hu x y]
  simp only [scaledCurve]
  have h1 : u * W.a₁ * (u ^ 3 * y) -
      (3 * (u ^ 2 * x) ^ 2 + 2 * (u ^ 2 * W.a₂) * (u ^ 2 * x) + u ^ 4 * W.a₄) =
      u ^ 4 * (W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)) := by ring
  have h2 : 2 * (u ^ 3 * y) + u * W.a₁ * (u ^ 2 * x) + u ^ 3 * W.a₃ =
      u ^ 3 * (2 * y + W.a₁ * x + W.a₃) := by ring
  rw [h1, h2]
  simp [pow_ne_zero 4 hu, pow_ne_zero 3 hu]

lemma scaledCurve_negY (W : WeierstrassCurve.Affine ℚ_[q]) (u x y : ℚ_[q]) :
    (scaledCurve W u).negY (u ^ 2 * x) (u ^ 3 * y) = u ^ 3 * W.negY x y := by
  simp only [WeierstrassCurve.Affine.negY, scaledCurve]
  ring

lemma scaledCurve_slope (W : WeierstrassCurve.Affine ℚ_[q]) {u : ℚ_[q]} (hu : u ≠ 0)
    (x₁ x₂ y₁ y₂ : ℚ_[q]) :
    (scaledCurve W u).slope (u ^ 2 * x₁) (u ^ 2 * x₂) (u ^ 3 * y₁) (u ^ 3 * y₂) =
      u * W.slope x₁ x₂ y₁ y₂ := by
  classical
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
  have hu3 : u ^ 3 ≠ 0 := pow_ne_zero 3 hu
  by_cases hx : x₁ = x₂
  · subst hx
    by_cases hy : y₁ = W.negY x₁ y₂
    · have hy' : u ^ 3 * y₁ = (scaledCurve W u).negY (u ^ 2 * x₁) (u ^ 3 * y₂) := by
        rw [scaledCurve_negY, ← hy]
      rw [WeierstrassCurve.Affine.slope_of_Y_eq rfl hy,
        WeierstrassCurve.Affine.slope_of_Y_eq rfl hy', mul_zero]
    · have hy' : u ^ 3 * y₁ ≠ (scaledCurve W u).negY (u ^ 2 * x₁) (u ^ 3 * y₂) := by
        rw [scaledCurve_negY]; intro h; exact hy (mul_left_cancel₀ hu3 h)
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy,
        WeierstrassCurve.Affine.slope_of_Y_ne rfl hy']
      simp only [scaledCurve]
      have hnum : 3 * (u ^ 2 * x₁) ^ 2 + 2 * (u ^ 2 * W.a₂) * (u ^ 2 * x₁) + u ^ 4 * W.a₄ -
          u * W.a₁ * (u ^ 3 * y₁) = u ^ 4 * (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁) := by ring
      have hden : u ^ 3 * y₁ - (-(u ^ 3 * y₁) - u * W.a₁ * (u ^ 2 * x₁) - u ^ 3 * W.a₃) =
          u ^ 3 * (y₁ - (-y₁ - W.a₁ * x₁ - W.a₃)) := by ring
      simp only [WeierstrassCurve.Affine.negY] at hden ⊢
      rw [hnum, hden]
      field_simp [hu]
  · have hx' : u ^ 2 * x₁ ≠ u ^ 2 * x₂ := fun h => hx (mul_left_cancel₀ hu2 h)
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx, WeierstrassCurve.Affine.slope_of_X_ne hx']
    have hnum : u ^ 3 * y₁ - u ^ 3 * y₂ = u ^ 3 * (y₁ - y₂) := by ring
    have hden : u ^ 2 * x₁ - u ^ 2 * x₂ = u ^ 2 * (x₁ - x₂) := by ring
    rw [hnum, hden]
    field_simp [hu]

lemma scaledCurve_addX (W : WeierstrassCurve.Affine ℚ_[q]) (u x₁ x₂ ℓ : ℚ_[q]) :
    (scaledCurve W u).addX (u ^ 2 * x₁) (u ^ 2 * x₂) (u * ℓ) = u ^ 2 * W.addX x₁ x₂ ℓ := by
  simp only [WeierstrassCurve.Affine.addX, scaledCurve]; ring

lemma scaledCurve_addY (W : WeierstrassCurve.Affine ℚ_[q]) (u x₁ x₂ y₁ ℓ : ℚ_[q]) :
    (scaledCurve W u).addY (u ^ 2 * x₁) (u ^ 2 * x₂) (u ^ 3 * y₁) (u * ℓ) =
      u ^ 3 * W.addY x₁ x₂ y₁ ℓ := by
  simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
    WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX, scaledCurve]
  ring

noncomputable def scaleHom (W : WeierstrassCurve.Affine ℚ_[q]) {u : ℚ_[q]} (hu : u ≠ 0) :
    W.Point →+ (scaledCurve W u).Point where
  toFun
    | 0 => 0
    | .some x y h => .some (u ^ 2 * x) (u ^ 3 * y) ((scaledCurve_nonsingular W hu x y).mpr h)
  map_zero' := rfl
  map_add' := by
    classical
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    · rfl
    · rfl
    · rfl
    · have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
      have hu3 : u ^ 3 ≠ 0 := pow_ne_zero 3 hu
      by_cases hxy : x₁ = x₂ ∧ y₁ = W.negY x₂ y₂
      · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2,
          WeierstrassCurve.Affine.Point.add_of_Y_eq (congrArg (u ^ 2 * ·) hxy.1)
            (by rw [scaledCurve_negY, hxy.2])]
      · have hxy' : ¬(u ^ 2 * x₁ = u ^ 2 * x₂ ∧
            u ^ 3 * y₁ = (scaledCurve W u).negY (u ^ 2 * x₂) (u ^ 3 * y₂)) := by
          rintro ⟨hx, hy⟩
          rw [scaledCurve_negY] at hy
          exact hxy ⟨mul_left_cancel₀ hu2 hx, mul_left_cancel₀ hu3 hy⟩
        rw [WeierstrassCurve.Affine.Point.add_some hxy,
          WeierstrassCurve.Affine.Point.add_some hxy']
        dsimp only
        congr 1
        · rw [scaledCurve_slope W hu, scaledCurve_addX]
        · rw [scaledCurve_slope W hu, scaledCurve_addY]

lemma scaleHom_bijective (W : WeierstrassCurve.Affine ℚ_[q]) {u : ℚ_[q]} (hu : u ≠ 0) :
    Function.Bijective (scaleHom W hu) := by
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
  have hu3 : u ^ 3 ≠ 0 := pow_ne_zero 3 hu
  constructor
  · rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
    · rfl
    · cases h
    · cases h
    · simp only [scaleHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        WeierstrassCurve.Affine.Point.some.injEq] at h
      exact WeierstrassCurve.Affine.Point.some.injEq .. |>.mpr
        ⟨mul_left_cancel₀ hu2 h.1, mul_left_cancel₀ hu3 h.2⟩
  · rintro (_ | ⟨x, y, h⟩)
    · exact ⟨0, rfl⟩
    · have hEq : u ^ 2 * (u⁻¹ ^ 2 * x) = x ∧ u ^ 3 * (u⁻¹ ^ 3 * y) = y := by
        constructor <;> field_simp [hu]
      have hns : W.Nonsingular (u⁻¹ ^ 2 * x) (u⁻¹ ^ 3 * y) := by
        rw [← scaledCurve_nonsingular W hu, hEq.1, hEq.2]
        exact h
      refine ⟨.some (u⁻¹ ^ 2 * x) (u⁻¹ ^ 3 * y) hns, ?_⟩
      simp only [scaleHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hEq.1, hEq.2]

noncomputable def scaleEquiv (W : WeierstrassCurve.Affine ℚ_[q]) {u : ℚ_[q]} (hu : u ≠ 0) :
    W.Point ≃+ (scaledCurve W u).Point :=
  AddEquiv.ofBijective (scaleHom W hu) (scaleHom_bijective W hu)

structure IsIntegralCurve (W : WeierstrassCurve.Affine ℚ_[q]) : Prop where
  a₁_le : ‖W.a₁‖ ≤ 1
  a₂_le : ‖W.a₂‖ ≤ 1
  a₃_le : ‖W.a₃‖ ≤ 1
  a₄_le : ‖W.a₄‖ ≤ 1
  a₆_le : ‖W.a₆‖ ≤ 1

lemma exists_integral_scale (W : WeierstrassCurve.Affine ℚ_[q]) :
    ∃ (u : ℚ_[q]) (_ : u ≠ 0), IsIntegralCurve (scaledCurve W u) := by
  let M : ℝ := max 1 (max ‖W.a₁‖ (max ‖W.a₂‖ (max ‖W.a₃‖ (max ‖W.a₄‖ ‖W.a₆‖))))
  have hM1 : 1 ≤ M := le_max_left _ _
  obtain ⟨k, hk⟩ := exists_nat_gt M
  let u : ℚ_[q] := (q : ℚ_[q]) ^ k
  have hu : u ≠ 0 := pow_ne_zero k padic_q_ne_zero
  have hu_le : ‖u‖ ≤ M⁻¹ := by
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := padic_q_ge_two
    have hqk : (k : ℝ) ≤ (q : ℝ) ^ k := by
      have h1 : (k : ℝ) ≤ (2 : ℝ) ^ k := by
        exact_mod_cast Nat.lt_two_pow_self.le
      exact h1.trans (pow_le_pow_left₀ (by norm_num) hq2 k)
    have hMqk : M ≤ (q : ℝ) ^ k := hk.le.trans hqk
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
    have hnorm : ‖u‖ = ((q : ℝ) ^ k)⁻¹ := by
      simp only [u, Padic.norm_p_pow, zpow_neg, zpow_natCast]
    rw [hnorm]
    exact inv_anti₀ hMpos hMqk
  have hu_le1 : ‖u‖ ≤ 1 := hu_le.trans (inv_le_one_of_one_le₀ hM1)
  have hpow : ∀ n : ℕ, 1 ≤ n → ‖u ^ n‖ ≤ M⁻¹ := by
    intro n hn
    rw [norm_pow]
    calc ‖u‖ ^ n ≤ ‖u‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg u) hu_le1 hn
      _ = ‖u‖ := pow_one _
      _ ≤ M⁻¹ := hu_le
  have hmul : ∀ (n : ℕ) (a : ℚ_[q]), 1 ≤ n → ‖a‖ ≤ M → ‖u ^ n * a‖ ≤ 1 := by
    intro n a hn ha
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
    rw [norm_mul]
    calc ‖u ^ n‖ * ‖a‖ ≤ M⁻¹ * M := mul_le_mul (hpow n hn) ha (norm_nonneg a) (inv_nonneg.mpr hMpos.le)
      _ = 1 := inv_mul_cancel₀ hMpos.ne'
  refine ⟨u, hu, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [scaledCurve] using hmul 1 W.a₁ le_rfl
      (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact hmul 2 W.a₂ (by norm_num)
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  · exact hmul 3 W.a₃ (by norm_num)
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))))
  · exact hmul 4 W.a₄ (by norm_num)
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
  · exact hmul 6 W.a₆ (by norm_num)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))

end IntegralRescale

/- ==========================================================================
   SECTION 2: Lutz coordinates (z, w) = (-x/y, -1/y), E_2, and Vieta bound
   ========================================================================== -/

section LutzCoords

variable {q : ℕ} [Fact q.Prime]

lemma q_inv_sq_pos : (0 : ℝ) < ((q : ℝ) ^ 2)⁻¹ := by
  have := padic_q_pos (q := q); positivity

lemma q_inv_sq_le_quarter : ((q : ℝ) ^ 2)⁻¹ ≤ 1 / 4 := by
  have hq : (2 : ℝ) ≤ (q : ℝ) := padic_q_ge_two
  have h4 : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
  rw [one_div]
  exact inv_anti₀ (by norm_num) h4

lemma q_inv_sq_lt_q_inv : ((q : ℝ) ^ 2)⁻¹ < (q : ℝ)⁻¹ := by
  have hq : (2 : ℝ) ≤ (q : ℝ) := padic_q_ge_two
  have h1 : (q : ℝ) < (q : ℝ) ^ 2 := by nlinarith
  exact inv_strictAnti₀ (by linarith) h1

lemma q_inv_sq_lt_one : ((q : ℝ) ^ 2)⁻¹ < 1 :=
  lt_of_le_of_lt q_inv_sq_le_quarter (by norm_num)

/-- The fixed-point operator T_z(w) for w = z^3 + a1*z*w + a2*z^2*w + a3*w^2 + a4*z*w^2 + a6*w^3. -/
noncomputable def stepW (W : WeierstrassCurve.Affine ℚ_[q]) (z w : ℚ_[q]) : ℚ_[q] :=
  z ^ 3 + W.a₁ * z * w + W.a₂ * z ^ 2 * w + W.a₃ * w ^ 2 + W.a₄ * z * w ^ 2 + W.a₆ * w ^ 3

lemma norm_stepW_le {W : WeierstrassCurve.Affine ℚ_[q]} (hI : IsIntegralCurve W)
    {z w : ℚ_[q]} (hz : ‖z‖ ≤ ((q : ℝ) ^ 2)⁻¹) (hw : ‖w‖ ≤ ‖z‖ ^ 3) :
    ‖stepW W z w‖ ≤ ‖z‖ ^ 3 := by
  have hz1 : ‖z‖ ≤ 1 := hz.trans q_inv_sq_lt_one.le
  have hzn : 0 ≤ ‖z‖ := norm_nonneg z
  have hwn : 0 ≤ ‖w‖ := norm_nonneg w
  have hw1 : ‖w‖ ≤ 1 := hw.trans (pow_le_one₀ hzn hz1)
  have h1 : ‖z ^ 3‖ ≤ ‖z‖ ^ 3 := by rw [norm_pow]
  have h2 : ‖W.a₁ * z * w‖ ≤ ‖z‖ ^ 3 := by
    rw [norm_mul, norm_mul]
    calc ‖W.a₁‖ * ‖z‖ * ‖w‖ ≤ 1 * 1 * ‖z‖ ^ 3 := by
          gcongr; exact hI.a₁_le
      _ = ‖z‖ ^ 3 := by ring
  have h3 : ‖W.a₂ * z ^ 2 * w‖ ≤ ‖z‖ ^ 3 := by
    rw [norm_mul, norm_mul, norm_pow]
    calc ‖W.a₂‖ * ‖z‖ ^ 2 * ‖w‖ ≤ 1 * 1 * ‖z‖ ^ 3 := by
          gcongr; exact hI.a₂_le; exact pow_le_one₀ hzn hz1
      _ = ‖z‖ ^ 3 := by ring
  have h4 : ‖W.a₃ * w ^ 2‖ ≤ ‖z‖ ^ 3 := by
    rw [norm_mul, norm_pow]
    calc ‖W.a₃‖ * ‖w‖ ^ 2 ≤ 1 * (‖w‖ * 1) := by
          gcongr; exact hI.a₃_le; rw [sq]; exact mul_le_mul_of_nonneg_left hw1 hwn
      _ = ‖w‖ := by ring
      _ ≤ ‖z‖ ^ 3 := hw
  have h5 : ‖W.a₄ * z * w ^ 2‖ ≤ ‖z‖ ^ 3 := by
    rw [norm_mul, norm_mul, norm_pow]
    calc ‖W.a₄‖ * ‖z‖ * ‖w‖ ^ 2 ≤ 1 * 1 * (‖w‖ * 1) := by
          gcongr; exact hI.a₄_le; rw [sq]; exact mul_le_mul_of_nonneg_left hw1 hwn
      _ = ‖w‖ := by ring
      _ ≤ ‖z‖ ^ 3 := hw
  have h6 : ‖W.a₆ * w ^ 3‖ ≤ ‖z‖ ^ 3 := by
    rw [norm_mul, norm_pow]
    calc ‖W.a₆‖ * ‖w‖ ^ 3 ≤ 1 * (‖w‖ * 1 ^ 2) := by
          gcongr; exact hI.a₆_le
          calc ‖w‖ ^ 3 = ‖w‖ * ‖w‖ ^ 2 := by ring
            _ ≤ ‖w‖ * 1 ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hwn hw1 2) hwn
      _ = ‖w‖ := by ring
      _ ≤ ‖z‖ ^ 3 := hw
  unfold stepW
  refine (Padic.nonarchimedean _ _).trans (max_le ?_ h6)
  refine (Padic.nonarchimedean _ _).trans (max_le ?_ h5)
  refine (Padic.nonarchimedean _ _).trans (max_le ?_ h4)
  refine (Padic.nonarchimedean _ _).trans (max_le ?_ h3)
  exact (Padic.nonarchimedean _ _).trans (max_le h1 h2)

lemma norm_stepW_sub_le {W : WeierstrassCurve.Affine ℚ_[q]} (hI : IsIntegralCurve W)
    {z w₁ w₂ : ℚ_[q]} (hz : ‖z‖ ≤ ((q : ℝ) ^ 2)⁻¹)
    (hw₁ : ‖w₁‖ ≤ ‖z‖ ^ 3) (hw₂ : ‖w₂‖ ≤ ‖z‖ ^ 3) :
    ‖stepW W z w₁ - stepW W z w₂‖ ≤ ((q : ℝ) ^ 2)⁻¹ * ‖w₁ - w₂‖ := by
  have hz1 : ‖z‖ ≤ 1 := hz.trans q_inv_sq_lt_one.le
  have hzn : 0 ≤ ‖z‖ := norm_nonneg z
  have hw₁' : ‖w₁‖ ≤ ((q : ℝ) ^ 2)⁻¹ :=
    hw₁.trans ((pow_le_pow_of_le_one hzn hz1 (m := 1) (by norm_num)).trans (by simpa using hz))
  have hw₂' : ‖w₂‖ ≤ ((q : ℝ) ^ 2)⁻¹ :=
    hw₂.trans ((pow_le_pow_of_le_one hzn hz1 (m := 1) (by norm_num)).trans (by simpa using hz))
  have hfact : stepW W z w₁ - stepW W z w₂ =
      (W.a₁ * z + W.a₂ * z ^ 2 + W.a₃ * (w₁ + w₂) + W.a₄ * z * (w₁ + w₂) +
        W.a₆ * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)) * (w₁ - w₂) := by
    simp only [stepW]; ring
  rw [hfact, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have h12 : ‖w₁ + w₂‖ ≤ ((q : ℝ) ^ 2)⁻¹ := (Padic.nonarchimedean w₁ w₂).trans (max_le hw₁' hw₂')
  have h12_1 : ‖w₁ + w₂‖ ≤ 1 := h12.trans q_inv_sq_lt_one.le
  have hw1_1 : ‖w₁‖ ≤ 1 := hw₁'.trans q_inv_sq_lt_one.le
  have hw2_1 : ‖w₂‖ ≤ 1 := hw₂'.trans q_inv_sq_lt_one.le
  have hb1 : ‖W.a₁ * z‖ ≤ ((q : ℝ) ^ 2)⁻¹ := by
    rw [norm_mul]; exact (mul_le_mul hI.a₁_le hz hzn zero_le_one).trans (by ring_nf; rfl)
  have hb2 : ‖W.a₂ * z ^ 2‖ ≤ ((q : ℝ) ^ 2)⁻¹ := by
    rw [norm_mul, norm_pow]
    calc ‖W.a₂‖ * ‖z‖ ^ 2 ≤ 1 * (‖z‖ * 1) := by
          gcongr; exact hI.a₂_le; rw [sq]; exact mul_le_mul_of_nonneg_left hz1 hzn
      _ = ‖z‖ := by ring
      _ ≤ ((q : ℝ) ^ 2)⁻¹ := hz
  have hb3 : ‖W.a₃ * (w₁ + w₂)‖ ≤ ((q : ℝ) ^ 2)⁻¹ := by
    rw [norm_mul]; exact (mul_le_mul hI.a₃_le h12 (norm_nonneg _) zero_le_one).trans (by ring_nf; rfl)
  have hb4 : ‖W.a₄ * z * (w₁ + w₂)‖ ≤ ((q : ℝ) ^ 2)⁻¹ := by
    rw [norm_mul, norm_mul]
    calc ‖W.a₄‖ * ‖z‖ * ‖w₁ + w₂‖ ≤ 1 * ((q : ℝ) ^ 2)⁻¹ * 1 := by
          gcongr; exact hI.a₄_le
      _ = ((q : ℝ) ^ 2)⁻¹ := by ring
  have hb5 : ‖W.a₆ * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)‖ ≤ ((q : ℝ) ^ 2)⁻¹ := by
    rw [norm_mul]
    have hq1 : ‖w₁ ^ 2‖ ≤ ((q : ℝ) ^ 2)⁻¹ := by
      rw [norm_pow, sq]; exact (mul_le_mul hw₁' hw1_1 (norm_nonneg _) q_inv_sq_pos.le).trans (by ring_nf; rfl)
    have hq2 : ‖w₁ * w₂‖ ≤ ((q : ℝ) ^ 2)⁻¹ := by
      rw [norm_mul]; exact (mul_le_mul hw₁' hw2_1 (norm_nonneg _) q_inv_sq_pos.le).trans (by ring_nf; rfl)
    have hq3 : ‖w₂ ^ 2‖ ≤ ((q : ℝ) ^ 2)⁻¹ := by
      rw [norm_pow, sq]; exact (mul_le_mul hw₂' hw2_1 (norm_nonneg _) q_inv_sq_pos.le).trans (by ring_nf; rfl)
    have hsum : ‖w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2‖ ≤ ((q : ℝ) ^ 2)⁻¹ :=
      (padic_norm_sum_three_le _ _ _).trans (max_le (max_le hq1 hq2) hq3)
    exact (mul_le_mul hI.a₆_le hsum (norm_nonneg _) zero_le_one).trans (by ring_nf; rfl)
  refine (Padic.nonarchimedean _ _).trans (max_le ?_ hb5)
  refine (Padic.nonarchimedean _ _).trans (max_le ?_ hb4)
  refine (Padic.nonarchimedean _ _).trans (max_le ?_ hb3)
  exact (Padic.nonarchimedean _ _).trans (max_le hb1 hb2)

lemma exists_unique_lutzW {W : WeierstrassCurve.Affine ℚ_[q]} (hI : IsIntegralCurve W)
    {z : ℚ_[q]} (hz : ‖z‖ ≤ ((q : ℝ) ^ 2)⁻¹) :
    ∃! w : ℚ_[q], ‖w‖ ≤ ‖z‖ ^ 3 ∧ w = stepW W z w := by
  let f : ℕ → ℚ_[q] := fun n => (stepW W z)^[n] 0
  have hf_bd : ∀ n : ℕ, ‖f n‖ ≤ ‖z‖ ^ 3 := by
    intro n
    induction n with
    | zero => simp [f]
    | succ n ih =>
      simpa [f, Function.iterate_succ_apply'] using norm_stepW_le hI hz ih
  have hf_diff : ∀ n : ℕ, dist (f n) (f (n + 1)) ≤ ‖z‖ ^ 3 * (((q : ℝ) ^ 2)⁻¹) ^ n := by
    intro n
    induction n with
    | zero =>
      simp only [f, Function.iterate_zero, id_eq, pow_zero, mul_one, dist_zero_left]
      exact hf_bd 1
    | succ n ih =>
      rw [dist_eq_norm, show f (n + 1) = stepW W z (f n) from Function.iterate_succ_apply' _ n 0,
        show f (n + 2) = stepW W z (f (n + 1)) from Function.iterate_succ_apply' _ (n + 1) 0]
      calc ‖stepW W z (f n) - stepW W z (f (n + 1))‖
          ≤ ((q : ℝ) ^ 2)⁻¹ * ‖f n - f (n + 1)‖ := norm_stepW_sub_le hI hz (hf_bd n) (hf_bd (n + 1))
        _ = ((q : ℝ) ^ 2)⁻¹ * dist (f n) (f (n + 1)) := by rw [dist_eq_norm]
        _ ≤ ((q : ℝ) ^ 2)⁻¹ * (‖z‖ ^ 3 * (((q : ℝ) ^ 2)⁻¹) ^ n) :=
              mul_le_mul_of_nonneg_left ih q_inv_sq_pos.le
        _ = ‖z‖ ^ 3 * (((q : ℝ) ^ 2)⁻¹) ^ (n + 1) := by ring
  have hcauchy : CauchySeq f :=
    cauchySeq_of_le_geometric (((q : ℝ) ^ 2)⁻¹) (‖z‖ ^ 3) q_inv_sq_lt_one hf_diff
  obtain ⟨w, hw_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hw_bd : ‖w‖ ≤ ‖z‖ ^ 3 :=
    le_of_tendsto hw_lim.norm (Eventually.of_forall hf_bd)
  have hcont : Continuous (stepW W z) := by
    unfold stepW; fun_prop
  have hw_fix : w = stepW W z w := by
    have h1 : Tendsto (fun n => f (n + 1)) atTop (𝓝 w) :=
      hw_lim.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n => stepW W z (f n)) atTop (𝓝 (stepW W z w)) :=
      (hcont.tendsto w).comp hw_lim
    have hEq : (fun n => f (n + 1)) = fun n => stepW W z (f n) :=
      funext (fun n => Function.iterate_succ_apply' _ n 0)
    rw [hEq] at h1
    exact tendsto_nhds_unique h1 h2
  refine ⟨w, ⟨hw_bd, hw_fix⟩, ?_⟩
  rintro w' ⟨hw'_bd, hw'_fix⟩
  by_contra hne
  have hpos : 0 < ‖w' - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hlt : ‖w' - w‖ < ‖w' - w‖ := by
    calc ‖w' - w‖ = ‖stepW W z w' - stepW W z w‖ := by rw [← hw'_fix, ← hw_fix]
      _ ≤ ((q : ℝ) ^ 2)⁻¹ * ‖w' - w‖ := norm_stepW_sub_le hI hz hw'_bd hw_bd
      _ < 1 * ‖w' - w‖ := mul_lt_mul_of_pos_right q_inv_sq_lt_one hpos
      _ = ‖w' - w‖ := one_mul _
  exact lt_irrefl _ hlt

lemma norm_lutzW_eq {W : WeierstrassCurve.Affine ℚ_[q]} (hI : IsIntegralCurve W)
    {z w : ℚ_[q]} (hz : ‖z‖ ≤ ((q : ℝ) ^ 2)⁻¹) (hw : ‖w‖ ≤ ‖z‖ ^ 3) (hfix : w = stepW W z w) :
    ‖w‖ = ‖z‖ ^ 3 := by
  by_cases hz0 : z = 0
  · subst hz0
    simp only [norm_zero, zero_pow (by norm_num : 3 ≠ 0)] at hw ⊢
    exact le_antisymm hw (norm_nonneg w)
  · have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hdiff : w - z ^ 3 = stepW W z w - stepW W z 0 := by
      have h0 : stepW W z 0 = z ^ 3 := by simp [stepW]
      rw [h0, ← hfix]
    have hlt : ‖w - z ^ 3‖ < ‖z ^ 3‖ := by
      rw [hdiff, norm_pow]
      have h0 : ‖(0 : ℚ_[q])‖ ≤ ‖z‖ ^ 3 := by simp
      calc ‖stepW W z w - stepW W z 0‖
          ≤ ((q : ℝ) ^ 2)⁻¹ * ‖w - 0‖ := norm_stepW_sub_le hI hz hw h0
        _ = ((q : ℝ) ^ 2)⁻¹ * ‖w‖ := by rw [sub_zero]
        _ ≤ ((q : ℝ) ^ 2)⁻¹ * ‖z‖ ^ 3 := mul_le_mul_of_nonneg_left hw q_inv_sq_pos.le
        _ < 1 * ‖z‖ ^ 3 := mul_lt_mul_of_pos_right q_inv_sq_lt_one (pow_pos hzp 3)
        _ = ‖z‖ ^ 3 := one_mul _
    have := Padic.norm_eq_of_norm_add_lt_right (z1 := w) (z2 := -(z ^ 3))
      (by simpa [sub_eq_add_neg, norm_neg] using hlt)
    simpa [norm_neg, norm_pow] using this

lemma weierstrass_eq_iff_stepW (W : WeierstrassCurve.Affine ℚ_[q]) {z w : ℚ_[q]} (hw : w ≠ 0) :
    W.Equation (z / w) (-1 / w) ↔ w = stepW W z w := by
  rw [WeierstrassCurve.Affine.equation_iff]
  unfold stepW
  constructor
  · intro h
    have h3 : w ^ 3 * ((-1 / w) ^ 2 + W.a₁ * (z / w) * (-1 / w) + W.a₃ * (-1 / w)) =
        w ^ 3 * ((z / w) ^ 3 + W.a₂ * (z / w) ^ 2 + W.a₄ * (z / w) + W.a₆) := by
      rw [h]
    field_simp [hw] at h3
    linear_combination h3
  · intro h
    field_simp [hw]
    linear_combination h

/-- The Lutz subgroup predicate E_2 on an integral Weierstrass curve W over Q_q. -/
def inE2 (W : WeierstrassCurve.Affine ℚ_[q]) : W.Point → Prop
  | 0 => True
  | .some x y _ => (q : ℝ) ^ 4 ≤ ‖x‖ ∧ (q : ℝ) ^ 6 ≤ ‖y‖

/-- Coordinate z(P) = -x/y for P in E_2 (and 0 for P = 0). -/
noncomputable def zCoord (W : WeierstrassCurve.Affine ℚ_[q]) : W.Point → ℚ_[q]
  | 0 => 0
  | .some x y _ => -x / y

/-- Coordinate w(P) = -1/y for P in E_2 (and 0 for P = 0). -/
noncomputable def wCoord (W : WeierstrassCurve.Affine ℚ_[q]) : W.Point → ℚ_[q]
  | 0 => 0
  | .some _ y _ => -1 / y

lemma integral_norm_y_sq_eq_x_cube {W : WeierstrassCurve.Affine ℚ_[q]} (hI : IsIntegralCurve W)
    {x y : ℚ_[q]} (hEq : W.Equation x y) :
    (1 < ‖x‖ ∨ 1 < ‖y‖) → ‖y‖ ^ 2 = ‖x‖ ^ 3 := by
  rw [WeierstrassCurve.Affine.equation_iff] at hEq
  intro hgt
  have hxn : 0 ≤ ‖x‖ := norm_nonneg x
  have hyn : 0 ≤ ‖y‖ := norm_nonneg y
  have hLHS : ∀ (_ : 1 < ‖x‖), ‖x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆‖ = ‖x‖ ^ 3 := by
    intro hx1
    have hlt : ‖W.a₂ * x ^ 2 + W.a₄ * x + W.a₆‖ < ‖x ^ 3‖ := by
      rw [norm_pow]
      have h2 : ‖W.a₂ * x ^ 2‖ < ‖x‖ ^ 3 := by
        rw [norm_mul, norm_pow]
        calc ‖W.a₂‖ * ‖x‖ ^ 2 ≤ 1 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hI.a₂_le (sq_nonneg _)
          _ = ‖x‖ ^ 2 := one_mul _
          _ < ‖x‖ ^ 3 := pow_lt_pow_right₀ hx1 (by norm_num)
      have h4 : ‖W.a₄ * x‖ < ‖x‖ ^ 3 := by
        rw [norm_mul]
        calc ‖W.a₄‖ * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hI.a₄_le hxn
          _ = ‖x‖ ^ 1 := by ring
          _ < ‖x‖ ^ 3 := pow_lt_pow_right₀ hx1 (by norm_num)
      have h6 : ‖W.a₆‖ < ‖x‖ ^ 3 := lt_of_le_of_lt hI.a₆_le (one_lt_pow₀ hx1 (by norm_num))
      exact (padic_norm_sum_three_le _ _ _).trans_lt (max_lt (max_lt h2 h4) h6)
    rw [show x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ = x ^ 3 + (W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) by ring,
      padic_norm_add_eq_left_of_lt hlt, norm_pow]
  have hx1 : 1 < ‖x‖ := by
    rcases hgt with hx1 | hy1
    · exact hx1
    · by_contra hxle; push Not at hxle
      have hRHS_le : ‖x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆‖ ≤ 1 := by
        have h1 : ‖x ^ 3‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ hxn hxle
        have h2 : ‖W.a₂ * x ^ 2‖ ≤ 1 := by
          rw [norm_mul, norm_pow]
          exact (mul_le_mul hI.a₂_le (pow_le_one₀ hxn hxle) (sq_nonneg _) zero_le_one).trans (by norm_num)
        have h4 : ‖W.a₄ * x‖ ≤ 1 := by
          rw [norm_mul]
          exact (mul_le_mul hI.a₄_le hxle hxn zero_le_one).trans (by norm_num)
        exact (Padic.nonarchimedean _ _).trans (max_le
          ((padic_norm_sum_three_le _ _ _).trans (max_le (max_le h1 h2) h4)) hI.a₆_le)
      have hlt : ‖W.a₁ * x * y + W.a₃ * y‖ < ‖y ^ 2‖ := by
        rw [norm_pow]
        have ha1 : ‖W.a₁ * x * y‖ < ‖y‖ ^ 2 := by
          rw [norm_mul, norm_mul]
          calc ‖W.a₁‖ * ‖x‖ * ‖y‖ ≤ 1 * 1 * ‖y‖ := by gcongr; exact hI.a₁_le
            _ = ‖y‖ := by ring
            _ < ‖y‖ ^ 2 := by nlinarith
        have ha3 : ‖W.a₃ * y‖ < ‖y‖ ^ 2 := by
          rw [norm_mul]
          calc ‖W.a₃‖ * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right hI.a₃_le hyn
            _ = ‖y‖ := one_mul _
            _ < ‖y‖ ^ 2 := by nlinarith
        exact (Padic.nonarchimedean _ _).trans_lt (max_lt ha1 ha3)
      have hLHS_y : ‖y ^ 2 + W.a₁ * x * y + W.a₃ * y‖ = ‖y‖ ^ 2 := by
        rw [show y ^ 2 + W.a₁ * x * y + W.a₃ * y = y ^ 2 + (W.a₁ * x * y + W.a₃ * y) by ring,
          padic_norm_add_eq_left_of_lt hlt, norm_pow]
      have h1 : ‖y‖ ^ 2 ≤ 1 := by rw [← hLHS_y, hEq]; exact hRHS_le
      nlinarith
  have hRHS := hLHS hx1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt'
  · have h1 : ‖y ^ 2‖ < ‖x‖ ^ 3 := by rw [norm_pow]; exact hlt
    have h2 : ‖W.a₁ * x * y‖ < ‖x‖ ^ 3 := by
      rw [norm_mul, norm_mul]
      have hyx2 : ‖y‖ < ‖x‖ ^ 2 := by
        have h34 : ‖x‖ ^ 3 < ‖x‖ ^ 4 := pow_lt_pow_right₀ hx1 (by norm_num)
        have hsq' : ‖y‖ ^ 2 < (‖x‖ ^ 2) ^ 2 := by linarith
        nlinarith [sq_nonneg ‖x‖]
      calc ‖W.a₁‖ * ‖x‖ * ‖y‖ ≤ 1 * ‖x‖ * ‖y‖ := by gcongr; exact hI.a₁_le
        _ = ‖x‖ * ‖y‖ := by ring
        _ < ‖x‖ * ‖x‖ ^ 2 := mul_lt_mul_of_pos_left hyx2 (by linarith)
        _ = ‖x‖ ^ 3 := by ring
    have h3 : ‖W.a₃ * y‖ < ‖x‖ ^ 3 := by
      rw [norm_mul]
      have hyx3 : ‖y‖ < ‖x‖ ^ 3 := by
        have h13 : 1 < ‖x‖ ^ 3 := one_lt_pow₀ hx1 (by norm_num)
        nlinarith [sq_nonneg (‖x‖ ^ 3)]
      calc ‖W.a₃‖ * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right hI.a₃_le hyn
        _ = ‖y‖ := one_mul _
        _ < ‖x‖ ^ 3 := hyx3
    have htot : ‖y ^ 2 + W.a₁ * x * y + W.a₃ * y‖ < ‖x‖ ^ 3 :=
      (padic_norm_sum_three_le _ _ _).trans_lt (max_lt (max_lt h1 h2) h3)
    rw [hEq, hRHS] at htot
    exact lt_irrefl _ htot
  · have h13 : 1 < ‖x‖ ^ 3 := one_lt_pow₀ hx1 (by norm_num)
    have hy1 : 1 < ‖y‖ := by nlinarith
    have hxy : ‖x‖ < ‖y‖ := by
      have h23 : ‖x‖ ^ 2 < ‖x‖ ^ 3 := pow_lt_pow_right₀ hx1 (by norm_num)
      nlinarith
    have h1 : ‖W.a₁ * x * y‖ < ‖y‖ ^ 2 := by
      rw [norm_mul, norm_mul]
      calc ‖W.a₁‖ * ‖x‖ * ‖y‖ ≤ 1 * ‖x‖ * ‖y‖ := by gcongr; exact hI.a₁_le
        _ = ‖x‖ * ‖y‖ := by ring
        _ < ‖y‖ * ‖y‖ := mul_lt_mul_of_pos_right hxy (by linarith)
        _ = ‖y‖ ^ 2 := by ring
    have h2 : ‖W.a₃ * y‖ < ‖y‖ ^ 2 := by
      rw [norm_mul]
      calc ‖W.a₃‖ * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right hI.a₃_le hyn
        _ = ‖y‖ := one_mul _
        _ < ‖y‖ ^ 2 := by nlinarith
    have hlt' : ‖W.a₁ * x * y + W.a₃ * y‖ < ‖y ^ 2‖ := by
      rw [norm_pow]; exact (Padic.nonarchimedean _ _).trans_lt (max_lt h1 h2)
    have hLHS_y : ‖y ^ 2 + W.a₁ * x * y + W.a₃ * y‖ = ‖y‖ ^ 2 := by
      rw [show y ^ 2 + W.a₁ * x * y + W.a₃ * y = y ^ 2 + (W.a₁ * x * y + W.a₃ * y) by ring,
        padic_norm_add_eq_left_of_lt hlt', norm_pow]
    rw [hEq, hRHS] at hLHS_y
    linarith

lemma padic_norm_ge_q2_of_gt_one {x : ℚ_[q]} (hx : 1 < ‖x‖) : (q : ℝ) ≤ ‖x‖ := by
  have hx0 : x ≠ 0 := by intro h; rw [h, norm_zero] at hx; linarith
  rw [Padic.norm_eq_zpow_neg_valuation hx0] at hx ⊢
  have hq1 : (1 : ℝ) < (q : ℝ) := by linarith [padic_q_ge_two (q := q)]
  have hv_neg : x.valuation < 0 := by
    by_contra hv; push Not at hv
    have : ((q : ℝ) ^ (-x.valuation)) ≤ 1 := by
      calc (q : ℝ) ^ (-x.valuation) ≤ (q : ℝ) ^ (0 : ℤ) :=
            zpow_le_zpow_right₀ hq1.le (by omega)
        _ = 1 := zpow_zero _
    linarith
  calc (q : ℝ) = (q : ℝ) ^ (1 : ℤ) := (zpow_one _).symm
    _ ≤ (q : ℝ) ^ (-x.valuation) := zpow_le_zpow_right₀ hq1.le (by omega)

lemma padic_norm_outside_E2 {W : WeierstrassCurve.Affine ℚ_[q]} (hI : IsIntegralCurve W)
    {x y : ℚ_[q]} (h : W.Nonsingular x y) (hnot : ¬ inE2 W (.some x y h)) :
    ‖x‖ ≤ (q : ℝ) ^ 2 ∧ ‖y‖ ≤ (q : ℝ) ^ 3 := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by linarith [padic_q_ge_two (q := q)]
  have hqp : (0 : ℝ) < (q : ℝ) := padic_q_pos
  by_cases hgt : 1 < ‖x‖ ∨ 1 < ‖y‖
  · have hsq := integral_norm_y_sq_eq_x_cube hI h.1 hgt
    have hx0 : x ≠ 0 := by
      intro hx0; subst hx0; simp only [norm_zero, zero_pow (by norm_num : 3 ≠ 0)] at hsq hgt
      rcases hgt with h1 | h2
      · linarith
      · nlinarith
    have hy0 : y ≠ 0 := by
      intro hy0; subst hy0; simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0)] at hsq hgt
      rcases hgt with h1 | h2
      · have : (1 : ℝ) < ‖x‖ ^ 3 := one_lt_pow₀ h1 (by norm_num); linarith
      · linarith
    have hval : 2 * y.valuation = 3 * x.valuation := by
      rw [Padic.norm_eq_zpow_neg_valuation hx0, Padic.norm_eq_zpow_neg_valuation hy0] at hsq
      have h1 : (q : ℝ) ^ (-(2 * y.valuation)) = (q : ℝ) ^ (-(3 * x.valuation)) := by
        calc (q : ℝ) ^ (-(2 * y.valuation)) = ((q : ℝ) ^ (-y.valuation)) ^ (2 : ℕ) := by
              rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
          _ = ((q : ℝ) ^ (-x.valuation)) ^ (3 : ℕ) := hsq
          _ = (q : ℝ) ^ (-(3 * x.valuation)) := by
              rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
      have hinj := zpow_right_strictMono₀ hq1 |>.injective h1
      omega
    have hx_le : -4 < x.valuation := by
      by_contra hle; push Not at hle
      have hy_le : y.valuation ≤ -6 := by omega
      apply hnot
      refine ⟨?_, ?_⟩
      · rw [Padic.norm_eq_zpow_neg_valuation hx0]
        calc (q : ℝ) ^ 4 = (q : ℝ) ^ (4 : ℤ) := (zpow_natCast _ _).symm
          _ ≤ (q : ℝ) ^ (-x.valuation) := zpow_le_zpow_right₀ hq1.le (by omega)
      · rw [Padic.norm_eq_zpow_neg_valuation hy0]
        calc (q : ℝ) ^ 6 = (q : ℝ) ^ (6 : ℤ) := (zpow_natCast _ _).symm
          _ ≤ (q : ℝ) ^ (-y.valuation) := zpow_le_zpow_right₀ hq1.le (by omega)
    have hx_ge : -2 ≤ x.valuation := by omega
    have hy_ge : -3 ≤ y.valuation := by omega
    refine ⟨?_, ?_⟩
    · rw [Padic.norm_eq_zpow_neg_valuation hx0]
      calc (q : ℝ) ^ (-x.valuation) ≤ (q : ℝ) ^ (2 : ℤ) := zpow_le_zpow_right₀ hq1.le (by omega)
        _ = (q : ℝ) ^ 2 := zpow_natCast _ _
    · rw [Padic.norm_eq_zpow_neg_valuation hy0]
      calc (q : ℝ) ^ (-y.valuation) ≤ (q : ℝ) ^ (3 : ℤ) := zpow_le_zpow_right₀ hq1.le (by omega)
        _ = (q : ℝ) ^ 3 := zpow_natCast _ _
  · push Not at hgt
    exact ⟨hgt.1.trans (one_le_pow₀ hq1.le), hgt.2.trans (one_le_pow₀ hq1.le)⟩

lemma inE2_coords {W : WeierstrassCurve.Affine ℚ_[q]} (hI : IsIntegralCurve W)
    {x y : ℚ_[q]} (h : W.Nonsingular x y) (hE : inE2 W (.some x y h)) :
    let z := -x / y
    let w := -1 / y
    z ≠ 0 ∧ w ≠ 0 ∧ ‖z‖ ≤ ((q : ℝ) ^ 2)⁻¹ ∧ ‖w‖ = ‖z‖ ^ 3 ∧ w = stepW W z w ∧
    x = z / w ∧ y = -1 / w := by
  have hqp : (0 : ℝ) < (q : ℝ) := padic_q_pos
  have hq1 : (1 : ℝ) < (q : ℝ) := by linarith [padic_q_ge_two (q := q)]
  have hx1 : 1 < ‖x‖ := lt_of_lt_of_le (one_lt_pow₀ hq1 (by norm_num)) hE.1
  have hy1 : 1 < ‖y‖ := lt_of_lt_of_le (one_lt_pow₀ hq1 (by norm_num)) hE.2
  have hx0 : x ≠ 0 := by intro hx0; rw [hx0, norm_zero] at hx1; linarith
  have hy0 : y ≠ 0 := by intro hy0; rw [hy0, norm_zero] at hy1; linarith
  have hsq := integral_norm_y_sq_eq_x_cube hI h.1 (Or.inl hx1)
  have hz0 : -x / y ≠ 0 := div_ne_zero (neg_ne_zero.mpr hx0) hy0
  have hw0 : -1 / y ≠ 0 := div_ne_zero (by norm_num) hy0
  have hx_eq : x = (-x / y) / (-1 / y) := by field_simp [hy0]
  have hy_eq : y = -1 / (-1 / y) := by field_simp [hy0]
  have hfix : -1 / y = stepW W (-x / y) (-1 / y) := by
    rw [← weierstrass_eq_iff_stepW W hw0, ← hx_eq, ← hy_eq]
    exact h.1
  have hnorm_w : ‖-1 / y‖ = ‖-x / y‖ ^ 3 := by
    rw [norm_div, norm_neg, norm_one, norm_div, norm_neg, div_pow]
    have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hEq : 1 * ‖y‖ ^ 3 = ‖x‖ ^ 3 * ‖y‖ := by
      calc 1 * ‖y‖ ^ 3 = ‖y‖ ^ 2 * ‖y‖ := by ring
        _ = ‖x‖ ^ 3 * ‖y‖ := by rw [hsq]
    field_simp [hyn.ne']
    linarith
  have hnorm_z : ‖-x / y‖ ≤ ((q : ℝ) ^ 2)⁻¹ := by
    have h1 : ‖-x / y‖ ^ 3 ≤ (((q : ℝ) ^ 2)⁻¹) ^ 3 := by
      rw [← hnorm_w, norm_div, norm_neg, norm_one, one_div]
      calc ‖y‖⁻¹ ≤ ((q : ℝ) ^ 6)⁻¹ := inv_anti₀ (by positivity) hE.2
        _ = (((q : ℝ) ^ 2)⁻¹) ^ 3 := by rw [inv_pow]; congr 1; ring
    by_contra hlt; push Not at hlt
    have := pow_lt_pow_left₀ hlt q_inv_sq_pos.le (by norm_num : 3 ≠ 0)
    linarith
  exact ⟨hz0, hw0, hnorm_z, hnorm_w, hfix, hx_eq, hy_eq⟩

lemma zCoord_le_of_inE2 {W : WeierstrassCurve.Affine ℚ_[q]} (hI : IsIntegralCurve W)
    {P : W.Point} (hP : inE2 W P) : ‖zCoord W P‖ ≤ ((q : ℝ) ^ 2)⁻¹ := by
  cases P with
  | zero => simp [zCoord]
  | some x y h => exact (inE2_coords hI h hP).2.2.1

lemma zCoord_eq_zero_iff {W : WeierstrassCurve.Affine ℚ_[q]} (hI : IsIntegralCurve W)
    {P : W.Point} (hP : inE2 W P) : zCoord W P = 0 ↔ P = 0 := by
  cases P with
  | zero => simp [zCoord, WeierstrassCurve.Affine.Point.zero_def]
  | some x y h =>
    have hc := inE2_coords hI h hP
    simp [zCoord, hc.1, WeierstrassCurve.Affine.Point.some_ne_zero]

lemma zCoord_injective_on_E2 {W : WeierstrassCurve.Affine ℚ_[q]} (hI : IsIntegralCurve W)
    {P₁ P₂ : W.Point} (h₁ : inE2 W P₁) (h₂ : inE2 W P₂) (hz : zCoord W P₁ = zCoord W P₂) :
    P₁ = P₂ := by
  cases P₁ with
  | zero =>
    have : zCoord W P₂ = 0 := by simpa [zCoord] using hz.symm
    exact ((zCoord_eq_zero_iff hI h₂).mp this).symm
  | some x₁ y₁ hns₁ =>
    cases P₂ with
    | zero =>
      have : zCoord W (.some x₁ y₁ hns₁) = 0 := by simpa [zCoord] using hz
      exact False.elim ((WeierstrassCurve.Affine.Point.some_ne_zero hns₁)
        ((zCoord_eq_zero_iff hI h₁).mp this))
    | some x₂ y₂ hns₂ =>
      have c1 := inE2_coords hI hns₁ h₁
      have c2 := inE2_coords hI hns₂ h₂
      have hz' : -x₁ / y₁ = -x₂ / y₂ := hz
      obtain ⟨w₀, _, huniq⟩ := exists_unique_lutzW hI c1.2.2.1
      have hw1 : -1 / y₁ = w₀ := huniq (-1 / y₁) ⟨c1.2.2.2.1.le, c1.2.2.2.2.1⟩
      have hw2 : -1 / y₂ = w₀ := huniq (-1 / y₂) ⟨by rw [hz']; exact c2.2.2.2.1.le, by rw [hz']; exact c2.2.2.2.2.1⟩
      have hw_eq : -1 / y₁ = -1 / y₂ := hw1.trans hw2.symm
      have hx_eq : x₁ = x₂ := by rw [c1.2.2.2.2.2.1, c2.2.2.2.2.2.1, hz', hw_eq]
      have hy_eq : y₁ = y₂ := by rw [c1.2.2.2.2.2.2, c2.2.2.2.2.2.2, hw_eq]
      exact (WeierstrassCurve.Affine.Point.some.injEq ..).mpr ⟨hx_eq, hy_eq⟩

lemma inE2_of_stepW {W : WeierstrassCurve.Affine ℚ_[q]} [W.IsElliptic]
    {z w : ℚ_[q]} (hz0 : z ≠ 0) (hz : ‖z‖ ≤ ((q : ℝ) ^ 2)⁻¹)
    (hw_norm : ‖w‖ = ‖z‖ ^ 3) (hfix : w = stepW W z w) :
    ∃ (h : W.Nonsingular (z / w) (-1 / w)),
      inE2 W (.some (z / w) (-1 / w) h) ∧
      zCoord W (.some (z / w) (-1 / w) h) = z ∧
      wCoord W (.some (z / w) (-1 / w) h) = w := by
  have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hw0 : w ≠ 0 := by intro h0; rw [h0, norm_zero] at hw_norm; nlinarith [pow_pos hzp 3]
  have hEq : W.Equation (z / w) (-1 / w) := (weierstrass_eq_iff_stepW W hw0).mpr hfix
  have hns : W.Nonsingular (z / w) (-1 / w) := W.equation_iff_nonsingular.mp hEq
  refine ⟨hns, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [norm_div, hw_norm]
    have h1 : ‖z‖ / ‖z‖ ^ 3 = (‖z‖ ^ 2)⁻¹ := by field_simp [hzp.ne']
    rw [h1]
    have h2 : ‖z‖ ^ 2 ≤ ((q : ℝ) ^ 4)⁻¹ := by
      calc ‖z‖ ^ 2 ≤ (((q : ℝ) ^ 2)⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz 2
        _ = ((q : ℝ) ^ 4)⁻¹ := by rw [inv_pow]; congr 1; ring
    have h3 := inv_anti₀ (sq_pos_of_pos hzp) h2
    simpa [inv_inv] using h3
  · rw [norm_div, norm_neg, norm_one, one_div, hw_norm]
    have h2 : ‖z‖ ^ 3 ≤ ((q : ℝ) ^ 6)⁻¹ := by
      calc ‖z‖ ^ 3 ≤ (((q : ℝ) ^ 2)⁻¹) ^ 3 := pow_le_pow_left₀ (norm_nonneg z) hz 3
        _ = ((q : ℝ) ^ 6)⁻¹ := by rw [inv_pow]; congr 1; ring
    have h3 := inv_anti₀ (pow_pos hzp 3) h2
    simpa [inv_inv] using h3
  · simp only [zCoord]; field_simp [hw0]
  · simp only [wCoord]; field_simp [hw0]

/-- Construct the unique point in E_2 with given z-coordinate ||z|| <= q^{-2}. -/
noncomputable def lutzPt {W : WeierstrassCurve.Affine ℚ_[q]} [W.IsElliptic] (hI : IsIntegralCurve W)
    (z : ℚ_[q]) (hz : ‖z‖ ≤ ((q : ℝ) ^ 2)⁻¹) : W.Point :=
  if hz0 : z = 0 then 0
  else
    let hw := exists_unique_lutzW hI hz
    let w := hw.choose
    let hwn := norm_lutzW_eq hI hz hw.choose_spec.1.1 hw.choose_spec.1.2
    let h := (inE2_of_stepW hz0 hz hwn hw.choose_spec.1.2).choose
    .some (z / w) (-1 / w) h

lemma lutzPt_inE2 {W : WeierstrassCurve.Affine ℚ_[q]} [W.IsElliptic] (hI : IsIntegralCurve W)
    (z : ℚ_[q]) (hz : ‖z‖ ≤ ((q : ℝ) ^ 2)⁻¹) : inE2 W (lutzPt hI z hz) := by
  unfold lutzPt
  split_ifs with hz0
  · trivial
  · exact (inE2_of_stepW hz0 hz
      (norm_lutzW_eq hI hz (exists_unique_lutzW hI hz).choose_spec.1.1
        (exists_unique_lutzW hI hz).choose_spec.1.2)
      (exists_unique_lutzW hI hz).choose_spec.1.2).choose_spec.1

lemma zCoord_lutzPt {W : WeierstrassCurve.Affine ℚ_[q]} [W.IsElliptic] (hI : IsIntegralCurve W)
    (z : ℚ_[q]) (hz : ‖z‖ ≤ ((q : ℝ) ^ 2)⁻¹) : zCoord W (lutzPt hI z hz) = z := by
  unfold lutzPt
  split_ifs with hz0
  · simp [zCoord, hz0]
  · exact (inE2_of_stepW hz0 hz
      (norm_lutzW_eq hI hz (exists_unique_lutzW hI hz).choose_spec.1.1
        (exists_unique_lutzW hI hz).choose_spec.1.2)
      (exists_unique_lutzW hI hz).choose_spec.1.2).choose_spec.2.1

lemma lutzPt_zCoord {W : WeierstrassCurve.Affine ℚ_[q]} [W.IsElliptic] (hI : IsIntegralCurve W)
    {P : W.Point} (hP : inE2 W P) :
    lutzPt hI (zCoord W P) (zCoord_le_of_inE2 hI hP) = P :=
  zCoord_injective_on_E2 hI (lutzPt_inE2 hI _ _) hP (zCoord_lutzPt hI _ _)

lemma inE2_neg {W : WeierstrassCurve.Affine ℚ_[q]} (hI : IsIntegralCurve W)
    {P : W.Point} (hP : inE2 W P) :
    inE2 W (-P) ∧ ‖zCoord W (-P) + zCoord W P‖ ≤ ‖zCoord W P‖ ^ 2 := by
  cases P with
  | zero =>
    rw [← WeierstrassCurve.Affine.Point.zero_def, neg_zero]
    simp [inE2, zCoord]
  | some x y h =>
    have hc := inE2_coords hI h hP
    set z := -x / y
    set w := -1 / y
    have hz1 : ‖z‖ ≤ 1 := hc.2.2.1.trans q_inv_sq_lt_one.le
    have hzn : 0 ≤ ‖z‖ := norm_nonneg z
    have hw_le_z : ‖w‖ ≤ ‖z‖ := by
      rw [hc.2.2.2.1]
      simpa using pow_le_pow_of_le_one hzn hz1 (m := 1) (by norm_num : 1 ≤ 3)
    have herr : ‖W.a₁ * z + W.a₃ * w‖ ≤ ‖z‖ := by
      have h1 : ‖W.a₁ * z‖ ≤ ‖z‖ := by
        rw [norm_mul]; exact (mul_le_mul_of_nonneg_right hI.a₁_le hzn).trans (by ring_nf; rfl)
      have h3 : ‖W.a₃ * w‖ ≤ ‖z‖ := by
        rw [norm_mul]; exact (mul_le_mul hI.a₃_le hw_le_z (norm_nonneg w) zero_le_one).trans (by ring_nf; rfl)
      exact (Padic.nonarchimedean _ _).trans (max_le h1 h3)
    have herr_lt1 : ‖W.a₁ * z + W.a₃ * w‖ < 1 := lt_of_le_of_lt herr (hc.2.2.1.trans_lt q_inv_sq_lt_one)
    have hden_norm : ‖1 - W.a₁ * z - W.a₃ * w‖ = 1 := by
      have hsub : 1 - W.a₁ * z - W.a₃ * w = 1 + (-(W.a₁ * z + W.a₃ * w)) := by ring
      rw [hsub]
      have hlt : ‖-(W.a₁ * z + W.a₃ * w)‖ < ‖(1 : ℚ_[q])‖ := by
        rw [norm_neg, norm_one]; exact herr_lt1
      simpa using padic_norm_add_eq_left_of_lt hlt
    have hden_ne : 1 - W.a₁ * z - W.a₃ * w ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hden_norm; norm_num at hden_norm
    have hyneg_eq : W.negY x y = (1 - W.a₁ * z - W.a₃ * w) / w := by
      simp only [WeierstrassCurve.Affine.negY]
      rw [hc.2.2.2.2.2.1, hc.2.2.2.2.2.2]
      field_simp [hc.2.1]
    have hyn_norm : ‖W.negY x y‖ = ‖y‖ := by
      rw [hyneg_eq, norm_div, hden_norm, one_div]
      have : ‖w‖ = ‖y‖⁻¹ := by simp [w, norm_div, one_div]
      rw [this, inv_inv]
    refine ⟨⟨hP.1, by rw [hyn_norm]; exact hP.2⟩, ?_⟩
    simp only [WeierstrassCurve.Affine.Point.neg_some, zCoord]
    have hzneg_eq : -x / W.negY x y = -z / (1 - W.a₁ * z - W.a₃ * w) := by
      rw [hyneg_eq, hc.2.2.2.2.2.1]
      field_simp [hc.2.1, hden_ne]
    rw [hzneg_eq]
    have hsum : -z / (1 - W.a₁ * z - W.a₃ * w) + z =
        -z * (W.a₁ * z + W.a₃ * w) / (1 - W.a₁ * z - W.a₃ * w) := by
      rw [eq_div_iff hden_ne, add_mul, div_mul_cancel₀ _ hden_ne]
      ring
    rw [hsum, norm_div, hden_norm, div_one, norm_mul, norm_neg]
    calc ‖z‖ * ‖W.a₁ * z + W.a₃ * w‖ ≤ ‖z‖ * ‖z‖ := mul_le_mul_of_nonneg_left herr hzn
      _ = ‖z‖ ^ 2 := (sq _).symm

lemma inE2_add_line {W : WeierstrassCurve.Affine ℚ_[q]} (hI : IsIntegralCurve W)
    {x₁ y₁ x₂ y₂ : ℚ_[q]} {hns₁ : W.Nonsingular x₁ y₁} {hns₂ : W.Nonsingular x₂ y₂}
    (h₁ : inE2 W (.some x₁ y₁ hns₁)) (h₂ : inE2 W (.some x₂ y₂ hns₂))
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W.negY x₂ y₂)) :
    let z₁ := -x₁ / y₁
    let w₁ := -1 / y₁
    let z₂ := -x₂ / y₂
    let w₂ := -1 / y₂
    let M := max ‖z₁‖ ‖z₂‖
    ∃ lam nu : ℚ_[q],
      ‖lam‖ ≤ M ^ 2 ∧ ‖nu‖ ≤ M ^ 3 ∧ nu ≠ 0 ∧
      w₁ = lam * z₁ + nu ∧ w₂ = lam * z₂ + nu ∧
      W.slope x₁ x₂ y₁ y₂ = lam / nu ∧
      (z₁ = z₂ →
        lam * (1 - W.a₁ * z₂ - W.a₂ * z₂ ^ 2 - W.a₃ * (w₁ + w₂) -
          W.a₄ * z₂ * (w₁ + w₂) - W.a₆ * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)) =
        z₂ ^ 2 + z₂ * z₁ + z₁ ^ 2 + W.a₁ * w₁ + W.a₂ * (z₂ + z₁) * w₁ + W.a₄ * w₁ ^ 2) := by
  have c1 := inE2_coords hI hns₁ h₁
  have c2 := inE2_coords hI hns₂ h₂
  set z₁ := -x₁ / y₁
  set w₁ := -1 / y₁
  set z₂ := -x₂ / y₂
  set w₂ := -1 / y₂
  set M : ℝ := max ‖z₁‖ ‖z₂‖
  have hz1M : ‖z₁‖ ≤ M := le_max_left _ _
  have hz2M : ‖z₂‖ ≤ M := le_max_right _ _
  have hM_le : M ≤ ((q : ℝ) ^ 2)⁻¹ := max_le c1.2.2.1 c2.2.2.1
  have hM1 : M ≤ 1 := hM_le.trans q_inv_sq_lt_one.le
  have hMn : 0 ≤ M := le_trans (norm_nonneg z₁) hz1M
  have hw1M : ‖w₁‖ ≤ M ^ 3 := by rw [c1.2.2.2.1]; exact pow_le_pow_left₀ (norm_nonneg _) hz1M 3
  have hw2M : ‖w₂‖ ≤ M ^ 3 := by rw [c2.2.2.2.1]; exact pow_le_pow_left₀ (norm_nonneg _) hz2M 3
  have hM3_le_M : M ^ 3 ≤ M := by
    calc M ^ 3 = M * M ^ 2 := by ring
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hMn hM1) hMn
      _ = M := mul_one _
  have hM3_le_M2 : M ^ 3 ≤ M ^ 2 := by
    calc M ^ 3 = M ^ 2 * M := by ring
      _ ≤ M ^ 2 * 1 := mul_le_mul_of_nonneg_left hM1 (sq_nonneg M)
      _ = M ^ 2 := mul_one _
  have hw1_1 : ‖w₁‖ ≤ 1 := hw1M.trans (pow_le_one₀ hMn hM1)
  have hw2_1 : ‖w₂‖ ≤ 1 := hw2M.trans (pow_le_one₀ hMn hM1)
  let Nlam : ℚ_[q] := z₂ ^ 2 + z₂ * z₁ + z₁ ^ 2 + W.a₁ * w₁ +
    W.a₂ * (z₂ + z₁) * w₁ + W.a₄ * w₁ ^ 2
  let Dlam : ℚ_[q] := 1 - W.a₁ * z₂ - W.a₂ * z₂ ^ 2 - W.a₃ * (w₁ + w₂) -
    W.a₄ * z₂ * (w₁ + w₂) - W.a₆ * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)
  have hDlam_norm : ‖Dlam‖ = 1 := by
    have hsub : Dlam = 1 + (-(W.a₁ * z₂ + W.a₂ * z₂ ^ 2 + W.a₃ * (w₁ + w₂) +
        W.a₄ * z₂ * (w₁ + w₂) + W.a₆ * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2))) := by
      simp only [Dlam]; ring
    rw [hsub]
    have h12 : ‖w₁ + w₂‖ ≤ M := (Padic.nonarchimedean w₁ w₂).trans
      (max_le (hw1M.trans hM3_le_M) (hw2M.trans hM3_le_M))
    have ha1 : ‖W.a₁ * z₂‖ ≤ M := by
      rw [norm_mul]; exact (mul_le_mul hI.a₁_le hz2M (norm_nonneg _) zero_le_one).trans (by ring_nf; rfl)
    have ha2 : ‖W.a₂ * z₂ ^ 2‖ ≤ M := by
      rw [norm_mul, norm_pow]; nlinarith [hI.a₂_le, norm_nonneg W.a₂, norm_nonneg z₂]
    have ha3 : ‖W.a₃ * (w₁ + w₂)‖ ≤ M := by
      rw [norm_mul]; exact (mul_le_mul hI.a₃_le h12 (norm_nonneg _) zero_le_one).trans (by ring_nf; rfl)
    have ha4 : ‖W.a₄ * z₂ * (w₁ + w₂)‖ ≤ M := by
      rw [norm_mul, norm_mul]
      calc ‖W.a₄‖ * ‖z₂‖ * ‖w₁ + w₂‖ ≤ 1 * M * 1 := by
            gcongr; exact hI.a₄_le; exact h12.trans hM1
        _ = M := by ring
    have ha6 : ‖W.a₆ * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)‖ ≤ M := by
      rw [norm_mul]
      have hw1M' : ‖w₁‖ ≤ M := hw1M.trans hM3_le_M
      have hw2M' : ‖w₂‖ ≤ M := hw2M.trans hM3_le_M
      have hq1 : ‖w₁ ^ 2‖ ≤ M := by rw [norm_pow]; nlinarith [norm_nonneg w₁]
      have hq2 : ‖w₁ * w₂‖ ≤ M := by rw [norm_mul]; nlinarith [norm_nonneg w₁, norm_nonneg w₂]
      have hq3 : ‖w₂ ^ 2‖ ≤ M := by rw [norm_pow]; nlinarith [norm_nonneg w₂]
      have hs := (padic_norm_sum_three_le _ _ _).trans (max_le (max_le hq1 hq2) hq3)
      exact (mul_le_mul hI.a₆_le hs (norm_nonneg _) zero_le_one).trans (by ring_nf; rfl)
    have htot : ‖-(W.a₁ * z₂ + W.a₂ * z₂ ^ 2 + W.a₃ * (w₁ + w₂) +
        W.a₄ * z₂ * (w₁ + w₂) + W.a₆ * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2))‖ < ‖(1 : ℚ_[q])‖ := by
      rw [norm_neg, norm_one]
      have hle : ‖W.a₁ * z₂ + W.a₂ * z₂ ^ 2 + W.a₃ * (w₁ + w₂) +
          W.a₄ * z₂ * (w₁ + w₂) + W.a₆ * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)‖ ≤ M := by
        refine (Padic.nonarchimedean _ _).trans (max_le ?_ ha6)
        refine (Padic.nonarchimedean _ _).trans (max_le ?_ ha4)
        refine (Padic.nonarchimedean _ _).trans (max_le ?_ ha3)
        exact (Padic.nonarchimedean _ _).trans (max_le ha1 ha2)
      exact lt_of_le_of_lt hle (hM_le.trans_lt q_inv_sq_lt_one)
    simpa using padic_norm_add_eq_left_of_lt htot
  have hDlam_ne : Dlam ≠ 0 := by intro h0; rw [h0, norm_zero] at hDlam_norm; norm_num at hDlam_norm
  let lam : ℚ_[q] := Nlam / Dlam
  let nu : ℚ_[q] := w₁ - lam * z₁
  have hlam_norm : ‖lam‖ ≤ M ^ 2 := by
    rw [norm_div, hDlam_norm, div_one]
    have hb1 : ‖z₂ ^ 2‖ ≤ M ^ 2 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hz2M 2
    have hb2 : ‖z₂ * z₁‖ ≤ M ^ 2 := by rw [norm_mul, sq]; exact mul_le_mul hz2M hz1M (norm_nonneg _) hMn
    have hb3 : ‖z₁ ^ 2‖ ≤ M ^ 2 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hz1M 2
    have hw1M2 : ‖w₁‖ ≤ M ^ 2 := hw1M.trans hM3_le_M2
    have hb4 : ‖W.a₁ * w₁‖ ≤ M ^ 2 := by
      rw [norm_mul]; exact (mul_le_mul hI.a₁_le hw1M2 (norm_nonneg _) zero_le_one).trans (by ring_nf; rfl)
    have hb5 : ‖W.a₂ * (z₂ + z₁) * w₁‖ ≤ M ^ 2 := by
      rw [norm_mul, norm_mul]
      have hz12 : ‖z₂ + z₁‖ ≤ 1 := (Padic.nonarchimedean z₂ z₁).trans (max_le (hz2M.trans hM1) (hz1M.trans hM1))
      calc ‖W.a₂‖ * ‖z₂ + z₁‖ * ‖w₁‖ ≤ 1 * 1 * M ^ 2 := by gcongr; exact hI.a₂_le
        _ = M ^ 2 := by ring
    have hb6 : ‖W.a₄ * w₁ ^ 2‖ ≤ M ^ 2 := by
      rw [norm_mul, norm_pow]; nlinarith [hI.a₄_le, norm_nonneg W.a₄, norm_nonneg w₁]
    unfold Nlam
    refine (Padic.nonarchimedean _ _).trans (max_le ?_ hb6)
    refine (Padic.nonarchimedean _ _).trans (max_le ?_ hb5)
    refine (Padic.nonarchimedean _ _).trans (max_le ?_ hb4)
    exact (padic_norm_sum_three_le _ _ _).trans (max_le (max_le hb1 hb2) hb3)
  have hnu_norm : ‖nu‖ ≤ M ^ 3 := by
    refine (padic_norm_sub_le w₁ (lam * z₁)).trans (max_le hw1M ?_)
    rw [norm_mul]
    calc ‖lam‖ * ‖z₁‖ ≤ M ^ 2 * M := mul_le_mul hlam_norm hz1M (norm_nonneg _) (sq_nonneg M)
      _ = M ^ 3 := by ring
  have hw1_line : w₁ = lam * z₁ + nu := by simp only [nu]; ring
  have hw2_line : w₂ = lam * z₂ + nu := by
    have hsub : (w₂ - w₁) * Dlam = (z₂ - z₁) * Nlam := by
      have h1 := c1.2.2.2.2.1
      have h2 := c2.2.2.2.2.1
      unfold stepW at h1 h2
      unfold Dlam Nlam
      linear_combination h2 - h1
    have : w₂ - w₁ = lam * (z₂ - z₁) := by
      simp only [lam]; field_simp [hDlam_ne]; linear_combination hsub
    linear_combination this + hw1_line
  have hnu_ne : nu ≠ 0 := by
    intro hnu0
    have hw1z : w₁ = lam * z₁ := by linear_combination hw1_line + hnu0
    have hw2z : w₂ = lam * z₂ := by linear_combination hw2_line + hnu0
    have hlam0 : lam ≠ 0 := by intro h0; rw [h0, zero_mul] at hw1z; exact c1.2.1 hw1z
    have hx_eq : x₁ = x₂ := by
      rw [c1.2.2.2.2.2.1, c2.2.2.2.2.2.1, hw1z, hw2z]
      field_simp [c1.1, c2.1, hlam0]
    by_cases hz_eq : z₁ = z₂
    · have hw_eq : w₁ = w₂ := by rw [hw1z, hw2z, hz_eq]
      have hy_eq : y₁ = y₂ := by rw [c1.2.2.2.2.2.2, c2.2.2.2.2.2.2, hw_eq]
      have hDN : Dlam * w₁ = Nlam * z₁ := by
        have : lam * z₁ = w₁ := hw1z.symm
        simp only [lam] at this
        field_simp [hDlam_ne] at this
        linear_combination -this
      have hstep1 := c1.2.2.2.2.1
      unfold stepW at hstep1
      have h2y : w₁ * (2 - W.a₁ * z₁ - W.a₃ * w₁) = 0 := by
        unfold Dlam Nlam at hDN
        rw [← hz_eq, ← hw_eq] at hDN
        linear_combination -hDN + 3 * hstep1
      have h2y' : 2 - W.a₁ * z₁ - W.a₃ * w₁ = 0 :=
        (mul_eq_zero.mp h2y).resolve_left c1.2.1
      have hyneg : y₁ = W.negY x₂ y₂ := by
        rw [← hx_eq, ← hy_eq, WeierstrassCurve.Affine.negY, c1.2.2.2.2.2.1, c1.2.2.2.2.2.2]
        field_simp [c1.2.1]
        linear_combination -h2y'
      exact hxy ⟨hx_eq, hyneg⟩
    · have hy_ne : y₁ ≠ y₂ := by
        intro hy_eq; apply hz_eq; simp [z₁, z₂, hx_eq, hy_eq]
      have hy_or := WeierstrassCurve.Affine.Y_eq_of_X_eq hns₁.1 hns₂.1 hx_eq
      exact hxy ⟨hx_eq, hy_or.resolve_left hy_ne⟩
  have hslope_eq : W.slope x₁ x₂ y₁ y₂ = lam / nu := by
    by_cases hx_eq : x₁ = x₂
    · have hy_ne : y₁ ≠ W.negY x₂ y₂ := fun hy => hxy ⟨hx_eq, hy⟩
      have hy_eq : y₁ = y₂ := WeierstrassCurve.Affine.Y_eq_of_Y_ne hns₁.1 hns₂.1 hx_eq hy_ne
      subst hx_eq; subst hy_eq
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne]
      have hden_ne : y₁ - W.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hy_ne
      have hstep1 := c1.2.2.2.2.1
      unfold stepW at hstep1
      have hnu_id : Dlam * nu = -w₁ * (2 - W.a₁ * z₁ - W.a₃ * w₁) := by
        have h1 : Dlam * nu = Dlam * w₁ - Nlam * z₁ := by
          simp only [nu, lam]; field_simp [hDlam_ne]
        rw [h1]
        have hz21 : z₂ = z₁ := rfl
        have hw21 : w₂ = w₁ := rfl
        unfold Dlam Nlam
        rw [hz21, hw21]
        linear_combination 3 * hstep1
      have htan_id : Nlam = w₁ ^ 2 * (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁) := by
        have hz21 : z₂ = z₁ := rfl
        unfold Nlam
        rw [hz21, c1.2.2.2.2.2.1, c1.2.2.2.2.2.2]
        field_simp [c1.2.1]
        ring
      have hden_id : y₁ - W.negY x₁ y₁ = -(2 - W.a₁ * z₁ - W.a₃ * w₁) / w₁ := by
        simp only [WeierstrassCurve.Affine.negY]
        rw [c1.2.2.2.2.2.1, c1.2.2.2.2.2.2]
        field_simp [c1.2.1]; ring
      have hDlam_nu : Dlam * nu = w₁ ^ 2 * (y₁ - W.negY x₁ y₁) := by
        rw [hnu_id, hden_id]; field_simp [c1.2.1]
      simp only [lam]
      rw [div_div, hDlam_nu, htan_id]
      field_simp [c1.2.1, hden_ne]
    · rw [WeierstrassCurve.Affine.slope_of_X_ne hx_eq]
      have h1 : y₁ - y₂ = lam * (z₁ - z₂) / (w₁ * w₂) := by
        rw [c1.2.2.2.2.2.2, c2.2.2.2.2.2.2]
        field_simp [c1.2.1, c2.2.1]
        linear_combination hw1_line - hw2_line
      have h2 : x₁ - x₂ = nu * (z₁ - z₂) / (w₁ * w₂) := by
        rw [c1.2.2.2.2.2.1, c2.2.2.2.2.2.1]
        field_simp [c1.2.1, c2.2.1]
        linear_combination z₁ * hw2_line - z₂ * hw1_line
      have hz_ne : z₁ - z₂ ≠ 0 := by
        intro h0; apply hx_eq; rw [sub_eq_zero] at h0
        have : x₁ - x₂ = 0 := by rw [h2, h0, sub_self, mul_zero, zero_div]
        exact sub_eq_zero.mp this
      rw [h1, h2]
      field_simp [c1.2.1, c2.2.1, hnu_ne, hz_ne]
  refine ⟨lam, nu, hlam_norm, hnu_norm, hnu_ne, hw1_line, hw2_line, hslope_eq, ?_⟩
  intro _
  simp only [lam]
  exact div_mul_cancel₀ Nlam hDlam_ne

lemma norm_w_eq_z_cube_of_stepW {W : WeierstrassCurve.Affine ℚ_[q]} (hI : IsIntegralCurve W)
    {z w : ℚ_[q]} (hw_ne : w ≠ 0) (hz : ‖z‖ ≤ ((q : ℝ) ^ 2)⁻¹) (hw : ‖w‖ ≤ ((q : ℝ) ^ 2)⁻¹)
    (hfix : w = stepW W z w) : ‖w‖ = ‖z‖ ^ 3 := by
  have hdiff : w - z ^ 3 =
      w * (W.a₁ * z + W.a₂ * z ^ 2 + W.a₃ * w + W.a₄ * z * w + W.a₆ * w ^ 2) := by
    unfold stepW at hfix; linear_combination hfix
  have hz1 : ‖z‖ ≤ 1 := hz.trans q_inv_sq_lt_one.le
  have hw1 : ‖w‖ ≤ 1 := hw.trans q_inv_sq_lt_one.le
  have g1 : ‖W.a₁ * z‖ ≤ ((q : ℝ) ^ 2)⁻¹ := by
    rw [norm_mul]; exact (mul_le_mul hI.a₁_le hz (norm_nonneg _) zero_le_one).trans (by ring_nf; rfl)
  have g2 : ‖W.a₂ * z ^ 2‖ ≤ ((q : ℝ) ^ 2)⁻¹ := by
    rw [norm_mul, norm_pow]; nlinarith [hI.a₂_le, norm_nonneg W.a₂, norm_nonneg z]
  have g3 : ‖W.a₃ * w‖ ≤ ((q : ℝ) ^ 2)⁻¹ := by
    rw [norm_mul]; exact (mul_le_mul hI.a₃_le hw (norm_nonneg _) zero_le_one).trans (by ring_nf; rfl)
  have g4 : ‖W.a₄ * z * w‖ ≤ ((q : ℝ) ^ 2)⁻¹ := by
    rw [norm_mul, norm_mul]
    calc ‖W.a₄‖ * ‖z‖ * ‖w‖ ≤ 1 * ((q : ℝ) ^ 2)⁻¹ * 1 := by gcongr; exact hI.a₄_le
      _ = ((q : ℝ) ^ 2)⁻¹ := by ring
  have g5 : ‖W.a₆ * w ^ 2‖ ≤ ((q : ℝ) ^ 2)⁻¹ := by
    rw [norm_mul, norm_pow]; nlinarith [hI.a₆_le, norm_nonneg W.a₆, norm_nonneg w]
  have hfac : ‖W.a₁ * z + W.a₂ * z ^ 2 + W.a₃ * w + W.a₄ * z * w + W.a₆ * w ^ 2‖ ≤
      ((q : ℝ) ^ 2)⁻¹ := by
    refine (Padic.nonarchimedean _ _).trans (max_le ?_ g5)
    refine (Padic.nonarchimedean _ _).trans (max_le ?_ g4)
    exact (padic_norm_sum_three_le _ _ _).trans (max_le (max_le g1 g2) g3)
  have hlt : ‖w - z ^ 3‖ < ‖w‖ := by
    rw [hdiff, norm_mul]
    have hwp : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    calc ‖w‖ * ‖W.a₁ * z + W.a₂ * z ^ 2 + W.a₃ * w + W.a₄ * z * w + W.a₆ * w ^ 2‖
        ≤ ‖w‖ * ((q : ℝ) ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hfac hwp.le
      _ < ‖w‖ * 1 := mul_lt_mul_of_pos_left q_inv_sq_lt_one hwp
      _ = ‖w‖ := mul_one _
  have heq := Padic.norm_eq_of_norm_add_lt_left (z1 := w) (z2 := -(z ^ 3))
    (by simpa [sub_eq_add_neg] using hlt)
  simpa [norm_neg, norm_pow] using heq

lemma inE2_add_vieta {W : WeierstrassCurve.Affine ℚ_[q]} (hI : IsIntegralCurve W)
    {x₁ y₁ x₂ y₂ : ℚ_[q]} {hns₁ : W.Nonsingular x₁ y₁} {hns₂ : W.Nonsingular x₂ y₂}
    (h₁ : inE2 W (.some x₁ y₁ hns₁)) (h₂ : inE2 W (.some x₂ y₂ hns₂))
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W.negY x₂ y₂)) :
    let z₁ := -x₁ / y₁
    let z₂ := -x₂ / y₂
    let M := max ‖z₁‖ ‖z₂‖
    ∃ z3n w3n : ℚ_[q],
      w3n ≠ 0 ∧ ‖z3n‖ ≤ M ∧ ‖w3n‖ ≤ M ^ 3 ∧ ‖z3n + (z₁ + z₂)‖ ≤ M ^ 2 ∧
      W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) = z3n / w3n ∧
      W.negAddY x₁ x₂ y₁ (W.slope x₁ x₂ y₁ y₂) = -1 / w3n := by
  have hc1 := inE2_coords hI hns₁ h₁
  have hc2 := inE2_coords hI hns₂ h₂
  set z₁ := -x₁ / y₁
  set w₁ := -1 / y₁
  set z₂ := -x₂ / y₂
  set w₂ := -1 / y₂
  set M : ℝ := max ‖z₁‖ ‖z₂‖
  have hz1M : ‖z₁‖ ≤ M := le_max_left _ _
  have hz2M : ‖z₂‖ ≤ M := le_max_right _ _
  have hM_le : M ≤ ((q : ℝ) ^ 2)⁻¹ := max_le hc1.2.2.1 hc2.2.2.1
  have hM1 : M ≤ 1 := hM_le.trans q_inv_sq_lt_one.le
  have hMn : 0 ≤ M := le_trans (norm_nonneg z₁) hz1M
  have hM3_le_M2 : M ^ 3 ≤ M ^ 2 := by
    calc M ^ 3 = M ^ 2 * M := by ring
      _ ≤ M ^ 2 * 1 := mul_le_mul_of_nonneg_left hM1 (sq_nonneg M)
      _ = M ^ 2 := mul_one _
  obtain ⟨lam, nu, hlam_norm, hnu_norm, hnu_ne, hw1_line, hw2_line, hslope_eq, htan_eq⟩ :=
    inE2_add_line hI h₁ h₂ hxy
  change ‖lam‖ ≤ M ^ 2 at hlam_norm
  change ‖nu‖ ≤ M ^ 3 at hnu_norm
  change w₁ = lam * z₁ + nu at hw1_line
  change w₂ = lam * z₂ + nu at hw2_line
  let c3 : ℚ_[q] := 1 + W.a₂ * lam + W.a₄ * lam ^ 2 + W.a₆ * lam ^ 3
  let c2 : ℚ_[q] := W.a₁ * lam + W.a₂ * nu + W.a₃ * lam ^ 2 +
    2 * W.a₄ * lam * nu + 3 * W.a₆ * lam ^ 2 * nu
  let c1 : ℚ_[q] := W.a₁ * nu + 2 * W.a₃ * lam * nu + W.a₄ * nu ^ 2 +
    3 * W.a₆ * lam * nu ^ 2 - lam
  let c0 : ℚ_[q] := W.a₃ * nu ^ 2 + W.a₆ * nu ^ 3 - nu
  have hc3_norm : ‖c3‖ = 1 := by
    have hsub : c3 = 1 + (W.a₂ * lam + W.a₄ * lam ^ 2 + W.a₆ * lam ^ 3) := by simp only [c3]; ring
    rw [hsub]
    have hlam1 : ‖lam‖ ≤ 1 := hlam_norm.trans (pow_le_one₀ hMn hM1)
    have h1 : ‖W.a₂ * lam‖ ≤ M ^ 2 := by
      rw [norm_mul]; exact (mul_le_mul hI.a₂_le hlam_norm (norm_nonneg _) zero_le_one).trans (one_mul _).le
    have h2 : ‖W.a₄ * lam ^ 2‖ ≤ M ^ 2 := by
      rw [norm_mul, norm_pow]; nlinarith [hI.a₄_le, norm_nonneg W.a₄, norm_nonneg lam]
    have h3 : ‖W.a₆ * lam ^ 3‖ ≤ M ^ 2 := by
      rw [norm_mul, norm_pow]
      have hl3 : ‖lam‖ ^ 3 ≤ ‖lam‖ := by
        calc ‖lam‖ ^ 3 = ‖lam‖ * ‖lam‖ ^ 2 := by ring
          _ ≤ ‖lam‖ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hlam1) (norm_nonneg _)
          _ = ‖lam‖ := mul_one _
      calc ‖W.a₆‖ * ‖lam‖ ^ 3 ≤ 1 * M ^ 2 := mul_le_mul hI.a₆_le (hl3.trans hlam_norm) (by positivity) zero_le_one
        _ = M ^ 2 := one_mul _
    have hlt : ‖W.a₂ * lam + W.a₄ * lam ^ 2 + W.a₆ * lam ^ 3‖ < ‖(1 : ℚ_[q])‖ := by
      rw [norm_one]
      exact ((padic_norm_sum_three_le _ _ _).trans (max_le (max_le h1 h2) h3)).trans_lt
        (by nlinarith [q_inv_sq_lt_one (q := q)])
    simpa using padic_norm_add_eq_left_of_lt hlt
  have hc3_ne : c3 ≠ 0 := by intro h0; rw [h0, norm_zero] at hc3_norm; norm_num at hc3_norm
  have hc2_norm : ‖c2‖ ≤ M ^ 2 := by
    have hlam1 : ‖lam‖ ≤ 1 := hlam_norm.trans (pow_le_one₀ hMn hM1)
    have hnu1 : ‖nu‖ ≤ 1 := hnu_norm.trans (pow_le_one₀ hMn hM1)
    have hnuM2 : ‖nu‖ ≤ M ^ 2 := hnu_norm.trans hM3_le_M2
    have h2le : ‖(2 : ℚ_[q])‖ ≤ 1 := by simpa using padic_norm_nat_le_one (q := q) 2
    have h3le : ‖(3 : ℚ_[q])‖ ≤ 1 := by simpa using padic_norm_nat_le_one (q := q) 3
    have hb1 : ‖W.a₁ * lam‖ ≤ M ^ 2 := by
      rw [norm_mul]; exact (mul_le_mul hI.a₁_le hlam_norm (norm_nonneg _) zero_le_one).trans (one_mul _).le
    have hb2 : ‖W.a₂ * nu‖ ≤ M ^ 2 := by
      rw [norm_mul]; exact (mul_le_mul hI.a₂_le hnuM2 (norm_nonneg _) zero_le_one).trans (one_mul _).le
    have hb3 : ‖W.a₃ * lam ^ 2‖ ≤ M ^ 2 := by
      rw [norm_mul, norm_pow]; nlinarith [hI.a₃_le, norm_nonneg W.a₃, norm_nonneg lam]
    have hb4 : ‖2 * W.a₄ * lam * nu‖ ≤ M ^ 2 := by
      rw [norm_mul, norm_mul, norm_mul]
      calc ‖(2 : ℚ_[q])‖ * ‖W.a₄‖ * ‖lam‖ * ‖nu‖ ≤ 1 * 1 * M ^ 2 * 1 := by
            gcongr; exact hI.a₄_le
        _ = M ^ 2 := by ring
    have hb5 : ‖3 * W.a₆ * lam ^ 2 * nu‖ ≤ M ^ 2 := by
      rw [norm_mul, norm_mul, norm_mul, norm_pow]
      calc ‖(3 : ℚ_[q])‖ * ‖W.a₆‖ * ‖lam‖ ^ 2 * ‖nu‖ ≤ 1 * 1 * M ^ 2 * 1 := by
            gcongr; exact hI.a₆_le; nlinarith [norm_nonneg lam]
        _ = M ^ 2 := by ring
    unfold c2
    refine (Padic.nonarchimedean _ _).trans (max_le ?_ hb5)
    refine (Padic.nonarchimedean _ _).trans (max_le ?_ hb4)
    exact (padic_norm_sum_three_le _ _ _).trans (max_le (max_le hb1 hb2) hb3)
  let z3n : ℚ_[q] := -(z₁ + z₂) - c2 / c3
  let w3n : ℚ_[q] := lam * z3n + nu
  have hP1 : c3 * z₁ ^ 3 + c2 * z₁ ^ 2 + c1 * z₁ + c0 = 0 := by
    have h1 := hc1.2.2.2.2.1; unfold stepW at h1
    unfold c3 c2 c1 c0
    rw [hw1_line] at h1
    linear_combination -h1
  have hP2 : c3 * z₂ ^ 3 + c2 * z₂ ^ 2 + c1 * z₂ + c0 = 0 := by
    have h2 := hc2.2.2.2.2.1; unfold stepW at h2
    unfold c3 c2 c1 c0
    rw [hw2_line] at h2
    linear_combination -h2
  have hV1 : z₁ + z₂ + z3n = -c2 / c3 := by simp only [z3n]; ring
  have hV2 : z₁ * z₂ + z₂ * z3n + z3n * z₁ = c1 / c3 := by
    by_cases hz_eq : z₁ = z₂
    · have hP'1 : 3 * c3 * z₁ ^ 2 + 2 * c2 * z₁ + c1 = 0 := by
        have hN := htan_eq hz_eq
        change lam * (1 - W.a₁ * z₂ - W.a₂ * z₂ ^ 2 - W.a₃ * (w₁ + w₂) -
            W.a₄ * z₂ * (w₁ + w₂) - W.a₆ * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)) =
          z₂ ^ 2 + z₂ * z₁ + z₁ ^ 2 + W.a₁ * w₁ + W.a₂ * (z₂ + z₁) * w₁ + W.a₄ * w₁ ^ 2 at hN
        have hw_eq : w₁ = w₂ := by rw [hw1_line, hw2_line, hz_eq]
        unfold c3 c2 c1
        rw [← hz_eq, ← hw_eq, hw1_line] at hN
        linear_combination -hN
      simp only [z3n, ← hz_eq]
      field_simp [hc3_ne] at hP'1 ⊢
      linear_combination -hP'1
    · have hsub : (z₁ - z₂) * (c3 * (z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2) + c2 * (z₁ + z₂) + c1) = 0 := by
        linear_combination hP1 - hP2
      have hdiv := (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hz_eq)
      simp only [z3n]
      field_simp [hc3_ne]
      linear_combination -hdiv
  have hV3 : z₁ * z₂ * z3n = -c0 / c3 := by
    have h1 : c3 * (z₁ ^ 3 - (z₁ + z₂ + z3n) * z₁ ^ 2 +
        (z₁ * z₂ + z₂ * z3n + z3n * z₁) * z₁ - z₁ * z₂ * z3n) = 0 := by ring
    rw [hV1, hV2] at h1
    field_simp [hc3_ne] at h1 ⊢
    linear_combination hP1 - h1
  have hden_id : w₁ * w₂ * w3n = nu ^ 3 / c3 := by
    have h1 : w₁ * w₂ * w3n = lam ^ 3 * (z₁ * z₂ * z3n) +
        lam ^ 2 * nu * (z₁ * z₂ + z₂ * z3n + z3n * z₁) +
        lam * nu ^ 2 * (z₁ + z₂ + z3n) + nu ^ 3 := by
      rw [hw1_line, hw2_line]; simp only [w3n]; ring
    rw [h1, hV1, hV2, hV3]
    field_simp [hc3_ne]
    unfold c3 c2 c1 c0; ring
  have hw3n_ne : w3n ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hden_id
    have : nu ^ 3 = 0 := by
      have := congrArg (· * c3) hden_id.symm
      simpa [div_mul_cancel₀ _ hc3_ne] using this
    exact pow_ne_zero 3 hnu_ne this
  have hnum_id : z₁ * w₂ * w3n + w₁ * z₂ * w3n + w₁ * w₂ * z3n =
      nu * (lam ^ 2 + W.a₁ * lam * nu - W.a₂ * nu ^ 2) / c3 := by
    have h1 : z₁ * w₂ * w3n + w₁ * z₂ * w3n + w₁ * w₂ * z3n =
        3 * lam ^ 2 * (z₁ * z₂ * z3n) +
        2 * lam * nu * (z₁ * z₂ + z₂ * z3n + z3n * z₁) +
        nu ^ 2 * (z₁ + z₂ + z3n) := by
      rw [hw1_line, hw2_line]; simp only [w3n]; ring
    rw [h1, hV1, hV2, hV3]
    field_simp [hc3_ne]
    unfold c2 c1 c0; ring
  have hx3_eq : W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) = z3n / w3n := by
    simp only [WeierstrassCurve.Affine.addX]
    rw [hslope_eq, hc1.2.2.2.2.2.1, hc2.2.2.2.2.2.1]
    have hsum : z₁ / w₁ + z₂ / w₂ + z3n / w3n =
        (lam / nu) ^ 2 + W.a₁ * (lam / nu) - W.a₂ := by
      have hL : z₁ / w₁ + z₂ / w₂ + z3n / w3n =
          (z₁ * w₂ * w3n + w₁ * z₂ * w3n + w₁ * w₂ * z3n) / (w₁ * w₂ * w3n) := by
        field_simp [hc1.2.1, hc2.2.1, hw3n_ne]
      rw [hL, hnum_id, hden_id]
      field_simp [hc3_ne, hnu_ne]
    linear_combination -hsum
  have hy3n_eq : W.negAddY x₁ x₂ y₁ (W.slope x₁ x₂ y₁ y₂) = -1 / w3n := by
    simp only [WeierstrassCurve.Affine.negAddY]
    rw [hx3_eq, hslope_eq, hc1.2.2.2.2.2.1, hc1.2.2.2.2.2.2]
    have hw3_line : w3n = lam * z3n + nu := rfl
    have hker : lam * (z3n * w₁ - z₁ * w3n) - nu * w3n + nu * w₁ = 0 := by
      linear_combination w3n * hw1_line - w₁ * hw3_line
    have hden : nu * w₁ * w3n ≠ 0 := mul_ne_zero (mul_ne_zero hnu_ne hc1.2.1) hw3n_ne
    have hL : (lam / nu * (z3n / w3n - z₁ / w₁) + -1 / w₁ + 1 / w3n) * (nu * w₁ * w3n) =
        lam * (z3n * w₁ - z₁ * w3n) - nu * w3n + nu * w₁ := by
      field_simp [hnu_ne, hc1.2.1, hw3n_ne]; ring
    have h0 : lam / nu * (z3n / w3n - z₁ / w₁) + -1 / w₁ + 1 / w3n = 0 :=
      (mul_eq_zero.mp (hL.trans hker)).resolve_right hden
    linear_combination h0
  have hz3n_sub : ‖z3n + (z₁ + z₂)‖ ≤ M ^ 2 := by
    have : z3n + (z₁ + z₂) = -(c2 / c3) := by simp only [z3n]; ring
    rw [this, norm_neg, norm_div, hc3_norm, div_one]; exact hc2_norm
  have hz3n_le : ‖z3n‖ ≤ M := by
    have h12 : ‖-(z₁ + z₂)‖ ≤ M := by
      rw [norm_neg]; exact (Padic.nonarchimedean z₁ z₂).trans (max_le hz1M hz2M)
    have hcc : ‖c2 / c3‖ ≤ M ^ 2 := by rw [norm_div, hc3_norm, div_one]; exact hc2_norm
    exact (padic_norm_sub_le _ _).trans (max_le h12 (hcc.trans (by nlinarith)))
  have hw3n_le : ‖w3n‖ ≤ M ^ 3 := by
    refine (Padic.nonarchimedean _ _).trans (max_le ?_ hnu_norm)
    rw [norm_mul]
    calc ‖lam‖ * ‖z3n‖ ≤ M ^ 2 * M := mul_le_mul hlam_norm hz3n_le (norm_nonneg _) (sq_nonneg M)
      _ = M ^ 3 := by ring
  exact ⟨z3n, w3n, hw3n_ne, hz3n_le, hw3n_le, hz3n_sub, hx3_eq, hy3n_eq⟩

/-- Universal Vieta formal-group theorem for addition on E_2. -/
lemma inE2_add {W : WeierstrassCurve.Affine ℚ_[q]} (hI : IsIntegralCurve W)
    {P₁ P₂ : W.Point} (h₁ : inE2 W P₁) (h₂ : inE2 W P₂) :
    inE2 W (P₁ + P₂) ∧
    ‖zCoord W (P₁ + P₂) - (zCoord W P₁ + zCoord W P₂)‖ ≤
      (max ‖zCoord W P₁‖ ‖zCoord W P₂‖) ^ 2 := by
  cases P₁ with
  | zero =>
    rw [← WeierstrassCurve.Affine.Point.zero_def, zero_add]
    have hz0 : zCoord W 0 = 0 := rfl
    rw [hz0, zero_add, sub_self, norm_zero, max_eq_right (norm_nonneg _)]
    exact ⟨h₂, sq_nonneg _⟩
  | some x₁ y₁ hns₁ =>
    cases P₂ with
    | zero =>
      rw [← WeierstrassCurve.Affine.Point.zero_def, add_zero]
      have hz0 : zCoord W 0 = 0 := rfl
      rw [hz0, add_zero, sub_self, norm_zero, max_eq_left (norm_nonneg _)]
      exact ⟨h₁, sq_nonneg _⟩
    | some x₂ y₂ hns₂ =>
      by_cases hxy : x₁ = x₂ ∧ y₁ = W.negY x₂ y₂
      · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2]
        have hneg := inE2_neg hI h₂
        have hP1 : (WeierstrassCurve.Affine.Point.some x₁ y₁ hns₁) = -(.some x₂ y₂ hns₂) := by
          simp only [WeierstrassCurve.Affine.Point.neg_some,
            WeierstrassCurve.Affine.Point.some.injEq]
          exact hxy
        refine ⟨trivial, ?_⟩
        have hz0 : zCoord W 0 = 0 := rfl
        rw [hz0, zero_sub, norm_neg, hP1]
        calc ‖zCoord W (-WeierstrassCurve.Affine.Point.some x₂ y₂ hns₂) +
              zCoord W (.some x₂ y₂ hns₂)‖
            ≤ ‖zCoord W (.some x₂ y₂ hns₂)‖ ^ 2 := hneg.2
          _ ≤ (max ‖zCoord W (-WeierstrassCurve.Affine.Point.some x₂ y₂ hns₂)‖
              ‖zCoord W (.some x₂ y₂ hns₂)‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2
      · rw [WeierstrassCurve.Affine.Point.add_some hxy]
        have hc1 := inE2_coords hI hns₁ h₁
        have hc2 := inE2_coords hI hns₂ h₂
        set z₁ := -x₁ / y₁
        set z₂ := -x₂ / y₂
        set M : ℝ := max ‖z₁‖ ‖z₂‖
        have hM_le : M ≤ ((q : ℝ) ^ 2)⁻¹ := max_le hc1.2.2.1 hc2.2.2.1
        have hM1 : M ≤ 1 := hM_le.trans q_inv_sq_lt_one.le
        have hMn : 0 ≤ M := le_trans (norm_nonneg z₁) (le_max_left _ _)
        have hM3_le_M2 : M ^ 3 ≤ M ^ 2 := by
          calc M ^ 3 = M ^ 2 * M := by ring
            _ ≤ M ^ 2 * 1 := mul_le_mul_of_nonneg_left hM1 (sq_nonneg M)
            _ = M ^ 2 := mul_one _
        obtain ⟨z3n, w3n, hw3n_ne, hz3n_le, hw3n_le, hz3n_sub, hx3_eq, hy3n_eq⟩ :=
          inE2_add_vieta hI h₁ h₂ hxy
        change ‖z3n‖ ≤ M at hz3n_le
        change ‖w3n‖ ≤ M ^ 3 at hw3n_le
        change ‖z3n + (z₁ + z₂)‖ ≤ M ^ 2 at hz3n_sub
        have hz3n_le_q2 : ‖z3n‖ ≤ ((q : ℝ) ^ 2)⁻¹ := hz3n_le.trans hM_le
        have hP3n_eq : w3n = stepW W z3n w3n := by
          rw [← weierstrass_eq_iff_stepW W hw3n_ne, ← hx3_eq, ← hy3n_eq]
          exact (WeierstrassCurve.Affine.nonsingular_negAdd hns₁ hns₂ hxy).1
        have hw3n_le_q2 : ‖w3n‖ ≤ ((q : ℝ) ^ 2)⁻¹ := by
          calc ‖w3n‖ ≤ M ^ 3 := hw3n_le
            _ ≤ M ^ 2 := hM3_le_M2
            _ ≤ M := by nlinarith
            _ ≤ ((q : ℝ) ^ 2)⁻¹ := hM_le
        have hw3n_norm : ‖w3n‖ = ‖z3n‖ ^ 3 :=
          norm_w_eq_z_cube_of_stepW hI hw3n_ne hz3n_le_q2 hw3n_le_q2 hP3n_eq
        have hz3n_ne : z3n ≠ 0 := by
          intro h0; rw [h0, norm_zero, zero_pow (by norm_num : 3 ≠ 0)] at hw3n_norm
          exact hw3n_ne (norm_eq_zero.mp hw3n_norm)
        have herr3 : ‖W.a₁ * z3n + W.a₃ * w3n‖ ≤ M := by
          have g1 : ‖W.a₁ * z3n‖ ≤ M := by
            rw [norm_mul]; exact (mul_le_mul hI.a₁_le hz3n_le (norm_nonneg _) zero_le_one).trans (one_mul _).le
          have hw3M : ‖w3n‖ ≤ M := hw3n_le.trans (hM3_le_M2.trans (by nlinarith))
          have g3 : ‖W.a₃ * w3n‖ ≤ M := by
            rw [norm_mul]; exact (mul_le_mul hI.a₃_le hw3M (norm_nonneg _) zero_le_one).trans (one_mul _).le
          exact (Padic.nonarchimedean _ _).trans (max_le g1 g3)
        have hden3_norm : ‖1 - W.a₁ * z3n - W.a₃ * w3n‖ = 1 := by
          rw [show 1 - W.a₁ * z3n - W.a₃ * w3n = 1 + (-(W.a₁ * z3n + W.a₃ * w3n)) by ring]
          have hlt : ‖-(W.a₁ * z3n + W.a₃ * w3n)‖ < ‖(1 : ℚ_[q])‖ := by
            rw [norm_neg, norm_one]; exact herr3.trans_lt (hM_le.trans_lt q_inv_sq_lt_one)
          simpa using padic_norm_add_eq_left_of_lt hlt
        have hden3_ne : 1 - W.a₁ * z3n - W.a₃ * w3n ≠ 0 := by
          intro h0; rw [h0, norm_zero] at hden3_norm; norm_num at hden3_norm
        have hy3_eq : W.addY x₁ x₂ y₁ (W.slope x₁ x₂ y₁ y₂) =
            (1 - W.a₁ * z3n - W.a₃ * w3n) / w3n := by
          simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY]
          rw [hx3_eq, hy3n_eq]
          field_simp [hw3n_ne]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [hx3_eq, norm_div, hw3n_norm]
          have hzp : 0 < ‖z3n‖ := norm_pos_iff.mpr hz3n_ne
          have h1 : ‖z3n‖ / ‖z3n‖ ^ 3 = (‖z3n‖ ^ 2)⁻¹ := by field_simp [hzp.ne']
          rw [h1]
          have h2 : ‖z3n‖ ^ 2 ≤ ((q : ℝ) ^ 4)⁻¹ := by
            calc ‖z3n‖ ^ 2 ≤ (((q : ℝ) ^ 2)⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz3n_le_q2 2
              _ = ((q : ℝ) ^ 4)⁻¹ := by rw [inv_pow]; congr 1; ring
          simpa [inv_inv] using inv_anti₀ (sq_pos_of_pos hzp) h2
        · rw [hy3_eq, norm_div, hden3_norm, one_div, hw3n_norm]
          have hzp : 0 < ‖z3n‖ := norm_pos_iff.mpr hz3n_ne
          have h2 : ‖z3n‖ ^ 3 ≤ ((q : ℝ) ^ 6)⁻¹ := by
            calc ‖z3n‖ ^ 3 ≤ (((q : ℝ) ^ 2)⁻¹) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hz3n_le_q2 3
              _ = ((q : ℝ) ^ 6)⁻¹ := by rw [inv_pow]; congr 1; ring
          simpa [inv_inv] using inv_anti₀ (pow_pos hzp 3) h2
        · simp only [zCoord]
          have hz3_eq : -(W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂)) /
              W.addY x₁ x₂ y₁ (W.slope x₁ x₂ y₁ y₂) =
              -z3n / (1 - W.a₁ * z3n - W.a₃ * w3n) := by
            rw [hx3_eq, hy3_eq]; field_simp [hw3n_ne, hden3_ne]
          rw [hz3_eq]
          have hdiff3' : -z3n / (1 - W.a₁ * z3n - W.a₃ * w3n) - (z₁ + z₂) =
              -(z3n + (z₁ + z₂)) - z3n * (W.a₁ * z3n + W.a₃ * w3n) / (1 - W.a₁ * z3n - W.a₃ * w3n) := by
            have hL : (-z3n / (1 - W.a₁ * z3n - W.a₃ * w3n) - (z₁ + z₂) -
                (-(z3n + (z₁ + z₂)) - z3n * (W.a₁ * z3n + W.a₃ * w3n) / (1 - W.a₁ * z3n - W.a₃ * w3n))) *
                (1 - W.a₁ * z3n - W.a₃ * w3n) = 0 := by
              rw [sub_mul, sub_mul, sub_mul, div_mul_cancel₀ _ hden3_ne, div_mul_cancel₀ _ hden3_ne]
              ring
            exact sub_eq_zero.mp ((mul_eq_zero.mp hL).resolve_right hden3_ne)
          rw [hdiff3']
          refine (padic_norm_sub_le _ _).trans (max_le ?_ ?_)
          · rw [norm_neg]; exact hz3n_sub
          · rw [norm_div, hden3_norm, div_one, norm_mul, sq]
            exact mul_le_mul hz3n_le herr3 (norm_nonneg _) hMn

noncomputable def E2Subgroup (W : WeierstrassCurve.Affine ℚ_[q]) (hI : IsIntegralCurve W) :
    AddSubgroup W.Point where
  carrier := {P | inE2 W P}
  zero_mem' := trivial
  add_mem' := fun h₁ h₂ => (inE2_add hI h₁ h₂).1
  neg_mem' := fun h => (inE2_neg hI h).1

end LutzCoords

/- ==========================================================================
   SECTION 3: The p-adic Lutz logarithm log_E : E_2 ~=+ q^2 Z_q
   ========================================================================== -/

section LutzLog

variable {q : ℕ} [Fact q.Prime]

lemma zCoord_nsmul_sub_le {W : WeierstrassCurve.Affine ℚ_[q]} (hI : IsIntegralCurve W)
    {P : W.Point} (hP : inE2 W P) :
    ∀ k : ℕ, inE2 W (k • P) ∧
      ‖zCoord W (k • P) - (k : ℚ_[q]) * zCoord W P‖ ≤ ‖zCoord W P‖ ^ 2 := by
  intro k
  induction k with
  | zero =>
    simp [inE2, zCoord]
  | succ k ih =>
    rw [succ_nsmul]
    have hadd := inE2_add hI ih.1 hP
    have hzk_le : ‖zCoord W (k • P)‖ ≤ ‖zCoord W P‖ := by
      have hk1 : ‖(k : ℚ_[q])‖ ≤ 1 := padic_norm_nat_le_one k
      have hkz : ‖(k : ℚ_[q]) * zCoord W P‖ ≤ ‖zCoord W P‖ := by
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right hk1 (norm_nonneg _)).trans (by ring_nf; rfl)
      have hsq : ‖zCoord W P‖ ^ 2 ≤ ‖zCoord W P‖ := by
        have hz1 : ‖zCoord W P‖ ≤ 1 := (zCoord_le_of_inE2 hI hP).trans q_inv_sq_lt_one.le
        nlinarith [norm_nonneg (zCoord W P)]
      have heq : zCoord W (k • P) =
          (zCoord W (k • P) - (k : ℚ_[q]) * zCoord W P) + (k : ℚ_[q]) * zCoord W P := by ring
      rw [heq]
      exact (Padic.nonarchimedean _ _).trans (max_le (ih.2.trans hsq) hkz)
    refine ⟨hadd.1, ?_⟩
    have hmax : max ‖zCoord W (k • P)‖ ‖zCoord W P‖ = ‖zCoord W P‖ := max_eq_right hzk_le
    have hstep : ‖zCoord W (k • P + P) - (zCoord W (k • P) + zCoord W P)‖ ≤ ‖zCoord W P‖ ^ 2 := by
      rw [hmax] at hadd; exact hadd.2
    have hsplit : zCoord W (k • P + P) - ((k + 1 : ℕ) : ℚ_[q]) * zCoord W P =
        (zCoord W (k • P + P) - (zCoord W (k • P) + zCoord W P)) +
          (zCoord W (k • P) - (k : ℚ_[q]) * zCoord W P) := by
      push_cast; ring
    rw [hsplit]
    exact (Padic.nonarchimedean _ _).trans (max_le hstep ih.2)

lemma zCoord_q_mul_norm {W : WeierstrassCurve.Affine ℚ_[q]} (hI : IsIntegralCurve W)
    {P : W.Point} (hP : inE2 W P) :
    ‖zCoord W (q • P)‖ = (q : ℝ)⁻¹ * ‖zCoord W P‖ := by
  by_cases h0 : zCoord W P = 0
  · have hP0 : P = 0 := (zCoord_eq_zero_iff hI hP).mp h0
    simp [hP0, zCoord]
  · have hzp : 0 < ‖zCoord W P‖ := norm_pos_iff.mpr h0
    have hq := (zCoord_nsmul_sub_le hI hP q).2
    have hlt : ‖zCoord W (q • P) - (q : ℚ_[q]) * zCoord W P‖ < ‖(q : ℚ_[q]) * zCoord W P‖ := by
      rw [norm_mul, Padic.norm_p]
      calc ‖zCoord W (q • P) - (q : ℚ_[q]) * zCoord W P‖
          ≤ ‖zCoord W P‖ ^ 2 := hq
        _ = ‖zCoord W P‖ * ‖zCoord W P‖ := sq _
        _ ≤ ((q : ℝ) ^ 2)⁻¹ * ‖zCoord W P‖ := mul_le_mul_of_nonneg_right (zCoord_le_of_inE2 hI hP) hzp.le
        _ < (q : ℝ)⁻¹ * ‖zCoord W P‖ := mul_lt_mul_of_pos_right q_inv_sq_lt_q_inv hzp
    have heq := Padic.norm_eq_of_norm_add_lt_right (z1 := zCoord W (q • P))
      (z2 := -((q : ℚ_[q]) * zCoord W P)) (by simpa [sub_eq_add_neg, norm_neg] using hlt)
    simpa [norm_neg, norm_mul, Padic.norm_p] using heq

lemma zCoord_q_pow_mul_norm {W : WeierstrassCurve.Affine ℚ_[q]} (hI : IsIntegralCurve W)
    {P : W.Point} (hP : inE2 W P) (n : ℕ) :
    inE2 W ((q ^ n) • P) ∧ ‖zCoord W ((q ^ n) • P)‖ = ((q : ℝ)⁻¹) ^ n * ‖zCoord W P‖ := by
  induction n with
  | zero => simp [hP]
  | succ n ih =>
    rw [pow_succ', mul_smul]
    refine ⟨(zCoord_nsmul_sub_le hI ih.1 q).1, ?_⟩
    rw [zCoord_q_mul_norm hI ih.1, ih.2]
    ring

noncomputable def logSeq (W : WeierstrassCurve.Affine ℚ_[q]) (P : W.Point) (n : ℕ) : ℚ_[q] :=
  zCoord W ((q ^ n) • P) / (q : ℚ_[q]) ^ n

lemma logSeq_step_dist {W : WeierstrassCurve.Affine ℚ_[q]} (hI : IsIntegralCurve W)
    {P : W.Point} (hP : inE2 W P) (n : ℕ) :
    dist (logSeq W P n) (logSeq W P (n + 1)) ≤
      (q : ℝ) * ‖zCoord W P‖ ^ 2 * ((q : ℝ)⁻¹) ^ n := by
  have hqn : (q : ℚ_[q]) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) padic_q_ne_zero
  have hqn' : (q : ℚ_[q]) ^ n ≠ 0 := pow_ne_zero n padic_q_ne_zero
  have hsub : logSeq W P (n + 1) - logSeq W P n =
      (zCoord W (q • ((q ^ n) • P)) - (q : ℚ_[q]) * zCoord W ((q ^ n) • P)) / (q : ℚ_[q]) ^ (n + 1) := by
    simp only [logSeq, pow_succ', mul_smul]
    field_simp [hqn, hqn', padic_q_ne_zero (q := q)]
  rw [dist_comm, dist_eq_norm, hsub, norm_div, Padic.norm_p_pow, zpow_neg, zpow_natCast, div_inv_eq_mul]
  have hn := zCoord_q_pow_mul_norm hI hP n
  have hbound := (zCoord_nsmul_sub_le hI hn.1 q).2
  rw [hn.2] at hbound
  have hqp : (0 : ℝ) < (q : ℝ) := padic_q_pos
  calc ‖zCoord W (q • (q ^ n) • P) - (q : ℚ_[q]) * zCoord W ((q ^ n) • P)‖ * (q : ℝ) ^ (n + 1)
      ≤ (((q : ℝ)⁻¹) ^ n * ‖zCoord W P‖) ^ 2 * (q : ℝ) ^ (n + 1) :=
          mul_le_mul_of_nonneg_right hbound (pow_nonneg hqp.le _)
    _ = (q : ℝ) * ‖zCoord W P‖ ^ 2 * ((q : ℝ)⁻¹) ^ n := by
          rw [mul_pow, inv_pow, pow_succ]
          field_simp [hqp.ne']; ring

lemma logSeq_cauchy {W : WeierstrassCurve.Affine ℚ_[q]} (hI : IsIntegralCurve W)
    {P : W.Point} (hP : inE2 W P) : CauchySeq (logSeq W P) := by
  have hqinv : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith [padic_q_ge_two (q := q)])
  exact cauchySeq_of_le_geometric (q : ℝ)⁻¹ ((q : ℝ) * ‖zCoord W P‖ ^ 2) hqinv
    (logSeq_step_dist hI hP)

noncomputable def lutzLog (W : WeierstrassCurve.Affine ℚ_[q]) (P : W.Point) : ℚ_[q] :=
  limUnder atTop (logSeq W P)

lemma tendsto_logSeq {W : WeierstrassCurve.Affine ℚ_[q]} (hI : IsIntegralCurve W)
    {P : W.Point} (hP : inE2 W P) :
    Tendsto (logSeq W P) atTop (𝓝 (lutzLog W P)) := by
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (logSeq_cauchy hI hP)
  simpa [lutzLog, hL.limUnder_eq] using hL

lemma lutzLog_sub_zCoord_le {W : WeierstrassCurve.Affine ℚ_[q]} (hI : IsIntegralCurve W)
    {P : W.Point} (hP : inE2 W P) :
    ‖lutzLog W P - zCoord W P‖ ≤ (q : ℝ)⁻¹ * ‖zCoord W P‖ := by
  have hterm : ∀ n : ℕ, ‖logSeq W P n - zCoord W P‖ ≤ (q : ℝ)⁻¹ * ‖zCoord W P‖ := by
    intro n
    induction n with
    | zero =>
      simp only [logSeq, pow_zero, one_smul, div_one, sub_self, norm_zero]
      exact mul_nonneg (inv_nonneg.mpr padic_q_pos.le) (norm_nonneg _)
    | succ n ih =>
      have hstep : ‖logSeq W P (n + 1) - logSeq W P n‖ ≤ (q : ℝ)⁻¹ * ‖zCoord W P‖ := by
        have h1 := logSeq_step_dist hI hP n
        rw [dist_comm, dist_eq_norm] at h1
        have hqp : (0 : ℝ) < (q : ℝ) := padic_q_pos
        have hqinv1 : ((q : ℝ)⁻¹) ^ n ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hqp.le)
          (inv_le_one_of_one_le₀ (by linarith [padic_q_ge_two (q := q)]))
        have h2 : (q : ℝ) * ‖zCoord W P‖ ^ 2 ≤ (q : ℝ)⁻¹ * ‖zCoord W P‖ := by
          rw [sq]
          calc (q : ℝ) * (‖zCoord W P‖ * ‖zCoord W P‖)
              ≤ (q : ℝ) * (((q : ℝ) ^ 2)⁻¹ * ‖zCoord W P‖) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (zCoord_le_of_inE2 hI hP) (norm_nonneg _)) hqp.le
            _ = (q : ℝ)⁻¹ * ‖zCoord W P‖ := by field_simp [hqp.ne']
        calc ‖logSeq W P (n + 1) - logSeq W P n‖
            ≤ (q : ℝ) * ‖zCoord W P‖ ^ 2 * ((q : ℝ)⁻¹) ^ n := h1
          _ ≤ (q : ℝ) * ‖zCoord W P‖ ^ 2 * 1 :=
              mul_le_mul_of_nonneg_left hqinv1 (by positivity)
          _ = (q : ℝ) * ‖zCoord W P‖ ^ 2 := mul_one _
          _ ≤ (q : ℝ)⁻¹ * ‖zCoord W P‖ := h2
      have hsplit : logSeq W P (n + 1) - zCoord W P =
          (logSeq W P (n + 1) - logSeq W P n) + (logSeq W P n - zCoord W P) := by ring
      rw [hsplit]
      exact (Padic.nonarchimedean _ _).trans (max_le hstep ih)
  exact le_of_tendsto ((tendsto_logSeq hI hP).sub tendsto_const_nhds).norm
    (Eventually.of_forall hterm)

lemma norm_lutzLog_eq {W : WeierstrassCurve.Affine ℚ_[q]} (hI : IsIntegralCurve W)
    {P : W.Point} (hP : inE2 W P) : ‖lutzLog W P‖ = ‖zCoord W P‖ := by
  by_cases h0 : zCoord W P = 0
  · have h1 := lutzLog_sub_zCoord_le hI hP
    rw [h0, sub_zero, norm_zero, mul_zero] at h1
    rw [h0, norm_zero]
    exact le_antisymm h1 (norm_nonneg _)
  · have hzp : 0 < ‖zCoord W P‖ := norm_pos_iff.mpr h0
    have hqinv : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith [padic_q_ge_two (q := q)])
    have hlt : ‖lutzLog W P - zCoord W P‖ < ‖zCoord W P‖ :=
      (lutzLog_sub_zCoord_le hI hP).trans_lt (by nlinarith)
    have := Padic.norm_eq_of_norm_add_lt_right (z1 := lutzLog W P) (z2 := -zCoord W P)
      (by simpa [sub_eq_add_neg, norm_neg] using hlt)
    simpa [norm_neg] using this

lemma lutzLog_zero (W : WeierstrassCurve.Affine ℚ_[q]) : lutzLog W 0 = 0 := by
  have h0 : logSeq W 0 = fun _ => 0 := by
    funext n; simp [logSeq, zCoord]
  simpa [lutzLog, h0] using (tendsto_const_nhds (x := (0 : ℚ_[q])) (f := atTop)).limUnder_eq

lemma lutzLog_add {W : WeierstrassCurve.Affine ℚ_[q]} (hI : IsIntegralCurve W)
    {P₁ P₂ : W.Point} (h₁ : inE2 W P₁) (h₂ : inE2 W P₂) :
    lutzLog W (P₁ + P₂) = lutzLog W P₁ + lutzLog W P₂ := by
  have h12 : inE2 W (P₁ + P₂) := (inE2_add hI h₁ h₂).1
  have hlim1 := tendsto_logSeq hI h12
  have hlim2 := (tendsto_logSeq hI h₁).add (tendsto_logSeq hI h₂)
  have hdiff_zero : Tendsto (fun n => logSeq W (P₁ + P₂) n - (logSeq W P₁ n + logSeq W P₂ n))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let M : ℝ := max ‖zCoord W P₁‖ ‖zCoord W P₂‖
    have hqinv : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith [padic_q_ge_two (q := q)])
    have hbound : ∀ n : ℕ, ‖logSeq W (P₁ + P₂) n - (logSeq W P₁ n + logSeq W P₂ n)‖ ≤
        M ^ 2 * ((q : ℝ)⁻¹) ^ n := by
      intro n
      have hqn : (q : ℚ_[q]) ^ n ≠ 0 := pow_ne_zero n padic_q_ne_zero
      have hqp : (0 : ℝ) < (q : ℝ) := padic_q_pos
      have hsub : logSeq W (P₁ + P₂) n - (logSeq W P₁ n + logSeq W P₂ n) =
          (zCoord W ((q ^ n) • P₁ + (q ^ n) • P₂) -
            (zCoord W ((q ^ n) • P₁) + zCoord W ((q ^ n) • P₂))) / (q : ℚ_[q]) ^ n := by
        simp only [logSeq]
        rw [nsmul_add]
        field_simp [hqn]
      rw [hsub, norm_div, Padic.norm_p_pow, zpow_neg, zpow_natCast, div_inv_eq_mul]
      have hn1 := zCoord_q_pow_mul_norm hI h₁ n
      have hn2 := zCoord_q_pow_mul_norm hI h₂ n
      have ha := (inE2_add hI hn1.1 hn2.1).2
      rw [hn1.2, hn2.2, ← mul_max_of_nonneg _ _ (pow_nonneg (inv_nonneg.mpr hqp.le) n)] at ha
      calc ‖zCoord W ((q ^ n) • P₁ + (q ^ n) • P₂) -
              (zCoord W ((q ^ n) • P₁) + zCoord W ((q ^ n) • P₂))‖ * (q : ℝ) ^ n
          ≤ (((q : ℝ)⁻¹) ^ n * M) ^ 2 * (q : ℝ) ^ n :=
            mul_le_mul_of_nonneg_right ha (pow_nonneg hqp.le n)
        _ = M ^ 2 * ((q : ℝ)⁻¹) ^ n := by
            rw [mul_pow, inv_pow]; field_simp [hqp.ne']
    refine squeeze_zero (fun _ => norm_nonneg _) hbound ?_
    simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr padic_q_pos.le)
      hqinv).const_mul (M ^ 2)
  have hsub_lim := hlim1.sub hlim2
  exact sub_eq_zero.mp (tendsto_nhds_unique hsub_lim hdiff_zero)

lemma lutzLog_neg {W : WeierstrassCurve.Affine ℚ_[q]} (hI : IsIntegralCurve W)
    {P : W.Point} (hP : inE2 W P) : lutzLog W (-P) = -lutzLog W P := by
  have h1 := lutzLog_add hI hP (inE2_neg hI hP).1
  rw [add_neg_cancel, lutzLog_zero] at h1
  exact eq_neg_of_add_eq_zero_right h1.symm

lemma lutzLog_sub {W : WeierstrassCurve.Affine ℚ_[q]} (hI : IsIntegralCurve W)
    {P₁ P₂ : W.Point} (h₁ : inE2 W P₁) (h₂ : inE2 W P₂) :
    lutzLog W (P₁ - P₂) = lutzLog W P₁ - lutzLog W P₂ := by
  rw [sub_eq_add_neg, lutzLog_add hI h₁ (inE2_neg hI h₂).1, lutzLog_neg hI h₂, sub_eq_add_neg]

lemma lutzLog_injective_on_E2 {W : WeierstrassCurve.Affine ℚ_[q]} (hI : IsIntegralCurve W)
    {P₁ P₂ : W.Point} (h₁ : inE2 W P₁) (h₂ : inE2 W P₂) (h : lutzLog W P₁ = lutzLog W P₂) :
    P₁ = P₂ := by
  have hdiff : inE2 W (P₁ - P₂) := by
    rw [sub_eq_add_neg]; exact (inE2_add hI h₁ (inE2_neg hI h₂).1).1
  have hl0 : lutzLog W (P₁ - P₂) = 0 := by rw [lutzLog_sub hI h₁ h₂, h, sub_self]
  have hz0 : zCoord W (P₁ - P₂) = 0 := by
    have := norm_lutzLog_eq hI hdiff
    rw [hl0, norm_zero] at this
    exact norm_eq_zero.mp this.symm
  exact sub_eq_zero.mp ((zCoord_eq_zero_iff hI hdiff).mp hz0)

end LutzLog

/- ==========================================================================
   SECTION 3B: Slope blowup, continuity, surjectivity of log_E onto q^2 Z_q
   ========================================================================== -/

section LutzSurj

variable {q : ℕ} [Fact q.Prime]

lemma scaledCurve_Δ (W : WeierstrassCurve.Affine ℚ_[q]) (u : ℚ_[q]) :
    (scaledCurve W u).Δ = u ^ 12 * W.Δ := by
  simp only [scaledCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

lemma scaledCurve_isElliptic (W : WeierstrassCurve.Affine ℚ_[q]) [W.IsElliptic]
    {u : ℚ_[q]} (hu : u ≠ 0) : (scaledCurve W u).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [scaledCurve_Δ]
  exact mul_ne_zero (pow_ne_zero 12 hu) W.isUnit_Δ.ne_zero

lemma diff_inE2_of_large_slope {W : WeierstrassCurve.Affine ℚ_[q]}
    (hI : IsIntegralCurve W) {x₀ y₀ x y : ℚ_[q]}
    (h₀ : W.Nonsingular x₀ y₀) (h : W.Nonsingular x y)
    {R : ℝ} (hR : 0 < R) (hxne : x ≠ x₀) (hxclose : ‖x - x₀‖ < 1)
    (hslope : max (max ((q : ℝ) ^ 2) (R⁻¹ + 1)) (max ‖x₀‖ 1 + 1) <
      ‖W.slope x x₀ y (W.negY x₀ y₀)‖) :
    inE2 W (.some x y h - .some x₀ y₀ h₀) ∧
    ‖zCoord W (.some x y h - .some x₀ y₀ h₀)‖ < R := by
  set B : ℝ := max (max ((q : ℝ) ^ 2) (R⁻¹ + 1)) (max ‖x₀‖ 1 + 1)
  set ybar := W.negY x₀ y₀
  set ℓ := W.slope x x₀ y ybar
  have hB_q2 : (q : ℝ) ^ 2 ≤ B := le_trans (le_max_left _ _) (le_max_left _ _)
  have hB_R : R⁻¹ + 1 ≤ B := le_trans (le_max_right _ _) (le_max_left _ _)
  have hB_x0 : max ‖x₀‖ 1 + 1 ≤ B := le_max_right _ _
  have hB1 : 1 < B := by linarith [le_max_right ‖x₀‖ (1 : ℝ)]
  have hℓ_gt1 : 1 < ‖ℓ‖ := hB1.trans hslope
  have hℓ_pos : 0 < ‖ℓ‖ := zero_lt_one.trans hℓ_gt1
  have hℓ_lt_sq : ‖ℓ‖ < ‖ℓ‖ ^ 2 := by nlinarith
  have hx_le : ‖x‖ ≤ max ‖x₀‖ 1 := by
    have : x = x₀ + (x - x₀) := by ring
    rw [this]
    exact (Padic.nonarchimedean _ _).trans (max_le_max_left _ hxclose.le)
  have hneg : -WeierstrassCurve.Affine.Point.some x₀ y₀ h₀ =
      .some x₀ ybar ((W.nonsingular_neg x₀ y₀).mpr h₀) := by
    simp only [WeierstrassCurve.Affine.Point.neg_some, ybar]
  have hsub_eq : WeierstrassCurve.Affine.Point.some x y h - .some x₀ y₀ h₀ =
      .some (W.addX x x₀ ℓ) (W.addY x x₀ y ℓ)
        (W.nonsingular_add h ((W.nonsingular_neg x₀ y₀).mpr h₀) (fun hc => hxne hc.1)) := by
    rw [sub_eq_add_neg, hneg, WeierstrassCurve.Affine.Point.add_some (fun hc => hxne hc.1)]
  rw [hsub_eq]
  set x₃ := W.addX x x₀ ℓ
  set y₃ := W.addY x x₀ y ℓ
  have hns₃ : W.Nonsingular x₃ y₃ :=
    W.nonsingular_add h ((W.nonsingular_neg x₀ y₀).mpr h₀) (fun hc => hxne hc.1)
  have hrem_lt : ‖W.a₁ * ℓ - W.a₂ - x - x₀‖ < ‖ℓ ^ 2‖ := by
    rw [norm_pow]
    have t1 : ‖W.a₁ * ℓ‖ < ‖ℓ‖ ^ 2 := by
      rw [norm_mul]
      calc ‖W.a₁‖ * ‖ℓ‖ ≤ 1 * ‖ℓ‖ := mul_le_mul_of_nonneg_right hI.a₁_le hℓ_pos.le
        _ = ‖ℓ‖ := one_mul _
        _ < ‖ℓ‖ ^ 2 := hℓ_lt_sq
    have t2 : ‖W.a₂‖ < ‖ℓ‖ ^ 2 := hI.a₂_le.trans_lt (hℓ_gt1.trans hℓ_lt_sq)
    have t3 : ‖x‖ < ‖ℓ‖ ^ 2 := by
      calc ‖x‖ ≤ max ‖x₀‖ 1 := hx_le
        _ < B := by linarith
        _ < ‖ℓ‖ := hslope
        _ < ‖ℓ‖ ^ 2 := hℓ_lt_sq
    have t4 : ‖x₀‖ < ‖ℓ‖ ^ 2 := by
      calc ‖x₀‖ ≤ max ‖x₀‖ 1 := le_max_left _ _
        _ < B := by linarith
        _ < ‖ℓ‖ := hslope
        _ < ‖ℓ‖ ^ 2 := hℓ_lt_sq
    have h12 : ‖W.a₁ * ℓ - W.a₂‖ < ‖ℓ‖ ^ 2 :=
      (padic_norm_sub_le _ _).trans_lt (max_lt t1 t2)
    have h123 : ‖W.a₁ * ℓ - W.a₂ - x‖ < ‖ℓ‖ ^ 2 :=
      (padic_norm_sub_le _ _).trans_lt (max_lt h12 t3)
    exact (padic_norm_sub_le _ _).trans_lt (max_lt h123 t4)
  have hx₃_norm : ‖x₃‖ = ‖ℓ‖ ^ 2 := by
    have hx₃_eq : x₃ = ℓ ^ 2 + (W.a₁ * ℓ - W.a₂ - x - x₀) := by
      simp only [x₃, WeierstrassCurve.Affine.addX]; ring
    rw [hx₃_eq, padic_norm_add_eq_left_of_lt hrem_lt, norm_pow]
  have hx₃_gt1 : 1 < ‖x₃‖ := by rw [hx₃_norm]; exact hℓ_gt1.trans hℓ_lt_sq
  have hy₃_sq : ‖y₃‖ ^ 2 = ‖x₃‖ ^ 3 := integral_norm_y_sq_eq_x_cube hI hns₃.1 (Or.inl hx₃_gt1)
  have hy₃_norm : ‖y₃‖ = ‖ℓ‖ ^ 3 := by
    have hsq : ‖y₃‖ ^ 2 = (‖ℓ‖ ^ 3) ^ 2 := by rw [hy₃_sq, hx₃_norm]; ring
    have hnonneg : 0 ≤ ‖ℓ‖ ^ 3 := pow_nonneg hℓ_pos.le 3
    nlinarith [norm_nonneg y₃]
  have hq4 : (q : ℝ) ^ 4 ≤ ‖x₃‖ := by
    rw [hx₃_norm]
    have hq2_lt : (q : ℝ) ^ 2 < ‖ℓ‖ := hB_q2.trans_lt hslope
    have hq2_nn : (0 : ℝ) ≤ (q : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  have hq6 : (q : ℝ) ^ 6 ≤ ‖y₃‖ := by
    rw [hy₃_norm]
    have hq2_lt : (q : ℝ) ^ 2 < ‖ℓ‖ := hB_q2.trans_lt hslope
    calc (q : ℝ) ^ 6 = ((q : ℝ) ^ 2) ^ 3 := by ring
      _ ≤ ‖ℓ‖ ^ 3 := pow_le_pow_left₀ (sq_nonneg _) hq2_lt.le 3
  refine ⟨⟨hq4, hq6⟩, ?_⟩
  simp only [zCoord, norm_div, norm_neg]
  change ‖x₃‖ / ‖y₃‖ < R
  rw [hx₃_norm, hy₃_norm]
  have hdiv : ‖ℓ‖ ^ 2 / ‖ℓ‖ ^ 3 = ‖ℓ‖⁻¹ := by field_simp [hℓ_pos.ne']
  rw [hdiv]
  have hR_lt : R⁻¹ < ‖ℓ‖ := by linarith
  have hRinv_pos : 0 < R⁻¹ := inv_pos.mpr hR
  simpa [inv_inv] using inv_strictAnti₀ hRinv_pos hR_lt

lemma diff_inE2_and_small_of_close {W : WeierstrassCurve.Affine ℚ_[q]}
    (hI : IsIntegralCurve W) {x₀ y₀ : ℚ_[q]} (h₀ : W.Nonsingular x₀ y₀)
    {R : ℝ} (hR : 0 < R) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (x y : ℚ_[q]) (h : W.Nonsingular x y),
        ‖x - x₀‖ < δ → ‖y - y₀‖ < δ →
        inE2 W (.some x y h - .some x₀ y₀ h₀) ∧
        ‖zCoord W (.some x y h - .some x₀ y₀ h₀)‖ < R := by
  set B : ℝ := max (max ((q : ℝ) ^ 2) (R⁻¹ + 1)) (max ‖x₀‖ 1 + 1)
  set ybar := W.negY x₀ y₀
  have hB_pos : 0 < B := by
    have : (1 : ℝ) ≤ max ‖x₀‖ 1 := le_max_right _ _
    linarith [le_max_right (max ((q : ℝ) ^ 2) (R⁻¹ + 1)) (max ‖x₀‖ 1 + 1)]
  by_cases hy0 : y₀ ≠ ybar
  · set d : ℝ := ‖y₀ - ybar‖
    have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hy0)
    refine ⟨min 1 (min (d / 2) (d / (2 * B))), by positivity, fun x y h hx hy => ?_⟩
    by_cases hxx : x = x₀
    · have hsub_zero : WeierstrassCurve.Affine.Point.some x y h - .some x₀ y₀ h₀ = 0 := by
        have hY := (WeierstrassCurve.Affine.Point.X_eq_iff (h₁ := h) (h₂ := h₀)).mp hxx
        rcases hY with hy_eq | hy_neg
        · rw [hy_eq, sub_self]
        · exfalso
          simp only [WeierstrassCurve.Affine.Point.neg_some,
            WeierstrassCurve.Affine.Point.some.injEq] at hy_neg
          have h1 : ‖y - y₀‖ < d / 2 := hy.trans_le ((min_le_right _ _).trans (min_le_left _ _))
          rw [hy_neg.2] at h1
          have h2 : ‖ybar - y₀‖ = d := by rw [norm_sub_rev]
          linarith
      rw [hsub_zero]
      exact ⟨trivial, by simpa [zCoord] using hR⟩
    · have hx1 : ‖x - x₀‖ < 1 := hx.trans_le (min_le_left _ _)
      have hy_lt : ‖y - y₀‖ < d := by
        have := hy.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        linarith
      have hnum : ‖y - ybar‖ = d := by
        have heq : y - ybar = (y₀ - ybar) + (y - y₀) := by ring
        rw [heq]
        exact padic_norm_add_eq_left_of_lt hy_lt
      have hx_pos : 0 < ‖x - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxx)
      have hx_lt : ‖x - x₀‖ < d / (2 * B) :=
        hx.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have hslope_gt : B < ‖W.slope x x₀ y ybar‖ := by
        rw [W.slope_of_X_ne hxx, norm_div, hnum]
        rw [lt_div_iff₀ hx_pos]
        have hmul : 2 * B * ‖x - x₀‖ < d := by
          have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * B)).mp hx_lt
          linarith
        nlinarith
      exact diff_inE2_of_large_slope hI h₀ h hR hxx hx1 hslope_gt
  · push Not at hy0
    have h2y0 : 2 * y₀ + W.a₁ * x₀ + W.a₃ = 0 := by
      have : y₀ = -y₀ - W.a₁ * x₀ - W.a₃ := hy0
      linear_combination this
    set D₀ : ℚ_[q] := 3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀
    have hD₀_ne : D₀ ≠ 0 := by
      have hns := ((W.nonsingular_iff x₀ y₀).mp h₀).2
      have hnot2 : ¬ (y₀ ≠ -y₀ - W.a₁ * x₀ - W.a₃) := not_not.mpr hy0
      have h1 : W.a₁ * y₀ ≠ 3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ := hns.resolve_right hnot2
      intro h0
      apply h1
      linear_combination -h0
    have hD₀_pos : 0 < ‖D₀‖ := norm_pos_iff.mpr hD₀_ne
    set M₀ : ℝ := max ‖x₀‖ 1
    have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨min 1 (min (‖D₀‖ / (2 * M₀)) (‖D₀‖ / (2 * (B ^ 2 + B)))),
      by positivity, fun x y h hx hy => ?_⟩
    by_cases hxx : x = x₀
    · have hsub_zero : WeierstrassCurve.Affine.Point.some x y h - .some x₀ y₀ h₀ = 0 := by
        have hY := (WeierstrassCurve.Affine.Point.X_eq_iff (h₁ := h) (h₂ := h₀)).mp hxx
        rcases hY with hy_eq | hy_neg
        · rw [hy_eq, sub_self]
        · simp only [WeierstrassCurve.Affine.Point.neg_some,
            WeierstrassCurve.Affine.Point.some.injEq] at hy_neg
          have hy_eq : y = y₀ := by rw [hy_neg.2]; exact hy0.symm
          have hpt : WeierstrassCurve.Affine.Point.some x y h = .some x₀ y₀ h₀ :=
            (WeierstrassCurve.Affine.Point.some.injEq ..).mpr ⟨hxx, hy_eq⟩
          rw [hpt, sub_self]
      rw [hsub_zero]
      exact ⟨trivial, by simpa [zCoord] using hR⟩
    · have hx1 : ‖x - x₀‖ < 1 := hx.trans_le (min_le_left _ _)
      have hxM : ‖x - x₀‖ < ‖D₀‖ / (2 * M₀) :=
        hx.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hxB : ‖x - x₀‖ < ‖D₀‖ / (2 * (B ^ 2 + B)) :=
        hx.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      set P : ℚ_[q] := x ^ 2 + x * x₀ + x₀ ^ 2 + W.a₂ * (x + x₀) + W.a₄ - W.a₁ * y₀
      have hP_diff : P - D₀ = (x - x₀) * ((x - x₀) + 3 * x₀ + W.a₂) := by
        simp only [P, D₀]; ring
      have hfac_le : ‖(x - x₀) + 3 * x₀ + W.a₂‖ ≤ M₀ := by
        refine (padic_norm_sum_three_le _ _ _).trans (max_le (max_le ?_ ?_) ?_)
        · exact hx1.le.trans (le_max_right _ _)
        · rw [norm_mul]
          have h3 : ‖(3 : ℚ_[q])‖ ≤ 1 := by exact_mod_cast padic_norm_nat_le_one (q := q) 3
          exact (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)).trans
            (by rw [one_mul]; exact le_max_left _ _)
        · exact hI.a₂_le.trans (le_max_right _ _)
      have hP_diff_lt : ‖P - D₀‖ < ‖D₀‖ := by
        rw [hP_diff, norm_mul]
        calc ‖x - x₀‖ * ‖(x - x₀) + 3 * x₀ + W.a₂‖
            ≤ ‖x - x₀‖ * M₀ := mul_le_mul_of_nonneg_left hfac_le (norm_nonneg _)
          _ < (‖D₀‖ / (2 * M₀)) * M₀ := mul_lt_mul_of_pos_right hxM hM₀_pos
          _ = ‖D₀‖ / 2 := by field_simp [hM₀_pos.ne']
          _ < ‖D₀‖ := by linarith
      have hP_norm : ‖P‖ = ‖D₀‖ := by
        have heq : P = D₀ + (P - D₀) := by ring
        rw [heq]
        exact padic_norm_add_eq_left_of_lt hP_diff_lt
      set ℓ := W.slope x x₀ y ybar
      have hℓ_eq : ℓ = (y - y₀) / (x - x₀) := by
        simp only [ℓ, W.slope_of_X_ne hxx, ybar, ← hy0]
      have hEq1 : y ^ 2 + W.a₁ * x * y + W.a₃ * y =
          x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ := (W.equation_iff x y).mp h.1
      have hEq0 : y₀ ^ 2 + W.a₁ * x₀ * y₀ + W.a₃ * y₀ =
          x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆ := (W.equation_iff x₀ y₀).mp h₀.1
      have hquad : ℓ ^ 2 + W.a₁ * ℓ = P / (x - x₀) := by
        have hdx : x - x₀ ≠ 0 := sub_ne_zero.mpr hxx
        rw [hℓ_eq]
        field_simp [hdx]
        simp only [P]
        linear_combination hEq1 - hEq0 - (y - y₀) * h2y0
      have hx_pos : 0 < ‖x - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxx)
      have hquad_gt : B ^ 2 + B < ‖ℓ ^ 2 + W.a₁ * ℓ‖ := by
        rw [hquad, norm_div, hP_norm, lt_div_iff₀ hx_pos]
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (B ^ 2 + B))).mp hxB
        nlinarith
      have hslope_gt : B < ‖ℓ‖ := by
        by_contra hle
        push Not at hle
        have h1 : ‖ℓ ^ 2‖ ≤ B ^ 2 := by
          rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hle 2
        have h2 : ‖W.a₁ * ℓ‖ ≤ B := by
          rw [norm_mul]
          calc ‖W.a₁‖ * ‖ℓ‖ ≤ 1 * B := mul_le_mul hI.a₁_le hle (norm_nonneg _) zero_le_one
            _ = B := one_mul _
        have h3 : ‖ℓ ^ 2 + W.a₁ * ℓ‖ ≤ max (B ^ 2) B :=
          (Padic.nonarchimedean _ _).trans (max_le_max h1 h2)
        have h4 : max (B ^ 2) B ≤ B ^ 2 + B := max_le (by linarith) (by nlinarith)
        linarith
      exact diff_inE2_of_large_slope hI h₀ h hR hxx hx1 hslope_gt

lemma norm_stepW_sub_le_q2 {W : WeierstrassCurve.Affine ℚ_[q]} (hI : IsIntegralCurve W)
    {z w₁ w₂ : ℚ_[q]} (hz : ‖z‖ ≤ ((q : ℝ) ^ 2)⁻¹)
    (hw₁' : ‖w₁‖ ≤ ((q : ℝ) ^ 2)⁻¹) (hw₂' : ‖w₂‖ ≤ ((q : ℝ) ^ 2)⁻¹) :
    ‖stepW W z w₁ - stepW W z w₂‖ ≤ ((q : ℝ) ^ 2)⁻¹ * ‖w₁ - w₂‖ := by
  have hz1 : ‖z‖ ≤ 1 := hz.trans q_inv_sq_lt_one.le
  have hzn : 0 ≤ ‖z‖ := norm_nonneg z
  have hfact : stepW W z w₁ - stepW W z w₂ =
      (W.a₁ * z + W.a₂ * z ^ 2 + W.a₃ * (w₁ + w₂) + W.a₄ * z * (w₁ + w₂) +
        W.a₆ * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)) * (w₁ - w₂) := by
    simp only [stepW]; ring
  rw [hfact, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have h12 : ‖w₁ + w₂‖ ≤ ((q : ℝ) ^ 2)⁻¹ := (Padic.nonarchimedean w₁ w₂).trans (max_le hw₁' hw₂')
  have h12_1 : ‖w₁ + w₂‖ ≤ 1 := h12.trans q_inv_sq_lt_one.le
  have hw1_1 : ‖w₁‖ ≤ 1 := hw₁'.trans q_inv_sq_lt_one.le
  have hw2_1 : ‖w₂‖ ≤ 1 := hw₂'.trans q_inv_sq_lt_one.le
  have hb1 : ‖W.a₁ * z‖ ≤ ((q : ℝ) ^ 2)⁻¹ := by
    rw [norm_mul]; exact (mul_le_mul hI.a₁_le hz hzn zero_le_one).trans (by ring_nf; rfl)
  have hb2 : ‖W.a₂ * z ^ 2‖ ≤ ((q : ℝ) ^ 2)⁻¹ := by
    rw [norm_mul, norm_pow]
    calc ‖W.a₂‖ * ‖z‖ ^ 2 ≤ 1 * (‖z‖ * 1) := by
          gcongr; exact hI.a₂_le; rw [sq]; exact mul_le_mul_of_nonneg_left hz1 hzn
      _ = ‖z‖ := by ring
      _ ≤ ((q : ℝ) ^ 2)⁻¹ := hz
  have hb3 : ‖W.a₃ * (w₁ + w₂)‖ ≤ ((q : ℝ) ^ 2)⁻¹ := by
    rw [norm_mul]; exact (mul_le_mul hI.a₃_le h12 (norm_nonneg _) zero_le_one).trans (by ring_nf; rfl)
  have hb4 : ‖W.a₄ * z * (w₁ + w₂)‖ ≤ ((q : ℝ) ^ 2)⁻¹ := by
    rw [norm_mul, norm_mul]
    calc ‖W.a₄‖ * ‖z‖ * ‖w₁ + w₂‖ ≤ 1 * ((q : ℝ) ^ 2)⁻¹ * 1 := by
          gcongr; exact hI.a₄_le
      _ = ((q : ℝ) ^ 2)⁻¹ := by ring
  have hb5 : ‖W.a₆ * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)‖ ≤ ((q : ℝ) ^ 2)⁻¹ := by
    rw [norm_mul]
    have hq1 : ‖w₁ ^ 2‖ ≤ ((q : ℝ) ^ 2)⁻¹ := by
      rw [norm_pow, sq]; exact (mul_le_mul hw₁' hw1_1 (norm_nonneg _) q_inv_sq_pos.le).trans (by ring_nf; rfl)
    have hq2 : ‖w₁ * w₂‖ ≤ ((q : ℝ) ^ 2)⁻¹ := by
      rw [norm_mul]; exact (mul_le_mul hw₁' hw2_1 (norm_nonneg _) q_inv_sq_pos.le).trans (by ring_nf; rfl)
    have hq3 : ‖w₂ ^ 2‖ ≤ ((q : ℝ) ^ 2)⁻¹ := by
      rw [norm_pow, sq]; exact (mul_le_mul hw₂' hw2_1 (norm_nonneg _) q_inv_sq_pos.le).trans (by ring_nf; rfl)
    have hsum : ‖w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2‖ ≤ ((q : ℝ) ^ 2)⁻¹ :=
      (padic_norm_sum_three_le _ _ _).trans (max_le (max_le hq1 hq2) hq3)
    exact (mul_le_mul hI.a₆_le hsum (norm_nonneg _) zero_le_one).trans (by ring_nf; rfl)
  refine (Padic.nonarchimedean _ _).trans (max_le ?_ hb5)
  refine (Padic.nonarchimedean _ _).trans (max_le ?_ hb4)
  refine (Padic.nonarchimedean _ _).trans (max_le ?_ hb3)
  exact (Padic.nonarchimedean _ _).trans (max_le hb1 hb2)

lemma lutzW_lipschitz {W : WeierstrassCurve.Affine ℚ_[q]} (hI : IsIntegralCurve W)
    {z₁ z₂ w₁ w₂ : ℚ_[q]}
    (hz₁ : ‖z₁‖ ≤ ((q : ℝ) ^ 2)⁻¹) (hz₂ : ‖z₂‖ ≤ ((q : ℝ) ^ 2)⁻¹)
    (hw₁ : ‖w₁‖ ≤ ‖z₁‖ ^ 3) (hw₂ : ‖w₂‖ ≤ ‖z₂‖ ^ 3)
    (hfix₁ : w₁ = stepW W z₁ w₁) (hfix₂ : w₂ = stepW W z₂ w₂) :
    ‖w₁ - w₂‖ ≤ ‖z₁ - z₂‖ := by
  have hz1_1 : ‖z₁‖ ≤ 1 := hz₁.trans q_inv_sq_lt_one.le
  have hz2_1 : ‖z₂‖ ≤ 1 := hz₂.trans q_inv_sq_lt_one.le
  have hw1_1 : ‖w₁‖ ≤ 1 := hw₁.trans (pow_le_one₀ (norm_nonneg _) hz1_1)
  have hw1_le : ‖w₁‖ ≤ ((q : ℝ) ^ 2)⁻¹ :=
    hw₁.trans (le_trans (pow_le_pow_of_le_one (norm_nonneg _) hz1_1 (by norm_num : 1 ≤ 3))
      (by simpa using hz₁))
  have hw2_le : ‖w₂‖ ≤ ((q : ℝ) ^ 2)⁻¹ :=
    hw₂.trans (le_trans (pow_le_pow_of_le_one (norm_nonneg _) hz2_1 (by norm_num : 1 ≤ 3))
      (by simpa using hz₂))
  have hstep_z : ‖stepW W z₁ w₁ - stepW W z₂ w₁‖ ≤ ‖z₁ - z₂‖ := by
    have hfac : stepW W z₁ w₁ - stepW W z₂ w₁ =
        (z₁ - z₂) * (z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2 + W.a₁ * w₁ +
          W.a₂ * (z₁ + z₂) * w₁ + W.a₄ * w₁ ^ 2) := by
      simp only [stepW]; ring
    rw [hfac, norm_mul]
    have hle1 : ‖z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2 + W.a₁ * w₁ +
        W.a₂ * (z₁ + z₂) * w₁ + W.a₄ * w₁ ^ 2‖ ≤ 1 := by
      have t1 : ‖z₁ ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz1_1
      have t2 : ‖z₁ * z₂‖ ≤ 1 := by
        rw [norm_mul]; exact mul_le_one₀ hz1_1 (norm_nonneg _) hz2_1
      have t3 : ‖z₂ ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz2_1
      have t4 : ‖W.a₁ * w₁‖ ≤ 1 := by
        rw [norm_mul]; exact mul_le_one₀ hI.a₁_le (norm_nonneg _) hw1_1
      have t5 : ‖W.a₂ * (z₁ + z₂) * w₁‖ ≤ 1 := by
        rw [norm_mul, norm_mul]
        have hz12 : ‖z₁ + z₂‖ ≤ 1 := (Padic.nonarchimedean _ _).trans (max_le hz1_1 hz2_1)
        exact mul_le_one₀ (mul_le_one₀ hI.a₂_le (norm_nonneg _) hz12) (norm_nonneg _) hw1_1
      have t6 : ‖W.a₄ * w₁ ^ 2‖ ≤ 1 := by
        rw [norm_mul, norm_pow]
        exact mul_le_one₀ hI.a₄_le (pow_nonneg (norm_nonneg _) 2) (pow_le_one₀ (norm_nonneg _) hw1_1)
      have h123 : ‖z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2‖ ≤ 1 :=
        (padic_norm_sum_three_le _ _ _).trans (max_le (max_le t1 t2) t3)
      have h1234 : ‖z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2 + W.a₁ * w₁‖ ≤ 1 :=
        (Padic.nonarchimedean _ _).trans (max_le h123 t4)
      have h12345 : ‖z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2 + W.a₁ * w₁ + W.a₂ * (z₁ + z₂) * w₁‖ ≤ 1 :=
        (Padic.nonarchimedean _ _).trans (max_le h1234 t5)
      exact (Padic.nonarchimedean _ _).trans (max_le h12345 t6)
    calc ‖z₁ - z₂‖ * ‖z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2 + W.a₁ * w₁ +
            W.a₂ * (z₁ + z₂) * w₁ + W.a₄ * w₁ ^ 2‖
        ≤ ‖z₁ - z₂‖ * 1 := mul_le_mul_of_nonneg_left hle1 (norm_nonneg _)
      _ = ‖z₁ - z₂‖ := mul_one _
  have hstep_w : ‖stepW W z₂ w₁ - stepW W z₂ w₂‖ ≤ ((q : ℝ) ^ 2)⁻¹ * ‖w₁ - w₂‖ :=
    norm_stepW_sub_le_q2 hI hz₂ hw1_le hw2_le
  have htri : ‖w₁ - w₂‖ ≤ max ‖z₁ - z₂‖ (((q : ℝ) ^ 2)⁻¹ * ‖w₁ - w₂‖) := by
    have heq : w₁ - w₂ = (stepW W z₁ w₁ - stepW W z₂ w₁) + (stepW W z₂ w₁ - stepW W z₂ w₂) := by
      rw [← hfix₁, ← hfix₂]; ring
    calc ‖w₁ - w₂‖
        = ‖(stepW W z₁ w₁ - stepW W z₂ w₁) + (stepW W z₂ w₁ - stepW W z₂ w₂)‖ := by rw [heq]
      _ ≤ max ‖stepW W z₁ w₁ - stepW W z₂ w₁‖ ‖stepW W z₂ w₁ - stepW W z₂ w₂‖ :=
          Padic.nonarchimedean _ _
      _ ≤ max ‖z₁ - z₂‖ (((q : ℝ) ^ 2)⁻¹ * ‖w₁ - w₂‖) := max_le_max hstep_z hstep_w
  by_contra hgt
  push Not at hgt
  have hpos : 0 < ‖w₁ - w₂‖ := lt_of_le_of_lt (norm_nonneg _) hgt
  have hle2 : ‖w₁ - w₂‖ ≤ ((q : ℝ) ^ 2)⁻¹ * ‖w₁ - w₂‖ := by
    rcases max_cases ‖z₁ - z₂‖ (((q : ℝ) ^ 2)⁻¹ * ‖w₁ - w₂‖) with ⟨hmax, _⟩ | ⟨hmax, _⟩
    · linarith
    · linarith
  have hlt1 : ((q : ℝ) ^ 2)⁻¹ * ‖w₁ - w₂‖ < 1 * ‖w₁ - w₂‖ :=
    mul_lt_mul_of_pos_right q_inv_sq_lt_one hpos
  linarith

lemma tendsto_lutzLog_lutzPt {W : WeierstrassCurve.Affine ℚ_[q]} [W.IsElliptic]
    (hI : IsIntegralCurve W)
    {z_seq : ℕ → ℚ_[q]} (hz_seq : ∀ n, ‖z_seq n‖ ≤ ((q : ℝ) ^ 2)⁻¹)
    {z₀ : ℚ_[q]} (hz₀ : ‖z₀‖ ≤ ((q : ℝ) ^ 2)⁻¹)
    (htend : Tendsto z_seq atTop (𝓝 z₀)) :
    Tendsto (fun n => lutzLog W (lutzPt hI (z_seq n) (hz_seq n)))
      atTop (𝓝 (lutzLog W (lutzPt hI z₀ hz₀))) := by
  by_cases hz0 : z₀ = 0
  · subst hz0
    have hl0 : lutzLog W (lutzPt hI 0 hz₀) = 0 := by
      have : lutzPt hI 0 hz₀ = 0 := by simp [lutzPt]
      rw [this, lutzLog_zero]
    rw [hl0, tendsto_zero_iff_norm_tendsto_zero]
    have heq : (fun n => ‖lutzLog W (lutzPt hI (z_seq n) (hz_seq n))‖) = fun n => ‖z_seq n‖ := by
      funext n
      rw [norm_lutzLog_eq hI (lutzPt_inE2 hI (z_seq n) (hz_seq n)),
        zCoord_lutzPt hI (z_seq n) (hz_seq n)]
    rw [heq]
    exact tendsto_zero_iff_norm_tendsto_zero.mp htend
  · rw [Metric.tendsto_atTop]
    intro R hR
    set P₀ := lutzPt hI z₀ hz₀
    have hP₀_in : inE2 W P₀ := lutzPt_inE2 hI z₀ hz₀
    have hzP₀ : zCoord W P₀ = z₀ := zCoord_lutzPt hI z₀ hz₀
    have hP₀_ne : P₀ ≠ 0 := by
      intro h0; rw [h0] at hzP₀; exact hz0 hzP₀.symm
    cases hP₀_eq : P₀ with
    | zero => exact False.elim (hP₀_ne hP₀_eq)
    | some x₀ y₀ h₀ =>
      have hc₀ := inE2_coords hI h₀ (by rw [← hP₀_eq]; exact hP₀_in)
      have hz₀_eq : -x₀ / y₀ = z₀ := by rw [← hzP₀, hP₀_eq]; rfl
      set w₀ := -1 / y₀
      have hw₀_ne : w₀ ≠ 0 := hc₀.2.1
      have hw₀_norm : ‖w₀‖ ≤ ‖z₀‖ ^ 3 := by rw [← hz₀_eq]; exact hc₀.2.2.2.1.le
      have hw₀_fix : w₀ = stepW W z₀ w₀ := by rw [← hz₀_eq]; exact hc₀.2.2.2.2.1
      have hx₀_eq : x₀ = z₀ / w₀ := by rw [← hz₀_eq]; exact hc₀.2.2.2.2.2.1
      have hy₀_eq : y₀ = -1 / w₀ := hc₀.2.2.2.2.2.2
      obtain ⟨δ, hδ, hclose⟩ := diff_inE2_and_small_of_close hI h₀ hR
      let w_seq : ℕ → ℚ_[q] := fun n => wCoord W (lutzPt hI (z_seq n) (hz_seq n))
      have hw_tend : Tendsto w_seq atTop (𝓝 w₀) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ε hε
        refine ⟨N, fun n hn => ?_⟩
        rw [dist_eq_norm]
        by_cases hzn : z_seq n = 0
        · have hwn0 : w_seq n = 0 := by simp [w_seq, lutzPt, hzn, wCoord]
          have hle := lutzW_lipschitz hI (w₁ := w_seq n) (w₂ := w₀) (hz_seq n) hz₀
            (by rw [hwn0, norm_zero]; positivity) hw₀_norm
            (by rw [hwn0, hzn]; simp [stepW]) hw₀_fix
          exact hle.trans_lt (by simpa [dist_eq_norm] using hN n hn)
        · set Pn := lutzPt hI (z_seq n) (hz_seq n)
          have hPn_in : inE2 W Pn := lutzPt_inE2 hI (z_seq n) (hz_seq n)
          have hzPn : zCoord W Pn = z_seq n := zCoord_lutzPt hI (z_seq n) (hz_seq n)
          have hPn_ne : Pn ≠ 0 := by intro h0; rw [h0] at hzPn; exact hzn hzPn.symm
          cases hPn_eq : Pn with
          | zero => exact False.elim (hPn_ne hPn_eq)
          | some xn yn hn' =>
            have hcn := inE2_coords hI hn' (by rw [← hPn_eq]; exact hPn_in)
            have hzn_eq : -xn / yn = z_seq n := by rw [← hzPn, hPn_eq]; rfl
            have hwn_eq : w_seq n = -1 / yn := by simp [w_seq, Pn, hPn_eq, wCoord]
            rw [hwn_eq]
            have hle := lutzW_lipschitz hI (w₁ := -1 / yn) (w₂ := w₀) (hz_seq n) hz₀
              (by rw [← hzn_eq]; exact hcn.2.2.2.1.le) hw₀_norm
              (by rw [← hzn_eq]; exact hcn.2.2.2.2.1) hw₀_fix
            exact hle.trans_lt (by simpa [dist_eq_norm] using hN n hn)
      have hx_tend : Tendsto (fun n => z_seq n / w_seq n) atTop (𝓝 x₀) := by
        rw [hx₀_eq]; exact htend.div hw_tend hw₀_ne
      have hy_tend : Tendsto (fun n => (-1 : ℚ_[q]) / w_seq n) atTop (𝓝 y₀) := by
        rw [hy₀_eq]; exact tendsto_const_nhds.div hw_tend hw₀_ne
      have hne_ev : ∀ᶠ n in atTop, z_seq n ≠ 0 :=
        htend.eventually (isOpen_ne.mem_nhds hz0)
      have hx_ev : ∀ᶠ n in atTop, ‖z_seq n / w_seq n - x₀‖ < δ := by
        have := (Metric.tendsto_atTop.mp hx_tend) δ hδ
        rcases this with ⟨N, hN⟩
        exact Filter.eventually_atTop.mpr ⟨N, fun n hn => by simpa [dist_eq_norm] using hN n hn⟩
      have hy_ev : ∀ᶠ n in atTop, ‖(-1 : ℚ_[q]) / w_seq n - y₀‖ < δ := by
        have := (Metric.tendsto_atTop.mp hy_tend) δ hδ
        rcases this with ⟨N, hN⟩
        exact Filter.eventually_atTop.mpr ⟨N, fun n hn => by simpa [dist_eq_norm] using hN n hn⟩
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hne_ev.and (hx_ev.and hy_ev))
      refine ⟨N, fun n hn => ?_⟩
      obtain ⟨hzn, hxd, hyd⟩ := hN n hn
      set Pn := lutzPt hI (z_seq n) (hz_seq n)
      have hPn_in : inE2 W Pn := lutzPt_inE2 hI (z_seq n) (hz_seq n)
      have hzPn : zCoord W Pn = z_seq n := zCoord_lutzPt hI (z_seq n) (hz_seq n)
      have hPn_ne : Pn ≠ 0 := by intro h0; rw [h0] at hzPn; exact hzn hzPn.symm
      cases hPn_eq : Pn with
      | zero => exact False.elim (hPn_ne hPn_eq)
      | some xn yn hn' =>
        have hcn := inE2_coords hI hn' (by rw [← hPn_eq]; exact hPn_in)
        have hzn_eq : -xn / yn = z_seq n := by rw [← hzPn, hPn_eq]; rfl
        have hwn_eq : w_seq n = -1 / yn := by simp [w_seq, Pn, hPn_eq, wCoord]
        have hxn_eq : xn = z_seq n / w_seq n := by
          rw [← hzn_eq, hwn_eq]; exact hcn.2.2.2.2.2.1
        have hyn_eq : yn = -1 / w_seq n := by rw [hwn_eq]; exact hcn.2.2.2.2.2.2
        have hcl := hclose xn yn hn' (by rwa [hxn_eq]) (by rwa [hyn_eq])
        rw [dist_eq_norm]
        have hPn_in' : inE2 W (.some xn yn hn') := by rwa [← hPn_eq]
        have hP₀_in' : inE2 W (.some x₀ y₀ h₀) := by rwa [← hP₀_eq]
        rw [← lutzLog_sub hI hPn_in' hP₀_in', norm_lutzLog_eq hI hcl.1]
        exact hcl.2

lemma isCompact_q2_ball : IsCompact {z : ℚ_[q] | ‖z‖ ≤ ((q : ℝ) ^ 2)⁻¹} := by
  have hset : {z : ℚ_[q] | ‖z‖ ≤ ((q : ℝ) ^ 2)⁻¹} =
      (fun a : ℤ_[q] => (q : ℚ_[q]) ^ 2 * (a : ℚ_[q])) '' Set.univ := by
    ext z
    simp only [Set.mem_image, Set.mem_univ, true_and]
    change ‖z‖ ≤ ((q : ℝ) ^ 2)⁻¹ ↔ ∃ a : ℤ_[q], (q : ℚ_[q]) ^ 2 * (a : ℚ_[q]) = z
    constructor
    · intro hz
      have hqp : (0 : ℝ) < (q : ℝ) := padic_q_pos
      have hq2 : (q : ℚ_[q]) ^ 2 ≠ 0 := pow_ne_zero 2 padic_q_ne_zero
      have hbn : ‖z / (q : ℚ_[q]) ^ 2‖ ≤ 1 := by
        rw [norm_div, Padic.norm_p_pow, zpow_neg, zpow_natCast, div_inv_eq_mul]
        calc ‖z‖ * (q : ℝ) ^ 2 ≤ ((q : ℝ) ^ 2)⁻¹ * (q : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right hz (sq_nonneg _)
          _ = 1 := inv_mul_cancel₀ (sq_pos_of_pos hqp).ne'
      refine ⟨⟨z / (q : ℚ_[q]) ^ 2, hbn⟩, ?_⟩
      change (q : ℚ_[q]) ^ 2 * (z / (q : ℚ_[q]) ^ 2) = z
      exact mul_div_cancel₀ z hq2
    · rintro ⟨a, rfl⟩
      rw [norm_mul, Padic.norm_p_pow, zpow_neg, zpow_natCast]
      have ha : ‖(a : ℚ_[q])‖ ≤ 1 := PadicInt.norm_le_one a
      calc ((q : ℝ) ^ 2)⁻¹ * ‖(a : ℚ_[q])‖ ≤ ((q : ℝ) ^ 2)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left ha (inv_nonneg.mpr (sq_nonneg _))
        _ = ((q : ℝ) ^ 2)⁻¹ := mul_one _
  rw [hset]
  have hcont : Continuous (fun a : ℤ_[q] => (q : ℚ_[q]) ^ 2 * (a : ℚ_[q])) :=
    continuous_const.mul PadicInt.isOpenEmbedding_coe.continuous
  exact isCompact_univ.image hcont

lemma lutzLog_surjective_on_E2 {W : WeierstrassCurve.Affine ℚ_[q]} [W.IsElliptic]
    (hI : IsIntegralCurve W) {y : ℚ_[q]} (hy : ‖y‖ ≤ ((q : ℝ) ^ 2)⁻¹) :
    ∃ P : W.Point, inE2 W P ∧ lutzLog W P = y := by
  have hqinv_lt : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith [padic_q_ge_two (q := q)])
  have hqinv_nn : (0 : ℝ) ≤ (q : ℝ)⁻¹ := inv_nonneg.mpr padic_q_pos.le
  let step : ∀ n : ℕ, {P : W.Point // inE2 W P ∧ ‖y - lutzLog W P‖ ≤ ((q : ℝ)⁻¹) ^ n * ‖y‖} :=
    Nat.rec
      ⟨0, trivial, by simp [lutzLog_zero]⟩
      (fun n prev =>
        let r := y - lutzLog W prev.1
        have hr_le : ‖r‖ ≤ ((q : ℝ) ^ 2)⁻¹ := by
          calc ‖r‖ ≤ ((q : ℝ)⁻¹) ^ n * ‖y‖ := prev.2.2
            _ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right (pow_le_one₀ hqinv_nn hqinv_lt.le) (norm_nonneg _)
            _ = ‖y‖ := one_mul _
            _ ≤ ((q : ℝ) ^ 2)⁻¹ := hy
        let Q := lutzPt hI r hr_le
        have hQ_in : inE2 W Q := lutzPt_inE2 hI r hr_le
        have hP'_in : inE2 W (prev.1 + Q) := (inE2_add hI prev.2.1 hQ_in).1
        have hrem : ‖y - lutzLog W (prev.1 + Q)‖ ≤ ((q : ℝ)⁻¹) ^ (n + 1) * ‖y‖ := by
          rw [lutzLog_add hI prev.2.1 hQ_in]
          have hsub : y - (lutzLog W prev.1 + lutzLog W Q) = -(lutzLog W Q - zCoord W Q) := by
            rw [zCoord_lutzPt hI r hr_le]; simp only [r]; ring
          rw [hsub, norm_neg]
          calc ‖lutzLog W Q - zCoord W Q‖ ≤ (q : ℝ)⁻¹ * ‖zCoord W Q‖ :=
                lutzLog_sub_zCoord_le hI hQ_in
            _ = (q : ℝ)⁻¹ * ‖r‖ := by rw [zCoord_lutzPt hI r hr_le]
            _ ≤ (q : ℝ)⁻¹ * (((q : ℝ)⁻¹) ^ n * ‖y‖) :=
                mul_le_mul_of_nonneg_left prev.2.2 hqinv_nn
            _ = ((q : ℝ)⁻¹) ^ (n + 1) * ‖y‖ := by rw [pow_succ']; ring
        ⟨prev.1 + Q, hP'_in, hrem⟩)
  let z_seq : ℕ → ℚ_[q] := fun n => zCoord W (step n).1
  have hz_mem : ∀ n, z_seq n ∈ {z : ℚ_[q] | ‖z‖ ≤ ((q : ℝ) ^ 2)⁻¹} :=
    fun n => zCoord_le_of_inE2 hI (step n).2.1
  obtain ⟨z₀, hz₀, φ, hφ_mono, hφ_tend⟩ := isCompact_q2_ball.tendsto_subseq hz_mem
  have hlog_tend : Tendsto (fun n => lutzLog W (step n).1) atTop (𝓝 y) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbd : ∀ n, ‖lutzLog W (step n).1 - y‖ ≤ ((q : ℝ)⁻¹) ^ n * ‖y‖ := fun n => by
      rw [norm_sub_rev]; exact (step n).2.2
    refine squeeze_zero (fun _ => norm_nonneg _) hbd ?_
    simpa [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hqinv_nn hqinv_lt).mul_const ‖y‖
  have hsub1 : Tendsto (fun k => lutzLog W (step (φ k)).1) atTop (𝓝 y) :=
    hlog_tend.comp hφ_mono.tendsto_atTop
  have hstep_eq : ∀ k, (step (φ k)).1 = lutzPt hI (z_seq (φ k)) (hz_mem (φ k)) :=
    fun k => (lutzPt_zCoord hI (step (φ k)).2.1).symm
  have hsub2 : Tendsto (fun k => lutzLog W (step (φ k)).1) atTop
      (𝓝 (lutzLog W (lutzPt hI z₀ hz₀))) := by
    simpa [hstep_eq] using
      tendsto_lutzLog_lutzPt hI (fun k => hz_mem (φ k)) hz₀ hφ_tend
  exact ⟨lutzPt hI z₀ hz₀, lutzPt_inE2 hI z₀ hz₀, tendsto_nhds_unique hsub2 hsub1⟩

noncomputable def lutzIsoFun {W : WeierstrassCurve.Affine ℚ_[q]} [W.IsElliptic]
    (hI : IsIntegralCurve W) (a : ℤ_[q]) : W.Point :=
  (lutzLog_surjective_on_E2 hI (y := (q : ℚ_[q]) ^ 2 * (a : ℚ_[q])) (by
    rw [norm_mul, Padic.norm_p_pow, zpow_neg, zpow_natCast]
    have ha : ‖(a : ℚ_[q])‖ ≤ 1 := PadicInt.norm_le_one a
    calc ((q : ℝ) ^ 2)⁻¹ * ‖(a : ℚ_[q])‖ ≤ ((q : ℝ) ^ 2)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left ha (inv_nonneg.mpr (sq_nonneg _))
      _ = ((q : ℝ) ^ 2)⁻¹ := mul_one _)).choose

lemma lutzIsoFun_spec {W : WeierstrassCurve.Affine ℚ_[q]} [W.IsElliptic]
    (hI : IsIntegralCurve W) (a : ℤ_[q]) :
    inE2 W (lutzIsoFun hI a) ∧ lutzLog W (lutzIsoFun hI a) = (q : ℚ_[q]) ^ 2 * (a : ℚ_[q]) :=
  (lutzLog_surjective_on_E2 hI (y := (q : ℚ_[q]) ^ 2 * (a : ℚ_[q])) (by
    rw [norm_mul, Padic.norm_p_pow, zpow_neg, zpow_natCast]
    have ha : ‖(a : ℚ_[q])‖ ≤ 1 := PadicInt.norm_le_one a
    calc ((q : ℝ) ^ 2)⁻¹ * ‖(a : ℚ_[q])‖ ≤ ((q : ℝ) ^ 2)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left ha (inv_nonneg.mpr (sq_nonneg _))
      _ = ((q : ℝ) ^ 2)⁻¹ := mul_one _)).choose_spec

noncomputable def lutzIsoHom {W : WeierstrassCurve.Affine ℚ_[q]} [W.IsElliptic]
    (hI : IsIntegralCurve W) : ℤ_[q] →+ W.Point where
  toFun := lutzIsoFun hI
  map_zero' := by
    apply lutzLog_injective_on_E2 hI (lutzIsoFun_spec hI 0).1 (show inE2 W 0 from trivial)
    rw [(lutzIsoFun_spec hI 0).2, lutzLog_zero]
    simp
  map_add' a b := by
    have ha := lutzIsoFun_spec hI a
    have hb := lutzIsoFun_spec hI b
    have hab := lutzIsoFun_spec hI (a + b)
    apply lutzLog_injective_on_E2 hI hab.1 (inE2_add hI ha.1 hb.1).1
    rw [hab.2, lutzLog_add hI ha.1 hb.1, ha.2, hb.2]
    push_cast
    ring

lemma lutzIsoHom_surj_E2 {W : WeierstrassCurve.Affine ℚ_[q]} [W.IsElliptic]
    (hI : IsIntegralCurve W) {P : W.Point} (hP : inE2 W P) :
    ∃ a : ℤ_[q], lutzIsoHom hI a = P := by
  have hqp : (0 : ℝ) < (q : ℝ) := padic_q_pos
  have hq2 : (q : ℚ_[q]) ^ 2 ≠ 0 := pow_ne_zero 2 padic_q_ne_zero
  have hln : ‖lutzLog W P‖ ≤ ((q : ℝ) ^ 2)⁻¹ := by
    rw [norm_lutzLog_eq hI hP]
    exact zCoord_le_of_inE2 hI hP
  have han : ‖lutzLog W P / (q : ℚ_[q]) ^ 2‖ ≤ 1 := by
    rw [norm_div, Padic.norm_p_pow, zpow_neg, zpow_natCast, div_inv_eq_mul]
    calc ‖lutzLog W P‖ * (q : ℝ) ^ 2 ≤ ((q : ℝ) ^ 2)⁻¹ * (q : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hln (sq_nonneg _)
      _ = 1 := inv_mul_cancel₀ (sq_pos_of_pos hqp).ne'
  let a : ℤ_[q] := ⟨lutzLog W P / (q : ℚ_[q]) ^ 2, han⟩
  refine ⟨a, ?_⟩
  apply lutzLog_injective_on_E2 hI (lutzIsoFun_spec hI a).1 hP
  rw [(lutzIsoFun_spec hI a).2]
  change (q : ℚ_[q]) ^ 2 * (lutzLog W P / (q : ℚ_[q]) ^ 2) = lutzLog W P
  exact mul_div_cancel₀ _ hq2

end LutzSurj

/- ==========================================================================
   SECTION 4: Finite index of E_2 in E(Q_q) via compactness of Z_q x Z_q
   ========================================================================== -/

section FiniteIndex

variable {q : ℕ} [Fact q.Prime]

lemma finite_quotient_E2 {W : WeierstrassCurve.Affine ℚ_[q]} [W.IsElliptic]
    (hI : IsIntegralCurve W) : Finite (W.Point ⧸ E2Subgroup W hI) := by
  let xMap : ℤ_[q] × ℤ_[q] → ℚ_[q] := fun p => (p.1 : ℚ_[q]) / (q : ℚ_[q]) ^ 2
  let yMap : ℤ_[q] × ℤ_[q] → ℚ_[q] := fun p => (p.2 : ℚ_[q]) / (q : ℚ_[q]) ^ 3
  have hxMap_cont : Continuous xMap :=
    (PadicInt.isOpenEmbedding_coe.continuous.comp continuous_fst).div_const _
  have hyMap_cont : Continuous yMap :=
    (PadicInt.isOpenEmbedding_coe.continuous.comp continuous_snd).div_const _
  let K : Set (ℤ_[q] × ℤ_[q]) := {p | W.Equation (xMap p) (yMap p)}
  have hK_closed : IsClosed K := by
    have hK_eq : K = {p | yMap p ^ 2 + W.a₁ * xMap p * yMap p + W.a₃ * yMap p =
        xMap p ^ 3 + W.a₂ * xMap p ^ 2 + W.a₄ * xMap p + W.a₆} := by
      ext p; exact W.equation_iff (xMap p) (yMap p)
    rw [hK_eq]
    have hL : Continuous (fun p => yMap p ^ 2 + W.a₁ * xMap p * yMap p + W.a₃ * yMap p) :=
      ((hyMap_cont.pow 2).add ((continuous_const.mul hxMap_cont).mul hyMap_cont)).add
        (continuous_const.mul hyMap_cont)
    have hR : Continuous (fun p =>
        xMap p ^ 3 + W.a₂ * xMap p ^ 2 + W.a₄ * xMap p + W.a₆) :=
      (((hxMap_cont.pow 3).add (continuous_const.mul (hxMap_cont.pow 2))).add
        (continuous_const.mul hxMap_cont)).add continuous_const
    exact isClosed_eq hL hR
  have hK_compact : IsCompact K := hK_closed.isCompact
  let ptOfK : K → W.Point := fun p =>
    .some (xMap p.1) (yMap p.1) (W.equation_iff_nonsingular.mp p.2)
  have hcov_ex : ∀ p : K, ∃ δ : ℝ, 0 < δ ∧
      ∀ r : K, ‖xMap r.1 - xMap p.1‖ < δ → ‖yMap r.1 - yMap p.1‖ < δ →
        inE2 W (ptOfK r - ptOfK p) := by
    intro p
    obtain ⟨δ, hδ, hcl⟩ := diff_inE2_and_small_of_close hI
      (W.equation_iff_nonsingular.mp p.2) zero_lt_one
    exact ⟨δ, hδ, fun r hx hy => (hcl (xMap r.1) (yMap r.1)
      (W.equation_iff_nonsingular.mp r.2) hx hy).1⟩
  let δ : K → ℝ := fun p => (hcov_ex p).choose
  let U : K → Set (ℤ_[q] × ℤ_[q]) := fun p =>
    {r | ‖xMap r - xMap p.1‖ < δ p ∧ ‖yMap r - yMap p.1‖ < δ p}
  have hU_open : ∀ p : K, IsOpen (U p) := by
    intro p
    have h1 : IsOpen {r : ℤ_[q] × ℤ_[q] | ‖xMap r - xMap p.1‖ < δ p} :=
      isOpen_lt (hxMap_cont.sub continuous_const).norm continuous_const
    have h2 : IsOpen {r : ℤ_[q] × ℤ_[q] | ‖yMap r - yMap p.1‖ < δ p} :=
      isOpen_lt (hyMap_cont.sub continuous_const).norm continuous_const
    exact h1.inter h2
  have hK_sub : K ⊆ ⋃ p : K, U p := by
    intro p hp
    refine Set.mem_iUnion.mpr ⟨⟨p, hp⟩, ?_⟩
    change ‖xMap p - xMap p‖ < δ ⟨p, hp⟩ ∧ ‖yMap p - yMap p‖ < δ ⟨p, hp⟩
    simp only [sub_self, norm_zero]
    exact ⟨(hcov_ex ⟨p, hp⟩).choose_spec.1, (hcov_ex ⟨p, hp⟩).choose_spec.1⟩
  obtain ⟨S, hS⟩ := hK_compact.elim_finite_subcover U hU_open hK_sub
  let F : Finset (W.Point ⧸ E2Subgroup W hI) :=
    insert (0 : W.Point ⧸ E2Subgroup W hI)
      (S.image (fun p => (ptOfK p : W.Point ⧸ E2Subgroup W hI)))
  have hF_univ : (Set.univ : Set (W.Point ⧸ E2Subgroup W hI)) ⊆ (F : Set _) := by
    intro qP _
    obtain ⟨Q, rfl⟩ := QuotientAddGroup.mk_surjective qP
    by_cases hQ : inE2 W Q
    · have h0 : (Q : W.Point ⧸ E2Subgroup W hI) = 0 :=
        (QuotientAddGroup.eq_zero_iff Q).mpr hQ
      rw [h0]
      exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
    · cases Q with
      | zero => exact False.elim (hQ trivial)
      | some x y hns =>
        have hbd := padic_norm_outside_E2 hI hns hQ
        have hq2 : (q : ℚ_[q]) ^ 2 ≠ 0 := pow_ne_zero 2 padic_q_ne_zero
        have hq3 : (q : ℚ_[q]) ^ 3 ≠ 0 := pow_ne_zero 3 padic_q_ne_zero
        have hqp : (0 : ℝ) < (q : ℝ) := padic_q_pos
        have ha1 : ‖(q : ℚ_[q]) ^ 2 * x‖ ≤ 1 := by
          rw [norm_mul, Padic.norm_p_pow, zpow_neg, zpow_natCast]
          calc ((q : ℝ) ^ 2)⁻¹ * ‖x‖ ≤ ((q : ℝ) ^ 2)⁻¹ * (q : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_left hbd.1 (inv_nonneg.mpr (sq_nonneg _))
            _ = 1 := inv_mul_cancel₀ (sq_pos_of_pos hqp).ne'
        have ha2 : ‖(q : ℚ_[q]) ^ 3 * y‖ ≤ 1 := by
          rw [norm_mul, Padic.norm_p_pow, zpow_neg, zpow_natCast]
          calc ((q : ℝ) ^ 3)⁻¹ * ‖y‖ ≤ ((q : ℝ) ^ 3)⁻¹ * (q : ℝ) ^ 3 :=
                mul_le_mul_of_nonneg_left hbd.2 (inv_nonneg.mpr (pow_nonneg hqp.le 3))
            _ = 1 := inv_mul_cancel₀ (pow_pos hqp 3).ne'
        let r0 : ℤ_[q] × ℤ_[q] := (⟨(q : ℚ_[q]) ^ 2 * x, ha1⟩, ⟨(q : ℚ_[q]) ^ 3 * y, ha2⟩)
        have hxr : xMap r0 = x := by
          change ((q : ℚ_[q]) ^ 2 * x) / (q : ℚ_[q]) ^ 2 = x
          exact mul_div_cancel_left₀ x hq2
        have hyr : yMap r0 = y := by
          change ((q : ℚ_[q]) ^ 3 * y) / (q : ℚ_[q]) ^ 3 = y
          exact mul_div_cancel_left₀ y hq3
        have hr0_mem : r0 ∈ K := by
          change W.Equation (xMap r0) (yMap r0)
          rw [hxr, hyr]
          exact hns.1
        have hr0_cov := hS hr0_mem
        simp only [Set.mem_iUnion] at hr0_cov
        obtain ⟨p, hpS, hr0U⟩ := hr0_cov
        have hdiff : inE2 W (ptOfK ⟨r0, hr0_mem⟩ - ptOfK p) :=
          (hcov_ex p).choose_spec.2 ⟨r0, hr0_mem⟩ hr0U.1 hr0U.2
        have hpt_eq : ptOfK ⟨r0, hr0_mem⟩ = .some x y hns := by
          simp only [ptOfK, WeierstrassCurve.Affine.Point.some.injEq]
          exact ⟨hxr, hyr⟩
        rw [hpt_eq] at hdiff
        have hqeq : (WeierstrassCurve.Affine.Point.some x y hns :
            W.Point ⧸ E2Subgroup W hI) = (ptOfK p : W.Point ⧸ E2Subgroup W hI) := by
          rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
          exact hdiff
        rw [hqeq]
        exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hpS))
  exact Set.finite_univ_iff.mp (F.finite_toSet.subset hF_univ)

lemma exists_pos_nsmul_mem_E2 {W : WeierstrassCurve.Affine ℚ_[q]} [W.IsElliptic]
    (hI : IsIntegralCurve W) :
    ∃ m : ℕ, 0 < m ∧ ∀ Q : W.Point, inE2 W (m • Q) := by
  have hfin : Finite (W.Point ⧸ E2Subgroup W hI) := finite_quotient_E2 hI
  let _ : Fintype (W.Point ⧸ E2Subgroup W hI) := Fintype.ofFinite _
  refine ⟨Fintype.card (W.Point ⧸ E2Subgroup W hI), Fintype.card_pos, fun Q => ?_⟩
  have h0 : Fintype.card (W.Point ⧸ E2Subgroup W hI) •
      (Q : W.Point ⧸ E2Subgroup W hI) = 0 :=
    card_nsmul_eq_zero
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at h0
  exact h0

end FiniteIndex

/- ==========================================================================
   SECTION 5: Mattuck-Lutz theorem for arbitrary elliptic curves over Q_q
   ========================================================================== -/

section MainTheorem

variable {q : ℕ} [Fact q.Prime]

lemma lutz_finite_index_padicInt (W : WeierstrassCurve.Affine ℚ_[q]) [W.IsElliptic] :
    ∃ (i : ℤ_[q] →+ W.Point) (m : ℕ), 0 < m ∧ ∀ Q : W.Point, ∃ y : ℤ_[q], i y = m • Q := by
  obtain ⟨u, hu, hI⟩ := exists_integral_scale W
  let _ : (scaledCurve W u).IsElliptic := scaledCurve_isElliptic W hu
  obtain ⟨m, hm, hmul⟩ := exists_pos_nsmul_mem_E2 (W := scaledCurve W u) hI
  let e : W.Point ≃+ (scaledCurve W u).Point := scaleEquiv W hu
  refine ⟨e.symm.toAddMonoidHom.comp (lutzIsoHom hI), m, hm, fun Q => ?_⟩
  obtain ⟨a, ha⟩ := lutzIsoHom_surj_E2 hI (hmul (e Q))
  refine ⟨a, ?_⟩
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, ha]
  rw [← map_nsmul e, e.symm_apply_apply]

end MainTheorem

end RatWeakBSDLutz

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R3_H4_R1.H2 := by
  intro E _ q _ _
  let _ : (E.baseChange ℚ_[q]).IsElliptic :=
    ⟨by
      change IsUnit ((E.map (algebraMap ℚ ℚ_[q])).Δ)
      rw [WeierstrassCurve.map_Δ]
      exact E.isUnit_Δ.map (algebraMap ℚ ℚ_[q])⟩
  exact RatWeakBSDLutz.lutz_finite_index_padicInt (E.baseChange ℚ_[q])
