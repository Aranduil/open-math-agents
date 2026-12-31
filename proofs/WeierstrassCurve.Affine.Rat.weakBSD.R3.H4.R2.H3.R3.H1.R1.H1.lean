/-
Proof of `WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H3.R3.H1.R1.H1`:
Entire Hasse-Weil analytic continuation and convergence of truncated Taylor-Dirichlet
approximations at `s = 1` (expanded around `s = 4`) for all `j = 0` and `j = 1728` CM
elliptic curves over `ℚ` (Deuring 1953 / Hecke 1926).

Note: The L-function transport lemmas in `LSeriesTransport` are adapted from
@carterleffen's `WeierstrassCurve.Affine.NumberField.weakBSD.R1.lean`.

Author: Xavier Butler (with AI research assistance).
-/
import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R3_H1_R1
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.Complex.CauchyIntegral

namespace RatBsdCmTaylorSub2

open scoped Real
open Complex Filter MeasureTheory Topology Set
section QuadraticGaussSum

/-- The standard additive character `x ↦ exp(2 π i x)`. -/
private noncomputable def eUnit (x : ℝ) : ℂ :=
  Complex.exp (2 * π * I * (x : ℂ))

private lemma eUnit_zero : eUnit 0 = 1 := by simp [eUnit]

private lemma eUnit_add (x y : ℝ) : eUnit (x + y) = eUnit x * eUnit y := by
  simp only [eUnit, Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma eUnit_neg (x : ℝ) : eUnit (-x) = (eUnit x)⁻¹ := by
  simp only [eUnit, Complex.ofReal_neg, mul_neg, Complex.exp_neg]

private lemma eUnit_int (n : ℤ) : eUnit (n : ℝ) = 1 := by
  have h : 2 * (π : ℂ) * I * ((n : ℝ) : ℂ) = (n : ℂ) * (2 * π * I) := by
    push_cast; ring
  rw [eUnit, h, Complex.exp_int_mul_two_pi_mul_I]

private lemma eUnit_add_int (x : ℝ) (n : ℤ) : eUnit (x + (n : ℝ)) = eUnit x := by
  rw [eUnit_add, eUnit_int, mul_one]

private lemma eUnit_eq_of_int_sub {x y : ℝ} {n : ℤ} (h : x - y = (n : ℝ)) :
    eUnit x = eUnit y := by
  have hx : x = y + (n : ℝ) := by linarith
  rw [hx, eUnit_add_int]

private lemma eUnit_div_eq_of_dvd {a b : ℤ} {m : ℕ} (hm : m ≠ 0) (h : (m : ℤ) ∣ a - b) :
    eUnit ((a : ℝ) / (m : ℝ)) = eUnit ((b : ℝ) / (m : ℝ)) := by
  obtain ⟨k, hk⟩ := h
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  refine eUnit_eq_of_int_sub (n := k) ?_
  have hkR : (a : ℝ) - (b : ℝ) = (m : ℝ) * (k : ℝ) := by exact_mod_cast hk
  rw [← sub_div, hkR, mul_div_cancel_left₀ _ hmR]

private lemma eUnit_div_eq_of_modeq {a b : ℤ} {m : ℕ} (hm : m ≠ 0)
    (h : (a : ZMod m) = (b : ZMod m)) :
    eUnit ((a : ℝ) / (m : ℝ)) = eUnit ((b : ℝ) / (m : ℝ)) :=
  eUnit_div_eq_of_dvd hm (by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, h, sub_self])

private lemma eUnit_quarter : eUnit (1 / 4 : ℝ) = I := by
  unfold eUnit
  have h : 2 * (π : ℂ) * I * (((1 / 4 : ℝ) : ℂ)) = (π / 2 : ℂ) * I := by push_cast; ring
  rw [h, Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]; ring

private lemma eUnit_half : eUnit (1 / 2 : ℝ) = -1 := by
  unfold eUnit
  have h : 2 * (π : ℂ) * I * (((1 / 2 : ℝ) : ℂ)) = (π : ℂ) * I := by push_cast; ring
  rw [h, Complex.exp_pi_mul_I]

private lemma eUnit_third : eUnit (1 / 3 : ℝ) = -1 / 2 + (Real.sqrt 3 / 2 : ℂ) * I := by
  unfold eUnit
  have h : 2 * (π : ℂ) * I * (((1 / 3 : ℝ) : ℂ)) = ((2 * π / 3 : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [h, Complex.exp_mul_I]
  have h23 : (2 * π / 3 : ℝ) = π - π / 3 := by ring
  have hcos : Complex.cos ((2 * π / 3 : ℝ) : ℂ) = (-1 / 2 : ℂ) := by
    rw [← Complex.ofReal_cos, h23, Real.cos_pi_sub, Real.cos_pi_div_three]; push_cast; ring
  have hsin : Complex.sin ((2 * π / 3 : ℝ) : ℂ) = ((Real.sqrt 3 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sin, h23, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [hcos, hsin]; push_cast; ring

private lemma eUnit_two_thirds : eUnit (2 / 3 : ℝ) = -1 / 2 - (Real.sqrt 3 / 2 : ℂ) * I := by
  have h1 : (2 / 3 : ℝ) = -(1 / 3 : ℝ) + ((1 : ℤ) : ℝ) := by norm_num
  rw [h1, eUnit_add_int, eUnit_neg, eUnit_third]
  have hsq : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hprod : (-1 / 2 + (Real.sqrt 3 / 2 : ℂ) * I) * (-1 / 2 - (Real.sqrt 3 / 2 : ℂ) * I) = 1 := by
    have : (-1 / 2 + (Real.sqrt 3 / 2 : ℂ) * I) * (-1 / 2 - (Real.sqrt 3 / 2 : ℂ) * I) =
        1 / 4 - (Real.sqrt 3 : ℂ) ^ 2 / 4 * I ^ 2 := by ring
    rw [this, hsq, Complex.I_sq]; ring
  exact inv_eq_of_mul_eq_one_right hprod

/-- Sum of an additive character over `Finset.range m` is `m` if `m ∣ c` and `0` otherwise. -/
private lemma sum_eUnit_range (c : ℤ) {m : ℕ} (hm : m ≠ 0) :
    (∑ x ∈ Finset.range m, eUnit (((c * (x : ℤ) : ℤ) : ℝ) / (m : ℝ))) =
      if (m : ℤ) ∣ c then (m : ℂ) else 0 := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  split_ifs with hdvd
  · obtain ⟨k, hk⟩ := hdvd
    have h1 : ∀ x ∈ Finset.range m, eUnit (((c * (x : ℤ) : ℤ) : ℝ) / (m : ℝ)) = 1 := fun x _ => by
      have heq : (((c * (x : ℤ) : ℤ) : ℝ) / (m : ℝ)) = ((k * (x : ℤ) : ℤ) : ℝ) := by
        have hkR : (c : ℝ) = (m : ℝ) * (k : ℝ) := by exact_mod_cast hk
        push_cast; rw [hkR]; field_simp [hmR]
      rw [heq, eUnit_int]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · let ζ : ℂ := eUnit ((c : ℝ) / (m : ℝ))
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      have harg : Complex.exp (2 * π * I * (((c : ℝ) / (m : ℝ) : ℝ) : ℂ)) = 1 := h1
      rw [Complex.exp_eq_one_iff] at harg
      obtain ⟨k, hk⟩ := harg
      have h2pi : (2 * (π : ℂ) * I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
      have hdiv : (((c : ℝ) / (m : ℝ) : ℝ) : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ h2pi
        calc 2 * (π : ℂ) * I * (((c : ℝ) / (m : ℝ) : ℝ) : ℂ)
            = (k : ℂ) * (2 * (π : ℂ) * I) := hk
          _ = 2 * (π : ℂ) * I * (k : ℂ) := by ring
      have hdivR : (c : ℝ) / (m : ℝ) = (k : ℝ) := by
        have := congrArg Complex.re hdiv; simpa using this
      have hc : (c : ℝ) = (m : ℝ) * (k : ℝ) := by rw [div_eq_iff hmR] at hdivR; linarith
      exact hdvd ⟨k, by exact_mod_cast hc⟩
    have hgeom : ∀ x : ℕ, eUnit (((c * (x : ℤ) : ℤ) : ℝ) / (m : ℝ)) = ζ ^ x := fun x => by
      induction x with
      | zero => simp [eUnit_zero]
      | succ x ih =>
        rw [pow_succ, ← ih, ← eUnit_add]
        congr 1; push_cast; ring
    rw [Finset.sum_congr rfl (fun x _ => hgeom x), geom_sum_eq hζ_ne]
    have hζm : ζ ^ m = 1 := by
      have hpow : ζ ^ m = eUnit ((c : ℝ)) := by
        dsimp only [ζ, eUnit]
        rw [← Complex.exp_nat_mul]
        congr 1
        have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
        push_cast; field_simp [hmC]
      rw [hpow, eUnit_int]
    rw [hζm, sub_self, zero_div]

/-- Quadratic Kronecker character `χ_{-4}` on `ℤ`. -/
private def chiNeg4 (a : ℤ) : ℂ :=
  if a % 4 = 1 then 1 else if a % 4 = 3 then -1 else 0

private lemma chiNeg4_mod_four (a : ℤ) : chiNeg4 a = chiNeg4 (a % 4) := by
  simp only [chiNeg4, Int.emod_emod]

private lemma chiNeg4_mul (a b : ℤ) : chiNeg4 (a * b) = chiNeg4 a * chiNeg4 b := by
  have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  unfold chiNeg4
  rw [Int.mul_emod]
  rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
    simp [ha, hb]

private lemma chiNeg4_one : chiNeg4 1 = 1 := by norm_num [chiNeg4]
private lemma chiNeg4_neg_one : chiNeg4 (-1) = -1 := by norm_num [chiNeg4]

private lemma chiNeg4_eq_zmod_χ₄ (a : ℤ) : chiNeg4 a = (ZMod.χ₄ (a : ZMod 4) : ℂ) := by
  rw [ZMod.χ₄_int_eq_if_mod_four]
  have h : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  rcases h with h | h | h | h
  · have h2 : (2 : ℤ) ∣ a := Int.dvd_of_emod_eq_zero (by omega)
    simp [chiNeg4, h, h2]
  · have h2 : ¬ ((2 : ℤ) ∣ a) := fun hd => by have := Int.emod_eq_zero_of_dvd hd; omega
    simp [chiNeg4, h, h2]
  · have h2 : (2 : ℤ) ∣ a := Int.dvd_of_emod_eq_zero (by omega)
    simp [chiNeg4, h, h2]
  · have h2 : ¬ ((2 : ℤ) ∣ a) := fun hd => by have := Int.emod_eq_zero_of_dvd hd; omega
    simp [chiNeg4, h, h2]

private lemma chiNeg4_sq_of_odd {a : ℤ} (ha : a % 2 = 1) : chiNeg4 a * chiNeg4 a = 1 := by
  have h : a % 4 = 1 ∨ a % 4 = 3 := by omega
  rcases h with h | h <;> simp [chiNeg4, h]

/-- Quadratic Kronecker character `χ_{-3}` on `ℤ`. -/
private def chiNeg3 (a : ℤ) : ℂ :=
  if a % 3 = 1 then 1 else if a % 3 = 2 then -1 else 0

private lemma chiNeg3_mod_three (a : ℤ) : chiNeg3 a = chiNeg3 (a % 3) := by
  simp only [chiNeg3, Int.emod_emod]

private lemma chiNeg3_mul (a b : ℤ) : chiNeg3 (a * b) = chiNeg3 a * chiNeg3 b := by
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  unfold chiNeg3
  rw [Int.mul_emod]
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
    simp [ha, hb]

private lemma chiNeg3_one : chiNeg3 1 = 1 := by norm_num [chiNeg3]
private lemma chiNeg3_two : chiNeg3 2 = -1 := by norm_num [chiNeg3]
private lemma chiNeg3_neg_one : chiNeg3 (-1) = -1 := by norm_num [chiNeg3]

private lemma chiNeg3_sq_of_not_dvd {a : ℤ} (ha : a % 3 ≠ 0) : chiNeg3 a * chiNeg3 a = 1 := by
  have h : a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases h with h | h <;> simp [chiNeg3, h]

end QuadraticGaussSum


/- ==========================================================================
   Section 2: 2D Harmonic Poisson Summation & Weight-2 Hecke Cusp Forms
   ========================================================================== -/

section HeckeTheta

/-- Discriminant `D_β = 4 - β` (`4` for `β = 0`, `3` for `β = 1`). -/
private def discBeta (β : ℕ) : ℕ := 4 - β

/-- Binary norm form `Q_β(x, y) = x² + β x y + y²` on `ℤ × ℤ`. -/
private def qForm (β : ℕ) (x y : ℤ) : ℤ :=
  x ^ 2 + (β : ℤ) * x * y + y ^ 2

/-- Complex extension of `Q_β`. -/
private def qFormC (β : ℕ) (x y : ℂ) : ℂ :=
  x ^ 2 + (β : ℂ) * x * y + y ^ 2

/-- Associated bilinear form `B_β((x₁, y₁), (x₂, y₂)) = 2 x₁ x₂ + β (x₁ y₂ + y₁ x₂) + 2 y₁ y₂`. -/
private def bForm (β : ℕ) (x₁ y₁ x₂ y₂ : ℤ) : ℤ :=
  2 * x₁ * x₂ + (β : ℤ) * (x₁ * y₂ + y₁ * x₂) + 2 * y₁ * y₂

/-- Linear harmonic embedding `ι_β(x, y) = (x + (β/2) y) + i (√D_β / 2) y`. -/
private noncomputable def iotaC (β : ℕ) (x y : ℂ) : ℂ :=
  (x + ((β : ℂ) / 2) * y) + I * ((Real.sqrt (discBeta β) : ℂ) / 2) * y

/-- Dual lattice map `S_β(u₁, u₂) = (-2 u₂ - β u₁, 2 u₁ + β u₂)`. -/
private def dualS (β : ℕ) (u₁ u₂ : ℤ) : ℤ × ℤ :=
  (-2 * u₂ - (β : ℤ) * u₁, 2 * u₁ + (β : ℤ) * u₂)

/-- Gram-dual shift map `T_β(v₁, v₂) = (2 v₁ - β v₂, -β v₁ + 2 v₂)`. -/
private def dualT (β : ℕ) (v₁ v₂ : ℤ) : ℤ × ℤ :=
  (2 * v₁ - (β : ℤ) * v₂, -(β : ℤ) * v₁ + 2 * v₂)

/-- Quadratic character `χ_β` (`χ_{-4}` for `β = 0`, `χ_{-3}` for `β = 1`). -/
private noncomputable def chiBeta (β : ℕ) (a : ℤ) : ℂ :=
  if β = 0 then chiNeg4 a else chiNeg3 a

private lemma discBeta_pos {β : ℕ} (hβ : β = 0 ∨ β = 1) : 0 < discBeta β := by
  rcases hβ with rfl | rfl <;> decide

private lemma discBeta_ne_zero {β : ℕ} (hβ : β = 0 ∨ β = 1) : discBeta β ≠ 0 :=
  (discBeta_pos hβ).ne'

private lemma discBeta_cast_int {β : ℕ} (hβ : β = 0 ∨ β = 1) :
    (discBeta β : ℤ) = 4 - (β : ℤ) ^ 2 := by
  rcases hβ with rfl | rfl <;> norm_num [discBeta]

private lemma chiBeta_mul {β : ℕ} (hβ : β = 0 ∨ β = 1) (a b : ℤ) :
    chiBeta β (a * b) = chiBeta β a * chiBeta β b := by
  rcases hβ with rfl | rfl
  · exact chiNeg4_mul a b
  · simp [chiBeta, chiNeg3_mul]

private lemma chiBeta_one {β : ℕ} (hβ : β = 0 ∨ β = 1) : chiBeta β 1 = 1 := by
  rcases hβ with rfl | rfl
  · exact chiNeg4_one
  · simp [chiBeta, chiNeg3_one]

private lemma chiBeta_neg {β : ℕ} (hβ : β = 0 ∨ β = 1) (a : ℤ) :
    chiBeta β (-a) = -chiBeta β a := by
  rcases hβ with rfl | rfl
  · have h := chiNeg4_mul (-1) a
    have hneg1 : chiNeg4 (-1) = -1 := by simp [chiNeg4]
    simpa [chiBeta, hneg1] using h
  · have h := chiNeg3_mul (-1) a
    have hneg1 : chiNeg3 (-1) = -1 := by simp [chiNeg3]
    simpa [chiBeta, hneg1] using h

private lemma chiBeta_eq_of_dvd {β : ℕ} (hβ : β = 0 ∨ β = 1) {a b : ℤ}
    (h : (discBeta β : ℤ) ∣ a - b) : chiBeta β a = chiBeta β b := by
  rcases hβ with rfl | rfl
  · simp only [discBeta] at h
    have hm : a % 4 = b % 4 := by omega
    simp only [chiBeta, ite_true]
    rw [chiNeg4_mod_four a, chiNeg4_mod_four b, hm]
  · simp only [discBeta] at h
    have hm : a % 3 = b % 3 := by omega
    simp only [chiBeta, one_ne_zero, ite_false]
    rw [chiNeg3_mod_three a, chiNeg3_mod_three b, hm]

private lemma qForm_lower_bound {β : ℕ} (hβ : β = 0 ∨ β = 1) (x y : ℤ) :
    x ^ 2 + y ^ 2 ≤ 2 * qForm β x y := by
  rcases hβ with rfl | rfl <;> simp only [qForm, Nat.cast_zero, Nat.cast_one]
  · nlinarith [sq_nonneg x, sq_nonneg y]
  · nlinarith [sq_nonneg (x + y)]

private lemma qForm_nonneg {β : ℕ} (hβ : β = 0 ∨ β = 1) (x y : ℤ) :
    0 ≤ qForm β x y := by
  have h := qForm_lower_bound hβ x y
  nlinarith [sq_nonneg x, sq_nonneg y]

private lemma qForm_eq_zero_iff {β : ℕ} (hβ : β = 0 ∨ β = 1) (x y : ℤ) :
    qForm β x y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h0
    have h := qForm_lower_bound hβ x y
    rw [h0] at h
    exact ⟨by nlinarith [sq_nonneg x, sq_nonneg y], by nlinarith [sq_nonneg x, sq_nonneg y]⟩
  · rintro ⟨rfl, rfl⟩; simp [qForm]

private lemma qForm_add (β : ℕ) (x₁ y₁ x₂ y₂ : ℤ) :
    qForm β (x₁ + x₂) (y₁ + y₂) = qForm β x₁ y₁ + bForm β x₁ y₁ x₂ y₂ + qForm β x₂ y₂ := by
  simp only [qForm, bForm]; ring

private lemma qForm_mul_scalar (β : ℕ) (c x y : ℤ) :
    qForm β (c * x) (c * y) = c ^ 2 * qForm β x y := by
  simp only [qForm]; ring

private lemma bForm_self (β : ℕ) (x y : ℤ) : bForm β x y x y = 2 * qForm β x y := by
  simp only [bForm, qForm]; ring

private lemma bForm_comm (β : ℕ) (x₁ y₁ x₂ y₂ : ℤ) :
    bForm β x₁ y₁ x₂ y₂ = bForm β x₂ y₂ x₁ y₁ := by
  simp only [bForm]; ring

private lemma bForm_dualT {β : ℕ} (hβ : β = 0 ∨ β = 1) (r₁ r₂ v₁ v₂ : ℤ) :
    bForm β r₁ r₂ (dualT β v₁ v₂).1 (dualT β v₁ v₂).2 =
      (discBeta β : ℤ) * (r₁ * v₁ + r₂ * v₂) := by
  rcases hβ with rfl | rfl <;> simp [bForm, dualT, discBeta] <;> ring

private lemma qForm_dualT {β : ℕ} (hβ : β = 0 ∨ β = 1) (v₁ v₂ : ℤ) :
    qForm β (dualT β v₁ v₂).1 (dualT β v₁ v₂).2 =
      (discBeta β : ℤ) * (v₁ ^ 2 - (β : ℤ) * v₁ * v₂ + v₂ ^ 2) := by
  rcases hβ with rfl | rfl <;> simp [qForm, dualT, discBeta] <;> ring

private lemma qForm_dualS {β : ℕ} (hβ : β = 0 ∨ β = 1) (u₁ u₂ : ℤ) :
    qForm β (dualS β u₁ u₂).1 (dualS β u₁ u₂).2 = (discBeta β : ℤ) * qForm β u₁ u₂ := by
  rcases hβ with rfl | rfl <;> simp [qForm, dualS, discBeta] <;> ring

private lemma symplectic_dualS (β : ℕ) (r₁ r₂ u₁ u₂ : ℤ) :
    r₁ * (dualS β u₁ u₂).2 - r₂ * (dualS β u₁ u₂).1 = bForm β r₁ r₂ u₁ u₂ := by
  simp only [dualS, bForm]; ring

private lemma symplectic_dualT (β : ℕ) (v₁ v₂ p q : ℤ) :
    (dualT β v₁ v₂).1 * q - (dualT β v₁ v₂).2 * p =
      v₁ * (2 * q + (β : ℤ) * p) + v₂ * (-(β : ℤ) * q - 2 * p) := by
  simp only [dualT]; ring

private lemma iotaC_zero (β : ℕ) : iotaC β 0 0 = 0 := by simp [iotaC]

private lemma iotaC_smul (β : ℕ) (c x y : ℂ) :
    iotaC β (c * x) (c * y) = c * iotaC β x y := by
  simp only [iotaC]; ring

private lemma iotaC_dualS {β : ℕ} (hβ : β = 0 ∨ β = 1) (u₁ u₂ : ℤ) :
    iotaC β ((dualS β u₁ u₂).1 : ℂ) ((dualS β u₁ u₂).2 : ℂ) =
      I * (Real.sqrt (discBeta β) : ℂ) * iotaC β (u₁ : ℂ) (u₂ : ℂ) := by
  rcases hβ with rfl | rfl
  · have hD : (discBeta 0 : ℝ) = 4 := by norm_num [discBeta]
    have h4 : Real.sqrt (discBeta 0 : ℝ) = 2 := by
      rw [hD, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp only [iotaC, dualS, Nat.cast_zero, Int.cast_mul, Int.cast_neg, Int.cast_ofNat,
      zero_mul, zero_div, sub_zero, add_zero, h4]
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  · have hD : (discBeta 1 : ℝ) = 3 := by norm_num [discBeta]
    have h3 : ((Real.sqrt (discBeta 1 : ℝ) : ℂ)) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), hD]; norm_num
    simp only [iotaC, dualS, Nat.cast_one, Int.cast_sub, Int.cast_add, Int.cast_mul,
      Int.cast_neg, Int.cast_ofNat, one_mul]
    linear_combination ((u₂ : ℂ) / 2) * h3 - ((u₂ : ℂ) * (Real.sqrt (discBeta 1 : ℝ) : ℂ) ^ 2 / 2) * Complex.I_sq

private lemma dualS_injective {β : ℕ} (hβ : β = 0 ∨ β = 1) :
    Function.Injective (fun u : ℤ × ℤ => dualS β u.1 u.2) := by
  rintro ⟨u₁, u₂⟩ ⟨v₁, v₂⟩ h
  simp only [dualS, Prod.mk.injEq] at h
  rcases hβ with rfl | rfl <;> (simp only [Nat.cast_zero, Nat.cast_one] at h; ext <;> omega)

private lemma mem_range_dualS_iff {β : ℕ} (hβ : β = 0 ∨ β = 1) (p q : ℤ) :
    ((discBeta β : ℤ) ∣ 2 * q + (β : ℤ) * p ∧ (discBeta β : ℤ) ∣ -(β : ℤ) * q - 2 * p) ↔
      ∃ u : ℤ × ℤ, (p, q) = dualS β u.1 u.2 := by
  constructor
  · rintro ⟨⟨u₁, h1⟩, ⟨u₂, h2⟩⟩
    refine ⟨(u₁, u₂), ?_⟩
    rcases hβ with rfl | rfl <;>
      (simp only [dualS, discBeta, Nat.cast_zero, Nat.cast_one, Prod.mk.injEq] at h1 h2 ⊢; constructor <;> omega)
  · rintro ⟨⟨u₁, u₂⟩, h⟩
    simp only [dualS, Prod.mk.injEq] at h
    rcases hβ with rfl | rfl <;>
      (simp only [discBeta, Nat.cast_zero, Nat.cast_one] at h ⊢; exact ⟨⟨u₁, by omega⟩, ⟨u₂, by omega⟩⟩)

/-- Elementary summability of `|n|^k * exp(-c * (n + d)^2)` over `ℤ` for `c > 0`. -/
private lemma summable_abs_pow_mul_exp_neg_sq {c : ℝ} (hc : 0 < c) (d : ℝ) (k : ℕ) :
    Summable (fun n : ℤ => |(n : ℝ)| ^ k * Real.exp (-c * ((n : ℝ) + d) ^ 2)) := by
  have hr_lt : Real.exp (-c / 4) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable (fun m : ℕ => (Real.exp (-c / 4)) ^ m) :=
    summable_geometric_of_lt_one (Real.exp_nonneg _) hr_lt
  have hgeomZ : Summable (fun n : ℤ => (Real.exp (-c / 4)) ^ n.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨by simpa using hgeom, ?_⟩
    have hneg : (fun m : ℕ => (Real.exp (-c / 4)) ^ (-(m : ℤ)).natAbs) =
        fun m : ℕ => (Real.exp (-c / 4)) ^ m := by ext m; simp
    rw [hneg]; exact hgeom
  -- Bound `|n|^k * exp(-c/4 * n^2)` by a constant `C` using `u^k ≤ k! * exp(u)`
  let C : ℝ := ((k.factorial : ℝ) * (4 / c) ^ k) * Real.exp (c * d ^ 2)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (hgeomZ.mul_left C)
  have hquad : (n : ℝ) ^ 2 / 2 - d ^ 2 ≤ ((n : ℝ) + d) ^ 2 := by
    nlinarith [sq_nonneg ((n : ℝ) + 2 * d)]
  have hna : ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := by simp [Int.cast_abs]
  have hsq_ge : |(n : ℝ)| ≤ (n : ℝ) ^ 2 := by
    rw [← sq_abs]
    have h01 : |(n : ℝ)| = 0 ∨ 1 ≤ |(n : ℝ)| := by
      rcases eq_or_ne n 0 with rfl | hn
      · left; simp
      · right
        have h1 : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
        exact_mod_cast h1
    rcases h01 with h0 | h1
    · rw [h0]; norm_num
    · nlinarith
  have hexp_pow : (Real.exp (-c / 4)) ^ n.natAbs = Real.exp ((-c / 4) * |(n : ℝ)|) := by
    rw [← Real.exp_nat_mul, hna, mul_comm]
  rw [hexp_pow]
  have hpoly : |(n : ℝ)| ^ k ≤ (k.factorial : ℝ) * (4 / c) ^ k * Real.exp ((c / 4) * |(n : ℝ)|) := by
    have hsum := Real.pow_div_factorial_le_exp ((c / 4) * |(n : ℝ)|) (by positivity) k
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hmul := mul_le_mul_of_nonneg_left hsum hfac_pos.le
    rw [mul_div_cancel₀ _ hfac_pos.ne'] at hmul
    have hpow : |(n : ℝ)| ^ k = (4 / c) ^ k * ((c / 4) * |(n : ℝ)|) ^ k := by
      rw [← mul_pow]; congr 1; field_simp [hc.ne']
    rw [hpow]
    calc (4 / c) ^ k * ((c / 4) * |(n : ℝ)|) ^ k
        ≤ (4 / c) ^ k * ((k.factorial : ℝ) * Real.exp ((c / 4) * |(n : ℝ)|)) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (k.factorial : ℝ) * (4 / c) ^ k * Real.exp ((c / 4) * |(n : ℝ)|) := by ring
  have hexp_le : Real.exp (-c * ((n : ℝ) + d) ^ 2) ≤
      Real.exp (c * d ^ 2) * Real.exp ((-c / 2) * |(n : ℝ)|) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  calc |(n : ℝ)| ^ k * Real.exp (-c * ((n : ℝ) + d) ^ 2)
      ≤ ((k.factorial : ℝ) * (4 / c) ^ k * Real.exp ((c / 4) * |(n : ℝ)|)) *
        (Real.exp (c * d ^ 2) * Real.exp ((-c / 2) * |(n : ℝ)|)) :=
        mul_le_mul hpoly hexp_le (Real.exp_nonneg _) (by positivity)
    _ = C * (Real.exp ((c / 4) * |(n : ℝ)|) * Real.exp ((-c / 2) * |(n : ℝ)|)) := by
        dsimp only [C]; ring
    _ = C * Real.exp ((-c / 4) * |(n : ℝ)|) := by
        rw [← Real.exp_add]; congr 2; ring

/-- Complex Gaussian summability over `ℤ` for `0 < s.re`. -/
private lemma summable_cexp_neg_quad {s : ℂ} (hs : 0 < s.re) (α γ : ℂ) (k : ℕ) :
    Summable (fun n : ℤ =>
      ((n : ℂ) + α) ^ k * Complex.exp (-π * s * ((n : ℂ) + α) ^ 2 + 2 * π * I * γ * ((n : ℂ) + α))) := by
  have hc : 0 < π * s.re := mul_pos Real.pi_pos hs
  -- Rewrite real part of exponent as `-π * s.re * (n + α.re)^2 + linear * (n + α.re) + const`
  have hre : ∀ n : ℤ,
      (-π * s * ((n : ℂ) + α) ^ 2 + 2 * π * I * γ * ((n : ℂ) + α)).re =
        -(π * s.re) * ((n : ℝ) + α.re) ^ 2 +
        (2 * π * (s.im * α.im - γ.im)) * ((n : ℝ) + α.re) +
        (π * s.re * α.im ^ 2 - 2 * π * γ.re * α.im) := by
    intro n
    simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im,
      Complex.intCast_re, Complex.intCast_im, sq, Complex.add_im, Complex.mul_im, Complex.neg_im]
    ring
  let B := 2 * π * (s.im * α.im - γ.im)
  let K := π * s.re * α.im ^ 2 - 2 * π * γ.re * α.im + B ^ 2 / (2 * (π * s.re))
  have hbound : ∀ n : ℤ,
      ‖((n : ℂ) + α) ^ k * Complex.exp (-π * s * ((n : ℂ) + α) ^ 2 + 2 * π * I * γ * ((n : ℂ) + α))‖ ≤
        (2 ^ k * Real.exp K) * (|(n : ℝ)| ^ k * Real.exp (-(π * s.re / 2) * ((n : ℝ) + α.re) ^ 2)) +
        (2 ^ k * ‖α‖ ^ k * Real.exp K) * Real.exp (-(π * s.re / 2) * ((n : ℝ) + α.re) ^ 2) := by
    intro n
    rw [norm_mul, norm_pow, Complex.norm_exp, hre n]
    have hexp : Real.exp (-(π * s.re) * ((n : ℝ) + α.re) ^ 2 + B * ((n : ℝ) + α.re) +
        (π * s.re * α.im ^ 2 - 2 * π * γ.re * α.im)) ≤
        Real.exp K * Real.exp (-(π * s.re / 2) * ((n : ℝ) + α.re) ^ 2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      dsimp only [K]
      have hsq : 0 ≤ (Real.sqrt (π * s.re / 2) * ((n : ℝ) + α.re) - B / (2 * Real.sqrt (π * s.re / 2))) ^ 2 :=
        sq_nonneg _
      have hrt : Real.sqrt (π * s.re / 2) ^ 2 = π * s.re / 2 := Real.sq_sqrt (by linarith)
      have hrt0 : Real.sqrt (π * s.re / 2) ≠ 0 := Real.sqrt_ne_zero'.mpr (by linarith)
      have hcomp : B * ((n : ℝ) + α.re) ≤ (π * s.re / 2) * ((n : ℝ) + α.re) ^ 2 + B ^ 2 / (2 * (π * s.re)) := by
        have h1 : 0 ≤ (π * s.re / 2) * ((n : ℝ) + α.re) ^ 2 - B * ((n : ℝ) + α.re) + B ^ 2 / (2 * (π * s.re)) := by
          have : (Real.sqrt (π * s.re / 2) * ((n : ℝ) + α.re) - B / (2 * Real.sqrt (π * s.re / 2))) ^ 2 =
              (π * s.re / 2) * ((n : ℝ) + α.re) ^ 2 - B * ((n : ℝ) + α.re) + B ^ 2 / (2 * (π * s.re)) := by
            field_simp [hrt0, hc.ne']; rw [hrt]; ring
          linarith
        linarith
      linarith
    have hnorm : ‖(n : ℂ) + α‖ ^ k ≤ 2 ^ k * |(n : ℝ)| ^ k + 2 ^ k * ‖α‖ ^ k := by
      have htri : ‖(n : ℂ) + α‖ ≤ |(n : ℝ)| + ‖α‖ := by
        calc ‖(n : ℂ) + α‖ ≤ ‖(n : ℂ)‖ + ‖α‖ := norm_add_le _ _
          _ = |(n : ℝ)| + ‖α‖ := by rw [Complex.norm_intCast]
      have hmax : (|(n : ℝ)| + ‖α‖) ^ k ≤ (2 * max |(n : ℝ)| ‖α‖) ^ k :=
        pow_le_pow_left₀ (by positivity) (by linarith [le_max_left |(n : ℝ)| ‖α‖, le_max_right |(n : ℝ)| ‖α‖]) k
      calc ‖(n : ℂ) + α‖ ^ k ≤ (|(n : ℝ)| + ‖α‖) ^ k := pow_le_pow_left₀ (norm_nonneg _) htri k
        _ ≤ (2 * max |(n : ℝ)| ‖α‖) ^ k := hmax
        _ = 2 ^ k * (max |(n : ℝ)| ‖α‖) ^ k := mul_pow _ _ _
        _ ≤ 2 ^ k * (|(n : ℝ)| ^ k + ‖α‖ ^ k) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rcases le_total |(n : ℝ)| ‖α‖ with h | h
          · rw [max_eq_right h]; linarith [pow_nonneg (abs_nonneg (n : ℝ)) k]
          · rw [max_eq_left h]; linarith [pow_nonneg (norm_nonneg α) k]
        _ = 2 ^ k * |(n : ℝ)| ^ k + 2 ^ k * ‖α‖ ^ k := by ring
    calc ‖(n : ℂ) + α‖ ^ k * Real.exp (-(π * s.re) * ((n : ℝ) + α.re) ^ 2 + B * ((n : ℝ) + α.re) +
          (π * s.re * α.im ^ 2 - 2 * π * γ.re * α.im))
        ≤ (2 ^ k * |(n : ℝ)| ^ k + 2 ^ k * ‖α‖ ^ k) *
          (Real.exp K * Real.exp (-(π * s.re / 2) * ((n : ℝ) + α.re) ^ 2)) :=
          mul_le_mul hnorm hexp (Real.exp_nonneg _) (by positivity)
      _ = (2 ^ k * Real.exp K) * (|(n : ℝ)| ^ k * Real.exp (-(π * s.re / 2) * ((n : ℝ) + α.re) ^ 2)) +
          (2 ^ k * ‖α‖ ^ k * Real.exp K) * Real.exp (-(π * s.re / 2) * ((n : ℝ) + α.re) ^ 2) := by ring
  have h1 := (summable_abs_pow_mul_exp_neg_sq (by linarith : 0 < π * s.re / 2) α.re k).mul_left (2 ^ k * Real.exp K)
  have h2 := (summable_abs_pow_mul_exp_neg_sq (by linarith : 0 < π * s.re / 2) α.re 0).mul_left (2 ^ k * ‖α‖ ^ k * Real.exp K)
  simp only [pow_zero, one_mul] at h2
  exact Summable.of_norm_bounded (h1.add h2) hbound

private lemma inv_re_pos {s : ℂ} (hs : 0 < s.re) : 0 < (s⁻¹).re := by
  rw [Complex.inv_re]
  exact div_pos hs (Complex.normSq_pos.mpr fun h => by rw [h, Complex.zero_re] at hs; exact lt_irrefl 0 hs)

/-- **1D Shifted & Twisted Gaussian Poisson Summation:**
For `0 < s.re` and `α, γ : ℂ`,
`∑_{n ∈ ℤ} exp(-π s (n + α)² + 2 π i γ (n + α)) = s^{-1/2} ∑_{q ∈ ℤ} exp(-π/s (q - γ)² + 2 π i α q)`. -/
private lemma poisson_1d_const {s : ℂ} (hs : 0 < s.re) (α γ : ℂ) :
    (∑' n : ℤ, Complex.exp (-π * s * ((n : ℂ) + α) ^ 2 + 2 * π * I * γ * ((n : ℂ) + α))) =
      1 / s ^ (1 / 2 : ℂ) *
        ∑' q : ℤ, Complex.exp (-π / s * ((q : ℂ) - γ) ^ 2 + 2 * π * I * α * (q : ℂ)) := by
  have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs; exact lt_irrefl 0 hs
  have hbase := Complex.tsum_exp_neg_quadratic hs (-s * α + I * γ)
  have hL : Complex.exp (-π * s * α ^ 2 + 2 * π * I * γ * α) *
      (∑' n : ℤ, Complex.exp (-π * s * (n : ℂ) ^ 2 + 2 * π * (-s * α + I * γ) * (n : ℂ))) =
      ∑' n : ℤ, Complex.exp (-π * s * ((n : ℂ) + α) ^ 2 + 2 * π * I * γ * ((n : ℂ) + α)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [← Complex.exp_add]; congr 1; ring
  have hR : Complex.exp (-π * s * α ^ 2 + 2 * π * I * γ * α) *
      (1 / s ^ (1 / 2 : ℂ) * ∑' q : ℤ, Complex.exp (-π / s * ((q : ℂ) + I * (-s * α + I * γ)) ^ 2)) =
      1 / s ^ (1 / 2 : ℂ) *
        ∑' q : ℤ, Complex.exp (-π / s * ((q : ℂ) - γ) ^ 2 + 2 * π * I * α * (q : ℂ)) := by
    rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← tsum_mul_left]
    congr 1
    refine tsum_congr fun q => ?_
    rw [← Complex.exp_add]; congr 1
    have hsq : ((q : ℂ) + I * (-s * α + I * γ)) ^ 2 =
        ((q : ℂ) - γ) ^ 2 - 2 * I * s * α * ((q : ℂ) - γ) - s ^ 2 * α ^ 2 := by
      have h1 : (q : ℂ) + I * (-s * α + I * γ) = ((q : ℂ) - γ) - I * s * α := by
        linear_combination γ * Complex.I_sq
      rw [h1]
      linear_combination s ^ 2 * α ^ 2 * Complex.I_sq
    rw [hsq]
    have hmul1 : -π / s * (((q : ℂ) - γ) ^ 2 - 2 * I * s * α * ((q : ℂ) - γ) - s ^ 2 * α ^ 2) =
        -π / s * ((q : ℂ) - γ) ^ 2 + 2 * π * I * α * ((q : ℂ) - γ) + π * s * α ^ 2 := by
      have hss : s / s = 1 := div_self hs0
      linear_combination (2 * π * I * α * ((q : ℂ) - γ) + π * s * α ^ 2) * hss
    rw [hmul1]; ring
  rw [← hL, ← hR, hbase]

/-- Helper: derivative of the LHS of `poisson_1d_const` w.r.t. `γ`. -/
private lemma poisson_1d_lhs_deriv {s : ℂ} (hs : 0 < s.re) (α γ : ℂ) :
    HasDerivAt
      (fun z => ∑' n : ℤ, Complex.exp (-π * s * ((n : ℂ) + α) ^ 2 + 2 * π * I * z * ((n : ℂ) + α)))
      (∑' n : ℤ, (2 * π * I * ((n : ℂ) + α)) *
        Complex.exp (-π * s * ((n : ℂ) + α) ^ 2 + 2 * π * I * γ * ((n : ℂ) + α))) γ := by
  let t : Set ℂ := Metric.ball γ 1
  let fL : ℤ → ℂ → ℂ := fun n z =>
    Complex.exp (-π * s * ((n : ℂ) + α) ^ 2 + 2 * π * I * z * ((n : ℂ) + α))
  let fL' : ℤ → ℂ → ℂ := fun n z => (2 * π * I * ((n : ℂ) + α)) * fL n z
  have hL_deriv : ∀ n : ℤ, ∀ z ∈ t, HasDerivAt (fL n) (fL' n z) z := by
    intro n z _
    have hlin : HasDerivAt (fun w : ℂ => -π * s * ((n : ℂ) + α) ^ 2 + 2 * π * I * w * ((n : ℂ) + α))
        (2 * π * I * ((n : ℂ) + α)) z := by
      have h1 : HasDerivAt (fun w : ℂ => (2 * π * I * ((n : ℂ) + α)) * w) (2 * π * I * ((n : ℂ) + α)) z := by
        simpa using (hasDerivAt_id z).const_mul (2 * π * I * ((n : ℂ) + α))
      simpa [mul_assoc, mul_comm, mul_left_comm] using h1.const_add (-π * s * ((n : ℂ) + α) ^ 2)
    simpa [fL, fL', mul_comm] using hlin.cexp
  let uL : ℤ → ℝ := fun n =>
    (2 * π * Real.exp (2 * π * ‖α‖)) *
      (‖(n : ℂ) + α‖ * Real.exp (2 * π * |(n : ℝ)|) *
        ‖Complex.exp (-π * s * ((n : ℂ) + α) ^ 2 + 2 * π * I * γ * ((n : ℂ) + α))‖)
  have huL : Summable uL := by
    have hdom1 : Summable (fun n : ℤ =>
        ‖((n : ℂ) + α) * Complex.exp (-π * s * ((n : ℂ) + α) ^ 2 + 2 * π * I * (γ - I) * ((n : ℂ) + α))‖) := by
      simpa only [pow_one] using (summable_cexp_neg_quad hs α (γ - I) 1).norm
    have hdom2 : Summable (fun n : ℤ =>
        ‖((n : ℂ) + α) * Complex.exp (-π * s * ((n : ℂ) + α) ^ 2 + 2 * π * I * (γ + I) * ((n : ℂ) + α))‖) := by
      simpa only [pow_one] using (summable_cexp_neg_quad hs α (γ + I) 1).norm
    refine Summable.of_nonneg_of_le (fun n => by dsimp only [uL]; positivity) (fun n => ?_)
      ((hdom1.add hdom2).mul_left (2 * π * Real.exp (4 * π * ‖α‖)))
    dsimp only [uL]
    have htri : ∀ σ : ℝ,
        ‖Complex.exp (-π * s * ((n : ℂ) + α) ^ 2 + 2 * π * I * (γ - (σ : ℂ) * I) * ((n : ℂ) + α))‖ =
        Real.exp (2 * π * σ * ((n : ℝ) + α.re)) *
          ‖Complex.exp (-π * s * ((n : ℂ) + α) ^ 2 + 2 * π * I * γ * ((n : ℂ) + α))‖ := by
      intro σ
      have hsplit : -π * s * ((n : ℂ) + α) ^ 2 + 2 * π * I * (γ - (σ : ℂ) * I) * ((n : ℂ) + α) =
          (2 * π * (σ : ℂ) * ((n : ℂ) + α)) +
          (-π * s * ((n : ℂ) + α) ^ 2 + 2 * π * I * γ * ((n : ℂ) + α)) := by
        ring_nf; rw [Complex.I_sq]; ring
      rw [hsplit, Complex.exp_add, norm_mul, Complex.norm_exp]
      congr 2
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
        Complex.im_ofNat, Complex.add_re, Complex.intCast_re, Complex.mul_im, Complex.add_im,
        Complex.intCast_im]
      ring
    have hre_abs : |α.re| ≤ ‖α‖ := Complex.abs_re_le_norm α
    have h1 : ‖Complex.exp (-π * s * ((n : ℂ) + α) ^ 2 + 2 * π * I * (γ - I) * ((n : ℂ) + α))‖ =
        Real.exp (2 * π * ((n : ℝ) + α.re)) *
          ‖Complex.exp (-π * s * ((n : ℂ) + α) ^ 2 + 2 * π * I * γ * ((n : ℂ) + α))‖ := by
      simpa using htri 1
    have h2 : ‖Complex.exp (-π * s * ((n : ℂ) + α) ^ 2 + 2 * π * I * (γ + I) * ((n : ℂ) + α))‖ =
        Real.exp (-2 * π * ((n : ℝ) + α.re)) *
          ‖Complex.exp (-π * s * ((n : ℂ) + α) ^ 2 + 2 * π * I * γ * ((n : ℂ) + α))‖ := by
      have h := htri (-1)
      have harg : γ - ((-1 : ℝ) : ℂ) * I = γ + I := by push_cast; ring
      have hre : 2 * π * (-1 : ℝ) * ((n : ℝ) + α.re) = -2 * π * ((n : ℝ) + α.re) := by ring
      rwa [harg, hre] at h
    have hcas : Real.exp (2 * π * |(n : ℝ)|) ≤
        Real.exp (2 * π * ‖α‖) * (Real.exp (2 * π * ((n : ℝ) + α.re)) + Real.exp (-2 * π * ((n : ℝ) + α.re))) := by
      by_cases hn : 0 ≤ (n : ℝ)
      · rw [abs_of_nonneg hn]
        have hle : Real.exp (2 * π * (n : ℝ)) ≤ Real.exp (2 * π * ‖α‖) * Real.exp (2 * π * ((n : ℝ) + α.re)) := by
          rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
          nlinarith [Real.pi_pos, (abs_le.mp hre_abs).1]
        nlinarith [Real.exp_nonneg (2 * π * ‖α‖), Real.exp_nonneg (-2 * π * ((n : ℝ) + α.re))]
      · rw [abs_of_neg (lt_of_not_ge hn)]
        have hle : Real.exp (2 * π * -(n : ℝ)) ≤ Real.exp (2 * π * ‖α‖) * Real.exp (-2 * π * ((n : ℝ) + α.re)) := by
          rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
          nlinarith [Real.pi_pos, (abs_le.mp hre_abs).2]
        nlinarith [Real.exp_nonneg (2 * π * ‖α‖), Real.exp_nonneg (2 * π * ((n : ℝ) + α.re))]
    have hexp4 : Real.exp (2 * π * ‖α‖) * Real.exp (2 * π * ‖α‖) = Real.exp (4 * π * ‖α‖) := by
      rw [← Real.exp_add]; congr 1; ring
    set E := ‖Complex.exp (-π * s * ((n : ℂ) + α) ^ 2 + 2 * π * I * γ * ((n : ℂ) + α))‖
    have hE : 0 ≤ E := norm_nonneg _
    have hstep : Real.exp (2 * π * |(n : ℝ)|) * E ≤
        Real.exp (2 * π * ‖α‖) * (Real.exp (2 * π * ((n : ℝ) + α.re)) * E + Real.exp (-2 * π * ((n : ℝ) + α.re)) * E) := by
      have := mul_le_mul_of_nonneg_right hcas hE
      linarith
    have hstep2 := mul_le_mul_of_nonneg_left hstep (norm_nonneg ((n : ℂ) + α))
    have hstep3 := mul_le_mul_of_nonneg_left hstep2 (by positivity : 0 ≤ 2 * π * Real.exp (2 * π * ‖α‖))
    simp only [norm_mul, h1, h2]
    change (2 * π * Real.exp (2 * π * ‖α‖)) * (‖(n : ℂ) + α‖ * Real.exp (2 * π * |(n : ℝ)|) * E) ≤
      (2 * π * Real.exp (4 * π * ‖α‖)) *
        (‖(n : ℂ) + α‖ * (Real.exp (2 * π * ((n : ℝ) + α.re)) * E) +
         ‖(n : ℂ) + α‖ * (Real.exp (-2 * π * ((n : ℝ) + α.re)) * E))
    have hE_eq : (2 * π * Real.exp (2 * π * ‖α‖)) *
        (‖(n : ℂ) + α‖ * (Real.exp (2 * π * ‖α‖) *
          (Real.exp (2 * π * ((n : ℝ) + α.re)) * E + Real.exp (-2 * π * ((n : ℝ) + α.re)) * E))) =
        (2 * π * Real.exp (4 * π * ‖α‖)) *
          (‖(n : ℂ) + α‖ * (Real.exp (2 * π * ((n : ℝ) + α.re)) * E) +
           ‖(n : ℂ) + α‖ * (Real.exp (-2 * π * ((n : ℝ) + α.re)) * E)) := by
      rw [← hexp4]; ring
    linarith
  have hL_bd : ∀ n : ℤ, ∀ z ∈ t, ‖fL' n z‖ ≤ uL n := by
    intro n z hz
    have hdist : ‖z - γ‖ < 1 := mem_ball_iff_norm.mp hz
    dsimp only [fL', fL, uL]
    have hsplit : -π * s * ((n : ℂ) + α) ^ 2 + 2 * π * I * z * ((n : ℂ) + α) =
        (2 * π * I * (z - γ) * ((n : ℂ) + α)) +
        (-π * s * ((n : ℂ) + α) ^ 2 + 2 * π * I * γ * ((n : ℂ) + α)) := by ring
    rw [hsplit, Complex.exp_add, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
      Complex.norm_exp]
    have hre_le : (2 * π * I * (z - γ) * ((n : ℂ) + α)).re ≤ 2 * π * (|(n : ℝ)| + ‖α‖) := by
      calc (2 * π * I * (z - γ) * ((n : ℂ) + α)).re
          ≤ ‖2 * π * I * (z - γ) * ((n : ℂ) + α)‖ := Complex.re_le_norm _
        _ = 2 * π * ‖z - γ‖ * ‖(n : ℂ) + α‖ := by
            simp [abs_of_nonneg Real.pi_pos.le]
        _ ≤ 2 * π * 1 * (|(n : ℝ)| + ‖α‖) := by
            have htri : ‖(n : ℂ) + α‖ ≤ |(n : ℝ)| + ‖α‖ := by
              calc ‖(n : ℂ) + α‖ ≤ ‖(n : ℂ)‖ + ‖α‖ := norm_add_le _ _
                _ = |(n : ℝ)| + ‖α‖ := by rw [Complex.norm_intCast]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hdist.le (by positivity)) htri (norm_nonneg _) (by positivity)
        _ = 2 * π * (|(n : ℝ)| + ‖α‖) := by ring
    have hexp_le : Real.exp (2 * π * I * (z - γ) * ((n : ℂ) + α)).re ≤
        Real.exp (2 * π * ‖α‖) * Real.exp (2 * π * |(n : ℝ)|) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    calc 2 * π * ‖(n : ℂ) + α‖ * (Real.exp _ * ‖Complex.exp _‖)
        ≤ 2 * π * ‖(n : ℂ) + α‖ * ((Real.exp (2 * π * ‖α‖) * Real.exp (2 * π * |(n : ℝ)|)) * ‖Complex.exp _‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)) (by positivity)
      _ = _ := by ring
  exact hasDerivAt_tsum_of_isPreconnected huL Metric.isOpen_ball (convex_ball γ 1).isPreconnected
    hL_deriv hL_bd (Metric.mem_ball_self zero_lt_one)
    (by simpa [fL] using summable_cexp_neg_quad hs α γ 0) (Metric.mem_ball_self zero_lt_one)

/-- Helper: uniform real-part upper bound for the RHS exponent on `Metric.ball γ 1`. -/
private lemma poisson_1d_rhs_re_bound {s : ℂ} (hs : 0 < s.re) (α γ z : ℂ) (hz : z ∈ Metric.ball γ 1) (q : ℤ) :
    let c₀ : ℝ := π * (s⁻¹).re / 4
    let L : ℝ := 2 * π * ‖s⁻¹‖ * (|γ.im| + 1) + 2 * π * ‖α‖
    let K : ℝ := 3 * π * (s⁻¹).re + π * (s⁻¹).re * (|γ.im| + 1) ^ 2 +
      2 * π * ‖s⁻¹‖ * (|γ.im| + 1) + 2 * π * ‖α‖ * |γ.re| + L ^ 2 / (4 * c₀)
    (-π / s * ((q : ℂ) - z) ^ 2 + 2 * π * I * α * (q : ℂ)).re ≤ -c₀ * ((q : ℝ) - γ.re) ^ 2 + K := by
  intro c₀ L K
  have hsinv : 0 < (s⁻¹).re := inv_re_pos hs
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; positivity
  have hdist : ‖z - γ‖ < 1 := mem_ball_iff_norm.mp hz
  have hre_diff : |z.re - γ.re| ≤ 1 := (Complex.abs_re_le_norm (z - γ)).trans hdist.le
  have him_diff : |z.im - γ.im| ≤ 1 := (Complex.abs_im_le_norm (z - γ)).trans hdist.le
  have hzim : |z.im| ≤ |γ.im| + 1 := by linarith [abs_sub_abs_le_abs_sub z.im γ.im]
  set x : ℝ := (q : ℝ) - z.re
  set x₀ : ℝ := (q : ℝ) - γ.re
  have hterm1 : (-π / s * ((q : ℂ) - z) ^ 2).re =
      -π * (s⁻¹).re * (x ^ 2 - z.im ^ 2) - 2 * π * (s⁻¹).im * x * z.im := by
    rw [show (-π / s : ℂ) = (-π : ℂ) * s⁻¹ by ring]
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
      sq, Complex.sub_re, Complex.sub_im, Complex.intCast_re, Complex.intCast_im,
      Complex.mul_im, x]
    ring
  have hterm2 : (2 * π * I * α * (q : ℂ)).re ≤ 2 * π * ‖α‖ * (|x₀| + |γ.re|) := by
    have hqle : |(q : ℝ)| ≤ |x₀| + |γ.re| := by
      have : (q : ℝ) = x₀ + γ.re := by dsimp only [x₀]; ring
      rw [this]; exact abs_add_le _ _
    calc (2 * π * I * α * (q : ℂ)).re
        ≤ ‖2 * π * I * α * (q : ℂ)‖ := Complex.re_le_norm _
      _ = 2 * π * ‖α‖ * |(q : ℝ)| := by simp [abs_of_nonneg Real.pi_pos.le]
      _ ≤ 2 * π * ‖α‖ * (|x₀| + |γ.re|) := mul_le_mul_of_nonneg_left hqle (by positivity)
  have hx2 : (3 / 4 : ℝ) * x₀ ^ 2 - 3 ≤ x ^ 2 := by
    have hδ : (x₀ - x) ^ 2 ≤ 1 := by
      have : x₀ - x = z.re - γ.re := by dsimp only [x₀, x]; ring
      rw [this, ← sq_abs]; nlinarith [abs_nonneg (z.re - γ.re)]
    nlinarith [sq_nonneg (x₀ / 2 - 2 * (x₀ - x))]
  have hcross : -2 * π * (s⁻¹).im * x * z.im ≤ 2 * π * ‖s⁻¹‖ * (|x₀| + 1) * (|γ.im| + 1) := by
    have hxabs : |x| ≤ |x₀| + 1 := by
      have : x = x₀ - (z.re - γ.re) := by dsimp only [x₀, x]; ring
      rw [this]; calc |x₀ - (z.re - γ.re)| ≤ |x₀| + |z.re - γ.re| := abs_sub _ _
        _ ≤ |x₀| + 1 := by linarith
    calc -2 * π * (s⁻¹).im * x * z.im
        ≤ |-2 * π * (s⁻¹).im * x * z.im| := le_abs_self _
      _ = 2 * π * |(s⁻¹).im| * |x| * |z.im| := by simp [abs_mul, abs_of_nonneg Real.pi_pos.le]
      _ ≤ 2 * π * ‖s⁻¹‖ * (|x₀| + 1) * (|γ.im| + 1) := by
          have h1 : 2 * π * |(s⁻¹).im| ≤ 2 * π * ‖s⁻¹‖ :=
            mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm s⁻¹) (by positivity)
          have h2 : 2 * π * |(s⁻¹).im| * |x| ≤ 2 * π * ‖s⁻¹‖ * (|x₀| + 1) :=
            mul_le_mul h1 hxabs (abs_nonneg _) (by positivity)
          exact mul_le_mul h2 hzim (abs_nonneg _) (by positivity)
  have hlin_abs : L * |x₀| ≤ c₀ * x₀ ^ 2 + L ^ 2 / (4 * c₀) := by
    have hsq : 0 ≤ (2 * c₀ * |x₀| - L) ^ 2 / (4 * c₀) := div_nonneg (sq_nonneg _) (by linarith)
    have hident : (2 * c₀ * |x₀| - L) ^ 2 / (4 * c₀) = c₀ * x₀ ^ 2 - L * |x₀| + L ^ 2 / (4 * c₀) := by
      have hax : |x₀| ^ 2 = x₀ ^ 2 := sq_abs x₀
      field_simp [hc₀.ne']; linear_combination 4 * c₀ ^ 2 * hax
    linarith
  have hzim_sq : z.im ^ 2 ≤ (|γ.im| + 1) ^ 2 := by
    rw [← sq_abs z.im]; nlinarith [abs_nonneg z.im]
  rw [Complex.add_re, hterm1]
  have h1 : -π * (s⁻¹).re * x ^ 2 ≤ -3 * c₀ * x₀ ^ 2 + 3 * π * (s⁻¹).re := by
    have hps : 0 < π * (s⁻¹).re := mul_pos Real.pi_pos hsinv
    dsimp only [c₀]; nlinarith [hx2]
  have h2 : π * (s⁻¹).re * z.im ^ 2 ≤ π * (s⁻¹).re * (|γ.im| + 1) ^ 2 :=
    mul_le_mul_of_nonneg_left hzim_sq (by positivity)
  have hL_eq : 2 * π * ‖s⁻¹‖ * (|x₀| + 1) * (|γ.im| + 1) + 2 * π * ‖α‖ * (|x₀| + |γ.re|) =
      L * |x₀| + 2 * π * ‖s⁻¹‖ * (|γ.im| + 1) + 2 * π * ‖α‖ * |γ.re| := by dsimp only [L]; ring
  have hc₀_nonneg : 0 ≤ c₀ * x₀ ^ 2 := by positivity
  dsimp only [K]
  have hsplit1 : -π * (s⁻¹).re * (x ^ 2 - z.im ^ 2) = -π * (s⁻¹).re * x ^ 2 + π * (s⁻¹).re * z.im ^ 2 := by ring
  linarith

/-- Helper: derivative of the RHS sum of `poisson_1d_const` w.r.t. `γ`. -/
private lemma poisson_1d_rhs_deriv {s : ℂ} (hs : 0 < s.re) (α γ : ℂ) :
    HasDerivAt
      (fun z => ∑' q : ℤ, Complex.exp (-π / s * ((q : ℂ) - z) ^ 2 + 2 * π * I * α * (q : ℂ)))
      (∑' q : ℤ, (2 * π / s * ((q : ℂ) - γ)) *
        Complex.exp (-π / s * ((q : ℂ) - γ) ^ 2 + 2 * π * I * α * (q : ℂ))) γ := by
  have hsinv : 0 < (s⁻¹).re := inv_re_pos hs
  let t : Set ℂ := Metric.ball γ 1
  let fR : ℤ → ℂ → ℂ := fun q z =>
    Complex.exp (-π / s * ((q : ℂ) - z) ^ 2 + 2 * π * I * α * (q : ℂ))
  let fR' : ℤ → ℂ → ℂ := fun q z => (2 * π / s * ((q : ℂ) - z)) * fR q z
  have hR_deriv : ∀ q : ℤ, ∀ z ∈ t, HasDerivAt (fR q) (fR' q z) z := by
    intro q z _
    have hq : HasDerivAt (fun w : ℂ => (q : ℂ) - w) (-1) z := by
      simpa using (hasDerivAt_id z).const_sub (q : ℂ)
    have hsq : HasDerivAt (fun w : ℂ => ((q : ℂ) - w) ^ 2) (-2 * ((q : ℂ) - z)) z := by
      have h := hq.pow 2
      have heq : ((2 : ℕ) : ℂ) * ((q : ℂ) - z) ^ (2 - 1) * (-1) = -2 * ((q : ℂ) - z) := by
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
      rwa [heq] at h
    have hexp_arg : HasDerivAt (fun w : ℂ => -π / s * ((q : ℂ) - w) ^ 2 + 2 * π * I * α * (q : ℂ))
        (2 * π / s * ((q : ℂ) - z)) z := by
      have h := (hsq.const_mul (-π / s)).add_const (2 * π * I * α * (q : ℂ))
      have heq : -π / s * (-2 * ((q : ℂ) - z)) = 2 * π / s * ((q : ℂ) - z) := by ring
      rwa [heq] at h
    simpa [fR, fR', mul_comm] using hexp_arg.cexp
  let c₀ : ℝ := π * (s⁻¹).re / 4
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; positivity
  let L : ℝ := 2 * π * ‖s⁻¹‖ * (|γ.im| + 1) + 2 * π * ‖α‖
  let K : ℝ := 3 * π * (s⁻¹).re + π * (s⁻¹).re * (|γ.im| + 1) ^ 2 +
    2 * π * ‖s⁻¹‖ * (|γ.im| + 1) + 2 * π * ‖α‖ * |γ.re| + L ^ 2 / (4 * c₀)
  let C₁ : ℝ := (2 * π / ‖s‖) * Real.exp K
  let C₂ : ℝ := (2 * π / ‖s‖) * (‖γ‖ + 1) * Real.exp K
  let uR : ℤ → ℝ := fun q =>
    C₁ * (|(q : ℝ)| ^ 1 * Real.exp (-c₀ * ((q : ℝ) + (-γ.re)) ^ 2)) +
    C₂ * (|(q : ℝ)| ^ 0 * Real.exp (-c₀ * ((q : ℝ) + (-γ.re)) ^ 2))
  have huR : Summable uR :=
    ((summable_abs_pow_mul_exp_neg_sq hc₀ (-γ.re) 1).mul_left C₁).add
      ((summable_abs_pow_mul_exp_neg_sq hc₀ (-γ.re) 0).mul_left C₂)
  have hR_bd : ∀ q : ℤ, ∀ z ∈ t, ‖fR' q z‖ ≤ uR q := by
    intro q z hz
    have hdist : ‖z - γ‖ < 1 := mem_ball_iff_norm.mp hz
    have hre_total : (-π / s * ((q : ℂ) - z) ^ 2 + 2 * π * I * α * (q : ℂ)).re ≤
        -c₀ * ((q : ℝ) - γ.re) ^ 2 + K := poisson_1d_rhs_re_bound hs α γ z hz q
    have hnorm_qz : ‖(q : ℂ) - z‖ ≤ |(q : ℝ)| + (‖γ‖ + 1) := by
      have hz_le : ‖z‖ ≤ ‖γ‖ + 1 := by
        have : z = γ + (z - γ) := by ring
        rw [this]; linarith [norm_add_le γ (z - γ)]
      calc ‖(q : ℂ) - z‖ ≤ ‖(q : ℂ)‖ + ‖z‖ := norm_sub_le _ _
        _ = |(q : ℝ)| + ‖z‖ := by rw [Complex.norm_intCast]
        _ ≤ |(q : ℝ)| + (‖γ‖ + 1) := by linarith
    dsimp only [fR', fR, uR, C₁, C₂]
    rw [norm_mul, norm_mul, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_exp]
    have hexp_le : Real.exp (-π / s * ((q : ℂ) - z) ^ 2 + 2 * π * I * α * (q : ℂ)).re ≤
        Real.exp K * Real.exp (-c₀ * ((q : ℝ) + (-γ.re)) ^ 2) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have : ((q : ℝ) + (-γ.re)) = (q : ℝ) - γ.re := by ring
      rw [this]; linarith
    have hpref : 2 * π / ‖s‖ * ‖(q : ℂ) - z‖ ≤ 2 * π / ‖s‖ * (|(q : ℝ)| + (‖γ‖ + 1)) :=
      mul_le_mul_of_nonneg_left hnorm_qz (by positivity)
    calc 2 * π / ‖s‖ * ‖(q : ℂ) - z‖ * Real.exp _
        ≤ (2 * π / ‖s‖ * (|(q : ℝ)| + (‖γ‖ + 1))) *
          (Real.exp K * Real.exp (-c₀ * ((q : ℝ) + (-γ.re)) ^ 2)) :=
          mul_le_mul hpref hexp_le (Real.exp_nonneg _) (by positivity)
      _ = _ := by simp only [pow_one, pow_zero, one_mul]; ring
  have hR_summ : Summable (fun q : ℤ => fR q γ) := by
    have h1 := (summable_cexp_neg_quad hsinv (-γ) α 0).mul_left (Complex.exp (2 * π * I * α * γ))
    refine h1.congr fun q => ?_
    dsimp only [fR]; simp only [pow_zero, one_mul, ← Complex.exp_add]; congr 1; ring
  exact hasDerivAt_tsum_of_isPreconnected huR Metric.isOpen_ball (convex_ball γ 1).isPreconnected
    hR_deriv hR_bd (Metric.mem_ball_self zero_lt_one) hR_summ (Metric.mem_ball_self zero_lt_one)

/-- **1D Linear-Weighted Gaussian Poisson Summation** (obtained by differentiating `poisson_1d_const` w.r.t. `γ`). -/
private lemma poisson_1d_linear {s : ℂ} (hs : 0 < s.re) (α γ : ℂ) :
    (∑' n : ℤ, ((n : ℂ) + α) *
        Complex.exp (-π * s * ((n : ℂ) + α) ^ 2 + 2 * π * I * γ * ((n : ℂ) + α))) =
      (-I / (s * s ^ (1 / 2 : ℂ))) *
        ∑' q : ℤ, ((q : ℂ) - γ) *
          Complex.exp (-π / s * ((q : ℂ) - γ) ^ 2 + 2 * π * I * α * (q : ℂ)) := by
  have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs; exact lt_irrefl 0 hs
  have hderiv_L := poisson_1d_lhs_deriv hs α γ
  have hderiv_R := (poisson_1d_rhs_deriv hs α γ).const_mul (1 / s ^ (1 / 2 : ℂ))
  have hfun_eq : (fun z => ∑' n : ℤ, Complex.exp (-π * s * ((n : ℂ) + α) ^ 2 + 2 * π * I * z * ((n : ℂ) + α))) =
      fun z => 1 / s ^ (1 / 2 : ℂ) * ∑' q : ℤ, Complex.exp (-π / s * ((q : ℂ) - z) ^ 2 + 2 * π * I * α * (q : ℂ)) := by
    ext z; exact poisson_1d_const hs α z
  rw [← hfun_eq] at hderiv_R
  have hder_eq := hderiv_L.unique hderiv_R
  rw [show (fun n : ℤ => 2 * π * I * ((n : ℂ) + α) *
      Complex.exp (-π * s * ((n : ℂ) + α) ^ 2 + 2 * π * I * γ * ((n : ℂ) + α))) =
      fun n : ℤ => (2 * π * I) * (((n : ℂ) + α) *
      Complex.exp (-π * s * ((n : ℂ) + α) ^ 2 + 2 * π * I * γ * ((n : ℂ) + α))) by ext n; ring,
    tsum_mul_left] at hder_eq
  rw [show (fun q : ℤ => 2 * π / s * ((q : ℂ) - γ) *
      Complex.exp (-π / s * ((q : ℂ) - γ) ^ 2 + 2 * π * I * α * (q : ℂ))) =
      fun q : ℤ => (2 * π / s) * (((q : ℂ) - γ) *
      Complex.exp (-π / s * ((q : ℂ) - γ) ^ 2 + 2 * π * I * α * (q : ℂ))) by ext q; ring,
    tsum_mul_left] at hder_eq
  have h2piI : (2 * (π : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hmul_inv := congrArg ((2 * (π : ℂ) * I)⁻¹ * ·) hder_eq
  rw [← mul_assoc, inv_mul_cancel₀ h2piI, one_mul] at hmul_inv
  rw [hmul_inv, ← mul_assoc, ← mul_assoc]
  congr 1
  have hcpow0 : s ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hs0]; exact Complex.exp_ne_zero _
  field_simp [hs0, hcpow0, Real.pi_ne_zero, Complex.I_ne_zero]
  rw [Complex.I_sq]; ring

/-- Helper: `((r : ℂ) * t) ^ (1 / 2 : ℂ) * t ^ (1 / 2 : ℂ) = (Real.sqrt r : ℂ) * t` for `r > 0` and `0 < t.re`. -/
private lemma cpow_half_mul_ofReal_mul {r : ℝ} (hr : 0 < r) {t : ℂ} (ht : 0 < t.re) :
    ((r : ℂ) * t) ^ (1 / 2 : ℂ) * t ^ (1 / 2 : ℂ) = (Real.sqrt r : ℂ) * t := by
  have ht0 : t ≠ 0 := fun h => by rw [h, Complex.zero_re] at ht; exact lt_irrefl 0 ht
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr0 ht0), Complex.cpow_def_of_ne_zero ht0,
    ← Complex.exp_add, Complex.log_ofReal_mul hr ht0]
  have hsplit : ((Real.log r : ℂ) + Complex.log t) * (1 / 2 : ℂ) + Complex.log t * (1 / 2 : ℂ) =
      (Real.log r : ℂ) * (1 / 2 : ℂ) + Complex.log t := by ring
  rw [hsplit, Complex.exp_add, Complex.exp_log ht0]
  congr 1
  rw [show (Real.log r : ℂ) * (1 / 2 : ℂ) = ((Real.log r * (1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp]
  congr 1
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr]

/-- 2D Gaussian summability for `Q_β(m + α₁, n + α₂)` when `0 < t.re`. -/
private lemma summable_2d_gaussian {β : ℕ} (hβ : β = 0 ∨ β = 1) {t : ℂ} (ht : 0 < t.re)
    (α₁ α₂ : ℝ) (k : ℕ) :
    Summable (fun v : ℤ × ℤ =>
      (‖(v.1 : ℂ) + α₁‖ + ‖(v.2 : ℂ) + α₂‖) ^ k *
        ‖Complex.exp (-π * t * qFormC β ((v.1 : ℂ) + α₁) ((v.2 : ℂ) + α₂))‖) := by
  have hc : 0 < π * t.re / 2 := by positivity
  have hbound : ∀ v : ℤ × ℤ,
      (‖(v.1 : ℂ) + α₁‖ + ‖(v.2 : ℂ) + α₂‖) ^ k *
        ‖Complex.exp (-π * t * qFormC β ((v.1 : ℂ) + α₁) ((v.2 : ℂ) + α₂))‖ ≤
        (2 ^ k * (|(v.1 : ℝ) + α₁| ^ k * Real.exp (-(π * t.re / 2) * ((v.1 : ℝ) + α₁) ^ 2))) *
          Real.exp (-(π * t.re / 2) * ((v.2 : ℝ) + α₂) ^ 2) +
        Real.exp (-(π * t.re / 2) * ((v.1 : ℝ) + α₁) ^ 2) *
          (2 ^ k * (|(v.2 : ℝ) + α₂| ^ k * Real.exp (-(π * t.re / 2) * ((v.2 : ℝ) + α₂) ^ 2))) := by
    intro ⟨m, n⟩
    set x : ℝ := (m : ℝ) + α₁
    set y : ℝ := (n : ℝ) + α₂
    have hqR : qFormC β ((m : ℂ) + α₁) ((n : ℂ) + α₂) = ((x ^ 2 + (β : ℝ) * x * y + y ^ 2 : ℝ) : ℂ) := by
      simp only [qFormC, x, y]; push_cast; ring
    have hq_lb : (1 / 2 : ℝ) * (x ^ 2 + y ^ 2) ≤ x ^ 2 + (β : ℝ) * x * y + y ^ 2 := by
      rcases hβ with rfl | rfl <;> simp only [Nat.cast_zero, Nat.cast_one]
      · nlinarith [sq_nonneg x, sq_nonneg y]
      · nlinarith [sq_nonneg (x + y)]
    rw [Complex.norm_exp, hqR,
      show (-π * t * ((x ^ 2 + (β : ℝ) * x * y + y ^ 2 : ℝ) : ℂ)).re =
        -π * t.re * (x ^ 2 + (β : ℝ) * x * y + y ^ 2) by
          rw [show (-π * t * ((x ^ 2 + (β : ℝ) * x * y + y ^ 2 : ℝ) : ℂ)) =
            ((-π * (x ^ 2 + (β : ℝ) * x * y + y ^ 2) : ℝ) : ℂ) * t by push_cast; ring,
            Complex.re_ofReal_mul]; ring]
    have hexp : Real.exp (-π * t.re * (x ^ 2 + (β : ℝ) * x * y + y ^ 2)) ≤
        Real.exp (-(π * t.re / 2) * x ^ 2) * Real.exp (-(π * t.re / 2) * y ^ 2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    have hnx : ‖(m : ℂ) + α₁‖ = |x| := by
      rw [show ((m : ℂ) + (α₁ : ℂ)) = (x : ℂ) by simp [x], Complex.norm_real, Real.norm_eq_abs]
    have hny : ‖(n : ℂ) + α₂‖ = |y| := by
      rw [show ((n : ℂ) + (α₂ : ℂ)) = (y : ℂ) by simp [y], Complex.norm_real, Real.norm_eq_abs]
    rw [hnx, hny]
    have hpow_le : (|x| + |y|) ^ k ≤ 2 ^ k * |x| ^ k + 2 ^ k * |y| ^ k := by
      calc (|x| + |y|) ^ k ≤ (2 * max |x| |y|) ^ k :=
            pow_le_pow_left₀ (by positivity) (by linarith [le_max_left |x| |y|, le_max_right |x| |y|]) k
        _ = 2 ^ k * (max |x| |y|) ^ k := mul_pow _ _ _
        _ ≤ 2 ^ k * (|x| ^ k + |y| ^ k) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rcases le_total |x| |y| with h | h
            · rw [max_eq_right h]; linarith [pow_nonneg (abs_nonneg x) k]
            · rw [max_eq_left h]; linarith [pow_nonneg (abs_nonneg y) k]
        _ = 2 ^ k * |x| ^ k + 2 ^ k * |y| ^ k := by ring
    calc (|x| + |y|) ^ k * Real.exp (-π * t.re * (x ^ 2 + (β : ℝ) * x * y + y ^ 2))
        ≤ (2 ^ k * |x| ^ k + 2 ^ k * |y| ^ k) *
          (Real.exp (-(π * t.re / 2) * x ^ 2) * Real.exp (-(π * t.re / 2) * y ^ 2)) :=
          mul_le_mul hpow_le hexp (Real.exp_nonneg _) (by positivity)
      _ = _ := by ring
  have hs1 : ∀ α : ℝ, Summable (fun m : ℤ => |(m : ℝ) + α| ^ k * Real.exp (-(π * t.re / 2) * ((m : ℝ) + α) ^ 2)) := by
    intro α
    have ha := (summable_abs_pow_mul_exp_neg_sq hc α k).mul_left (2 ^ k)
    have hb := (summable_abs_pow_mul_exp_neg_sq hc α 0).mul_left (2 ^ k * |α| ^ k)
    refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) (ha.add hb)
    have htri : |(m : ℝ) + α| ^ k ≤ 2 ^ k * |(m : ℝ)| ^ k + 2 ^ k * |α| ^ k := by
      calc |(m : ℝ) + α| ^ k ≤ (|(m : ℝ)| + |α|) ^ k := pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) k
        _ ≤ (2 * max |(m : ℝ)| |α|) ^ k :=
            pow_le_pow_left₀ (by positivity) (by linarith [le_max_left |(m : ℝ)| |α|, le_max_right |(m : ℝ)| |α|]) k
        _ = 2 ^ k * (max |(m : ℝ)| |α|) ^ k := mul_pow _ _ _
        _ ≤ 2 ^ k * (|(m : ℝ)| ^ k + |α| ^ k) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rcases le_total |(m : ℝ)| |α| with h | h
            · rw [max_eq_right h]; linarith [pow_nonneg (abs_nonneg (m : ℝ)) k]
            · rw [max_eq_left h]; linarith [pow_nonneg (abs_nonneg α) k]
        _ = 2 ^ k * |(m : ℝ)| ^ k + 2 ^ k * |α| ^ k := by ring
    have := mul_le_mul_of_nonneg_right htri (Real.exp_nonneg (-(π * t.re / 2) * ((m : ℝ) + α) ^ 2))
    simp only [pow_zero, one_mul]
    linarith
  have hs0 : ∀ α : ℝ, Summable (fun m : ℤ => Real.exp (-(π * t.re / 2) * ((m : ℝ) + α) ^ 2)) := fun α => by
    simpa using summable_abs_pow_mul_exp_neg_sq hc α 0
  have hp1 := ((hs1 α₁).mul_left (2 ^ k)).mul_of_nonneg (hs0 α₂) (fun _ => by positivity) (fun _ => Real.exp_nonneg _)
  have hp2 := (hs0 α₁).mul_of_nonneg ((hs1 α₂).mul_left (2 ^ k)) (fun _ => Real.exp_nonneg _) (fun _ => by positivity)
  exact Summable.of_nonneg_of_le (fun _ => by positivity) hbound (hp1.add hp2)

/-- Bound on `‖iotaC β x y‖` in terms of `‖x‖ + ‖y‖`. -/
private lemma norm_iotaC_le {β : ℕ} (hβ : β = 0 ∨ β = 1) (x y : ℂ) :
    ‖iotaC β x y‖ ≤ 2 * (‖x‖ + ‖y‖) := by
  have hD : Real.sqrt (discBeta β) ≤ 2 := by
    rcases hβ with rfl | rfl
    · have h4 : (discBeta 0 : ℝ) = 4 := by norm_num [discBeta]
      rw [h4, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    · have h3 : (discBeta 1 : ℝ) = 3 := by norm_num [discBeta]
      rw [h3, Real.sqrt_le_left (by norm_num)]; norm_num
  have hβ_le : (β : ℝ) ≤ 1 := by rcases hβ with rfl | rfl <;> norm_num
  dsimp only [iotaC]
  calc ‖(x + (β : ℂ) / 2 * y) + I * ((Real.sqrt (discBeta β) : ℂ) / 2) * y‖
      ≤ ‖x + (β : ℂ) / 2 * y‖ + ‖I * ((Real.sqrt (discBeta β) : ℂ) / 2) * y‖ := norm_add_le _ _
    _ ≤ (‖x‖ + ‖(β : ℂ) / 2 * y‖) + ‖I * ((Real.sqrt (discBeta β) : ℂ) / 2) * y‖ := by
        linarith [norm_add_le x ((β : ℂ) / 2 * y)]
    _ = ‖x‖ + ((β : ℝ) / 2 + Real.sqrt (discBeta β) / 2) * ‖y‖ := by
        simp only [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_ofNat, Complex.norm_I,
          one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        ring
    _ ≤ 2 * (‖x‖ + ‖y‖) := by nlinarith [norm_nonneg x, norm_nonneg y]

/-- Scaled parameter `s = (D_β / 4) * t` for 2D Poisson summation. -/
private noncomputable def scaleS (β : ℕ) (t : ℂ) : ℂ :=
  (((discBeta β : ℝ) / 4 : ℝ) : ℂ) * t

/-- Inner `m`-sum step of 2D harmonic Poisson summation. -/
private lemma poisson_2d_inner_m {β : ℕ} (hβ : β = 0 ∨ β = 1) {t : ℂ} (ht : 0 < t.re)
    (α₁ α₂ : ℝ) (n : ℤ) :
    (∑' m : ℤ, iotaC β ((m : ℂ) + α₁) ((n : ℂ) + α₂) *
      Complex.exp (-π * t * qFormC β ((m : ℂ) + α₁) ((n : ℂ) + α₂))) =
    ∑' r : ℤ,
      ((-I / (t * t ^ (1 / 2 : ℂ))) * (r : ℂ) +
        (1 / t ^ (1 / 2 : ℂ)) * (I * ((Real.sqrt (discBeta β) : ℂ) / 2) * ((n : ℂ) + α₂))) *
      Complex.exp (-π / t * (r : ℂ) ^ 2 + 2 * π * I * (α₁ : ℂ) * (r : ℂ)) *
      Complex.exp (-π * scaleS β t * ((n : ℂ) + α₂) ^ 2 + 2 * π * I * (((β : ℂ) / 2) * (r : ℂ)) * ((n : ℂ) + α₂)) := by
  let s : ℂ := scaleS β t
  change _ = ∑' r : ℤ,
      ((-I / (t * t ^ (1 / 2 : ℂ))) * (r : ℂ) +
        (1 / t ^ (1 / 2 : ℂ)) * (I * ((Real.sqrt (discBeta β) : ℂ) / 2) * ((n : ℂ) + α₂))) *
      Complex.exp (-π / t * (r : ℂ) ^ 2 + 2 * π * I * (α₁ : ℂ) * (r : ℂ)) *
      Complex.exp (-π * s * ((n : ℂ) + α₂) ^ 2 + 2 * π * I * (((β : ℂ) / 2) * (r : ℂ)) * ((n : ℂ) + α₂))
  let α' : ℂ := (α₁ : ℂ) + ((β : ℂ) / 2) * ((n : ℂ) + α₂)
  have hq_split : ∀ m : ℤ,
      -π * t * qFormC β ((m : ℂ) + α₁) ((n : ℂ) + α₂) =
      (-π * s * ((n : ℂ) + α₂) ^ 2) + (-π * t * ((m : ℂ) + α') ^ 2) := by
    intro m
    dsimp only [qFormC, s, scaleS, α']
    have hD_c : (discBeta β : ℂ) = 4 - (β : ℂ) ^ 2 := by exact_mod_cast discBeta_cast_int hβ
    push_cast; rw [hD_c]; ring
  have hterm_split : ∀ m : ℤ,
      iotaC β ((m : ℂ) + α₁) ((n : ℂ) + α₂) *
        Complex.exp (-π * t * qFormC β ((m : ℂ) + α₁) ((n : ℂ) + α₂)) =
      Complex.exp (-π * s * ((n : ℂ) + α₂) ^ 2) *
        (((m : ℂ) + α') * Complex.exp (-π * t * ((m : ℂ) + α') ^ 2 + 2 * π * I * 0 * ((m : ℂ) + α'))) +
      (Complex.exp (-π * s * ((n : ℂ) + α₂) ^ 2) * (I * ((Real.sqrt (discBeta β) : ℂ) / 2) * ((n : ℂ) + α₂))) *
        Complex.exp (-π * t * ((m : ℂ) + α') ^ 2 + 2 * π * I * 0 * ((m : ℂ) + α')) := by
    intro m
    rw [hq_split m, Complex.exp_add]
    dsimp only [iotaC, α']; ring_nf
  simp_rw [hterm_split]
  have hsm1 : Summable (fun m : ℤ => ((m : ℂ) + α') *
      Complex.exp (-π * t * ((m : ℂ) + α') ^ 2 + 2 * π * I * 0 * ((m : ℂ) + α'))) := by
    simpa using summable_cexp_neg_quad ht α' 0 1
  have hsm0 : Summable (fun m : ℤ =>
      Complex.exp (-π * t * ((m : ℂ) + α') ^ 2 + 2 * π * I * 0 * ((m : ℂ) + α'))) := by
    simpa using summable_cexp_neg_quad ht α' 0 0
  rw [Summable.tsum_add (hsm1.mul_left _) (hsm0.mul_left _), tsum_mul_left, tsum_mul_left,
    poisson_1d_linear ht α' 0, poisson_1d_const ht α' 0]
  simp only [sub_zero]
  set c1 : ℂ := Complex.exp (-π * s * ((n : ℂ) + α₂) ^ 2) * (-I / (t * t ^ (1 / 2 : ℂ)))
  set c2 : ℂ := (Complex.exp (-π * s * ((n : ℂ) + α₂) ^ 2) * (I * ((Real.sqrt (discBeta β) : ℂ) / 2) * ((n : ℂ) + α₂))) * (1 / t ^ (1 / 2 : ℂ))
  have hpull1 : Complex.exp (-π * s * ((n : ℂ) + α₂) ^ 2) *
      ((-I / (t * t ^ (1 / 2 : ℂ))) * ∑' r : ℤ, (r : ℂ) * Complex.exp (-π / t * (r : ℂ) ^ 2 + 2 * π * I * α' * (r : ℂ))) =
      ∑' r : ℤ, c1 * ((r : ℂ) * Complex.exp (-π / t * (r : ℂ) ^ 2 + 2 * π * I * α' * (r : ℂ))) := by
    rw [← mul_assoc, tsum_mul_left]
  have hpull2 : (Complex.exp (-π * s * ((n : ℂ) + α₂) ^ 2) * (I * ((Real.sqrt (discBeta β) : ℂ) / 2) * ((n : ℂ) + α₂))) *
      ((1 / t ^ (1 / 2 : ℂ)) * ∑' r : ℤ, Complex.exp (-π / t * (r : ℂ) ^ 2 + 2 * π * I * α' * (r : ℂ))) =
      ∑' r : ℤ, c2 * Complex.exp (-π / t * (r : ℂ) ^ 2 + 2 * π * I * α' * (r : ℂ)) := by
    rw [← mul_assoc, tsum_mul_left]
  rw [hpull1, hpull2]
  have hsr1 : Summable (fun r : ℤ => (r : ℂ) *
      Complex.exp (-π / t * (r : ℂ) ^ 2 + 2 * π * I * α' * (r : ℂ))) := by
    simpa [div_eq_mul_inv] using summable_cexp_neg_quad (inv_re_pos ht) 0 α' 1
  have hsr0 : Summable (fun r : ℤ =>
      Complex.exp (-π / t * (r : ℂ) ^ 2 + 2 * π * I * α' * (r : ℂ))) := by
    simpa [div_eq_mul_inv] using summable_cexp_neg_quad (inv_re_pos ht) 0 α' 0
  rw [← Summable.tsum_add (hsr1.mul_left c1) (hsr0.mul_left c2)]
  refine tsum_congr fun r => ?_
  have hexp_eq : Complex.exp (-π * s * ((n : ℂ) + α₂) ^ 2) *
      Complex.exp (-π / t * (r : ℂ) ^ 2 + 2 * π * I * α' * (r : ℂ)) =
      Complex.exp (-π / t * (r : ℂ) ^ 2 + 2 * π * I * (α₁ : ℂ) * (r : ℂ)) *
      Complex.exp (-π * s * ((n : ℂ) + α₂) ^ 2 + 2 * π * I * (((β : ℂ) / 2) * (r : ℂ)) * ((n : ℂ) + α₂)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; dsimp only [α']; ring
  dsimp only [c1, c2]
  calc _ = (Complex.exp (-π * s * ((n : ℂ) + α₂) ^ 2) *
            Complex.exp (-π / t * (r : ℂ) ^ 2 + 2 * π * I * α' * (r : ℂ))) *
            ((-I / (t * t ^ (1 / 2 : ℂ))) * (r : ℂ) +
             (1 / t ^ (1 / 2 : ℂ)) * (I * ((Real.sqrt (discBeta β) : ℂ) / 2) * ((n : ℂ) + α₂))) := by ring
    _ = _ := by rw [hexp_eq]; ring

/-- Inner `n`-sum step of 2D harmonic Poisson summation. -/
private lemma poisson_2d_inner_n {β : ℕ} (hβ : β = 0 ∨ β = 1) {t : ℂ} (ht : 0 < t.re)
    (α₁ α₂ : ℝ) (r : ℤ) :
    (∑' n : ℤ,
      ((-I / (t * t ^ (1 / 2 : ℂ))) * (r : ℂ) +
        (1 / t ^ (1 / 2 : ℂ)) * (I * ((Real.sqrt (discBeta β) : ℂ) / 2) * ((n : ℂ) + α₂))) *
      Complex.exp (-π / t * (r : ℂ) ^ 2 + 2 * π * I * (α₁ : ℂ) * (r : ℂ)) *
      Complex.exp (-π * scaleS β t * ((n : ℂ) + α₂) ^ 2 + 2 * π * I * (((β : ℂ) / 2) * (r : ℂ)) * ((n : ℂ) + α₂))) =
    ∑' q : ℤ,
      (4 / ((discBeta β : ℂ) * t ^ 2)) * iotaC β (q : ℂ) (-(r : ℂ)) *
      Complex.exp (2 * π * I * ((α₁ : ℂ) * (r : ℂ) + (α₂ : ℂ) * (q : ℂ))) *
      Complex.exp (-(4 * π / ((discBeta β : ℂ) * t)) * qFormC β (q : ℂ) (-(r : ℂ))) := by
  let s : ℂ := scaleS β t
  change (∑' n : ℤ,
      ((-I / (t * t ^ (1 / 2 : ℂ))) * (r : ℂ) +
        (1 / t ^ (1 / 2 : ℂ)) * (I * ((Real.sqrt (discBeta β) : ℂ) / 2) * ((n : ℂ) + α₂))) *
      Complex.exp (-π / t * (r : ℂ) ^ 2 + 2 * π * I * (α₁ : ℂ) * (r : ℂ)) *
      Complex.exp (-π * s * ((n : ℂ) + α₂) ^ 2 + 2 * π * I * (((β : ℂ) / 2) * (r : ℂ)) * ((n : ℂ) + α₂))) = _
  have ht0 : t ≠ 0 := fun h => by rw [h, Complex.zero_re] at ht; exact lt_irrefl 0 ht
  have hD_pos : (0 : ℝ) < (discBeta β : ℝ) := Nat.cast_pos.mpr (discBeta_pos hβ)
  have hD0 : (discBeta β : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (discBeta_ne_zero hβ)
  have hr₀ : (0 : ℝ) < (discBeta β : ℝ) / 4 := by positivity
  have hs : 0 < s.re := by dsimp only [s, scaleS]; rw [Complex.re_ofReal_mul]; exact mul_pos hr₀ ht
  have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs; exact lt_irrefl 0 hs
  have hsqrt_prod : s ^ (1 / 2 : ℂ) * t ^ (1 / 2 : ℂ) = ((Real.sqrt (discBeta β) : ℂ) / 2) * t := by
    rw [show s = (((discBeta β : ℝ) / 4 : ℝ) : ℂ) * t from rfl, cpow_half_mul_ofReal_mul hr₀ ht]
    congr 1
    rw [Real.sqrt_div (Nat.cast_nonneg _), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    push_cast; rfl
  have hts_sq : ((Real.sqrt (discBeta β) : ℂ)) ^ 2 = (discBeta β : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have hsqrt_ne : (Real.sqrt (discBeta β) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hD_pos)
  have ht_half0 : t ^ (1 / 2 : ℂ) ≠ 0 := by rw [Complex.cpow_def_of_ne_zero ht0]; exact Complex.exp_ne_zero _
  have hs_half0 : s ^ (1 / 2 : ℂ) ≠ 0 := by rw [Complex.cpow_def_of_ne_zero hs0]; exact Complex.exp_ne_zero _
  let γ' : ℂ := ((β : ℂ) / 2) * (r : ℂ)
  let E_r : ℂ := Complex.exp (-π / t * (r : ℂ) ^ 2 + 2 * π * I * (α₁ : ℂ) * (r : ℂ))
  have hsplit : ∀ n : ℤ,
      ((-I / (t * t ^ (1 / 2 : ℂ))) * (r : ℂ) +
        (1 / t ^ (1 / 2 : ℂ)) * (I * ((Real.sqrt (discBeta β) : ℂ) / 2) * ((n : ℂ) + α₂))) * E_r *
      Complex.exp (-π * s * ((n : ℂ) + α₂) ^ 2 + 2 * π * I * γ' * ((n : ℂ) + α₂)) =
      (((-I / (t * t ^ (1 / 2 : ℂ))) * (r : ℂ)) * E_r) *
        Complex.exp (-π * s * ((n : ℂ) + α₂) ^ 2 + 2 * π * I * γ' * ((n : ℂ) + α₂)) +
      (((1 / t ^ (1 / 2 : ℂ)) * (I * ((Real.sqrt (discBeta β) : ℂ) / 2))) * E_r) *
        (((n : ℂ) + α₂) * Complex.exp (-π * s * ((n : ℂ) + α₂) ^ 2 + 2 * π * I * γ' * ((n : ℂ) + α₂))) := by
    intro n; ring
  simp_rw [show ∀ n : ℤ, ((-I / (t * t ^ (1 / 2 : ℂ))) * (r : ℂ) +
        (1 / t ^ (1 / 2 : ℂ)) * (I * ((Real.sqrt (discBeta β) : ℂ) / 2) * ((n : ℂ) + α₂))) *
      Complex.exp (-π / t * (r : ℂ) ^ 2 + 2 * π * I * (α₁ : ℂ) * (r : ℂ)) *
      Complex.exp (-π * s * ((n : ℂ) + α₂) ^ 2 + 2 * π * I * (((β : ℂ) / 2) * (r : ℂ)) * ((n : ℂ) + α₂)) = _ from hsplit]
  have hsn0 : Summable (fun n : ℤ =>
      Complex.exp (-π * s * ((n : ℂ) + α₂) ^ 2 + 2 * π * I * γ' * ((n : ℂ) + α₂))) := by
    simpa using summable_cexp_neg_quad hs α₂ γ' 0
  have hsn1 : Summable (fun n : ℤ => ((n : ℂ) + α₂) *
      Complex.exp (-π * s * ((n : ℂ) + α₂) ^ 2 + 2 * π * I * γ' * ((n : ℂ) + α₂))) := by
    simpa using summable_cexp_neg_quad hs α₂ γ' 1
  rw [Summable.tsum_add (hsn0.mul_left _) (hsn1.mul_left _), tsum_mul_left, tsum_mul_left,
    poisson_1d_const hs α₂ γ', poisson_1d_linear hs α₂ γ']
  set d1 : ℂ := (((-I / (t * t ^ (1 / 2 : ℂ))) * (r : ℂ)) * E_r) * (1 / s ^ (1 / 2 : ℂ))
  set d2 : ℂ := (((1 / t ^ (1 / 2 : ℂ)) * (I * ((Real.sqrt (discBeta β) : ℂ) / 2))) * E_r) * (-I / (s * s ^ (1 / 2 : ℂ)))
  have hpull1 : (((-I / (t * t ^ (1 / 2 : ℂ))) * (r : ℂ)) * E_r) *
      ((1 / s ^ (1 / 2 : ℂ)) * ∑' q : ℤ, Complex.exp (-π / s * ((q : ℂ) - γ') ^ 2 + 2 * π * I * (α₂ : ℂ) * (q : ℂ))) =
      ∑' q : ℤ, d1 * Complex.exp (-π / s * ((q : ℂ) - γ') ^ 2 + 2 * π * I * (α₂ : ℂ) * (q : ℂ)) := by
    rw [← mul_assoc, tsum_mul_left]
  have hpull2 : (((1 / t ^ (1 / 2 : ℂ)) * (I * ((Real.sqrt (discBeta β) : ℂ) / 2))) * E_r) *
      ((-I / (s * s ^ (1 / 2 : ℂ))) * ∑' q : ℤ, ((q : ℂ) - γ') * Complex.exp (-π / s * ((q : ℂ) - γ') ^ 2 + 2 * π * I * (α₂ : ℂ) * (q : ℂ))) =
      ∑' q : ℤ, d2 * (((q : ℂ) - γ') * Complex.exp (-π / s * ((q : ℂ) - γ') ^ 2 + 2 * π * I * (α₂ : ℂ) * (q : ℂ))) := by
    rw [← mul_assoc, tsum_mul_left]
  rw [hpull1, hpull2]
  have hsq0 : Summable (fun q : ℤ =>
      Complex.exp (-π / s * ((q : ℂ) - γ') ^ 2 + 2 * π * I * (α₂ : ℂ) * (q : ℂ))) := by
    have h1 := (summable_cexp_neg_quad (inv_re_pos hs) (-γ') α₂ 0).mul_left (Complex.exp (2 * π * I * (α₂ : ℂ) * γ'))
    refine h1.congr fun q => ?_
    simp only [pow_zero, one_mul, ← Complex.exp_add]; congr 1; ring
  have hsq1 : Summable (fun q : ℤ => ((q : ℂ) - γ') *
      Complex.exp (-π / s * ((q : ℂ) - γ') ^ 2 + 2 * π * I * (α₂ : ℂ) * (q : ℂ))) := by
    have h1 := (summable_cexp_neg_quad (inv_re_pos hs) (-γ') α₂ 1).mul_left (Complex.exp (2 * π * I * (α₂ : ℂ) * γ'))
    refine h1.congr fun q => ?_
    rw [pow_one, ← mul_assoc, mul_comm (Complex.exp (2 * π * I * (α₂ : ℂ) * γ')), mul_assoc, ← Complex.exp_add]
    congr 2; ring
  rw [← Summable.tsum_add (hsq0.mul_left d1) (hsq1.mul_left d2)]
  refine tsum_congr fun q => ?_
  have hexp_comb : E_r * Complex.exp (-π / s * ((q : ℂ) - γ') ^ 2 + 2 * π * I * (α₂ : ℂ) * (q : ℂ)) =
      Complex.exp (2 * π * I * ((α₁ : ℂ) * (r : ℂ) + (α₂ : ℂ) * (q : ℂ))) *
      Complex.exp (-(4 * π / ((discBeta β : ℂ) * t)) * qFormC β (q : ℂ) (-(r : ℂ))) := by
    dsimp only [E_r, s, scaleS, γ', qFormC]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hD_c : (discBeta β : ℂ) = 4 - (β : ℂ) ^ 2 := by exact_mod_cast discBeta_cast_int hβ
    push_cast; field_simp [hD0, ht0]; rw [hD_c]; ring
  have hcoeff_eq :
      ((-I / (t * t ^ (1 / 2 : ℂ))) * (r : ℂ)) * (1 / s ^ (1 / 2 : ℂ)) +
      ((1 / t ^ (1 / 2 : ℂ)) * (I * ((Real.sqrt (discBeta β) : ℂ) / 2))) *
        (-I / (s * s ^ (1 / 2 : ℂ))) * ((q : ℂ) - γ') =
      (4 / ((discBeta β : ℂ) * t ^ 2)) * iotaC β (q : ℂ) (-(r : ℂ)) := by
    have h1 : 1 / (t ^ (1 / 2 : ℂ) * s ^ (1 / 2 : ℂ)) = 2 / ((Real.sqrt (discBeta β) : ℂ) * t) := by
      rw [mul_comm, hsqrt_prod]; field_simp [hsqrt_ne, ht0]
    have h2 : s = ((discBeta β : ℂ) / 4) * t := by dsimp only [s, scaleS]; push_cast; ring
    dsimp only [iotaC, γ']
    have htermA : ((-I / (t * t ^ (1 / 2 : ℂ))) * (r : ℂ)) * (1 / s ^ (1 / 2 : ℂ)) =
        (4 / ((discBeta β : ℂ) * t ^ 2)) * (I * ((Real.sqrt (discBeta β) : ℂ) / 2) * (-(r : ℂ))) := by
      have hstep : ((-I / (t * t ^ (1 / 2 : ℂ))) * (r : ℂ)) * (1 / s ^ (1 / 2 : ℂ)) =
          (-I * (r : ℂ) / t) * (1 / (t ^ (1 / 2 : ℂ) * s ^ (1 / 2 : ℂ))) := by
        field_simp [ht0, ht_half0, hs_half0]
      rw [hstep, h1]
      field_simp [hD0, ht0, hsqrt_ne]
      rw [hts_sq]; ring
    have htermB : ((1 / t ^ (1 / 2 : ℂ)) * (I * ((Real.sqrt (discBeta β) : ℂ) / 2))) *
          (-I / (s * s ^ (1 / 2 : ℂ))) * ((q : ℂ) - (β : ℂ) / 2 * (r : ℂ)) =
        (4 / ((discBeta β : ℂ) * t ^ 2)) * ((q : ℂ) + (β : ℂ) / 2 * (-(r : ℂ))) := by
      have hstep : ((1 / t ^ (1 / 2 : ℂ)) * (I * ((Real.sqrt (discBeta β) : ℂ) / 2))) *
            (-I / (s * s ^ (1 / 2 : ℂ))) =
          ((Real.sqrt (discBeta β) : ℂ) / (2 * s)) * (1 / (t ^ (1 / 2 : ℂ) * s ^ (1 / 2 : ℂ))) := by
        field_simp [ht_half0, hs_half0, hs0]; rw [Complex.I_sq]; ring
      rw [hstep, h1, h2]
      field_simp [hD0, ht0, hsqrt_ne]; ring
    rw [htermA, htermB]; ring
  dsimp only [d1, d2]
  calc _ = (((-I / (t * t ^ (1 / 2 : ℂ))) * (r : ℂ)) * (1 / s ^ (1 / 2 : ℂ)) +
            ((1 / t ^ (1 / 2 : ℂ)) * (I * ((Real.sqrt (discBeta β) : ℂ) / 2))) *
              (-I / (s * s ^ (1 / 2 : ℂ))) * ((q : ℂ) - γ')) *
            (E_r * Complex.exp (-π / s * ((q : ℂ) - γ') ^ 2 + 2 * π * I * (α₂ : ℂ) * (q : ℂ))) := by ring
    _ = _ := by rw [hcoeff_eq, hexp_comb]; ring

/-- Helper: joint summability of the intermediate `(n, r)` sum in `poisson_2d_harmonic`. -/
private lemma poisson_2d_mid_summable {β : ℕ} (hβ : β = 0 ∨ β = 1) {t : ℂ} (ht : 0 < t.re)
    (α₁ α₂ : ℝ) :
    Summable (fun p : ℤ × ℤ =>
      ((-I / (t * t ^ (1 / 2 : ℂ))) * (p.2 : ℂ) +
        (1 / t ^ (1 / 2 : ℂ)) * (I * ((Real.sqrt (discBeta β) : ℂ) / 2) * ((p.1 : ℂ) + α₂))) *
      Complex.exp (-π / t * (p.2 : ℂ) ^ 2 + 2 * π * I * (α₁ : ℂ) * (p.2 : ℂ)) *
      Complex.exp (-π * scaleS β t * ((p.1 : ℂ) + α₂) ^ 2 + 2 * π * I * (((β : ℂ) / 2) * (p.2 : ℂ)) * ((p.1 : ℂ) + α₂))) := by
  let s : ℂ := scaleS β t
  change Summable (fun p : ℤ × ℤ =>
      ((-I / (t * t ^ (1 / 2 : ℂ))) * (p.2 : ℂ) +
        (1 / t ^ (1 / 2 : ℂ)) * (I * ((Real.sqrt (discBeta β) : ℂ) / 2) * ((p.1 : ℂ) + α₂))) *
      Complex.exp (-π / t * (p.2 : ℂ) ^ 2 + 2 * π * I * (α₁ : ℂ) * (p.2 : ℂ)) *
      Complex.exp (-π * s * ((p.1 : ℂ) + α₂) ^ 2 + 2 * π * I * (((β : ℂ) / 2) * (p.2 : ℂ)) * ((p.1 : ℂ) + α₂)))
  have hD_pos : (0 : ℝ) < (discBeta β : ℝ) := Nat.cast_pos.mpr (discBeta_pos hβ)
  have hs : 0 < s.re := by dsimp only [s, scaleS]; rw [Complex.re_ofReal_mul]; positivity
  have hre1 : ∀ r : ℤ, ‖Complex.exp (-π / t * (r : ℂ) ^ 2 + 2 * π * I * (α₁ : ℂ) * (r : ℂ))‖ =
      Real.exp (-(π * (t⁻¹).re) * (r : ℝ) ^ 2) := by
    intro r; rw [Complex.norm_exp]; congr 1
    rw [show (-π / t * (r : ℂ) ^ 2 + 2 * π * I * (α₁ : ℂ) * (r : ℂ)) =
      ((-π * (r : ℝ) ^ 2 : ℝ) : ℂ) * t⁻¹ + I * ((2 * π * α₁ * (r : ℝ) : ℝ) : ℂ) by push_cast; ring,
      Complex.add_re, Complex.re_ofReal_mul, Complex.I_mul_re, Complex.ofReal_im, neg_zero, add_zero]
    ring
  have hre2 : ∀ n r : ℤ,
      ‖Complex.exp (-π * s * ((n : ℂ) + α₂) ^ 2 + 2 * π * I * (((β : ℂ) / 2) * (r : ℂ)) * ((n : ℂ) + α₂))‖ =
      Real.exp (-(π * s.re) * ((n : ℝ) + α₂) ^ 2) := by
    intro n r; rw [Complex.norm_exp]; congr 1
    rw [show (-π * s * ((n : ℂ) + α₂) ^ 2 + 2 * π * I * (((β : ℂ) / 2) * (r : ℂ)) * ((n : ℂ) + α₂)) =
      ((-π * ((n : ℝ) + α₂) ^ 2 : ℝ) : ℂ) * s + I * ((π * (β : ℝ) * (r : ℝ) * ((n : ℝ) + α₂) : ℝ) : ℂ) by push_cast; ring,
      Complex.add_re, Complex.re_ofReal_mul, Complex.I_mul_re, Complex.ofReal_im, neg_zero, add_zero]
    ring
  let A₁ : ℝ := ‖-I / (t * t ^ (1 / 2 : ℂ))‖
  let A₂ : ℝ := ‖(1 / t ^ (1 / 2 : ℂ)) * (I * ((Real.sqrt (discBeta β) : ℂ) / 2))‖
  have hs_n0 := summable_abs_pow_mul_exp_neg_sq (mul_pos Real.pi_pos hs) α₂ 0
  have hs_n1 := summable_abs_pow_mul_exp_neg_sq (mul_pos Real.pi_pos hs) α₂ 1
  have hs_r0 := summable_abs_pow_mul_exp_neg_sq (mul_pos Real.pi_pos (inv_re_pos ht)) 0 0
  have hs_r1 := summable_abs_pow_mul_exp_neg_sq (mul_pos Real.pi_pos (inv_re_pos ht)) 0 1
  have h1 := (hs_n0.mul_left A₁).mul_of_nonneg hs_r1 (fun _ => by positivity) (fun _ => by positivity)
  have h2 := (hs_n1.mul_left A₂).mul_of_nonneg hs_r0 (fun _ => by positivity) (fun _ => by positivity)
  have h3 := (hs_n0.mul_left (A₂ * |α₂|)).mul_of_nonneg hs_r0 (fun _ => by positivity) (fun _ => by positivity)
  refine Summable.of_norm_bounded ((h1.add h2).add h3) fun ⟨n, r⟩ => ?_
  rw [norm_mul, norm_mul, hre1 r, hre2 n r]
  have htri : ‖(-I / (t * t ^ (1 / 2 : ℂ))) * (r : ℂ) +
      (1 / t ^ (1 / 2 : ℂ)) * (I * ((Real.sqrt (discBeta β) : ℂ) / 2) * ((n : ℂ) + α₂))‖ ≤
      A₁ * |(r : ℝ)| + A₂ * (|(n : ℝ)| + |α₂|) := by
    calc _ ≤ ‖(-I / (t * t ^ (1 / 2 : ℂ))) * (r : ℂ)‖ +
            ‖((1 / t ^ (1 / 2 : ℂ)) * (I * ((Real.sqrt (discBeta β) : ℂ) / 2))) * ((n : ℂ) + α₂)‖ := by
            rw [show (1 / t ^ (1 / 2 : ℂ)) * (I * ((Real.sqrt (discBeta β) : ℂ) / 2) * ((n : ℂ) + α₂)) =
              ((1 / t ^ (1 / 2 : ℂ)) * (I * ((Real.sqrt (discBeta β) : ℂ) / 2))) * ((n : ℂ) + α₂) by ring]
            exact norm_add_le _ _
      _ = A₁ * |(r : ℝ)| + A₂ * ‖(n : ℂ) + α₂‖ := by simp [A₁, A₂]
      _ ≤ A₁ * |(r : ℝ)| + A₂ * (|(n : ℝ)| + |α₂|) := by
          have hna : ‖(n : ℂ) + α₂‖ ≤ |(n : ℝ)| + |α₂| := by
            calc ‖(n : ℂ) + α₂‖ ≤ ‖(n : ℂ)‖ + ‖(α₂ : ℂ)‖ := norm_add_le _ _
              _ = |(n : ℝ)| + |α₂| := by simp
          nlinarith [norm_nonneg ((1 / t ^ (1 / 2 : ℂ)) * (I * ((Real.sqrt (discBeta β) : ℂ) / 2)))]
  have hmul := mul_le_mul_of_nonneg_right htri
    (mul_nonneg (Real.exp_nonneg (-(π * (t⁻¹).re) * (r : ℝ) ^ 2)) (Real.exp_nonneg (-(π * s.re) * ((n : ℝ) + α₂) ^ 2)))
  simp only [pow_zero, pow_one, one_mul, add_zero]
  linarith

/-- Helper: summability of the RHS of 2D harmonic Poisson summation. -/
private lemma poisson_2d_rhs_summable {β : ℕ} (hβ : β = 0 ∨ β = 1) {t : ℂ} (ht : 0 < t.re)
    (α₁ α₂ : ℝ) :
    Summable (fun w : ℤ × ℤ =>
      iotaC β (w.1 : ℂ) (w.2 : ℂ) *
        Complex.exp (2 * π * I * ((α₁ : ℂ) * (w.2 : ℂ) - (α₂ : ℂ) * (w.1 : ℂ))) *
        Complex.exp (-(4 * π / ((discBeta β : ℂ) * t)) * qFormC β (w.1 : ℂ) (w.2 : ℂ))) := by
  have hD_pos : (0 : ℝ) < (discBeta β : ℝ) := Nat.cast_pos.mpr (discBeta_pos hβ)
  let t' : ℂ := 4 / ((discBeta β : ℂ) * t)
  have ht' : 0 < t'.re := by
    dsimp only [t']
    rw [show (4 / ((discBeta β : ℂ) * t)) = ((4 / (discBeta β : ℝ) : ℝ) : ℂ) * t⁻¹ by push_cast; ring,
      Complex.re_ofReal_mul]
    exact mul_pos (div_pos (by norm_num) hD_pos) (inv_re_pos ht)
  refine Summable.of_norm_bounded ((summable_2d_gaussian hβ ht' 0 0 1).mul_left 2) fun w => ?_
  rw [norm_mul, norm_mul, pow_one]
  have hph : ‖Complex.exp (2 * π * I * ((α₁ : ℂ) * (w.2 : ℂ) - (α₂ : ℂ) * (w.1 : ℂ)))‖ = 1 := by
    rw [Complex.norm_exp]
    have : (2 * π * I * ((α₁ : ℂ) * (w.2 : ℂ) - (α₂ : ℂ) * (w.1 : ℂ))).re = 0 := by
      rw [show (2 * π * I * ((α₁ : ℂ) * (w.2 : ℂ) - (α₂ : ℂ) * (w.1 : ℂ))) =
        I * ((2 * π * (α₁ * (w.2 : ℝ) - α₂ * (w.1 : ℝ)) : ℝ) : ℂ) by push_cast; ring,
        Complex.I_mul_re, Complex.ofReal_im, neg_zero]
    rw [this, Real.exp_zero]
  rw [hph, mul_one]
  have harg : -(4 * π / ((discBeta β : ℂ) * t)) * qFormC β (w.1 : ℂ) (w.2 : ℂ) =
      -π * t' * qFormC β ((w.1 : ℂ) + (0 : ℝ)) ((w.2 : ℂ) + (0 : ℝ)) := by
    simp only [Complex.ofReal_zero, add_zero]; dsimp only [t']; ring
  rw [harg]
  have hni := norm_iotaC_le hβ (w.1 : ℂ) (w.2 : ℂ)
  simp only [Complex.ofReal_zero, add_zero]
  calc ‖iotaC β (w.1 : ℂ) (w.2 : ℂ)‖ * _
      ≤ (2 * (‖(w.1 : ℂ)‖ + ‖(w.2 : ℂ)‖)) * _ := mul_le_mul_of_nonneg_right hni (norm_nonneg _)
    _ = _ := by ring

/-- First half of 2D harmonic Poisson summation (Steps 1–3: `m`-sum and `n ↔ r` Fubini swap). -/
private lemma poisson_2d_step_lhs {β : ℕ} (hβ : β = 0 ∨ β = 1) {t : ℂ} (ht : 0 < t.re)
    (α₁ α₂ : ℝ) :
    (∑' v : ℤ × ℤ, iotaC β ((v.1 : ℂ) + α₁) ((v.2 : ℂ) + α₂) *
        Complex.exp (-π * t * qFormC β ((v.1 : ℂ) + α₁) ((v.2 : ℂ) + α₂))) =
      ∑' r : ℤ, ∑' n : ℤ,
        ((-I / (t * t ^ (1 / 2 : ℂ))) * (r : ℂ) +
          (1 / t ^ (1 / 2 : ℂ)) * (I * ((Real.sqrt (discBeta β) : ℂ) / 2) * ((n : ℂ) + α₂))) *
        Complex.exp (-π / t * (r : ℂ) ^ 2 + 2 * π * I * (α₁ : ℂ) * (r : ℂ)) *
        Complex.exp (-π * scaleS β t * ((n : ℂ) + α₂) ^ 2 + 2 * π * I * (((β : ℂ) / 2) * (r : ℂ)) * ((n : ℂ) + α₂)) := by
  have hL_summ : Summable (fun v : ℤ × ℤ =>
      iotaC β ((v.1 : ℂ) + α₁) ((v.2 : ℂ) + α₂) *
        Complex.exp (-π * t * qFormC β ((v.1 : ℂ) + α₁) ((v.2 : ℂ) + α₂))) := by
    refine Summable.of_norm_bounded ((summable_2d_gaussian hβ ht α₁ α₂ 1).mul_left 2) fun v => ?_
    rw [norm_mul, pow_one]
    calc ‖iotaC β ((v.1 : ℂ) + α₁) ((v.2 : ℂ) + α₂)‖ * _
        ≤ (2 * (‖(v.1 : ℂ) + α₁‖ + ‖(v.2 : ℂ) + α₂‖)) * _ :=
          mul_le_mul_of_nonneg_right (norm_iotaC_le hβ _ _) (norm_nonneg _)
      _ = _ := by ring
  have hL_swap : (∑' v : ℤ × ℤ, iotaC β ((v.1 : ℂ) + α₁) ((v.2 : ℂ) + α₂) *
        Complex.exp (-π * t * qFormC β ((v.1 : ℂ) + α₁) ((v.2 : ℂ) + α₂))) =
      ∑' n : ℤ, ∑' m : ℤ, iotaC β ((m : ℂ) + α₁) ((n : ℂ) + α₂) *
        Complex.exp (-π * t * qFormC β ((m : ℂ) + α₁) ((n : ℂ) + α₂)) := by
    have h1 := (Equiv.prodComm ℤ ℤ).tsum_eq (fun v : ℤ × ℤ =>
      iotaC β ((v.1 : ℂ) + α₁) ((v.2 : ℂ) + α₂) *
        Complex.exp (-π * t * qFormC β ((v.1 : ℂ) + α₁) ((v.2 : ℂ) + α₂)))
    rw [← h1]
    have hcomp := hL_summ.comp_injective (Equiv.prodComm ℤ ℤ).injective
    exact hcomp.tsum_prod' (fun n => hcomp.prod_factor n)
  rw [hL_swap]
  have hstep2 : (∑' n : ℤ, ∑' m : ℤ, iotaC β ((m : ℂ) + α₁) ((n : ℂ) + α₂) *
        Complex.exp (-π * t * qFormC β ((m : ℂ) + α₁) ((n : ℂ) + α₂))) =
      ∑' n : ℤ, ∑' r : ℤ,
        ((-I / (t * t ^ (1 / 2 : ℂ))) * (r : ℂ) +
          (1 / t ^ (1 / 2 : ℂ)) * (I * ((Real.sqrt (discBeta β) : ℂ) / 2) * ((n : ℂ) + α₂))) *
        Complex.exp (-π / t * (r : ℂ) ^ 2 + 2 * π * I * (α₁ : ℂ) * (r : ℂ)) *
        Complex.exp (-π * scaleS β t * ((n : ℂ) + α₂) ^ 2 + 2 * π * I * (((β : ℂ) / 2) * (r : ℂ)) * ((n : ℂ) + α₂)) :=
    tsum_congr (poisson_2d_inner_m hβ ht α₁ α₂)
  rw [hstep2]
  have hmid_summ := poisson_2d_mid_summable hβ ht α₁ α₂
  exact (Summable.tsum_comm' (f := fun n r : ℤ =>
      ((-I / (t * t ^ (1 / 2 : ℂ))) * (r : ℂ) +
        (1 / t ^ (1 / 2 : ℂ)) * (I * ((Real.sqrt (discBeta β) : ℂ) / 2) * ((n : ℂ) + α₂))) *
      Complex.exp (-π / t * (r : ℂ) ^ 2 + 2 * π * I * (α₁ : ℂ) * (r : ℂ)) *
      Complex.exp (-π * scaleS β t * ((n : ℂ) + α₂) ^ 2 + 2 * π * I * (((β : ℂ) / 2) * (r : ℂ)) * ((n : ℂ) + α₂)))
    hmid_summ (fun n => hmid_summ.prod_factor n)
    (fun r => (hmid_summ.comp_injective (Equiv.prodComm ℤ ℤ).injective).prod_factor r)).symm

/-- **2D Harmonic Poisson Summation** for `Q_β(x, y) = x² + β x y + y²` (`β ∈ {0, 1}`), valid for all `t : ℂ` with `0 < t.re` and all `α₁, α₂ : ℝ`. -/
private lemma poisson_2d_harmonic {β : ℕ} (hβ : β = 0 ∨ β = 1) {t : ℂ} (ht : 0 < t.re)
    (α₁ α₂ : ℝ) :
    (∑' v : ℤ × ℤ, iotaC β ((v.1 : ℂ) + α₁) ((v.2 : ℂ) + α₂) *
        Complex.exp (-π * t * qFormC β ((v.1 : ℂ) + α₁) ((v.2 : ℂ) + α₂))) =
      -(4 / ((discBeta β : ℂ) * t ^ 2)) *
      ∑' w : ℤ × ℤ, iotaC β (w.1 : ℂ) (w.2 : ℂ) *
        Complex.exp (2 * π * I * ((α₁ : ℂ) * (w.2 : ℂ) - (α₂ : ℂ) * (w.1 : ℂ))) *
        Complex.exp (-(4 * π / ((discBeta β : ℂ) * t)) * qFormC β (w.1 : ℂ) (w.2 : ℂ)) := by
  rw [poisson_2d_step_lhs hβ ht α₁ α₂]
  have hstep4 : (∑' r : ℤ, ∑' n : ℤ,
        ((-I / (t * t ^ (1 / 2 : ℂ))) * (r : ℂ) +
          (1 / t ^ (1 / 2 : ℂ)) * (I * ((Real.sqrt (discBeta β) : ℂ) / 2) * ((n : ℂ) + α₂))) *
        Complex.exp (-π / t * (r : ℂ) ^ 2 + 2 * π * I * (α₁ : ℂ) * (r : ℂ)) *
        Complex.exp (-π * scaleS β t * ((n : ℂ) + α₂) ^ 2 + 2 * π * I * (((β : ℂ) / 2) * (r : ℂ)) * ((n : ℂ) + α₂))) =
      ∑' r : ℤ, ∑' q : ℤ,
        (4 / ((discBeta β : ℂ) * t ^ 2)) * iotaC β (q : ℂ) (-(r : ℂ)) *
        Complex.exp (2 * π * I * ((α₁ : ℂ) * (r : ℂ) + (α₂ : ℂ) * (q : ℂ))) *
        Complex.exp (-(4 * π / ((discBeta β : ℂ) * t)) * qFormC β (q : ℂ) (-(r : ℂ))) :=
    tsum_congr (poisson_2d_inner_n hβ ht α₁ α₂)
  rw [hstep4]
  -- Step 5: Re-index `(r, q) ↦ (-q, r)` on `ℤ × ℤ`
  have hR_summ := poisson_2d_rhs_summable hβ ht α₁ α₂
  let e_rot : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p => (-p.2, p.1)
      invFun := fun w => (w.2, -w.1)
      left_inv := fun ⟨r, q⟩ => by simp
      right_inv := fun ⟨p, q⟩ => by simp }
  have hR_rot_eq : ∀ r q : ℤ,
      (-(4 / ((discBeta β : ℂ) * t ^ 2))) *
        (iotaC β ((-(q : ℤ) : ℤ) : ℂ) (r : ℂ) *
          Complex.exp (2 * π * I * ((α₁ : ℂ) * (r : ℂ) - (α₂ : ℂ) * ((-(q : ℤ) : ℤ) : ℂ))) *
          Complex.exp (-(4 * π / ((discBeta β : ℂ) * t)) * qFormC β ((-(q : ℤ) : ℤ) : ℂ) (r : ℂ))) =
      (4 / ((discBeta β : ℂ) * t ^ 2)) * iotaC β (q : ℂ) (-(r : ℂ)) *
        Complex.exp (2 * π * I * ((α₁ : ℂ) * (r : ℂ) + (α₂ : ℂ) * (q : ℂ))) *
        Complex.exp (-(4 * π / ((discBeta β : ℂ) * t)) * qFormC β (q : ℂ) (-(r : ℂ))) := by
    intro r q
    have hi : iotaC β ((-(q : ℤ) : ℤ) : ℂ) (r : ℂ) = -iotaC β (q : ℂ) (-(r : ℂ)) := by
      simp only [iotaC, Int.cast_neg]; ring
    have hq : qFormC β ((-(q : ℤ) : ℤ) : ℂ) (r : ℂ) = qFormC β (q : ℂ) (-(r : ℂ)) := by
      simp only [qFormC, Int.cast_neg]; ring
    have hexp : 2 * π * I * ((α₁ : ℂ) * (r : ℂ) - (α₂ : ℂ) * ((-(q : ℤ) : ℤ) : ℂ)) =
        2 * π * I * ((α₁ : ℂ) * (r : ℂ) + (α₂ : ℂ) * (q : ℂ)) := by push_cast; ring
    rw [hi, hq, hexp]; ring
  have hR_rot : Summable (fun p : ℤ × ℤ =>
      (4 / ((discBeta β : ℂ) * t ^ 2)) * iotaC β (p.2 : ℂ) (-(p.1 : ℂ)) *
        Complex.exp (2 * π * I * ((α₁ : ℂ) * (p.1 : ℂ) + (α₂ : ℂ) * (p.2 : ℂ))) *
        Complex.exp (-(4 * π / ((discBeta β : ℂ) * t)) * qFormC β (p.2 : ℂ) (-(p.1 : ℂ)))) := by
    have h1 := (hR_summ.comp_injective e_rot.injective).mul_left (-(4 / ((discBeta β : ℂ) * t ^ 2)))
    exact h1.congr fun ⟨r, q⟩ => hR_rot_eq r q
  rw [← hR_rot.tsum_prod' (fun r => hR_rot.prod_factor r), ← tsum_mul_left]
  rw [← e_rot.tsum_eq (fun w : ℤ × ℤ => -(4 / ((discBeta β : ℂ) * t ^ 2)) *
      (iotaC β (w.1 : ℂ) (w.2 : ℂ) *
        Complex.exp (2 * π * I * ((α₁ : ℂ) * (w.2 : ℂ) - (α₂ : ℂ) * (w.1 : ℂ))) *
        Complex.exp (-(4 * π / ((discBeta β : ℂ) * t)) * qFormC β (w.1 : ℂ) (w.2 : ℂ))))]
  exact tsum_congr fun ⟨r, q⟩ => (hR_rot_eq r q).symm

/-- Data of a periodic lattice character `χ` on `ℤ × ℤ` with central character `χ_β`. -/
private structure HeckeCharData (β : ℕ) where
  hβ : β = 0 ∨ β = 1
  M : ℕ
  hM : 0 < M
  χ : ℤ × ℤ → ℂ
  periodic : ∀ x y k₁ k₂ : ℤ, χ (x + (M : ℤ) * k₁, y + (M : ℤ) * k₂) = χ (x, y)
  central : ∀ d : ℤ, Int.gcd d (discBeta β * M : ℕ) = 1 →
    ∀ x y : ℤ, χ (d * x, d * y) = chiBeta β d * χ (x, y)

private lemma HeckeCharData.periodic_iff {β : ℕ} (hc : HeckeCharData β) {x₁ y₁ x₂ y₂ : ℤ}
    (hx : (hc.M : ℤ) ∣ x₁ - x₂) (hy : (hc.M : ℤ) ∣ y₁ - y₂) :
    hc.χ (x₁, y₁) = hc.χ (x₂, y₂) := by
  obtain ⟨k₁, hk1⟩ := hx
  obtain ⟨k₂, hk2⟩ := hy
  have h1 : x₁ = x₂ + (hc.M : ℤ) * k₁ := by linarith
  have h2 : y₁ = y₂ + (hc.M : ℤ) * k₂ := by linarith
  rw [h1, h2, hc.periodic]

private lemma HeckeCharData.bounded {β : ℕ} (hc : HeckeCharData β) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v : ℤ × ℤ, ‖hc.χ v‖ ≤ B := by
  let S : Finset (ℕ × ℕ) := Finset.range hc.M ×ˢ Finset.range hc.M
  let B : ℝ := ∑ p ∈ S, ‖hc.χ (p.1, p.2)‖
  refine ⟨B, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun ⟨x, y⟩ => ?_⟩
  let rx : ℕ := (x % (hc.M : ℤ)).toNat
  let ry : ℕ := (y % (hc.M : ℤ)).toNat
  have hMpos : (0 : ℤ) < hc.M := Nat.cast_pos.mpr hc.hM
  have hrx : (rx : ℤ) = x % (hc.M : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg x hMpos.ne')
  have hry : (ry : ℤ) = y % (hc.M : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg y hMpos.ne')
  have hrx_lt : rx < hc.M := by
    have := Int.emod_lt_of_pos x hMpos; omega
  have hry_lt : ry < hc.M := by
    have := Int.emod_lt_of_pos y hMpos; omega
  have heq : hc.χ (x, y) = hc.χ (rx, ry) := by
    refine hc.periodic_iff ?_ ?_
    · exact ⟨x / hc.M, by rw [hrx]; linarith [Int.emod_add_mul_ediv x hc.M]⟩
    · exact ⟨y / hc.M, by rw [hry]; linarith [Int.emod_add_mul_ediv y hc.M]⟩
  rw [heq]
  exact Finset.single_le_sum (f := fun p : ℕ × ℕ => ‖hc.χ (p.1, p.2)‖) (a := (rx, ry))
    (fun _ _ => norm_nonneg _)
    (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hrx_lt, Finset.mem_range.mpr hry_lt⟩)

/-- Finite shell `{ (x, y) ∈ ℤ² | Q_β(x, y) = n }`. -/
private noncomputable def latticeShell (β n : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ))) ×ˢ (Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ)))).filter
    (fun v => qForm β v.1 v.2 = (n : ℤ))

private lemma mem_latticeShell_iff {β : ℕ} (hβ : β = 0 ∨ β = 1) (n : ℕ) (v : ℤ × ℤ) :
    v ∈ latticeShell β n ↔ qForm β v.1 v.2 = (n : ℤ) := by
  simp only [latticeShell, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  refine ⟨fun h => h.2, fun hq => ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, hq⟩⟩
  all_goals
    have hlb := qForm_lower_bound hβ v.1 v.2
    rw [hq] at hlb
    have hn0 : (0 : ℤ) ≤ n := Nat.cast_nonneg n
    nlinarith [sq_nonneg v.1, sq_nonneg v.2]

/-- The `n`-th Fourier coefficient of the unnormalized Hecke theta series. -/
private noncomputable def thetaCoeff {β : ℕ} (hc : HeckeCharData β) (n : ℕ) : ℂ :=
  ∑ v ∈ latticeShell β n, hc.χ v * iotaC β (v.1 : ℂ) (v.2 : ℂ)

private lemma thetaCoeff_zero {β : ℕ} (hc : HeckeCharData β) : thetaCoeff hc 0 = 0 := by
  rw [thetaCoeff]
  refine Finset.sum_eq_zero fun v hv => ?_
  have h0 : qForm β v.1 v.2 = 0 := by simpa using (mem_latticeShell_iff hc.hβ 0 v).mp hv
  obtain ⟨hv1, hv2⟩ := (qForm_eq_zero_iff hc.hβ v.1 v.2).mp h0
  rw [hv1, hv2]; simp [iotaC_zero]

end HeckeTheta

/- ==========================================================================
   Section 3: Unified Arithmetic of `ℤ[i]` (`β = 0`) and `ℤ[ζ_6]` (`β = 1`),
              Multiplicativity, and Prime-Power Recurrence of Hecke Coefficients
   ========================================================================== -/

section RingArithmetic

/-- Unified representation of the maximal CM orders `ℤ[i]` (`β = 0`) and `ℤ[ζ_6]` (`β = 1`),
with basis `{1, θ_β}` where `θ_β² = β θ_β - 1`. -/
private structure QuadRing (β : ℕ) where
  re : ℤ
  im : ℤ
deriving DecidableEq

namespace QuadRing

private lemma ext {β : ℕ} {z w : QuadRing β} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z; cases w; simp only [QuadRing.mk.injEq]; exact ⟨hre, him⟩

variable {β : ℕ}

private def zero : QuadRing β := ⟨0, 0⟩
private def one : QuadRing β := ⟨1, 0⟩
private def add (z w : QuadRing β) : QuadRing β := ⟨z.re + w.re, z.im + w.im⟩
private def neg (z : QuadRing β) : QuadRing β := ⟨-z.re, -z.im⟩
private def sub (z w : QuadRing β) : QuadRing β := ⟨z.re - w.re, z.im - w.im⟩
private def mul (z w : QuadRing β) : QuadRing β :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re + (β : ℤ) * z.im * w.im⟩
private def conj (z : QuadRing β) : QuadRing β := ⟨z.re + (β : ℤ) * z.im, -z.im⟩
private def normZ (z : QuadRing β) : ℤ := qForm β z.re z.im
private def norm (z : QuadRing β) : ℕ := (qForm β z.re z.im).toNat

private instance : Zero (QuadRing β) := ⟨zero⟩
private instance : One (QuadRing β) := ⟨one⟩
private instance : Add (QuadRing β) := ⟨add⟩
private instance : Neg (QuadRing β) := ⟨neg⟩
private instance : Sub (QuadRing β) := ⟨sub⟩
private instance : Mul (QuadRing β) := ⟨mul⟩

@[simp] private lemma zero_re : (0 : QuadRing β).re = 0 := rfl
@[simp] private lemma zero_im : (0 : QuadRing β).im = 0 := rfl
@[simp] private lemma one_re : (1 : QuadRing β).re = 1 := rfl
@[simp] private lemma one_im : (1 : QuadRing β).im = 0 := rfl
@[simp] private lemma add_re (z w : QuadRing β) : (z + w).re = z.re + w.re := rfl
@[simp] private lemma add_im (z w : QuadRing β) : (z + w).im = z.im + w.im := rfl
@[simp] private lemma neg_re (z : QuadRing β) : (-z).re = -z.re := rfl
@[simp] private lemma neg_im (z : QuadRing β) : (-z).im = -z.im := rfl
@[simp] private lemma sub_re (z w : QuadRing β) : (z - w).re = z.re - w.re := rfl
@[simp] private lemma sub_im (z w : QuadRing β) : (z - w).im = z.im - w.im := rfl
@[simp] private lemma mul_re (z w : QuadRing β) : (z * w).re = z.re * w.re - z.im * w.im := rfl
@[simp] private lemma mul_im (z w : QuadRing β) :
    (z * w).im = z.re * w.im + z.im * w.re + (β : ℤ) * z.im * w.im := rfl

private instance : CommRing (QuadRing β) where
  add_assoc a b c := by apply QuadRing.ext <;> simp [add_assoc]
  zero_add a := by apply QuadRing.ext <;> simp
  add_zero a := by apply QuadRing.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply QuadRing.ext <;> simp
  add_comm a b := by apply QuadRing.ext <;> simp [add_comm]
  sub_eq_add_neg a b := by apply QuadRing.ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by apply QuadRing.ext <;> simp <;> ring
  one_mul a := by apply QuadRing.ext <;> simp
  mul_one a := by apply QuadRing.ext <;> simp
  left_distrib a b c := by apply QuadRing.ext <;> simp <;> ring
  right_distrib a b c := by apply QuadRing.ext <;> simp <;> ring
  zero_mul a := by apply QuadRing.ext <;> simp
  mul_zero a := by apply QuadRing.ext <;> simp
  mul_comm a b := by apply QuadRing.ext <;> simp <;> ring

@[simp] private lemma intCast_re (n : ℤ) : ((n : QuadRing β)).re = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [Int.cast_add, Int.cast_one, add_re, one_re, ih]
  | pred k ih => simp only [Int.cast_sub, Int.cast_one, sub_re, one_re, ih]

@[simp] private lemma intCast_im (n : ℤ) : ((n : QuadRing β)).im = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [Int.cast_add, Int.cast_one, add_im, one_im, ih, add_zero]
  | pred k ih => simp only [Int.cast_sub, Int.cast_one, sub_im, one_im, ih, sub_zero]

@[simp] private lemma natCast_re (n : ℕ) : ((n : QuadRing β)).re = (n : ℤ) := by
  simpa using intCast_re (β := β) (n : ℤ)

@[simp] private lemma natCast_im (n : ℕ) : ((n : QuadRing β)).im = 0 := by
  simpa using intCast_im (β := β) (n : ℤ)

private lemma mul_conj (z : QuadRing β) : z * z.conj = ((z.normZ : ℤ) : QuadRing β) := by
  apply QuadRing.ext <;> simp only [mul_re, mul_im, conj, normZ, qForm, intCast_re, intCast_im] <;> ring

private lemma conj_mul (z w : QuadRing β) : (z * w).conj = z.conj * w.conj := by
  apply QuadRing.ext <;> simp only [mul_re, mul_im, conj] <;> ring

private lemma conj_conj (z : QuadRing β) : z.conj.conj = z := by
  apply QuadRing.ext <;> simp [conj]

private lemma normZ_mul (z w : QuadRing β) : (z * w).normZ = z.normZ * w.normZ := by
  simp only [normZ, qForm, mul_re, mul_im]; ring

private lemma normZ_conj (z : QuadRing β) : z.conj.normZ = z.normZ := by
  simp only [normZ, conj, qForm]; ring

private lemma norm_cast_int {hβ : β = 0 ∨ β = 1} (z : QuadRing β) :
    (z.norm : ℤ) = z.normZ :=
  Int.toNat_of_nonneg (qForm_nonneg hβ z.re z.im)

private lemma norm_mul {hβ : β = 0 ∨ β = 1} (z w : QuadRing β) :
    (z * w).norm = z.norm * w.norm := by
  have h : ((z * w).norm : ℤ) = ((z.norm * w.norm : ℕ) : ℤ) := by
    rw [norm_cast_int (hβ := hβ), normZ_mul, Nat.cast_mul,
      norm_cast_int (hβ := hβ), norm_cast_int (hβ := hβ)]
  exact Int.ofNat.inj h

private lemma norm_one : (1 : QuadRing β).norm = 1 := by
  simp [norm, qForm]

private lemma norm_zero : (0 : QuadRing β).norm = 0 := by
  simp [norm, qForm]

private lemma norm_conj (z : QuadRing β) : z.conj.norm = z.norm := by
  simp only [norm, show qForm β z.conj.re z.conj.im = qForm β z.re z.im from normZ_conj z]

private lemma norm_intCast {hβ : β = 0 ∨ β = 1} (n : ℤ) : ((n : QuadRing β)).norm = n.natAbs ^ 2 := by
  have h : (((n : QuadRing β)).norm : ℤ) = ((n.natAbs ^ 2 : ℕ) : ℤ) := by
    rw [norm_cast_int (hβ := hβ), normZ, qForm, intCast_re, intCast_im]
    simp
  exact Int.ofNat.inj h

private lemma norm_eq_zero_iff {hβ : β = 0 ∨ β = 1} (z : QuadRing β) :
    z.norm = 0 ↔ z = 0 := by
  constructor
  · intro h0
    have hz : z.normZ = 0 := by rw [← norm_cast_int (hβ := hβ), h0]; rfl
    obtain ⟨h1, h2⟩ := (qForm_eq_zero_iff hβ z.re z.im).mp hz
    exact QuadRing.ext h1 h2
  · rintro rfl; exact norm_zero

private lemma norm_pos_iff {hβ : β = 0 ∨ β = 1} (z : QuadRing β) :
    0 < z.norm ↔ z ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, norm_eq_zero_iff (hβ := hβ)]

private lemma isUnit_iff_norm_eq_one {hβ : β = 0 ∨ β = 1} (z : QuadRing β) :
    IsUnit z ↔ z.norm = 1 := by
  constructor
  · rintro ⟨⟨u, v, huv, _⟩, rfl⟩
    have h1 := congrArg (norm (β := β)) huv
    rw [norm_mul (hβ := hβ), norm_one] at h1
    exact Nat.eq_one_of_mul_eq_one_right h1
  · intro h1
    have hzc : z * z.conj = 1 := by
      rw [mul_conj, ← norm_cast_int (hβ := hβ), h1]; rfl
    exact isUnit_iff_exists_inv.mpr ⟨z.conj, hzc⟩

/-- Ring homomorphism `iotaC β : QuadRing β →+* ℂ`. -/
private noncomputable def toComplex {hβ : β = 0 ∨ β = 1} : QuadRing β →+* ℂ where
  toFun z := iotaC β (z.re : ℂ) (z.im : ℂ)
  map_one' := by simp [iotaC]
  map_mul' z w := by
    have hsq : ((Real.sqrt (discBeta β) : ℂ)) ^ 2 = (discBeta β : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
    have hD : (discBeta β : ℂ) = 4 - (β : ℂ) ^ 2 := by exact_mod_cast discBeta_cast_int hβ
    simp only [iotaC, mul_re, mul_im, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    linear_combination ((z.im : ℂ) * (w.im : ℂ) / 4) * hsq +
      ((z.im : ℂ) * (w.im : ℂ) / 4) * hD -
      ((z.im : ℂ) * (w.im : ℂ) * (Real.sqrt (discBeta β) : ℂ) ^ 2 / 4) * Complex.I_sq
  map_zero' := by simp [iotaC]
  map_add' z w := by simp only [iotaC, add_re, add_im, Int.cast_add]; ring

private lemma toComplex_conj {hβ : β = 0 ∨ β = 1} (z : QuadRing β) :
    toComplex (hβ := hβ) z.conj = starRingEnd ℂ (toComplex (hβ := hβ) z) := by
  simp only [toComplex, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, iotaC, conj,
    Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_natCast, map_add, map_mul, map_div₀,
    Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_intCast, map_natCast]
  ring

private lemma toComplex_add_conj {hβ : β = 0 ∨ β = 1} (z : QuadRing β) :
    toComplex (hβ := hβ) z + toComplex (hβ := hβ) z.conj = (2 * z.re + (β : ℤ) * z.im : ℤ) := by
  simp only [toComplex, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, iotaC, conj,
    Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_natCast, Int.cast_ofNat]
  ring

/-- Rounded integer quotient `roundDiv u d` satisfying `|2 * (u - roundDiv u d * d)| ≤ d` for `d > 0`. -/
private def roundDiv (u d : ℤ) : ℤ := (2 * u + d) / (2 * d)

private lemma two_mul_sub_roundDiv_le (u : ℤ) {d : ℤ} (hd : 0 < d) :
    |2 * (u - roundDiv u d * d)| ≤ d := by
  have h2d : 0 < 2 * d := by linarith
  set q := (2 * u + d) / (2 * d)
  set r := (2 * u + d) % (2 * d)
  have hdiv : r + (2 * d) * q = 2 * u + d := Int.emod_add_mul_ediv (2 * u + d) (2 * d)
  have hr0 : 0 ≤ r := Int.emod_nonneg (2 * u + d) h2d.ne'
  have hr1 : r < 2 * d := Int.emod_lt_of_pos (2 * u + d) h2d
  have heq : 2 * (u - q * d) = r - d := by linarith
  rw [roundDiv, heq, abs_le]
  constructor <;> linarith

/-- Euclidean division in `QuadRing β` (`β ∈ {0, 1}`): for `b ≠ 0`, `∃ q, norm (a - q * b) < norm b`. -/
private lemma exists_euclidean_div {hβ : β = 0 ∨ β = 1} (a b : QuadRing β) (hb : b ≠ 0) :
    ∃ q : QuadRing β, (a - q * b).norm < b.norm := by
  have hnb_pos : 0 < b.norm := (norm_pos_iff (hβ := hβ) b).mpr hb
  have hd_pos : (0 : ℤ) < (b.norm : ℤ) := Nat.cast_pos.mpr hnb_pos
  let ab := a * b.conj
  let q : QuadRing β := ⟨roundDiv ab.re b.norm, roundDiv ab.im b.norm⟩
  refine ⟨q, ?_⟩
  have hmul_norm : (a - q * b).norm * b.norm = (ab - q * ((b.norm : ℤ) : QuadRing β)).norm := by
    have hbc : b * b.conj = ((b.norm : ℤ) : QuadRing β) := by
      rw [mul_conj, ← norm_cast_int (hβ := hβ)]
    calc (a - q * b).norm * b.norm = (a - q * b).norm * b.conj.norm := by rw [norm_conj]
      _ = ((a - q * b) * b.conj).norm := (norm_mul (hβ := hβ) _ _).symm
      _ = (ab - q * ((b.norm : ℤ) : QuadRing β)).norm := by
        congr 1
        calc (a - q * b) * b.conj = a * b.conj - q * (b * b.conj) := by ring
          _ = ab - q * ((b.norm : ℤ) : QuadRing β) := by rw [hbc]
  have hle : 4 * (ab - q * ((b.norm : ℤ) : QuadRing β)).normZ ≤ 3 * (b.norm : ℤ) ^ 2 := by
    set x := ab.re - q.re * (b.norm : ℤ)
    set y := ab.im - q.im * (b.norm : ℤ)
    have hre : (ab - q * ((b.norm : ℤ) : QuadRing β)).re = x := by simp [x]
    have him : (ab - q * ((b.norm : ℤ) : QuadRing β)).im = y := by simp [y]
    have hx : |2 * x| ≤ (b.norm : ℤ) := two_mul_sub_roundDiv_le ab.re hd_pos
    have hy : |2 * y| ≤ (b.norm : ℤ) := two_mul_sub_roundDiv_le ab.im hd_pos
    have hx2 : 4 * x ^ 2 ≤ (b.norm : ℤ) ^ 2 := by
      have := mul_self_le_mul_self (abs_nonneg _) hx
      rw [← sq, sq_abs] at this; linarith
    have hy2 : 4 * y ^ 2 ≤ (b.norm : ℤ) ^ 2 := by
      have := mul_self_le_mul_self (abs_nonneg _) hy
      rw [← sq, sq_abs] at this; linarith
    have hxy : 4 * (x * y) ≤ (b.norm : ℤ) ^ 2 := by
      have h1 : (2 * x) * (2 * y) ≤ |2 * x| * |2 * y| := by
        rw [← abs_mul]; exact le_abs_self _
      have h2 : |2 * x| * |2 * y| ≤ (b.norm : ℤ) * (b.norm : ℤ) :=
        mul_le_mul hx hy (abs_nonneg _) hd_pos.le
      linarith
    rw [normZ, hre, him, qForm]
    rcases hβ with rfl | rfl <;> simp only [Nat.cast_zero, Nat.cast_one] <;> nlinarith
  have hltZ : ((a - q * b).norm : ℤ) * (b.norm : ℤ) < (b.norm : ℤ) * (b.norm : ℤ) := by
    have h1 : ((a - q * b).norm : ℤ) * (b.norm : ℤ) = (ab - q * ((b.norm : ℤ) : QuadRing β)).normZ := by
      rw [← norm_cast_int (hβ := hβ), ← hmul_norm, Nat.cast_mul]
    nlinarith
  have hlt : ((a - q * b).norm : ℤ) < (b.norm : ℤ) := lt_of_mul_lt_mul_right hltZ hd_pos.le
  exact_mod_cast hlt

/-- Exact enumeration of units in `QuadRing β` (`4` for `β = 0`, `6` for `β = 1`). -/
private def unitFinset (β : ℕ) : Finset (QuadRing β) :=
  if β = 0 then {⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩}
  else {⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, -1⟩, ⟨-1, 1⟩}

private def unitCount (β : ℕ) : ℕ := if β = 0 then 4 else 6

private lemma card_unitFinset {hβ : β = 0 ∨ β = 1} : (unitFinset β).card = unitCount β := by
  rcases hβ with rfl | rfl <;> decide

private lemma mem_unitFinset_iff {hβ : β = 0 ∨ β = 1} (u : QuadRing β) :
    u ∈ unitFinset β ↔ u.norm = 1 := by
  rcases hβ with rfl | rfl
  · simp only [unitFinset, ite_true, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl) <;> decide
    · intro h1
      have hZ : u.re ^ 2 + u.im ^ 2 = 1 := by
        have := norm_cast_int (hβ := Or.inl rfl) u
        rw [h1] at this; simpa [normZ, qForm] using this.symm
      have hre : -1 ≤ u.re ∧ u.re ≤ 1 := by constructor <;> nlinarith [sq_nonneg u.im]
      have him : -1 ≤ u.im ∧ u.im ≤ 1 := by constructor <;> nlinarith [sq_nonneg u.re]
      rcases u with ⟨x, y⟩; dsimp only at hZ hre him
      obtain ⟨hx1, hx2⟩ := hre; obtain ⟨hy1, hy2⟩ := him
      interval_cases x <;> interval_cases y <;> simp_all
  · simp only [unitFinset, one_ne_zero, ite_false, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide
    · intro h1
      have hZ : u.re ^ 2 + u.re * u.im + u.im ^ 2 = 1 := by
        have := norm_cast_int (hβ := Or.inr rfl) u
        rw [h1] at this; simpa [normZ, qForm] using this.symm
      have hlb : u.re ^ 2 + u.im ^ 2 ≤ 2 := by nlinarith [sq_nonneg (u.re + u.im)]
      have hre : -1 ≤ u.re ∧ u.re ≤ 1 := by constructor <;> nlinarith [sq_nonneg u.im]
      have him : -1 ≤ u.im ∧ u.im ≤ 1 := by constructor <;> nlinarith [sq_nonneg u.re]
      rcases u with ⟨x, y⟩; dsimp only at hZ hlb hre him
      obtain ⟨hx1, hx2⟩ := hre; obtain ⟨hy1, hy2⟩ := him
      interval_cases x <;> interval_cases y <;> simp_all

/-- Integral domain, Bézout / PID / UFD structure on `QuadRing β` (`β ∈ {0, 1}`). -/
private lemma mul_eq_zero_iff {hβ : β = 0 ∨ β = 1} (a b : QuadRing β) :
    a * b = 0 ↔ a = 0 ∨ b = 0 := by
  rw [← norm_eq_zero_iff (hβ := hβ), norm_mul (hβ := hβ), mul_eq_zero,
    norm_eq_zero_iff (hβ := hβ), norm_eq_zero_iff (hβ := hβ)]

/-- Bézout identity in `QuadRing β`: any two elements `a, b` have a greatest common divisor `d = s * a + t * b`. -/
private lemma exists_bezout {hβ : β = 0 ∨ β = 1} (a b : QuadRing β) :
    ∃ d s t : QuadRing β, d ∣ a ∧ d ∣ b ∧ d = s * a + t * b := by
  -- Strong induction on `b.norm`
  suffices ∀ n : ℕ, ∀ a b : QuadRing β, b.norm = n →
      ∃ d s t : QuadRing β, d ∣ a ∧ d ∣ b ∧ d = s * a + t * b from this b.norm a b rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b hbn
    by_cases hb : b = 0
    · subst hb; exact ⟨a, 1, 0, dvd_rfl, dvd_zero a, by ring⟩
    · obtain ⟨q, hq⟩ := exists_euclidean_div (hβ := hβ) a b hb
      rw [hbn] at hq
      obtain ⟨d, s, t, hdb, hdr, hst⟩ := ih (a - q * b).norm hq b (a - q * b) rfl
      refine ⟨d, t, s - t * q, ?_, hdb, ?_⟩
      · have : a = (a - q * b) + q * b := by ring
        rw [this]; exact dvd_add hdr (dvd_mul_of_dvd_right hdb q)
      · rw [hst]; ring

/-- Euclid's lemma in `QuadRing β`: irreducible elements are prime! -/
private lemma prime_of_irreducible {hβ : β = 0 ∨ β = 1} {ϖ : QuadRing β}
    (hϖ : Irreducible ϖ) : Prime ϖ := by
  refine ⟨hϖ.ne_zero, hϖ.not_isUnit, fun a b hab => ?_⟩
  by_cases ha : ϖ ∣ a
  · exact Or.inl ha
  · right
    obtain ⟨d, s, t, hdϖ, hda, hst⟩ := exists_bezout (hβ := hβ) ϖ a
    obtain ⟨c, hc⟩ := hdϖ
    rcases hϖ.isUnit_or_isUnit hc with hdu | hcu
    · obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hdu
      have h1 : 1 = (u * s) * ϖ + (u * t) * a := by
        calc (1 : QuadRing β) = u * d := by rw [mul_comm, hu]
          _ = u * (s * ϖ + t * a) := by rw [hst]
          _ = _ := by ring
      have hb1 : b = (u * s * b) * ϖ + (u * t) * (a * b) := by
        calc b = 1 * b := (one_mul b).symm
          _ = ((u * s) * ϖ + (u * t) * a) * b := by rw [← h1]
          _ = _ := by ring
      rw [hb1]
      exact dvd_add (dvd_mul_left ϖ _) (dvd_mul_of_dvd_right hab _)
    · exfalso
      obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hcu
      have hϖd : ϖ ∣ d := ⟨v, by calc d = d * 1 := (mul_one d).symm
        _ = d * (c * v) := by rw [hv]
        _ = (d * c) * v := (mul_assoc _ _ _).symm
        _ = ϖ * v := by rw [← hc]⟩
      exact ha (dvd_trans hϖd hda)

/-- Every `z : QuadRing β` with `z.norm > 1` is divisible by a prime element `ϖ` with `1 < ϖ.norm` and `ϖ.norm ∣ z.norm`. -/
private lemma exists_prime_dvd {hβ : β = 0 ∨ β = 1} {z : QuadRing β} (hz : 1 < z.norm) :
    ∃ ϖ : QuadRing β, Prime ϖ ∧ ϖ ∣ z := by
  suffices ∀ n : ℕ, 1 < n → ∀ z : QuadRing β, z.norm = n → ∃ ϖ : QuadRing β, Prime ϖ ∧ ϖ ∣ z from
    this z.norm hz z rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn1 z hzn
    by_cases hirr : Irreducible z
    · exact ⟨z, prime_of_irreducible (hβ := hβ) hirr, dvd_rfl⟩
    · have hz_nu : ¬ IsUnit z := fun hu => by
        have := (isUnit_iff_norm_eq_one (hβ := hβ) z).mp hu; omega
      have hred : ∃ a b : QuadRing β, z = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
        by_contra hall
        push Not at hall
        refine hirr ⟨hz_nu, fun a b hab => ?_⟩
        by_cases ha : IsUnit a
        · exact Or.inl ha
        · exact Or.inr (hall a b hab ha)
      obtain ⟨a, b, rfl, ha, hb⟩ := hred
      have hmul : a.norm * b.norm = n := by rw [← norm_mul (hβ := hβ), hzn]
      have ha1 : 1 < a.norm := by
        have h0 : a.norm ≠ 0 := fun h0 => by rw [h0, zero_mul] at hmul; omega
        have h1 : a.norm ≠ 1 := fun h1 => ha ((isUnit_iff_norm_eq_one (hβ := hβ) a).mpr h1)
        omega
      have hb1 : 1 < b.norm := by
        have h0 : b.norm ≠ 0 := fun h0 => by rw [h0, mul_zero] at hmul; omega
        have h1 : b.norm ≠ 1 := fun h1 => hb ((isUnit_iff_norm_eq_one (hβ := hβ) b).mpr h1)
        omega
      have ha_lt : a.norm < n := by nlinarith
      obtain ⟨ϖ, hϖ, hϖa⟩ := ih a.norm ha_lt ha1 a rfl
      exact ⟨ϖ, hϖ, dvd_mul_of_dvd_left hϖa b⟩

/-- Coprime splitting in `QuadRing β`: if `z.norm = m * n` with `m.Coprime n`, then
`z = a * b` for some `a, b` with `a.norm = m` and `b.norm = n`, unique up to a unit `u` (`(a*u, b*u⁻¹)`). -/
private lemma exists_coprime_factor {hβ : β = 0 ∨ β = 1} {m n : ℕ} (hcop : m.Coprime n)
    {z : QuadRing β} (hz : z.norm = m * n) :
    ∃ a b : QuadRing β, z = a * b ∧ a.norm = m ∧ b.norm = n := by
  suffices ∀ k : ℕ, ∀ m n : ℕ, m * n = k → m.Coprime n → ∀ z : QuadRing β, z.norm = m * n →
      ∃ a b : QuadRing β, z = a * b ∧ a.norm = m ∧ b.norm = n from this (m * n) m n rfl hcop z hz
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro m n hmn hcop z hz
    by_cases hk0 : k = 0
    · rw [hk0] at hmn
      rw [hmn] at hz
      rcases mul_eq_zero.mp hmn with rfl | rfl
      · have hn1 : n = 1 := by simpa using hcop
        subst hn1
        exact ⟨0, 1, by rw [((norm_eq_zero_iff (hβ := hβ) z).mp hz), zero_mul], norm_zero, norm_one⟩
      · have hm1 : m = 1 := by simpa using hcop
        subst hm1
        exact ⟨1, 0, by rw [((norm_eq_zero_iff (hβ := hβ) z).mp hz), mul_zero], norm_one, norm_zero⟩
    · by_cases hk1 : k = 1
      · rw [hk1] at hmn
        have hm1 : m = 1 := Nat.eq_one_of_mul_eq_one_right hmn
        have hn1 : n = 1 := Nat.eq_one_of_mul_eq_one_left hmn
        subst hm1; subst hn1
        exact ⟨z, 1, (mul_one z).symm, by simpa using hz, norm_one⟩
      · have hz1 : 1 < z.norm := by omega
        obtain ⟨ϖ, hϖ, hϖz⟩ := exists_prime_dvd (hβ := hβ) hz1
        obtain ⟨z', rfl⟩ := hϖz
        have hϖ_norm_gt1 : 1 < ϖ.norm := by
          have h0 : ϖ.norm ≠ 0 := (norm_pos_iff (hβ := hβ) ϖ).mpr hϖ.ne_zero |>.ne'
          have h1 : ϖ.norm ≠ 1 := fun h1 => hϖ.not_isUnit ((isUnit_iff_norm_eq_one (hβ := hβ) ϖ).mpr h1)
          omega
        let p := ϖ.norm.minFac
        have hp : p.Prime := Nat.minFac_prime (by omega)
        have hp_dvd_ϖnorm : p ∣ ϖ.norm := Nat.minFac_dvd ϖ.norm
        have hp_dvd_mn : p ∣ m * n := dvd_trans hp_dvd_ϖnorm ⟨z'.norm, by rw [← norm_mul (hβ := hβ), hz]⟩
        have hϖ_dvd_p : ϖ ∣ (p : QuadRing β) := by
          by_contra hnd
          have hϖ_dvd_norm : ϖ ∣ ((ϖ.norm : ℕ) : QuadRing β) := by
            refine ⟨ϖ.conj, ?_⟩
            rw [mul_conj, ← norm_cast_int (hβ := hβ)]; rfl
          have hex_r : ∀ N : ℕ, 0 < N → ϖ ∣ ((N : ℕ) : QuadRing β) →
              ∃ r : ℕ, r.Prime ∧ r ∣ N ∧ ϖ ∣ ((r : ℕ) : QuadRing β) := by
            intro N
            induction N using Nat.strong_induction_on with
            | h N ihN =>
              intro hNpos hϖN
              by_cases hN1 : N = 1
              · subst hN1; exfalso; exact hϖ.not_isUnit (isUnit_of_dvd_one (by simpa using hϖN))
              · let r := N.minFac
                have hr : r.Prime := Nat.minFac_prime hN1
                have hrd : r ∣ N := Nat.minFac_dvd N
                obtain ⟨M, hM⟩ := hrd
                have hMpos : 0 < M := by rcases eq_or_ne M 0 with rfl | hM0 <;> omega
                have hcast : ((N : ℕ) : QuadRing β) = ((r : ℕ) : QuadRing β) * ((M : ℕ) : QuadRing β) := by
                  rw [hM, Nat.cast_mul]
                rw [hcast] at hϖN
                rcases hϖ.dvd_or_dvd hϖN with h1 | h2
                · exact ⟨r, hr, Nat.minFac_dvd N, h1⟩
                · have hMlt : M < N := by nlinarith [hr.one_lt]
                  obtain ⟨r', hr', hr'M, hϖr'⟩ := ihN M hMlt hMpos h2
                  exact ⟨r', hr', dvd_trans hr'M ⟨r, by rw [hM, mul_comm]⟩, hϖr'⟩
          obtain ⟨r, hr, _, hϖr⟩ := hex_r ϖ.norm (by omega) hϖ_dvd_norm
          have hϖn_dvd_r2 : ϖ.norm ∣ r ^ 2 := by
            obtain ⟨c, hc⟩ := hϖr
            have := congrArg (norm (β := β)) hc
            rw [norm_mul (hβ := hβ), show ((r : ℕ) : QuadRing β).norm = r ^ 2 by
              simpa using norm_intCast (hβ := hβ) (r : ℤ)] at this
            exact ⟨c.norm, this⟩
          have hpr : p = r := by
            have hp_r2 : p ∣ r ^ 2 := dvd_trans hp_dvd_ϖnorm hϖn_dvd_r2
            exact ((hr.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow hp_r2)).symm
          exact hnd (hpr ▸ hϖr)
        have hϖn_dvd_p2 : ϖ.norm ∣ p ^ 2 := by
          obtain ⟨c, hc⟩ := hϖ_dvd_p
          have := congrArg (norm (β := β)) hc
          rw [norm_mul (hβ := hβ), show ((p : ℕ) : QuadRing β).norm = p ^ 2 by
            simpa using norm_intCast (hβ := hβ) (p : ℤ)] at this
          exact ⟨c.norm, this⟩
        have hϖn_eq : ϖ.norm = p ∨ ϖ.norm = p ^ 2 := by
          rw [Nat.dvd_prime_pow hp] at hϖn_dvd_p2
          obtain ⟨i, hi2, hi⟩ := hϖn_dvd_p2
          interval_cases i
          · simp at hi; omega
          · left; simpa using hi
          · right; exact hi
        have hϖn_dvd_mn : ϖ.norm ∣ m * n := ⟨z'.norm, by rw [← norm_mul (hβ := hβ), hz]⟩
        rcases hp.dvd_mul.mp hp_dvd_mn with hpm | hpn
        · have hcop_ϖn : ϖ.norm.Coprime n := by
            have hpn_nd : ¬ (p ∣ n) := fun hpn => hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpm hpn)
            rcases hϖn_eq with h | h <;> rw [h]
            · exact hp.coprime_iff_not_dvd.mpr hpn_nd
            · exact (hp.coprime_iff_not_dvd.mpr hpn_nd).pow_left 2
          have hϖm : ϖ.norm ∣ m := hcop_ϖn.dvd_of_dvd_mul_right hϖn_dvd_mn
          obtain ⟨m', rfl⟩ := hϖm
          have hm'_lt : m' * n < k := by
            have : m' * n * ϖ.norm = k := by rw [← hmn]; ring
            nlinarith
          have hz' : z'.norm = m' * n := by
            rw [norm_mul (hβ := hβ)] at hz
            exact Nat.eq_of_mul_eq_mul_left (show 0 < ϖ.norm by omega) (by linarith)
          obtain ⟨a', b, rfl, ha', hb'⟩ :=
            ih (m' * n) hm'_lt m' n rfl (Nat.Coprime.coprime_dvd_left (dvd_mul_left m' ϖ.norm) hcop) z' hz'
          refine ⟨ϖ * a', b, by ring, ?_, hb'⟩
          rw [norm_mul (hβ := hβ), ha']
        · have hcop_ϖm : ϖ.norm.Coprime m := by
            have hpm_nd : ¬ (p ∣ m) := fun hpm => hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpm hpn)
            rcases hϖn_eq with h | h <;> rw [h]
            · exact hp.coprime_iff_not_dvd.mpr hpm_nd
            · exact (hp.coprime_iff_not_dvd.mpr hpm_nd).pow_left 2
          have hϖn : ϖ.norm ∣ n := hcop_ϖm.dvd_of_dvd_mul_left hϖn_dvd_mn
          obtain ⟨n', rfl⟩ := hϖn
          have hn'_lt : m * n' < k := by
            have : m * n' * ϖ.norm = k := by rw [← hmn]; ring
            nlinarith
          have hz' : z'.norm = m * n' := by
            rw [norm_mul (hβ := hβ)] at hz
            exact Nat.eq_of_mul_eq_mul_left (show 0 < ϖ.norm by omega) (by linarith)
          obtain ⟨a, b', rfl, ha', hb'⟩ :=
            ih (m * n') hn'_lt m n' rfl (Nat.Coprime.coprime_dvd_right (dvd_mul_left n' ϖ.norm) hcop) z' hz'
          refine ⟨a, ϖ * b', by ring, ha', ?_⟩
          rw [norm_mul (hβ := hβ), hb']

/-- Uniqueness up to units of coprime factorizations in `QuadRing β`. -/
private lemma coprime_factor_unique {hβ : β = 0 ∨ β = 1} {m n : ℕ} (hcop : m.Coprime n)
    {a₁ b₁ a₂ b₂ : QuadRing β} (ha1 : a₁.norm = m) (hb1 : b₁.norm = n)
    (ha2 : a₂.norm = m) (hb2 : b₂.norm = n) (heq : a₁ * b₁ = a₂ * b₂) :
    ∃ u : QuadRing β, u.norm = 1 ∧ a₂ = a₁ * u ∧ b₂ = b₁ * u.conj := by
  have hm0 : m ≠ 0 ∨ n ≠ 0 := by
    by_contra h; push Not at h; rcases h with ⟨rfl, rfl⟩; simp at hcop
  -- If `m = 0`, then `n = 1` so `b₁, b₂` are units and `a₁ = a₂ = 0`!
  by_cases hm : m = 0
  · subst hm
    have hn1 : n = 1 := by simpa using hcop
    have ha10 : a₁ = 0 := (norm_eq_zero_iff (hβ := hβ) a₁).mp ha1
    have ha20 : a₂ = 0 := (norm_eq_zero_iff (hβ := hβ) a₂).mp ha2
    have hb1u : b₁.norm = 1 := hb1.trans hn1
    have hb2u : b₂.norm = 1 := hb2.trans hn1
    refine ⟨b₂.conj * b₁, ?_, by simp [ha10, ha20], ?_⟩
    · rw [norm_mul (hβ := hβ), norm_conj, hb1u, hb2u, mul_one]
    · rw [conj_mul, conj_conj, ← mul_assoc, mul_comm b₁ b₂, mul_assoc, mul_conj,
        ← norm_cast_int (hβ := hβ), hb1u]; simp
  · -- Prove `a₁ ∣ a₂` using `exists_bezout a₁ b₂` (`gcd(a₁, b₂)` is a unit since `m.Coprime n`!)
    obtain ⟨d, s, t, hda1, hdb2, hst⟩ := exists_bezout (hβ := hβ) a₁ b₂
    have hdn1 : d.norm = 1 := by
      have hd_m : d.norm ∣ m := by
        obtain ⟨c, hc⟩ := hda1; rw [← ha1, hc, norm_mul (hβ := hβ)]; exact dvd_mul_right _ _
      have hd_n : d.norm ∣ n := by
        obtain ⟨c, hc⟩ := hdb2; rw [← hb2, hc, norm_mul (hβ := hβ)]; exact dvd_mul_right _ _
      exact Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hd_m hd_n)
    have hdu : IsUnit d := (isUnit_iff_norm_eq_one (hβ := hβ) d).mpr hdn1
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hdu
    have ha1_dvd_a2 : a₁ ∣ a₂ := by
      have h1 : 1 = (v * s) * a₁ + (v * t) * b₂ := by
        calc (1 : QuadRing β) = v * d := by rw [mul_comm, hv]
          _ = v * (s * a₁ + t * b₂) := by rw [hst]
          _ = _ := by ring
      have ha2_eq : a₂ = (v * s * a₂) * a₁ + (v * t) * (a₁ * b₁) := by
        calc a₂ = 1 * a₂ := (one_mul a₂).symm
          _ = ((v * s) * a₁ + (v * t) * b₂) * a₂ := by rw [← h1]
          _ = (v * s * a₂) * a₁ + (v * t) * (a₂ * b₂) := by ring
          _ = _ := by rw [← heq]
      rw [ha2_eq]
      exact dvd_add (dvd_mul_left a₁ _) (dvd_mul_of_dvd_right (dvd_mul_right a₁ b₁) _)
    obtain ⟨u, rfl⟩ := ha1_dvd_a2
    have hu1 : u.norm = 1 := by
      rw [norm_mul (hβ := hβ), ha1] at ha2
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm) (by simpa using ha2)
    have hu_inv : u * u.conj = 1 := by
      rw [mul_conj, ← norm_cast_int (hβ := hβ), hu1]; rfl
    have hb2_eq : b₂ = b₁ * u.conj := by
      have hmul : a₁ * (u * b₂) = a₁ * b₁ := by
        calc a₁ * (u * b₂) = a₁ * u * b₂ := (mul_assoc _ _ _).symm
          _ = a₁ * b₁ := heq.symm
      have ha1_ne : a₁ ≠ 0 := (norm_pos_iff (hβ := hβ) a₁).mp (by omega)
      have hsub : a₁ * (u * b₂ - b₁) = 0 := by rw [mul_sub, hmul, sub_self]
      have hub : u * b₂ = b₁ := sub_eq_zero.mp (((mul_eq_zero_iff (hβ := hβ) _ _).mp hsub).resolve_left ha1_ne)
      calc b₂ = 1 * b₂ := (one_mul b₂).symm
        _ = (u.conj * u) * b₂ := by rw [mul_comm u.conj u, hu_inv]
        _ = u.conj * (u * b₂) := mul_assoc _ _ _
        _ = b₁ * u.conj := by rw [hub, mul_comm]
    exact ⟨u, hu1, rfl, hb2_eq⟩

/-- **Unified Multiplicative Character Bundle on `QuadRing β`:**
Packages a periodic, completely multiplicative, unit-compatible character `ψ` on `QuadRing β`,
immediately producing a normalized weight-2 `CuspForm` with exact multiplicative `q`-expansion! -/
private structure MultCharData (β : ℕ) where
  hβ : β = 0 ∨ β = 1
  M : ℕ
  hM : 0 < M
  ψ : QuadRing β → ℂ
  periodic : ∀ z : QuadRing β, ∀ k₁ k₂ : ℤ, ψ ⟨z.re + (M : ℤ) * k₁, z.im + (M : ℤ) * k₂⟩ = ψ z
  map_one : ψ 1 = 1
  map_mul : ∀ z w : QuadRing β, ψ (z * w) = ψ z * ψ w
  unit_compat : ∀ u : QuadRing β, u.norm = 1 → ψ u * toComplex (hβ := hβ) u = 1
  central_int : ∀ d : ℤ, Int.gcd d (discBeta β * M : ℕ) = 1 → ψ (d : QuadRing β) = chiBeta β d
  vanish_not_coprime : ∀ z : QuadRing β, ¬ Nat.Coprime z.norm M → ψ z = 0

private noncomputable def MultCharData.toHecke {β : ℕ} (mc : MultCharData β) : HeckeCharData β where
  hβ := mc.hβ
  M := mc.M
  hM := mc.hM
  χ := fun v => mc.ψ ⟨v.1, v.2⟩
  periodic := fun x y k₁ k₂ => mc.periodic ⟨x, y⟩ k₁ k₂
  central := fun d hcop x y => by
    have hmul : (⟨d * x, d * y⟩ : QuadRing β) = (d : QuadRing β) * ⟨x, y⟩ := by
      apply QuadRing.ext <;> simp
    rw [hmul, mc.map_mul, mc.central_int d hcop]

/-- Normalized Fourier coefficient `a_n = (1 / w_β) * thetaCoeff`. -/
private noncomputable def MultCharData.coeff {β : ℕ} (mc : MultCharData β) (n : ℕ) : ℂ :=
  ((unitCount β : ℂ)⁻¹) * thetaCoeff mc.toHecke n

/-- Completely multiplicative weight `Φ(z) = ψ(z) * toComplex z`. -/
private noncomputable def MultCharData.phi {β : ℕ} (mc : MultCharData β) (z : QuadRing β) : ℂ :=
  mc.ψ z * toComplex (hβ := mc.hβ) z

private lemma MultCharData.phi_one {β : ℕ} (mc : MultCharData β) : mc.phi 1 = 1 := by
  simp [MultCharData.phi, mc.map_one]

private lemma MultCharData.phi_mul {β : ℕ} (mc : MultCharData β) (z w : QuadRing β) :
    mc.phi (z * w) = mc.phi z * mc.phi w := by
  simp only [MultCharData.phi, mc.map_mul]
  rw [RingHom.map_mul]
  ring

private lemma MultCharData.phi_unit {β : ℕ} (mc : MultCharData β) {u : QuadRing β} (hu : u.norm = 1) :
    mc.phi u = 1 :=
  mc.unit_compat u hu

private lemma MultCharData.phi_unit_mul {β : ℕ} (mc : MultCharData β) {u : QuadRing β} (hu : u.norm = 1)
    (z : QuadRing β) : mc.phi (u * z) = mc.phi z := by
  rw [mc.phi_mul, mc.phi_unit hu, one_mul]

/-- Shell of `QuadRing β` of norm `n`. -/
private noncomputable def normShell (β n : ℕ) : Finset (QuadRing β) :=
  (latticeShell β n).image (fun v => ⟨v.1, v.2⟩)

private lemma mem_normShell_iff {hβ : β = 0 ∨ β = 1} (n : ℕ) (z : QuadRing β) :
    z ∈ normShell β n ↔ z.norm = n := by
  simp only [normShell, Finset.mem_image, mem_latticeShell_iff hβ]
  constructor
  · rintro ⟨⟨x, y⟩, hq, rfl⟩
    simp only [norm, hq]; exact Int.toNat_natCast n
  · intro hn
    refine ⟨(z.re, z.im), ?_, by rfl⟩
    change z.normZ = (n : ℤ)
    rw [← norm_cast_int (hβ := hβ), hn]

private lemma thetaCoeff_eq_sum_normShell {β : ℕ} (mc : MultCharData β) (n : ℕ) :
    thetaCoeff mc.toHecke n = ∑ z ∈ normShell β n, mc.phi z := by
  rw [thetaCoeff, normShell, Finset.sum_image]
  · refine Finset.sum_congr rfl fun v _ => rfl
  · intro a _ b _ h; exact Prod.ext (congrArg QuadRing.re h) (congrArg QuadRing.im h)

private lemma MultCharData.coeff_one {β : ℕ} (mc : MultCharData β) : mc.coeff 1 = 1 := by
  rw [MultCharData.coeff, thetaCoeff_eq_sum_normShell]
  have hshell : normShell β 1 = unitFinset β := by
    ext z; rw [mem_normShell_iff (hβ := mc.hβ), mem_unitFinset_iff (hβ := mc.hβ)]
  rw [hshell]
  have hsum : (∑ z ∈ unitFinset β, mc.phi z) = (unitCount β : ℂ) := by
    have h1 : ∀ z ∈ unitFinset β, mc.phi z = 1 := fun z hz =>
      mc.phi_unit ((mem_unitFinset_iff (hβ := mc.hβ) z).mp hz)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, card_unitFinset (hβ := mc.hβ), nsmul_eq_mul, mul_one]
  rw [hsum]
  have hw0 : (unitCount β : ℂ) ≠ 0 := by rcases mc.hβ with h | h <;> norm_num [unitCount, h]
  exact inv_mul_cancel₀ hw0

/-- **Multiplicativity of `mc.coeff`:** for coprime `m, n`, `mc.coeff (m * n) = mc.coeff m * mc.coeff n`! -/
private lemma MultCharData.coeff_mul_coprime {β : ℕ} (mc : MultCharData β) {m n : ℕ} (hcop : m.Coprime n) :
    mc.coeff (m * n) = mc.coeff m * mc.coeff n := by
  have hw0 : (unitCount β : ℂ) ≠ 0 := by rcases mc.hβ with h | h <;> norm_num [unitCount, h]
  rw [MultCharData.coeff, MultCharData.coeff, MultCharData.coeff,
    thetaCoeff_eq_sum_normShell, thetaCoeff_eq_sum_normShell, thetaCoeff_eq_sum_normShell]
  have hprod : (∑ a ∈ normShell β m, mc.phi a) * (∑ b ∈ normShell β n, mc.phi b) =
      (unitCount β : ℂ) * ∑ z ∈ normShell β (m * n), mc.phi z := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    have hmap : ∀ p ∈ normShell β m ×ˢ normShell β n, p.1 * p.2 ∈ normShell β (m * n) := by
      intro p hp
      simp only [Finset.mem_product, mem_normShell_iff (hβ := mc.hβ)] at hp ⊢
      rw [norm_mul (hβ := mc.hβ), hp.1, hp.2]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p => p.1 * p.2) hmap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hzn : z.norm = m * n := (mem_normShell_iff (hβ := mc.hβ) (m * n) z).mp hz
    obtain ⟨a₀, b₀, rfl, ha0, hb0⟩ := exists_coprime_factor (hβ := mc.hβ) hcop hzn
    have hfib : (∑ p ∈ (normShell β m ×ˢ normShell β n).filter (fun p => p.1 * p.2 = a₀ * b₀),
        mc.phi p.1 * mc.phi p.2) =
        ∑ _u ∈ unitFinset β, mc.phi (a₀ * b₀) := by
      symm
      refine Finset.sum_bij (fun u _ => (a₀ * u, b₀ * u.conj)) ?_ ?_ ?_ ?_
      · intro u hu
        have hu1 : u.norm = 1 := (mem_unitFinset_iff (hβ := mc.hβ) u).mp hu
        have hu_inv : u * u.conj = 1 := by rw [mul_conj, ← norm_cast_int (hβ := mc.hβ), hu1]; rfl
        simp only [Finset.mem_filter, Finset.mem_product, mem_normShell_iff (hβ := mc.hβ)]
        refine ⟨⟨by rw [norm_mul (hβ := mc.hβ), ha0, hu1, mul_one],
          by rw [norm_mul (hβ := mc.hβ), hb0, norm_conj, hu1, mul_one]⟩, ?_⟩
        calc (a₀ * u) * (b₀ * u.conj) = (a₀ * b₀) * (u * u.conj) := by ring
          _ = a₀ * b₀ := by rw [hu_inv, mul_one]
      · intro u₁ _ u₂ _ hEq
        simp only [Prod.mk.injEq] at hEq
        by_cases hm0 : m = 0
        · subst hm0
          have hn1 : n = 1 := by simpa using hcop
          have hb0_ne : b₀ ≠ 0 := (norm_pos_iff (hβ := mc.hβ) b₀).mp (by omega)
          have hsub : b₀ * (u₁.conj - u₂.conj) = 0 := by rw [mul_sub, hEq.2, sub_self]
          have hc := sub_eq_zero.mp (((mul_eq_zero_iff (hβ := mc.hβ) _ _).mp hsub).resolve_left hb0_ne)
          have := congrArg QuadRing.conj hc; simpa [conj_conj] using this
        · have ha0_ne : a₀ ≠ 0 := (norm_pos_iff (hβ := mc.hβ) a₀).mp (by omega)
          have hsub : a₀ * (u₁ - u₂) = 0 := by rw [mul_sub, hEq.1, sub_self]
          exact sub_eq_zero.mp (((mul_eq_zero_iff (hβ := mc.hβ) _ _).mp hsub).resolve_left ha0_ne)
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, mem_normShell_iff (hβ := mc.hβ)] at hp
        obtain ⟨u, hu1, hp1, hp2⟩ := coprime_factor_unique (hβ := mc.hβ) hcop ha0 hb0 hp.1.1 hp.1.2 hp.2.symm
        exact ⟨u, (mem_unitFinset_iff (hβ := mc.hβ) u).mpr hu1, Prod.ext hp1.symm hp2.symm⟩
      · intro u hu
        have hu1 : u.norm = 1 := (mem_unitFinset_iff (hβ := mc.hβ) u).mp hu
        have hu_inv : u * u.conj = 1 := by rw [mul_conj, ← norm_cast_int (hβ := mc.hβ), hu1]; rfl
        symm
        rw [← mc.phi_mul]
        congr 1
        calc (a₀ * u) * (b₀ * u.conj) = (a₀ * b₀) * (u * u.conj) := by ring
          _ = a₀ * b₀ := by rw [hu_inv, mul_one]
    rw [hfib, Finset.sum_const, card_unitFinset (hβ := mc.hβ), nsmul_eq_mul]
  calc (unitCount β : ℂ)⁻¹ * ∑ z ∈ normShell β (m * n), mc.phi z
      = (unitCount β : ℂ)⁻¹ * ((unitCount β : ℂ)⁻¹ * ((unitCount β : ℂ) * ∑ z ∈ normShell β (m * n), mc.phi z)) := by
          rw [← mul_assoc, ← mul_assoc, mul_assoc (unitCount β : ℂ)⁻¹, inv_mul_cancel₀ hw0, mul_one]
    _ = (unitCount β : ℂ)⁻¹ * ((unitCount β : ℂ)⁻¹ * ((∑ a ∈ normShell β m, mc.phi a) * (∑ b ∈ normShell β n, mc.phi b))) := by
          rw [← hprod]
    _ = _ := by ring

/-- Vanishing of `mc.coeff (p ^ k)` for all `k ≥ 1` whenever `p ∣ mc.M`. -/
private lemma MultCharData.coeff_prime_pow_of_dvd {β : ℕ} (mc : MultCharData β) {p k : ℕ}
    (hp : p.Prime) (hpM : p ∣ mc.M) (hk : 1 ≤ k) : mc.coeff (p ^ k) = 0 := by
  rw [MultCharData.coeff, thetaCoeff_eq_sum_normShell]
  have hsum0 : (∑ z ∈ normShell β (p ^ k), mc.phi z) = 0 := by
    refine Finset.sum_eq_zero fun z hz => ?_
    have hzn : z.norm = p ^ k := (mem_normShell_iff (hβ := mc.hβ) (p ^ k) z).mp hz
    have hnc : ¬ Nat.Coprime z.norm mc.M := fun hcop => by
      have hp_dvd_z : p ∣ z.norm := hzn ▸ dvd_pow_self p (by omega)
      exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hp_dvd_z hpM)
    simp [MultCharData.phi, mc.vanish_not_coprime z hnc]
  rw [hsum0, mul_zero]

/-- Exact prime-power coefficient for an INERT prime `p` (`¬ ∃ π, π.norm = p`):
`mc.coeff (p ^ k) = 0` for odd `k`, and `mc.coeff (p ^ (2 * m)) = (mc.ψ p * p) ^ m`! -/
private lemma MultCharData.coeff_prime_pow_inert {β : ℕ} (mc : MultCharData β) {p : ℕ}
    (hp : p.Prime) (hinert : ∀ z : QuadRing β, z.norm ≠ p) (k : ℕ) :
    mc.coeff (p ^ k) = if Even k then (mc.phi (p : QuadRing β)) ^ (k / 2) else 0 := by
  have hw0 : (unitCount β : ℂ) ≠ 0 := by rcases mc.hβ with h | h <;> norm_num [unitCount, h]
  have hp_irr : Irreducible (p : QuadRing β) := by
    refine ⟨?_, ?_⟩
    · intro hu
      have h1 := (isUnit_iff_norm_eq_one (hβ := mc.hβ) (p : QuadRing β)).mp hu
      have hp2 : ((p : QuadRing β)).norm = p ^ 2 := by simpa using norm_intCast (hβ := mc.hβ) (p : ℤ)
      rw [hp2] at h1; nlinarith [hp.two_le]
    · intro a b hab
      have hmul : a.norm * b.norm = p ^ 2 := by
        rw [← norm_mul (hβ := mc.hβ), ← hab]
        simpa using norm_intCast (hβ := mc.hβ) (p : ℤ)
      have ha_dvd : a.norm ∣ p ^ 2 := ⟨b.norm, hmul.symm⟩
      rw [Nat.dvd_prime_pow hp] at ha_dvd
      obtain ⟨i, hi2, hi⟩ := ha_dvd
      interval_cases i
      · left; exact (isUnit_iff_norm_eq_one (hβ := mc.hβ) a).mpr (by simpa using hi)
      · exfalso; exact hinert a (by simpa using hi)
      · right
        have hb1 : b.norm = 1 := by
          rw [hi] at hmul
          exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (by simpa using hmul)
        exact (isUnit_iff_norm_eq_one (hβ := mc.hβ) b).mpr hb1
  have hchar : ∀ n : ℕ, ∀ z : QuadRing β, z.norm = p ^ n →
      Even n ∧ ∃ u : QuadRing β, u.norm = 1 ∧ z = u * (p : QuadRing β) ^ (n / 2) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro z hzn
      rcases eq_or_ne n 0 with rfl | hn0
      · exact ⟨⟨0, rfl⟩, z, by simpa using hzn, by simp⟩
      · have h1 : 1 < z.norm := by rw [hzn]; exact one_lt_pow₀ hp.one_lt hn0
        obtain ⟨ϖ, hϖ, hϖz⟩ := exists_prime_dvd (hβ := mc.hβ) h1
        have hp_dvd_z : (p : QuadRing β) ∣ z := by
          have hϖ_dvd_p : ϖ ∣ (p : QuadRing β) := by
            have hϖn_dvd : ϖ.norm ∣ p ^ n := by
              obtain ⟨c, rfl⟩ := hϖz; rw [norm_mul (hβ := mc.hβ)] at hzn; exact ⟨c.norm, hzn.symm⟩
            have hϖ_dvd_pn : ϖ ∣ ((p : QuadRing β) ^ n) := by
              have hϖ_dvd_norm : ϖ ∣ ((ϖ.norm : ℕ) : QuadRing β) := by
                refine ⟨ϖ.conj, ?_⟩; rw [mul_conj, ← norm_cast_int (hβ := mc.hβ)]; rfl
              obtain ⟨q, hq⟩ := hϖn_dvd
              have : ((p : QuadRing β) ^ n) = ((ϖ.norm : ℕ) : QuadRing β) * ((q : ℕ) : QuadRing β) := by
                rw [← Nat.cast_pow, hq, Nat.cast_mul]
              rw [this]; exact dvd_mul_of_dvd_left hϖ_dvd_norm _
            exact hϖ.dvd_of_dvd_pow hϖ_dvd_pn
          obtain ⟨c, hc⟩ := hϖ_dvd_p
          have hcu : IsUnit c := by
            rcases hp_irr.isUnit_or_isUnit hc with h | h
            · exfalso; exact hϖ.not_isUnit h
            · exact h
          obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hcu
          have hp_dvd_ϖ : (p : QuadRing β) ∣ ϖ := ⟨v, by
            calc ϖ = ϖ * (c * v) := by rw [hv, mul_one]
              _ = (ϖ * c) * v := (mul_assoc _ _ _).symm
              _ = (p : QuadRing β) * v := by rw [← hc]⟩
          exact dvd_trans hp_dvd_ϖ hϖz
        obtain ⟨z', rfl⟩ := hp_dvd_z
        have hn2 : 2 ≤ n := by
          have hp2_dvd : p ^ 2 ∣ p ^ n := by
            rw [norm_mul (hβ := mc.hβ), show ((p : QuadRing β)).norm = p ^ 2 by
              simpa using norm_intCast (hβ := mc.hβ) (p : ℤ)] at hzn
            exact ⟨z'.norm, hzn.symm⟩
          exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hp2_dvd
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
        have hz'n : z'.norm = p ^ m := by
          rw [norm_mul (hβ := mc.hβ), show ((p : QuadRing β)).norm = p ^ 2 by
            simpa using norm_intCast (hβ := mc.hβ) (p : ℤ), pow_add] at hzn
          exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (by linarith)
        obtain ⟨hevm, u, hu1, rfl⟩ := ih m (by omega) z' hz'n
        refine ⟨by obtain ⟨t, ht⟩ := hevm; exact ⟨t + 1, by omega⟩, u, hu1, ?_⟩
        rw [show (m + 2) / 2 = m / 2 + 1 by omega, pow_succ]; ring
  rw [MultCharData.coeff, thetaCoeff_eq_sum_normShell]
  by_cases hev : Even k
  · rw [if_pos hev]
    have hshell : normShell β (p ^ k) = (unitFinset β).image (fun u => u * (p : QuadRing β) ^ (k / 2)) := by
      ext z
      rw [mem_normShell_iff (hβ := mc.hβ), Finset.mem_image]
      constructor
      · intro hzn
        obtain ⟨_, u, hu1, rfl⟩ := hchar k z hzn
        exact ⟨u, (mem_unitFinset_iff (hβ := mc.hβ) u).mpr hu1, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        have hu1 : u.norm = 1 := (mem_unitFinset_iff (hβ := mc.hβ) u).mp hu
        rw [norm_mul (hβ := mc.hβ), hu1, one_mul]
        have hpow_n : ∀ j : ℕ, ((p : QuadRing β) ^ j).norm = (p ^ 2) ^ j := by
          intro j; induction j with
          | zero => simp [norm_one]
          | succ j ih =>
            rw [pow_succ, norm_mul (hβ := mc.hβ), ih, show ((p : QuadRing β)).norm = p ^ 2 by
              simpa using norm_intCast (hβ := mc.hβ) (p : ℤ), pow_succ (p ^ 2) j]
        rw [hpow_n, ← pow_mul]
        obtain ⟨t, ht⟩ := hev
        congr 1; omega
    have hinj : Set.InjOn (fun u : QuadRing β => u * (p : QuadRing β) ^ (k / 2)) (unitFinset β) := by
      intro u₁ _ u₂ _ hEq
      dsimp only at hEq
      have hne : (p : QuadRing β) ^ (k / 2) ≠ 0 := by
        rw [← norm_pos_iff (hβ := mc.hβ)]
        have hpow_n : ∀ j : ℕ, ((p : QuadRing β) ^ j).norm = (p ^ 2) ^ j := by
          intro j; induction j with
          | zero => simp [norm_one]
          | succ j ih =>
            rw [pow_succ, norm_mul (hβ := mc.hβ), ih, show ((p : QuadRing β)).norm = p ^ 2 by
              simpa using norm_intCast (hβ := mc.hβ) (p : ℤ), pow_succ (p ^ 2) j]
        rw [hpow_n]; exact pow_pos (pow_pos hp.pos 2) _
      have hsub : (u₁ - u₂) * (p : QuadRing β) ^ (k / 2) = 0 := by rw [sub_mul, hEq, sub_self]
      exact sub_eq_zero.mp (((mul_eq_zero_iff (hβ := mc.hβ) _ _).mp hsub).resolve_right hne)
    rw [hshell, Finset.sum_image hinj]
    have hphi_pow : ∀ j : ℕ, mc.phi ((p : QuadRing β) ^ j) = (mc.phi (p : QuadRing β)) ^ j := by
      intro j; induction j with
      | zero => simp [mc.phi_one]
      | succ j ih => rw [pow_succ, mc.phi_mul, ih, pow_succ]
    have hterm : ∀ u ∈ unitFinset β, mc.phi (u * (p : QuadRing β) ^ (k / 2)) = (mc.phi (p : QuadRing β)) ^ (k / 2) := by
      intro u hu
      rw [mc.phi_unit_mul ((mem_unitFinset_iff (hβ := mc.hβ) u).mp hu), hphi_pow]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_unitFinset (hβ := mc.hβ), nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hw0, one_mul]
  · rw [if_neg hev]
    have hempty : normShell β (p ^ k) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      exact hev (hchar k z ((mem_normShell_iff (hβ := mc.hβ) (p ^ k) z).mp hz)).1
    rw [hempty, Finset.sum_empty, mul_zero]

/-- Exact prime-power coefficient for a SPLIT prime `p` (`ϖ.norm = p`, `¬ (ϖ ∣ ϖ.conj)`):
`mc.coeff (p ^ k) = ∑ j ∈ Finset.range (k + 1), mc.phi ϖ ^ j * mc.phi ϖ.conj ^ (k - j)`! -/
private lemma MultCharData.coeff_prime_pow_split {β : ℕ} (mc : MultCharData β) {p : ℕ}
    (hp : p.Prime) {ϖ : QuadRing β} (hϖn : ϖ.norm = p) (hsplit : ¬ (ϖ ∣ ϖ.conj)) (k : ℕ) :
    mc.coeff (p ^ k) = ∑ j ∈ Finset.range (k + 1), mc.phi ϖ ^ j * mc.phi ϖ.conj ^ (k - j) := by
  have hw0 : (unitCount β : ℂ) ≠ 0 := by rcases mc.hβ with h | h <;> norm_num [unitCount, h]
  have hϖ_prime : Prime ϖ := by
    refine prime_of_irreducible (hβ := mc.hβ) ⟨?_, ?_⟩
    · intro hu; have := (isUnit_iff_norm_eq_one (hβ := mc.hβ) ϖ).mp hu; rw [hϖn] at this; exact hp.ne_one this
    · intro a b hab
      have hmul : a.norm * b.norm = p := by rw [← norm_mul (hβ := mc.hβ), ← hab, hϖn]
      rcases (Nat.dvd_prime hp).mp ⟨b.norm, hmul.symm⟩ with h1 | hp1
      · left; exact (isUnit_iff_norm_eq_one (hβ := mc.hβ) a).mpr h1
      · right; rw [hp1] at hmul
        exact (isUnit_iff_norm_eq_one (hβ := mc.hβ) b).mpr (Nat.eq_of_mul_eq_mul_left hp.pos (by simpa using hmul))
  have hϖc_prime : Prime ϖ.conj := by
    refine prime_of_irreducible (hβ := mc.hβ) ⟨?_, ?_⟩
    · intro hu; have := (isUnit_iff_norm_eq_one (hβ := mc.hβ) ϖ.conj).mp hu
      rw [norm_conj, hϖn] at this; exact hp.ne_one this
    · intro a b hab
      have hmul : a.norm * b.norm = p := by rw [← norm_mul (hβ := mc.hβ), ← hab, norm_conj, hϖn]
      rcases (Nat.dvd_prime hp).mp ⟨b.norm, hmul.symm⟩ with h1 | hp1
      · left; exact (isUnit_iff_norm_eq_one (hβ := mc.hβ) a).mpr h1
      · right; rw [hp1] at hmul
        exact (isUnit_iff_norm_eq_one (hβ := mc.hβ) b).mpr (Nat.eq_of_mul_eq_mul_left hp.pos (by simpa using hmul))
  have hp_eq : (p : QuadRing β) = ϖ * ϖ.conj := by
    rw [mul_conj, ← norm_cast_int (hβ := mc.hβ), hϖn]; rfl
  have hfactor : ∀ n : ℕ, ∀ z : QuadRing β, z.norm = p ^ n →
      ∃ j ≤ n, ∃ u : QuadRing β, u.norm = 1 ∧ z = u * ϖ ^ j * ϖ.conj ^ (n - j) := by
    intro n
    induction n with
    | zero =>
      intro z hz; exact ⟨0, le_rfl, z, by simpa using hz, by simp⟩
    | succ n ih =>
      intro z hzn
      have hzc : z * z.conj = ϖ ^ (n + 1) * ϖ.conj ^ (n + 1) := by
        rw [mul_conj, ← norm_cast_int (hβ := mc.hβ), hzn, ← mul_pow, ← hp_eq]; simp
      have hϖ_dvd_zz : ϖ ∣ z * z.conj := by
        rw [hzc, pow_succ]; exact dvd_mul_of_dvd_left (dvd_mul_left ϖ _) _
      rcases hϖ_prime.dvd_or_dvd hϖ_dvd_zz with hϖz | hϖzc
      · obtain ⟨z', rfl⟩ := hϖz
        have hz'n : z'.norm = p ^ n := by
          rw [norm_mul (hβ := mc.hβ), hϖn, pow_succ'] at hzn
          exact Nat.eq_of_mul_eq_mul_left hp.pos hzn
        obtain ⟨j, hj, u, hu1, rfl⟩ := ih z' hz'n
        refine ⟨j + 1, Nat.succ_le_succ hj, u, hu1, ?_⟩
        rw [Nat.succ_sub_succ, pow_succ]; ring
      · obtain ⟨c, hc⟩ := hϖzc
        have hϖcz : ϖ.conj ∣ z := ⟨c.conj, by
          have := congrArg QuadRing.conj hc; simpa [conj_mul, conj_conj] using this⟩
        obtain ⟨z', rfl⟩ := hϖcz
        have hz'n : z'.norm = p ^ n := by
          rw [norm_mul (hβ := mc.hβ), norm_conj, hϖn, pow_succ'] at hzn
          exact Nat.eq_of_mul_eq_mul_left hp.pos hzn
        obtain ⟨j, hj, u, hu1, rfl⟩ := ih z' hz'n
        refine ⟨j, Nat.le_succ_of_le hj, u, hu1, ?_⟩
        rw [Nat.succ_sub hj, pow_succ]; ring
  have hunique : ∀ j₁ ≤ k, ∀ j₂ ≤ k, ∀ u₁ u₂ : QuadRing β, u₁.norm = 1 → u₂.norm = 1 →
      u₁ * ϖ ^ j₁ * ϖ.conj ^ (k - j₁) = u₂ * ϖ ^ j₂ * ϖ.conj ^ (k - j₂) → j₁ = j₂ ∧ u₁ = u₂ := by
    intro j₁ hj1 j₂ hj2 u₁ u₂ hu1 hu2 hEq
    have hj_eq : j₁ = j₂ := by
      by_contra hne
      wlog hlt : j₁ < j₂ generalizing j₁ j₂ u₁ u₂
      · exact this j₂ hj2 j₁ hj1 u₂ u₁ hu2 hu1 hEq.symm (Ne.symm hne) (by omega)
      have hpow_ne : ∀ r : QuadRing β, r ≠ 0 → ∀ m : ℕ, r ^ m ≠ 0 := fun r hr m => by
        rw [← norm_pos_iff (hβ := mc.hβ)]
        induction m with
        | zero => simp [norm_one]
        | succ m ihm => rw [pow_succ, norm_mul (hβ := mc.hβ)]; exact mul_pos ihm ((norm_pos_iff (hβ := mc.hβ) r).mpr hr)
      have hcancel1 : (ϖ ^ j₁ * ϖ.conj ^ (k - j₂)) * (u₁ * ϖ.conj ^ (j₂ - j₁) - u₂ * ϖ ^ (j₂ - j₁)) = 0 := by
        have h1 : k - j₁ = (k - j₂) + (j₂ - j₁) := by omega
        have h2 : j₂ = j₁ + (j₂ - j₁) := by omega
        calc _ = u₁ * ϖ ^ j₁ * (ϖ.conj ^ (k - j₂) * ϖ.conj ^ (j₂ - j₁)) -
                u₂ * (ϖ ^ j₁ * ϖ ^ (j₂ - j₁)) * ϖ.conj ^ (k - j₂) := by ring
          _ = u₁ * ϖ ^ j₁ * ϖ.conj ^ (k - j₁) - u₂ * ϖ ^ j₂ * ϖ.conj ^ (k - j₂) := by
              rw [← pow_add, ← pow_add, ← h1, ← h2]
          _ = 0 := by rw [hEq, sub_self]
      have hne_fac : ϖ ^ j₁ * ϖ.conj ^ (k - j₂) ≠ 0 := by
        intro h0
        rcases (mul_eq_zero_iff (hβ := mc.hβ) _ _).mp h0 with h | h
        · exact hpow_ne ϖ hϖ_prime.ne_zero j₁ h
        · exact hpow_ne ϖ.conj hϖc_prime.ne_zero (k - j₂) h
      have hred : u₁ * ϖ.conj ^ (j₂ - j₁) = u₂ * ϖ ^ (j₂ - j₁) :=
        sub_eq_zero.mp (((mul_eq_zero_iff (hβ := mc.hβ) _ _).mp hcancel1).resolve_left hne_fac)
      have hϖ_dvd : ϖ ∣ u₁ * ϖ.conj ^ (j₂ - j₁) := by
        rw [hred, show j₂ - j₁ = (j₂ - j₁ - 1) + 1 by omega, pow_succ]
        exact dvd_mul_of_dvd_right (dvd_mul_left ϖ _) u₂
      rcases hϖ_prime.dvd_or_dvd hϖ_dvd with hϖu1 | hϖpow
      · exact hϖ_prime.not_isUnit (isUnit_of_dvd_unit hϖu1 ((isUnit_iff_norm_eq_one (hβ := mc.hβ) u₁).mpr hu1))
      · exact hsplit (hϖ_prime.dvd_of_dvd_pow hϖpow)
    subst hj_eq
    refine ⟨rfl, ?_⟩
    have hpow_ne : ϖ ^ j₁ * ϖ.conj ^ (k - j₁) ≠ 0 := by
      rw [← norm_pos_iff (hβ := mc.hβ), norm_mul (hβ := mc.hβ)]
      have hpn : ∀ r : QuadRing β, r.norm = p → ∀ m : ℕ, (r ^ m).norm = p ^ m := fun r hr m => by
        induction m with
        | zero => simp [norm_one]
        | succ m ihm => rw [pow_succ, norm_mul (hβ := mc.hβ), ihm, hr, pow_succ]
      rw [hpn ϖ hϖn j₁, hpn ϖ.conj (norm_conj ϖ ▸ hϖn) (k - j₁)]
      exact mul_pos (pow_pos hp.pos _) (pow_pos hp.pos _)
    have hsub : (u₁ - u₂) * (ϖ ^ j₁ * ϖ.conj ^ (k - j₁)) = 0 := by
      calc _ = u₁ * ϖ ^ j₁ * ϖ.conj ^ (k - j₁) - u₂ * ϖ ^ j₁ * ϖ.conj ^ (k - j₁) := by ring
        _ = 0 := by rw [hEq, sub_self]
    exact sub_eq_zero.mp (((mul_eq_zero_iff (hβ := mc.hβ) _ _).mp hsub).resolve_right hpow_ne)
  rw [MultCharData.coeff, thetaCoeff_eq_sum_normShell]
  have hsum_eq : (∑ z ∈ normShell β (p ^ k), mc.phi z) =
      ∑ q ∈ Finset.range (k + 1) ×ˢ unitFinset β, mc.phi (q.2 * ϖ ^ q.1 * ϖ.conj ^ (k - q.1)) := by
    symm
    refine Finset.sum_bij (fun q _ => q.2 * ϖ ^ q.1 * ϖ.conj ^ (k - q.1)) ?_ ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_product, Finset.mem_range, mem_unitFinset_iff (hβ := mc.hβ)] at hq
      rw [mem_normShell_iff (hβ := mc.hβ)]
      have hpn : ∀ r : QuadRing β, r.norm = p → ∀ m : ℕ, (r ^ m).norm = p ^ m := fun r hr m => by
        induction m with
        | zero => simp [norm_one]
        | succ m ihm => rw [pow_succ, norm_mul (hβ := mc.hβ), ihm, hr, pow_succ]
      rw [norm_mul (hβ := mc.hβ), norm_mul (hβ := mc.hβ), hq.2, one_mul,
        hpn ϖ hϖn q.1, hpn ϖ.conj (norm_conj ϖ ▸ hϖn) (k - q.1), ← pow_add]
      congr 1; omega
    · intro q₁ hq1 q₂ hq2 hEq
      simp only [Finset.mem_product, Finset.mem_range, mem_unitFinset_iff (hβ := mc.hβ)] at hq1 hq2
      obtain ⟨h1, h2⟩ := hunique q₁.1 (by omega) q₂.1 (by omega) q₁.2 q₂.2 hq1.2 hq2.2 hEq
      exact Prod.ext h1 h2
    · intro z hz
      obtain ⟨j, hj, u, hu1, rfl⟩ := hfactor k z ((mem_normShell_iff (hβ := mc.hβ) (p ^ k) z).mp hz)
      exact ⟨(j, u), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        (mem_unitFinset_iff (hβ := mc.hβ) u).mpr hu1⟩, rfl⟩
    · intro _ _; rfl
  have hphi_pow : ∀ r : QuadRing β, ∀ m : ℕ, mc.phi (r ^ m) = mc.phi r ^ m := fun r m => by
    induction m with
    | zero => simp [mc.phi_one]
    | succ m ihm => rw [pow_succ, mc.phi_mul, ihm, pow_succ]
  rw [hsum_eq, Finset.sum_product]
  have hinner : ∀ j ∈ Finset.range (k + 1),
      (∑ u ∈ unitFinset β, mc.phi (u * ϖ ^ j * ϖ.conj ^ (k - j))) =
      (unitCount β : ℂ) * (mc.phi ϖ ^ j * mc.phi ϖ.conj ^ (k - j)) := by
    intro j _
    have h1 : ∀ u ∈ unitFinset β,
        mc.phi (u * ϖ ^ j * ϖ.conj ^ (k - j)) = mc.phi ϖ ^ j * mc.phi ϖ.conj ^ (k - j) := by
      intro u hu
      rw [mul_assoc, mc.phi_unit_mul ((mem_unitFinset_iff (hβ := mc.hβ) u).mp hu),
        mc.phi_mul, hphi_pow, hphi_pow]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, card_unitFinset (hβ := mc.hβ), nsmul_eq_mul]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hw0, one_mul]

/-- Algebraic helper: `∑_{j=0}^{k} α^j β^{k-j}` satisfies the exact Euler-factor recurrence
`c 0 = 1`, `c 1 = α + β`, `c (k + 2) = (α + β) * c (k + 1) - (α * β) * c k`. -/
private lemma geom_sum_recurrence (α β : ℂ) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 3), α ^ j * β ^ (k + 2 - j)) =
      (α + β) * (∑ j ∈ Finset.range (k + 2), α ^ j * β ^ (k + 1 - j)) -
      (α * β) * (∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k - j)) := by
  have h1 : (∑ j ∈ Finset.range (k + 3), α ^ j * β ^ (k + 2 - j)) =
      β ^ (k + 2) + α * ∑ j ∈ Finset.range (k + 2), α ^ j * β ^ (k + 1 - j) := by
    rw [Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero, Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.succ_sub_succ, pow_succ']; ring
  have h2 : β * (∑ j ∈ Finset.range (k + 2), α ^ j * β ^ (k + 1 - j)) =
      β ^ (k + 2) + (α * β) * ∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k - j) := by
    rw [Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero, mul_add, Finset.mul_sum, Finset.mul_sum,
      ← pow_succ', add_comm (β ^ (k + 2))]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.succ_sub_succ, pow_succ']; ring
  linear_combination h1 - h2

end QuadRing

end RingArithmetic

/- ==========================================================================
   Section 4A: Primary Elements, Quartic/Cubic Characters, Jacobi Sums &
   Point Counts for `y² = x³ + A x` and `y² = x³ + B`
   ========================================================================== -/

section JacobiAndPointCounts

open QuadRing

/- --- Primary elements & unique unit decomposition for `β = 0` (`ℤ[i]`) --- -/

private def isPrimary0 (z : QuadRing 0) : Prop :=
  z.re % 2 = 1 ∧ z.im % 2 = 0 ∧ (z.re + z.im) % 4 = 1

private def unit0 (z : QuadRing 0) : QuadRing 0 :=
  if z.re % 2 = 1 ∧ z.im % 2 = 0 then
    if (z.re + z.im) % 4 = 1 then ⟨1, 0⟩ else ⟨-1, 0⟩
  else
    if (z.re - z.im) % 4 = 3 then ⟨0, 1⟩ else ⟨0, -1⟩

private def prim0 (z : QuadRing 0) : QuadRing 0 := (unit0 z).conj * z

private lemma isPrimary0_one : isPrimary0 (1 : QuadRing 0) := by
  simp [isPrimary0]

private lemma conj_one {β : ℕ} : (1 : QuadRing β).conj = 1 := by
  apply QuadRing.ext <;> simp [conj]

private lemma isPrimary0_mul {z w : QuadRing 0} (hz : isPrimary0 z) (hw : isPrimary0 w) :
    isPrimary0 (z * w) := by
  rcases hz with ⟨hz1, hz2, hz4⟩
  rcases hw with ⟨hw1, hw2, hw4⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [QuadRing.mul_re]
    rw [Int.sub_emod, Int.mul_emod z.re, Int.mul_emod z.im, hz1, hw1, hz2, hw2]; norm_num
  · simp only [QuadRing.mul_im, Nat.cast_zero, zero_mul, add_zero]
    rw [Int.add_emod, Int.mul_emod z.re, Int.mul_emod z.im, hz1, hw1, hz2, hw2]; norm_num
  · simp only [QuadRing.mul_re, QuadRing.mul_im, Nat.cast_zero, zero_mul, add_zero]
    have h1 : (z.re + z.im) * (w.re + w.im) % 4 = 1 := by
      rw [Int.mul_emod, hz4, hw4]; norm_num
    have h2 : 2 * z.im * w.im % 4 = 0 := by
      obtain ⟨k1, hk1⟩ : ∃ k1, z.im = 2 * k1 := ⟨z.im / 2, by omega⟩
      obtain ⟨k2, hk2⟩ : ∃ k2, w.im = 2 * k2 := ⟨w.im / 2, by omega⟩
      rw [hk1, hk2]
      have : 2 * (2 * k1) * (2 * k2) = 4 * (2 * k1 * k2) := by ring
      rw [this]; omega
    have heq : z.re * w.re - z.im * w.im + (z.re * w.im + z.im * w.re) =
        (z.re + z.im) * (w.re + w.im) - 2 * z.im * w.im := by ring
    rw [heq]; omega

private lemma isPrimary0_conj {z : QuadRing 0} (hz : isPrimary0 z) : isPrimary0 z.conj := by
  rcases hz with ⟨h1, h2, h4⟩
  refine ⟨?_, ?_, ?_⟩
  · change (z.re + 0 * z.im) % 2 = 1; omega
  · change (-z.im) % 2 = 0; omega
  · change (z.re + 0 * z.im + -z.im) % 4 = 1; omega

private lemma unit0_norm (z : QuadRing 0) : (unit0 z).norm = 1 := by
  unfold unit0
  split_ifs <;> decide

private lemma unit0_periodic (z : QuadRing 0) (k₁ k₂ : ℤ) :
    unit0 ⟨z.re + 4 * k₁, z.im + 4 * k₂⟩ = unit0 z := by
  unfold unit0
  have h1 : (z.re + 4 * k₁) % 2 = z.re % 2 := by omega
  have h2 : (z.im + 4 * k₂) % 2 = z.im % 2 := by omega
  have h3 : (z.re + 4 * k₁ + (z.im + 4 * k₂)) % 4 = (z.re + z.im) % 4 := by omega
  have h4 : (z.re + 4 * k₁ - (z.im + 4 * k₂)) % 4 = (z.re - z.im) % 4 := by omega
  simp only [h1, h2, h3, h4]

private lemma isPrimary0_prim0 {z : QuadRing 0} (hodd : z.norm % 2 = 1) : isPrimary0 (prim0 z) := by
  have hzZ : (z.re ^ 2 + z.im ^ 2) % 2 = 1 := by
    have := norm_cast_int (hβ := Or.inl rfl) z
    have hZ : z.normZ = z.re ^ 2 + z.im ^ 2 := by simp [normZ, qForm]
    omega
  unfold prim0 unit0
  by_cases h12 : z.re % 2 = 1 ∧ z.im % 2 = 0
  · rw [if_pos h12]
    by_cases h4 : (z.re + z.im) % 4 = 1
    · rw [if_pos h4]; exact ⟨by simp [conj]; omega, by simp [conj]; omega, by simp [conj]; omega⟩
    · rw [if_neg h4]; refine ⟨?_, ?_, ?_⟩ <;> simp [conj] <;> omega
  · rw [if_neg h12]
    have h21 : z.re % 2 = 0 ∧ z.im % 2 = 1 := by
      have hre := Int.emod_two_eq_zero_or_one z.re
      have him := Int.emod_two_eq_zero_or_one z.im
      rcases hre with hr | hr <;> rcases him with hi | hi
      · exfalso; have : (z.re * z.re + z.im * z.im) % 2 = 0 := by
          rw [Int.add_emod, Int.mul_emod z.re, Int.mul_emod z.im, hr, hi]; norm_num
        rw [sq, sq] at hzZ; omega
      · exact ⟨hr, hi⟩
      · exact absurd ⟨hr, hi⟩ h12
      · exfalso; have : (z.re * z.re + z.im * z.im) % 2 = 0 := by
          rw [Int.add_emod, Int.mul_emod z.re, Int.mul_emod z.im, hr, hi]; norm_num
        rw [sq, sq] at hzZ; omega
    by_cases h4 : (z.re - z.im) % 4 = 3
    · rw [if_pos h4]; refine ⟨?_, ?_, ?_⟩ <;> simp [conj] <;> omega
    · rw [if_neg h4]; refine ⟨?_, ?_, ?_⟩ <;> simp [conj] <;> omega

private lemma unit0_unique {u z : QuadRing 0} (hu : u.norm = 1) (hp : isPrimary0 (u.conj * z)) :
    u = unit0 z := by
  have hu_mem : u ∈ unitFinset 0 := (mem_unitFinset_iff (hβ := Or.inl rfl) u).mpr hu
  simp only [unitFinset, ite_true, Finset.mem_insert, Finset.mem_singleton] at hu_mem
  rcases hp with ⟨hp1, hp2, hp4⟩
  rcases hu_mem with rfl | rfl | rfl | rfl
  · simp [conj] at hp1 hp2 hp4; unfold unit0; rw [if_pos ⟨by omega, by omega⟩, if_pos (by omega)]
  · simp [conj] at hp1 hp2 hp4; unfold unit0; rw [if_pos ⟨by omega, by omega⟩, if_neg (by omega)]
  · simp [conj] at hp1 hp2 hp4; unfold unit0; rw [if_neg (by omega), if_pos (by omega)]
  · simp [conj] at hp1 hp2 hp4; unfold unit0; rw [if_neg (by omega), if_neg (by omega)]

private lemma unit0_of_isPrimary0 {z : QuadRing 0} (hz : isPrimary0 z) : unit0 z = 1 :=
  (unit0_unique (u := 1) norm_one (by rw [conj_one, one_mul]; exact hz)).symm

private lemma prim0_of_isPrimary0 {z : QuadRing 0} (hz : isPrimary0 z) : prim0 z = z := by
  rw [prim0, unit0_of_isPrimary0 hz, conj_one, one_mul]

private lemma unit0_of_unit {u : QuadRing 0} (hu : u.norm = 1) : unit0 u = u := by
  have h1 : u.conj * u = 1 := by rw [mul_comm, QuadRing.mul_conj, ← norm_cast_int (hβ := Or.inl rfl), hu]; rfl
  exact (unit0_unique hu (h1 ▸ isPrimary0_one)).symm

private lemma unit0_mul {z w : QuadRing 0} (hz : z.norm % 2 = 1) (hw : w.norm % 2 = 1) :
    unit0 (z * w) = unit0 z * unit0 w := by
  have hun : (unit0 z * unit0 w).norm = 1 := by
    rw [norm_mul (hβ := Or.inl rfl), unit0_norm, unit0_norm, mul_one]
  have hp : isPrimary0 ((unit0 z * unit0 w).conj * (z * w)) := by
    have heq : (unit0 z * unit0 w).conj * (z * w) = prim0 z * prim0 w := by
      rw [conj_mul, prim0, prim0]; ring
    rw [heq]
    exact isPrimary0_mul (isPrimary0_prim0 hz) (isPrimary0_prim0 hw)
  exact (unit0_unique hun hp).symm

private lemma prim0_mul {z w : QuadRing 0} (hz : z.norm % 2 = 1) (hw : w.norm % 2 = 1) :
    prim0 (z * w) = prim0 z * prim0 w := by
  rw [prim0, unit0_mul hz hw, conj_mul, prim0, prim0]; ring

private lemma unit0_intCast {d : ℤ} (hd : d % 2 = 1) :
    unit0 (d : QuadRing 0) = if d % 4 = 1 then 1 else -1 := by
  unfold unit0
  simp only [QuadRing.intCast_re, QuadRing.intCast_im, Int.zero_emod, and_true, add_zero, hd, ite_true]
  split_ifs <;> rfl

/- --- Primary elements & unique unit decomposition for `β = 1` (`ℤ[ζ_6]`) --- -/

private def isPrimary1 (z : QuadRing 1) : Prop :=
  z.re % 3 = 1 ∧ z.im % 3 = 0

private def unit1 (z : QuadRing 1) : QuadRing 1 :=
  if z.re % 3 = 1 ∧ z.im % 3 = 0 then ⟨1, 0⟩
  else if z.re % 3 = 2 ∧ z.im % 3 = 0 then ⟨-1, 0⟩
  else if z.re % 3 = 0 ∧ z.im % 3 = 1 then ⟨0, 1⟩
  else if z.re % 3 = 0 ∧ z.im % 3 = 2 then ⟨0, -1⟩
  else if z.re % 3 = 1 ∧ z.im % 3 = 2 then ⟨1, -1⟩
  else ⟨-1, 1⟩

private def prim1 (z : QuadRing 1) : QuadRing 1 := (unit1 z).conj * z

private lemma isPrimary1_one : isPrimary1 (1 : QuadRing 1) := by
  simp [isPrimary1]

private lemma isPrimary1_mul {z w : QuadRing 1} (hz : isPrimary1 z) (hw : isPrimary1 w) :
    isPrimary1 (z * w) := by
  rcases hz with ⟨hz1, hz2⟩
  rcases hw with ⟨hw1, hw2⟩
  refine ⟨?_, ?_⟩
  · simp only [QuadRing.mul_re]
    rw [Int.sub_emod, Int.mul_emod z.re, Int.mul_emod z.im, hz1, hw1, hz2, hw2]; norm_num
  · simp only [QuadRing.mul_im, Nat.cast_one, one_mul]
    rw [Int.add_emod (z.re * w.im + z.im * w.re), Int.add_emod (z.re * w.im),
      Int.mul_emod z.re w.im, Int.mul_emod z.im w.re, Int.mul_emod z.im w.im,
      hz1, hw1, hz2, hw2]; norm_num

private lemma isPrimary1_conj {z : QuadRing 1} (hz : isPrimary1 z) : isPrimary1 z.conj := by
  rcases hz with ⟨h1, h2⟩
  exact ⟨by change (z.re + 1 * z.im) % 3 = 1; omega, by change (-z.im) % 3 = 0; omega⟩

private lemma unit1_norm (z : QuadRing 1) : (unit1 z).norm = 1 := by
  unfold unit1
  split_ifs <;> decide

private lemma unit1_periodic (z : QuadRing 1) (k₁ k₂ : ℤ) :
    unit1 ⟨z.re + 3 * k₁, z.im + 3 * k₂⟩ = unit1 z := by
  unfold unit1
  have h1 : (z.re + 3 * k₁) % 3 = z.re % 3 := by omega
  have h2 : (z.im + 3 * k₂) % 3 = z.im % 3 := by omega
  simp only [h1, h2]

private lemma isPrimary1_prim1 {z : QuadRing 1} (h3 : z.norm % 3 ≠ 0) : isPrimary1 (prim1 z) := by
  have hzZ : (z.re ^ 2 + z.re * z.im + z.im ^ 2) % 3 ≠ 0 := by
    have := norm_cast_int (hβ := Or.inr rfl) z
    have hZ : z.normZ = z.re ^ 2 + z.re * z.im + z.im ^ 2 := by simp [normZ, qForm]
    omega
  have hr0 : 0 ≤ z.re % 3 := Int.emod_nonneg _ (by norm_num)
  have hr3 : z.re % 3 < 3 := Int.emod_lt_of_pos _ (by norm_num)
  have hi0 : 0 ≤ z.im % 3 := Int.emod_nonneg _ (by norm_num)
  have hi3 : z.im % 3 < 3 := Int.emod_lt_of_pos _ (by norm_num)
  set rx := z.re % 3 with hrx
  set ry := z.im % 3 with hry
  have hqmod : (rx ^ 2 + rx * ry + ry ^ 2) % 3 ≠ 0 := by
    have : (z.re ^ 2 + z.re * z.im + z.im ^ 2) % 3 = (rx ^ 2 + rx * ry + ry ^ 2) % 3 := by
      obtain ⟨k1, hk1⟩ : ∃ k1, z.re = 3 * k1 + rx := ⟨z.re / 3, by omega⟩
      obtain ⟨k2, hk2⟩ : ∃ k2, z.im = 3 * k2 + ry := ⟨z.im / 3, by omega⟩
      rw [hk1, hk2]
      have hid : (3 * k1 + rx) ^ 2 + (3 * k1 + rx) * (3 * k2 + ry) + (3 * k2 + ry) ^ 2 =
          (rx ^ 2 + rx * ry + ry ^ 2) +
            3 * (3 * k1 ^ 2 + 2 * k1 * rx + 3 * k1 * k2 + k1 * ry + rx * k2 + 3 * k2 ^ 2 + 2 * k2 * ry) := by ring
      rw [hid]; omega
    omega
  unfold prim1 unit1
  interval_cases rx <;> interval_cases ry
  · exfalso; exact hqmod (by norm_num)
  · simp only [← hrx, ← hry, show (0 : ℤ) ≠ 1 by norm_num, show (0 : ℤ) ≠ 2 by norm_num,
      false_and, true_and, ite_false, ite_true]
    exact ⟨by simp [conj]; omega, by simp [conj]; omega⟩
  · simp only [← hrx, ← hry, show (0 : ℤ) ≠ 1 by norm_num, show (0 : ℤ) ≠ 2 by norm_num,
      show (2 : ℤ) ≠ 1 by norm_num, false_and, true_and, ite_false, ite_true]
    exact ⟨by simp [conj]; omega, by simp [conj]; omega⟩
  · simp only [← hrx, ← hry, true_and, ite_true]
    exact ⟨by simp [conj]; omega, by simp [conj]; omega⟩
  · exfalso; exact hqmod (by norm_num)
  · simp only [← hrx, ← hry, show (1 : ℤ) ≠ 0 by norm_num, show (1 : ℤ) ≠ 2 by norm_num,
      show (2 : ℤ) ≠ 0 by norm_num, false_and, and_false, true_and, ite_false, ite_true]
    exact ⟨by simp [conj]; omega, by simp [conj]; omega⟩
  · simp only [← hrx, ← hry, show (2 : ℤ) ≠ 1 by norm_num, show (2 : ℤ) ≠ 0 by norm_num,
      false_and, true_and, ite_false, ite_true]
    exact ⟨by simp [conj]; omega, by simp [conj]; omega⟩
  · simp only [← hrx, ← hry, show (2 : ℤ) ≠ 1 by norm_num, show (2 : ℤ) ≠ 0 by norm_num,
      show (1 : ℤ) ≠ 0 by norm_num, false_and, and_false, ite_false]
    exact ⟨by simp [conj]; omega, by simp [conj]; omega⟩
  · exfalso; exact hqmod (by norm_num)

private lemma unit1_unique {u z : QuadRing 1} (hu : u.norm = 1) (hp : isPrimary1 (u.conj * z)) :
    u = unit1 z := by
  have hu_mem : u ∈ unitFinset 1 := (mem_unitFinset_iff (hβ := Or.inr rfl) u).mpr hu
  simp only [unitFinset, one_ne_zero, ite_false, Finset.mem_insert, Finset.mem_singleton] at hu_mem
  rcases hp with ⟨hp1, hp2⟩
  rcases hu_mem with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [conj] at hp1 hp2; unfold unit1; rw [if_pos ⟨by omega, by omega⟩]
  · simp [conj] at hp1 hp2; unfold unit1; rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩]
  · simp [conj] at hp1 hp2; unfold unit1; rw [if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, by omega⟩]
  · simp [conj] at hp1 hp2; unfold unit1
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, by omega⟩]
  · simp [conj] at hp1 hp2; unfold unit1
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, by omega⟩]
  · simp [conj] at hp1 hp2; unfold unit1
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

private lemma unit1_of_isPrimary1 {z : QuadRing 1} (hz : isPrimary1 z) : unit1 z = 1 :=
  (unit1_unique (u := 1) norm_one (by rw [conj_one, one_mul]; exact hz)).symm

private lemma prim1_of_isPrimary1 {z : QuadRing 1} (hz : isPrimary1 z) : prim1 z = z := by
  rw [prim1, unit1_of_isPrimary1 hz, conj_one, one_mul]

private lemma unit1_of_unit {u : QuadRing 1} (hu : u.norm = 1) : unit1 u = u := by
  have h1 : u.conj * u = 1 := by rw [mul_comm, QuadRing.mul_conj, ← norm_cast_int (hβ := Or.inr rfl), hu]; rfl
  exact (unit1_unique hu (h1 ▸ isPrimary1_one)).symm

private lemma unit1_mul {z w : QuadRing 1} (hz : z.norm % 3 ≠ 0) (hw : w.norm % 3 ≠ 0) :
    unit1 (z * w) = unit1 z * unit1 w := by
  have hun : (unit1 z * unit1 w).norm = 1 := by
    rw [norm_mul (hβ := Or.inr rfl), unit1_norm, unit1_norm, mul_one]
  have hp : isPrimary1 ((unit1 z * unit1 w).conj * (z * w)) := by
    have heq : (unit1 z * unit1 w).conj * (z * w) = prim1 z * prim1 w := by
      rw [conj_mul, prim1, prim1]; ring
    rw [heq]
    exact isPrimary1_mul (isPrimary1_prim1 hz) (isPrimary1_prim1 hw)
  exact (unit1_unique hun hp).symm

private lemma prim1_mul {z w : QuadRing 1} (hz : z.norm % 3 ≠ 0) (hw : w.norm % 3 ≠ 0) :
    prim1 (z * w) = prim1 z * prim1 w := by
  rw [prim1, unit1_mul hz hw, conj_mul, prim1, prim1]; ring

private lemma unit1_intCast {d : ℤ} (hd : d % 3 ≠ 0) :
    unit1 (d : QuadRing 1) = if d % 3 = 1 then 1 else -1 := by
  unfold unit1
  simp only [QuadRing.intCast_re, QuadRing.intCast_im, Int.zero_emod, and_true]
  by_cases h1 : d % 3 = 1
  · rw [if_pos h1, if_pos h1]; rfl
  · have h2 : d % 3 = 2 := by omega
    rw [if_neg h1, if_pos h2, if_neg h1]; rfl

/- --- Prime splitting & inertness in `QuadRing 0` and `QuadRing 1` --- -/

/-- Existence of a primary prime element of norm `p` in `QuadRing 0` for `p ≡ 1 (mod 4)`. -/
private lemma exists_primary0_of_prime {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    ∃ ϖ : QuadRing 0, ϖ.norm = p ∧ isPrimary0 ϖ ∧ ¬ (ϖ ∣ ϖ.conj) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_gt : 1 < p := hp.one_lt
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp]
  let u : (ZMod p)ˣ := g ^ ((p - 1) / 4)
  have hu4 : u ^ 4 = 1 := by
    show (g ^ ((p - 1) / 4)) ^ 4 = 1
    rw [← pow_mul, show (p - 1) / 4 * 4 = p - 1 by omega, ← hord, pow_orderOf_eq_one]
  have hu2_ne : u ^ 2 ≠ 1 := by
    intro h2
    have hdiv : orderOf g ∣ (p - 1) / 4 * 2 := orderOf_dvd_of_pow_eq_one (by simpa [u, ← pow_mul] using h2)
    rw [hord] at hdiv
    have hle := Nat.le_of_dvd (by omega) hdiv
    omega
  have hu2_eq : (u : ZMod p) ^ 2 = -1 := by
    have h0 : ((u : ZMod p) ^ 2 - 1) * ((u : ZMod p) ^ 2 + 1) = 0 := by
      have : (u : ZMod p) ^ 4 = 1 := by rw [← Units.val_pow_eq_pow_val, hu4, Units.val_one]
      linear_combination this
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exfalso; apply hu2_ne; apply Units.ext; simpa [sub_eq_zero] using h1
    · exact eq_neg_of_add_eq_zero_left h1
  let t₀ : ℤ := ((u : ZMod p).val : ℤ)
  have hp_dvd : (p : ℤ) ∣ t₀ ^ 2 + 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast [t₀]
    rw [ZMod.natCast_zmod_val, hu2_eq, neg_add_cancel]
  obtain ⟨d, s, t, hdp, hdt, hst⟩ := exists_bezout (hβ := Or.inl rfl) (p : QuadRing 0) ⟨t₀, 1⟩
  have hdn : d.norm = p := by
    have hdn_dvd : d.norm ∣ p ^ 2 := by
      obtain ⟨c, hc⟩ := hdp
      have := congrArg (norm (β := 0)) hc
      rw [norm_mul (hβ := Or.inl rfl), show ((p : QuadRing 0)).norm = p ^ 2 by
        simpa using norm_intCast (hβ := Or.inl rfl) (p : ℤ)] at this
      exact ⟨c.norm, this⟩
    rw [Nat.dvd_prime_pow hp] at hdn_dvd
    obtain ⟨i, hi2, hi⟩ := hdn_dvd
    interval_cases i
    · exfalso
      have hdu : IsUnit d := (isUnit_iff_norm_eq_one (hβ := Or.inl rfl) d).mpr (by simpa using hi)
      obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hdu
      have hmul : (⟨t₀, -1⟩ : QuadRing 0) = (v * s * ⟨t₀, -1⟩) * (p : QuadRing 0) +
          (v * t) * ((⟨t₀, 1⟩ : QuadRing 0) * ⟨t₀, -1⟩) := by
        calc (⟨t₀, -1⟩ : QuadRing 0) = (v * d) * ⟨t₀, -1⟩ := by rw [mul_comm v d, hv, one_mul]
          _ = v * (s * (p : QuadRing 0) + t * ⟨t₀, 1⟩) * ⟨t₀, -1⟩ := by rw [hst]
          _ = _ := by ring
      have hnorm_t : (⟨t₀, 1⟩ : QuadRing 0) * ⟨t₀, -1⟩ = ((t₀ ^ 2 + 1 : ℤ) : QuadRing 0) := by
        apply QuadRing.ext <;> simp only [QuadRing.mul_re, QuadRing.mul_im, QuadRing.intCast_re, QuadRing.intCast_im,
          Nat.cast_zero] <;> ring
      obtain ⟨k, hk⟩ := hp_dvd
      have hp_dvd_conj : (p : QuadRing 0) ∣ ⟨t₀, -1⟩ := by
        rw [hmul, hnorm_t, hk, Int.cast_mul, Int.cast_natCast]
        exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
      obtain ⟨q, hq⟩ := hp_dvd_conj
      have him := congrArg QuadRing.im hq
      simp only [QuadRing.mul_im, QuadRing.natCast_re, QuadRing.natCast_im, zero_mul, add_zero,
        Nat.cast_zero] at him
      have hp1 : (p : ℤ) ∣ (1 : ℤ) := ⟨-q.im, by linarith⟩
      exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hp1)
    · simpa using hi
    · exfalso
      have hd_eq : (p : QuadRing 0) ∣ ⟨t₀, 1⟩ := by
        obtain ⟨c, hc⟩ := hdp
        have hc1 : c.norm = 1 := by
          have := congrArg (norm (β := 0)) hc
          rw [norm_mul (hβ := Or.inl rfl), hi, show ((p : QuadRing 0)).norm = p ^ 2 by
            simpa using norm_intCast (hβ := Or.inl rfl) (p : ℤ)] at this
          exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (by simpa using this.symm)
        obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp ((isUnit_iff_norm_eq_one (hβ := Or.inl rfl) c).mpr hc1)
        exact dvd_trans ⟨v, by calc d = d * (c * v) := by rw [hv, mul_one]
          _ = (d * c) * v := (mul_assoc _ _ _).symm
          _ = (p : QuadRing 0) * v := by rw [← hc]⟩ hdt
      obtain ⟨q, hq⟩ := hd_eq
      have him := congrArg QuadRing.im hq
      simp only [QuadRing.mul_im, QuadRing.natCast_re, QuadRing.natCast_im, zero_mul, add_zero,
        Nat.cast_zero] at him
      exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp ⟨q.im, him⟩)
  let ϖ := prim0 d
  have hϖn : ϖ.norm = p := by
    dsimp only [ϖ]
    rw [prim0, norm_mul (hβ := Or.inl rfl), QuadRing.norm_conj, unit0_norm, one_mul, hdn]
  have hϖp : isPrimary0 ϖ := isPrimary0_prim0 (by rw [hdn]; omega)
  have hsplit : ¬ (ϖ ∣ ϖ.conj) := by
    rintro ⟨u, hu⟩
    have hu1 : u.norm = 1 := by
      have := congrArg (norm (β := 0)) hu
      rw [QuadRing.norm_conj, norm_mul (hβ := Or.inl rfl), hϖn] at this
      exact Nat.eq_of_mul_eq_mul_left hp.pos (by simpa using this.symm)
    have huc : isPrimary0 (u.conj * ϖ.conj) := by
      have heq : u.conj * ϖ.conj = ϖ := by
        rw [hu, mul_comm ϖ u, ← mul_assoc, mul_comm u.conj u, QuadRing.mul_conj,
          ← norm_cast_int (hβ := Or.inl rfl), hu1]; simp
      rw [heq]; exact hϖp
    have hu_eq : u = 1 := by
      have := unit0_unique hu1 huc
      rwa [unit0_of_isPrimary0 (isPrimary0_conj hϖp)] at this
    subst hu_eq; rw [mul_one] at hu
    have him0 : ϖ.im = 0 := by have := congrArg QuadRing.im hu; simp [conj] at this; omega
    have hsq : ϖ.re.natAbs ^ 2 = p := by
      have hZ := norm_cast_int (hβ := Or.inl rfl) ϖ
      rw [hϖn] at hZ; simp [normZ, qForm, him0] at hZ
      exact Int.ofNat.inj (by simpa [Int.natAbs_sq] using hZ.symm)
    have hdvd : ϖ.re.natAbs ∣ p := ⟨ϖ.re.natAbs, by rw [← hsq, sq]⟩
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | h2
    · rw [h1] at hsq; norm_num at hsq; exact hp.ne_one hsq.symm
    · rw [h2] at hsq; nlinarith [hp.two_le]
  exact ⟨ϖ, hϖn, hϖp, hsplit⟩

/-- Inertness in `QuadRing 0` for `p ≡ 3 (mod 4)`. -/
private lemma inert0_of_prime {p : ℕ} (hp4 : p % 4 = 3) : ∀ z : QuadRing 0, z.norm ≠ p := by
  intro z hzn
  have hZ := norm_cast_int (hβ := Or.inl rfl) z
  rw [hzn] at hZ; simp only [normZ, qForm, Nat.cast_zero, zero_mul, add_zero] at hZ
  have hsq : ∀ t : ℤ, t ^ 2 % 4 = 0 ∨ t ^ 2 % 4 = 1 := fun t => by
    have : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
    rcases this with h | h | h | h <;> rw [sq, Int.mul_emod, h] <;> norm_num
  rcases hsq z.re with h1 | h1 <;> rcases hsq z.im with h2 | h2 <;> omega

/-- Existence of a primary prime element of norm `p` in `QuadRing 1` for `p ≡ 1 (mod 3)`. -/
private lemma exists_primary1_of_prime {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    ∃ ϖ : QuadRing 1, ϖ.norm = p ∧ isPrimary1 ϖ ∧ ¬ (ϖ ∣ ϖ.conj) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_gt : 1 < p := hp.one_lt
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp]
  let u : (ZMod p)ˣ := g ^ ((p - 1) / 3)
  have hu3 : u ^ 3 = 1 := by
    show (g ^ ((p - 1) / 3)) ^ 3 = 1
    rw [← pow_mul, show (p - 1) / 3 * 3 = p - 1 by omega, ← hord, pow_orderOf_eq_one]
  have hu_ne : u ≠ 1 := by
    intro h1
    have hdiv : orderOf g ∣ (p - 1) / 3 := orderOf_dvd_of_pow_eq_one h1
    rw [hord] at hdiv
    have hle := Nat.le_of_dvd (by omega) hdiv
    omega
  have hu_eq : (u : ZMod p) ^ 2 + (u : ZMod p) + 1 = 0 := by
    have h0 : ((u : ZMod p) - 1) * ((u : ZMod p) ^ 2 + (u : ZMod p) + 1) = 0 := by
      have : (u : ZMod p) ^ 3 = 1 := by rw [← Units.val_pow_eq_pow_val, hu3, Units.val_one]
      linear_combination this
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exfalso; apply hu_ne; apply Units.ext; simpa [sub_eq_zero] using h1
    · exact h1
  let t₀ : ℤ := ((u : ZMod p).val : ℤ)
  have hp_dvd : (p : ℤ) ∣ t₀ ^ 2 + t₀ + 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast [t₀]
    rw [ZMod.natCast_zmod_val, hu_eq]
  obtain ⟨d, s, t, hdp, hdt, hst⟩ := exists_bezout (hβ := Or.inr rfl) (p : QuadRing 1) ⟨t₀, 1⟩
  have hdn : d.norm = p := by
    have hdn_dvd : d.norm ∣ p ^ 2 := by
      obtain ⟨c, hc⟩ := hdp
      have := congrArg (norm (β := 1)) hc
      rw [norm_mul (hβ := Or.inr rfl), show ((p : QuadRing 1)).norm = p ^ 2 by
        simpa using norm_intCast (hβ := Or.inr rfl) (p : ℤ)] at this
      exact ⟨c.norm, this⟩
    rw [Nat.dvd_prime_pow hp] at hdn_dvd
    obtain ⟨i, hi2, hi⟩ := hdn_dvd
    interval_cases i
    · exfalso
      have hdu : IsUnit d := (isUnit_iff_norm_eq_one (hβ := Or.inr rfl) d).mpr (by simpa using hi)
      obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hdu
      have hmul : (⟨t₀, 1⟩ : QuadRing 1).conj = (v * s * (⟨t₀, 1⟩ : QuadRing 1).conj) * (p : QuadRing 1) +
          (v * t) * ((⟨t₀, 1⟩ : QuadRing 1) * (⟨t₀, 1⟩ : QuadRing 1).conj) := by
        calc (⟨t₀, 1⟩ : QuadRing 1).conj = (v * d) * (⟨t₀, 1⟩ : QuadRing 1).conj := by rw [mul_comm v d, hv, one_mul]
          _ = v * (s * (p : QuadRing 1) + t * ⟨t₀, 1⟩) * (⟨t₀, 1⟩ : QuadRing 1).conj := by rw [hst]
          _ = _ := by ring
      have hnorm_t : (⟨t₀, 1⟩ : QuadRing 1) * (⟨t₀, 1⟩ : QuadRing 1).conj = ((t₀ ^ 2 + t₀ + 1 : ℤ) : QuadRing 1) := by
        apply QuadRing.ext <;> simp only [QuadRing.mul_re, QuadRing.mul_im, QuadRing.intCast_re, QuadRing.intCast_im,
          conj, Nat.cast_one] <;> ring
      obtain ⟨k, hk⟩ := hp_dvd
      have hp_dvd_conj : (p : QuadRing 1) ∣ (⟨t₀, 1⟩ : QuadRing 1).conj := by
        rw [hmul, hnorm_t, hk, Int.cast_mul, Int.cast_natCast]
        exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
      obtain ⟨q, hq⟩ := hp_dvd_conj
      have him := congrArg QuadRing.im hq
      simp only [conj, QuadRing.mul_im, QuadRing.natCast_re, QuadRing.natCast_im, zero_mul, add_zero,
        Nat.cast_one] at him
      have hp1 : (p : ℤ) ∣ (1 : ℤ) := ⟨-q.im, by linarith⟩
      exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hp1)
    · simpa using hi
    · exfalso
      have hd_eq : (p : QuadRing 1) ∣ ⟨t₀, 1⟩ := by
        obtain ⟨c, hc⟩ := hdp
        have hc1 : c.norm = 1 := by
          have := congrArg (norm (β := 1)) hc
          rw [norm_mul (hβ := Or.inr rfl), hi, show ((p : QuadRing 1)).norm = p ^ 2 by
            simpa using norm_intCast (hβ := Or.inr rfl) (p : ℤ)] at this
          exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (by simpa using this.symm)
        obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp ((isUnit_iff_norm_eq_one (hβ := Or.inr rfl) c).mpr hc1)
        exact dvd_trans ⟨v, by calc d = d * (c * v) := by rw [hv, mul_one]
          _ = (d * c) * v := (mul_assoc _ _ _).symm
          _ = (p : QuadRing 1) * v := by rw [← hc]⟩ hdt
      obtain ⟨q, hq⟩ := hd_eq
      have him := congrArg QuadRing.im hq
      simp only [QuadRing.mul_im, QuadRing.natCast_re, QuadRing.natCast_im, zero_mul, add_zero,
        Nat.cast_one, mul_zero] at him
      exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp ⟨q.im, him⟩)
  let ϖ := prim1 d
  have hϖn : ϖ.norm = p := by
    dsimp only [ϖ]
    rw [prim1, norm_mul (hβ := Or.inr rfl), QuadRing.norm_conj, unit1_norm, one_mul, hdn]
  have hϖp : isPrimary1 ϖ := isPrimary1_prim1 (by rw [hdn]; omega)
  have hsplit : ¬ (ϖ ∣ ϖ.conj) := by
    rintro ⟨u, hu⟩
    have hu1 : u.norm = 1 := by
      have := congrArg (norm (β := 1)) hu
      rw [QuadRing.norm_conj, norm_mul (hβ := Or.inr rfl), hϖn] at this
      exact Nat.eq_of_mul_eq_mul_left hp.pos (by simpa using this.symm)
    have huc : isPrimary1 (u.conj * ϖ.conj) := by
      have heq : u.conj * ϖ.conj = ϖ := by
        rw [hu, mul_comm ϖ u, ← mul_assoc, mul_comm u.conj u, QuadRing.mul_conj,
          ← norm_cast_int (hβ := Or.inr rfl), hu1]; simp
      rw [heq]; exact hϖp
    have hu_eq : u = 1 := by
      have := unit1_unique hu1 huc
      rwa [unit1_of_isPrimary1 (isPrimary1_conj hϖp)] at this
    subst hu_eq; rw [mul_one] at hu
    have him0 : ϖ.im = 0 := by have := congrArg QuadRing.im hu; simp [conj] at this; omega
    have hsq : ϖ.re.natAbs ^ 2 = p := by
      have hZ := norm_cast_int (hβ := Or.inr rfl) ϖ
      rw [hϖn] at hZ; simp [normZ, qForm, him0] at hZ
      exact Int.ofNat.inj (by simpa [Int.natAbs_sq] using hZ.symm)
    have hdvd : ϖ.re.natAbs ∣ p := ⟨ϖ.re.natAbs, by rw [← hsq, sq]⟩
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | h2
    · rw [h1] at hsq; norm_num at hsq; exact hp.ne_one hsq.symm
    · rw [h2] at hsq; nlinarith [hp.two_le]
  exact ⟨ϖ, hϖn, hϖp, hsplit⟩

/-- Inertness in `QuadRing 1` for `p ≡ 2 (mod 3)`. -/
private lemma inert1_of_prime {p : ℕ} (hp3 : p % 3 = 2) : ∀ z : QuadRing 1, z.norm ≠ p := by
  intro z hzn
  have hZ := norm_cast_int (hβ := Or.inr rfl) z
  rw [hzn] at hZ; simp only [normZ, qForm, Nat.cast_one, one_mul] at hZ
  have h4 : 4 * (z.re ^ 2 + z.re * z.im + z.im ^ 2) = (2 * z.re + z.im) ^ 2 + 3 * z.im ^ 2 := by ring
  have hmod : ((2 * z.re + z.im) ^ 2) % 3 = 2 := by omega
  have hsq : ∀ t : ℤ, t ^ 2 % 3 = 0 ∨ t ^ 2 % 3 = 1 := fun t => by
    have : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases this with h | h | h <;> rw [sq, Int.mul_emod, h] <;> norm_num
  rcases hsq (2 * z.re + z.im) with h | h <;> omega

/- --- Unified `modPi` homomorphisms for `β = 0` and `β = 1` --- -/

private lemma quadRing_im_ne_zero_mod_prime {β p : ℕ} (hβ : β = 0 ∨ β = 1) (hp : p.Prime)
    {ϖ : QuadRing β} (hϖn : ϖ.norm = p) : (ϖ.im : ZMod p) ≠ 0 := by
  intro h0
  have hp_im : (p : ℤ) ∣ ϖ.im := (ZMod.intCast_zmod_eq_zero_iff_dvd ϖ.im p).mp h0
  have hZ : ϖ.re ^ 2 + (β : ℤ) * ϖ.re * ϖ.im + ϖ.im ^ 2 = (p : ℤ) := by
    have := norm_cast_int (hβ := hβ) ϖ
    rw [hϖn] at this; simpa [normZ, qForm, mul_assoc] using this.symm
  have hp_re2 : (p : ℤ) ∣ ϖ.re ^ 2 := by
    obtain ⟨k, hk⟩ := hp_im
    refine ⟨1 - (β : ℤ) * ϖ.re * k - (p : ℤ) * k ^ 2, ?_⟩
    linear_combination hZ - ((β : ℤ) * ϖ.re + ϖ.im + (p : ℤ) * k) * hk
  have hp_re : (p : ℤ) ∣ ϖ.re :=
    (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_of_dvd_pow hp_re2
  obtain ⟨a, ha⟩ := hp_re
  obtain ⟨b, hb⟩ := hp_im
  have hp2 : (p : ℤ) ^ 2 ∣ (p : ℤ) := ⟨a ^ 2 + (β : ℤ) * a * b + b ^ 2, by
    linear_combination -hZ + (ϖ.re + (p : ℤ) * a + (β : ℤ) * ϖ.im) * ha +
      ((β : ℤ) * (p : ℤ) * a + ϖ.im + (p : ℤ) * b) * hb⟩
  have : p ^ 2 ∣ p := Int.natCast_dvd_natCast.mp (by simpa using hp2)
  have hle := Nat.le_of_dvd hp.pos this
  nlinarith [hp.two_le]

/-- Canonical ring hom `QuadRing β →+* ZMod p` killing `ϖ` (`ϖ.norm = p`). -/
private noncomputable def modPi {β p : ℕ} (hβ : β = 0 ∨ β = 1) (hp : p.Prime)
    (ϖ : QuadRing β) (hϖn : ϖ.norm = p) : QuadRing β →+* ZMod p := by
  have : Fact p.Prime := ⟨hp⟩
  let r : ZMod p := -(ϖ.re : ZMod p) * (ϖ.im : ZMod p)⁻¹
  have him_ne : (ϖ.im : ZMod p) ≠ 0 := quadRing_im_ne_zero_mod_prime hβ hp hϖn
  have hr_eq : r ^ 2 = (β : ZMod p) * r - 1 := by
    have hZ : (ϖ.re : ZMod p) ^ 2 + (β : ZMod p) * (ϖ.re : ZMod p) * (ϖ.im : ZMod p) +
        (ϖ.im : ZMod p) ^ 2 = 0 := by
      have h1 : ϖ.re ^ 2 + (β : ℤ) * ϖ.re * ϖ.im + ϖ.im ^ 2 = (p : ℤ) := by
        have := norm_cast_int (hβ := hβ) ϖ
        rw [hϖn] at this; simpa [normZ, qForm, mul_assoc] using this.symm
      have h2 := congrArg (Int.cast (R := ZMod p)) h1
      push_cast at h2
      simpa [ZMod.natCast_self] using h2
    dsimp only [r]
    field_simp [him_ne]
    linear_combination hZ
  exact
    { toFun := fun z => (z.re : ZMod p) + (z.im : ZMod p) * r
      map_one' := by simp
      map_mul' := fun z w => by
        simp only [QuadRing.mul_re, QuadRing.mul_im, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast]
        linear_combination (z.im : ZMod p) * (w.im : ZMod p) * (-hr_eq)
      map_zero' := by simp
      map_add' := fun z w => by simp only [QuadRing.add_re, QuadRing.add_im, Int.cast_add]; ring }

private lemma modPi_self {β p : ℕ} (hβ : β = 0 ∨ β = 1) (hp : p.Prime)
    (ϖ : QuadRing β) (hϖn : ϖ.norm = p) : modPi hβ hp ϖ hϖn ϖ = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have him_ne : (ϖ.im : ZMod p) ≠ 0 := quadRing_im_ne_zero_mod_prime hβ hp hϖn
  change (ϖ.re : ZMod p) + (ϖ.im : ZMod p) * (-(ϖ.re : ZMod p) * (ϖ.im : ZMod p)⁻¹) = 0
  field_simp [him_ne]; ring

private lemma dvd_of_modPi_eq_zero {β p : ℕ} (hβ : β = 0 ∨ β = 1) (hp : p.Prime)
    (ϖ : QuadRing β) (hϖn : ϖ.norm = p) {z : QuadRing β} (hz : modPi hβ hp ϖ hϖn z = 0) :
    ϖ ∣ z := by
  have : Fact p.Prime := ⟨hp⟩
  have him_ne : (ϖ.im : ZMod p) ≠ 0 := quadRing_im_ne_zero_mod_prime hβ hp hϖn
  have hrel : (z.re : ZMod p) * (ϖ.im : ZMod p) - (z.im : ZMod p) * (ϖ.re : ZMod p) = 0 := by
    change (z.re : ZMod p) + (z.im : ZMod p) * (-(ϖ.re : ZMod p) * (ϖ.im : ZMod p)⁻¹) = 0 at hz
    have hmul := congrArg (· * (ϖ.im : ZMod p)) hz
    simp only [zero_mul] at hmul
    rw [add_mul, mul_assoc, mul_assoc, inv_mul_cancel₀ him_ne, mul_one] at hmul
    linear_combination hmul
  have hp_im : (p : ℤ) ∣ (z * ϖ.conj).im := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have him : (z * ϖ.conj).im = z.im * ϖ.re - z.re * ϖ.im := by
      simp only [QuadRing.mul_im, conj]; ring
    rw [him]; push_cast; linear_combination -hrel
  have hZ : (z * ϖ.conj).re ^ 2 + (β : ℤ) * (z * ϖ.conj).re * (z * ϖ.conj).im +
      (z * ϖ.conj).im ^ 2 = (z.norm : ℤ) * (p : ℤ) := by
    have h1 := norm_cast_int (hβ := hβ) (z * ϖ.conj)
    rw [QuadRing.norm_mul (hβ := hβ), QuadRing.norm_conj, hϖn, Nat.cast_mul] at h1
    simpa [normZ, qForm, mul_assoc] using h1.symm
  have hp_re2 : (p : ℤ) ∣ (z * ϖ.conj).re ^ 2 := by
    obtain ⟨k, hk⟩ := hp_im
    refine ⟨(z.norm : ℤ) - (β : ℤ) * (z * ϖ.conj).re * k - (p : ℤ) * k ^ 2, ?_⟩
    linear_combination hZ - ((β : ℤ) * (z * ϖ.conj).re + (z * ϖ.conj).im + (p : ℤ) * k) * hk
  have hp_re : (p : ℤ) ∣ (z * ϖ.conj).re :=
    (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_of_dvd_pow hp_re2
  obtain ⟨a, ha⟩ := hp_re
  obtain ⟨b, hb⟩ := hp_im
  refine ⟨⟨a, b⟩, ?_⟩
  have hzc : z * ϖ.conj = (p : QuadRing β) * ⟨a, b⟩ := by
    apply QuadRing.ext
    · simp only [QuadRing.mul_re, QuadRing.natCast_re, QuadRing.natCast_im, zero_mul, sub_zero]; exact ha
    · simp only [QuadRing.mul_im, QuadRing.natCast_re, QuadRing.natCast_im, zero_mul, add_zero, mul_zero]; exact hb
  have hϖc_ne : ϖ.conj ≠ 0 := (norm_pos_iff (hβ := hβ) ϖ.conj).mp (by rw [QuadRing.norm_conj, hϖn]; exact hp.pos)
  have hsub : (z - ϖ * ⟨a, b⟩) * ϖ.conj = 0 := by
    calc (z - ϖ * ⟨a, b⟩) * ϖ.conj = z * ϖ.conj - (ϖ * ϖ.conj) * ⟨a, b⟩ := by ring
      _ = (p : QuadRing β) * ⟨a, b⟩ - (p : QuadRing β) * ⟨a, b⟩ := by
        rw [hzc, QuadRing.mul_conj, ← norm_cast_int (hβ := hβ), hϖn]; rfl
      _ = 0 := sub_self _
  exact sub_eq_zero.mp (((mul_eq_zero_iff (hβ := hβ) _ _).mp hsub).resolve_right hϖc_ne)

/- --- Unified Jacobi sum norm identity (`|J(χ, ψ)|² = p`) --- -/

private lemma sum_pow_zmod_eq_zero {p : ℕ} [Fact p.Prime] {m : ℕ} (hm1 : 1 ≤ m) (hmp : m < p - 1) :
    (∑ x : ZMod p, x ^ m) = 0 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : p.Prime)]
  have hgm_ne : (g : ZMod p) ^ m ≠ 1 := by
    intro h1
    have hdiv : orderOf g ∣ m := orderOf_dvd_of_pow_eq_one (by exact Units.ext (by simpa using h1))
    rw [hord] at hdiv
    exact absurd (Nat.le_of_dvd (by omega) hdiv) (by omega)
  have hshift : (g : ZMod p) ^ m * (∑ x : ZMod p, x ^ m) = ∑ x : ZMod p, x ^ m := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun x _ => (g : ZMod p) * x) (fun _ _ => Finset.mem_univ _)
      (fun x₁ _ x₂ _ h => by exact mul_left_cancel₀ g.ne_zero h)
      (fun y _ => ⟨((g⁻¹ : (ZMod p)ˣ) : ZMod p) * y, Finset.mem_univ _, by
        rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]⟩)
      (fun x _ => by rw [mul_pow])
  have hmul0 : ((g : ZMod p) ^ m - 1) * (∑ x : ZMod p, x ^ m) = 0 := by
    rw [sub_mul, one_mul, hshift, sub_self]
  exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hgm_ne)

/-- Generic Jacobi sum squared-norm identity: for any two nontrivial multiplicative characters
`χ, ψ : ZMod p → ℂ` with `χ * ψ` nontrivial, `J(χ, ψ) * conj(J(χ, ψ)) = p`. -/
private lemma jacobiSum_mul_conj {p : ℕ} [Fact p.Prime] {χ ψ : ZMod p → ℂ}
    (hχ0 : χ 0 = 0) (hψ0 : ψ 0 = 0)
    (hχ1 : χ 1 = 1) (hψ1 : ψ 1 = 1)
    (hχm : ∀ x y, χ (x * y) = χ x * χ y) (hψm : ∀ x y, ψ (x * y) = ψ x * ψ y)
    (hχc : ∀ x ≠ 0, starRingEnd ℂ (χ x) = χ x⁻¹)
    (hψc : ∀ x ≠ 0, starRingEnd ℂ (ψ x) = ψ x⁻¹)
    (hχs : (∑ x : ZMod p, χ x) = 0) (hψs : (∑ x : ZMod p, ψ x) = 0)
    (hχψs : (∑ x : ZMod p, χ x * ψ x) = 0) :
    (∑ x : ZMod p, χ x * ψ (1 - x)) * starRingEnd ℂ (∑ x : ZMod p, χ x * ψ (1 - x)) = (p : ℂ) := by
  have hmul : (∑ x : ZMod p, χ x * ψ (1 - x)) * starRingEnd ℂ (∑ y : ZMod p, χ y * ψ (1 - y)) =
      ∑ y ∈ Finset.univ.filter (fun y : ZMod p => y ≠ 0 ∧ y ≠ 1),
        ∑ x ∈ Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ x ≠ 1),
          χ (x * y⁻¹) * ψ ((1 - x) * (1 - y)⁻¹) := by
    rw [map_sum, Finset.sum_mul_sum]
    have hkill : ∀ s : Finset (ZMod p), (∀ f : ZMod p → ℂ, f 0 = 0 → f 1 = 0 →
        ∑ x : ZMod p, f x = ∑ x ∈ Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ x ≠ 1), f x) := by
      intro _ f hf0 hf1
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hx
      by_cases h0 : x = 0
      · exact h0 ▸ hf0
      · exact (hx h0) ▸ hf1
    rw [Finset.sum_comm]
    rw [hkill Finset.univ (fun y => ∑ x : ZMod p, χ x * ψ (1 - x) * starRingEnd ℂ (χ y * ψ (1 - y)))
      (by simp [hχ0]) (by simp [hψ0])]
    refine Finset.sum_congr rfl fun y hy => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rw [hkill Finset.univ (fun x => χ x * ψ (1 - x) * starRingEnd ℂ (χ y * ψ (1 - y)))
      (by simp [hχ0]) (by simp [hψ0])]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [map_mul, hχc y hy.1, hψc (1 - y) (sub_ne_zero.mpr hy.2.symm), hχm, hψm]
    ring
  rw [hmul]
  -- Reindex `x = t * y` (`t ≠ 0`, `y ≠ 0, 1`, note `(1 - t * y) = 0` when `x = 1` contributes `0`)
  have hreindex : (∑ y ∈ Finset.univ.filter (fun y : ZMod p => y ≠ 0 ∧ y ≠ 1),
        ∑ x ∈ Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ x ≠ 1),
          χ (x * y⁻¹) * ψ ((1 - x) * (1 - y)⁻¹)) =
      ∑ t ∈ Finset.univ.filter (fun t : ZMod p => t ≠ 0),
        χ t * (∑ y ∈ Finset.univ.filter (fun y : ZMod p => y ≠ 0 ∧ y ≠ 1),
          ψ ((1 - t * y) * (1 - y)⁻¹)) := by
    have hinner : ∀ y ∈ Finset.univ.filter (fun y : ZMod p => y ≠ 0 ∧ y ≠ 1),
        (∑ x ∈ Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ x ≠ 1),
          χ (x * y⁻¹) * ψ ((1 - x) * (1 - y)⁻¹)) =
        ∑ t ∈ Finset.univ.filter (fun t : ZMod p => t ≠ 0),
          χ t * ψ ((1 - t * y) * (1 - y)⁻¹) := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have h1 : (∑ x ∈ Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ x ≠ 1),
            χ (x * y⁻¹) * ψ ((1 - x) * (1 - y)⁻¹)) =
          ∑ x ∈ Finset.univ.filter (fun x : ZMod p => x ≠ 0),
            χ (x * y⁻¹) * ψ ((1 - x) * (1 - y)⁻¹) := by
        refine Finset.sum_subset (fun x hx => by simp_all) fun x hx hnx => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hx hnx
        rw [hnx hx, sub_self, zero_mul, hψ0, mul_zero]
      rw [h1]
      refine Finset.sum_bij (fun x _ => x * y⁻¹)
        (fun x hx => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact mul_ne_zero hx (inv_ne_zero hy.1))
        (fun x₁ _ x₂ _ h => by exact mul_right_cancel₀ (inv_ne_zero hy.1) h)
        (fun t ht => ⟨t * y, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact mul_ne_zero ht hy.1,
          by rw [mul_assoc, mul_inv_cancel₀ hy.1, mul_one]⟩)
        (fun x _ => by rw [mul_assoc, inv_mul_cancel₀ hy.1, mul_one])
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => by rw [Finset.mul_sum]
  rw [hreindex]
  -- Evaluate inner sum `S(t) = ∑_{y ≠ 0, 1} ψ((1 - t * y) / (1 - y))`
  have hS : ∀ t : ZMod p, t ≠ 0 →
      (∑ y ∈ Finset.univ.filter (fun y : ZMod p => y ≠ 0 ∧ y ≠ 1),
        ψ ((1 - t * y) * (1 - y)⁻¹)) =
      if t = 1 then ((p : ℂ) - 2) else (-1 - ψ t) := by
    intro t ht0
    by_cases ht1 : t = 1
    · subst ht1
      rw [if_pos rfl]
      have hterm : ∀ y ∈ Finset.univ.filter (fun y : ZMod p => y ≠ 0 ∧ y ≠ 1),
          ψ ((1 - 1 * y) * (1 - y)⁻¹) = 1 := fun y hy => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        rw [one_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hy.2.symm), hψ1]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard_f : (Finset.univ.filter (fun y : ZMod p => y ≠ 0 ∧ y ≠ 1)).card = p - 2 := by
        have h1 : Finset.univ.filter (fun y : ZMod p => y ≠ 0 ∧ y ≠ 1) =
            (Finset.univ : Finset (ZMod p)) \ {0, 1} := by
          ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
            Finset.mem_insert, Finset.mem_singleton, not_or]
        rw [h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card,
          Finset.card_pair (zero_ne_one : (0 : ZMod p) ≠ 1)]
      rw [hcard_f, Nat.cast_sub (Fact.out : p.Prime).two_le]; norm_num
    · rw [if_neg ht1]
      -- Bijection `y ↦ (1 - t * y) / (1 - y)` from `{y ≠ 0, 1}` onto `{w ≠ 1, t}`!
      have hbij : (∑ y ∈ Finset.univ.filter (fun y : ZMod p => y ≠ 0 ∧ y ≠ 1),
            ψ ((1 - t * y) * (1 - y)⁻¹)) =
          ∑ w ∈ Finset.univ.filter (fun w : ZMod p => w ≠ 1 ∧ w ≠ t), ψ w := by
        refine Finset.sum_bij (fun y _ => (1 - t * y) * (1 - y)⁻¹) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          have h1y : (1 - y : ZMod p) ≠ 0 := sub_ne_zero.mpr hy.2.symm
          constructor
          · intro hEq
            have := congrArg (· * (1 - y)) hEq
            rw [inv_mul_cancel_right₀ h1y, one_mul] at this
            have : (t - 1) * y = 0 := by linear_combination -this
            rcases mul_eq_zero.mp this with h | h
            · exact ht1 (sub_eq_zero.mp h)
            · exact hy.1 h
          · intro hEq
            have := congrArg (· * (1 - y)) hEq
            rw [inv_mul_cancel_right₀ h1y] at this
            have : t - 1 = 0 := by linear_combination -this
            exact ht1 (sub_eq_zero.mp this)
        · intro y₁ hy1 y₂ hy2 hEq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
          have h1y1 : (1 - y₁ : ZMod p) ≠ 0 := sub_ne_zero.mpr hy1.2.symm
          have h1y2 : (1 - y₂ : ZMod p) ≠ 0 := sub_ne_zero.mpr hy2.2.symm
          have hcross : (1 - t * y₁) * (1 - y₂) = (1 - t * y₂) * (1 - y₁) := by
            field_simp [h1y1, h1y2] at hEq
            linear_combination hEq
          have : (t - 1) * (y₁ - y₂) = 0 := by linear_combination -hcross
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr ht1))
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          let y : ZMod p := (w - 1) * (w - t)⁻¹
          have hwt : w - t ≠ 0 := sub_ne_zero.mpr hw.2
          have hy0 : y ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hw.1) (inv_ne_zero hwt)
          have hy1 : y ≠ 1 := by
            intro h1
            have := congrArg (· * (w - t)) h1
            rw [inv_mul_cancel_right₀ hwt, one_mul] at this
            exact ht1 (by linear_combination this)
          refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy0, hy1⟩, ?_⟩
          have h1y_eq : 1 - y = (1 - t) * (w - t)⁻¹ := by
            dsimp only [y]
            calc (1 : ZMod p) - (w - 1) * (w - t)⁻¹
                = (w - t) * (w - t)⁻¹ - (w - 1) * (w - t)⁻¹ := by rw [mul_inv_cancel₀ hwt]
              _ = (1 - t) * (w - t)⁻¹ := by rw [← sub_mul]; congr 1; ring
          have hnum_eq : 1 - t * y = w * (1 - t) * (w - t)⁻¹ := by
            dsimp only [y]
            calc (1 : ZMod p) - t * ((w - 1) * (w - t)⁻¹)
                = (w - t) * (w - t)⁻¹ - (t * (w - 1)) * (w - t)⁻¹ := by rw [mul_inv_cancel₀ hwt, mul_assoc]
              _ = w * (1 - t) * (w - t)⁻¹ := by rw [← sub_mul]; congr 1; ring
          rw [hnum_eq, h1y_eq, mul_inv, inv_inv]
          have h1t : (1 - t : ZMod p) ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1)
          field_simp [hwt, h1t]
      rw [hbij]
      have htot : (∑ w : ZMod p, ψ w) = (∑ w ∈ Finset.univ.filter (fun w : ZMod p => w ≠ 1 ∧ w ≠ t), ψ w) +
          ψ 1 + ψ t := by
        have hpart : (Finset.univ : Finset (ZMod p)) =
            (Finset.univ.filter (fun w : ZMod p => w ≠ 1 ∧ w ≠ t)) ∪ {1, t} := by
          ext w; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
            Finset.mem_singleton, true_and]; tauto
        have hdisj : Disjoint (Finset.univ.filter (fun w : ZMod p => w ≠ 1 ∧ w ≠ t)) ({1, t} : Finset (ZMod p)) := by
          rw [Finset.disjoint_right]; intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hw with rfl | rfl <;> simp
        conv_lhs => rw [hpart]
        rw [Finset.sum_union hdisj, Finset.sum_pair (Ne.symm ht1), add_assoc]
      rw [hψs, hψ1] at htot
      linear_combination -htot
  have hsum_final : (∑ t ∈ Finset.univ.filter (fun t : ZMod p => t ≠ 0),
        χ t * (∑ y ∈ Finset.univ.filter (fun y : ZMod p => y ≠ 0 ∧ y ≠ 1),
          ψ ((1 - t * y) * (1 - y)⁻¹))) =
      χ 1 * ((p : ℂ) - 2) + ∑ t ∈ Finset.univ.filter (fun t : ZMod p => t ≠ 0 ∧ t ≠ 1),
        χ t * (-1 - ψ t) := by
    have hsplit : Finset.univ.filter (fun t : ZMod p => t ≠ 0) =
        insert 1 (Finset.univ.filter (fun t : ZMod p => t ≠ 0 ∧ t ≠ 1)) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases h1 : t = 1 <;> simp [h1]
    rw [hsplit, Finset.sum_insert (by simp)]
    rw [hS 1 one_ne_zero, if_pos rfl]
    congr 1
    refine Finset.sum_congr rfl fun t ht => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rw [hS t ht.1, if_neg ht.2]
  rw [hsum_final, hχ1, one_mul]
  have hsum_chi : (∑ t ∈ Finset.univ.filter (fun t : ZMod p => t ≠ 0 ∧ t ≠ 1), χ t) = -1 := by
    have htot : (∑ t : ZMod p, χ t) = (∑ t ∈ Finset.univ.filter (fun t : ZMod p => t ≠ 0 ∧ t ≠ 1), χ t) +
        χ 0 + χ 1 := by
      have hpart : (Finset.univ : Finset (ZMod p)) =
          (Finset.univ.filter (fun t : ZMod p => t ≠ 0 ∧ t ≠ 1)) ∪ {0, 1} := by
        ext t; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
          Finset.mem_singleton, true_and]; tauto
      have hdisj : Disjoint (Finset.univ.filter (fun t : ZMod p => t ≠ 0 ∧ t ≠ 1)) ({0, 1} : Finset (ZMod p)) := by
        rw [Finset.disjoint_right]; intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases ht with rfl | rfl <;> simp
      conv_lhs => rw [hpart]
      rw [Finset.sum_union hdisj, Finset.sum_pair (zero_ne_one : (0 : ZMod p) ≠ 1), add_assoc]
    rw [hχs, hχ0, hχ1] at htot; linear_combination -htot
  have hsum_chipsi : (∑ t ∈ Finset.univ.filter (fun t : ZMod p => t ≠ 0 ∧ t ≠ 1), χ t * ψ t) = -1 := by
    have htot : (∑ t : ZMod p, χ t * ψ t) = (∑ t ∈ Finset.univ.filter (fun t : ZMod p => t ≠ 0 ∧ t ≠ 1), χ t * ψ t) +
        χ 0 * ψ 0 + χ 1 * ψ 1 := by
      have hpart : (Finset.univ : Finset (ZMod p)) =
          (Finset.univ.filter (fun t : ZMod p => t ≠ 0 ∧ t ≠ 1)) ∪ {0, 1} := by
        ext t; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
          Finset.mem_singleton, true_and]; tauto
      have hdisj : Disjoint (Finset.univ.filter (fun t : ZMod p => t ≠ 0 ∧ t ≠ 1)) ({0, 1} : Finset (ZMod p)) := by
        rw [Finset.disjoint_right]; intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases ht with rfl | rfl <;> simp
      conv_lhs => rw [hpart]
      rw [Finset.sum_union hdisj, Finset.sum_pair (zero_ne_one : (0 : ZMod p) ≠ 1), add_assoc]
    rw [hχψs, hχ0, hχ1, hψ1] at htot; linear_combination -htot
  have hexp : (∑ t ∈ Finset.univ.filter (fun t : ZMod p => t ≠ 0 ∧ t ≠ 1), χ t * (-1 - ψ t)) =
      -(∑ t ∈ Finset.univ.filter (fun t : ZMod p => t ≠ 0 ∧ t ≠ 1), χ t) -
      (∑ t ∈ Finset.univ.filter (fun t : ZMod p => t ≠ 0 ∧ t ≠ 1), χ t * ψ t) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => by ring
  rw [hexp, hsum_chi, hsum_chipsi]; ring

/- --- Quadratic character on `ZMod p` --- -/

private noncomputable def chi2Int (p : ℕ) [Fact p.Prime] (x : ZMod p) : ℤ :=
  quadraticChar (ZMod p) x

private lemma chi2Int_zero (p : ℕ) [Fact p.Prime] : chi2Int p 0 = 0 := by
  simp [chi2Int]

private lemma chi2Int_one (p : ℕ) [Fact p.Prime] : chi2Int p 1 = 1 := by
  simp [chi2Int]

private lemma chi2Int_mul (p : ℕ) [Fact p.Prime] (x y : ZMod p) :
    chi2Int p (x * y) = chi2Int p x * chi2Int p y :=
  map_mul (quadraticChar (ZMod p)) x y

private lemma chi2Int_cast_int (p : ℕ) [Fact p.Prime] (a : ℤ) :
    chi2Int p (a : ZMod p) = legendreSym p a := rfl

private lemma chi2Int_eq_pow (p : ℕ) [Fact p.Prime] (x : ZMod p) :
    (chi2Int p x : ZMod p) = x ^ (p / 2) := by
  have h1 : chi2Int p x = legendreSym p (x.val : ℤ) := by
    rw [← chi2Int_cast_int, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [h1, legendreSym.eq_pow, Int.cast_natCast, ZMod.natCast_zmod_val]

private lemma chi2Int_sq_of_ne_zero (p : ℕ) [Fact p.Prime] {x : ZMod p} (hx : x ≠ 0) :
    chi2Int p x ^ 2 = 1 := by
  have hne : ((x.val : ℤ) : ZMod p) ≠ 0 := by simpa [ZMod.natCast_zmod_val] using hx
  have heq : chi2Int p x = legendreSym p (x.val : ℤ) := by
    rw [← chi2Int_cast_int, Int.cast_natCast, ZMod.natCast_zmod_val]
  rcases legendreSym.eq_one_or_neg_one p hne with h | h <;> rw [heq, h] <;> norm_num

private lemma chi2Int_sum_eq_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (∑ x : ZMod p, chi2Int p x) = 0 := by
  have hp : p.Prime := Fact.out
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hng : chi2Int p (g : ZMod p) = -1 := by
    have hsq := chi2Int_sq_of_ne_zero p g.ne_zero
    have hne1 : chi2Int p (g : ZMod p) ≠ 1 := by
      intro h1
      have hpow : (g : ZMod p) ^ (p / 2) = 1 := by rw [← chi2Int_eq_pow, h1]; simp
      have hdiv : orderOf g ∣ p / 2 := orderOf_dvd_of_pow_eq_one (Units.ext (by simpa using hpow))
      rw [hord] at hdiv
      have hp_odd := hp.eq_two_or_odd.resolve_left hp2
      have hp_ge := hp.two_le
      have := Nat.le_of_dvd (by omega) hdiv
      omega
    rcases sq_eq_one_iff.mp hsq with h | h
    · exact absurd h hne1
    · exact h
  have hshift : chi2Int p (g : ZMod p) * (∑ x : ZMod p, chi2Int p x) = ∑ x : ZMod p, chi2Int p x := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun x _ => (g : ZMod p) * x) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => mul_left_cancel₀ g.ne_zero h)
      (fun y _ => ⟨((g⁻¹ : (ZMod p)ˣ) : ZMod p) * y, Finset.mem_univ _, by
        rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]⟩)
      (fun x _ => (chi2Int_mul p _ _).symm)
  rw [hng] at hshift; omega

private lemma card_sq_eq_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (c : ZMod p) :
    ((Finset.univ.filter fun y : ZMod p => y ^ 2 = c).card : ℤ) = 1 + chi2Int p c := by
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2; exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp h2))
  by_cases hc0 : c = 0
  · subst hc0
    have hf : Finset.univ.filter (fun y : ZMod p => y ^ 2 = 0) = {0} := by
      ext y; simp
    rw [hf, Finset.card_singleton, chi2Int_zero]; norm_num
  · rcases eq_or_ne (chi2Int p c) 1 with h1 | hne1
    · have hsq : IsSquare c := by
        have hpow : c ^ (p / 2) = 1 := by rw [← chi2Int_eq_pow, h1]; simp
        exact (ZMod.euler_criterion p hc0).mpr hpow
      obtain ⟨r, hr⟩ := hsq
      have hr0 : r ≠ 0 := fun h => hc0 (by simp [hr, h])
      have hr_neg : r ≠ -r := fun h => by
        have : (2 : ZMod p) * r = 0 := by linear_combination h
        exact hr0 ((mul_eq_zero.mp this).resolve_left h2ne)
      have hf : Finset.univ.filter (fun y : ZMod p => y ^ 2 = c) = {r, -r} := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, hr]
        constructor
        · intro h
          have : (y - r) * (y + r) = 0 := by linear_combination h
          rcases mul_eq_zero.mp this with h' | h'
          · left; exact sub_eq_zero.mp h'
          · right; exact eq_neg_of_add_eq_zero_left h'
        · rintro (rfl | rfl) <;> ring
      rw [hf, Finset.card_pair hr_neg, h1]; norm_num
    · have hneg1 : chi2Int p c = -1 :=
        (sq_eq_one_iff.mp (chi2Int_sq_of_ne_zero p hc0)).resolve_left hne1
      have hf : Finset.univ.filter (fun y : ZMod p => y ^ 2 = c) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        have hpow : c ^ (p / 2) = 1 := (ZMod.euler_criterion p hc0).mp ⟨y, by rw [← sq, hy]⟩
        rw [← chi2Int_eq_pow, hneg1] at hpow
        have : (2 : ZMod p) = 0 := by linear_combination -hpow
        exact h2ne this
      rw [hf, Finset.card_empty, hneg1]; norm_num

private lemma toComplex_injective {β : ℕ} (hβ : β = 0 ∨ β = 1) :
    Function.Injective (toComplex (hβ := hβ)) := by
  intro z w h
  have hDpos : (0 : ℝ) < Real.sqrt (discBeta β) :=
    Real.sqrt_pos.mpr (by rcases hβ with rfl | rfl <;> norm_num [discBeta])
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  simp only [toComplex, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, iotaC,
    Complex.add_re, Complex.add_im, Complex.intCast_re, Complex.intCast_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.natCast_re, Complex.natCast_im, mul_zero, zero_mul,
    sub_zero, zero_add] at hre him
  have him_eq : z.im = w.im := by
    have hmul : ((z.im : ℝ) - (w.im : ℝ)) * (Real.sqrt (discBeta β) / 2) = 0 := by linarith
    have hsub : (z.im : ℝ) - (w.im : ℝ) = 0 := (mul_eq_zero.mp hmul).resolve_right (by positivity)
    exact_mod_cast sub_eq_zero.mp hsub
  have hre_eq : z.re = w.re := by
    rw [him_eq] at hre
    exact_mod_cast (show (z.re : ℝ) = (w.re : ℝ) by linarith)
  exact QuadRing.ext hre_eq him_eq

/- --- Quartic character `chi4Ring` / `chi4` & Jacobi sum `J(χ_4, χ_2) = -ϖ` --- -/

private noncomputable def chi4Ring {p : ℕ} (hp : p.Prime) (_hp4 : p % 4 = 1)
    (ϖ : QuadRing 0) (hϖn : ϖ.norm = p) (x : ZMod p) : QuadRing 0 :=
  have : Fact p.Prime := ⟨hp⟩
  if x = 0 then 0
  else if x ^ ((p - 1) / 4) = 1 then ⟨1, 0⟩
  else if x ^ ((p - 1) / 4) = -1 then ⟨-1, 0⟩
  else if x ^ ((p - 1) / 4) = modPi (Or.inl rfl) hp ϖ hϖn ⟨0, 1⟩ then ⟨0, 1⟩
  else ⟨0, -1⟩

private noncomputable def chi4 {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (ϖ : QuadRing 0) (hϖn : ϖ.norm = p) (x : ZMod p) : ℂ :=
  toComplex (hβ := Or.inl rfl) (chi4Ring hp hp4 ϖ hϖn x)

private lemma modPi_chi4Ring {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (ϖ : QuadRing 0) (hϖn : ϖ.norm = p) (x : ZMod p) :
    modPi (Or.inl rfl) hp ϖ hϖn (chi4Ring hp hp4 ϖ hϖn x) = x ^ ((p - 1) / 4) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_gt := hp.one_lt
  have hqpos : (p - 1) / 4 ≠ 0 := by omega
  by_cases hx : x = 0
  · subst hx; simp [chi4Ring, zero_pow hqpos]
  · set y := x ^ ((p - 1) / 4)
    set j := modPi (Or.inl rfl) hp ϖ hϖn ⟨0, 1⟩
    have hj2 : j ^ 2 = -1 := by
      have h1 : (⟨0, 1⟩ : QuadRing 0) ^ 2 = -1 := by decide
      have := congrArg (modPi (Or.inl rfl) hp ϖ hϖn) h1
      simpa [j] using this
    have hy4 : y ^ 4 = 1 := by
      dsimp only [y]; rw [← pow_mul, show (p - 1) / 4 * 4 = p - 1 by omega]
      exact ZMod.pow_card_sub_one_eq_one hx
    have hy_cases : y = 1 ∨ y = -1 ∨ y = j ∨ y = -j := by
      have hfac : (y - 1) * (y + 1) * (y - j) * (y + j) = 0 := by
        linear_combination hy4 - (y ^ 2 - 1) * hj2
      rcases mul_eq_zero.mp hfac with h1 | h4
      · rcases mul_eq_zero.mp h1 with h2 | h3
        · rcases mul_eq_zero.mp h2 with h | h
          · exact Or.inl (sub_eq_zero.mp h)
          · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h))
        · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h3)))
      · exact Or.inr (Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h4)))
    have hmap1 : modPi (Or.inl rfl) hp ϖ hϖn ⟨1, 0⟩ = 1 := by
      rw [show (⟨1, 0⟩ : QuadRing 0) = 1 from rfl, map_one]
    have hmapn1 : modPi (Or.inl rfl) hp ϖ hϖn ⟨-1, 0⟩ = -1 := by
      rw [show (⟨-1, 0⟩ : QuadRing 0) = -1 from rfl, map_neg, map_one]
    unfold chi4Ring
    rw [if_neg hx]
    rcases hy_cases with h | h | h | h
    · rw [if_pos h, h, hmap1]
    · by_cases h1 : y = 1
      · rw [if_pos h1, h1, hmap1]
      · rw [if_neg h1, if_pos h, h, hmapn1]
    · by_cases h1 : y = 1
      · rw [if_pos h1, h1, hmap1]
      · by_cases h2 : y = -1
        · rw [if_neg h1, if_pos h2, h2, hmapn1]
        · rw [if_neg h1, if_neg h2, if_pos h, h]
    · by_cases h1 : y = 1
      · rw [if_pos h1, h1, hmap1]
      · by_cases h2 : y = -1
        · rw [if_neg h1, if_pos h2, h2, hmapn1]
        · by_cases h3 : y = j
          · rw [if_neg h1, if_neg h2, if_pos h3, h3]
          · rw [if_neg h1, if_neg h2, if_neg h3, h]
            have : (⟨0, -1⟩ : QuadRing 0) = -(⟨0, 1⟩ : QuadRing 0) := by decide
            rw [this, map_neg]

private lemma modPi_unit0_inj {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (ϖ : QuadRing 0) (hϖn : ϖ.norm = p) {u v : QuadRing 0}
    (hu : u ∈ unitFinset 0) (hv : v ∈ unitFinset 0)
    (heq : modPi (Or.inl rfl) hp ϖ hϖn u = modPi (Or.inl rfl) hp ϖ hϖn v) : u = v := by
  have : Fact p.Prime := ⟨hp⟩
  set j := modPi (Or.inl rfl) hp ϖ hϖn ⟨0, 1⟩
  have hj2 : j ^ 2 = -1 := by
    have := congrArg (modPi (Or.inl rfl) hp ϖ hϖn) (show (⟨0, 1⟩ : QuadRing 0) ^ 2 = -1 by decide)
    simpa [j] using this
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hpeq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h2)
    omega
  have h1n1 : (1 : ZMod p) ≠ -1 := fun h => h2ne (by linear_combination h)
  have hjne0 : j ≠ 0 := fun h => one_ne_zero (by linear_combination hj2 - j * h)
  have hjn1 : j ≠ 1 := fun h => h1n1 (by linear_combination -(j + 1) * h + hj2)
  have hjnn1 : j ≠ -1 := fun h => h1n1 (by linear_combination -(j - 1) * h + hj2)
  have hjnneg : j ≠ -j := fun h => h2ne (by
    have : (2 : ZMod p) * j = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).resolve_right hjne0)
  have hneg1 : modPi (Or.inl rfl) hp ϖ hϖn ⟨-1, 0⟩ = -1 := by
    rw [show (⟨-1, 0⟩ : QuadRing 0) = -1 from rfl, map_neg, map_one]
  have hnegj : modPi (Or.inl rfl) hp ϖ hϖn ⟨0, -1⟩ = -j := by
    rw [show (⟨0, -1⟩ : QuadRing 0) = -(⟨0, 1⟩ : QuadRing 0) from by decide, map_neg]
  simp only [unitFinset, ite_true, Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
    simp only [show (⟨1, 0⟩ : QuadRing 0) = 1 from rfl, map_one, hneg1, hnegj] at heq ⊢
  all_goals first | rfl | exact absurd heq h1n1 | exact absurd heq.symm h1n1 |
    exact absurd heq hjn1 | exact absurd heq.symm hjn1 |
    exact absurd heq hjnn1 | exact absurd heq.symm hjnn1 |
    exact absurd heq hjnneg | exact absurd heq.symm hjnneg |
    exact absurd (neg_inj.mp (by simpa using heq)) hjn1 |
    exact absurd (neg_inj.mp (by simpa using heq.symm)) hjn1 |
    exact absurd (neg_inj.mp (by simpa using heq)) hjnn1 |
    exact absurd (neg_inj.mp (by simpa using heq.symm)) hjnn1

private lemma chi4Ring_mem_units {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (ϖ : QuadRing 0) (hϖn : ϖ.norm = p) {x : ZMod p} (hx : x ≠ 0) :
    chi4Ring hp hp4 ϖ hϖn x ∈ unitFinset 0 := by
  unfold chi4Ring; rw [if_neg hx]; split_ifs <;> decide

private lemma chi4Ring_zero {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (ϖ : QuadRing 0) (hϖn : ϖ.norm = p) : chi4Ring hp hp4 ϖ hϖn 0 = 0 := by
  simp [chi4Ring]

private lemma chi4Ring_one {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (ϖ : QuadRing 0) (hϖn : ϖ.norm = p) : chi4Ring hp hp4 ϖ hϖn 1 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  exact modPi_unit0_inj hp hp4 ϖ hϖn (chi4Ring_mem_units hp hp4 ϖ hϖn one_ne_zero)
    (by decide) (by rw [modPi_chi4Ring, one_pow, map_one])

private lemma chi4Ring_mul {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (ϖ : QuadRing 0) (hϖn : ϖ.norm = p) (x y : ZMod p) :
    chi4Ring hp hp4 ϖ hϖn (x * y) = chi4Ring hp hp4 ϖ hϖn x * chi4Ring hp hp4 ϖ hϖn y := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hx : x = 0
  · subst hx; simp [chi4Ring_zero]
  by_cases hy : y = 0
  · subst hy; simp [chi4Ring_zero]
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  have hu1 := chi4Ring_mem_units hp hp4 ϖ hϖn hx
  have hu2 := chi4Ring_mem_units hp hp4 ϖ hϖn hy
  have hum : chi4Ring hp hp4 ϖ hϖn x * chi4Ring hp hp4 ϖ hϖn y ∈ unitFinset 0 := by
    rw [mem_unitFinset_iff (hβ := Or.inl rfl), norm_mul (hβ := Or.inl rfl),
      (mem_unitFinset_iff (hβ := Or.inl rfl) _).mp hu1,
      (mem_unitFinset_iff (hβ := Or.inl rfl) _).mp hu2, mul_one]
  exact modPi_unit0_inj hp hp4 ϖ hϖn (chi4Ring_mem_units hp hp4 ϖ hϖn hxy) hum
    (by rw [modPi_chi4Ring, RingHom.map_mul, modPi_chi4Ring, modPi_chi4Ring, mul_pow])

private lemma chi4Ring_conj_eq_inv {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (ϖ : QuadRing 0) (hϖn : ϖ.norm = p) {x : ZMod p} (hx : x ≠ 0) :
    (chi4Ring hp hp4 ϖ hϖn x).conj = chi4Ring hp hp4 ϖ hϖn x⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  have hu : (chi4Ring hp hp4 ϖ hϖn x).norm = 1 :=
    (mem_unitFinset_iff (hβ := Or.inl rfl) _).mp (chi4Ring_mem_units hp hp4 ϖ hϖn hx)
  have h1 : chi4Ring hp hp4 ϖ hϖn x * (chi4Ring hp hp4 ϖ hϖn x).conj = 1 := by
    rw [QuadRing.mul_conj, ← norm_cast_int (hβ := Or.inl rfl), hu]; rfl
  have h2 : chi4Ring hp hp4 ϖ hϖn x * chi4Ring hp hp4 ϖ hϖn x⁻¹ = 1 := by
    rw [← chi4Ring_mul, mul_inv_cancel₀ hx, chi4Ring_one]
  have hne : chi4Ring hp hp4 ϖ hϖn x ≠ 0 := (norm_pos_iff (hβ := Or.inl rfl) _).mp (by omega)
  have hsub : chi4Ring hp hp4 ϖ hϖn x * ((chi4Ring hp hp4 ϖ hϖn x).conj - chi4Ring hp hp4 ϖ hϖn x⁻¹) = 0 := by
    rw [mul_sub, h1, h2, sub_self]
  exact sub_eq_zero.mp (((mul_eq_zero_iff (hβ := Or.inl rfl) _ _).mp hsub).resolve_left hne)

private lemma chi4Ring_sq {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (ϖ : QuadRing 0) (hϖn : ϖ.norm = p) (x : ZMod p) :
    chi4Ring hp hp4 ϖ hϖn x ^ 2 = ((@chi2Int p ⟨hp⟩ x : ℤ) : QuadRing 0) := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hx : x = 0
  · subst hx; simp [chi4Ring_zero, chi2Int_zero]
  have hu := chi4Ring_mem_units hp hp4 ϖ hϖn hx
  have hu2 : chi4Ring hp hp4 ϖ hϖn x ^ 2 ∈ unitFinset 0 := by
    rw [sq, mem_unitFinset_iff (hβ := Or.inl rfl), norm_mul (hβ := Or.inl rfl),
      (mem_unitFinset_iff (hβ := Or.inl rfl) _).mp hu, mul_one]
  have hc2 : ((chi2Int p x : ℤ) : QuadRing 0) ∈ unitFinset 0 := by
    rcases sq_eq_one_iff.mp (chi2Int_sq_of_ne_zero p hx) with h | h <;> rw [h] <;> decide
  refine modPi_unit0_inj hp hp4 ϖ hϖn hu2 hc2 ?_
  rw [map_pow, modPi_chi4Ring, ← pow_mul, show (p - 1) / 4 * 2 = p / 2 by omega,
    ← chi2Int_eq_pow, map_intCast]

private lemma chi4Ring_neg_one {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (ϖ : QuadRing 0) (hϖn : ϖ.norm = p) (hϖp : isPrimary0 ϖ) :
    chi4Ring hp hp4 ϖ hϖn (-1) = ((-1 : ℤ) ^ (ϖ.im / 2).natAbs : QuadRing 0) := by
  have : Fact p.Prime := ⟨hp⟩
  have hpar : (p - 1) / 4 % 2 = (ϖ.im / 2).natAbs % 2 := by
    have hZ : ϖ.re ^ 2 + ϖ.im ^ 2 = (p : ℤ) := by
      have := norm_cast_int (hβ := Or.inl rfl) ϖ
      rw [hϖn] at this; simpa [normZ, qForm] using this.symm
    rcases hϖp with ⟨hre, him, _⟩
    have ha8 : (ϖ.re ^ 2 - 1) % 8 = 0 := by
      have hrem : ϖ.re % 4 = 1 ∨ ϖ.re % 4 = 3 := by omega
      rcases hrem with h | h
      · obtain ⟨q, hq⟩ : ∃ q, ϖ.re = 4 * q + 1 := ⟨ϖ.re / 4, by omega⟩
        rw [hq]; have : (4 * q + 1) ^ 2 - 1 = 8 * (2 * q ^ 2 + q) := by ring
        rw [this]; omega
      · obtain ⟨q, hq⟩ : ∃ q, ϖ.re = 4 * q + 3 := ⟨ϖ.re / 4, by omega⟩
        rw [hq]; have : (4 * q + 3) ^ 2 - 1 = 8 * (2 * q ^ 2 + 3 * q + 1) := by ring
        rw [this]; omega
    set k := ϖ.im / 2
    have hb : ϖ.im = 2 * k := by omega
    have hdiv : ((p - 1) / 4 : ℤ) = (ϖ.re ^ 2 - 1) / 4 + k ^ 2 := by
      have : (p : ℤ) - 1 = (ϖ.re ^ 2 - 1) + 4 * k ^ 2 := by rw [← hZ, hb]; ring
      omega
    have hk2 : k ^ 2 % 2 = k % 2 := by
      have : k % 2 = 0 ∨ k % 2 = 1 := Int.emod_two_eq_zero_or_one k
      rcases this with h | h <;> rw [sq, Int.mul_emod, h] <;> norm_num
    have hnat : (k.natAbs : ℤ) % 2 = k % 2 := by
      rcases Int.natAbs_eq k with h | h <;> omega
    omega
  refine modPi_unit0_inj hp hp4 ϖ hϖn (chi4Ring_mem_units hp hp4 ϖ hϖn (show (-1 : ZMod p) ≠ 0 by simp)) ?_ ?_
  · rcases Nat.even_or_odd (ϖ.im / 2).natAbs with ⟨t, ht⟩ | ⟨t, ht⟩
    · rw [ht, show t + t = 2 * t by omega, pow_mul]; norm_num; decide
    · rw [ht, pow_succ, pow_mul]; norm_num; decide
  · rw [modPi_chi4Ring, map_pow, map_intCast]
    rcases Nat.even_or_odd ((p - 1) / 4) with ⟨t, ht⟩ | ⟨t, ht⟩
    · have hev : Even (ϖ.im / 2).natAbs := Nat.even_iff.mpr (by omega)
      rw [ht, show t + t = 2 * t by omega, pow_mul, neg_one_sq, one_pow]
      simp [Int.cast_neg, Int.cast_one, hev.neg_one_pow]
    · have hodd : Odd (ϖ.im / 2).natAbs := Nat.odd_iff.mpr (by omega)
      rw [ht, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
      simp [Int.cast_neg, Int.cast_one, hodd.neg_one_pow]

private lemma chi4_sum_eq_zero {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    (ϖ : QuadRing 0) (hϖn : ϖ.norm = p) :
    (∑ x : ZMod p, chi4 (Fact.out : p.Prime) hp4 ϖ hϖn x) = 0 := by
  have hp : p.Prime := Fact.out
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hne1 : chi4 hp hp4 ϖ hϖn (g : ZMod p) ≠ 1 := by
    intro h1
    have hR : chi4Ring hp hp4 ϖ hϖn (g : ZMod p) = 1 :=
      toComplex_injective (Or.inl rfl) (by simpa [chi4] using h1)
    have hpow : (g : ZMod p) ^ ((p - 1) / 4) = 1 := by
      rw [← modPi_chi4Ring hp hp4 ϖ hϖn, hR, map_one]
    have hdiv : orderOf g ∣ (p - 1) / 4 := orderOf_dvd_of_pow_eq_one (Units.ext (by simpa using hpow))
    rw [hord] at hdiv; have hp_gt := hp.one_lt; exact absurd (Nat.le_of_dvd (by omega) hdiv) (by omega)
  have hshift : chi4 hp hp4 ϖ hϖn (g : ZMod p) * (∑ x : ZMod p, chi4 hp hp4 ϖ hϖn x) =
      ∑ x : ZMod p, chi4 hp hp4 ϖ hϖn x := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun x _ => (g : ZMod p) * x) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => mul_left_cancel₀ g.ne_zero h)
      (fun y _ => ⟨((g⁻¹ : (ZMod p)ˣ) : ZMod p) * y, Finset.mem_univ _, by
        rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]⟩)
      (fun x _ => by simp only [chi4, chi4Ring_mul, RingHom.map_mul])
  have h0 : (chi4 hp hp4 ϖ hϖn (g : ZMod p) - 1) * (∑ x : ZMod p, chi4 hp hp4 ϖ hϖn x) = 0 := by
    linear_combination hshift
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne1)

/-- **Jacobi sum evaluation `J(χ_4, χ_2) = -ϖ` in `QuadRing 0`** (for primary `ϖ` of norm `p ≡ 1 mod 4`). -/
private lemma jacobi42_ring_eq_neg {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    (ϖ : QuadRing 0) (hϖn : ϖ.norm = p) (hϖp : isPrimary0 ϖ) :
    (∑ x : ZMod p, chi4Ring (Fact.out : p.Prime) hp4 ϖ hϖn x * ((chi2Int p (1 - x) : ℤ) : QuadRing 0)) = -ϖ := by
  have hp : p.Prime := Fact.out
  have hp_gt := hp.one_lt
  set J : QuadRing 0 := ∑ x : ZMod p, chi4Ring hp hp4 ϖ hϖn x * ((chi2Int p (1 - x) : ℤ) : QuadRing 0)
  -- Step 1: `J.norm = p` via `jacobiSum_mul_conj`
  have hJnorm : J.norm = p := by
    have hC : toComplex (hβ := Or.inl rfl) J * starRingEnd ℂ (toComplex (hβ := Or.inl rfl) J) = (p : ℂ) := by
      have hJeq : toComplex (hβ := Or.inl rfl) J =
          ∑ x : ZMod p, chi4 hp hp4 ϖ hϖn x * (chi2Int p (1 - x) : ℂ) := by
        simp only [J, map_sum, RingHom.map_mul, map_intCast, chi4]
      rw [hJeq]
      refine jacobiSum_mul_conj (χ := chi4 hp hp4 ϖ hϖn) (ψ := fun x => (chi2Int p x : ℂ))
        (by simp [chi4, chi4Ring_zero]) (by simp [chi2Int_zero])
        (by simp [chi4, chi4Ring_one]) (by simp [chi2Int_one])
        (fun x y => by simp [chi4, chi4Ring_mul, RingHom.map_mul])
        (fun x y => by simp [chi2Int_mul])
        (fun x hx => by rw [chi4, ← toComplex_conj, chi4Ring_conj_eq_inv hp hp4 ϖ hϖn hx]; rfl)
        (fun x hx => by
          rw [map_intCast]
          have h1 : chi2Int p x * chi2Int p x⁻¹ = 1 := by rw [← chi2Int_mul, mul_inv_cancel₀ hx, chi2Int_one]
          have h2 : chi2Int p x ^ 2 = 1 := chi2Int_sq_of_ne_zero p hx
          have h3 : chi2Int p x = chi2Int p x⁻¹ := by
            rcases sq_eq_one_iff.mp h2 with h | h <;> rw [h] at h1 ⊢ <;> linarith
          exact_mod_cast h3)
        (chi4_sum_eq_zero hp4 ϖ hϖn)
        (by exact_mod_cast chi2Int_sum_eq_zero p (by omega))
        ?_
      -- Show `∑ x, chi4 x * chi2 x = 0` (`chi4 * chi2 = conj ∘ chi4`)
      have heq : (∑ x : ZMod p, chi4 hp hp4 ϖ hϖn x * (chi2Int p x : ℂ)) =
          starRingEnd ℂ (∑ x : ZMod p, chi4 hp hp4 ϖ hϖn x) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x = 0
        · subst hx; simp [chi4, chi4Ring_zero, chi2Int_zero]
        · have h3 : chi4Ring hp hp4 ϖ hϖn x * ((chi2Int p x : ℤ) : QuadRing 0) =
              (chi4Ring hp hp4 ϖ hϖn x).conj := by
            rw [← chi4Ring_sq hp hp4 ϖ hϖn x]
            have hmem := chi4Ring_mem_units hp hp4 ϖ hϖn hx
            simp only [unitFinset, ite_true, Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h | h | h | h <;> rw [h] <;> decide
          have := congrArg (toComplex (hβ := Or.inl rfl)) h3
          simpa [chi4, RingHom.map_mul, map_intCast, toComplex_conj] using this
      rw [heq, chi4_sum_eq_zero hp4 ϖ hϖn, map_zero]
    have hnormC : toComplex (hβ := Or.inl rfl) J * starRingEnd ℂ (toComplex (hβ := Or.inl rfl) J) =
        (J.norm : ℂ) := by
      rw [← toComplex_conj, ← RingHom.map_mul, QuadRing.mul_conj, ← norm_cast_int (hβ := Or.inl rfl),
        map_intCast, Int.cast_natCast]
    rw [hnormC] at hC
    exact Nat.cast_inj.mp hC
  -- Step 2: `ϖ ∣ J` via `modPi` + binomial expansion
  have hϖ_dvd : ϖ ∣ J := by
    refine dvd_of_modPi_eq_zero (Or.inl rfl) hp ϖ hϖn ?_
    simp only [J, map_sum, RingHom.map_mul, modPi_chi4Ring, map_intCast, chi2Int_eq_pow]
    have hexp : ∀ x : ZMod p, (1 - x) ^ (p / 2) =
        ∑ k ∈ Finset.range (p / 2 + 1), (Nat.choose (p / 2) k : ZMod p) * (-1 : ZMod p) ^ k * x ^ k := by
      intro x
      rw [sub_eq_add_neg, add_comm, add_pow]
      refine Finset.sum_congr rfl fun k _ => by rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]; ring
    simp_rw [hexp, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk_le : k ≤ p / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpull : (∑ x : ZMod p, x ^ ((p - 1) / 4) * ((Nat.choose (p / 2) k : ZMod p) * (-1 : ZMod p) ^ k * x ^ k)) =
        ((Nat.choose (p / 2) k : ZMod p) * (-1 : ZMod p) ^ k) * ∑ x : ZMod p, x ^ ((p - 1) / 4 + k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by rw [pow_add]; ring
    rw [hpull, sum_pow_zmod_eq_zero (by omega) (by omega), mul_zero]
  -- Step 3: `⟨2, 2⟩ ∣ (J + 1)`, hence `isPrimary0 (-J)`!
  have hprim_negJ : isPrimary0 (-J) := by
    have hdvd_term : ∀ x : ZMod p, x ≠ 0 → x ≠ 1 →
        (⟨2, 2⟩ : QuadRing 0) ∣
          (chi4Ring hp hp4 ϖ hϖn x - 1) * (((chi2Int p (1 - x) : ℤ) : QuadRing 0) - 1) := by
      intro x hx0 hx1
      have h1 : (⟨1, 1⟩ : QuadRing 0) ∣ (chi4Ring hp hp4 ϖ hϖn x - 1) := by
        have hm := chi4Ring_mem_units hp hp4 ϖ hϖn hx0
        simp only [unitFinset, ite_true, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h | h <;> rw [h]
        · exact ⟨0, by decide⟩
        · exact ⟨⟨-1, 1⟩, by decide⟩
        · exact ⟨⟨0, 1⟩, by decide⟩
        · exact ⟨⟨-1, 0⟩, by decide⟩
      have h2 : (⟨2, 0⟩ : QuadRing 0) ∣ (((chi2Int p (1 - x) : ℤ) : QuadRing 0) - 1) := by
        rcases sq_eq_one_iff.mp (chi2Int_sq_of_ne_zero p (sub_ne_zero.mpr hx1.symm)) with h | h <;> rw [h]
        · exact ⟨0, by decide⟩
        · exact ⟨⟨-1, 0⟩, by decide⟩
      obtain ⟨c1, hc1⟩ := h1; obtain ⟨c2, hc2⟩ := h2
      refine ⟨c1 * c2, ?_⟩
      rw [hc1, hc2]
      calc (⟨1, 1⟩ : QuadRing 0) * c1 * (⟨2, 0⟩ * c2) = (⟨1, 1⟩ * ⟨2, 0⟩) * (c1 * c2) := by ring
        _ = ⟨2, 2⟩ * (c1 * c2) := by congr 1
    have hsum_dvd : (⟨2, 2⟩ : QuadRing 0) ∣
        ∑ x ∈ Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ x ≠ 1),
          (chi4Ring hp hp4 ϖ hϖn x - 1) * (((chi2Int p (1 - x) : ℤ) : QuadRing 0) - 1) :=
      Finset.dvd_sum fun x hx => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact hdvd_term x hx.1 hx.2
    -- Evaluate the sum `= J + p`
    have hS1 : (∑ x ∈ Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ x ≠ 1), chi4Ring hp hp4 ϖ hϖn x) = -1 := by
      have htot : (∑ x : ZMod p, chi4Ring hp hp4 ϖ hϖn x) = 0 :=
        toComplex_injective (Or.inl rfl) (by rw [map_sum, map_zero]; exact chi4_sum_eq_zero hp4 ϖ hϖn)
      have hpart : (Finset.univ : Finset (ZMod p)) =
          (Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ x ≠ 1)) ∪ {0, 1} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
          Finset.mem_singleton, true_and]; tauto
      have hdisj : Disjoint (Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ x ≠ 1)) ({0, 1} : Finset (ZMod p)) := by
        rw [Finset.disjoint_right]; intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hx with rfl | rfl <;> simp
      rw [hpart, Finset.sum_union hdisj, Finset.sum_pair (zero_ne_one : (0 : ZMod p) ≠ 1),
        chi4Ring_zero, chi4Ring_one, zero_add] at htot
      exact eq_neg_of_add_eq_zero_left htot
    have hS2 : (∑ x ∈ Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ x ≠ 1),
        ((chi2Int p (1 - x) : ℤ) : QuadRing 0)) = -1 := by
      have htot : (∑ x : ZMod p, ((chi2Int p (1 - x) : ℤ) : QuadRing 0)) = 0 := by
        have hbij : (∑ x : ZMod p, chi2Int p (1 - x)) = ∑ y : ZMod p, chi2Int p y :=
          Finset.sum_bij (fun x _ => 1 - x) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => by linear_combination -h)
            (fun y _ => ⟨1 - y, Finset.mem_univ _, by ring⟩) (fun _ _ => rfl)
        rw [← Int.cast_sum, hbij, chi2Int_sum_eq_zero p (by omega), Int.cast_zero]
      have hpart : (Finset.univ : Finset (ZMod p)) =
          (Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ x ≠ 1)) ∪ {0, 1} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
          Finset.mem_singleton, true_and]; tauto
      have hdisj : Disjoint (Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ x ≠ 1)) ({0, 1} : Finset (ZMod p)) := by
        rw [Finset.disjoint_right]; intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hx with rfl | rfl <;> simp
      rw [hpart, Finset.sum_union hdisj, Finset.sum_pair (zero_ne_one : (0 : ZMod p) ≠ 1),
        sub_zero, sub_self, chi2Int_one, chi2Int_zero, Int.cast_one, Int.cast_zero, add_zero] at htot
      exact eq_neg_of_add_eq_zero_left htot
    have hSJ : (∑ x ∈ Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ x ≠ 1),
        chi4Ring hp hp4 ϖ hϖn x * ((chi2Int p (1 - x) : ℤ) : QuadRing 0)) = J := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hx
      by_cases h0 : x = 0
      · subst h0; simp [chi4Ring_zero]
      · rw [hx h0, sub_self, chi2Int_zero, Int.cast_zero, mul_zero]
    have hcard_f : (Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ x ≠ 1)).card = p - 2 := by
      have h1 : Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ x ≠ 1) =
          (Finset.univ : Finset (ZMod p)) \ {0, 1} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Finset.mem_insert, Finset.mem_singleton, not_or]
      rw [h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card,
        Finset.card_pair (zero_ne_one : (0 : ZMod p) ≠ 1)]
    have hexpand : (∑ x ∈ Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ x ≠ 1),
        (chi4Ring hp hp4 ϖ hϖn x - 1) * (((chi2Int p (1 - x) : ℤ) : QuadRing 0) - 1)) =
        J + (p : QuadRing 0) := by
      have h1 : ∀ x : ZMod p, (chi4Ring hp hp4 ϖ hϖn x - 1) * (((chi2Int p (1 - x) : ℤ) : QuadRing 0) - 1) =
          chi4Ring hp hp4 ϖ hϖn x * ((chi2Int p (1 - x) : ℤ) : QuadRing 0) -
          chi4Ring hp hp4 ϖ hϖn x - ((chi2Int p (1 - x) : ℤ) : QuadRing 0) + 1 := fun _ => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, hSJ, hS1, hS2, Finset.sum_const,
        hcard_f, nsmul_eq_mul, mul_one]
      have hp2 : ((p - 2 : ℕ) : QuadRing 0) + 2 = (p : QuadRing 0) := by
        rw [show (2 : QuadRing 0) = ((2 : ℕ) : QuadRing 0) by rfl, ← Nat.cast_add, Nat.sub_add_cancel hp.two_le]
      linear_combination hp2
    rw [hexpand] at hsum_dvd
    have hp1_dvd : (⟨2, 2⟩ : QuadRing 0) ∣ ((p : QuadRing 0) - 1) := by
      have h4 : (4 : QuadRing 0) ∣ ((p : QuadRing 0) - 1) := by
        refine ⟨(((p - 1) / 4 : ℕ) : QuadRing 0), ?_⟩
        rw [show (4 : QuadRing 0) = ((4 : ℕ) : QuadRing 0) by rfl, ← Nat.cast_mul,
          show 4 * ((p - 1) / 4) = p - 1 by omega, Nat.cast_sub hp.one_le, Nat.cast_one]
      exact dvd_trans ⟨⟨1, -1⟩, by decide⟩ h4
    have hJ1 : (⟨2, 2⟩ : QuadRing 0) ∣ (J + 1) := by
      have : J + 1 = (J + (p : QuadRing 0)) - ((p : QuadRing 0) - 1) := by ring
      rw [this]; exact dvd_sub hsum_dvd hp1_dvd
    obtain ⟨c, hc⟩ := hJ1
    have hre := congrArg QuadRing.re hc
    have him := congrArg QuadRing.im hc
    simp only [QuadRing.add_re, QuadRing.add_im, QuadRing.one_re, QuadRing.one_im,
      QuadRing.mul_re, QuadRing.mul_im, Nat.cast_zero, zero_mul, add_zero] at hre him
    refine ⟨?_, ?_, ?_⟩
    · change (-J.re) % 2 = 1; omega
    · change (-J.im) % 2 = 0; omega
    · change (-J.re + -J.im) % 4 = 1; omega
  -- Step 4: Conclude `J = -ϖ` by uniqueness of primary associates!
  obtain ⟨u, hu⟩ := hϖ_dvd
  have hu1 : u.norm = 1 := by
    have := congrArg (norm (β := 0)) hu
    rw [hJnorm, norm_mul (hβ := Or.inl rfl), hϖn] at this
    exact Nat.eq_of_mul_eq_mul_left hp.pos (by simpa using this.symm)
  have hneg_u : (-u).norm = 1 := by
    rw [show -u = (-1 : QuadRing 0) * u by ring, norm_mul (hβ := Or.inl rfl),
      show ((-1 : QuadRing 0)).norm = 1 by decide, one_mul, hu1]
  have hprim_eq : (-u).conj * (-J) = ϖ := by
    have hmul1 : (-u).conj * (-u) = 1 := by
      rw [mul_comm (-u).conj (-u), QuadRing.mul_conj, ← norm_cast_int (hβ := Or.inl rfl), hneg_u]; rfl
    calc (-u).conj * (-J) = (-u).conj * ((-u) * ϖ) := by rw [hu]; ring
      _ = ((-u).conj * (-u)) * ϖ := (mul_assoc _ _ _).symm
      _ = ϖ := by rw [hmul1, one_mul]
  have hu_eq : -u = 1 := by
    have h1 := unit0_unique hneg_u (hprim_eq ▸ hϖp)
    rwa [unit0_of_isPrimary0 hprim_negJ] at h1
  have hu_neg1 : u = -1 := by linear_combination -hu_eq
  calc J = ϖ * u := hu
    _ = -ϖ := by rw [hu_neg1]; ring

/-- Point-count formula for `y² = x³ + A x` over `ZMod p` (`p` odd prime, `p ∤ A`):
`-∑_{x : ZMod p} χ_2(x³ + A x) = (chi4 ϖ (-A))⁻¹ * toComplex ϖ + chi4 ϖ (-A) * toComplex ϖ.conj`
when `p ≡ 1 (mod 4)`, and `0` when `p ≡ 3 (mod 4)`. -/
private lemma ap_curveA_inert {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) (A : ℤ) :
    (∑ x : ZMod p, chi2Int p (x ^ 3 + (A : ZMod p) * x)) = 0 := by
  have hneg1 : chi2Int p (-1) = -1 := by
    rw [show (-1 : ZMod p) = ((-1 : ℤ) : ZMod p) by simp, chi2Int_cast_int,
      legendreSym.at_neg_one (by omega : p ≠ 2), ZMod.χ₄_nat_mod_four, hp4]; decide
  have hS : -(∑ x : ZMod p, chi2Int p (x ^ 3 + (A : ZMod p) * x)) =
      ∑ x : ZMod p, chi2Int p (x ^ 3 + (A : ZMod p) * x) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun x _ => -x) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => neg_inj.mp h) (fun y _ => ⟨-y, Finset.mem_univ _, neg_neg y⟩)
      (fun x _ => ?_)
    have : (-x) ^ 3 + (A : ZMod p) * (-x) = (-1) * (x ^ 3 + (A : ZMod p) * x) := by ring
    rw [this, chi2Int_mul, hneg1]; ring
  omega

private lemma ap_curveA_split {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    (ϖ : QuadRing 0) (hϖn : ϖ.norm = p) (hϖp : isPrimary0 ϖ) {A : ℤ} (hAp : ¬ ((p : ℤ) ∣ A)) :
    (-(∑ x : ZMod p, ((chi2Int p (x ^ 3 + (A : ZMod p) * x) : ℤ) : ℂ))) =
      (chi4 (Fact.out : p.Prime) hp4 ϖ hϖn (-A : ZMod p))⁻¹ * toComplex (hβ := Or.inl rfl) ϖ +
      chi4 (Fact.out : p.Prime) hp4 ϖ hϖn (-A : ZMod p) * toComplex (hβ := Or.inl rfl) ϖ.conj := by
  have hp : p.Prime := Fact.out
  have hA_ne : (A : ZMod p) ≠ 0 := fun h => hAp ((ZMod.intCast_zmod_eq_zero_iff_dvd A p).mp h)
  have hnegA_ne : (-A : ZMod p) ≠ 0 := neg_ne_zero.mpr hA_ne
  have hchi2_neg1 : chi2Int p (-1) = 1 := by
    rw [show (-1 : ZMod p) = ((-1 : ℤ) : ZMod p) by simp, chi2Int_cast_int,
      legendreSym.at_neg_one (by omega : p ≠ 2), ZMod.χ₄_nat_mod_four, hp4]; decide
  -- Express `∑_x χ_2(x³ + A x) = ∑_u (χ_4(u) + conj(χ_4(u))) * χ_2(u + A)`
  have hstep1 : (∑ x : ZMod p, (chi2Int p (x ^ 3 + (A : ZMod p) * x) : ℂ)) =
      ∑ u : ZMod p, (chi4 hp hp4 ϖ hϖn u + starRingEnd ℂ (chi4 hp hp4 ϖ hϖn u)) *
        (chi2Int p (u + (A : ZMod p)) : ℂ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : ZMod p => x ^ 2) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu0 : u = 0
    · subst hu0
      have hf : Finset.univ.filter (fun x : ZMod p => x ^ 2 = 0) = {0} := by ext x; simp
      rw [hf, Finset.sum_singleton]; simp [chi2Int_zero, chi4, chi4Ring_zero]
    · have hterm : ∀ x ∈ Finset.univ.filter (fun x : ZMod p => x ^ 2 = u),
          (chi2Int p (x ^ 3 + (A : ZMod p) * x) : ℂ) =
          chi4 hp hp4 ϖ hϖn u * (chi2Int p (u + (A : ZMod p)) : ℂ) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hfac : x ^ 3 + (A : ZMod p) * x = x * (u + (A : ZMod p)) := by rw [← hx]; ring
        rw [hfac, chi2Int_mul, Int.cast_mul]
        congr 1
        have : chi4 hp hp4 ϖ hϖn u = (chi2Int p x : ℂ) := by
          rw [← hx, chi4, sq, chi4Ring_mul, ← sq, chi4Ring_sq, map_intCast]
        exact this.symm
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
        ← Int.cast_natCast, card_sq_eq_zmod (by omega : p ≠ 2) u, Int.cast_add, Int.cast_one]
      have hconj : (chi2Int p u : ℂ) * chi4 hp hp4 ϖ hϖn u = starRingEnd ℂ (chi4 hp hp4 ϖ hϖn u) := by
        have h3 : ((chi2Int p u : ℤ) : QuadRing 0) * chi4Ring hp hp4 ϖ hϖn u =
            (chi4Ring hp hp4 ϖ hϖn u).conj := by
          rw [← chi4Ring_sq hp hp4 ϖ hϖn u]
          have hmem := chi4Ring_mem_units hp hp4 ϖ hϖn hu0
          simp only [unitFinset, ite_true, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h | h | h <;> rw [h] <;> decide
        have := congrArg (toComplex (hβ := Or.inl rfl)) h3
        simpa [chi4, RingHom.map_mul, map_intCast, toComplex_conj] using this
      linear_combination hconj * (chi2Int p (u + (A : ZMod p)) : ℂ)
  -- Substitute `u = (-A) * t`
  have hchi4_inv : (chi4 hp hp4 ϖ hϖn (-A : ZMod p))⁻¹ =
      starRingEnd ℂ (chi4 hp hp4 ϖ hϖn (-A : ZMod p)) := by
    have hu : (chi4Ring hp hp4 ϖ hϖn (-A : ZMod p)).norm = 1 :=
      (mem_unitFinset_iff (hβ := Or.inl rfl) _).mp (chi4Ring_mem_units hp hp4 ϖ hϖn hnegA_ne)
    have hmul1 : chi4 hp hp4 ϖ hϖn (-A : ZMod p) * starRingEnd ℂ (chi4 hp hp4 ϖ hϖn (-A : ZMod p)) = 1 := by
      rw [chi4, ← toComplex_conj, ← RingHom.map_mul, QuadRing.mul_conj,
        ← norm_cast_int (hβ := Or.inl rfl), hu]; simp
    exact (eq_inv_of_mul_eq_one_right hmul1).symm
  have hchi2A : (chi2Int p (A : ZMod p) : ℂ) = chi4 hp hp4 ϖ hϖn (-A : ZMod p) ^ 2 := by
    have : chi2Int p (A : ZMod p) = chi2Int p (-A : ZMod p) := by
      rw [show (-A : ZMod p) = (-1) * (A : ZMod p) by ring, chi2Int_mul, hchi2_neg1, one_mul]
    rw [this, chi4, ← map_pow, chi4Ring_sq, map_intCast]
  have hJ : (∑ t : ZMod p, chi4 hp hp4 ϖ hϖn t * (chi2Int p (1 - t) : ℂ)) =
      -toComplex (hβ := Or.inl rfl) ϖ := by
    have := congrArg (toComplex (hβ := Or.inl rfl)) (jacobi42_ring_eq_neg hp4 ϖ hϖn hϖp)
    simpa [map_sum, RingHom.map_mul, map_intCast, chi4] using this
  have hJc : (∑ t : ZMod p, starRingEnd ℂ (chi4 hp hp4 ϖ hϖn t) * (chi2Int p (1 - t) : ℂ)) =
      -toComplex (hβ := Or.inl rfl) ϖ.conj := by
    have := congrArg (starRingEnd ℂ) hJ
    rw [map_sum, map_neg, ← toComplex_conj] at this
    simpa only [map_mul, map_intCast] using this
  have hsub : (∑ u : ZMod p, (chi4 hp hp4 ϖ hϖn u + starRingEnd ℂ (chi4 hp hp4 ϖ hϖn u)) *
        (chi2Int p (u + (A : ZMod p)) : ℂ)) =
      ∑ t : ZMod p, ((chi4 hp hp4 ϖ hϖn (-A : ZMod p))⁻¹ * (chi4 hp hp4 ϖ hϖn t * (chi2Int p (1 - t) : ℂ)) +
        chi4 hp hp4 ϖ hϖn (-A : ZMod p) * (starRingEnd ℂ (chi4 hp hp4 ϖ hϖn t) * (chi2Int p (1 - t) : ℂ))) := by
    refine Finset.sum_bij (fun u _ => (-A : ZMod p)⁻¹ * u)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => mul_left_cancel₀ (inv_ne_zero hnegA_ne) h)
      (fun t _ => ⟨(-A : ZMod p) * t, Finset.mem_univ _, by
        rw [← mul_assoc, inv_mul_cancel₀ hnegA_ne, one_mul]⟩)
      (fun u _ => ?_)
    set t := (-A : ZMod p)⁻¹ * u
    have hu_eq : u = (-A : ZMod p) * t := by
      dsimp only [t]; rw [← mul_assoc, mul_inv_cancel₀ hnegA_ne, one_mul]
    have huA : u + (A : ZMod p) = (A : ZMod p) * (1 - t) := by rw [hu_eq]; ring
    have h4u : chi4 hp hp4 ϖ hϖn u = chi4 hp hp4 ϖ hϖn (-A : ZMod p) * chi4 hp hp4 ϖ hϖn t := by
      rw [hu_eq, chi4, chi4Ring_mul, RingHom.map_mul]; rfl
    rw [huA, chi2Int_mul, Int.cast_mul, hchi2A, h4u, map_mul]
    have hne : chi4 hp hp4 ϖ hϖn (-A : ZMod p) ≠ 0 := by
      intro h0
      have h1 : chi4 hp hp4 ϖ hϖn (-A : ZMod p) * starRingEnd ℂ (chi4 hp hp4 ϖ hϖn (-A : ZMod p)) = 1 := by
        have hu : (chi4Ring hp hp4 ϖ hϖn (-A : ZMod p)).norm = 1 :=
          (mem_unitFinset_iff (hβ := Or.inl rfl) _).mp (chi4Ring_mem_units hp hp4 ϖ hϖn hnegA_ne)
        rw [chi4, ← toComplex_conj, ← RingHom.map_mul, QuadRing.mul_conj,
          ← norm_cast_int (hβ := Or.inl rfl), hu]; simp
      rw [h0, zero_mul] at h1; exact zero_ne_one h1
    have h4pow : chi4 hp hp4 ϖ hϖn (-A : ZMod p) ^ 4 = 1 := by
      have hm := chi4Ring_mem_units hp hp4 ϖ hϖn hnegA_ne
      simp only [unitFinset, ite_true, Finset.mem_insert, Finset.mem_singleton] at hm
      rw [chi4, ← map_pow]
      rcases hm with h | h | h | h
      · rw [h, show (⟨1, 0⟩ : QuadRing 0) ^ 4 = 1 by decide, map_one]
      · rw [h, show (⟨-1, 0⟩ : QuadRing 0) ^ 4 = 1 by decide, map_one]
      · rw [h, show (⟨0, 1⟩ : QuadRing 0) ^ 4 = 1 by decide, map_one]
      · rw [h, show (⟨0, -1⟩ : QuadRing 0) ^ 4 = 1 by decide, map_one]
    have hc3 : chi4 hp hp4 ϖ hϖn (-A : ZMod p) * chi4 hp hp4 ϖ hϖn (-A : ZMod p) ^ 2 =
        (chi4 hp hp4 ϖ hϖn (-A : ZMod p))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left; linear_combination h4pow
    have hcc : starRingEnd ℂ (chi4 hp hp4 ϖ hϖn (-A : ZMod p)) * chi4 hp hp4 ϖ hϖn (-A : ZMod p) ^ 2 =
        chi4 hp hp4 ϖ hϖn (-A : ZMod p) := by
      rw [← hchi4_inv, sq, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    linear_combination (chi4 hp hp4 ϖ hϖn t * (chi2Int p (1 - t) : ℂ)) * hc3 +
      (starRingEnd ℂ (chi4 hp hp4 ϖ hϖn t) * (chi2Int p (1 - t) : ℂ)) * hcc
  rw [hstep1, hsub, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hJ, hJc]
  ring

/- --- Cubic character `chi3Ring` / `chi3` & Jacobi sum `J(χ_3, χ_3) = -ϖ` --- -/

private def omega1 : QuadRing 1 := ⟨-1, 1⟩

private def cubeUnitFinset : Finset (QuadRing 1) := {⟨1, 0⟩, ⟨-1, 1⟩, ⟨0, -1⟩}

private noncomputable def chi3Ring {p : ℕ} (hp : p.Prime) (_hp3 : p % 3 = 1)
    (ϖ : QuadRing 1) (hϖn : ϖ.norm = p) (x : ZMod p) : QuadRing 1 :=
  have : Fact p.Prime := ⟨hp⟩
  if x = 0 then 0
  else if x ^ ((p - 1) / 3) = 1 then ⟨1, 0⟩
  else if x ^ ((p - 1) / 3) = modPi (Or.inr rfl) hp ϖ hϖn omega1 then omega1
  else ⟨0, -1⟩

private noncomputable def chi3 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1)
    (ϖ : QuadRing 1) (hϖn : ϖ.norm = p) (x : ZMod p) : ℂ :=
  toComplex (hβ := Or.inr rfl) (chi3Ring hp hp3 ϖ hϖn x)

private lemma modPi_chi3Ring {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1)
    (ϖ : QuadRing 1) (hϖn : ϖ.norm = p) (x : ZMod p) :
    modPi (Or.inr rfl) hp ϖ hϖn (chi3Ring hp hp3 ϖ hϖn x) = x ^ ((p - 1) / 3) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_gt := hp.one_lt
  have hqpos : (p - 1) / 3 ≠ 0 := by omega
  by_cases hx : x = 0
  · subst hx; simp [chi3Ring, zero_pow hqpos]
  · set y := x ^ ((p - 1) / 3)
    set w := modPi (Or.inr rfl) hp ϖ hϖn omega1
    have hw_sq : w ^ 2 = modPi (Or.inr rfl) hp ϖ hϖn ⟨0, -1⟩ := by
      have := congrArg (modPi (Or.inr rfl) hp ϖ hϖn) (show omega1 ^ 2 = ⟨0, -1⟩ by decide)
      simpa [w] using this
    have hw_eq : w ^ 2 + w + 1 = 0 := by
      have := congrArg (modPi (Or.inr rfl) hp ϖ hϖn) (show omega1 ^ 2 + omega1 + 1 = 0 by decide)
      simpa [w] using this
    have hy3 : y ^ 3 = 1 := by
      dsimp only [y]; rw [← pow_mul, show (p - 1) / 3 * 3 = p - 1 by omega]
      exact ZMod.pow_card_sub_one_eq_one hx
    have hy_cases : y = 1 ∨ y = w ∨ y = w ^ 2 := by
      have hfac : (y - 1) * (y - w) * (y - w ^ 2) = 0 := by
        linear_combination hy3 - y ^ 2 * hw_eq + (y * w - w + 1) * hw_eq
      rcases mul_eq_zero.mp hfac with h1 | h3
      · rcases mul_eq_zero.mp h1 with h | h
        · exact Or.inl (sub_eq_zero.mp h)
        · exact Or.inr (Or.inl (sub_eq_zero.mp h))
      · exact Or.inr (Or.inr (sub_eq_zero.mp h3))
    have hmap1 : modPi (Or.inr rfl) hp ϖ hϖn ⟨1, 0⟩ = 1 := by
      rw [show (⟨1, 0⟩ : QuadRing 1) = 1 from rfl, map_one]
    unfold chi3Ring
    rw [if_neg hx]
    rcases hy_cases with h | h | h
    · rw [if_pos h, h, hmap1]
    · by_cases h1 : y = 1
      · rw [if_pos h1, h1, hmap1]
      · rw [if_neg h1, if_pos h, h]
    · by_cases h1 : y = 1
      · rw [if_pos h1, h1, hmap1]
      · by_cases h2 : y = w
        · rw [if_neg h1, if_pos h2, h2]
        · rw [if_neg h1, if_neg h2, h, hw_sq]

private lemma modPi_cubeUnit_inj {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1)
    (ϖ : QuadRing 1) (hϖn : ϖ.norm = p) {u v : QuadRing 1}
    (hu : u ∈ cubeUnitFinset) (hv : v ∈ cubeUnitFinset)
    (heq : modPi (Or.inr rfl) hp ϖ hϖn u = modPi (Or.inr rfl) hp ϖ hϖn v) : u = v := by
  have : Fact p.Prime := ⟨hp⟩
  set w := modPi (Or.inr rfl) hp ϖ hϖn omega1
  have hw_sq : modPi (Or.inr rfl) hp ϖ hϖn ⟨0, -1⟩ = w ^ 2 := by
    have := congrArg (modPi (Or.inr rfl) hp ϖ hϖn) (show omega1 ^ 2 = ⟨0, -1⟩ by decide)
    simpa [w] using this.symm
  have hw_eq : w ^ 2 + w + 1 = 0 := by
    have := congrArg (modPi (Or.inr rfl) hp ϖ hϖn) (show omega1 ^ 2 + omega1 + 1 = 0 by decide)
    simpa [w] using this
  have h3ne : (3 : ZMod p) ≠ 0 := by
    intro h3; have := (ZMod.natCast_eq_zero_iff 3 p).mp h3
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp this
    omega
  have hw1 : w ≠ 1 := fun h => h3ne (by linear_combination hw_eq - (w + 2) * h)
  have hw2 : w ^ 2 ≠ 1 := fun h => h3ne (by
    have hw_eq2 : w = -2 := by linear_combination hw_eq - h
    linear_combination h - (w - 2) * hw_eq2)
  have hww2 : w ≠ w ^ 2 := fun h => hw1 (by
    have hw0 : w ≠ 0 := fun h0 => one_ne_zero (by linear_combination hw_eq - (w + 1) * h0)
    exact mul_left_cancel₀ hw0 (by linear_combination -h))
  simp only [cubeUnitFinset, Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    simp only [show (⟨1, 0⟩ : QuadRing 1) = 1 from rfl, show (⟨-1, 1⟩ : QuadRing 1) = omega1 from rfl,
      map_one, hw_sq] at heq ⊢
  all_goals first | rfl | exact absurd heq hw1.symm | exact absurd heq hw1 |
    exact absurd heq hw2.symm | exact absurd heq hw2 |
    exact absurd heq hww2 | exact absurd heq hww2.symm

private lemma chi3Ring_mem_cubeUnits {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1)
    (ϖ : QuadRing 1) (hϖn : ϖ.norm = p) {x : ZMod p} (hx : x ≠ 0) :
    chi3Ring hp hp3 ϖ hϖn x ∈ cubeUnitFinset := by
  unfold chi3Ring; rw [if_neg hx]; split_ifs <;> decide

private lemma chi3Ring_zero {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1)
    (ϖ : QuadRing 1) (hϖn : ϖ.norm = p) : chi3Ring hp hp3 ϖ hϖn 0 = 0 := by
  simp [chi3Ring]

private lemma chi3Ring_one {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1)
    (ϖ : QuadRing 1) (hϖn : ϖ.norm = p) : chi3Ring hp hp3 ϖ hϖn 1 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  exact modPi_cubeUnit_inj hp hp3 ϖ hϖn (chi3Ring_mem_cubeUnits hp hp3 ϖ hϖn one_ne_zero)
    (by decide) (by rw [modPi_chi3Ring, one_pow, map_one])

private lemma chi3Ring_mul {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1)
    (ϖ : QuadRing 1) (hϖn : ϖ.norm = p) (x y : ZMod p) :
    chi3Ring hp hp3 ϖ hϖn (x * y) = chi3Ring hp hp3 ϖ hϖn x * chi3Ring hp hp3 ϖ hϖn y := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hx : x = 0
  · subst hx; simp [chi3Ring_zero]
  by_cases hy : y = 0
  · subst hy; simp [chi3Ring_zero]
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  have hu1 := chi3Ring_mem_cubeUnits hp hp3 ϖ hϖn hx
  have hu2 := chi3Ring_mem_cubeUnits hp hp3 ϖ hϖn hy
  have hum : chi3Ring hp hp3 ϖ hϖn x * chi3Ring hp hp3 ϖ hϖn y ∈ cubeUnitFinset := by
    simp only [cubeUnitFinset, Finset.mem_insert, Finset.mem_singleton] at hu1 hu2 ⊢
    rcases hu1 with h1 | h1 | h1 <;> rcases hu2 with h2 | h2 | h2 <;> rw [h1, h2] <;> decide
  exact modPi_cubeUnit_inj hp hp3 ϖ hϖn (chi3Ring_mem_cubeUnits hp hp3 ϖ hϖn hxy) hum
    (by rw [modPi_chi3Ring, RingHom.map_mul, modPi_chi3Ring, modPi_chi3Ring, mul_pow])

private lemma chi3Ring_neg_one {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1)
    (ϖ : QuadRing 1) (hϖn : ϖ.norm = p) : chi3Ring hp hp3 ϖ hϖn (-1) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hev : Even ((p - 1) / 3) := by
    have hp2 : p ≠ 2 := by omega
    have hpo := hp.eq_two_or_odd.resolve_left hp2
    exact Nat.even_iff.mpr (by omega)
  exact modPi_cubeUnit_inj hp hp3 ϖ hϖn (chi3Ring_mem_cubeUnits hp hp3 ϖ hϖn (show (-1 : ZMod p) ≠ 0 by simp))
    (by decide) (by rw [modPi_chi3Ring, hev.neg_one_pow, map_one])

private lemma chi3Ring_conj_eq_inv {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1)
    (ϖ : QuadRing 1) (hϖn : ϖ.norm = p) {x : ZMod p} (hx : x ≠ 0) :
    (chi3Ring hp hp3 ϖ hϖn x).conj = chi3Ring hp hp3 ϖ hϖn x⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  have hu : (chi3Ring hp hp3 ϖ hϖn x).norm = 1 := by
    have hm := chi3Ring_mem_cubeUnits hp hp3 ϖ hϖn hx
    simp only [cubeUnitFinset, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h <;> rw [h] <;> decide
  have h1 : chi3Ring hp hp3 ϖ hϖn x * (chi3Ring hp hp3 ϖ hϖn x).conj = 1 := by
    rw [QuadRing.mul_conj, ← norm_cast_int (hβ := Or.inr rfl), hu]; rfl
  have h2 : chi3Ring hp hp3 ϖ hϖn x * chi3Ring hp hp3 ϖ hϖn x⁻¹ = 1 := by
    rw [← chi3Ring_mul, mul_inv_cancel₀ hx, chi3Ring_one]
  have hne : chi3Ring hp hp3 ϖ hϖn x ≠ 0 := (norm_pos_iff (hβ := Or.inr rfl) _).mp (by omega)
  have hsub : chi3Ring hp hp3 ϖ hϖn x * ((chi3Ring hp hp3 ϖ hϖn x).conj - chi3Ring hp hp3 ϖ hϖn x⁻¹) = 0 := by
    rw [mul_sub, h1, h2, sub_self]
  exact sub_eq_zero.mp (((mul_eq_zero_iff (hβ := Or.inr rfl) _ _).mp hsub).resolve_left hne)

private lemma chi3_sum_eq_zero {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1)
    (ϖ : QuadRing 1) (hϖn : ϖ.norm = p) :
    (∑ x : ZMod p, chi3 (Fact.out : p.Prime) hp3 ϖ hϖn x) = 0 := by
  have hp : p.Prime := Fact.out
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hne1 : chi3 hp hp3 ϖ hϖn (g : ZMod p) ≠ 1 := by
    intro h1
    have hR : chi3Ring hp hp3 ϖ hϖn (g : ZMod p) = 1 :=
      toComplex_injective (Or.inr rfl) (by simpa [chi3] using h1)
    have hpow : (g : ZMod p) ^ ((p - 1) / 3) = 1 := by
      rw [← modPi_chi3Ring hp hp3 ϖ hϖn, hR, map_one]
    have hdiv : orderOf g ∣ (p - 1) / 3 := orderOf_dvd_of_pow_eq_one (Units.ext (by simpa using hpow))
    rw [hord] at hdiv; have hp_gt := hp.one_lt; exact absurd (Nat.le_of_dvd (by omega) hdiv) (by omega)
  have hshift : chi3 hp hp3 ϖ hϖn (g : ZMod p) * (∑ x : ZMod p, chi3 hp hp3 ϖ hϖn x) =
      ∑ x : ZMod p, chi3 hp hp3 ϖ hϖn x := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun x _ => (g : ZMod p) * x) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => mul_left_cancel₀ g.ne_zero h)
      (fun y _ => ⟨((g⁻¹ : (ZMod p)ˣ) : ZMod p) * y, Finset.mem_univ _, by
        rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]⟩)
      (fun x _ => by simp only [chi3, chi3Ring_mul, RingHom.map_mul])
  have h0 : (chi3 hp hp3 ϖ hϖn (g : ZMod p) - 1) * (∑ x : ZMod p, chi3 hp hp3 ϖ hϖn x) = 0 := by
    linear_combination hshift
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne1)

/-- **Jacobi sum evaluation `J(χ_3, χ_3) = -ϖ` in `QuadRing 1`** (for primary `ϖ` of norm `p ≡ 1 mod 3`). -/
private lemma jacobi33_ring_eq_neg {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1)
    (ϖ : QuadRing 1) (hϖn : ϖ.norm = p) (hϖp : isPrimary1 ϖ) :
    (∑ x : ZMod p, chi3Ring (Fact.out : p.Prime) hp3 ϖ hϖn x * chi3Ring (Fact.out : p.Prime) hp3 ϖ hϖn (1 - x)) = -ϖ := by
  have hp : p.Prime := Fact.out
  have hp_gt := hp.one_lt
  set J : QuadRing 1 := ∑ x : ZMod p, chi3Ring hp hp3 ϖ hϖn x * chi3Ring hp hp3 ϖ hϖn (1 - x)
  -- Step 1: `J.norm = p` via `jacobiSum_mul_conj`
  have hJnorm : J.norm = p := by
    have hC : toComplex (hβ := Or.inr rfl) J * starRingEnd ℂ (toComplex (hβ := Or.inr rfl) J) = (p : ℂ) := by
      have hJeq : toComplex (hβ := Or.inr rfl) J =
          ∑ x : ZMod p, chi3 hp hp3 ϖ hϖn x * chi3 hp hp3 ϖ hϖn (1 - x) := by
        simp only [J, map_sum, RingHom.map_mul, chi3]
      rw [hJeq]
      refine jacobiSum_mul_conj (χ := chi3 hp hp3 ϖ hϖn) (ψ := chi3 hp hp3 ϖ hϖn)
        (by simp [chi3, chi3Ring_zero]) (by simp [chi3, chi3Ring_zero])
        (by simp [chi3, chi3Ring_one]) (by simp [chi3, chi3Ring_one])
        (fun x y => by simp [chi3, chi3Ring_mul, RingHom.map_mul])
        (fun x y => by simp [chi3, chi3Ring_mul, RingHom.map_mul])
        (fun x hx => by rw [chi3, ← toComplex_conj, chi3Ring_conj_eq_inv hp hp3 ϖ hϖn hx]; rfl)
        (fun x hx => by rw [chi3, ← toComplex_conj, chi3Ring_conj_eq_inv hp hp3 ϖ hϖn hx]; rfl)
        (chi3_sum_eq_zero hp3 ϖ hϖn) (chi3_sum_eq_zero hp3 ϖ hϖn) ?_
      have heq : (∑ x : ZMod p, chi3 hp hp3 ϖ hϖn x * chi3 hp hp3 ϖ hϖn x) =
          starRingEnd ℂ (∑ x : ZMod p, chi3 hp hp3 ϖ hϖn x) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x = 0
        · subst hx; simp [chi3, chi3Ring_zero]
        · have hsq : chi3Ring hp hp3 ϖ hϖn x * chi3Ring hp hp3 ϖ hϖn x = (chi3Ring hp hp3 ϖ hϖn x).conj := by
            have hm := chi3Ring_mem_cubeUnits hp hp3 ϖ hϖn hx
            simp only [cubeUnitFinset, Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h | h <;> rw [h] <;> decide
          have := congrArg (toComplex (hβ := Or.inr rfl)) hsq
          simpa [chi3, RingHom.map_mul, toComplex_conj] using this
      rw [heq, chi3_sum_eq_zero hp3 ϖ hϖn, map_zero]
    have hnormC : toComplex (hβ := Or.inr rfl) J * starRingEnd ℂ (toComplex (hβ := Or.inr rfl) J) =
        (J.norm : ℂ) := by
      rw [← toComplex_conj, ← RingHom.map_mul, QuadRing.mul_conj, ← norm_cast_int (hβ := Or.inr rfl),
        map_intCast, Int.cast_natCast]
    rw [hnormC] at hC
    exact Nat.cast_inj.mp hC
  -- Step 2: `ϖ ∣ J` via `modPi` + binomial expansion
  have hϖ_dvd : ϖ ∣ J := by
    refine dvd_of_modPi_eq_zero (Or.inr rfl) hp ϖ hϖn ?_
    simp only [J, map_sum, RingHom.map_mul, modPi_chi3Ring]
    have hexp : ∀ x : ZMod p, (1 - x) ^ ((p - 1) / 3) =
        ∑ k ∈ Finset.range ((p - 1) / 3 + 1),
          (Nat.choose ((p - 1) / 3) k : ZMod p) * (-1 : ZMod p) ^ k * x ^ k := by
      intro x
      rw [sub_eq_add_neg, add_comm, add_pow]
      refine Finset.sum_congr rfl fun k _ => by rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]; ring
    simp_rw [hexp, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk_le : k ≤ (p - 1) / 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpull : (∑ x : ZMod p, x ^ ((p - 1) / 3) *
          ((Nat.choose ((p - 1) / 3) k : ZMod p) * (-1 : ZMod p) ^ k * x ^ k)) =
        ((Nat.choose ((p - 1) / 3) k : ZMod p) * (-1 : ZMod p) ^ k) * ∑ x : ZMod p, x ^ ((p - 1) / 3 + k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by rw [pow_add]; ring
    rw [hpull, sum_pow_zmod_eq_zero (by omega) (by omega), mul_zero]
  -- Step 3: `3 ∣ (J + 1)`, hence `isPrimary1 (-J)`!
  have hprim_negJ : isPrimary1 (-J) := by
    have hdvd_term : ∀ x : ZMod p, x ≠ 0 → x ≠ 1 →
        (3 : QuadRing 1) ∣ (chi3Ring hp hp3 ϖ hϖn x - 1) * (chi3Ring hp hp3 ϖ hϖn (1 - x) - 1) := by
      intro x hx0 hx1
      have hdiv : ∀ y : ZMod p, y ≠ 0 → (⟨-2, 1⟩ : QuadRing 1) ∣ (chi3Ring hp hp3 ϖ hϖn y - 1) := by
        intro y hy0
        have hm := chi3Ring_mem_cubeUnits hp hp3 ϖ hϖn hy0
        simp only [cubeUnitFinset, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h <;> rw [h]
        · exact ⟨0, by decide⟩
        · exact ⟨1, by decide⟩
        · exact ⟨⟨0, 1⟩, by decide⟩
      obtain ⟨c1, hc1⟩ := hdiv x hx0
      obtain ⟨c2, hc2⟩ := hdiv (1 - x) (sub_ne_zero.mpr hx1.symm)
      refine ⟨⟨1, -1⟩ * (c1 * c2), ?_⟩
      rw [hc1, hc2]
      calc (⟨-2, 1⟩ : QuadRing 1) * c1 * (⟨-2, 1⟩ * c2) = (⟨-2, 1⟩ * ⟨-2, 1⟩) * (c1 * c2) := by ring
        _ = (3 : QuadRing 1) * ⟨1, -1⟩ * (c1 * c2) := by congr 1
        _ = _ := by ring
    have hsum_dvd : (3 : QuadRing 1) ∣
        ∑ x ∈ Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ x ≠ 1),
          (chi3Ring hp hp3 ϖ hϖn x - 1) * (chi3Ring hp hp3 ϖ hϖn (1 - x) - 1) :=
      Finset.dvd_sum fun x hx => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact hdvd_term x hx.1 hx.2
    have htot3 : (∑ x : ZMod p, chi3Ring hp hp3 ϖ hϖn x) = 0 :=
      toComplex_injective (Or.inr rfl) (by rw [map_sum, map_zero]; exact chi3_sum_eq_zero hp3 ϖ hϖn)
    have hS1 : (∑ x ∈ Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ x ≠ 1), chi3Ring hp hp3 ϖ hϖn x) = -1 := by
      have hpart : (Finset.univ : Finset (ZMod p)) =
          (Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ x ≠ 1)) ∪ {0, 1} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
          Finset.mem_singleton, true_and]; tauto
      have hdisj : Disjoint (Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ x ≠ 1)) ({0, 1} : Finset (ZMod p)) := by
        rw [Finset.disjoint_right]; intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hx with rfl | rfl <;> simp
      rw [hpart, Finset.sum_union hdisj, Finset.sum_pair (zero_ne_one : (0 : ZMod p) ≠ 1),
        chi3Ring_zero, chi3Ring_one, zero_add] at htot3
      exact eq_neg_of_add_eq_zero_left htot3
    have hS2 : (∑ x ∈ Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ x ≠ 1),
        chi3Ring hp hp3 ϖ hϖn (1 - x)) = -1 := by
      have hbij : (∑ x ∈ Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ x ≠ 1),
            chi3Ring hp hp3 ϖ hϖn (1 - x)) =
          ∑ y ∈ Finset.univ.filter (fun y : ZMod p => y ≠ 0 ∧ y ≠ 1), chi3Ring hp hp3 ϖ hϖn y :=
        Finset.sum_bij (fun x _ => 1 - x)
          (fun x hx => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact ⟨sub_ne_zero.mpr hx.2.symm, fun h => hx.1 (by linear_combination -h)⟩)
          (fun _ _ _ _ h => by linear_combination -h)
          (fun y hy => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
            exact ⟨1 - y, by simp [sub_ne_zero.mpr hy.2.symm, show 1 - y ≠ 1 from fun h => hy.1 (by linear_combination -h)], by ring⟩)
          (fun _ _ => rfl)
      rw [hbij, hS1]
    have hSJ : (∑ x ∈ Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ x ≠ 1),
        chi3Ring hp hp3 ϖ hϖn x * chi3Ring hp hp3 ϖ hϖn (1 - x)) = J := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hx
      by_cases h0 : x = 0
      · subst h0; simp [chi3Ring_zero]
      · rw [hx h0, sub_self, chi3Ring_zero, mul_zero]
    have hcard_f : (Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ x ≠ 1)).card = p - 2 := by
      have h1 : Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ x ≠ 1) =
          (Finset.univ : Finset (ZMod p)) \ {0, 1} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Finset.mem_insert, Finset.mem_singleton, not_or]
      rw [h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card,
        Finset.card_pair (zero_ne_one : (0 : ZMod p) ≠ 1)]
    have hexpand : (∑ x ∈ Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ x ≠ 1),
        (chi3Ring hp hp3 ϖ hϖn x - 1) * (chi3Ring hp hp3 ϖ hϖn (1 - x) - 1)) =
        J + (p : QuadRing 1) := by
      have h1 : ∀ x : ZMod p, (chi3Ring hp hp3 ϖ hϖn x - 1) * (chi3Ring hp hp3 ϖ hϖn (1 - x) - 1) =
          chi3Ring hp hp3 ϖ hϖn x * chi3Ring hp hp3 ϖ hϖn (1 - x) -
          chi3Ring hp hp3 ϖ hϖn x - chi3Ring hp hp3 ϖ hϖn (1 - x) + 1 := fun _ => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, hSJ, hS1, hS2, Finset.sum_const,
        hcard_f, nsmul_eq_mul, mul_one]
      have hp2 : ((p - 2 : ℕ) : QuadRing 1) + 2 = (p : QuadRing 1) := by
        rw [show (2 : QuadRing 1) = ((2 : ℕ) : QuadRing 1) by rfl, ← Nat.cast_add, Nat.sub_add_cancel hp.two_le]
      linear_combination hp2
    rw [hexpand] at hsum_dvd
    have hp1_dvd : (3 : QuadRing 1) ∣ ((p : QuadRing 1) - 1) := by
      refine ⟨(((p - 1) / 3 : ℕ) : QuadRing 1), ?_⟩
      rw [show (3 : QuadRing 1) = ((3 : ℕ) : QuadRing 1) by rfl, ← Nat.cast_mul,
        show 3 * ((p - 1) / 3) = p - 1 by omega, Nat.cast_sub hp.one_le, Nat.cast_one]
    have hJ1 : (3 : QuadRing 1) ∣ (J + 1) := by
      have : J + 1 = (J + (p : QuadRing 1)) - ((p : QuadRing 1) - 1) := by ring
      rw [this]; exact dvd_sub hsum_dvd hp1_dvd
    obtain ⟨c, hc⟩ := hJ1
    have hre := congrArg QuadRing.re hc
    have him := congrArg QuadRing.im hc
    simp only [QuadRing.add_re, QuadRing.add_im, QuadRing.one_re, QuadRing.one_im,
      QuadRing.mul_re, QuadRing.mul_im,
      show ((3 : QuadRing 1)).re = 3 by rfl, show ((3 : QuadRing 1)).im = 0 by rfl,
      zero_mul, sub_zero, add_zero, mul_zero] at hre him
    exact ⟨by change (-J.re) % 3 = 1; omega, by change (-J.im) % 3 = 0; omega⟩
  -- Step 4: Conclude `J = -ϖ` by uniqueness of primary associates!
  obtain ⟨u, hu⟩ := hϖ_dvd
  have hu1 : u.norm = 1 := by
    have := congrArg (norm (β := 1)) hu
    rw [hJnorm, norm_mul (hβ := Or.inr rfl), hϖn] at this
    exact Nat.eq_of_mul_eq_mul_left hp.pos (by simpa using this.symm)
  have hneg_u : (-u).norm = 1 := by
    rw [show -u = (-1 : QuadRing 1) * u by ring, norm_mul (hβ := Or.inr rfl),
      show ((-1 : QuadRing 1)).norm = 1 by decide, one_mul, hu1]
  have hprim_eq : (-u).conj * (-J) = ϖ := by
    have hmul1 : (-u).conj * (-u) = 1 := by
      rw [mul_comm (-u).conj (-u), QuadRing.mul_conj, ← norm_cast_int (hβ := Or.inr rfl), hneg_u]; rfl
    calc (-u).conj * (-J) = (-u).conj * ((-u) * ϖ) := by rw [hu]; ring
      _ = ((-u).conj * (-u)) * ϖ := (mul_assoc _ _ _).symm
      _ = ϖ := by rw [hmul1, one_mul]
  have hu_eq : -u = 1 := by
    have h1 := unit1_unique hneg_u (hprim_eq ▸ hϖp)
    rwa [unit1_of_isPrimary1 hprim_negJ] at h1
  have hu_neg1 : u = -1 := by linear_combination -hu_eq
  calc J = ϖ * u := hu
    _ = -ϖ := by rw [hu_neg1]; ring

/-- Point-count formula for `y² = x³ + B` over `ZMod p` (`p ≥ 5` prime, `p ∤ B`):
`0` when `p ≡ 2 (mod 3)`, and `(chi2Int p B) * (chi3 ϖ (4*B)) * toComplex ϖ + conj` when `p ≡ 1 (mod 3)`. -/
private lemma ap_curveB_inert {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 2) (hp2 : p ≠ 2) (B : ℤ) :
    (∑ x : ZMod p, chi2Int p (x ^ 3 + (B : ZMod p))) = 0 := by
  have hp : p.Prime := Fact.out
  have hinj : Function.Injective (fun x : ZMod p => x ^ 3) := by
    intro x y hxy
    by_cases hx : x = 0
    · subst hx; exact ((pow_eq_zero_iff three_ne_zero).mp (by simpa using hxy.symm)).symm
    by_cases hy : y = 0
    · subst hy; exact (pow_eq_zero_iff three_ne_zero).mp (by simpa using hxy)
    have hp_ge := hp.two_le
    let u : ℕ := (2 * (p - 1) + 1) / 3
    have huv : 3 * u = (p - 1) * 2 + 1 := by omega
    have hpow : ∀ z : ZMod p, z ≠ 0 → (z ^ 3) ^ u = z := fun z hz => by
      rw [← pow_mul, huv, pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one hz, one_pow, one_mul, pow_one]
    dsimp only at hxy
    calc x = (x ^ 3) ^ u := (hpow x hx).symm
      _ = (y ^ 3) ^ u := by rw [hxy]
      _ = y := hpow y hy
  have hsurj : Function.Surjective (fun x : ZMod p => x ^ 3) := Finite.injective_iff_surjective.mp hinj
  have hbij : (∑ x : ZMod p, chi2Int p (x ^ 3 + (B : ZMod p))) = ∑ v : ZMod p, chi2Int p v := by
    refine Finset.sum_bij (fun x _ => x ^ 3 + (B : ZMod p)) (fun _ _ => Finset.mem_univ _)
      (fun x₁ _ x₂ _ h => hinj (add_right_cancel h))
      (fun v _ => by obtain ⟨x, hx⟩ := hsurj (v - (B : ZMod p)); exact ⟨x, Finset.mem_univ _, by linear_combination hx⟩)
      (fun _ _ => rfl)
  rw [hbij, chi2Int_sum_eq_zero p hp2]

private lemma card_cube_eq_zmod {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1)
    (ϖ : QuadRing 1) (hϖn : ϖ.norm = p) {u : ZMod p} (hu : u ≠ 0) :
    ((Finset.univ.filter fun x : ZMod p => x ^ 3 = u).card : ℂ) =
      1 + chi3 (Fact.out : p.Prime) hp3 ϖ hϖn u + starRingEnd ℂ (chi3 (Fact.out : p.Prime) hp3 ϖ hϖn u) := by
  have hp : p.Prime := Fact.out
  have hp_gt := hp.one_lt
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp]
  let w : ZMod p := (g : ZMod p) ^ ((p - 1) / 3)
  have hw3 : w ^ 3 = 1 := by
    dsimp only [w]; rw [← pow_mul, show (p - 1) / 3 * 3 = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one g.ne_zero
  have hw1 : w ≠ 1 := by
    intro h1
    have hdiv : orderOf g ∣ (p - 1) / 3 := orderOf_dvd_of_pow_eq_one (Units.ext (by simpa [w] using h1))
    rw [hord] at hdiv; exact absurd (Nat.le_of_dvd (by omega) hdiv) (by omega)
  have hw2 : w ^ 2 ≠ 1 := by
    intro h1
    have hdiv : orderOf g ∣ (p - 1) / 3 * 2 := orderOf_dvd_of_pow_eq_one (Units.ext (by simpa [w, ← pow_mul] using h1))
    rw [hord] at hdiv; exact absurd (Nat.le_of_dvd (by omega) hdiv) (by omega)
  have hww2 : w ≠ w ^ 2 := fun h => hw1 (mul_left_cancel₀ (pow_ne_zero _ g.ne_zero) (by linear_combination -h))
  by_cases h1 : chi3Ring hp hp3 ϖ hϖn u = 1
  · have hupow : u ^ ((p - 1) / 3) = 1 := by rw [← modPi_chi3Ring hp hp3 ϖ hϖn, h1, map_one]
    have hu_u : ∃ k : ℕ, (g : ZMod p) ^ k = u := by
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 u hu))
      have hkn : (g ^ (k % ((p - 1 : ℕ) : ℤ) : ℤ) : (ZMod p)ˣ) = Units.mk0 u hu := by
        rw [← hk]; conv_rhs => rw [← Int.emod_add_mul_ediv k ((p - 1 : ℕ) : ℤ)]
        rw [zpow_add, zpow_mul, show (g : (ZMod p)ˣ) ^ ((p - 1 : ℕ) : ℤ) = 1 by
          rw [zpow_natCast, ← hord, pow_orderOf_eq_one], one_zpow, mul_one]
      refine ⟨(k % ((p - 1 : ℕ) : ℤ)).toNat, ?_⟩
      have hnn : 0 ≤ k % ((p - 1 : ℕ) : ℤ) := Int.emod_nonneg k (by omega)
      have := congrArg (Units.val (α := ZMod p)) hkn
      simpa [← zpow_natCast, Int.toNat_of_nonneg hnn] using this
    obtain ⟨k, hk⟩ := hu_u
    have h3k : 3 ∣ k := by
      have hgk : g ^ (k * ((p - 1) / 3)) = 1 := Units.ext (by
        push_cast; rw [pow_mul, hk, hupow])
      have hdiv : orderOf g ∣ k * ((p - 1) / 3) := orderOf_dvd_of_pow_eq_one hgk
      rw [hord, show p - 1 = 3 * ((p - 1) / 3) by omega] at hdiv
      exact (Nat.mul_dvd_mul_iff_right (by omega : 0 < (p - 1) / 3)).mp (by simpa [mul_comm] using hdiv)
    obtain ⟨m, rfl⟩ := h3k
    let r : ZMod p := (g : ZMod p) ^ m
    have hr3 : r ^ 3 = u := by rw [← hk]; dsimp only [r]; rw [← pow_mul, mul_comm]
    have hr0 : r ≠ 0 := pow_ne_zero _ g.ne_zero
    have hf : Finset.univ.filter (fun x : ZMod p => x ^ 3 = u) = {r, r * w, r * w ^ 2} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx3
        have hratio : (x * r⁻¹) ^ 3 = 1 := by rw [mul_pow, inv_pow, hx3, hr3, mul_inv_cancel₀ hu]
        have hfac : (x * r⁻¹ - 1) * (x * r⁻¹ - w) * (x * r⁻¹ - w ^ 2) = 0 := by
          have hw_eq : w ^ 2 + w + 1 = 0 := by
            have : (w - 1) * (w ^ 2 + w + 1) = 0 := by linear_combination hw3
            exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hw1)
          linear_combination hratio - (x * r⁻¹) ^ 2 * hw_eq + ((x * r⁻¹) * w - w + 1) * hw_eq
        rcases mul_eq_zero.mp hfac with h' | h'
        · rcases mul_eq_zero.mp h' with h'' | h''
          · left; have := sub_eq_zero.mp h''; calc x = (x * r⁻¹) * r := by rw [mul_assoc, inv_mul_cancel₀ hr0, mul_one]
              _ = r := by rw [this, one_mul]
          · right; left; have := sub_eq_zero.mp h''; calc x = (x * r⁻¹) * r := by rw [mul_assoc, inv_mul_cancel₀ hr0, mul_one]
              _ = r * w := by rw [this, mul_comm]
        · right; right; have := sub_eq_zero.mp h'; calc x = (x * r⁻¹) * r := by rw [mul_assoc, inv_mul_cancel₀ hr0, mul_one]
            _ = r * w ^ 2 := by rw [this, mul_comm]
      · rintro (rfl | rfl | rfl)
        · exact hr3
        · rw [mul_pow, hr3, hw3, mul_one]
        · rw [mul_pow, hr3, ← pow_mul, mul_comm 2 3, pow_mul, hw3, one_pow, mul_one]
    have hcard3 : ({r, r * w, r * w ^ 2} : Finset (ZMod p)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair]
      · intro h; exact hww2 (mul_left_cancel₀ hr0 h)
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hw1 (mul_left_cancel₀ hr0 (by simpa using h.symm)),
          fun h => hw2 (mul_left_cancel₀ hr0 (by simpa using h.symm))⟩
    rw [hf, hcard3, chi3, h1, map_one, map_one]; norm_num
  · have hf : Finset.univ.filter (fun x : ZMod p => x ^ 3 = u) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hx0 : x ≠ 0 := fun h => hu (by rw [← hx, h, zero_pow three_ne_zero])
      have hupow : u ^ ((p - 1) / 3) = 1 := by
        rw [← hx, ← pow_mul, show 3 * ((p - 1) / 3) = p - 1 by omega]
        exact ZMod.pow_card_sub_one_eq_one hx0
      exact h1 (modPi_cubeUnit_inj hp hp3 ϖ hϖn (chi3Ring_mem_cubeUnits hp hp3 ϖ hϖn hu)
        (by decide) (by rw [modPi_chi3Ring, hupow, map_one]))
    rw [hf, Finset.card_empty, Nat.cast_zero]
    have hm := chi3Ring_mem_cubeUnits hp hp3 ϖ hϖn hu
    simp only [cubeUnitFinset, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h
    · exact absurd h h1
    · have hsum0 : (1 : QuadRing 1) + omega1 + omega1.conj = 0 := by decide
      have hC := congrArg (toComplex (hβ := Or.inr rfl)) hsum0
      rw [map_add, map_add, map_one, map_zero, toComplex_conj] at hC
      rw [chi3, h]; exact hC.symm
    · have hsum0 : (1 : QuadRing 1) + ⟨0, -1⟩ + (⟨0, -1⟩ : QuadRing 1).conj = 0 := by decide
      have hC := congrArg (toComplex (hβ := Or.inr rfl)) hsum0
      rw [map_add, map_add, map_one, map_zero, toComplex_conj] at hC
      rw [chi3, h]; exact hC.symm

private lemma ap_curveB_split {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1)
    (ϖ : QuadRing 1) (hϖn : ϖ.norm = p) (hϖp : isPrimary1 ϖ) {B : ℤ} (hBp : ¬ ((p : ℤ) ∣ B)) :
    (-(∑ x : ZMod p, ((chi2Int p (x ^ 3 + (B : ZMod p)) : ℤ) : ℂ))) =
      ((chi2Int p (B : ZMod p) : ℤ) : ℂ) * chi3 (Fact.out : p.Prime) hp3 ϖ hϖn (4 * (B : ZMod p)) *
        toComplex (hβ := Or.inr rfl) ϖ +
      ((chi2Int p (B : ZMod p) : ℤ) : ℂ) * starRingEnd ℂ (chi3 (Fact.out : p.Prime) hp3 ϖ hϖn (4 * (B : ZMod p))) *
        toComplex (hβ := Or.inr rfl) ϖ.conj := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hB_ne : (B : ZMod p) ≠ 0 := fun h => hBp ((ZMod.intCast_zmod_eq_zero_iff_dvd B p).mp h)
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h2; exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h2))
  -- Step 1: Group by `u = x^3`: `∑_x χ_2(x³ + B) = ∑_u (χ_3(u) + conj(χ_3(u))) * χ_2(u + B)`
  have hstep1 : (∑ x : ZMod p, (chi2Int p (x ^ 3 + (B : ZMod p)) : ℂ)) =
      ∑ u : ZMod p, (chi3 hp hp3 ϖ hϖn u + starRingEnd ℂ (chi3 hp hp3 ϖ hϖn u)) *
        (chi2Int p (u + (B : ZMod p)) : ℂ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : ZMod p => x ^ 3) (fun _ _ => Finset.mem_univ _)]
    have hsum0 : (∑ u : ZMod p, (chi2Int p (u + (B : ZMod p)) : ℂ)) = 0 := by
      have hbij : (∑ u : ZMod p, chi2Int p (u + (B : ZMod p))) = ∑ v : ZMod p, chi2Int p v :=
        Finset.sum_bij (fun u _ => u + (B : ZMod p)) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => add_right_cancel h) (fun v _ => ⟨v - (B : ZMod p), Finset.mem_univ _, by ring⟩)
          (fun _ _ => rfl)
      rw [← Int.cast_sum, hbij, chi2Int_sum_eq_zero p hp2, Int.cast_zero]
    have hadd : (∑ u : ZMod p, (1 + chi3 hp hp3 ϖ hϖn u + starRingEnd ℂ (chi3 hp hp3 ϖ hϖn u)) *
          (chi2Int p (u + (B : ZMod p)) : ℂ)) =
        ∑ u : ZMod p, (chi3 hp hp3 ϖ hϖn u + starRingEnd ℂ (chi3 hp hp3 ϖ hϖn u)) *
          (chi2Int p (u + (B : ZMod p)) : ℂ) := by
      have : ∀ u : ZMod p, (1 + chi3 hp hp3 ϖ hϖn u + starRingEnd ℂ (chi3 hp hp3 ϖ hϖn u)) *
            (chi2Int p (u + (B : ZMod p)) : ℂ) =
          (chi2Int p (u + (B : ZMod p)) : ℂ) +
          (chi3 hp hp3 ϖ hϖn u + starRingEnd ℂ (chi3 hp hp3 ϖ hϖn u)) * (chi2Int p (u + (B : ZMod p)) : ℂ) :=
        fun _ => by ring
      simp_rw [this, Finset.sum_add_distrib, hsum0, zero_add]
    rw [← hadd]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hconst : (∑ x ∈ Finset.univ.filter (fun x : ZMod p => x ^ 3 = u),
          (chi2Int p (x ^ 3 + (B : ZMod p)) : ℂ)) =
        ((Finset.univ.filter (fun x : ZMod p => x ^ 3 = u)).card : ℂ) * (chi2Int p (u + (B : ZMod p)) : ℂ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun x hx => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx; rw [hx]
    rw [hconst]
    by_cases hu : u = 0
    · subst hu
      have hf : Finset.univ.filter (fun x : ZMod p => x ^ 3 = 0) = {0} := by
        ext x; simp [pow_eq_zero_iff three_ne_zero]
      rw [hf, Finset.card_singleton]; simp [chi3, chi3Ring_zero]
    · rw [card_cube_eq_zmod hp3 ϖ hϖn hu]
  -- Step 2: Evaluate `J(χ_3, χ_2) = χ_3(4) * J(χ_3, χ_3) = -χ_3(4) * toComplex ϖ`!
  have hJ32 : (∑ t : ZMod p, chi3 hp hp3 ϖ hϖn t * (chi2Int p (1 - t) : ℂ)) =
      -chi3 hp hp3 ϖ hϖn 4 * toComplex (hβ := Or.inr rfl) ϖ := by
    have h1 : (∑ s : ZMod p, chi3 hp hp3 ϖ hϖn (1 - s ^ 2)) =
        ∑ t : ZMod p, chi3 hp hp3 ϖ hϖn t * (chi2Int p (1 - t) : ℂ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun s : ZMod p => s ^ 2) (fun _ _ => Finset.mem_univ _)]
      have hconst : ∀ u : ZMod p, (∑ s ∈ Finset.univ.filter (fun s : ZMod p => s ^ 2 = u),
            chi3 hp hp3 ϖ hϖn (1 - s ^ 2)) =
          (1 + (chi2Int p u : ℂ)) * chi3 hp hp3 ϖ hϖn (1 - u) := by
        intro u
        have hsum_c : (∑ s ∈ Finset.univ.filter (fun s : ZMod p => s ^ 2 = u),
              chi3 hp hp3 ϖ hϖn (1 - s ^ 2)) =
            ((Finset.univ.filter (fun s : ZMod p => s ^ 2 = u)).card : ℂ) * chi3 hp hp3 ϖ hϖn (1 - u) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_congr rfl fun s hs => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs; rw [hs]
        rw [hsum_c, ← Int.cast_natCast, card_sq_eq_zmod hp2 u, Int.cast_add, Int.cast_one]
      simp_rw [hconst, add_mul, one_mul, Finset.sum_add_distrib]
      have h0 : (∑ u : ZMod p, chi3 hp hp3 ϖ hϖn (1 - u)) = 0 := by
        have hbij : (∑ u : ZMod p, chi3 hp hp3 ϖ hϖn (1 - u)) = ∑ v : ZMod p, chi3 hp hp3 ϖ hϖn v :=
          Finset.sum_bij (fun u _ => 1 - u) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => by linear_combination -h) (fun v _ => ⟨1 - v, Finset.mem_univ _, by ring⟩)
            (fun _ _ => rfl)
        rw [hbij, chi3_sum_eq_zero hp3 ϖ hϖn]
      rw [h0, zero_add]
      refine Finset.sum_bij (fun u _ => 1 - u) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => by linear_combination -h) (fun t _ => ⟨1 - t, Finset.mem_univ _, by ring⟩)
        (fun u _ => by rw [sub_sub_cancel, mul_comm])
    have h2 : (∑ s : ZMod p, chi3 hp hp3 ϖ hϖn (1 - s ^ 2)) =
        chi3 hp hp3 ϖ hϖn 4 * ∑ v : ZMod p, chi3 hp hp3 ϖ hϖn v * chi3 hp hp3 ϖ hϖn (1 - v) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun s _ => (1 + s) * (2 : ZMod p)⁻¹) (fun _ _ => Finset.mem_univ _)
        (fun s₁ _ s₂ _ h => by
          have := mul_right_cancel₀ (inv_ne_zero h2_ne) h; linear_combination this)
        (fun v _ => ⟨2 * v - 1, Finset.mem_univ _, by
          rw [show 1 + (2 * v - 1) = 2 * v by ring, mul_comm (2 : ZMod p) v, mul_assoc,
            mul_inv_cancel₀ h2_ne, mul_one]⟩)
        (fun s _ => ?_)
      have hid : (1 - s ^ 2 : ZMod p) = 4 * ((1 + s) * (2 : ZMod p)⁻¹) * (1 - (1 + s) * (2 : ZMod p)⁻¹) := by
        field_simp [h2_ne]; ring
      rw [hid, chi3, chi3Ring_mul, chi3Ring_mul, RingHom.map_mul, RingHom.map_mul, mul_assoc]; rfl
    have hJ33 : (∑ v : ZMod p, chi3 hp hp3 ϖ hϖn v * chi3 hp hp3 ϖ hϖn (1 - v)) =
        -toComplex (hβ := Or.inr rfl) ϖ := by
      have := congrArg (toComplex (hβ := Or.inr rfl)) (jacobi33_ring_eq_neg hp3 ϖ hϖn hϖp)
      simpa [map_sum, RingHom.map_mul, chi3] using this
    rw [← h1, h2, hJ33]; ring
  -- Step 3: Substitute `u = -B * t` in `hstep1` and simplify
  have hsub : (∑ u : ZMod p, chi3 hp hp3 ϖ hϖn u * (chi2Int p (u + (B : ZMod p)) : ℂ)) =
      (chi2Int p (B : ZMod p) : ℂ) * chi3 hp hp3 ϖ hϖn (4 * (B : ZMod p)) * (-toComplex (hβ := Or.inr rfl) ϖ) := by
    have hnegB_ne : -(B : ZMod p) ≠ 0 := neg_ne_zero.mpr hB_ne
    have hbij : (∑ u : ZMod p, chi3 hp hp3 ϖ hϖn u * (chi2Int p (u + (B : ZMod p)) : ℂ)) =
        chi3 hp hp3 ϖ hϖn (B : ZMod p) * (chi2Int p (B : ZMod p) : ℂ) *
          ∑ t : ZMod p, chi3 hp hp3 ϖ hϖn t * (chi2Int p (1 - t) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun u _ => (-(B : ZMod p))⁻¹ * u) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => mul_left_cancel₀ (inv_ne_zero hnegB_ne) h)
        (fun t _ => ⟨-(B : ZMod p) * t, Finset.mem_univ _, by
          rw [← mul_assoc, inv_mul_cancel₀ hnegB_ne, one_mul]⟩)
        (fun u _ => ?_)
      set t := (-(B : ZMod p))⁻¹ * u
      have hu_eq : u = (-1) * (B : ZMod p) * t := by
        dsimp only [t]; rw [neg_one_mul, ← mul_assoc, mul_inv_cancel₀ hnegB_ne, one_mul]
      have huB : u + (B : ZMod p) = (B : ZMod p) * (1 - t) := by rw [hu_eq]; ring
      rw [huB, chi2Int_mul, Int.cast_mul]
      have h3u : chi3 hp hp3 ϖ hϖn u = chi3 hp hp3 ϖ hϖn (B : ZMod p) * chi3 hp hp3 ϖ hϖn t := by
        rw [hu_eq, chi3, chi3Ring_mul, chi3Ring_mul, chi3Ring_neg_one, one_mul, RingHom.map_mul]; rfl
      rw [h3u]; ring
    rw [hbij, hJ32]
    have h4B : chi3 hp hp3 ϖ hϖn (4 * (B : ZMod p)) = chi3 hp hp3 ϖ hϖn 4 * chi3 hp hp3 ϖ hϖn (B : ZMod p) := by
      rw [chi3, chi3Ring_mul, RingHom.map_mul]; rfl
    rw [h4B]; ring
  have hsub_conj : (∑ u : ZMod p, starRingEnd ℂ (chi3 hp hp3 ϖ hϖn u) * (chi2Int p (u + (B : ZMod p)) : ℂ)) =
      (chi2Int p (B : ZMod p) : ℂ) * starRingEnd ℂ (chi3 hp hp3 ϖ hϖn (4 * (B : ZMod p))) *
        (-toComplex (hβ := Or.inr rfl) ϖ.conj) := by
    have := congrArg (starRingEnd ℂ) hsub
    rw [map_sum, map_mul, map_mul, map_intCast, map_neg, ← toComplex_conj] at this
    simpa only [map_mul, map_intCast] using this
  rw [hstep1]
  have hsplit : (∑ u : ZMod p, (chi3 hp hp3 ϖ hϖn u + starRingEnd ℂ (chi3 hp hp3 ϖ hϖn u)) *
        (chi2Int p (u + (B : ZMod p)) : ℂ)) =
      (∑ u : ZMod p, chi3 hp hp3 ϖ hϖn u * (chi2Int p (u + (B : ZMod p)) : ℂ)) +
      (∑ u : ZMod p, starRingEnd ℂ (chi3 hp hp3 ϖ hϖn u) * (chi2Int p (u + (B : ZMod p)) : ℂ)) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
  rw [hsplit, hsub, hsub_conj]; ring

end JacobiAndPointCounts

/- ==========================================================================
   Section 4B: Finite-Ring Gauss Sums, Quartic & Cubic Reciprocity,
   Supplementary Laws & Hecke Characters for `E_A` and `E_B`
   ========================================================================== -/

section ReciprocityAndHeckeChars

open QuadRing

/- --- Finite quotient ring `QuadRingMod β q = QuadRing β / (q)` --- -/

private structure QuadRingMod (β q : ℕ) where
  re : ZMod q
  im : ZMod q
  deriving DecidableEq

namespace QuadRingMod

private lemma ext {β q : ℕ} {z w : QuadRingMod β q} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z; cases w; simp only [QuadRingMod.mk.injEq]; exact ⟨hre, him⟩

private lemma ext_iff {β q : ℕ} {z w : QuadRingMod β q} : z = w ↔ z.re = w.re ∧ z.im = w.im := by
  cases z; cases w; exact Iff.of_eq (QuadRingMod.mk.injEq _ _ _ _)

variable {β q : ℕ}

private instance : Zero (QuadRingMod β q) := ⟨⟨0, 0⟩⟩
private instance : One (QuadRingMod β q) := ⟨⟨1, 0⟩⟩
private instance : Add (QuadRingMod β q) := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
private instance : Neg (QuadRingMod β q) := ⟨fun z => ⟨-z.re, -z.im⟩⟩
private instance : Sub (QuadRingMod β q) := ⟨fun z w => ⟨z.re - w.re, z.im - w.im⟩⟩
private instance : Mul (QuadRingMod β q) :=
  ⟨fun z w => ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re + (β : ZMod q) * (z.im * w.im)⟩⟩
private def conj (z : QuadRingMod β q) : QuadRingMod β q := ⟨z.re + (β : ZMod q) * z.im, -z.im⟩

@[simp] private lemma zero_re : (0 : QuadRingMod β q).re = 0 := rfl
@[simp] private lemma zero_im : (0 : QuadRingMod β q).im = 0 := rfl
@[simp] private lemma one_re : (1 : QuadRingMod β q).re = 1 := rfl
@[simp] private lemma one_im : (1 : QuadRingMod β q).im = 0 := rfl
@[simp] private lemma add_re (z w : QuadRingMod β q) : (z + w).re = z.re + w.re := rfl
@[simp] private lemma add_im (z w : QuadRingMod β q) : (z + w).im = z.im + w.im := rfl
@[simp] private lemma neg_re (z : QuadRingMod β q) : (-z).re = -z.re := rfl
@[simp] private lemma neg_im (z : QuadRingMod β q) : (-z).im = -z.im := rfl
@[simp] private lemma sub_re (z w : QuadRingMod β q) : (z - w).re = z.re - w.re := rfl
@[simp] private lemma sub_im (z w : QuadRingMod β q) : (z - w).im = z.im - w.im := rfl
@[simp] private lemma mul_re (z w : QuadRingMod β q) : (z * w).re = z.re * w.re - z.im * w.im := rfl
@[simp] private lemma mul_im (z w : QuadRingMod β q) :
    (z * w).im = z.re * w.im + z.im * w.re + (β : ZMod q) * (z.im * w.im) := rfl

private instance : CommRing (QuadRingMod β q) where
  add_assoc a b c := by apply QuadRingMod.ext <;> simp [add_assoc]
  zero_add a := by apply QuadRingMod.ext <;> simp
  add_zero a := by apply QuadRingMod.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg a b := by apply QuadRingMod.ext <;> simp [sub_eq_add_neg]
  neg_add_cancel a := by apply QuadRingMod.ext <;> simp
  add_comm a b := by apply QuadRingMod.ext <;> simp [add_comm]
  mul_assoc a b c := by apply QuadRingMod.ext <;> simp <;> ring
  one_mul a := by apply QuadRingMod.ext <;> simp
  mul_one a := by apply QuadRingMod.ext <;> simp
  zero_mul a := by apply QuadRingMod.ext <;> simp
  mul_zero a := by apply QuadRingMod.ext <;> simp
  left_distrib a b c := by apply QuadRingMod.ext <;> simp <;> ring
  right_distrib a b c := by apply QuadRingMod.ext <;> simp <;> ring
  mul_comm a b := by apply QuadRingMod.ext <;> simp <;> ring

@[simp] private lemma natCast_re (n : ℕ) : ((n : QuadRingMod β q)).re = (n : ZMod q) := by
  induction n with
  | zero => simp
  | succ k ih => simp [ih]

@[simp] private lemma natCast_im (n : ℕ) : ((n : QuadRingMod β q)).im = 0 := by
  induction n with
  | zero => simp
  | succ k ih => simp [ih]

private lemma charP_of_pos {q : ℕ} (hq : 0 < q) : CharP (QuadRingMod β q) q := by
  have : NeZero q := ⟨hq.ne'⟩
  refine ⟨fun n => ?_⟩
  simp [QuadRingMod.ext_iff, ZMod.natCast_eq_zero_iff]

/-- Canonical reduction hom `QuadRing β →+* QuadRingMod β q`. -/
private def ofQuadRing (β q : ℕ) : QuadRing β →+* QuadRingMod β q where
  toFun z := ⟨(z.re : ZMod q), (z.im : ZMod q)⟩
  map_one' := by apply QuadRingMod.ext <;> simp
  map_mul' z w := by
    apply QuadRingMod.ext
    · simp [QuadRing.mul_re]
    · simp [QuadRing.mul_im]; ring
  map_zero' := by apply QuadRingMod.ext <;> simp
  map_add' z w := by apply QuadRingMod.ext <;> simp [QuadRing.add_re, QuadRing.add_im]

private lemma ofQuadRing_conj (β q : ℕ) (z : QuadRing β) :
    ofQuadRing β q z.conj = (ofQuadRing β q z).conj := by
  apply QuadRingMod.ext <;> simp [ofQuadRing, QuadRing.conj, QuadRingMod.conj]

private lemma ofQuadRing_periodic (β q : ℕ) (z : QuadRing β) (k₁ k₂ : ℤ) :
    ofQuadRing β q ⟨z.re + (q : ℤ) * k₁, z.im + (q : ℤ) * k₂⟩ = ofQuadRing β q z := by
  apply QuadRingMod.ext <;> simp [ofQuadRing]

private lemma pow_prime_mod3_eq_conj {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 3) (z : QuadRingMod 0 q) :
    z ^ q = z.conj := by
  have : Fact q.Prime := ⟨hq⟩
  have : CharP (QuadRingMod 0 q) q := charP_of_pos hq.pos
  have hz : z = ⟨z.re, 0⟩ + ⟨z.im, 0⟩ * ⟨0, 1⟩ := by apply QuadRingMod.ext <;> simp
  have hcast : ∀ a : ZMod q, (⟨a, 0⟩ : QuadRingMod 0 q) ^ q = ⟨a, 0⟩ := fun a => by
    have hpow : ∀ n : ℕ, (⟨a, 0⟩ : QuadRingMod 0 q) ^ n = ⟨a ^ n, 0⟩ := fun n => by
      induction n with
      | zero => apply QuadRingMod.ext <;> simp
      | succ n ih => rw [pow_succ, ih]; apply QuadRingMod.ext <;> simp [pow_succ]
    rw [hpow, ZMod.pow_card]
  have hi4 : (⟨0, 1⟩ : QuadRingMod 0 q) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, sq]
    apply QuadRingMod.ext <;> simp
  have hiq : (⟨0, 1⟩ : QuadRingMod 0 q) ^ q = ⟨0, -1⟩ := by
    have hstep := congrArg (fun k => (⟨0, 1⟩ : QuadRingMod 0 q) ^ k) (show q = 4 * (q / 4) + 3 by omega)
    rw [hstep, pow_add, pow_mul, hi4, one_pow, one_mul,
      show (3 : ℕ) = 2 + 1 by rfl, pow_add, sq, pow_one]
    apply QuadRingMod.ext <;> simp
  conv_lhs => rw [hz]
  rw [add_pow_char, mul_pow, hcast, hcast, hiq]
  apply QuadRingMod.ext <;> simp [QuadRingMod.conj]

private lemma pow_prime_mod2_eq_conj {q : ℕ} (hq : q.Prime) (hq3 : q % 3 = 2) (z : QuadRingMod 1 q) :
    z ^ q = z.conj := by
  have : Fact q.Prime := ⟨hq⟩
  have : CharP (QuadRingMod 1 q) q := charP_of_pos hq.pos
  have hz : z = ⟨z.re, 0⟩ + ⟨z.im, 0⟩ * ⟨0, 1⟩ := by apply QuadRingMod.ext <;> simp
  have hcast : ∀ a : ZMod q, (⟨a, 0⟩ : QuadRingMod 1 q) ^ q = ⟨a, 0⟩ := fun a => by
    have hpow : ∀ n : ℕ, (⟨a, 0⟩ : QuadRingMod 1 q) ^ n = ⟨a ^ n, 0⟩ := fun n => by
      induction n with
      | zero => apply QuadRingMod.ext <;> simp
      | succ n ih => rw [pow_succ, ih]; apply QuadRingMod.ext <;> simp [pow_succ]
    rw [hpow, ZMod.pow_card]
  have hθq : (⟨0, 1⟩ : QuadRingMod 1 q) ^ q = ⟨1, -1⟩ := by
    rcases eq_or_ne q 2 with rfl | hq2
    · rw [sq]; apply QuadRingMod.ext <;> simp
    · have hqo : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq2
      have h6 : (⟨0, 1⟩ : QuadRingMod 1 q) ^ 6 = 1 := by
        have h3 : (⟨0, 1⟩ : QuadRingMod 1 q) ^ 3 = -1 := by
          rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, sq, pow_one]; apply QuadRingMod.ext <;> simp
        rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, h3]; apply QuadRingMod.ext <;> simp
      have hstep := congrArg (fun k => (⟨0, 1⟩ : QuadRingMod 1 q) ^ k) (show q = 6 * (q / 6) + 5 by omega)
      rw [hstep, pow_add, pow_mul, h6, one_pow, one_mul,
        show (5 : ℕ) = 3 + 2 by rfl, pow_add,
        show (3 : ℕ) = 2 + 1 by rfl, pow_add, sq, pow_one]
      apply QuadRingMod.ext <;> simp
  conv_lhs => rw [hz]
  rw [add_pow_char, mul_pow, hcast, hcast, hθq]
  apply QuadRingMod.ext <;> simp [QuadRingMod.conj]

end QuadRingMod

/- --- Formal Gauss Sums in `AddMonoidAlgebra R (ZMod p)` --- -/

section FormalGaussSum

variable {R : Type*} [CommRing R]

private noncomputable def gaussSum {p : ℕ} [NeZero p] (χ : ZMod p → R) :
    AddMonoidAlgebra R (ZMod p) :=
  ∑ t : ZMod p, AddMonoidAlgebra.single t (χ t)

private noncomputable def phiSum (R : Type*) [CommRing R] (p : ℕ) [NeZero p] :
    AddMonoidAlgebra R (ZMod p) :=
  ∑ t : ZMod p, AddMonoidAlgebra.single t (1 : R)

private lemma gaussSum_coeff {p : ℕ} [NeZero p] (χ : ZMod p → R) (s : ZMod p) :
    (gaussSum χ).coeff s = χ s := by
  simp only [gaussSum, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
    Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_ite_eq' Finset.univ s χ, if_pos (Finset.mem_univ s)]

private lemma phiSum_coeff {p : ℕ} [NeZero p] (s : ZMod p) :
    (phiSum R p).coeff s = 1 := by
  simp only [phiSum, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
    Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_ite_eq' Finset.univ s (fun _ => (1 : R)), if_pos (Finset.mem_univ s)]

private lemma addMonoidAlgebra_ext {p : ℕ} {f g : AddMonoidAlgebra R (ZMod p)}
    (h : ∀ s : ZMod p, f.coeff s = g.coeff s) : f = g :=
  AddMonoidAlgebra.ext (Finsupp.ext h)

private lemma addMonoidAlgebra_eq_sum_single {p : ℕ} [NeZero p] (f : AddMonoidAlgebra R (ZMod p)) :
    f = ∑ t : ZMod p, AddMonoidAlgebra.single t (f.coeff t) := by
  apply addMonoidAlgebra_ext; intro x
  simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
    Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_ite_eq' Finset.univ x (fun t => f.coeff t), if_pos (Finset.mem_univ x)]

private lemma addMonoidAlgebra_mul_coeff {p : ℕ} [NeZero p] (u v : AddMonoidAlgebra R (ZMod p)) (s : ZMod p) :
    (u * v).coeff s = ∑ t : ZMod p, u.coeff t * v.coeff (s - t) := by
  conv_lhs => rw [addMonoidAlgebra_eq_sum_single u, addMonoidAlgebra_eq_sum_single v]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, AddMonoidAlgebra.single_mul_single]
  simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
    Finsupp.finsetSum_apply, Finsupp.single_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  have : (∑ r : ZMod p, if t + r = s then u.coeff t * v.coeff r else 0) =
      ∑ r : ZMod p, if r = s - t then u.coeff t * v.coeff r else 0 :=
    Finset.sum_congr rfl fun r _ => by
      have hiff : t + r = s ↔ r = s - t := ⟨fun h => eq_sub_of_add_eq' h, fun h => by rw [h]; ring⟩
      exact if_congr hiff rfl rfl
  rw [this, Finset.sum_ite_eq' Finset.univ (s - t) (fun r => u.coeff t * v.coeff r), if_pos (Finset.mem_univ _)]

private lemma gaussSum_mul_phiSum {p : ℕ} [NeZero p] {χ : ZMod p → R}
    (hsum : (∑ t : ZMod p, χ t) = 0) : gaussSum χ * phiSum R p = 0 := by
  apply addMonoidAlgebra_ext; intro s
  rw [addMonoidAlgebra_mul_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  simp_rw [gaussSum_coeff, phiSum_coeff, mul_one]
  exact hsum

private lemma single_zero_mul_apply {p : ℕ} [NeZero p] (c : R) (f : AddMonoidAlgebra R (ZMod p)) (s : ZMod p) :
    (AddMonoidAlgebra.single (0 : ZMod p) c * f).coeff s = c * f.coeff s := by
  conv_lhs => rw [addMonoidAlgebra_eq_sum_single f]
  rw [Finset.mul_sum]
  simp only [AddMonoidAlgebra.single_mul_single, zero_add, AddMonoidAlgebra.coeff_sum,
    AddMonoidAlgebra.coeff_single, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_ite_eq' Finset.univ s (fun t => c * f.coeff t), if_pos (Finset.mem_univ s)]

private lemma gaussSum_mul_gaussSum {p : ℕ} [Fact p.Prime] {χ ψ : ZMod p → R}
    (hχ0 : χ 0 = 0) (_hψ0 : ψ 0 = 0)
    (hχm : ∀ x y, χ (x * y) = χ x * χ y) (hψm : ∀ x y, ψ (x * y) = ψ x * ψ y)
    (hχψs : (∑ t : ZMod p, χ t * ψ t) = 0) :
    gaussSum χ * gaussSum ψ =
      AddMonoidAlgebra.single (0 : ZMod p) (∑ x : ZMod p, χ x * ψ (1 - x)) *
        gaussSum (fun t => χ t * ψ t) := by
  apply addMonoidAlgebra_ext; intro s
  rw [single_zero_mul_apply, gaussSum_coeff, addMonoidAlgebra_mul_coeff]
  simp_rw [gaussSum_coeff]
  by_cases hs : s = 0
  · subst hs
    rw [hχ0, zero_mul, mul_zero]
    have hneg : (∑ x : ZMod p, χ x * ψ (0 - x)) = ψ (-1) * ∑ x : ZMod p, χ x * ψ x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [zero_sub, show -x = (-1) * x by ring, hψm]; ring
    rw [hneg, hχψs, mul_zero]
  · rw [Finset.sum_mul]
    refine Finset.sum_bij (fun x _ => s⁻¹ * x) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => mul_left_cancel₀ (inv_ne_zero hs) h)
      (fun t _ => ⟨s * t, Finset.mem_univ _, by rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]⟩)
      (fun x _ => ?_)
    set t := s⁻¹ * x
    have hx : x = s * t := by dsimp only [t]; rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]
    have hsx : s - x = s * (1 - t) := by rw [hx]; ring
    rw [hsx, hx, hχm, hψm]; ring

private lemma gaussSum_mul_inv {p : ℕ} [Fact p.Prime] {χ : ZMod p → R}
    (hχ0 : χ 0 = 0)
    (hχm : ∀ x y, χ (x * y) = χ x * χ y)
    (hχinv : ∀ x ≠ 0, χ x * χ x⁻¹ = 1)
    (hχs : (∑ t : ZMod p, χ t) = 0) :
    gaussSum χ * gaussSum (fun t => if t = 0 then 0 else χ t⁻¹) =
      AddMonoidAlgebra.single (0 : ZMod p) (χ (-1)) *
        (AddMonoidAlgebra.single (0 : ZMod p) (p : R) - phiSum R p) := by
  apply addMonoidAlgebra_ext; intro s
  rw [single_zero_mul_apply, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, phiSum_coeff, addMonoidAlgebra_mul_coeff]
  simp_rw [gaussSum_coeff]
  by_cases hs : s = 0
  · subst hs
    rw [if_pos rfl]
    have hterm : ∀ x : ZMod p, χ x * (if 0 - x = 0 then 0 else χ (0 - x)⁻¹) =
        if x = 0 then 0 else χ (-1) := fun x => by
      by_cases hx : x = 0
      · subst hx; simp [hχ0]
      · rw [if_neg (by simpa using hx), if_neg hx, zero_sub, inv_neg,
          show -x⁻¹ = (-1) * x⁻¹ by ring, hχm, mul_comm (χ (-1)), ← mul_assoc, hχinv x hx, one_mul]
    simp_rw [hterm]
    have hsum : (∑ x : ZMod p, if x = 0 then (0 : R) else χ (-1)) = ((p - 1 : ℕ) : R) * χ (-1) := by
      have hfilt : (∑ x : ZMod p, if x = 0 then (0 : R) else χ (-1)) =
          ∑ _x ∈ (Finset.univ : Finset (ZMod p)).erase 0, χ (-1) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), if_pos rfl, zero_add]
        refine Finset.sum_congr rfl fun x hx => by rw [if_neg (Finset.ne_of_mem_erase hx)]
      rw [hfilt, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
        Finset.card_univ, ZMod.card, nsmul_eq_mul]
    rw [hsum, Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one]; ring
  · rw [if_neg (Ne.symm hs), zero_sub, mul_neg, mul_one]
    have hbij : (∑ x : ZMod p, χ x * (if s - x = 0 then 0 else χ (s - x)⁻¹)) =
        ∑ w ∈ (Finset.univ : Finset (ZMod p)).erase (-1), χ w := by
      have h1 : (∑ x : ZMod p, χ x * (if s - x = 0 then 0 else χ (s - x)⁻¹)) =
          ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase s, χ (x * (s - x)⁻¹) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), sub_self, if_pos rfl, mul_zero, zero_add]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hne : s - x ≠ 0 := sub_ne_zero.mpr (Ne.symm (Finset.ne_of_mem_erase hx))
        rw [if_neg hne, ← hχm]
      rw [h1]
      refine Finset.sum_bij (fun x _ => x * (s - x)⁻¹) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro x hx
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        have hne : s - x ≠ 0 := sub_ne_zero.mpr (Ne.symm (Finset.ne_of_mem_erase hx))
        intro hEq
        have := congrArg (· * (s - x)) hEq
        rw [inv_mul_cancel_right₀ hne] at this
        exact hs (by linear_combination this)
      · intro x₁ hx1 x₂ hx2 hEq
        have h1ne : s - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm (Finset.ne_of_mem_erase hx1))
        have h2ne : s - x₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm (Finset.ne_of_mem_erase hx2))
        have hcross : x₁ * (s - x₂) = x₂ * (s - x₁) := by field_simp [h1ne, h2ne] at hEq; linear_combination hEq
        have : s * (x₁ - x₂) = 0 := by linear_combination hcross
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hs)
      · intro w hw
        have hw1 : w + 1 ≠ 0 := fun h => (Finset.ne_of_mem_erase hw) (eq_neg_of_add_eq_zero_left h)
        let x : ZMod p := s * w * (w + 1)⁻¹
        have hxs : x ≠ s := fun h => by
          have := congrArg (· * (w + 1)) h
          dsimp only [x] at this; rw [inv_mul_cancel_right₀ hw1] at this
          exact hs (by linear_combination -this)
        refine ⟨x, Finset.mem_erase.mpr ⟨hxs, Finset.mem_univ _⟩, ?_⟩
        have hsx : s - x = s * (w + 1)⁻¹ := by
          dsimp only [x]; field_simp [hw1]; ring
        rw [hsx]; dsimp only [x]; field_simp [hs, hw1]
    rw [hbij]
    have htot := Finset.add_sum_erase Finset.univ χ (Finset.mem_univ (-1 : ZMod p))
    rw [hχs] at htot
    exact eq_neg_of_add_eq_zero_right htot

private lemma addMonoidAlgebra_charP {p q : ℕ} [NeZero p] [CharP R q] :
    CharP (AddMonoidAlgebra R (ZMod p)) q := by
  refine ⟨fun n => ?_⟩
  have hnat : ∀ s : ZMod p, ((n : AddMonoidAlgebra R (ZMod p)).coeff s) = if s = 0 then (n : R) else 0 := by
    intro s
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, Nat.cast_succ, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih,
        AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases hs : s = 0 <;> simp [hs, eq_comm]
  constructor
  · intro h0
    have := congrArg (fun f : AddMonoidAlgebra R (ZMod p) => f.coeff 0) h0
    rw [hnat 0, if_pos rfl, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    exact (CharP.cast_eq_zero_iff R q n).mp this
  · intro hd
    apply addMonoidAlgebra_ext; intro s
    rw [hnat s, (CharP.cast_eq_zero_iff R q n).mpr hd]; simp

private noncomputable def mapCoeffRingHom {p : ℕ} [NeZero p] {S : Type*} [CommRing S] (f : R →+* S) :
    AddMonoidAlgebra R (ZMod p) →+* AddMonoidAlgebra S (ZMod p) where
  toFun x := ∑ t : ZMod p, AddMonoidAlgebra.single t (f (x.coeff t))
  map_one' := by
    apply addMonoidAlgebra_ext; intro s
    simp only [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
      Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [Finset.sum_ite_eq' Finset.univ s (fun t => f (if 0 = t then 1 else 0)), if_pos (Finset.mem_univ s)]
    by_cases hs : (0 : ZMod p) = s <;> simp [hs]
  map_mul' x y := by
    have hcoeff : ∀ (a : AddMonoidAlgebra R (ZMod p)) (s : ZMod p),
        (∑ t : ZMod p, AddMonoidAlgebra.single t (f (a.coeff t))).coeff s = f (a.coeff s) := fun a s => by
      simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
        Finsupp.finsetSum_apply, Finsupp.single_apply]
      rw [Finset.sum_ite_eq' Finset.univ s (fun t => f (a.coeff t)), if_pos (Finset.mem_univ s)]
    apply addMonoidAlgebra_ext; intro s
    rw [hcoeff (x * y) s, addMonoidAlgebra_mul_coeff, addMonoidAlgebra_mul_coeff, map_sum]
    refine Finset.sum_congr rfl fun t _ => by rw [map_mul, hcoeff, hcoeff]
  map_zero' := by
    apply addMonoidAlgebra_ext; intro s
    simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_zero,
      Finsupp.finsetSum_apply, Finsupp.single_apply, Finsupp.zero_apply, map_zero, ite_self,
      Finset.sum_const_zero]
  map_add' x y := by
    apply addMonoidAlgebra_ext; intro s
    simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
      Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [Finset.sum_ite_eq' Finset.univ s, Finset.sum_ite_eq' Finset.univ s,
      Finset.sum_ite_eq' Finset.univ s, if_pos (Finset.mem_univ s), if_pos (Finset.mem_univ s),
      if_pos (Finset.mem_univ s), map_add]

private lemma mapCoeffRingHom_coeff {p : ℕ} [NeZero p] {S : Type*} [CommRing S] (f : R →+* S)
    (x : AddMonoidAlgebra R (ZMod p)) (s : ZMod p) :
    (mapCoeffRingHom f x).coeff s = f (x.coeff s) := by
  simp only [mapCoeffRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
    Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_ite_eq' Finset.univ s (fun t => f (x.coeff t)), if_pos (Finset.mem_univ s)]

private lemma mapCoeffRingHom_single {p : ℕ} [NeZero p] {S : Type*} [CommRing S] (f : R →+* S)
    (t : ZMod p) (c : R) :
    mapCoeffRingHom f (AddMonoidAlgebra.single t c) = AddMonoidAlgebra.single t (f c) := by
  apply addMonoidAlgebra_ext; intro s
  rw [mapCoeffRingHom_coeff, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, Finsupp.single_apply]
  by_cases h : t = s <;> simp [h]

private lemma finset_sum_pow_char {A : Type*} [CommSemiring A] {ι : Type*} (s : Finset ι)
    (f : ι → A) (q : ℕ) [Fact q.Prime] [CharP A q] :
    (∑ i ∈ s, f i) ^ q = ∑ i ∈ s, f i ^ q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [(Fact.out : q.Prime).ne_zero]
  | insert a t ha ih => rw [Finset.sum_insert ha, add_pow_char, ih, Finset.sum_insert ha]

private lemma single_pow {p : ℕ} [NeZero p] (t : ZMod p) (c : R) (n : ℕ) :
    (AddMonoidAlgebra.single t c) ^ n = AddMonoidAlgebra.single ((n : ZMod p) * t) (c ^ n) := by
  induction n with
  | zero => simp [AddMonoidAlgebra.one_def]
  | succ k ih =>
    rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, pow_succ, Nat.cast_succ, add_mul, one_mul]

private lemma gaussSum_pow_char {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [CharP R q]
    (hqp : q ≠ p) {χ χ' : ZMod p → R}
    (hpow : ∀ t : ZMod p, χ t ^ q = χ' t)
    (hχ'm : ∀ x y, χ' (x * y) = χ' x * χ' y) :
    (gaussSum χ) ^ q = AddMonoidAlgebra.single (0 : ZMod p) (χ' (q : ZMod p)⁻¹) * gaussSum χ' := by
  have : CharP (AddMonoidAlgebra R (ZMod p)) q := addMonoidAlgebra_charP
  have hqne : (q : ZMod p) ≠ 0 := by
    intro h0
    have hd := (ZMod.natCast_eq_zero_iff q p).mp h0
    exact hqp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (Fact.out : q.Prime)).mp hd).symm
  rw [gaussSum, finset_sum_pow_char]
  simp_rw [single_pow, hpow]
  apply addMonoidAlgebra_ext; intro s
  rw [single_zero_mul_apply, gaussSum_coeff]
  simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
    Finsupp.finsetSum_apply, Finsupp.single_apply]
  have hiff : ∀ t : ZMod p, (q : ZMod p) * t = s ↔ t = (q : ZMod p)⁻¹ * s := fun t => by
    constructor
    · intro h; rw [← h, ← mul_assoc, inv_mul_cancel₀ hqne, one_mul]
    · intro h; rw [h, ← mul_assoc, mul_inv_cancel₀ hqne, one_mul]
  have hsum : (∑ t : ZMod p, if (q : ZMod p) * t = s then χ' t else 0) =
      ∑ t : ZMod p, if t = (q : ZMod p)⁻¹ * s then χ' t else 0 :=
    Finset.sum_congr rfl fun t _ => by simp [hiff t]
  rw [hsum, Finset.sum_ite_eq' Finset.univ ((q : ZMod p)⁻¹ * s) χ', if_pos (Finset.mem_univ _), hχ'm]

private lemma single_sub_phiSum_pow_mul_gaussSum {p : ℕ} [NeZero p] {χ : ZMod p → R}
    (hsum : (∑ t : ZMod p, χ t) = 0) (c : R) (k : ℕ) :
    (AddMonoidAlgebra.single (0 : ZMod p) c - phiSum R p) ^ k * gaussSum χ =
      AddMonoidAlgebra.single (0 : ZMod p) (c ^ k) * gaussSum χ := by
  induction k with
  | zero => simp [AddMonoidAlgebra.one_def]
  | succ k ih =>
    rw [pow_succ', mul_assoc, ih, sub_mul, ← mul_assoc, AddMonoidAlgebra.single_mul_single, zero_add,
      ← pow_succ', mul_comm (phiSum R p), mul_assoc (AddMonoidAlgebra.single (0 : ZMod p) (c ^ k)),
      gaussSum_mul_phiSum hsum, mul_zero, sub_zero]

end FormalGaussSum

/- --- Quartic Reciprocity (Odd primes `q ≠ p`) & Supplementary Law for `2` --- -/

private lemma chi4Ring_gauss_identities {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    (ϖ : QuadRing 0) (hϖn : ϖ.norm = p) (hϖp : isPrimary0 ϖ)
    {R : Type*} [CommRing R] (f : QuadRing 0 →+* R) :
    let hp : p.Prime := Fact.out
    let χ : ZMod p → R := fun x => f (chi4Ring hp hp4 ϖ hϖn x)
    let χi : ZMod p → R := fun x => if x = 0 then 0 else f (chi4Ring hp hp4 ϖ hϖn x⁻¹)
    (gaussSum χ) ^ 4 =
      AddMonoidAlgebra.single (0 : ZMod p) (f (ϖ ^ 2)) *
        (AddMonoidAlgebra.single (0 : ZMod p) (p : R) - phiSum R p) ∧
    (gaussSum χ) ^ 3 =
      AddMonoidAlgebra.single (0 : ZMod p) (f (chi4Ring hp hp4 ϖ hϖn (-1)) * f (ϖ ^ 2)) * gaussSum χi := by
  intro hp χ χi
  let χ2 : ZMod p → R := fun x => ((chi2Int p x : ℤ) : R)
  have hχ0 : χ 0 = 0 := by simp [χ, chi4Ring_zero]
  have hχm : ∀ x y, χ (x * y) = χ x * χ y := fun x y => by simp [χ, chi4Ring_mul]
  have hχs : (∑ t : ZMod p, χ t) = 0 := by
    have h0 : (∑ t : ZMod p, chi4Ring hp hp4 ϖ hϖn t) = 0 :=
      toComplex_injective (Or.inl rfl) (by rw [map_sum, map_zero]; exact chi4_sum_eq_zero hp4 ϖ hϖn)
    simp only [χ, ← map_sum, h0, map_zero]
  have hχ20 : χ2 0 = 0 := by simp [χ2, chi2Int_zero]
  have hχ2m : ∀ x y, χ2 (x * y) = χ2 x * χ2 y := fun x y => by simp [χ2, chi2Int_mul]
  have hχ2s : (∑ t : ZMod p, χ2 t) = 0 := by
    simp only [χ2, ← Int.cast_sum, chi2Int_sum_eq_zero p (by omega), Int.cast_zero]
  have hχsq : ∀ t : ZMod p, χ t * χ t = χ2 t := fun t => by
    dsimp only [χ, χ2]
    rw [← map_mul, ← sq, chi4Ring_sq, map_intCast]
  have hχχ2 : ∀ t : ZMod p, χ t * χ2 t = χi t := fun t => by
    by_cases ht : t = 0
    · subst ht; simp [χ, χ2, χi, chi4Ring_zero]
    · simp only [χ, χ2, χi, if_neg ht]
      have h3 : chi4Ring hp hp4 ϖ hϖn t * ((chi2Int p t : ℤ) : QuadRing 0) = chi4Ring hp hp4 ϖ hϖn t⁻¹ := by
        rw [← chi4Ring_conj_eq_inv hp hp4 ϖ hϖn ht, ← chi4Ring_sq hp hp4 ϖ hϖn t]
        have hm := chi4Ring_mem_units hp hp4 ϖ hϖn ht
        simp only [unitFinset, ite_true, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h | h <;> rw [h] <;> decide
      have := congrArg f h3
      simpa using this
  have hχis : (∑ t : ZMod p, χi t) = 0 := by
    have hbij : (∑ t : ZMod p, χi t) = ∑ t : ZMod p, χ t := by
      refine Finset.sum_bij (fun t _ => if t = 0 then 0 else t⁻¹) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => by
          by_cases ha : a = 0 <;> by_cases hb : b = 0
          · rw [ha, hb]
          · rw [if_pos ha, if_neg hb] at h; exact absurd h.symm (inv_ne_zero hb)
          · rw [if_neg ha, if_pos hb] at h; exact absurd h (inv_ne_zero ha)
          · rw [if_neg ha, if_neg hb] at h; exact inv_injective h)
        (fun y _ => ⟨if y = 0 then 0 else y⁻¹, Finset.mem_univ _, by by_cases hy : y = 0 <;> simp [hy]⟩)
        (fun t _ => by by_cases ht : t = 0 <;> simp [χi, χ, ht, chi4Ring_zero])
    rw [hbij, hχs]
  have hχinv : ∀ x ≠ 0, χ x * χ x⁻¹ = 1 := fun x hx => by
    simp only [χ, ← map_mul, ← chi4Ring_mul, mul_inv_cancel₀ hx, chi4Ring_one, map_one]
  have hχ2inv : ∀ x ≠ 0, χ2 x * χ2 x⁻¹ = 1 := fun x hx => by
    simp only [χ2, ← Int.cast_mul, ← chi2Int_mul, mul_inv_cancel₀ hx, chi2Int_one, Int.cast_one]
  have hχ2_neg1 : χ2 (-1) = 1 := by
    simp only [χ2]
    have : chi2Int p (-1) = 1 := by
      rw [show (-1 : ZMod p) = ((-1 : ℤ) : ZMod p) by simp, chi2Int_cast_int,
        legendreSym.at_neg_one (by omega : p ≠ 2), ZMod.χ₄_nat_mod_four, hp4]; decide
    simp [this]
  have hJ42 : (∑ x : ZMod p, χ x * χ2 (1 - x)) = -f ϖ := by
    have := congrArg f (jacobi42_ring_eq_neg hp4 ϖ hϖn hϖp)
    simpa [χ, χ2, map_sum, map_mul, map_intCast, map_neg] using this
  -- `G(χ) * G(χ) = J(χ, χ) * G(χ2)` and `G(χ) * G(χ2) = (-f ϖ) * G(χi)`
  have hG2 : gaussSum χ * gaussSum χ =
      AddMonoidAlgebra.single (0 : ZMod p) (∑ x : ZMod p, χ x * χ (1 - x)) * gaussSum χ2 := by
    have h := gaussSum_mul_gaussSum hχ0 hχ0 hχm hχm (by simp_rw [hχsq]; exact hχ2s)
    simpa [hχsq] using h
  have hGχ2 : gaussSum χ * gaussSum χ2 = AddMonoidAlgebra.single (0 : ZMod p) (-f ϖ) * gaussSum χi := by
    have h := gaussSum_mul_gaussSum hχ0 hχ20 hχm hχ2m (by simp_rw [hχχ2]; exact hχis)
    simpa [hχχ2, hJ42] using h
  have hGχi : gaussSum χ * gaussSum χi =
      AddMonoidAlgebra.single (0 : ZMod p) (χ (-1)) *
        (AddMonoidAlgebra.single (0 : ZMod p) (p : R) - phiSum R p) :=
    gaussSum_mul_inv hχ0 hχm hχinv hχs
  have hG2sq : gaussSum χ2 * gaussSum χ2 =
      AddMonoidAlgebra.single (0 : ZMod p) (p : R) - phiSum R p := by
    have hchi2_self : (fun t : ZMod p => if t = 0 then (0 : R) else χ2 t⁻¹) = χ2 := by
      ext t
      by_cases ht : t = 0
      · subst ht; simp [hχ20]
      · rw [if_neg ht]
        have h1 : chi2Int p t * chi2Int p t⁻¹ = 1 := by rw [← chi2Int_mul, mul_inv_cancel₀ ht, chi2Int_one]
        have h2 : chi2Int p t ^ 2 = 1 := chi2Int_sq_of_ne_zero p ht
        have h3 : chi2Int p t⁻¹ = chi2Int p t := by
          rcases sq_eq_one_iff.mp h2 with h | h <;> rw [h] at h1 ⊢ <;> linarith
        simp [χ2, h3]
    have h := gaussSum_mul_inv hχ20 hχ2m hχ2inv hχ2s
    rw [hchi2_self, hχ2_neg1] at h
    rw [← AddMonoidAlgebra.one_def, one_mul] at h
    exact h
  -- Deduce `J(χ, χ) = -χ(-1) * f ϖ` by comparing `G(χ)^2 * G(χ2)` at `single 1`!
  have hJ44 : (∑ x : ZMod p, χ x * χ (1 - x)) = -χ (-1) * f ϖ := by
    have hA : (gaussSum χ * gaussSum χ) * gaussSum χ2 =
        AddMonoidAlgebra.single (0 : ZMod p) (∑ x : ZMod p, χ x * χ (1 - x)) *
          (AddMonoidAlgebra.single (0 : ZMod p) (p : R) - phiSum R p) := by
      rw [hG2, mul_assoc, hG2sq]
    have hB : (gaussSum χ * gaussSum χ) * gaussSum χ2 =
        AddMonoidAlgebra.single (0 : ZMod p) (-f ϖ * χ (-1)) *
          (AddMonoidAlgebra.single (0 : ZMod p) (p : R) - phiSum R p) := by
      calc (gaussSum χ * gaussSum χ) * gaussSum χ2
          = gaussSum χ * (gaussSum χ * gaussSum χ2) := by ring
        _ = gaussSum χ * (AddMonoidAlgebra.single (0 : ZMod p) (-f ϖ) * gaussSum χi) := by rw [hGχ2]
        _ = AddMonoidAlgebra.single (0 : ZMod p) (-f ϖ) * (gaussSum χ * gaussSum χi) := by ring
        _ = AddMonoidAlgebra.single (0 : ZMod p) (-f ϖ) *
            (AddMonoidAlgebra.single (0 : ZMod p) (χ (-1)) *
              (AddMonoidAlgebra.single (0 : ZMod p) (p : R) - phiSum R p)) := by rw [hGχi]
        _ = AddMonoidAlgebra.single (0 : ZMod p) (-f ϖ * χ (-1)) *
            (AddMonoidAlgebra.single (0 : ZMod p) (p : R) - phiSum R p) := by
          rw [← mul_assoc, AddMonoidAlgebra.single_mul_single, zero_add]
    have hEq := congrArg (fun g : AddMonoidAlgebra R (ZMod p) => g.coeff (1 : ZMod p)) (hA.symm.trans hB)
    rw [single_zero_mul_apply, single_zero_mul_apply, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      if_neg (zero_ne_one : (0 : ZMod p) ≠ 1), phiSum_coeff, zero_sub, mul_neg, mul_one, mul_neg, mul_one] at hEq
    linear_combination -hEq
  have hχneg1_sq : χ (-1) ^ 2 = 1 := by
    have : chi4Ring hp hp4 ϖ hϖn (-1) ^ 2 = 1 := by
      rw [chi4Ring_neg_one hp hp4 ϖ hϖn hϖp, ← pow_mul, mul_comm, pow_mul]
      simp
    have := congrArg f this; simpa [χ] using this
  constructor
  · calc (gaussSum χ) ^ 4 = (gaussSum χ * gaussSum χ) * (gaussSum χ * gaussSum χ) := by ring
      _ = (AddMonoidAlgebra.single (0 : ZMod p) (-χ (-1) * f ϖ) * gaussSum χ2) *
          (AddMonoidAlgebra.single (0 : ZMod p) (-χ (-1) * f ϖ) * gaussSum χ2) := by rw [hG2, hJ44]
      _ = (AddMonoidAlgebra.single (0 : ZMod p) (-χ (-1) * f ϖ) * AddMonoidAlgebra.single (0 : ZMod p) (-χ (-1) * f ϖ)) *
          (gaussSum χ2 * gaussSum χ2) := by ring
      _ = AddMonoidAlgebra.single (0 : ZMod p) (f (ϖ ^ 2)) *
          (AddMonoidAlgebra.single (0 : ZMod p) (p : R) - phiSum R p) := by
        rw [AddMonoidAlgebra.single_mul_single, zero_add, hG2sq, map_pow]
        congr 2; linear_combination f ϖ ^ 2 * hχneg1_sq
  · calc (gaussSum χ) ^ 3 = (gaussSum χ * gaussSum χ) * gaussSum χ := by ring
      _ = AddMonoidAlgebra.single (0 : ZMod p) (-χ (-1) * f ϖ) * (gaussSum χ * gaussSum χ2) := by
        rw [hG2, hJ44]; ring
      _ = AddMonoidAlgebra.single (0 : ZMod p) (-χ (-1) * f ϖ) *
          (AddMonoidAlgebra.single (0 : ZMod p) (-f ϖ) * gaussSum χi) := by rw [hGχ2]
      _ = AddMonoidAlgebra.single (0 : ZMod p) (f (chi4Ring hp hp4 ϖ hϖn (-1)) * f (ϖ ^ 2)) * gaussSum χi := by
        rw [← mul_assoc, AddMonoidAlgebra.single_mul_single, zero_add, map_pow]; congr 2; ring

/-- **Quartic reciprocity (inert case `q ≡ 3 mod 4`)**:
`toQuadRingMod 0 q (chi4Ring ϖ q) = toQuadRingMod 0 q (chi4Ring ϖ (-1)) * (toQuadRingMod 0 q ϖ) ^ ((q² - 1)/4)`. -/
private lemma chi4Ring_prime_mod3 {p q : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    (ϖ : QuadRing 0) (hϖn : ϖ.norm = p) (hϖp : isPrimary0 ϖ)
    (hq : q.Prime) (hq4 : q % 4 = 3) (hqp : q ≠ p) :
    QuadRingMod.ofQuadRing 0 q (chi4Ring (Fact.out : p.Prime) hp4 ϖ hϖn (q : ZMod p)) =
      QuadRingMod.ofQuadRing 0 q (chi4Ring (Fact.out : p.Prime) hp4 ϖ hϖn (-1)) *
        (QuadRingMod.ofQuadRing 0 q ϖ) ^ ((q ^ 2 - 1) / 4) := by
  have hp : p.Prime := Fact.out
  have : Fact q.Prime := ⟨hq⟩
  have : CharP (QuadRingMod 0 q) q := QuadRingMod.charP_of_pos hq.pos
  let f := QuadRingMod.ofQuadRing 0 q
  let χ : ZMod p → QuadRingMod 0 q := fun x => f (chi4Ring hp hp4 ϖ hϖn x)
  let χi : ZMod p → QuadRingMod 0 q := fun x => if x = 0 then 0 else f (chi4Ring hp hp4 ϖ hϖn x⁻¹)
  have hχi_s : (∑ t : ZMod p, χi t) = 0 := by
    have h0 : (∑ t : ZMod p, chi4Ring hp hp4 ϖ hϖn t) = 0 :=
      toComplex_injective (Or.inl rfl) (by rw [map_sum, map_zero]; exact chi4_sum_eq_zero hp4 ϖ hϖn)
    have hbij : (∑ t : ZMod p, χi t) = ∑ t : ZMod p, χ t :=
      Finset.sum_bij (fun t _ => if t = 0 then 0 else t⁻¹) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => by
          by_cases ha : a = 0 <;> by_cases hb : b = 0
          · rw [ha, hb]
          · rw [if_pos ha, if_neg hb] at h; exact absurd h.symm (inv_ne_zero hb)
          · rw [if_neg ha, if_pos hb] at h; exact absurd h (inv_ne_zero ha)
          · rw [if_neg ha, if_neg hb] at h; exact inv_injective h)
        (fun y _ => ⟨if y = 0 then 0 else y⁻¹, Finset.mem_univ _, by by_cases hy : y = 0 <;> simp [hy]⟩)
        (fun t _ => by by_cases ht : t = 0 <;> simp [χi, χ, ht, chi4Ring_zero])
    rw [hbij]; simp only [χ, ← map_sum, h0, map_zero]
  have hpow_char : (gaussSum χ) ^ q =
      AddMonoidAlgebra.single (0 : ZMod p) (χ (q : ZMod p)) * gaussSum χi := by
    have hqne : (q : ZMod p) ≠ 0 := by
      intro h0; exact hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp ((ZMod.natCast_eq_zero_iff q p).mp h0)).symm
    have h := gaussSum_pow_char (χ := χ) (χ' := χi) hqp
      (fun t => by
        by_cases ht : t = 0
        · subst ht; simp [χ, χi, chi4Ring_zero, zero_pow hq.ne_zero]
        · simp only [χ, χi, if_neg ht]
          rw [QuadRingMod.pow_prime_mod3_eq_conj hq hq4, ← QuadRingMod.ofQuadRing_conj,
            chi4Ring_conj_eq_inv hp hp4 ϖ hϖn ht])
      (fun x y => by
        by_cases hx : x = 0
        · subst hx; simp [χi]
        by_cases hy : y = 0
        · subst hy; simp [χi]
        simp [χi, mul_ne_zero hx hy, hx, hy, chi4Ring_mul, mul_comm])
    simpa [χi, χ, hqne, inv_inv] using h
  obtain ⟨hG4, hG3⟩ := chi4Ring_gauss_identities hp4 ϖ hϖn hϖp f
  set k := (q - 3) / 4
  have hqk : q = 4 * k + 3 := by omega
  have hG_alg : (gaussSum χ) ^ q =
      AddMonoidAlgebra.single (0 : ZMod p) (f (chi4Ring hp hp4 ϖ hϖn (-1)) * (f ϖ) ^ ((q ^ 2 - 1) / 4)) *
        gaussSum χi := by
    have hstep := congrArg (fun n => (gaussSum χ) ^ n) hqk
    calc (gaussSum χ) ^ q
        = ((gaussSum χ) ^ 4) ^ k * (gaussSum χ) ^ 3 := by rw [hstep, pow_add, pow_mul]
      _ = (AddMonoidAlgebra.single (0 : ZMod p) (f (ϖ ^ 2)) ^ k *
            AddMonoidAlgebra.single (0 : ZMod p) (f (chi4Ring hp hp4 ϖ hϖn (-1)) * f (ϖ ^ 2))) *
          ((AddMonoidAlgebra.single (0 : ZMod p) (p : QuadRingMod 0 q) - phiSum _ p) ^ k * gaussSum χi) := by
          rw [hG4, hG3, mul_pow]; ring
      _ = AddMonoidAlgebra.single (0 : ZMod p) (f (ϖ ^ 2) ^ k * (f (chi4Ring hp hp4 ϖ hϖn (-1)) * f (ϖ ^ 2)) * (p : QuadRingMod 0 q) ^ k) *
          gaussSum χi := by
          rw [single_sub_phiSum_pow_mul_gaussSum hχi_s, ← mul_assoc, single_pow, mul_zero,
            AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, zero_add, zero_add]
      _ = AddMonoidAlgebra.single (0 : ZMod p) (f (chi4Ring hp hp4 ϖ hϖn (-1)) * (f ϖ) ^ ((q ^ 2 - 1) / 4)) *
          gaussSum χi := by
          congr 2
          have hp_eq : (p : QuadRingMod 0 q) = f ϖ * (f ϖ) ^ q := by
            rw [QuadRingMod.pow_prime_mod3_eq_conj hq hq4, ← QuadRingMod.ofQuadRing_conj, ← map_mul,
              QuadRing.mul_conj, ← norm_cast_int (hβ := Or.inl rfl), hϖn, map_intCast, Int.cast_natCast]
          rw [hp_eq, map_pow, mul_pow, ← pow_mul, ← pow_mul]
          have hexp : 2 * k + 2 + k + q * k = (q ^ 2 - 1) / 4 := by
            have h1 : 4 * (2 * k + 2 + k + (4 * k + 3) * k) + 1 = (4 * k + 3) ^ 2 := by ring
            have h2 : 4 * (2 * k + 2 + k + q * k) + 1 = q ^ 2 := by rw [hqk]; exact h1
            omega
          calc (f ϖ) ^ (2 * k) * (f (chi4Ring hp hp4 ϖ hϖn (-1)) * (f ϖ) ^ 2) * ((f ϖ) ^ k * (f ϖ) ^ (q * k))
              = f (chi4Ring hp hp4 ϖ hϖn (-1)) * (f ϖ) ^ (2 * k + 2 + k + q * k) := by
                rw [pow_add, pow_add, pow_add]; ring
            _ = f (chi4Ring hp hp4 ϖ hϖn (-1)) * (f ϖ) ^ ((q ^ 2 - 1) / 4) := by rw [hexp]
  have hEq := congrArg (fun g : AddMonoidAlgebra (QuadRingMod 0 q) (ZMod p) => g.coeff (1 : ZMod p))
    (hpow_char.symm.trans hG_alg)
  rw [single_zero_mul_apply, single_zero_mul_apply, gaussSum_coeff] at hEq
  have hχi1 : χi 1 = 1 := by simp [χi, chi4Ring_one]
  simpa [χ, hχi1] using hEq

/-- **Quartic reciprocity (split case `q ≡ 1 mod 4`)**:
for `λ.norm = q`, `modPi λ (chi4Ring ϖ q) = (modPi λ ϖ)^((q-1)/4) * ((modPi λ ϖ.conj)^((q-1)/4))⁻¹`. -/
private lemma chi4Ring_prime_mod1 {p q : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    (ϖ : QuadRing 0) (hϖn : ϖ.norm = p) (hϖp : isPrimary0 ϖ)
    (hq : q.Prime) (hq4 : q % 4 = 1) (hqp : q ≠ p)
    (lam : QuadRing 0) (hlam : lam.norm = q) :
    have : Fact q.Prime := ⟨hq⟩
    modPi (Or.inl rfl) hq lam hlam (chi4Ring (Fact.out : p.Prime) hp4 ϖ hϖn (q : ZMod p)) =
      (modPi (Or.inl rfl) hq lam hlam ϖ) ^ ((q - 1) / 4) *
        ((modPi (Or.inl rfl) hq lam hlam ϖ.conj) ^ ((q - 1) / 4))⁻¹ := by
  have hp : p.Prime := Fact.out
  have : Fact q.Prime := ⟨hq⟩
  let f := modPi (Or.inl rfl) hq lam hlam
  let χ : ZMod p → ZMod q := fun x => f (chi4Ring hp hp4 ϖ hϖn x)
  have hχs : (∑ t : ZMod p, χ t) = 0 := by
    have h0 : (∑ t : ZMod p, chi4Ring hp hp4 ϖ hϖn t) = 0 :=
      toComplex_injective (Or.inl rfl) (by rw [map_sum, map_zero]; exact chi4_sum_eq_zero hp4 ϖ hϖn)
    simp only [χ, ← map_sum, h0, map_zero]
  have hpow_char : (gaussSum χ) ^ q =
      AddMonoidAlgebra.single (0 : ZMod p) (χ (q : ZMod p)⁻¹) * gaussSum χ :=
    gaussSum_pow_char hqp (fun t => ZMod.pow_card _) (fun x y => by simp [χ, chi4Ring_mul])
  obtain ⟨hG4, _⟩ := chi4Ring_gauss_identities hp4 ϖ hϖn hϖp f
  set k := (q - 1) / 4
  have hqk : q = 4 * k + 1 := by omega
  have hG_alg : (gaussSum χ) ^ q =
      AddMonoidAlgebra.single (0 : ZMod p) ((f ϖ) ^ (3 * k) * (f ϖ.conj) ^ k) * gaussSum χ := by
    have hstep := congrArg (fun n => (gaussSum χ) ^ n) hqk
    rw [hstep, pow_succ, pow_mul, hG4, mul_pow, mul_assoc,
      single_sub_phiSum_pow_mul_gaussSum hχs, ← mul_assoc, single_pow, mul_zero,
      AddMonoidAlgebra.single_mul_single, zero_add]
    congr 2
    have hp_eq : (p : ZMod q) = f ϖ * f ϖ.conj := by
      rw [← map_mul, QuadRing.mul_conj, ← norm_cast_int (hβ := Or.inl rfl), hϖn, map_intCast, Int.cast_natCast]
    rw [hp_eq, map_pow, mul_pow, ← pow_mul, ← mul_assoc, ← pow_add, show 2 * k + k = 3 * k by omega]
  have hEq := congrArg (fun g : AddMonoidAlgebra (ZMod q) (ZMod p) => g.coeff (1 : ZMod p))
    (hpow_char.symm.trans hG_alg)
  rw [single_zero_mul_apply, single_zero_mul_apply, gaussSum_coeff] at hEq
  have hχ1 : χ 1 = 1 := by simp [χ, chi4Ring_one]
  rw [hχ1, mul_one, mul_one] at hEq
  have hqne : (q : ZMod p) ≠ 0 := by
    intro h0; exact hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp ((ZMod.natCast_eq_zero_iff q p).mp h0)).symm
  have hinv_q : χ (q : ZMod p) * χ (q : ZMod p)⁻¹ = 1 := by
    simp only [χ, ← map_mul, ← chi4Ring_mul, mul_inv_cancel₀ hqne, chi4Ring_one, map_one]
  have hϖ_ne : f ϖ ≠ 0 := by
    intro h0
    have hmul0 : f ϖ * f ϖ.conj = 0 := by rw [h0, zero_mul]
    rw [← map_mul, QuadRing.mul_conj, ← norm_cast_int (hβ := Or.inl rfl), hϖn, map_intCast,
      Int.cast_natCast] at hmul0
    exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp ((ZMod.natCast_eq_zero_iff p q).mp hmul0))
  have hϖc_ne : f ϖ.conj ≠ 0 := by
    intro h0
    have hmul0 : f ϖ * f ϖ.conj = 0 := by rw [h0, mul_zero]
    rw [← map_mul, QuadRing.mul_conj, ← norm_cast_int (hβ := Or.inl rfl), hϖn, map_intCast,
      Int.cast_natCast] at hmul0
    exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp ((ZMod.natCast_eq_zero_iff p q).mp hmul0))
  have hpow4 : ((f ϖ) ^ k) ^ 4 = 1 := by
    rw [← pow_mul, show k * 4 = q - 1 by omega]; exact ZMod.pow_card_sub_one_eq_one hϖ_ne
  have hprod1 : ((f ϖ) ^ k * ((f ϖ.conj) ^ k)⁻¹) * ((f ϖ) ^ (3 * k) * (f ϖ.conj) ^ k) = 1 := by
    have hne : (f ϖ.conj) ^ k ≠ 0 := pow_ne_zero _ hϖc_ne
    calc ((f ϖ) ^ k * ((f ϖ.conj) ^ k)⁻¹) * ((f ϖ) ^ (3 * k) * (f ϖ.conj) ^ k)
        = ((f ϖ) ^ k * (f ϖ) ^ (3 * k)) * (((f ϖ.conj) ^ k)⁻¹ * (f ϖ.conj) ^ k) := by ring
      _ = (f ϖ) ^ (4 * k) * 1 := by rw [← pow_add, show k + 3 * k = 4 * k by omega, inv_mul_cancel₀ hne]
      _ = 1 := by rw [mul_one, mul_comm 4 k, pow_mul, hpow4]
  have hne_rhs : (f ϖ) ^ (3 * k) * (f ϖ.conj) ^ k ≠ 0 := mul_ne_zero (pow_ne_zero _ hϖ_ne) (pow_ne_zero _ hϖc_ne)
  exact mul_right_cancel₀ hne_rhs (by
    change χ (q : ZMod p) * ((f ϖ) ^ (3 * k) * (f ϖ.conj) ^ k) =
      (f ϖ) ^ k * ((f ϖ.conj) ^ k)⁻¹ * ((f ϖ) ^ (3 * k) * (f ϖ.conj) ^ k)
    rw [← hEq, hinv_q, hEq, hprod1])

private lemma chi4Ring_two_jacobi_b {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    {a b : ℤ} (ha_odd : a % 2 = 1) (hb_even : b % 2 = 0)
    (hZ : a ^ 2 + b ^ 2 = (p : ℤ)) (hb_ne : (b : ZMod p) ≠ 0) :
    jacobiSym b p = if b % 4 = 0 then 1 else -1 := by
  have hp_odd : Odd p := Nat.odd_iff.mpr (by omega)
  have hchi4_p : ZMod.χ₄ p = 1 := by rw [ZMod.χ₄_nat_mod_four, hp4]; decide
  have hb0 : b.natAbs ≠ 0 := fun h0 => hb_ne (by
    have : b = 0 := Int.natAbs_eq_zero.mp h0; rw [this, Int.cast_zero])
  obtain ⟨r, m, hm_nd, hbm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hb0 2 (by norm_num)
  have hm_odd : Odd m := Nat.odd_iff.mpr (by omega)
  have hJ_abs : jacobiSym b p = jacobiSym (b.natAbs : ℤ) p := by
    rcases Int.natAbs_eq b with h | h
    · rw [← h]
    · conv_lhs => rw [h]
      rw [jacobiSym.neg _ hp_odd, hchi4_p, one_mul]
  have hJm : jacobiSym (m : ℤ) p = 1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' hm_odd hp4]
    have hm_dvd_b : (m : ℤ) ∣ b := by
      have : (m : ℤ) ∣ (b.natAbs : ℤ) := Int.natCast_dvd_natCast.mpr ⟨2 ^ r, by linarith⟩
      exact Int.dvd_natAbs.mp this
    have hmod : (p : ℤ) % (m : ℤ) = (a ^ 2) % (m : ℤ) := by
      obtain ⟨k, hk⟩ := hm_dvd_b
      have : (p : ℤ) = a ^ 2 + (m : ℤ) * ((m : ℤ) * k ^ 2) := by rw [← hZ, hk]; ring
      rw [this, Int.add_mul_emod_self_left]
    rw [jacobiSym.mod_left' hmod]
    have hcop : a.gcd m = 1 := by
      by_contra hne
      let q := (a.gcd m).minFac
      have hq : q.Prime := Nat.minFac_prime hne
      have hqa : (q : ℤ) ∣ a := Int.natCast_dvd_natCast.mpr (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)) |> Int.dvd_natAbs.mp
      have hqm : q ∣ m := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
      have hqb : (q : ℤ) ∣ b := dvd_trans (Int.natCast_dvd_natCast.mpr hqm) hm_dvd_b
      have hqp2 : (q : ℤ) ^ 2 ∣ (p : ℤ) := by
        obtain ⟨u, hu⟩ := hqa; obtain ⟨v, hv⟩ := hqb
        exact ⟨u ^ 2 + v ^ 2, by rw [← hZ, hu, hv]; ring⟩
      have hqp2_nat : q ^ 2 ∣ p := Int.natCast_dvd_natCast.mp (by simpa using hqp2)
      have hle := Nat.le_of_dvd hp.pos hqp2_nat
      have hq_dvd_p : q ∣ p := dvd_trans ⟨q, sq q⟩ hqp2_nat
      have hqp_eq := (Nat.prime_dvd_prime_iff_eq hq hp).mp hq_dvd_p
      subst hqp_eq; nlinarith [hq.two_le]
    exact jacobiSym.sq_one' hcop
  rw [hJ_abs, hbm, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, jacobiSym.mul_left,
    jacobiSym.pow_left, hJm, mul_one, jacobiSym.at_two hp_odd]
  by_cases hb4 : b % 4 = 0
  · rw [if_pos hb4]
    have hp8 : p % 8 = 1 := by
      obtain ⟨ka, hka⟩ : ∃ ka, a = 2 * ka + 1 := ⟨a / 2, by omega⟩
      obtain ⟨kb, hkb⟩ : ∃ kb, b = 4 * kb := ⟨b / 4, by omega⟩
      have hev : 2 ∣ ka * (ka + 1) := by
        rcases Int.emod_two_eq_zero_or_one ka with h | h
        · obtain ⟨u, hu⟩ : ∃ u, ka = 2 * u := ⟨ka / 2, by omega⟩
          exact ⟨u * (ka + 1), by rw [hu]; ring⟩
        · obtain ⟨u, hu⟩ : ∃ u, ka + 1 = 2 * u := ⟨(ka + 1) / 2, by omega⟩
          exact ⟨ka * u, by rw [hu]; ring⟩
      obtain ⟨t, ht⟩ := hev
      have : (p : ℤ) = 8 * (t + 2 * kb ^ 2) + 1 := by
        linear_combination -hZ + (a + (2 * ka + 1)) * hka + (b + 4 * kb) * hkb + 4 * ht
      omega
    rw [ZMod.χ₈_nat_mod_eight, hp8]; norm_num
  · rw [if_neg hb4]
    have hr1 : r = 1 := by
      have h2dvd : 2 ∣ b.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (by omega : (2 : ℤ) ∣ b))
      have h4nd : ¬ (4 ∣ b.natAbs) := fun h4 => hb4 (by
        have : (4 : ℤ) ∣ b := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h4); omega)
      rcases r with _ | _ | r'
      · simp at hbm; rw [hbm] at h2dvd; exact absurd h2dvd hm_nd
      · rfl
      · exfalso; apply h4nd; rw [hbm, pow_succ', pow_succ']; exact ⟨2 ^ r' * m, by ring⟩
    have hp8 : p % 8 = 5 := by
      obtain ⟨ka, hka⟩ : ∃ ka, a = 2 * ka + 1 := ⟨a / 2, by omega⟩
      obtain ⟨kb, hkb⟩ : ∃ kb, b = 4 * kb + 2 := ⟨b / 4, by omega⟩
      have hev : 2 ∣ ka * (ka + 1) := by
        rcases Int.emod_two_eq_zero_or_one ka with h | h
        · obtain ⟨u, hu⟩ : ∃ u, ka = 2 * u := ⟨ka / 2, by omega⟩
          exact ⟨u * (ka + 1), by rw [hu]; ring⟩
        · obtain ⟨u, hu⟩ : ∃ u, ka + 1 = 2 * u := ⟨(ka + 1) / 2, by omega⟩
          exact ⟨ka * u, by rw [hu]; ring⟩
      obtain ⟨t, ht⟩ := hev
      have : (p : ℤ) = 8 * (t + 2 * kb ^ 2 + 2 * kb) + 5 := by
        linear_combination -hZ + (a + (2 * ka + 1)) * hka + (b + (4 * kb + 2)) * hkb + 4 * ht
      omega
    rw [hr1, pow_one, ZMod.χ₈_nat_mod_eight, hp8]; decide

private lemma chi4Ring_two_jacobi_ba {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    {a b : ℤ} (ha_odd : a % 2 = 1) (hb_even : b % 2 = 0)
    (hZ : a ^ 2 + b ^ 2 = (p : ℤ)) :
    jacobiSym (b - a) p = if (a - b) % 8 = 1 ∨ (a - b) % 8 = 7 then 1 else -1 := by
  have hp_odd : Odd p := Nat.odd_iff.mpr (by omega)
  have hchi4_p : ZMod.χ₄ p = 1 := by rw [ZMod.χ₄_nat_mod_four, hp4]; decide
  set c := (a - b).natAbs
  have hc_odd : Odd c := Nat.odd_iff.mpr (by
    have : (a - b) % 2 = 1 := by omega
    rcases Int.natAbs_eq (a - b) with h | h <;> omega)
  have hJ_c : jacobiSym (b - a) p = jacobiSym (c : ℤ) p := by
    have h1 : jacobiSym (b - a) p = jacobiSym (a - b) p := by
      rw [show b - a = -(a - b) by ring, jacobiSym.neg _ hp_odd, hchi4_p, one_mul]
    rw [h1]
    rcases Int.natAbs_eq (a - b) with h | h
    · rw [← h]
    · conv_lhs => rw [h]
      rw [jacobiSym.neg _ hp_odd, hchi4_p, one_mul]
  have h2p_eq : jacobiSym 2 c * jacobiSym (p : ℤ) c = 1 := by
    rw [← jacobiSym.mul_left]
    have hmod : (2 * (p : ℤ)) % (c : ℤ) = ((a + b) ^ 2) % (c : ℤ) := by
      have hc_dvd : (c : ℤ) ∣ (a - b) ^ 2 := by
        have : (c : ℤ) ∣ (a - b) := Int.dvd_natAbs.mp dvd_rfl
        exact dvd_pow this two_ne_zero
      obtain ⟨k, hk⟩ := hc_dvd
      have : 2 * (p : ℤ) = (a + b) ^ 2 + (c : ℤ) * k := by linear_combination -2 * hZ + hk
      rw [this, Int.add_mul_emod_self_left]
    rw [jacobiSym.mod_left' hmod]
    have hcop : (a + b).gcd c = 1 := by
      by_contra hne
      let q := ((a + b).gcd c).minFac
      have hq : q.Prime := Nat.minFac_prime hne
      have hq_ab1 : (q : ℤ) ∣ (a + b) :=
        Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)))
      have hq_c : q ∣ c := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
      have hq_ab2 : (q : ℤ) ∣ (a - b) := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hq_c)
      have hq2 : q ≠ 2 := fun h2 => by rw [h2] at hq_c; rcases hc_odd with ⟨t, ht⟩; omega
      have hq_2a : (q : ℤ) ∣ 2 * a :=
        (show 2 * a = (a + b) + (a - b) by ring) ▸ dvd_add hq_ab1 hq_ab2
      have hq_2b : (q : ℤ) ∣ 2 * b :=
        (show 2 * b = (a + b) - (a - b) by ring) ▸ dvd_sub hq_ab1 hq_ab2
      have hq_primeZ : Prime (q : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hq)
      have hq_nd2 : ¬ ((q : ℤ) ∣ 2) := fun hd => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
        (Int.natCast_dvd_natCast.mp hd))
      have hqa : (q : ℤ) ∣ a := (hq_primeZ.dvd_or_dvd hq_2a).resolve_left hq_nd2
      have hqb : (q : ℤ) ∣ b := (hq_primeZ.dvd_or_dvd hq_2b).resolve_left hq_nd2
      obtain ⟨u, hu⟩ := hqa; obtain ⟨v, hv⟩ := hqb
      have hqp2 : q ^ 2 ∣ p := Int.natCast_dvd_natCast.mp ⟨u ^ 2 + v ^ 2, by
        push_cast; rw [← hZ, hu, hv]; ring⟩
      have hqp_eq := (Nat.prime_dvd_prime_iff_eq hq hp).mp (dvd_trans ⟨q, sq q⟩ hqp2)
      subst hqp_eq; have := Nat.le_of_dvd hp.pos hqp2; nlinarith [hq.two_le]
    exact jacobiSym.sq_one' hcop
  have hJp : jacobiSym (p : ℤ) c = jacobiSym 2 c := by
    have hsq : jacobiSym 2 c ^ 2 = 1 := by
      rw [jacobiSym.at_two hc_odd, ZMod.χ₈_nat_mod_eight]
      have : c % 8 = 1 ∨ c % 8 = 3 ∨ c % 8 = 5 ∨ c % 8 = 7 := by rcases hc_odd with ⟨t, ht⟩; omega
      rcases this with h | h | h | h <;> rw [h] <;> decide
    rcases sq_eq_one_iff.mp hsq with h | h <;> rw [h] at h2p_eq ⊢ <;> linarith
  rw [hJ_c, jacobiSym.quadratic_reciprocity_one_mod_four' hc_odd hp4, hJp, jacobiSym.at_two hc_odd,
    ZMod.χ₈_nat_mod_eight]
  have hmod8 : (a - b) % 8 = 1 ∨ (a - b) % 8 = 3 ∨ (a - b) % 8 = 5 ∨ (a - b) % 8 = 7 := by omega
  rcases Int.natAbs_eq (a - b) with h | h
  · rcases hmod8 with hm | hm | hm | hm
    · have : c % 8 = 1 := by omega
      rw [this, if_pos (Or.inl hm)]; decide
    · have : c % 8 = 3 := by omega
      rw [this, if_neg (by omega)]; decide
    · have : c % 8 = 5 := by omega
      rw [this, if_neg (by omega)]; decide
    · have : c % 8 = 7 := by omega
      rw [this, if_pos (Or.inr hm)]; decide
  · rcases hmod8 with hm | hm | hm | hm
    · have : c % 8 = 7 := by omega
      rw [this, if_pos (Or.inl hm)]; decide
    · have : c % 8 = 5 := by omega
      rw [this, if_neg (by omega)]; decide
    · have : c % 8 = 3 := by omega
      rw [this, if_neg (by omega)]; decide
    · have : c % 8 = 1 := by omega
      rw [this, if_pos (Or.inr hm)]; decide

private lemma chi4Ring_two_step3 {p : ℕ} [Fact p.Prime] {a b : ℤ} {j : ZMod p}
    (ha_odd : a % 2 = 1) (hb_even : b % 2 = 0) (hab4 : (a + b) % 4 = 1)
    (hZ : a ^ 2 + b ^ 2 = (p : ℤ)) (hj2 : j ^ 2 = -1) :
    (-j) ^ (((p - 1) / 4) % 4) * (((if (a - b) % 8 = 1 ∨ (a - b) % 8 = 7 then (1 : ℤ) else -1) *
      (if b % 4 = 0 then (1 : ℤ) else -1) : ℤ) : ZMod p) = (-j) ^ ((b / 2 % 4).toNat) := by
  have hsq16 : ∀ x r : ℤ, x % 8 = r → (x ^ 2) % 16 = (r ^ 2) % 16 := fun x r h => by
    obtain ⟨k, hk⟩ : ∃ k, x = 8 * k + r := ⟨x / 8, by omega⟩
    rw [hk]
    have : (8 * k + r) ^ 2 = r ^ 2 + 16 * (4 * k ^ 2 + k * r) := by ring
    rw [this]; omega
  have hp_add : (p : ℤ) % 16 = (a ^ 2 % 16 + b ^ 2 % 16) % 16 := by rw [← hZ, Int.add_emod]
  have hcheck : ∀ (c1 c2 : ℕ) (s1 s2 : ℤ),
      ((p - 1) / 4) % 4 = c1 → (b / 2 % 4).toNat = c2 →
      (if (a - b) % 8 = 1 ∨ (a - b) % 8 = 7 then (1 : ℤ) else -1) = s1 →
      (if b % 4 = 0 then (1 : ℤ) else -1) = s2 →
      (-j) ^ c1 * (((s1 * s2 : ℤ) : ZMod p)) = (-j) ^ c2 →
      (-j) ^ (((p - 1) / 4) % 4) * (((if (a - b) % 8 = 1 ∨ (a - b) % 8 = 7 then (1 : ℤ) else -1) *
        (if b % 4 = 0 then (1 : ℤ) else -1) : ℤ) : ZMod p) = (-j) ^ ((b / 2 % 4).toNat) := by
    intro _ _ _ _ hc1 hc2 hs1 hs2 hgoal; rw [hc1, hc2, hs1, hs2]; exact hgoal
  have ha8_c : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
  have hb8_c : b % 8 = 0 ∨ b % 8 = 2 ∨ b % 8 = 4 ∨ b % 8 = 6 := by omega
  rcases ha8_c with ha8 | ha8 | ha8 | ha8 <;> rcases hb8_c with hb8 | hb8 | hb8 | hb8
  · have h1 := hsq16 a 1 ha8; have h2 := hsq16 b 0 hb8
    have h16 : (p : ℤ) % 16 = 1 := by rw [hp_add, h1, h2]; norm_num
    exact hcheck 0 0 1 1 (by omega) (by omega) (if_pos (by omega)) (if_pos (by omega)) (by norm_num)
  · omega
  · have h1 := hsq16 a 1 ha8; have h2 := hsq16 b 4 hb8
    have h16 : (p : ℤ) % 16 = 1 := by rw [hp_add, h1, h2]; norm_num
    exact hcheck 0 2 (-1) 1 (by omega) (by omega) (if_neg (by omega)) (if_pos (by omega)) (by push_cast; linear_combination -hj2)
  · omega
  · omega
  · have h1 := hsq16 a 3 ha8; have h2 := hsq16 b 2 hb8
    have h16 : (p : ℤ) % 16 = 13 := by rw [hp_add, h1, h2]; norm_num
    exact hcheck 3 1 1 (-1) (by omega) (by omega) (if_pos (by omega)) (if_neg (by omega)) (by push_cast; linear_combination j * hj2)
  · omega
  · have h1 := hsq16 a 3 ha8; have h2 := hsq16 b 6 hb8
    have h16 : (p : ℤ) % 16 = 13 := by rw [hp_add, h1, h2]; norm_num
    exact hcheck 3 3 (-1) (-1) (by omega) (by omega) (if_neg (by omega)) (if_neg (by omega)) (by push_cast; ring)
  · have h1 := hsq16 a 5 ha8; have h2 := hsq16 b 0 hb8
    have h16 : (p : ℤ) % 16 = 9 := by rw [hp_add, h1, h2]; norm_num
    exact hcheck 2 0 (-1) 1 (by omega) (by omega) (if_neg (by omega)) (if_pos (by omega)) (by push_cast; linear_combination -hj2)
  · omega
  · have h1 := hsq16 a 5 ha8; have h2 := hsq16 b 4 hb8
    have h16 : (p : ℤ) % 16 = 9 := by rw [hp_add, h1, h2]; norm_num
    exact hcheck 2 2 1 1 (by omega) (by omega) (if_pos (by omega)) (if_pos (by omega)) (by push_cast; ring)
  · omega
  · omega
  · have h1 := hsq16 a 7 ha8; have h2 := hsq16 b 2 hb8
    have h16 : (p : ℤ) % 16 = 5 := by rw [hp_add, h1, h2]; norm_num
    exact hcheck 1 1 (-1) (-1) (by omega) (by omega) (if_neg (by omega)) (if_neg (by omega)) (by push_cast; ring)
  · omega
  · have h1 := hsq16 a 7 ha8; have h2 := hsq16 b 6 hb8
    have h16 : (p : ℤ) % 16 = 5 := by rw [hp_add, h1, h2]; norm_num
    exact hcheck 1 3 1 (-1) (by omega) (by omega) (if_pos (by omega)) (if_neg (by omega)) (by push_cast; linear_combination j * hj2)

/-- **Quartic supplementary law for `2`**: for primary `ϖ = ⟨a, b⟩` of prime norm `p ≡ 1 (mod 4)`,
`chi4Ring ϖ 2 = ⟨0, -1⟩ ^ ((b / 2).emod 4).toNat` (equivalently `chi4 ϖ 2 = I ^ (-(b / 2))`). -/
private lemma chi4Ring_two {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    (ϖ : QuadRing 0) (hϖn : ϖ.norm = p) (hϖp : isPrimary0 ϖ) :
    chi4Ring (Fact.out : p.Prime) hp4 ϖ hϖn 2 =
      (⟨0, -1⟩ : QuadRing 0) ^ ((ϖ.im / 2 % 4).toNat) := by
  have hp : p.Prime := Fact.out
  have hZ : ϖ.re ^ 2 + ϖ.im ^ 2 = (p : ℤ) := by
    have := norm_cast_int (hβ := Or.inl rfl) ϖ
    rw [hϖn] at this; simpa [normZ, qForm] using this.symm
  rcases hϖp with ⟨ha_odd, hb_even, hab4⟩
  set a := ϖ.re
  set b := ϖ.im
  set j := modPi (Or.inl rfl) hp ϖ hϖn ⟨0, 1⟩
  have hj2 : j ^ 2 = -1 := by
    have := congrArg (modPi (Or.inl rfl) hp ϖ hϖn) (show (⟨0, 1⟩ : QuadRing 0) ^ 2 = -1 by decide)
    simpa [j] using this
  have hb_ne : (b : ZMod p) ≠ 0 := quadRing_im_ne_zero_mod_prime (Or.inl rfl) hp hϖn
  have hj_eq : j = -(a : ZMod p) * (b : ZMod p)⁻¹ := by
    change ((0 : ℤ) : ZMod p) + ((1 : ℤ) : ZMod p) * (-(a : ZMod p) * (b : ZMod p)⁻¹) = _
    simp
  have h2_fac : (2 : ZMod p) = (-j) * (1 + j) ^ 2 := by linear_combination (j + 2) * hj2
  have h1j : (1 + j : ZMod p) = ((b - a : ℤ) : ZMod p) * (b : ZMod p)⁻¹ := by
    rw [hj_eq, Int.cast_sub]; field_simp [hb_ne]; ring
  have h2_pow : (2 : ZMod p) ^ ((p - 1) / 4) =
      (-j) ^ ((p - 1) / 4) * ((jacobiSym (b - a) p * jacobiSym b p : ℤ) : ZMod p) := by
    rw [h2_fac, mul_pow, ← pow_mul, show 2 * ((p - 1) / 4) = p / 2 by omega, h1j,
      ← chi2Int_eq_pow, chi2Int_mul]
    have hinv_b : chi2Int p (b : ZMod p)⁻¹ = chi2Int p (b : ZMod p) := by
      have h1 : chi2Int p (b : ZMod p) * chi2Int p (b : ZMod p)⁻¹ = 1 := by
        rw [← chi2Int_mul, mul_inv_cancel₀ hb_ne, chi2Int_one]
      rcases sq_eq_one_iff.mp (chi2Int_sq_of_ne_zero p hb_ne) with h | h <;> rw [h] at h1 ⊢ <;> linarith
    rw [hinv_b, chi2Int_cast_int, chi2Int_cast_int, jacobiSym.legendreSym.to_jacobiSym,
      jacobiSym.legendreSym.to_jacobiSym, Int.cast_mul]
  have hJb : jacobiSym b p = if b % 4 = 0 then 1 else -1 :=
    chi4Ring_two_jacobi_b hp hp4 ha_odd hb_even hZ hb_ne
  have hJba : jacobiSym (b - a) p = if (a - b) % 8 = 1 ∨ (a - b) % 8 = 7 then 1 else -1 :=
    chi4Ring_two_jacobi_ba hp hp4 ha_odd hb_even hZ
  have hu_rhs : (⟨0, -1⟩ : QuadRing 0) ^ ((b / 2 % 4).toNat) ∈ unitFinset 0 := by
    have hlt : (b / 2 % 4).toNat < 4 := by
      have : 0 ≤ b / 2 % 4 ∧ b / 2 % 4 < 4 := ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
      omega
    set m := (b / 2 % 4).toNat
    interval_cases m <;> decide
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2; have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h2); omega
  refine modPi_unit0_inj hp hp4 ϖ hϖn (chi4Ring_mem_units hp hp4 ϖ hϖn h2ne) hu_rhs ?_
  rw [modPi_chi4Ring, h2_pow, hJb, hJba, map_pow]
  have hmod_negj : modPi (Or.inl rfl) hp ϖ hϖn ⟨0, -1⟩ = -j := by
    rw [show (⟨0, -1⟩ : QuadRing 0) = -(⟨0, 1⟩ : QuadRing 0) by decide, map_neg]
  rw [hmod_negj]
  have hnj4 : (-j) ^ 4 = 1 := by linear_combination (j ^ 2 - 1) * hj2
  have hnj_mod : (-j) ^ ((p - 1) / 4) = (-j) ^ (((p - 1) / 4) % 4) := by
    conv_lhs => rw [← Nat.div_add_mod ((p - 1) / 4) 4]
    rw [pow_add, pow_mul, hnj4, one_pow, one_mul]
  rw [hnj_mod]
  exact chi4Ring_two_step3 ha_odd hb_even hab4 hZ hj2

/- --- Cubic Reciprocity (Primes `q ≠ p, 3`) & Supplementary Law for `3` --- -/

private lemma chi3Ring_gauss_identities {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1)
    (ϖ : QuadRing 1) (hϖn : ϖ.norm = p) (hϖp : isPrimary1 ϖ)
    {R : Type*} [CommRing R] (f : QuadRing 1 →+* R) :
    let hp : p.Prime := Fact.out
    let χ : ZMod p → R := fun x => f (chi3Ring hp hp3 ϖ hϖn x)
    let χi : ZMod p → R := fun x => if x = 0 then 0 else f (chi3Ring hp hp3 ϖ hϖn x⁻¹)
    (gaussSum χ) ^ 2 = AddMonoidAlgebra.single (0 : ZMod p) (-f ϖ) * gaussSum χi ∧
    (gaussSum χ) ^ 3 =
      AddMonoidAlgebra.single (0 : ZMod p) (-f ϖ) *
        (AddMonoidAlgebra.single (0 : ZMod p) (p : R) - phiSum R p) := by
  intro hp χ χi
  have hχ0 : χ 0 = 0 := by simp [χ, chi3Ring_zero]
  have hχm : ∀ x y, χ (x * y) = χ x * χ y := fun x y => by simp [χ, chi3Ring_mul]
  have hχs : (∑ t : ZMod p, χ t) = 0 := by
    have h0 : (∑ t : ZMod p, chi3Ring hp hp3 ϖ hϖn t) = 0 :=
      toComplex_injective (Or.inr rfl) (by rw [map_sum, map_zero]; exact chi3_sum_eq_zero hp3 ϖ hϖn)
    simp only [χ, ← map_sum, h0, map_zero]
  have hχsq : ∀ t : ZMod p, χ t * χ t = χi t := fun t => by
    by_cases ht : t = 0
    · subst ht; simp [χ, χi, chi3Ring_zero]
    · simp only [χ, χi, if_neg ht]
      have h3 : chi3Ring hp hp3 ϖ hϖn t * chi3Ring hp hp3 ϖ hϖn t = chi3Ring hp hp3 ϖ hϖn t⁻¹ := by
        rw [← chi3Ring_conj_eq_inv hp hp3 ϖ hϖn ht]
        have hm := chi3Ring_mem_cubeUnits hp hp3 ϖ hϖn ht
        simp only [cubeUnitFinset, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h <;> rw [h] <;> decide
      have := congrArg f h3; simpa using this
  have hχis : (∑ t : ZMod p, χi t) = 0 := by
    have hbij : (∑ t : ZMod p, χi t) = ∑ t : ZMod p, χ t :=
      Finset.sum_bij (fun t _ => if t = 0 then 0 else t⁻¹) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => by
          by_cases ha : a = 0 <;> by_cases hb : b = 0
          · rw [ha, hb]
          · rw [if_pos ha, if_neg hb] at h; exact absurd h.symm (inv_ne_zero hb)
          · rw [if_neg ha, if_pos hb] at h; exact absurd h (inv_ne_zero ha)
          · rw [if_neg ha, if_neg hb] at h; exact inv_injective h)
        (fun y _ => ⟨if y = 0 then 0 else y⁻¹, Finset.mem_univ _, by by_cases hy : y = 0 <;> simp [hy]⟩)
        (fun t _ => by by_cases ht : t = 0 <;> simp [χi, χ, ht, chi3Ring_zero])
    rw [hbij, hχs]
  have hχinv : ∀ x ≠ 0, χ x * χ x⁻¹ = 1 := fun x hx => by
    simp only [χ, ← map_mul, ← chi3Ring_mul, mul_inv_cancel₀ hx, chi3Ring_one, map_one]
  have hJ33 : (∑ x : ZMod p, χ x * χ (1 - x)) = -f ϖ := by
    have := congrArg f (jacobi33_ring_eq_neg hp3 ϖ hϖn hϖp)
    simpa [χ, map_sum, map_mul, map_neg] using this
  have hG2 : (gaussSum χ) ^ 2 = AddMonoidAlgebra.single (0 : ZMod p) (-f ϖ) * gaussSum χi := by
    rw [sq]
    have h := gaussSum_mul_gaussSum hχ0 hχ0 hχm hχm (by simp_rw [hχsq]; exact hχis)
    simpa [hχsq, hJ33] using h
  refine ⟨hG2, ?_⟩
  have hGχi : gaussSum χ * gaussSum χi =
      AddMonoidAlgebra.single (0 : ZMod p) (p : R) - phiSum R p := by
    have h := gaussSum_mul_inv hχ0 hχm hχinv hχs
    have hneg1 : χ (-1) = 1 := by simp [χ, chi3Ring_neg_one]
    rw [hneg1, ← AddMonoidAlgebra.one_def, one_mul] at h; exact h
  calc (gaussSum χ) ^ 3 = (gaussSum χ) ^ 2 * gaussSum χ := by ring
    _ = AddMonoidAlgebra.single (0 : ZMod p) (-f ϖ) * (gaussSum χ * gaussSum χi) := by rw [hG2]; ring
    _ = AddMonoidAlgebra.single (0 : ZMod p) (-f ϖ) *
        (AddMonoidAlgebra.single (0 : ZMod p) (p : R) - phiSum R p) := by rw [hGχi]

/-- **Cubic reciprocity (inert case `q ≡ 2 mod 3`, INCLUDING `q = 2`!)**:
`toQuadRingMod 1 q (chi3Ring ϖ q) = (toQuadRingMod 1 q ϖ) ^ ((q² - 1)/3)`. -/
private lemma chi3Ring_prime_mod2 {p q : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1)
    (ϖ : QuadRing 1) (hϖn : ϖ.norm = p) (hϖp : isPrimary1 ϖ)
    (hq : q.Prime) (hq3 : q % 3 = 2) (hqp : q ≠ p) :
    QuadRingMod.ofQuadRing 1 q (chi3Ring (Fact.out : p.Prime) hp3 ϖ hϖn (q : ZMod p)) =
      (QuadRingMod.ofQuadRing 1 q ϖ) ^ ((q ^ 2 - 1) / 3) := by
  have hp : p.Prime := Fact.out
  have : Fact q.Prime := ⟨hq⟩
  have : CharP (QuadRingMod 1 q) q := QuadRingMod.charP_of_pos hq.pos
  let f := QuadRingMod.ofQuadRing 1 q
  let χ : ZMod p → QuadRingMod 1 q := fun x => f (chi3Ring hp hp3 ϖ hϖn x)
  let χi : ZMod p → QuadRingMod 1 q := fun x => if x = 0 then 0 else f (chi3Ring hp hp3 ϖ hϖn x⁻¹)
  have hχi_s : (∑ t : ZMod p, χi t) = 0 := by
    have h0 : (∑ t : ZMod p, chi3Ring hp hp3 ϖ hϖn t) = 0 :=
      toComplex_injective (Or.inr rfl) (by rw [map_sum, map_zero]; exact chi3_sum_eq_zero hp3 ϖ hϖn)
    have hbij : (∑ t : ZMod p, χi t) = ∑ t : ZMod p, χ t :=
      Finset.sum_bij (fun t _ => if t = 0 then 0 else t⁻¹) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => by
          by_cases ha : a = 0 <;> by_cases hb : b = 0
          · rw [ha, hb]
          · rw [if_pos ha, if_neg hb] at h; exact absurd h.symm (inv_ne_zero hb)
          · rw [if_neg ha, if_pos hb] at h; exact absurd h (inv_ne_zero ha)
          · rw [if_neg ha, if_neg hb] at h; exact inv_injective h)
        (fun y _ => ⟨if y = 0 then 0 else y⁻¹, Finset.mem_univ _, by by_cases hy : y = 0 <;> simp [hy]⟩)
        (fun t _ => by by_cases ht : t = 0 <;> simp [χi, χ, ht, chi3Ring_zero])
    rw [hbij]; simp only [χ, ← map_sum, h0, map_zero]
  have hpow_char : (gaussSum χ) ^ q =
      AddMonoidAlgebra.single (0 : ZMod p) (χ (q : ZMod p)) * gaussSum χi := by
    have hqne : (q : ZMod p) ≠ 0 := by
      intro h0; exact hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp ((ZMod.natCast_eq_zero_iff q p).mp h0)).symm
    have h := gaussSum_pow_char (χ := χ) (χ' := χi) hqp
      (fun t => by
        by_cases ht : t = 0
        · subst ht; simp [χ, χi, chi3Ring_zero, zero_pow hq.ne_zero]
        · simp only [χ, χi, if_neg ht]
          rw [QuadRingMod.pow_prime_mod2_eq_conj hq hq3, ← QuadRingMod.ofQuadRing_conj,
            chi3Ring_conj_eq_inv hp hp3 ϖ hϖn ht])
      (fun x y => by
        by_cases hx : x = 0
        · subst hx; simp [χi]
        by_cases hy : y = 0
        · subst hy; simp [χi]
        simp [χi, mul_ne_zero hx hy, hx, hy, chi3Ring_mul, mul_comm])
    simpa [χi, χ, hqne, inv_inv] using h
  obtain ⟨hG2, hG3⟩ := chi3Ring_gauss_identities hp3 ϖ hϖn hϖp f
  set k := (q - 2) / 3
  have hqk : q = 3 * k + 2 := by omega
  have hsign : (-1 : QuadRingMod 1 q) ^ (k + 1) = 1 := by
    rcases eq_or_ne q 2 with rfl | hq2
    · have hk0 : k = 0 := by omega
      have h2 : (-1 : ZMod 2) = 1 := rfl
      rw [hk0]; apply QuadRingMod.ext <;> simp [h2]
    · have hqo : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq2
      have hev : Even (k + 1) := Nat.even_iff.mpr (by omega)
      exact hev.neg_one_pow
  have hG_alg : (gaussSum χ) ^ q =
      AddMonoidAlgebra.single (0 : ZMod p) ((f ϖ) ^ ((q ^ 2 - 1) / 3)) * gaussSum χi := by
    have hstep := congrArg (fun n => (gaussSum χ) ^ n) hqk
    calc (gaussSum χ) ^ q
        = ((gaussSum χ) ^ 3) ^ k * (gaussSum χ) ^ 2 := by rw [hstep, pow_add, pow_mul]
      _ = (AddMonoidAlgebra.single (0 : ZMod p) (-f ϖ) ^ k *
            AddMonoidAlgebra.single (0 : ZMod p) (-f ϖ)) *
          ((AddMonoidAlgebra.single (0 : ZMod p) (p : QuadRingMod 1 q) - phiSum _ p) ^ k * gaussSum χi) := by
          rw [hG3, hG2, mul_pow]; ring
      _ = AddMonoidAlgebra.single (0 : ZMod p) ((-f ϖ) ^ k * (-f ϖ) * (p : QuadRingMod 1 q) ^ k) * gaussSum χi := by
          rw [single_sub_phiSum_pow_mul_gaussSum hχi_s, ← mul_assoc, single_pow, mul_zero,
            AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, zero_add, zero_add]
      _ = AddMonoidAlgebra.single (0 : ZMod p) ((f ϖ) ^ ((q ^ 2 - 1) / 3)) * gaussSum χi := by
          congr 2
          have hp_eq : (p : QuadRingMod 1 q) = f ϖ * (f ϖ) ^ q := by
            rw [QuadRingMod.pow_prime_mod2_eq_conj hq hq3, ← QuadRingMod.ofQuadRing_conj, ← map_mul,
              QuadRing.mul_conj, ← norm_cast_int (hβ := Or.inr rfl), hϖn, map_intCast, Int.cast_natCast]
          rw [hp_eq, mul_pow, ← pow_mul]
          have hexp : k + 1 + k + q * k = (q ^ 2 - 1) / 3 := by
            have h1 : 3 * (k + 1 + k + (3 * k + 2) * k) + 1 = (3 * k + 2) ^ 2 := by ring
            have h2 : 3 * (k + 1 + k + q * k) + 1 = q ^ 2 := by rw [hqk]; exact h1
            omega
          have hneg_pow : (-f ϖ) ^ k * (-f ϖ) = (-1 : QuadRingMod 1 q) ^ (k + 1) * (f ϖ) ^ (k + 1) := by
            rw [← pow_succ, neg_eq_neg_one_mul, mul_pow]
          calc (-f ϖ) ^ k * (-f ϖ) * ((f ϖ) ^ k * (f ϖ) ^ (q * k))
              = (-1 : QuadRingMod 1 q) ^ (k + 1) * (f ϖ) ^ (k + 1 + k + q * k) := by
                rw [hneg_pow, pow_add, pow_add]; ring
            _ = (f ϖ) ^ ((q ^ 2 - 1) / 3) := by rw [hsign, one_mul, hexp]
  have hEq := congrArg (fun g : AddMonoidAlgebra (QuadRingMod 1 q) (ZMod p) => g.coeff (1 : ZMod p))
    (hpow_char.symm.trans hG_alg)
  rw [single_zero_mul_apply, single_zero_mul_apply, gaussSum_coeff] at hEq
  have hχi1 : χi 1 = 1 := by simp [χi, chi3Ring_one]
  simpa [χ, hχi1] using hEq

/-- **Cubic reciprocity (split case `q ≡ 1 mod 3`)**:
for `λ.norm = q`, `modPi λ (chi3Ring ϖ q) = (modPi λ ϖ)^((q-1)/3) * ((modPi λ ϖ.conj)^((q-1)/3))⁻¹`. -/
private lemma chi3Ring_prime_mod1 {p q : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1)
    (ϖ : QuadRing 1) (hϖn : ϖ.norm = p) (hϖp : isPrimary1 ϖ)
    (hq : q.Prime) (hq3 : q % 3 = 1) (hqp : q ≠ p)
    (lam : QuadRing 1) (hlam : lam.norm = q) :
    have : Fact q.Prime := ⟨hq⟩
    modPi (Or.inr rfl) hq lam hlam (chi3Ring (Fact.out : p.Prime) hp3 ϖ hϖn (q : ZMod p)) =
      (modPi (Or.inr rfl) hq lam hlam ϖ) ^ ((q - 1) / 3) *
        ((modPi (Or.inr rfl) hq lam hlam ϖ.conj) ^ ((q - 1) / 3))⁻¹ := by
  have hp : p.Prime := Fact.out
  have : Fact q.Prime := ⟨hq⟩
  let f := modPi (Or.inr rfl) hq lam hlam
  let χ : ZMod p → ZMod q := fun x => f (chi3Ring hp hp3 ϖ hϖn x)
  have hχs : (∑ t : ZMod p, χ t) = 0 := by
    have h0 : (∑ t : ZMod p, chi3Ring hp hp3 ϖ hϖn t) = 0 :=
      toComplex_injective (Or.inr rfl) (by rw [map_sum, map_zero]; exact chi3_sum_eq_zero hp3 ϖ hϖn)
    simp only [χ, ← map_sum, h0, map_zero]
  have hpow_char : (gaussSum χ) ^ q =
      AddMonoidAlgebra.single (0 : ZMod p) (χ (q : ZMod p)⁻¹) * gaussSum χ :=
    gaussSum_pow_char hqp (fun t => ZMod.pow_card _) (fun x y => by simp [χ, chi3Ring_mul])
  obtain ⟨_, hG3⟩ := chi3Ring_gauss_identities hp3 ϖ hϖn hϖp f
  set k := (q - 1) / 3
  have hqk : q = 3 * k + 1 := by omega
  have hk_even : Even k := by
    have hq2 : q ≠ 2 := by omega
    have hqo := hq.eq_two_or_odd.resolve_left hq2
    exact Nat.even_iff.mpr (by omega)
  have hG_alg : (gaussSum χ) ^ q =
      AddMonoidAlgebra.single (0 : ZMod p) ((f ϖ) ^ (2 * k) * (f ϖ.conj) ^ k) * gaussSum χ := by
    have hstep := congrArg (fun n => (gaussSum χ) ^ n) hqk
    rw [hstep, pow_succ, pow_mul, hG3, mul_pow, mul_assoc,
      single_sub_phiSum_pow_mul_gaussSum hχs, ← mul_assoc, single_pow, mul_zero,
      AddMonoidAlgebra.single_mul_single, zero_add]
    congr 2
    have hp_eq : (p : ZMod q) = f ϖ * f ϖ.conj := by
      rw [← map_mul, QuadRing.mul_conj, ← norm_cast_int (hβ := Or.inr rfl), hϖn, map_intCast, Int.cast_natCast]
    rw [hp_eq, mul_pow, neg_eq_neg_one_mul, mul_pow, hk_even.neg_one_pow, one_mul,
      ← mul_assoc, ← pow_add, show k + k = 2 * k by omega]
  have hEq := congrArg (fun g : AddMonoidAlgebra (ZMod q) (ZMod p) => g.coeff (1 : ZMod p))
    (hpow_char.symm.trans hG_alg)
  rw [single_zero_mul_apply, single_zero_mul_apply, gaussSum_coeff] at hEq
  have hχ1 : χ 1 = 1 := by simp [χ, chi3Ring_one]
  rw [hχ1, mul_one, mul_one] at hEq
  have hqne : (q : ZMod p) ≠ 0 := by
    intro h0; exact hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp ((ZMod.natCast_eq_zero_iff q p).mp h0)).symm
  have hinv_q : χ (q : ZMod p) * χ (q : ZMod p)⁻¹ = 1 := by
    simp only [χ, ← map_mul, ← chi3Ring_mul, mul_inv_cancel₀ hqne, chi3Ring_one, map_one]
  have hϖ_ne : f ϖ ≠ 0 := by
    intro h0
    have hmul0 : f ϖ * f ϖ.conj = 0 := by rw [h0, zero_mul]
    rw [← map_mul, QuadRing.mul_conj, ← norm_cast_int (hβ := Or.inr rfl), hϖn, map_intCast,
      Int.cast_natCast] at hmul0
    exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp ((ZMod.natCast_eq_zero_iff p q).mp hmul0))
  have hϖc_ne : f ϖ.conj ≠ 0 := by
    intro h0
    have hmul0 : f ϖ * f ϖ.conj = 0 := by rw [h0, mul_zero]
    rw [← map_mul, QuadRing.mul_conj, ← norm_cast_int (hβ := Or.inr rfl), hϖn, map_intCast,
      Int.cast_natCast] at hmul0
    exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp ((ZMod.natCast_eq_zero_iff p q).mp hmul0))
  have hpow3 : ((f ϖ) ^ k) ^ 3 = 1 := by
    rw [← pow_mul, show k * 3 = q - 1 by omega]; exact ZMod.pow_card_sub_one_eq_one hϖ_ne
  have hprod1 : ((f ϖ) ^ k * ((f ϖ.conj) ^ k)⁻¹) * ((f ϖ) ^ (2 * k) * (f ϖ.conj) ^ k) = 1 := by
    have hne : (f ϖ.conj) ^ k ≠ 0 := pow_ne_zero _ hϖc_ne
    calc ((f ϖ) ^ k * ((f ϖ.conj) ^ k)⁻¹) * ((f ϖ) ^ (2 * k) * (f ϖ.conj) ^ k)
        = ((f ϖ) ^ k * (f ϖ) ^ (2 * k)) * (((f ϖ.conj) ^ k)⁻¹ * (f ϖ.conj) ^ k) := by ring
      _ = (f ϖ) ^ (3 * k) * 1 := by rw [← pow_add, show k + 2 * k = 3 * k by omega, inv_mul_cancel₀ hne]
      _ = 1 := by rw [mul_one, mul_comm 3 k, pow_mul, hpow3]
  have hne_rhs : (f ϖ) ^ (2 * k) * (f ϖ.conj) ^ k ≠ 0 := mul_ne_zero (pow_ne_zero _ hϖ_ne) (pow_ne_zero _ hϖc_ne)
  exact mul_right_cancel₀ hne_rhs (by
    change χ (q : ZMod p) * ((f ϖ) ^ (2 * k) * (f ϖ.conj) ^ k) =
      (f ϖ) ^ k * ((f ϖ.conj) ^ k)⁻¹ * ((f ϖ) ^ (2 * k) * (f ϖ.conj) ^ k)
    rw [← hEq, hinv_q, hEq, hprod1])

/-- **Cubic supplementary law for `3`**: for primary `ϖ = ⟨x, y⟩` of prime norm `p ≡ 1 (mod 3)`,
`chi3Ring ϖ 3 = omega1 ^ ((y / 3 % 3).toNat)`. -/
private lemma chi3Ring_three {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1)
    (ϖ : QuadRing 1) (hϖn : ϖ.norm = p) (hϖp : isPrimary1 ϖ) :
    chi3Ring (Fact.out : p.Prime) hp3 ϖ hϖn 3 = omega1 ^ ((ϖ.im / 3 % 3).toNat) := by
  have hp : p.Prime := Fact.out
  have hp3ne : (3 : ZMod p) ≠ 0 := by
    intro h3; have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff 3 p).mp h3); omega
  -- Define the three cubic Gauss periods `η₀, η₁, η₂ ∈ AddMonoidAlgebra ℤ (ZMod p)`
  let etaZ : Fin 3 → AddMonoidAlgebra ℤ (ZMod p) := fun j =>
    ∑ t : ZMod p, if t ≠ 0 ∧ chi3Ring hp hp3 ϖ hϖn t = omega1 ^ (j : ℕ) then AddMonoidAlgebra.single t 1 else 0
  let liftQ : AddMonoidAlgebra ℤ (ZMod p) →+* AddMonoidAlgebra (QuadRing 1) (ZMod p) :=
    mapCoeffRingHom (Int.castRingHom (QuadRing 1))
  let red3 : AddMonoidAlgebra ℤ (ZMod p) →+* AddMonoidAlgebra (ZMod 3) (ZMod p) :=
    mapCoeffRingHom (Int.castRingHom (ZMod 3))
  have hω_pow : omega1 ^ 0 = 1 ∧ omega1 ^ 1 = omega1 ∧ omega1 ^ 2 = ⟨0, -1⟩ := ⟨by decide, by decide, by decide⟩
  have hetaZ_Z : ∀ (j : Fin 3) (s : ZMod p), (etaZ j).coeff s =
      if s ≠ 0 ∧ chi3Ring hp hp3 ϖ hϖn s = omega1 ^ (j : ℕ) then (1 : ℤ) else 0 := fun j s => by
    simp only [etaZ, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    have hterm : ∀ t : ZMod p,
        (if t ≠ 0 ∧ chi3Ring hp hp3 ϖ hϖn t = omega1 ^ (j : ℕ) then AddMonoidAlgebra.single t (1 : ℤ) else 0).coeff s =
        if t = s then (if s ≠ 0 ∧ chi3Ring hp hp3 ϖ hϖn s = omega1 ^ (j : ℕ) then (1 : ℤ) else 0) else 0 := fun t => by
      by_cases hcond : t ≠ 0 ∧ chi3Ring hp hp3 ϖ hϖn t = omega1 ^ (j : ℕ)
      · rw [if_pos hcond, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        by_cases hts : t = s
        · subst hts; simp [hcond]
        · simp [hts]
      · rw [if_neg hcond, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        by_cases hts : t = s
        · subst hts; simp [hcond]
        · simp [hts]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq' Finset.univ s, if_pos (Finset.mem_univ s)]
  have hG_eq : gaussSum (chi3Ring hp hp3 ϖ hϖn) =
      liftQ (etaZ 0 - etaZ 2) + AddMonoidAlgebra.single (0 : ZMod p) omega1 * liftQ (etaZ 1 - etaZ 2) := by
    apply addMonoidAlgebra_ext; intro s
    rw [gaussSum_coeff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, single_zero_mul_apply,
      mapCoeffRingHom_coeff, mapCoeffRingHom_coeff, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_sub,
      Finsupp.sub_apply, Finsupp.sub_apply, hetaZ_Z 0, hetaZ_Z 1, hetaZ_Z 2]
    by_cases hs : s = 0
    · subst hs; simp [chi3Ring_zero]
    · have hm := chi3Ring_mem_cubeUnits hp hp3 ϖ hϖn hs
      simp only [cubeUnitFinset, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h <;> rw [h]
      · simp [hs, hω_pow]; decide
      · simp [hs, hω_pow]; decide
      · simp [hs, hω_pow]; decide
  have hGc_eq : gaussSum (fun t => (chi3Ring hp hp3 ϖ hϖn t).conj) =
      liftQ (etaZ 0 - etaZ 2) + AddMonoidAlgebra.single (0 : ZMod p) omega1.conj * liftQ (etaZ 1 - etaZ 2) := by
    apply addMonoidAlgebra_ext; intro s
    rw [gaussSum_coeff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, single_zero_mul_apply,
      mapCoeffRingHom_coeff, mapCoeffRingHom_coeff, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_sub,
      Finsupp.sub_apply, Finsupp.sub_apply, hetaZ_Z 0, hetaZ_Z 1, hetaZ_Z 2]
    by_cases hs : s = 0
    · subst hs; simp [chi3Ring_zero, QuadRing.conj]; rfl
    · have hm := chi3Ring_mem_cubeUnits hp hp3 ϖ hϖn hs
      simp only [cubeUnitFinset, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h <;> rw [h]
      · simp [hs, hω_pow]; decide
      · simp [hs, hω_pow]; decide
      · simp [hs, hω_pow]; decide
  -- Compute `G^3 - G_conj^3` BOTH ways!
  obtain ⟨_, hG3⟩ := chi3Ring_gauss_identities hp3 ϖ hϖn hϖp (RingHom.id (QuadRing 1))
  simp only [RingHom.id_apply] at hG3
  have hGc3 : (gaussSum (fun t => (chi3Ring hp hp3 ϖ hϖn t).conj)) ^ 3 =
      AddMonoidAlgebra.single (0 : ZMod p) (-ϖ.conj) *
        (AddMonoidAlgebra.single (0 : ZMod p) (p : QuadRing 1) - phiSum (QuadRing 1) p) := by
    let conjHom : QuadRing 1 →+* QuadRing 1 :=
      { toFun := QuadRing.conj
        map_one' := conj_one
        map_mul' := conj_mul
        map_zero' := by apply QuadRing.ext <;> simp [QuadRing.conj]
        map_add' := fun a b => by apply QuadRing.ext <;> simp [QuadRing.conj] <;> ring }
    obtain ⟨_, h⟩ := chi3Ring_gauss_identities hp3 ϖ hϖn hϖp conjHom
    simpa [conjHom] using h
  -- Subtract: `3 * (etaZ₀ - η₂)(etaZ₁ - η₂)(etaZ₀ - η₁) = -ϖ.im * (p - Φ)` in `AddMonoidAlgebra ℤ (ZMod p)`!
  have hdiffZ : (etaZ 0 - etaZ 2) * (etaZ 1 - etaZ 2) * (etaZ 0 - etaZ 1) =
      AddMonoidAlgebra.single (0 : ZMod p) (-(ϖ.im / 3)) *
        (AddMonoidAlgebra.single (0 : ZMod p) (p : ℤ) - phiSum ℤ p) := by
    have hdiffQ : AddMonoidAlgebra.single (0 : ZMod p) ((3 : QuadRing 1) * (omega1 - omega1.conj)) *
        liftQ ((etaZ 0 - etaZ 2) * (etaZ 1 - etaZ 2) * (etaZ 0 - etaZ 1)) =
        AddMonoidAlgebra.single (0 : ZMod p) (-(ϖ.im : QuadRing 1) * (omega1 - omega1.conj)) *
          liftQ (AddMonoidAlgebra.single (0 : ZMod p) (p : ℤ) - phiSum ℤ p) := by
      have hω_alg : ∀ A B : AddMonoidAlgebra (QuadRing 1) (ZMod p),
          (A + AddMonoidAlgebra.single (0 : ZMod p) omega1 * B) ^ 3 -
          (A + AddMonoidAlgebra.single (0 : ZMod p) omega1.conj * B) ^ 3 =
          AddMonoidAlgebra.single (0 : ZMod p) ((3 : QuadRing 1) * (omega1 - omega1.conj)) * (A * B * (A - B)) := by
        intro A B
        have h1 : (AddMonoidAlgebra.single (0 : ZMod p) omega1) ^ 2 =
            AddMonoidAlgebra.single (0 : ZMod p) omega1.conj := by
          rw [sq, AddMonoidAlgebra.single_mul_single, zero_add]; exact congrArg _ (by decide)
        have h2 : (AddMonoidAlgebra.single (0 : ZMod p) omega1.conj) ^ 2 =
            AddMonoidAlgebra.single (0 : ZMod p) omega1 := by
          rw [sq, AddMonoidAlgebra.single_mul_single, zero_add]; exact congrArg _ (by decide)
        have h3 : (AddMonoidAlgebra.single (0 : ZMod p) omega1) ^ 3 = 1 := by
          rw [single_pow, mul_zero, show omega1 ^ 3 = 1 by decide, ← AddMonoidAlgebra.one_def]
        have h4 : (AddMonoidAlgebra.single (0 : ZMod p) omega1.conj) ^ 3 = 1 := by
          rw [single_pow, mul_zero, show omega1.conj ^ 3 = 1 by decide, ← AddMonoidAlgebra.one_def]
        have hsub : AddMonoidAlgebra.single (0 : ZMod p) ((3 : QuadRing 1) * (omega1 - omega1.conj)) =
            3 * (AddMonoidAlgebra.single (0 : ZMod p) omega1 - AddMonoidAlgebra.single (0 : ZMod p) omega1.conj) := by
          have h3s : (3 : AddMonoidAlgebra (QuadRing 1) (ZMod p)) = AddMonoidAlgebra.single (0 : ZMod p) (3 : QuadRing 1) := by
            rw [show (3 : QuadRing 1) = 1 + 1 + 1 by decide, AddMonoidAlgebra.single_add,
              AddMonoidAlgebra.single_add, ← AddMonoidAlgebra.one_def]; ring
          rw [h3s, ← AddMonoidAlgebra.single_sub, AddMonoidAlgebra.single_mul_single, zero_add]
        rw [hsub]
        linear_combination B ^ 3 * (h3 - h4) + 3 * A * B ^ 2 * (h1 - h2)
      have hLHS := hω_alg (liftQ (etaZ 0 - etaZ 2)) (liftQ (etaZ 1 - etaZ 2))
      rw [← hG_eq, ← hGc_eq, hG3, hGc3, ← map_sub, ← map_mul, ← map_mul] at hLHS
      have hsub_ϖ : (-ϖ : QuadRing 1) - (-ϖ.conj) = -(ϖ.im : QuadRing 1) * (omega1 - omega1.conj) := by
        apply QuadRing.ext
        · simp [QuadRing.conj, omega1, QuadRing.intCast_re, QuadRing.intCast_im, QuadRing.mul_re]
        · simp [QuadRing.conj, omega1, QuadRing.intCast_re, QuadRing.intCast_im, QuadRing.mul_im]; ring
      have hlift_rhs : liftQ (AddMonoidAlgebra.single (0 : ZMod p) (p : ℤ) - phiSum ℤ p) =
          AddMonoidAlgebra.single (0 : ZMod p) (p : QuadRing 1) - phiSum (QuadRing 1) p := by
        simp only [liftQ, phiSum, map_sub, map_sum, mapCoeffRingHom_single, eq_intCast,
          Int.cast_natCast, map_one]
      rw [show (etaZ 0 - etaZ 2) - (etaZ 1 - etaZ 2) = etaZ 0 - etaZ 1 by ring] at hLHS
      rw [hlift_rhs, ← hLHS, ← sub_mul, ← AddMonoidAlgebra.single_sub, hsub_ϖ]
    apply addMonoidAlgebra_ext; intro s
    have hEq := congrArg (fun g : AddMonoidAlgebra (QuadRing 1) (ZMod p) => g.coeff s) hdiffQ
    rw [single_zero_mul_apply, single_zero_mul_apply, mapCoeffRingHom_coeff, mapCoeffRingHom_coeff,
      show (3 : QuadRing 1) * (omega1 - omega1.conj) = ⟨-3, 6⟩ by decide,
      show omega1 - omega1.conj = ⟨-1, 2⟩ by decide] at hEq
    have him := congrArg QuadRing.im hEq
    simp only [eq_intCast, QuadRing.mul_im, QuadRing.mul_re, QuadRing.neg_re, QuadRing.neg_im,
      QuadRing.intCast_re, QuadRing.intCast_im] at him
    have h3y : ϖ.im = 3 * (ϖ.im / 3) := by have := hϖp.2; omega
    rw [h3y] at him
    rw [single_zero_mul_apply]
    linarith
  -- Reduce `hdiffZ` modulo 3!
  have hdiff3 := congrArg red3 hdiffZ
  have hetaZ_app : ∀ (j : Fin 3) (t : ZMod p), (red3 (etaZ j)).coeff t =
      if t ≠ 0 ∧ chi3Ring hp hp3 ϖ hϖn t = omega1 ^ (j : ℕ) then (1 : ZMod 3) else 0 := fun j t => by
    rw [mapCoeffRingHom_coeff, hetaZ_Z j t]
    by_cases h : t ≠ 0 ∧ chi3Ring hp hp3 ϖ hϖn t = omega1 ^ (j : ℕ) <;> simp [h]
  have hetaZ_sum : red3 (etaZ 0) + red3 (etaZ 1) + red3 (etaZ 2) = phiSum (ZMod 3) p - 1 := by
    apply addMonoidAlgebra_ext; intro s
    rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub,
      Finsupp.add_apply, Finsupp.add_apply, Finsupp.sub_apply, phiSum_coeff,
      AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      hetaZ_app 0, hetaZ_app 1, hetaZ_app 2]
    by_cases hs : s = 0
    · subst hs; simp
    · rw [if_neg (Ne.symm hs), sub_zero]
      have hm := chi3Ring_mem_cubeUnits hp hp3 ϖ hϖn hs
      simp only [cubeUnitFinset, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h <;> rw [h] <;> simp [hs, hω_pow] <;> decide
  set f3 := red3 (etaZ 0) - red3 (etaZ 1)
  set S3 := phiSum (ZMod 3) p - 1
  have hchar3 : CharP (AddMonoidAlgebra (ZMod 3) (ZMod p)) 3 := addMonoidAlgebra_charP
  have h3zero : (3 : AddMonoidAlgebra (ZMod 3) (ZMod p)) = 0 := CharP.cast_eq_zero _ 3
  -- Prove `phiSum * f3 = 0` (the two cubic cosets have equal cardinality)
  have hphi_f3 : phiSum (ZMod 3) p * f3 = 0 := by
    obtain ⟨a, ha0, haω⟩ : ∃ a : ZMod p, a ≠ 0 ∧ chi3Ring hp hp3 ϖ hϖn a = omega1 := by
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
      have hord : orderOf g = p - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
          ZMod.card_units_eq_totient, Nat.totient_prime hp]
      have hg1 : chi3Ring hp hp3 ϖ hϖn (g : ZMod p) ≠ 1 := by
        intro h1
        have hpow : (g : ZMod p) ^ ((p - 1) / 3) = 1 := by rw [← modPi_chi3Ring hp hp3 ϖ hϖn, h1, map_one]
        have hdiv : orderOf g ∣ (p - 1) / 3 := orderOf_dvd_of_pow_eq_one (Units.ext (by simpa using hpow))
        rw [hord] at hdiv; have hp_gt := hp.one_lt; exact absurd (Nat.le_of_dvd (by omega) hdiv) (by omega)
      have hm := chi3Ring_mem_cubeUnits hp hp3 ϖ hϖn g.ne_zero
      simp only [cubeUnitFinset, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · exact absurd h hg1
      · exact ⟨(g : ZMod p), g.ne_zero, h⟩
      · refine ⟨(g : ZMod p) ^ 2, pow_ne_zero 2 g.ne_zero, ?_⟩
        rw [sq, chi3Ring_mul, h]; decide
    have hsum0 : (∑ t : ZMod p, f3.coeff t) = 0 := by
      have hsub : (∑ t : ZMod p, f3.coeff t) = (∑ t : ZMod p, (red3 (etaZ 0)).coeff t) - ∑ t : ZMod p, (red3 (etaZ 1)).coeff t := by
        simp [f3, AddMonoidAlgebra.coeff_sub, Finset.sum_sub_distrib]
      rw [hsub]
      have hbij : (∑ t : ZMod p, (red3 (etaZ 0)).coeff t) = ∑ t : ZMod p, (red3 (etaZ 1)).coeff t := by
        refine Finset.sum_bij (fun t _ => a * t) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => mul_left_cancel₀ ha0 h)
          (fun y _ => ⟨a⁻¹ * y, Finset.mem_univ _, by rw [← mul_assoc, mul_inv_cancel₀ ha0, one_mul]⟩)
          (fun t _ => ?_)
        rw [hetaZ_app 0, hetaZ_app 1]
        have hiff : (t ≠ 0 ∧ chi3Ring hp hp3 ϖ hϖn t = omega1 ^ (0 : ℕ)) ↔
            (a * t ≠ 0 ∧ chi3Ring hp hp3 ϖ hϖn (a * t) = omega1 ^ (1 : ℕ)) := by
          rw [chi3Ring_mul, haω, hω_pow.1, hω_pow.2.1]
          constructor
          · rintro ⟨ht0, ht1⟩; exact ⟨mul_ne_zero ha0 ht0, by rw [ht1, mul_one]⟩
          · rintro ⟨hat0, hat1⟩
            have ht0 : t ≠ 0 := right_ne_zero_of_mul hat0
            refine ⟨ht0, ?_⟩
            have hm := chi3Ring_mem_cubeUnits hp hp3 ϖ hϖn ht0
            simp only [cubeUnitFinset, Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h | h
            · exact h
            · rw [h] at hat1; exact absurd hat1 (by decide)
            · rw [h] at hat1; exact absurd hat1 (by decide)
        exact if_congr hiff rfl rfl
      rw [hbij, sub_self]
    have hf3_eq : f3 = gaussSum (fun t => f3.coeff t) := by
      apply addMonoidAlgebra_ext; intro s; rw [gaussSum_coeff]
    rw [mul_comm, hf3_eq]; exact gaussSum_mul_phiSum hsum0
  -- Algebraic reduction mod 3: `red3 ((etaZ 0 - etaZ 2)(etaZ 1 - etaZ 2)(etaZ 0 - etaZ 1)) = f3 - f3 ^ 3`!
  have hLHS3 : red3 ((etaZ 0 - etaZ 2) * (etaZ 1 - etaZ 2) * (etaZ 0 - etaZ 1)) = f3 - f3 ^ 3 := by
    have h1 : red3 (etaZ 0) - red3 (etaZ 2) = -f3 - S3 := by
      linear_combination -hetaZ_sum + red3 (etaZ 0) * h3zero
    have h2 : red3 (etaZ 1) - red3 (etaZ 2) = f3 - S3 := by
      linear_combination -hetaZ_sum + red3 (etaZ 1) * h3zero
    have hSf : S3 * f3 = -f3 := by
      dsimp only [S3]; rw [sub_mul, one_mul, hphi_f3, zero_sub]
    have hS2f : S3 ^ 2 * f3 = f3 := by
      rw [sq, mul_assoc, hSf, mul_neg, hSf, neg_neg]
    rw [map_mul, map_mul, map_sub, map_sub, map_sub, h1, h2]
    calc (-f3 - S3) * (f3 - S3) * f3 = S3 ^ 2 * f3 - f3 ^ 3 := by ring
      _ = f3 - f3 ^ 3 := by rw [hS2f]
  -- Frobenius on `red3 (etaZ j)` in characteristic 3!
  have hetaZ_cube : ∀ (j : Fin 3) (c : Fin 3), chi3Ring hp hp3 ϖ hϖn 3 = omega1 ^ (c : ℕ) →
      (red3 (etaZ j)) ^ 3 = red3 (etaZ (j + c)) := by
    intro j c hc
    conv_lhs => rw [addMonoidAlgebra_eq_sum_single (red3 (etaZ j))]
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    rw [finset_sum_pow_char]
    simp_rw [single_pow]
    apply addMonoidAlgebra_ext; intro s
    simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
      Finsupp.finsetSum_apply, Finsupp.single_apply, Nat.cast_ofNat]
    have hiff : ∀ t : ZMod p, (3 : ZMod p) * t = s ↔ t = (3 : ZMod p)⁻¹ * s := fun t => by
      constructor
      · intro h; rw [← h, ← mul_assoc, inv_mul_cancel₀ hp3ne, one_mul]
      · intro h; rw [h, ← mul_assoc, mul_inv_cancel₀ hp3ne, one_mul]
    have hsum : (∑ t : ZMod p, if (3 : ZMod p) * t = s then (red3 (etaZ j)).coeff t ^ 3 else 0) =
        ∑ t : ZMod p, if t = (3 : ZMod p)⁻¹ * s then (red3 (etaZ j)).coeff t ^ 3 else 0 :=
      Finset.sum_congr rfl fun t _ => by simp [hiff t]
    rw [hsum, Finset.sum_ite_eq' Finset.univ ((3 : ZMod p)⁻¹ * s), if_pos (Finset.mem_univ _),
      ZMod.pow_card, hetaZ_app j, hetaZ_app (j + c)]
    have hcond_iff : ((3 : ZMod p)⁻¹ * s ≠ 0 ∧ chi3Ring hp hp3 ϖ hϖn ((3 : ZMod p)⁻¹ * s) = omega1 ^ (j : ℕ)) ↔
        (s ≠ 0 ∧ chi3Ring hp hp3 ϖ hϖn s = omega1 ^ ((j + c : Fin 3) : ℕ)) := by
      have hω3 : omega1 ^ 3 = 1 := by decide
      have hpow_jc : omega1 ^ (c : ℕ) * omega1 ^ (j : ℕ) = omega1 ^ ((j + c : Fin 3) : ℕ) := by
        rw [← pow_add]
        have hmod : (c : ℕ) + (j : ℕ) = 3 * (((c : ℕ) + (j : ℕ)) / 3) + ((j + c : Fin 3) : ℕ) := by
          have : ((j + c : Fin 3) : ℕ) = ((j : ℕ) + (c : ℕ)) % 3 := rfl
          omega
        rw [hmod, pow_add, pow_mul, hω3, one_pow, one_mul]
      have hs_eq : (3 : ZMod p) * ((3 : ZMod p)⁻¹ * s) = s := by rw [← mul_assoc, mul_inv_cancel₀ hp3ne, one_mul]
      constructor
      · rintro ⟨h0, h1⟩
        refine ⟨right_ne_zero_of_mul h0, ?_⟩
        rw [← hs_eq, chi3Ring_mul, hc, h1, hpow_jc]
      · rintro ⟨h0, h1⟩
        have h0' : (3 : ZMod p)⁻¹ * s ≠ 0 := mul_ne_zero (inv_ne_zero hp3ne) h0
        refine ⟨h0', ?_⟩
        have hmul : omega1 ^ (c : ℕ) * chi3Ring hp hp3 ϖ hϖn ((3 : ZMod p)⁻¹ * s) =
            omega1 ^ (c : ℕ) * omega1 ^ (j : ℕ) := by
          rw [← hc, ← chi3Ring_mul, hs_eq, h1, ← hpow_jc, ← hc]
        have hωc_ne : omega1 ^ (c : ℕ) ≠ 0 := by
          fin_cases c <;> decide
        have hsub0 : omega1 ^ (c : ℕ) * (chi3Ring hp hp3 ϖ hϖn ((3 : ZMod p)⁻¹ * s) - omega1 ^ (j : ℕ)) = 0 := by
          rw [mul_sub, hmul, sub_self]
        exact sub_eq_zero.mp (((mul_eq_zero_iff (hβ := Or.inr rfl) _ _).mp hsub0).resolve_left hωc_ne)
    exact if_congr hcond_iff rfl rfl
  -- Evaluate both sides of `hdiff3` at `1 : ZMod p`!
  have hRHS_at1 : (red3 (AddMonoidAlgebra.single (0 : ZMod p) (-(ϖ.im / 3)) *
      (AddMonoidAlgebra.single (0 : ZMod p) (p : ℤ) - phiSum ℤ p))).coeff (1 : ZMod p) =
      ((ϖ.im / 3 : ℤ) : ZMod 3) := by
    have hred_rhs : red3 (AddMonoidAlgebra.single (0 : ZMod p) (-(ϖ.im / 3)) *
        (AddMonoidAlgebra.single (0 : ZMod p) (p : ℤ) - phiSum ℤ p)) =
        AddMonoidAlgebra.single (0 : ZMod p) ((-(ϖ.im / 3) : ℤ) : ZMod 3) *
          (AddMonoidAlgebra.single (0 : ZMod p) ((p : ℤ) : ZMod 3) - phiSum (ZMod 3) p) := by
      simp only [red3, phiSum, map_mul, map_sub, map_sum, mapCoeffRingHom_single,
        eq_intCast, map_one]
    rw [hred_rhs, single_zero_mul_apply, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      if_neg (zero_ne_one : (0 : ZMod p) ≠ 1), phiSum_coeff]
    push_cast; ring
  have hF_at1 : (f3 - f3 ^ 3).coeff (1 : ZMod p) = ((ϖ.im / 3 : ℤ) : ZMod 3) := by
    rw [← hLHS3, hdiff3, hRHS_at1]
  have hm3 := chi3Ring_mem_cubeUnits hp hp3 ϖ hϖn hp3ne
  simp only [cubeUnitFinset, Finset.mem_insert, Finset.mem_singleton] at hm3
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hf3_cube : f3 ^ 3 = (red3 (etaZ 0)) ^ 3 - (red3 (etaZ 1)) ^ 3 := by
    dsimp only [f3]; rw [sub_eq_add_neg, add_pow_char, neg_eq_neg_one_mul, mul_pow]
    have : (-1 : AddMonoidAlgebra (ZMod 3) (ZMod p)) ^ 3 = -1 := by ring
    rw [this]; ring
  rcases hm3 with h3 | h3 | h3
  · have hc0 : chi3Ring hp hp3 ϖ hϖn 3 = omega1 ^ ((0 : Fin 3) : ℕ) := h3
    have h0 : f3 - f3 ^ 3 = 0 := by
      rw [hf3_cube, hetaZ_cube 0 0 hc0, hetaZ_cube 1 0 hc0]; simp [f3]
    rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hF_at1
    have hdiv3 : (3 : ℤ) ∣ (ϖ.im / 3) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hF_at1.symm
    have hmod0 : (ϖ.im / 3 % 3).toNat = 0 := by omega
    rw [h3, hmod0, pow_zero]; rfl
  · have hc1 : chi3Ring hp hp3 ϖ hϖn 3 = omega1 ^ ((1 : Fin 3) : ℕ) := h3
    have h1 : f3 - f3 ^ 3 = phiSum (ZMod 3) p - 1 := by
      rw [hf3_cube, hetaZ_cube 0 1 hc1, hetaZ_cube 1 1 hc1, show (0 : Fin 3) + 1 = 1 by decide,
        show (1 : Fin 3) + 1 = 2 by decide]
      linear_combination hetaZ_sum - red3 (etaZ 1) * h3zero
    rw [h1, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, phiSum_coeff, AddMonoidAlgebra.one_def,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      if_neg (zero_ne_one : (0 : ZMod p) ≠ 1), sub_zero] at hF_at1
    have hdiv3 : ((3 : ℕ) : ℤ) ∣ (ϖ.im / 3 - 1) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_one, ← hF_at1, sub_self]
    have hmod1 : (ϖ.im / 3 % 3).toNat = 1 := by omega
    rw [h3, hmod1, pow_one]; rfl
  · have hc2 : chi3Ring hp hp3 ϖ hϖn 3 = omega1 ^ ((2 : Fin 3) : ℕ) := by
      rw [h3]; exact (show omega1 ^ ((2 : Fin 3) : ℕ) = ⟨0, -1⟩ by decide).symm
    have h2 : f3 - f3 ^ 3 = -(phiSum (ZMod 3) p - 1) := by
      rw [hf3_cube, hetaZ_cube 0 2 hc2, hetaZ_cube 1 2 hc2, show (0 : Fin 3) + 2 = 2 by decide,
        show (1 : Fin 3) + 2 = 0 by decide]
      linear_combination -hetaZ_sum + red3 (etaZ 0) * h3zero
    rw [h2, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      phiSum_coeff, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      if_neg (zero_ne_one : (0 : ZMod p) ≠ 1), sub_zero] at hF_at1
    have hdiv3 : ((3 : ℕ) : ℤ) ∣ (ϖ.im / 3 - 2) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_ofNat, ← hF_at1,
        show (-1 : ZMod 3) - 2 = -((3 : ℕ) : ZMod 3) by ring, CharP.cast_eq_zero (ZMod 3) 3, neg_zero]
    have hmod2 : (ϖ.im / 3 % 3).toNat = 2 := by omega
    rw [h3, hmod2, hω_pow.2.2]

/- --- Section 4B Part 2: Explicit Hecke Characters `multCharA` and `multCharB` --- -/

private lemma quadRing_conj_pow {β : ℕ} (z : QuadRing β) (n : ℕ) :
    (z ^ n).conj = z.conj ^ n := by
  induction n with
  | zero => exact conj_one
  | succ k ih => rw [pow_succ, pow_succ, QuadRing.conj_mul, ih]

private lemma list_prod_map_norm_one {β : ℕ} {hβ : β = 0 ∨ β = 1} {α : Type*} (L : List α)
    (f : α → QuadRing β) (h : ∀ a ∈ L, (f a).norm = 1) : ((L.map f).prod).norm = 1 := by
  induction L with
  | nil => simp [QuadRing.norm_one]
  | cons a as ih =>
    simp only [List.map_cons, List.prod_cons, norm_mul (hβ := hβ)]
    rw [h a (by simp), ih (fun b hb => h b (by simp [hb])), one_mul]

private lemma list_prod_map_mul {R : Type*} [CommMonoid R] {α : Type*} (L : List α)
    (f g fg : α → R) (h : ∀ a ∈ L, fg a = f a * g a) :
    (L.map fg).prod = (L.map f).prod * (L.map g).prod := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.prod_cons, h a (by simp), ih (fun b hb => h b (by simp [hb]))]
    rw [mul_mul_mul_comm]

private lemma list_prod_map_conj {β : ℕ} {α : Type*} (L : List α)
    (f g : α → QuadRing β) (h : ∀ a ∈ L, g a = (f a).conj) :
    (L.map g).prod = ((L.map f).prod).conj := by
  induction L with
  | nil => simp [conj_one]
  | cons a as ih =>
    simp only [List.map_cons, List.prod_cons, h a (by simp), ih (fun b hb => h b (by simp [hb])),
      QuadRing.conj_mul]

private lemma quadRingMod0_noZeroDiv {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 3)
    {z w : QuadRingMod 0 q} (h : z * w = 0) : z = 0 ∨ w = 0 := by
  have : Fact q.Prime := ⟨hq⟩
  by_cases hz : z = 0
  · exact Or.inl hz
  · right
    have hnorm_ne : z.re ^ 2 + z.im ^ 2 ≠ (0 : ZMod q) := by
      intro h0
      by_cases hi : z.im = 0
      · have hr : z.re = 0 := by
          rw [hi, zero_pow two_ne_zero, add_zero] at h0; exact eq_zero_of_pow_eq_zero h0
        exact hz (QuadRingMod.ext hr hi)
      · have hsq : (z.re * z.im⁻¹) ^ 2 = (-1 : ZMod q) := by
          rw [mul_pow, inv_pow, eq_neg_of_add_eq_zero_left h0, neg_mul, mul_inv_cancel₀ (pow_ne_zero 2 hi)]
        have h4 : q % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := q)).mp ⟨z.re * z.im⁻¹, by rw [← sq]; exact hsq.symm⟩
        exact h4 hq4
    have hmul : (⟨z.re ^ 2 + z.im ^ 2, 0⟩ : QuadRingMod 0 q) * w = 0 := by
      have hc : z.conj * z = ⟨z.re ^ 2 + z.im ^ 2, 0⟩ := by
        apply QuadRingMod.ext <;> simp [QuadRingMod.conj] <;> ring
      rw [← hc, mul_assoc, h, mul_zero]
    have hre : (z.re ^ 2 + z.im ^ 2) * w.re = 0 := by
      have := congrArg QuadRingMod.re hmul; simpa using this
    have him : (z.re ^ 2 + z.im ^ 2) * w.im = 0 := by
      have := congrArg QuadRingMod.im hmul; simpa using this
    exact QuadRingMod.ext ((mul_eq_zero.mp hre).resolve_left hnorm_ne)
      ((mul_eq_zero.mp him).resolve_left hnorm_ne)

private lemma ofQuadRing0_unit0_inj {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 3)
    {u₁ u₂ : QuadRing 0} (h1 : u₁ ∈ unitFinset 0) (h2 : u₂ ∈ unitFinset 0)
    (heq : QuadRingMod.ofQuadRing 0 q u₁ = QuadRingMod.ofQuadRing 0 q u₂) : u₁ = u₂ := by
  have : Fact q.Prime := ⟨hq⟩
  have h10 : (1 : ZMod q) ≠ 0 := one_ne_zero
  have h1n1 : (1 : ZMod q) ≠ -1 := by
    intro h
    have h20 : ((2 : ℕ) : ZMod q) = 0 := by
      rw [Nat.cast_ofNat]; linear_combination h
    have hd := (ZMod.natCast_eq_zero_iff 2 q).mp h20
    have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd; omega
  simp only [unitFinset, ite_true, Finset.mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | (exfalso; have hr := congrArg QuadRingMod.re heq; have hi := congrArg QuadRingMod.im heq
       simp only [QuadRingMod.ofQuadRing, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
         Int.cast_zero, Int.cast_one, Int.cast_neg] at hr hi
       first | exact h10 hr | exact h10 hr.symm | exact h10 hi | exact h10 hi.symm
             | exact h1n1 hr | exact h1n1 hr.symm | exact h1n1 hi | exact h1n1 hi.symm
             | exact h10 (neg_eq_zero.mp hr) | exact h10 (neg_eq_zero.mp hr.symm))

private lemma exists_unit0_of_pow_quartic {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 3)
    {z : QuadRing 0} (hcop : Nat.Coprime z.norm q) :
    ∃ u ∈ unitFinset 0, QuadRingMod.ofQuadRing 0 q u =
      (QuadRingMod.ofQuadRing 0 q z) ^ ((q ^ 2 - 1) / 4) := by
  have : Fact q.Prime := ⟨hq⟩
  set x := QuadRingMod.ofQuadRing 0 q z
  set y := x ^ ((q ^ 2 - 1) / 4)
  have h4div : 4 * ((q ^ 2 - 1) / 4) = q ^ 2 - 1 := by
    have hq_sq : q ^ 2 = (q - 1) * (q + 1) + 1 := by
      have := hq.one_lt; zify [show 1 ≤ q by omega]; ring
    have h4 : 4 ∣ q + 1 := by omega
    have h4' : 4 ∣ q ^ 2 - 1 := by rw [hq_sq, Nat.add_sub_cancel]; exact dvd_mul_of_dvd_right h4 _
    exact Nat.mul_div_cancel' h4'
  have hy4 : y ^ 4 = 1 := by
    have hpow : y ^ 4 = x ^ ((q + 1) * (q - 1)) := by
      rw [← pow_mul, mul_comm, h4div]
      congr 1; have := hq.one_lt; zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring
    rw [hpow, pow_mul]
    have hq1 : x ^ (q + 1) = ⟨(z.norm : ZMod q), 0⟩ := by
      rw [pow_succ, QuadRingMod.pow_prime_mod3_eq_conj hq hq4, ← QuadRingMod.ofQuadRing_conj,
        ← map_mul, mul_comm z.conj z, QuadRing.mul_conj, ← norm_cast_int (hβ := Or.inl rfl)]
      apply QuadRingMod.ext <;> simp [QuadRingMod.ofQuadRing]
    have hcast_pow : ∀ (a : ZMod q) (n : ℕ), (⟨a, 0⟩ : QuadRingMod 0 q) ^ n = ⟨a ^ n, 0⟩ := fun a n => by
      induction n with
      | zero => apply QuadRingMod.ext <;> simp
      | succ n ih => rw [pow_succ, ih]; apply QuadRingMod.ext <;> simp [pow_succ]
    rw [hq1, hcast_pow]
    have hzn : (z.norm : ZMod q) ≠ 0 := by
      intro h0
      have hd := (ZMod.natCast_eq_zero_iff z.norm q).mp h0
      exact hq.not_dvd_one (hcop ▸ Nat.dvd_gcd hd dvd_rfl)
    rw [ZMod.pow_card_sub_one_eq_one hzn]; rfl
  have hfac : (y - 1) * (y + 1) * (y - ⟨0, 1⟩) * (y + ⟨0, 1⟩) = 0 := by
    have hi2 : (⟨0, 1⟩ : QuadRingMod 0 q) ^ 2 = -1 := by apply QuadRingMod.ext <;> simp [sq]
    have h1 : (y - 1) * (y + 1) = y ^ 2 - 1 := by ring
    have h2 : (y - ⟨0, 1⟩) * (y + ⟨0, 1⟩) = y ^ 2 + 1 := by
      linear_combination -hi2
    calc (y - 1) * (y + 1) * (y - ⟨0, 1⟩) * (y + ⟨0, 1⟩)
        = ((y - 1) * (y + 1)) * ((y - ⟨0, 1⟩) * (y + ⟨0, 1⟩)) := by ring
      _ = (y ^ 2 - 1) * (y ^ 2 + 1) := by rw [h1, h2]
      _ = y ^ 4 - 1 := by ring
      _ = 0 := by rw [hy4, sub_self]
  rcases quadRingMod0_noZeroDiv hq hq4 hfac with h123 | h4
  · rcases quadRingMod0_noZeroDiv hq hq4 h123 with h12 | h3
    · rcases quadRingMod0_noZeroDiv hq hq4 h12 with h1 | h2
      · refine ⟨⟨1, 0⟩, by decide, ?_⟩
        rw [sub_eq_zero.mp h1]; apply QuadRingMod.ext <;> simp [QuadRingMod.ofQuadRing]
      · refine ⟨⟨-1, 0⟩, by decide, ?_⟩
        have : y = -1 := eq_neg_of_add_eq_zero_left h2
        rw [this]; apply QuadRingMod.ext <;> simp [QuadRingMod.ofQuadRing]
    · refine ⟨⟨0, 1⟩, by decide, ?_⟩
      rw [sub_eq_zero.mp h3]; apply QuadRingMod.ext <;> simp [QuadRingMod.ofQuadRing]
  · refine ⟨⟨0, -1⟩, by decide, ?_⟩
    have : y = -⟨0, 1⟩ := eq_neg_of_add_eq_zero_left h4
    rw [this]; apply QuadRingMod.ext <;> simp [QuadRingMod.ofQuadRing]

private noncomputable def quarticMod0Ring (q : ℕ) (_hq : q.Prime) (_hq4 : q % 4 = 3) (z : QuadRing 0) :
    QuadRing 0 :=
  if h : ∃ u ∈ unitFinset 0, QuadRingMod.ofQuadRing 0 q u =
      (QuadRingMod.ofQuadRing 0 q z) ^ ((q ^ 2 - 1) / 4)
  then h.choose else 1

private lemma quarticMod0Ring_spec {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 3)
    {z : QuadRing 0} (hcop : Nat.Coprime z.norm q) :
    quarticMod0Ring q hq hq4 z ∈ unitFinset 0 ∧
      QuadRingMod.ofQuadRing 0 q (quarticMod0Ring q hq hq4 z) =
        (QuadRingMod.ofQuadRing 0 q z) ^ ((q ^ 2 - 1) / 4) := by
  have h := exists_unit0_of_pow_quartic hq hq4 hcop
  simpa [quarticMod0Ring, h] using h.choose_spec

private lemma quarticMod0Ring_eq {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 3)
    {z u : QuadRing 0} (hcop : Nat.Coprime z.norm q) (hu : u ∈ unitFinset 0)
    (heq : QuadRingMod.ofQuadRing 0 q u = (QuadRingMod.ofQuadRing 0 q z) ^ ((q ^ 2 - 1) / 4)) :
    quarticMod0Ring q hq hq4 z = u := by
  obtain ⟨hmem, hspec⟩ := quarticMod0Ring_spec hq hq4 hcop
  exact ofQuadRing0_unit0_inj hq hq4 hmem hu (hspec.trans heq.symm)

private lemma quarticMod0Ring_mul {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 3)
    {z w : QuadRing 0} (hz : Nat.Coprime z.norm q) (hw : Nat.Coprime w.norm q) :
    quarticMod0Ring q hq hq4 (z * w) =
      quarticMod0Ring q hq hq4 z * quarticMod0Ring q hq hq4 w := by
  have hzw : Nat.Coprime (z * w).norm q := by rw [norm_mul (hβ := Or.inl rfl)]; exact hz.mul_left hw
  obtain ⟨hz_m, hz_s⟩ := quarticMod0Ring_spec hq hq4 hz
  obtain ⟨hw_m, hw_s⟩ := quarticMod0Ring_spec hq hq4 hw
  have hprod_m : quarticMod0Ring q hq hq4 z * quarticMod0Ring q hq hq4 w ∈ unitFinset 0 := by
    rw [mem_unitFinset_iff (hβ := Or.inl rfl), norm_mul (hβ := Or.inl rfl),
      (mem_unitFinset_iff (hβ := Or.inl rfl) _).mp hz_m,
      (mem_unitFinset_iff (hβ := Or.inl rfl) _).mp hw_m, one_mul]
  exact quarticMod0Ring_eq hq hq4 hzw hprod_m (by rw [map_mul, hz_s, hw_s, ← mul_pow, ← map_mul])

private lemma quarticMod0Ring_intCast {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 3)
    {d : ℤ} (hcop : Nat.Coprime d.natAbs q) :
    quarticMod0Ring q hq hq4 (d : QuadRing 0) = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hdn : Nat.Coprime ((d : QuadRing 0)).norm q := by
    rw [norm_intCast (hβ := Or.inl rfl), sq]; exact hcop.mul_left hcop
  refine quarticMod0Ring_eq hq hq4 hdn (by decide) ?_
  have hd_ne : (d : ZMod q) ≠ 0 := by
    intro h0
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd d q).mp h0
    have hq_dvd : q ∣ d.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)
    exact hq.not_dvd_one (hcop ▸ Nat.dvd_gcd hq_dvd dvd_rfl)
  have hdiv : (q ^ 2 - 1) / 4 = (q - 1) * ((q + 1) / 4) := by
    have h4 : 4 * ((q + 1) / 4) = q + 1 := by omega
    have hq1 : 1 ≤ q := hq.one_lt.le
    have h1 : 4 * ((q - 1) * ((q + 1) / 4)) + 1 = q ^ 2 := by
      zify [hq1]; nlinarith
    omega
  have hcast_pow : ∀ (a : ZMod q) (n : ℕ), (⟨a, 0⟩ : QuadRingMod 0 q) ^ n = ⟨a ^ n, 0⟩ := fun a n => by
    induction n with
    | zero => apply QuadRingMod.ext <;> simp
    | succ n ih => rw [pow_succ, ih]; apply QuadRingMod.ext <;> simp [pow_succ]
  have hd_eq : QuadRingMod.ofQuadRing 0 q (d : QuadRing 0) = ⟨(d : ZMod q), 0⟩ := by
    apply QuadRingMod.ext
    · change ((d : QuadRing 0).re : ZMod q) = (d : ZMod q); rw [QuadRing.intCast_re]
    · change ((d : QuadRing 0).im : ZMod q) = 0; rw [QuadRing.intCast_im, Int.cast_zero]
  rw [hd_eq, hdiv, pow_mul, hcast_pow, ZMod.pow_card_sub_one_eq_one hd_ne, hcast_pow, one_pow]
  apply QuadRingMod.ext <;> simp [QuadRingMod.ofQuadRing]

private lemma quarticMod0Ring_conj {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 3)
    {z : QuadRing 0} (hcop : Nat.Coprime z.norm q) :
    quarticMod0Ring q hq hq4 z.conj = (quarticMod0Ring q hq hq4 z).conj := by
  have hzc : Nat.Coprime z.conj.norm q := by rwa [QuadRing.norm_conj]
  obtain ⟨hm, hs⟩ := quarticMod0Ring_spec hq hq4 hcop
  have hcm : (quarticMod0Ring q hq hq4 z).conj ∈ unitFinset 0 := by
    rw [mem_unitFinset_iff (hβ := Or.inl rfl), QuadRing.norm_conj]
    exact (mem_unitFinset_iff (hβ := Or.inl rfl) _).mp hm
  refine quarticMod0Ring_eq hq hq4 hzc hcm ?_
  rw [QuadRingMod.ofQuadRing_conj, ← QuadRingMod.pow_prime_mod3_eq_conj hq hq4, hs,
    QuadRingMod.ofQuadRing_conj, ← QuadRingMod.pow_prime_mod3_eq_conj hq hq4,
    ← pow_mul, ← pow_mul, mul_comm]

private lemma quarticMod0Ring_periodic {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 3)
    (z : QuadRing 0) (k₁ k₂ : ℤ) :
    quarticMod0Ring q hq hq4 ⟨z.re + (q : ℤ) * k₁, z.im + (q : ℤ) * k₂⟩ =
      quarticMod0Ring q hq hq4 z := by
  simp only [quarticMod0Ring, QuadRingMod.ofQuadRing_periodic]

/-- Split quartic factor at prime `q ≡ 1 (mod 4)`. -/
private noncomputable def quarticSplit0Ring (q : ℕ) (hq : q.Prime) (hq4 : q % 4 = 1) (z : QuadRing 0) :
    QuadRing 0 :=
  let lam := (exists_primary0_of_prime hq hq4).choose
  let hlam := (exists_primary0_of_prime hq hq4).choose_spec.1
  chi4Ring hq hq4 lam hlam (modPi (Or.inl rfl) hq lam hlam z) *
    (chi4Ring hq hq4 lam hlam (modPi (Or.inl rfl) hq lam hlam z.conj)).conj

private lemma modPi_ne_zero_of_coprime {β q : ℕ} {hβ : β = 0 ∨ β = 1} (hq : q.Prime)
    (lam : QuadRing β) (hlam : lam.norm = q) {z : QuadRing β} (hcop : Nat.Coprime z.norm q) :
    modPi hβ hq lam hlam z ≠ 0 := by
  intro h0
  have hdvd : lam ∣ z := dvd_of_modPi_eq_zero hβ hq lam hlam h0
  obtain ⟨c, hc⟩ := hdvd
  have hqn : q ∣ z.norm := ⟨c.norm, by rw [hc, norm_mul (hβ := hβ), hlam]⟩
  exact hq.not_dvd_one (hcop ▸ Nat.dvd_gcd hqn dvd_rfl)

private lemma modPi_periodic {β q : ℕ} {hβ : β = 0 ∨ β = 1} (hq : q.Prime)
    (lam : QuadRing β) (hlam : lam.norm = q) (z : QuadRing β) (k₁ k₂ : ℤ) :
    modPi hβ hq lam hlam ⟨z.re + (q : ℤ) * k₁, z.im + (q : ℤ) * k₂⟩ = modPi hβ hq lam hlam z := by
  have : Fact q.Prime := ⟨hq⟩
  have hsplit : (⟨z.re + (q : ℤ) * k₁, z.im + (q : ℤ) * k₂⟩ : QuadRing β) =
      z + ((q : ℤ) : QuadRing β) * ⟨k₁, k₂⟩ := by
    apply QuadRing.ext <;> simp [QuadRing.mul_re, QuadRing.mul_im]
  have hq0 : modPi hβ hq lam hlam ((q : ℤ) : QuadRing β) = 0 := by
    rw [map_intCast, Int.cast_natCast, ZMod.natCast_self]
  rw [hsplit, map_add, map_mul, hq0, zero_mul, add_zero]

private lemma quarticSplit0Ring_mem_units {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1)
    {z : QuadRing 0} (hcop : Nat.Coprime z.norm q) :
    quarticSplit0Ring q hq hq4 z ∈ unitFinset 0 := by
  set lam := (exists_primary0_of_prime hq hq4).choose
  set hlam := (exists_primary0_of_prime hq hq4).choose_spec.1
  have h1 := chi4Ring_mem_units hq hq4 lam hlam (modPi_ne_zero_of_coprime (hβ := Or.inl rfl) hq lam hlam hcop)
  have h2 := chi4Ring_mem_units hq hq4 lam hlam
    (modPi_ne_zero_of_coprime (hβ := Or.inl rfl) hq lam hlam (by rwa [QuadRing.norm_conj] : Nat.Coprime z.conj.norm q))
  rw [mem_unitFinset_iff (hβ := Or.inl rfl), quarticSplit0Ring, norm_mul (hβ := Or.inl rfl), QuadRing.norm_conj,
    (mem_unitFinset_iff (hβ := Or.inl rfl) _).mp h1, (mem_unitFinset_iff (hβ := Or.inl rfl) _).mp h2, one_mul]

private lemma quarticSplit0Ring_mul {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1) (z w : QuadRing 0) :
    quarticSplit0Ring q hq hq4 (z * w) =
      quarticSplit0Ring q hq hq4 z * quarticSplit0Ring q hq hq4 w := by
  simp only [quarticSplit0Ring, QuadRing.conj_mul, map_mul, chi4Ring_mul]
  ring

private lemma quarticSplit0Ring_intCast {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1)
    {d : ℤ} (hcop : Nat.Coprime d.natAbs q) :
    quarticSplit0Ring q hq hq4 (d : QuadRing 0) = 1 := by
  set lam := (exists_primary0_of_prime hq hq4).choose
  set hlam := (exists_primary0_of_prime hq hq4).choose_spec.1
  have hdn : Nat.Coprime ((d : QuadRing 0)).norm q := by
    rw [norm_intCast (hβ := Or.inl rfl), sq]; exact hcop.mul_left hcop
  have hne : modPi (Or.inl rfl) hq lam hlam (d : QuadRing 0) ≠ 0 :=
    modPi_ne_zero_of_coprime (hβ := Or.inl rfl) hq lam hlam hdn
  have hu : (chi4Ring hq hq4 lam hlam (modPi (Or.inl rfl) hq lam hlam (d : QuadRing 0))).norm = 1 :=
    (mem_unitFinset_iff (hβ := Or.inl rfl) _).mp (chi4Ring_mem_units hq hq4 lam hlam hne)
  have hconj : ((d : QuadRing 0)).conj = (d : QuadRing 0) := by
    apply QuadRing.ext <;> simp [QuadRing.conj, QuadRing.intCast_re, QuadRing.intCast_im]
  change chi4Ring hq hq4 lam hlam (modPi (Or.inl rfl) hq lam hlam (d : QuadRing 0)) *
      (chi4Ring hq hq4 lam hlam (modPi (Or.inl rfl) hq lam hlam (d : QuadRing 0).conj)).conj = 1
  rw [hconj, QuadRing.mul_conj, ← norm_cast_int (hβ := Or.inl rfl), hu]
  simp

private lemma quarticSplit0Ring_conj {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1) (z : QuadRing 0) :
    quarticSplit0Ring q hq hq4 z.conj = (quarticSplit0Ring q hq hq4 z).conj := by
  simp only [quarticSplit0Ring, conj_conj, QuadRing.conj_mul, mul_comm]

private lemma quarticSplit0Ring_periodic {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1)
    (z : QuadRing 0) (k₁ k₂ : ℤ) :
    quarticSplit0Ring q hq hq4 ⟨z.re + (q : ℤ) * k₁, z.im + (q : ℤ) * k₂⟩ =
      quarticSplit0Ring q hq hq4 z := by
  simp only [quarticSplit0Ring]
  have hc : (⟨z.re + (q : ℤ) * k₁, z.im + (q : ℤ) * k₂⟩ : QuadRing 0).conj =
      ⟨z.conj.re + (q : ℤ) * k₁, z.conj.im + (q : ℤ) * (-k₂)⟩ := by
    apply QuadRing.ext
    · simp [QuadRing.conj]
    · simp [QuadRing.conj]; ring
  rw [hc, modPi_periodic, modPi_periodic]

/-- Sign factor `(-1)^(z.im / 2)` for primary `z : QuadRing 0` (`= chi4 ϖ (-1)` on primary `ϖ`). -/
private def signPrim0Ring (z : QuadRing 0) : QuadRing 0 :=
  if (z.im / 2) % 2 = 0 then 1 else -1

private lemma signPrim0Ring_mul {z w : QuadRing 0} (hz : isPrimary0 z) (hw : isPrimary0 w) :
    signPrim0Ring (z * w) = signPrim0Ring z * signPrim0Ring w := by
  rcases hz with ⟨hz1, hz2, _⟩; rcases hw with ⟨hw1, hw2, _⟩
  obtain ⟨b1, hb1⟩ : ∃ b1, z.im = 2 * b1 := ⟨z.im / 2, by omega⟩
  obtain ⟨b2, hb2⟩ : ∃ b2, w.im = 2 * b2 := ⟨w.im / 2, by omega⟩
  have h1 : z.im / 2 = b1 := by omega
  have h2 : w.im / 2 = b2 := by omega
  have hdiv : (z * w).im / 2 = z.re * b2 + w.re * b1 := by
    have hmul : (z * w).im = 2 * (z.re * b2 + w.re * b1) := by
      simp only [QuadRing.mul_im, hb1, hb2]; ring
    omega
  have hmod : ((z * w).im / 2) % 2 = (b1 + b2) % 2 := by
    rw [hdiv]
    obtain ⟨a1, ha1⟩ : ∃ a1, z.re = 2 * a1 + 1 := ⟨z.re / 2, by omega⟩
    obtain ⟨a2, ha2⟩ : ∃ a2, w.re = 2 * a2 + 1 := ⟨w.re / 2, by omega⟩
    rw [ha1, ha2]
    have : (2 * a1 + 1) * b2 + (2 * a2 + 1) * b1 = (b1 + b2) + 2 * (a1 * b2 + a2 * b1) := by ring
    rw [this]; omega
  simp only [signPrim0Ring, hmod, h1, h2]
  by_cases hb1p : b1 % 2 = 0 <;> by_cases hb2p : b2 % 2 = 0 <;>
    simp [show ((b1 + b2) % 2 = 0) ↔ ((b1 % 2 = 0) ↔ (b2 % 2 = 0)) by omega, hb1p, hb2p]

private lemma signPrim0Ring_eq_chi4Ring_neg_one {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    {ϖ : QuadRing 0} (hϖn : ϖ.norm = p) (hϖp : isPrimary0 ϖ) :
    chi4Ring hp hp4 ϖ hϖn (-1) = signPrim0Ring ϖ := by
  rw [chi4Ring_neg_one hp hp4 ϖ hϖn hϖp, signPrim0Ring, Int.cast_neg, Int.cast_one]
  by_cases h0 : (ϖ.im / 2) % 2 = 0
  · rw [if_pos h0]
    have he : Even (ϖ.im / 2).natAbs := Nat.even_iff.mpr (by rcases Int.natAbs_eq (ϖ.im / 2) with h | h <;> omega)
    exact he.neg_one_pow
  · rw [if_neg h0]
    have ho : Odd (ϖ.im / 2).natAbs := Nat.odd_iff.mpr (by rcases Int.natAbs_eq (ϖ.im / 2) with h | h <;> omega)
    exact ho.neg_one_pow

/-- Prime-2 quartic factor `⟨0, -1⟩ ^ ((z.im / 2 % 4).toNat)` on primary `z : QuadRing 0`. -/
private def twoPrim0Ring (z : QuadRing 0) : QuadRing 0 :=
  (⟨0, -1⟩ : QuadRing 0) ^ ((z.im / 2 % 4).toNat)

private lemma twoPrim0Ring_mul {z w : QuadRing 0} (hz : isPrimary0 z) (hw : isPrimary0 w) :
    twoPrim0Ring (z * w) = twoPrim0Ring z * twoPrim0Ring w := by
  rcases hz with ⟨hz1, hz2, hz4⟩; rcases hw with ⟨hw1, hw2, hw4⟩
  obtain ⟨b1, hb1⟩ : ∃ b1, z.im = 2 * b1 := ⟨z.im / 2, by omega⟩
  obtain ⟨b2, hb2⟩ : ∃ b2, w.im = 2 * b2 := ⟨w.im / 2, by omega⟩
  have h1 : z.im / 2 = b1 := by omega
  have h2 : w.im / 2 = b2 := by omega
  have hdiv : (z * w).im / 2 = z.re * b2 + w.re * b1 := by
    have hmul : (z * w).im = 2 * (z.re * b2 + w.re * b1) := by
      simp only [QuadRing.mul_im, hb1, hb2]; ring
    omega
  have hmod4 : ((z * w).im / 2) % 4 = (b1 + b2) % 4 := by
    rw [hdiv]
    obtain ⟨k1, hk1⟩ : ∃ k1, z.re = 4 * k1 + 1 - 2 * b1 := ⟨(z.re + z.im - 1) / 4, by omega⟩
    obtain ⟨k2, hk2⟩ : ∃ k2, w.re = 4 * k2 + 1 - 2 * b2 := ⟨(w.re + w.im - 1) / 4, by omega⟩
    rw [hk1, hk2]
    have : (4 * k1 + 1 - 2 * b1) * b2 + (4 * k2 + 1 - 2 * b2) * b1 =
        (b1 + b2) + 4 * (k1 * b2 + k2 * b1 - b1 * b2) := by ring
    rw [this]; omega
  simp only [twoPrim0Ring, ← pow_add, hmod4, h1, h2]
  have h4 : (⟨0, -1⟩ : QuadRing 0) ^ 4 = 1 := by decide
  have hsum : (b1 % 4).toNat + (b2 % 4).toNat =
      4 * (((b1 % 4).toNat + (b2 % 4).toNat) / 4) + ((b1 + b2) % 4).toNat := by
    have ha := Int.emod_nonneg b1 (by norm_num : (4 : ℤ) ≠ 0)
    have hb := Int.emod_nonneg b2 (by norm_num : (4 : ℤ) ≠ 0)
    have ha' := Int.emod_lt_of_pos b1 (by norm_num : (0 : ℤ) < 4)
    have hb' := Int.emod_lt_of_pos b2 (by norm_num : (0 : ℤ) < 4)
    have hadd : (b1 + b2) % 4 = (b1 % 4 + b2 % 4) % 4 := Int.add_emod _ _ _
    omega
  rw [hsum, pow_add, pow_mul, h4, one_pow, one_mul]

/-- Odd-prime quartic factor `chi4Ring ϖ q` as a function of primary `z : QuadRing 0`. -/
private noncomputable def oddPrimeFactor0Ring (q : ℕ) (z : QuadRing 0) : QuadRing 0 :=
  if hq : q.Prime then
    if hq4 : q % 4 = 3 then signPrim0Ring z * quarticMod0Ring q hq hq4 z
    else if hq1 : q % 4 = 1 then quarticSplit0Ring q hq hq1 z
    else 1
  else 1

private lemma oddPrimeFactor0Ring_mem_units {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    {z : QuadRing 0} (hcop : Nat.Coprime z.norm q) :
    oddPrimeFactor0Ring q z ∈ unitFinset 0 := by
  simp only [oddPrimeFactor0Ring, dif_pos hq]
  by_cases hq4 : q % 4 = 3
  · rw [dif_pos hq4]
    have h1 : (signPrim0Ring z).norm = 1 := by
      simp only [signPrim0Ring]; split_ifs <;> decide
    have h2 : (quarticMod0Ring q hq hq4 z).norm = 1 :=
      (mem_unitFinset_iff (hβ := Or.inl rfl) _).mp (quarticMod0Ring_spec hq hq4 hcop).1
    rw [mem_unitFinset_iff (hβ := Or.inl rfl), norm_mul (hβ := Or.inl rfl), h1, h2, one_mul]
  · rw [dif_neg hq4]
    have hq1 : q % 4 = 1 := by have := hq.eq_two_or_odd.resolve_left hq2; omega
    rw [dif_pos hq1]
    exact quarticSplit0Ring_mem_units hq hq1 hcop

private lemma oddPrimeFactor0Ring_mul {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    {z w : QuadRing 0} (hzp : isPrimary0 z) (hwp : isPrimary0 w)
    (hz : Nat.Coprime z.norm q) (hw : Nat.Coprime w.norm q) :
    oddPrimeFactor0Ring q (z * w) = oddPrimeFactor0Ring q z * oddPrimeFactor0Ring q w := by
  by_cases hq4 : q % 4 = 3
  · simp only [oddPrimeFactor0Ring, dif_pos hq, dif_pos hq4]
    rw [signPrim0Ring_mul hzp hwp, quarticMod0Ring_mul hq hq4 hz hw]; ring
  · have hq1 : q % 4 = 1 := by have := hq.eq_two_or_odd.resolve_left hq2; omega
    simp only [oddPrimeFactor0Ring, dif_pos hq, dif_neg hq4, dif_pos hq1]
    exact quarticSplit0Ring_mul hq hq1 z w

private lemma oddPrimeFactor0Ring_intCast {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    {d : ℤ} (hcop : Nat.Coprime d.natAbs q) :
    oddPrimeFactor0Ring q (d : QuadRing 0) = 1 := by
  by_cases hq4 : q % 4 = 3
  · simp only [oddPrimeFactor0Ring, dif_pos hq, dif_pos hq4, quarticMod0Ring_intCast hq hq4 hcop]
    simp [signPrim0Ring, QuadRing.intCast_im]
  · have hq1 : q % 4 = 1 := by have := hq.eq_two_or_odd.resolve_left hq2; omega
    simp only [oddPrimeFactor0Ring, dif_pos hq, dif_neg hq4, dif_pos hq1]
    exact quarticSplit0Ring_intCast hq hq1 hcop

private lemma oddPrimeFactor0Ring_conj {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    {z : QuadRing 0} (hzp : isPrimary0 z) (hcop : Nat.Coprime z.norm q) :
    oddPrimeFactor0Ring q z.conj = (oddPrimeFactor0Ring q z).conj := by
  by_cases hq4 : q % 4 = 3
  · simp only [oddPrimeFactor0Ring, dif_pos hq, dif_pos hq4, QuadRing.conj_mul,
      quarticMod0Ring_conj hq hq4 hcop]
    congr 1
    have hneg : (-z.im) / 2 = -(z.im / 2) := by have := hzp.2.1; omega
    simp only [signPrim0Ring, QuadRing.conj, hneg]
    by_cases h0 : (z.im / 2) % 2 = 0
    · rw [if_pos (by omega), if_pos h0]; decide
    · rw [if_neg (by omega), if_neg h0]; decide
  · have hq1 : q % 4 = 1 := by have := hq.eq_two_or_odd.resolve_left hq2; omega
    simp only [oddPrimeFactor0Ring, dif_pos hq, dif_neg hq4, dif_pos hq1]
    exact quarticSplit0Ring_conj hq hq1 z

private lemma oddPrimeFactor0Ring_periodic {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (z : QuadRing 0) (k₁ k₂ : ℤ) :
    oddPrimeFactor0Ring q ⟨z.re + (4 * q : ℤ) * k₁, z.im + (4 * q : ℤ) * k₂⟩ =
      oddPrimeFactor0Ring q z := by
  by_cases hq4 : q % 4 = 3
  · simp only [oddPrimeFactor0Ring, dif_pos hq, dif_pos hq4]
    congr 1
    · simp only [signPrim0Ring]
      have hs : z.im + (4 * q : ℤ) * k₂ = z.im + 4 * ((q : ℤ) * k₂) := by ring
      rw [hs, show (z.im + 4 * ((q : ℤ) * k₂)) / 2 % 2 = z.im / 2 % 2 by omega]
    · have hEq : (⟨z.re + (4 * q : ℤ) * k₁, z.im + (4 * q : ℤ) * k₂⟩ : QuadRing 0) =
          ⟨z.re + (q : ℤ) * (4 * k₁), z.im + (q : ℤ) * (4 * k₂)⟩ := by apply QuadRing.ext <;> simp <;> ring
      rw [hEq, quarticMod0Ring_periodic]
  · have hq1 : q % 4 = 1 := by have := hq.eq_two_or_odd.resolve_left hq2; omega
    simp only [oddPrimeFactor0Ring, dif_pos hq, dif_neg hq4, dif_pos hq1]
    have hEq : (⟨z.re + (4 * q : ℤ) * k₁, z.im + (4 * q : ℤ) * k₂⟩ : QuadRing 0) =
        ⟨z.re + (q : ℤ) * (4 * k₁), z.im + (q : ℤ) * (4 * k₂)⟩ := by apply QuadRing.ext <;> simp <;> ring
    rw [hEq, quarticSplit0Ring_periodic]

private lemma oddPrimeFactor0Ring_eq_chi4Ring {p q : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    (ϖ : QuadRing 0) (hϖn : ϖ.norm = p) (hϖp : isPrimary0 ϖ)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqp : q ≠ p) :
    oddPrimeFactor0Ring q ϖ = chi4Ring (Fact.out : p.Prime) hp4 ϖ hϖn (q : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hcop : Nat.Coprime ϖ.norm q := by
    rw [hϖn]; exact (Nat.coprime_primes hp hq).mpr hqp.symm
  have hqne : (q : ZMod p) ≠ 0 := by
    intro h0; exact hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp ((ZMod.natCast_eq_zero_iff q p).mp h0)).symm
  simp only [oddPrimeFactor0Ring, dif_pos hq]
  by_cases hq4 : q % 4 = 3
  · rw [dif_pos hq4]
    have hlhs_m : signPrim0Ring ϖ * quarticMod0Ring q hq hq4 ϖ ∈ unitFinset 0 := by
      have h1 : (signPrim0Ring ϖ).norm = 1 := by simp only [signPrim0Ring]; split_ifs <;> decide
      have h2 : (quarticMod0Ring q hq hq4 ϖ).norm = 1 :=
        (mem_unitFinset_iff (hβ := Or.inl rfl) _).mp (quarticMod0Ring_spec hq hq4 hcop).1
      rw [mem_unitFinset_iff (hβ := Or.inl rfl), norm_mul (hβ := Or.inl rfl), h1, h2, one_mul]
    refine ofQuadRing0_unit0_inj hq hq4 hlhs_m (chi4Ring_mem_units hp hp4 ϖ hϖn hqne) ?_
    rw [map_mul, (quarticMod0Ring_spec hq hq4 hcop).2, ← signPrim0Ring_eq_chi4Ring_neg_one hp hp4 hϖn hϖp,
      chi4Ring_prime_mod3 hp4 ϖ hϖn hϖp hq hq4 hqp]
  · rw [dif_neg hq4]
    have hq1 : q % 4 = 1 := by have := hq.eq_two_or_odd.resolve_left hq2; omega
    rw [dif_pos hq1]
    set lam := (exists_primary0_of_prime hq hq1).choose
    set hlam := (exists_primary0_of_prime hq hq1).choose_spec.1
    refine modPi_unit0_inj hq hq1 lam hlam (quarticSplit0Ring_mem_units hq hq1 hcop)
      (chi4Ring_mem_units hp hp4 ϖ hϖn hqne) ?_
    rw [chi4Ring_prime_mod1 hp4 ϖ hϖn hϖp hq hq1 hqp lam hlam]
    have h1 := modPi_chi4Ring hq hq1 lam hlam (modPi (Or.inl rfl) hq lam hlam ϖ)
    have h2 := modPi_chi4Ring hq hq1 lam hlam (modPi (Or.inl rfl) hq lam hlam ϖ.conj)
    have hne2 : modPi (Or.inl rfl) hq lam hlam ϖ.conj ≠ 0 :=
      modPi_ne_zero_of_coprime (hβ := Or.inl rfl) hq lam hlam (by rwa [QuadRing.norm_conj])
    have hu2 : (chi4Ring hq hq1 lam hlam (modPi (Or.inl rfl) hq lam hlam ϖ.conj)).norm = 1 :=
      (mem_unitFinset_iff (hβ := Or.inl rfl) _).mp (chi4Ring_mem_units hq hq1 lam hlam hne2)
    have hinv2 : modPi (Or.inl rfl) hq lam hlam
        (chi4Ring hq hq1 lam hlam (modPi (Or.inl rfl) hq lam hlam ϖ.conj)).conj =
        ((modPi (Or.inl rfl) hq lam hlam ϖ.conj) ^ ((q - 1) / 4))⁻¹ := by
      have : Fact q.Prime := ⟨hq⟩
      have hmul1 : modPi (Or.inl rfl) hq lam hlam
          (chi4Ring hq hq1 lam hlam (modPi (Or.inl rfl) hq lam hlam ϖ.conj)) *
          modPi (Or.inl rfl) hq lam hlam
            (chi4Ring hq hq1 lam hlam (modPi (Or.inl rfl) hq lam hlam ϖ.conj)).conj = 1 := by
        rw [← map_mul, QuadRing.mul_conj, ← norm_cast_int (hβ := Or.inl rfl), hu2]; simp
      rw [h2] at hmul1
      exact (eq_inv_of_mul_eq_one_right hmul1)
    change modPi (Or.inl rfl) hq lam hlam
        (chi4Ring hq hq1 lam hlam (modPi (Or.inl rfl) hq lam hlam ϖ) *
          (chi4Ring hq hq1 lam hlam (modPi (Or.inl rfl) hq lam hlam ϖ.conj)).conj) = _
    rw [map_mul, h1, hinv2]

/-- **Hecke multiplicative character for `E_A : y² = x³ + A x` (`A ≠ 0`) on `QuadRing 0` (`M = 8 |A|`).** -/
private noncomputable def multCharA_ringFactor (A : ℤ) (hA : A ≠ 0) (z : QuadRing 0) : QuadRing 0 :=
  let h := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hA) 2 (by norm_num)
  let e2 := h.choose
  let Aodd := h.choose_spec.choose
  (if 0 < A then signPrim0Ring z else 1) *
    (twoPrim0Ring z) ^ e2 *
    (Aodd.primeFactorsList.map (fun q => oddPrimeFactor0Ring q z)).prod

private lemma multCharA_ringFactor_mem_units (A : ℤ) (hA : A ≠ 0)
    {z : QuadRing 0} (hcop : Nat.Coprime z.norm (8 * A.natAbs)) :
    multCharA_ringFactor A hA z ∈ unitFinset 0 := by
  dsimp only [multCharA_ringFactor]
  set h := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hA) 2 (by norm_num)
  set e2 := h.choose
  set Aodd := h.choose_spec.choose
  have hAodd_dvd : Aodd ∣ A.natAbs := ⟨2 ^ e2, by rw [mul_comm]; exact h.choose_spec.choose_spec.2⟩
  have hAodd_odd : ¬ (2 ∣ Aodd) := h.choose_spec.choose_spec.1
  have h1 : (if 0 < A then signPrim0Ring z else 1).norm = 1 := by
    by_cases hA0 : 0 < A
    · rw [if_pos hA0]; simp only [signPrim0Ring]; split_ifs <;> decide
    · rw [if_neg hA0]; decide
  have h2 : ((twoPrim0Ring z) ^ e2).norm = 1 := by
    have ht : (twoPrim0Ring z).norm = 1 := by
      simp only [twoPrim0Ring]
      have hlt : (z.im / 2 % 4).toNat < 4 := by
        have := Int.emod_nonneg (z.im / 2) (by norm_num : (4 : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos (z.im / 2) (by norm_num : (0 : ℤ) < 4); omega
      set m := (z.im / 2 % 4).toNat; interval_cases m <;> decide
    induction e2 with
    | zero => simp [QuadRing.norm_one]
    | succ k ih => rw [pow_succ, norm_mul (hβ := Or.inl rfl), ih, ht, one_mul]
  have h3 : ((Aodd.primeFactorsList.map (fun q => oddPrimeFactor0Ring q z)).prod).norm = 1 := by
    refine list_prod_map_norm_one (hβ := Or.inl rfl) Aodd.primeFactorsList _ fun q hq_mem => ?_
    have hq : q.Prime := Nat.prime_of_mem_primeFactorsList hq_mem
    have hq_dvd : q ∣ Aodd := Nat.dvd_of_mem_primeFactorsList hq_mem
    have hq2 : q ≠ 2 := fun h2 => hAodd_odd (h2 ▸ hq_dvd)
    have hcop_q : Nat.Coprime z.norm q :=
      hcop.coprime_dvd_right (dvd_trans hq_dvd (dvd_trans hAodd_dvd (dvd_mul_left _ _)))
    exact (mem_unitFinset_iff (hβ := Or.inl rfl) _).mp (oddPrimeFactor0Ring_mem_units hq hq2 hcop_q)
  rw [mem_unitFinset_iff (hβ := Or.inl rfl), norm_mul (hβ := Or.inl rfl), norm_mul (hβ := Or.inl rfl),
    h1, h2, h3, one_mul, one_mul]

private lemma multCharA_ringFactor_eq_chi4Ring (A : ℤ) (hA : A ≠ 0)
    {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) (ϖ : QuadRing 0) (hϖn : ϖ.norm = p)
    (hϖp : isPrimary0 ϖ) (hpA : ¬ ((p : ℤ) ∣ A)) :
    multCharA_ringFactor A hA ϖ = chi4Ring (Fact.out : p.Prime) hp4 ϖ hϖn (-A : ZMod p) := by
  have hp : p.Prime := Fact.out
  dsimp only [multCharA_ringFactor]
  set h := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hA) 2 (by norm_num)
  set e2 := h.choose
  set Aodd := h.choose_spec.choose
  have hfac : A.natAbs = 2 ^ e2 * Aodd := h.choose_spec.choose_spec.2
  have hAodd_odd : ¬ (2 ∣ Aodd) := h.choose_spec.choose_spec.1
  have hAodd_ne : Aodd ≠ 0 := fun h0 => (Int.natAbs_ne_zero.mpr hA) (by rw [hfac, h0, mul_zero])
  have hsign : (if 0 < A then signPrim0Ring ϖ else 1) =
      chi4Ring hp hp4 ϖ hϖn (if 0 < A then (-1 : ZMod p) else 1) := by
    split_ifs
    · exact (signPrim0Ring_eq_chi4Ring_neg_one hp hp4 hϖn hϖp).symm
    · exact (chi4Ring_one hp hp4 ϖ hϖn).symm
  have htwo : (twoPrim0Ring ϖ) ^ e2 = chi4Ring hp hp4 ϖ hϖn ((2 : ZMod p) ^ e2) := by
    have hpow : ∀ n : ℕ, (chi4Ring hp hp4 ϖ hϖn 2) ^ n = chi4Ring hp hp4 ϖ hϖn ((2 : ZMod p) ^ n) := fun n => by
      induction n with
      | zero => simp [chi4Ring_one]
      | succ k ih => rw [pow_succ, pow_succ, ih, ← chi4Ring_mul]
    rw [← hpow e2, chi4Ring_two hp4 ϖ hϖn hϖp]; rfl
  have hprod : (Aodd.primeFactorsList.map (fun q => oddPrimeFactor0Ring q ϖ)).prod =
      chi4Ring hp hp4 ϖ hϖn (Aodd : ZMod p) := by
    have hlist : ∀ L : List ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q ≠ p) →
        (L.map (fun q => oddPrimeFactor0Ring q ϖ)).prod = chi4Ring hp hp4 ϖ hϖn (L.prod : ZMod p) := by
      intro L
      induction L with
      | nil => intro _; simp [chi4Ring_one]
      | cons q qs ih =>
        intro hL
        obtain ⟨hq, hq2, hqp⟩ := hL q (by simp)
        simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
        rw [oddPrimeFactor0Ring_eq_chi4Ring hp4 ϖ hϖn hϖp hq hq2 hqp,
          ih (fun r hr => hL r (by simp [hr])), ← chi4Ring_mul]
    have hL_ok : ∀ q ∈ Aodd.primeFactorsList, q.Prime ∧ q ≠ 2 ∧ q ≠ p := by
      intro q hqm
      have hq : q.Prime := Nat.prime_of_mem_primeFactorsList hqm
      have hq_dvd : q ∣ Aodd := Nat.dvd_of_mem_primeFactorsList hqm
      refine ⟨hq, fun h2 => hAodd_odd (h2 ▸ hq_dvd), fun hqp => hpA ?_⟩
      have hp_dvd : p ∣ A.natAbs := dvd_trans (hqp ▸ hq_dvd) ⟨2 ^ e2, by rw [mul_comm]; exact hfac⟩
      exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hp_dvd)
    rw [hlist Aodd.primeFactorsList hL_ok, Nat.prod_primeFactorsList hAodd_ne]
  rw [hsign, htwo, hprod, ← chi4Ring_mul, ← chi4Ring_mul]
  congr 1
  have hnegA : (-A : ℤ) = (if 0 < A then (-1 : ℤ) else 1) * (A.natAbs : ℤ) := by
    by_cases hpos : 0 < A
    · rw [if_pos hpos, Int.natAbs_of_nonneg hpos.le]; ring
    · rw [if_neg hpos, one_mul, Int.ofNat_natAbs_of_nonpos (by omega)]
  have := congrArg (Int.cast : ℤ → ZMod p) hnegA
  rw [hfac] at this
  push_cast at this
  split_ifs at this ⊢ <;> simpa [mul_assoc] using this.symm

private noncomputable def multCharA (A : ℤ) (hA : A ≠ 0) : MultCharData 0 where
  hβ := Or.inl rfl
  M := 8 * A.natAbs
  hM := by have := Int.natAbs_pos.mpr hA; omega
  ψ z :=
    if Nat.Coprime z.norm (8 * A.natAbs) then
      (toComplex (hβ := Or.inl rfl) (unit0 z))⁻¹ *
        (toComplex (hβ := Or.inl rfl) (multCharA_ringFactor A hA (prim0 z)))⁻¹
    else 0
  periodic z k₁ k₂ := by
    set M := 8 * A.natAbs
    set z' : QuadRing 0 := ⟨z.re + (M : ℤ) * k₁, z.im + (M : ℤ) * k₂⟩
    have hcop_iff : Nat.Coprime z'.norm M ↔ Nat.Coprime z.norm M := by
      have hdiff : (z'.norm : ℤ) = (z.norm : ℤ) + (M : ℤ) *
          (2 * z.re * k₁ + (M : ℤ) * k₁ ^ 2 + 2 * z.im * k₂ + (M : ℤ) * k₂ ^ 2) := by
        rw [norm_cast_int (hβ := Or.inl rfl), norm_cast_int (hβ := Or.inl rfl)]
        simp only [normZ, qForm, z']; ring
      have hmod : z'.norm % M = z.norm % M := by
        have : (z'.norm : ℤ) % (M : ℤ) = (z.norm : ℤ) % (M : ℤ) := by
          rw [hdiff, Int.add_mul_emod_self_left]
        omega
      rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm z'.norm, Nat.gcd_comm z.norm,
        Nat.gcd_rec M z'.norm, Nat.gcd_rec M z.norm, hmod]
    by_cases hcop : Nat.Coprime z.norm M
    · rw [if_pos (hcop_iff.mpr hcop), if_pos hcop]
      have hu : unit0 z' = unit0 z := by
        have hEq : z' = ⟨z.re + 4 * (2 * (A.natAbs : ℤ) * k₁), z.im + 4 * (2 * (A.natAbs : ℤ) * k₂)⟩ := by
          apply QuadRing.ext <;> simp [z', M] <;> ring
        rw [hEq, unit0_periodic]
      rw [hu]
      have hshift : ∃ t₁ t₂ : ℤ, prim0 z' = ⟨(prim0 z).re + (M : ℤ) * t₁,
          (prim0 z).im + (M : ℤ) * t₂⟩ := by
        have hsub : prim0 z' - prim0 z = (unit0 z).conj * (z' - z) := by
          simp only [prim0, hu]; ring
        have hdz : z' - z = ((M : ℤ) : QuadRing 0) * ⟨k₁, k₂⟩ := by
          apply QuadRing.ext <;> simp [z', QuadRing.mul_re, QuadRing.mul_im]
        set d := (unit0 z).conj * ⟨k₁, k₂⟩
        refine ⟨d.re, d.im, ?_⟩
        have h1 : prim0 z' = prim0 z + ((M : ℤ) : QuadRing 0) * d := by
          dsimp only [d]; linear_combination hsub + (unit0 z).conj * hdz
        rw [h1]; apply QuadRing.ext <;> simp [QuadRing.mul_re, QuadRing.mul_im]
      obtain ⟨t₁, t₂, hp_eq⟩ := hshift
      have hrf : multCharA_ringFactor A hA (prim0 z') = multCharA_ringFactor A hA (prim0 z) := by
        rw [hp_eq]
        dsimp only [multCharA_ringFactor]
        set h := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hA) 2 (by norm_num)
        set e2 := h.choose
        set Aodd := h.choose_spec.choose
        have hAodd_dvd : Aodd ∣ A.natAbs := ⟨2 ^ e2, by rw [mul_comm]; exact h.choose_spec.choose_spec.2⟩
        have hAodd_odd : ¬ (2 ∣ Aodd) := h.choose_spec.choose_spec.1
        have hshift_im : (prim0 z).im + (M : ℤ) * t₂ =
            (prim0 z).im + 8 * ((A.natAbs : ℤ) * t₂) := by simp only [M]; push_cast; ring
        have h1 : (if 0 < A then signPrim0Ring ⟨(prim0 z).re + (M : ℤ) * t₁,
              (prim0 z).im + (M : ℤ) * t₂⟩ else 1) =
            (if 0 < A then signPrim0Ring (prim0 z) else 1) := by
          split_ifs
          · simp only [signPrim0Ring, hshift_im]
            rw [show ((prim0 z).im + 8 * ((A.natAbs : ℤ) * t₂)) / 2 % 2 = (prim0 z).im / 2 % 2 by omega]
          · rfl
        have h2 : twoPrim0Ring ⟨(prim0 z).re + (M : ℤ) * t₁,
              (prim0 z).im + (M : ℤ) * t₂⟩ = twoPrim0Ring (prim0 z) := by
          simp only [twoPrim0Ring, hshift_im]
          rw [show ((prim0 z).im + 8 * ((A.natAbs : ℤ) * t₂)) / 2 % 4 = (prim0 z).im / 2 % 4 by omega]
        have h3 : (Aodd.primeFactorsList.map (fun q => oddPrimeFactor0Ring q
              ⟨(prim0 z).re + (M : ℤ) * t₁, (prim0 z).im + (M : ℤ) * t₂⟩)) =
            Aodd.primeFactorsList.map (fun q => oddPrimeFactor0Ring q (prim0 z)) := by
          refine List.map_congr_left fun q hqm => ?_
          have hq : q.Prime := Nat.prime_of_mem_primeFactorsList hqm
          have hq_dvd : q ∣ Aodd := Nat.dvd_of_mem_primeFactorsList hqm
          have hq2 : q ≠ 2 := fun h2 => hAodd_odd (h2 ▸ hq_dvd)
          obtain ⟨c, hc⟩ : q ∣ A.natAbs := dvd_trans hq_dvd hAodd_dvd
          have hEq : (⟨(prim0 z).re + (M : ℤ) * t₁, (prim0 z).im + (M : ℤ) * t₂⟩ : QuadRing 0) =
              ⟨(prim0 z).re + (4 * q : ℤ) * (2 * (c : ℤ) * t₁),
               (prim0 z).im + (4 * q : ℤ) * (2 * (c : ℤ) * t₂)⟩ := by
            apply QuadRing.ext <;> simp [M, hc] <;> ring
          rw [hEq, oddPrimeFactor0Ring_periodic hq hq2]
        rw [h1, h2, h3]
      rw [hrf]
    · rw [if_neg (mt hcop_iff.mp hcop), if_neg hcop]
  map_one := by
    have hcop : Nat.Coprime (1 : QuadRing 0).norm (8 * A.natAbs) := by simp [QuadRing.norm_one]
    rw [if_pos hcop, unit0_of_isPrimary0 isPrimary0_one, prim0_of_isPrimary0 isPrimary0_one, map_one, inv_one, one_mul]
    have hrf : multCharA_ringFactor A hA 1 = 1 := by
      dsimp only [multCharA_ringFactor]
      set h := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hA) 2 (by norm_num)
      set e2 := h.choose
      set Aodd := h.choose_spec.choose
      have hAodd_odd : ¬ (2 ∣ Aodd) := h.choose_spec.choose_spec.1
      have h1 : (if 0 < A then signPrim0Ring 1 else 1) = 1 := by
        split_ifs <;> simp [signPrim0Ring]
      have h2 : (twoPrim0Ring 1) ^ e2 = 1 := by simp [twoPrim0Ring]
      have h3 : (Aodd.primeFactorsList.map (fun q => oddPrimeFactor0Ring q 1)).prod = 1 := by
        refine List.prod_eq_one fun x hx => ?_
        obtain ⟨q, hqm, rfl⟩ := List.mem_map.mp hx
        have hq := Nat.prime_of_mem_primeFactorsList hqm
        have hq2 : q ≠ 2 := fun h2 => hAodd_odd (h2 ▸ Nat.dvd_of_mem_primeFactorsList hqm)
        simpa using oddPrimeFactor0Ring_intCast hq hq2 (by simp : Nat.Coprime (1 : ℤ).natAbs q)
      rw [h1, h2, h3, one_mul, one_mul]
    rw [hrf, map_one, inv_one]
  map_mul z w := by
    by_cases hcop : Nat.Coprime (z * w).norm (8 * A.natAbs)
    · rw [norm_mul (hβ := Or.inl rfl)] at hcop
      obtain ⟨hz, hw⟩ := Nat.coprime_mul_iff_left.mp hcop
      rw [if_pos (by rw [norm_mul (hβ := Or.inl rfl)]; exact hcop), if_pos hz, if_pos hw]
      have hz_odd : z.norm % 2 = 1 := by
        have := hz.coprime_dvd_right (⟨4 * A.natAbs, by ring⟩ : 2 ∣ 8 * A.natAbs)
        exact Nat.odd_iff.mp (Nat.coprime_two_right.mp this)
      have hw_odd : w.norm % 2 = 1 := by
        have := hw.coprime_dvd_right (⟨4 * A.natAbs, by ring⟩ : 2 ∣ 8 * A.natAbs)
        exact Nat.odd_iff.mp (Nat.coprime_two_right.mp this)
      rw [unit0_mul hz_odd hw_odd, prim0_mul hz_odd hw_odd, RingHom.map_mul, mul_inv]
      have hrf_mul : multCharA_ringFactor A hA (prim0 z * prim0 w) =
          multCharA_ringFactor A hA (prim0 z) * multCharA_ringFactor A hA (prim0 w) := by
        dsimp only [multCharA_ringFactor]
        set h := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hA) 2 (by norm_num)
        set e2 := h.choose
        set Aodd := h.choose_spec.choose
        have hAodd_dvd : Aodd ∣ A.natAbs := ⟨2 ^ e2, by rw [mul_comm]; exact h.choose_spec.choose_spec.2⟩
        have hAodd_odd : ¬ (2 ∣ Aodd) := h.choose_spec.choose_spec.1
        have hzp := isPrimary0_prim0 hz_odd
        have hwp := isPrimary0_prim0 hw_odd
        have h1 : (if 0 < A then signPrim0Ring (prim0 z * prim0 w) else 1) =
            (if 0 < A then signPrim0Ring (prim0 z) else 1) * (if 0 < A then signPrim0Ring (prim0 w) else 1) := by
          split_ifs
          · exact signPrim0Ring_mul hzp hwp
          · simp
        have h2 : (twoPrim0Ring (prim0 z * prim0 w)) ^ e2 =
            (twoPrim0Ring (prim0 z)) ^ e2 * (twoPrim0Ring (prim0 w)) ^ e2 := by
          rw [twoPrim0Ring_mul hzp hwp, mul_pow]
        have hpzn : (prim0 z).norm = z.norm := by
          rw [prim0, norm_mul (hβ := Or.inl rfl), QuadRing.norm_conj, unit0_norm, one_mul]
        have hpwn : (prim0 w).norm = w.norm := by
          rw [prim0, norm_mul (hβ := Or.inl rfl), QuadRing.norm_conj, unit0_norm, one_mul]
        have h3 : (Aodd.primeFactorsList.map (fun q => oddPrimeFactor0Ring q (prim0 z * prim0 w))).prod =
            (Aodd.primeFactorsList.map (fun q => oddPrimeFactor0Ring q (prim0 z))).prod *
            (Aodd.primeFactorsList.map (fun q => oddPrimeFactor0Ring q (prim0 w))).prod := by
          refine list_prod_map_mul Aodd.primeFactorsList _ _ _ fun q hqm => ?_
          have hq := Nat.prime_of_mem_primeFactorsList hqm
          have hq_dvd := Nat.dvd_of_mem_primeFactorsList hqm
          have hq2 : q ≠ 2 := fun h2 => hAodd_odd (h2 ▸ hq_dvd)
          have hqd : q ∣ 8 * A.natAbs := dvd_trans hq_dvd (dvd_trans hAodd_dvd (dvd_mul_left _ _))
          exact oddPrimeFactor0Ring_mul hq hq2 hzp hwp (hpzn ▸ hz.coprime_dvd_right hqd)
            (hpwn ▸ hw.coprime_dvd_right hqd)
        rw [h1, h2, h3]; ring
      rw [hrf_mul, RingHom.map_mul, mul_inv]; ring
    · rw [if_neg hcop]
      rw [norm_mul (hβ := Or.inl rfl), Nat.coprime_mul_iff_left, not_and_or] at hcop
      rcases hcop with hz | hw
      · rw [if_neg hz, zero_mul]
      · rw [if_neg hw, mul_zero]
  unit_compat u hu := by
    have hcop : Nat.Coprime u.norm (8 * A.natAbs) := by rw [hu]; exact Nat.coprime_one_left _
    rw [if_pos hcop, unit0_of_unit hu]
    have hp1 : prim0 u = 1 := by
      rw [prim0, unit0_of_unit hu, mul_comm, QuadRing.mul_conj, ← norm_cast_int (hβ := Or.inl rfl), hu]; simp
    have hrf : multCharA_ringFactor A hA 1 = 1 := by
      dsimp only [multCharA_ringFactor]
      set h := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hA) 2 (by norm_num)
      set Aodd := h.choose_spec.choose
      have hAodd_odd : ¬ (2 ∣ Aodd) := h.choose_spec.choose_spec.1
      have h1 : (if 0 < A then signPrim0Ring 1 else 1) = 1 := by split_ifs <;> simp [signPrim0Ring]
      have h2 : (twoPrim0Ring 1) ^ h.choose = 1 := by simp [twoPrim0Ring]
      have h3 : (Aodd.primeFactorsList.map (fun q => oddPrimeFactor0Ring q 1)).prod = 1 := by
        refine List.prod_eq_one fun x hx => ?_
        obtain ⟨q, hqm, rfl⟩ := List.mem_map.mp hx
        have hq := Nat.prime_of_mem_primeFactorsList hqm
        have hq2 : q ≠ 2 := fun h2 => hAodd_odd (h2 ▸ Nat.dvd_of_mem_primeFactorsList hqm)
        simpa using oddPrimeFactor0Ring_intCast hq hq2 (by simp : Nat.Coprime (1 : ℤ).natAbs q)
      rw [h1, h2, h3, one_mul, one_mul]
    rw [hp1, hrf, map_one, inv_one, mul_one]
    have hne : toComplex (hβ := Or.inl rfl) u ≠ 0 := by
      intro h0
      have h0u : u = 0 := toComplex_injective (Or.inl rfl) (by rw [h0, map_zero])
      rw [h0u, QuadRing.norm_zero] at hu; exact zero_ne_one hu
    exact inv_mul_cancel₀ hne
  central_int d hcop := by
    have hd_cop : Nat.Coprime d.natAbs (8 * A.natAbs) := by
      have h1 : Nat.Coprime d.natAbs (discBeta 0 * (8 * A.natAbs)) := by
        simpa only [Int.gcd, Int.natAbs_natCast, Nat.Coprime] using hcop
      exact h1.coprime_dvd_right (dvd_mul_left _ _)
    have hdn : Nat.Coprime ((d : QuadRing 0)).norm (8 * A.natAbs) := by
      rw [norm_intCast (hβ := Or.inl rfl), sq]; exact hd_cop.mul_left hd_cop
    have hd_odd : d % 2 = 1 := by
      have h2 := hd_cop.coprime_dvd_right (⟨4 * A.natAbs, by ring⟩ : 2 ∣ 8 * A.natAbs)
      have ho : Odd d.natAbs := Nat.coprime_two_right.mp h2
      rcases Int.natAbs_eq d with h | h <;> rcases ho with ⟨t, ht⟩ <;> omega
    rw [if_pos hdn, unit0_intCast hd_odd]
    have hprim_int : ∃ s : ℤ, prim0 (d : QuadRing 0) = (s : QuadRing 0) ∧ s.natAbs = d.natAbs := by
      rw [prim0, unit0_intCast hd_odd]
      split_ifs
      · exact ⟨d, by apply QuadRing.ext <;> simp [QuadRing.conj, QuadRing.intCast_re, QuadRing.intCast_im], rfl⟩
      · exact ⟨-d, by apply QuadRing.ext <;> simp [QuadRing.conj, QuadRing.intCast_re, QuadRing.intCast_im], Int.natAbs_neg d⟩
    obtain ⟨s, hs_eq, hs_abs⟩ := hprim_int
    have hrf : multCharA_ringFactor A hA (s : QuadRing 0) = 1 := by
      dsimp only [multCharA_ringFactor]
      set h := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hA) 2 (by norm_num)
      set Aodd := h.choose_spec.choose
      have hAodd_dvd : Aodd ∣ A.natAbs := ⟨2 ^ h.choose, by rw [mul_comm]; exact h.choose_spec.choose_spec.2⟩
      have hAodd_odd : ¬ (2 ∣ Aodd) := h.choose_spec.choose_spec.1
      have h1 : (if 0 < A then signPrim0Ring (s : QuadRing 0) else 1) = 1 := by
        split_ifs <;> simp [signPrim0Ring, QuadRing.intCast_im]
      have h2 : (twoPrim0Ring (s : QuadRing 0)) ^ h.choose = 1 := by
        simp [twoPrim0Ring, QuadRing.intCast_im]
      have h3 : (Aodd.primeFactorsList.map (fun q => oddPrimeFactor0Ring q (s : QuadRing 0))).prod = 1 := by
        refine List.prod_eq_one fun x hx => ?_
        obtain ⟨q, hqm, rfl⟩ := List.mem_map.mp hx
        have hq := Nat.prime_of_mem_primeFactorsList hqm
        have hq_dvd := Nat.dvd_of_mem_primeFactorsList hqm
        have hq2 : q ≠ 2 := fun h2 => hAodd_odd (h2 ▸ hq_dvd)
        have hq_cop : Nat.Coprime s.natAbs q := by
          rw [hs_abs]; exact hd_cop.coprime_dvd_right (dvd_trans hq_dvd (dvd_trans hAodd_dvd (dvd_mul_left _ _)))
        exact oddPrimeFactor0Ring_intCast hq hq2 hq_cop
      rw [h1, h2, h3, one_mul, one_mul]
    rw [hs_eq, hrf, map_one, inv_one, mul_one]
    simp only [chiBeta, chiNeg4, ite_true]
    by_cases h4 : d % 4 = 1
    · rw [if_pos h4, if_pos h4, map_one, inv_one]
    · have h4' : d % 4 = 3 := by omega
      rw [if_neg h4, if_neg h4, if_pos h4', map_neg, map_one, inv_neg, inv_one]
  vanish_not_coprime z hnc := if_neg hnc

private lemma multCharA_phi_inert (A : ℤ) (hA : A ≠ 0) {p : ℕ} (hp : p.Prime)
    (hp4 : p % 4 = 3) (hpM : ¬ (p ∣ 8 * A.natAbs)) :
    (multCharA A hA).phi (p : QuadRing 0) = -(p : ℂ) := by
  have hcop : Nat.Coprime p (8 * A.natAbs) := (hp.coprime_iff_not_dvd).mpr hpM
  have hcop_int : Int.gcd (p : ℤ) (discBeta 0 * (multCharA A hA).M : ℕ) = 1 := by
    have h4 : Nat.Coprime p 4 := (hp.coprime_iff_not_dvd).mpr (fun hd => by
      have h2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from hd)
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2; omega)
    have hprod : Nat.Coprime p (discBeta 0 * (multCharA A hA).M) := by
      simpa only [discBeta, multCharA] using h4.mul_right hcop
    simpa only [Int.gcd, Int.natAbs_natCast, Nat.Coprime] using hprod
  have hcast : (p : QuadRing 0) = ((p : ℤ) : QuadRing 0) := by simp
  rw [MultCharData.phi, hcast, (multCharA A hA).central_int (p : ℤ) hcop_int, map_intCast, Int.cast_natCast]
  simp only [chiBeta, chiNeg4, ite_true]
  rw [if_neg (by omega), if_pos (by omega)]
  ring

private lemma multCharA_phi_split (A : ℤ) (hA : A ≠ 0) {p : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 1) (ϖ : QuadRing 0) (hϖn : ϖ.norm = p) (hϖp : isPrimary0 ϖ)
    (hpM : ¬ (p ∣ 8 * A.natAbs)) :
    (multCharA A hA).phi ϖ + (multCharA A hA).phi ϖ.conj =
      (-(∑ x : ZMod p, ((chi2Int p (x ^ 3 + (A : ZMod p) * x) : ℤ) : ℂ))) ∧
    (multCharA A hA).phi ϖ * (multCharA A hA).phi ϖ.conj = (p : ℂ) := by
  have hp : p.Prime := Fact.out
  have hpA : ¬ ((p : ℤ) ∣ A) := fun hd => hpM (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)) 8)
  have hcop : Nat.Coprime ϖ.norm (8 * A.natAbs) := by rw [hϖn]; exact hp.coprime_iff_not_dvd.mpr hpM
  have hcop_c : Nat.Coprime ϖ.conj.norm (8 * A.natAbs) := by rwa [QuadRing.norm_conj]
  have hψϖ : (multCharA A hA).ψ ϖ = (chi4 hp hp4 ϖ hϖn (-A : ZMod p))⁻¹ := by
    simp only [multCharA, if_pos hcop, unit0_of_isPrimary0 hϖp, prim0_of_isPrimary0 hϖp, map_one, inv_one, one_mul]
    rw [multCharA_ringFactor_eq_chi4Ring A hA hp4 ϖ hϖn hϖp hpA]; rfl
  have hψϖc : (multCharA A hA).ψ ϖ.conj = chi4 hp hp4 ϖ hϖn (-A : ZMod p) := by
    simp only [multCharA, if_pos hcop_c, unit0_of_isPrimary0 (isPrimary0_conj hϖp),
      prim0_of_isPrimary0 (isPrimary0_conj hϖp), map_one, inv_one, one_mul]
    have hrf_conj : multCharA_ringFactor A hA ϖ.conj = (multCharA_ringFactor A hA ϖ).conj := by
      dsimp only [multCharA_ringFactor]
      set h := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hA) 2 (by norm_num)
      set e2 := h.choose
      set Aodd := h.choose_spec.choose
      have hAodd_dvd : Aodd ∣ A.natAbs := ⟨2 ^ e2, by rw [mul_comm]; exact h.choose_spec.choose_spec.2⟩
      have hAodd_odd : ¬ (2 ∣ Aodd) := h.choose_spec.choose_spec.1
      rw [QuadRing.conj_mul, QuadRing.conj_mul]
      congr 1
      · congr 1
        · split_ifs
          · have hneg : (-ϖ.im) / 2 = -(ϖ.im / 2) := by have := hϖp.2.1; omega
            simp only [signPrim0Ring, QuadRing.conj, hneg]
            by_cases h0 : (ϖ.im / 2) % 2 = 0
            · rw [if_pos (by omega), if_pos h0]; decide
            · rw [if_neg (by omega), if_neg h0]; decide
          · exact conj_one.symm
        · have htc : twoPrim0Ring ϖ.conj = (twoPrim0Ring ϖ).conj := by
            have hev := hϖp.2.1
            have hneg : (-ϖ.im) / 2 = -(ϖ.im / 2) := by omega
            simp only [twoPrim0Ring, QuadRing.conj, hneg]
            have hc4 : (ϖ.im / 2) % 4 = 0 ∨ (ϖ.im / 2) % 4 = 1 ∨ (ϖ.im / 2) % 4 = 2 ∨ (ϖ.im / 2) % 4 = 3 := by omega
            rcases hc4 with h | h | h | h
            · rw [show (-(ϖ.im / 2) % 4).toNat = 0 by omega, show (ϖ.im / 2 % 4).toNat = 0 by omega]; decide
            · rw [show (-(ϖ.im / 2) % 4).toNat = 3 by omega, show (ϖ.im / 2 % 4).toNat = 1 by omega]; decide
            · rw [show (-(ϖ.im / 2) % 4).toNat = 2 by omega, show (ϖ.im / 2 % 4).toNat = 2 by omega]; decide
            · rw [show (-(ϖ.im / 2) % 4).toNat = 1 by omega, show (ϖ.im / 2 % 4).toNat = 3 by omega]; decide
          rw [htc, ← quadRing_conj_pow]
      · refine list_prod_map_conj Aodd.primeFactorsList _ _ fun q hqm => ?_
        have hq := Nat.prime_of_mem_primeFactorsList hqm
        have hq_dvd := Nat.dvd_of_mem_primeFactorsList hqm
        have hq2 : q ≠ 2 := fun h2 => hAodd_odd (h2 ▸ hq_dvd)
        have hqd : q ∣ 8 * A.natAbs := dvd_trans hq_dvd (dvd_trans hAodd_dvd (dvd_mul_left _ _))
        exact oddPrimeFactor0Ring_conj hq hq2 hϖp (hcop.coprime_dvd_right hqd)
    rw [hrf_conj, multCharA_ringFactor_eq_chi4Ring A hA hp4 ϖ hϖn hϖp hpA]
    have hnegA_ne : (-A : ZMod p) ≠ 0 := neg_ne_zero.mpr (fun h => hpA ((ZMod.intCast_zmod_eq_zero_iff_dvd A p).mp h))
    have hu : (chi4Ring hp hp4 ϖ hϖn (-A : ZMod p)).norm = 1 :=
      (mem_unitFinset_iff (hβ := Or.inl rfl) _).mp (chi4Ring_mem_units hp hp4 ϖ hϖn hnegA_ne)
    have hmul1 : toComplex (hβ := Or.inl rfl) (chi4Ring hp hp4 ϖ hϖn (-A : ZMod p)) *
        toComplex (hβ := Or.inl rfl) (chi4Ring hp hp4 ϖ hϖn (-A : ZMod p)).conj = 1 := by
      rw [← RingHom.map_mul, QuadRing.mul_conj, ← norm_cast_int (hβ := Or.inl rfl), hu]; simp
    exact (eq_inv_of_mul_eq_one_left hmul1).symm
  have hchi4_ne : chi4 hp hp4 ϖ hϖn (-A : ZMod p) ≠ 0 := by
    have hnegA_ne : (-A : ZMod p) ≠ 0 := neg_ne_zero.mpr (fun h => hpA ((ZMod.intCast_zmod_eq_zero_iff_dvd A p).mp h))
    have hu : (chi4Ring hp hp4 ϖ hϖn (-A : ZMod p)).norm = 1 :=
      (mem_unitFinset_iff (hβ := Or.inl rfl) _).mp (chi4Ring_mem_units hp hp4 ϖ hϖn hnegA_ne)
    intro h0
    have h1 : (chi4Ring hp hp4 ϖ hϖn (-A : ZMod p)) = 0 :=
      toComplex_injective (Or.inl rfl) (by rw [map_zero]; exact h0)
    rw [h1, QuadRing.norm_zero] at hu; exact zero_ne_one hu
  constructor
  · rw [MultCharData.phi, MultCharData.phi, hψϖ, hψϖc]
    exact (ap_curveA_split hp4 ϖ hϖn hϖp hpA).symm
  · rw [MultCharData.phi, MultCharData.phi, hψϖ, hψϖc]
    calc (chi4 hp hp4 ϖ hϖn (-A : ZMod p))⁻¹ * toComplex (hβ := Or.inl rfl) ϖ *
          (chi4 hp hp4 ϖ hϖn (-A : ZMod p) * toComplex (hβ := Or.inl rfl) ϖ.conj)
        = ((chi4 hp hp4 ϖ hϖn (-A : ZMod p))⁻¹ * chi4 hp hp4 ϖ hϖn (-A : ZMod p)) *
          (toComplex (hβ := Or.inl rfl) ϖ * toComplex (hβ := Or.inl rfl) ϖ.conj) := by ring
      _ = 1 * toComplex (hβ := Or.inl rfl) (ϖ * ϖ.conj) := by rw [inv_mul_cancel₀ hchi4_ne, RingHom.map_mul]
      _ = (p : ℂ) := by
          rw [one_mul, QuadRing.mul_conj, ← norm_cast_int (hβ := Or.inl rfl), hϖn, map_intCast, Int.cast_natCast]

/- --- Cubic Hecke Character `multCharB` on `QuadRing 1` --- -/

private lemma zmod2_quad_zero : ∀ r i : ZMod 2, r ^ 2 + r * i + i ^ 2 = 0 → r = 0 ∧ i = 0 := by
  decide

private lemma quadRingMod1_noZeroDiv {q : ℕ} (hq : q.Prime) (hq3 : q % 3 = 2)
    {z w : QuadRingMod 1 q} (h : z * w = 0) : z = 0 ∨ w = 0 := by
  have : Fact q.Prime := ⟨hq⟩
  by_cases hz : z = 0
  · exact Or.inl hz
  · right
    have hnorm_ne : z.re ^ 2 + z.re * z.im + z.im ^ 2 ≠ (0 : ZMod q) := by
      intro h0
      rcases eq_or_ne q 2 with rfl | hq2
      · obtain ⟨hr, hi⟩ := zmod2_quad_zero z.re z.im h0
        exact hz (QuadRingMod.ext hr hi)
      · have hqo : Odd q := hq.odd_of_ne_two hq2
        by_cases hi : z.im = 0
        · have hr : z.re = 0 := by rw [hi] at h0; simpa using h0
          exact hz (QuadRingMod.ext hr hi)
        · have hsq : ((2 * z.re + z.im) * z.im⁻¹) ^ 2 = (-3 : ZMod q) := by
            have h4 : (2 * z.re + z.im) ^ 2 + 3 * z.im ^ 2 = 0 := by
              linear_combination 4 * h0
            rw [mul_pow, inv_pow, eq_neg_of_add_eq_zero_left h4, show -(3 * z.im ^ 2) = (-3) * z.im ^ 2 by ring,
              mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hi), mul_one]
          have hleg : legendreSym q (-3 : ℤ) = 1 := by
            have hne3 : ((-3 : ℤ) : ZMod q) ≠ 0 := by
              intro h30
              have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (-3) q).mp h30
              have hq3' : q ∣ 3 := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)
              have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hq3'; omega
            rw [legendreSym.eq_one_iff q hne3]
            exact ⟨(2 * z.re + z.im) * z.im⁻¹, by rw [← sq, hsq]; push_cast; rfl⟩
          have hjac : jacobiSym (-3 : ℤ) q = -1 := by
            rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, jacobiSym.neg _ hqo]
            have h3odd : Odd (3 : ℕ) := by decide
            have hq_mod3 : jacobiSym (q : ℤ) 3 = -1 := by
              rw [jacobiSym.mod_left (q : ℤ) 3, show (q : ℤ) % (3 : ℕ) = ((q % 3 : ℕ) : ℤ) from (Int.natCast_emod q 3).symm, hq3,
                Nat.cast_ofNat, jacobiSym.at_two (by decide : Odd 3)]
              decide
            by_cases hq4 : q % 4 = 1
            · have hc4 : ZMod.χ₄ q = 1 := by rw [ZMod.χ₄_nat_mod_four, hq4]; decide
              rw [hc4, one_mul, jacobiSym.quadratic_reciprocity_one_mod_four' h3odd hq4, hq_mod3]
            · have hq4' : q % 4 = 3 := by rcases hqo with ⟨t, ht⟩; omega
              have hc4 : ZMod.χ₄ q = -1 := by rw [ZMod.χ₄_nat_mod_four, hq4']; decide
              rw [hc4, jacobiSym.quadratic_reciprocity_three_mod_four (by omega : 3 % 4 = 3) hq4', hq_mod3]
              ring
          rw [← jacobiSym.legendreSym.to_jacobiSym] at hjac
          omega
    have hmul : (⟨z.re ^ 2 + z.re * z.im + z.im ^ 2, 0⟩ : QuadRingMod 1 q) * w = 0 := by
      have hc : z.conj * z = ⟨z.re ^ 2 + z.re * z.im + z.im ^ 2, 0⟩ := by
        apply QuadRingMod.ext <;> simp [QuadRingMod.conj] <;> ring
      rw [← hc, mul_assoc, h, mul_zero]
    have hre : (z.re ^ 2 + z.re * z.im + z.im ^ 2) * w.re = 0 := by
      have := congrArg QuadRingMod.re hmul; simpa using this
    have him : (z.re ^ 2 + z.re * z.im + z.im ^ 2) * w.im = 0 := by
      have := congrArg QuadRingMod.im hmul; simpa using this
    exact QuadRingMod.ext ((mul_eq_zero.mp hre).resolve_left hnorm_ne)
      ((mul_eq_zero.mp him).resolve_left hnorm_ne)

private lemma ofQuadRing1_cubeUnit_inj {q : ℕ} (hq : q.Prime)
    {u₁ u₂ : QuadRing 1} (h1 : u₁ ∈ cubeUnitFinset) (h2 : u₂ ∈ cubeUnitFinset)
    (heq : QuadRingMod.ofQuadRing 1 q u₁ = QuadRingMod.ofQuadRing 1 q u₂) : u₁ = u₂ := by
  have : Fact q.Prime := ⟨hq⟩
  have h10 : (1 : ZMod q) ≠ 0 := one_ne_zero
  simp only [cubeUnitFinset, Finset.mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
  all_goals first
    | rfl
    | (exfalso; have hr := congrArg QuadRingMod.re heq; have hi := congrArg QuadRingMod.im heq
       simp only [QuadRingMod.ofQuadRing, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
         Int.cast_zero, Int.cast_one, Int.cast_neg] at hr hi
       first | exact h10 hr | exact h10 hr.symm | exact h10 hi | exact h10 hi.symm
             | exact h10 (neg_eq_zero.mp hr) | exact h10 (neg_eq_zero.mp hr.symm))

private lemma exists_cubeUnit_of_pow_cubic {q : ℕ} (hq : q.Prime) (hq3 : q % 3 = 2)
    {z : QuadRing 1} (hcop : Nat.Coprime z.norm q) :
    ∃ u ∈ cubeUnitFinset, QuadRingMod.ofQuadRing 1 q u =
      (QuadRingMod.ofQuadRing 1 q z) ^ ((q ^ 2 - 1) / 3) := by
  have : Fact q.Prime := ⟨hq⟩
  set x := QuadRingMod.ofQuadRing 1 q z
  set y := x ^ ((q ^ 2 - 1) / 3)
  have h3div : 3 * ((q ^ 2 - 1) / 3) = q ^ 2 - 1 := by
    have hq_sq : q ^ 2 = (q - 1) * (q + 1) + 1 := by
      have := hq.one_lt; zify [show 1 ≤ q by omega]; ring
    have h3 : 3 ∣ q + 1 := by omega
    have h3' : 3 ∣ q ^ 2 - 1 := by rw [hq_sq, Nat.add_sub_cancel]; exact dvd_mul_of_dvd_right h3 _
    exact Nat.mul_div_cancel' h3'
  have hy3 : y ^ 3 = 1 := by
    have hpow : y ^ 3 = x ^ ((q + 1) * (q - 1)) := by
      rw [← pow_mul, mul_comm, h3div]
      congr 1; have := hq.one_lt; zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring
    rw [hpow, pow_mul]
    have hq1 : x ^ (q + 1) = ⟨(z.norm : ZMod q), 0⟩ := by
      rw [pow_succ, QuadRingMod.pow_prime_mod2_eq_conj hq hq3, ← QuadRingMod.ofQuadRing_conj,
        ← map_mul, mul_comm z.conj z, QuadRing.mul_conj, ← norm_cast_int (hβ := Or.inr rfl)]
      apply QuadRingMod.ext <;> simp [QuadRingMod.ofQuadRing]
    have hcast_pow : ∀ (a : ZMod q) (n : ℕ), (⟨a, 0⟩ : QuadRingMod 1 q) ^ n = ⟨a ^ n, 0⟩ := fun a n => by
      induction n with
      | zero => apply QuadRingMod.ext <;> simp
      | succ n ih => rw [pow_succ, ih]; apply QuadRingMod.ext <;> simp [pow_succ]
    rw [hq1, hcast_pow]
    have hzn : (z.norm : ZMod q) ≠ 0 := by
      intro h0
      have hd := (ZMod.natCast_eq_zero_iff z.norm q).mp h0
      exact hq.not_dvd_one (hcop ▸ Nat.dvd_gcd hd dvd_rfl)
    rw [ZMod.pow_card_sub_one_eq_one hzn]; rfl
  set w1 : QuadRingMod 1 q := QuadRingMod.ofQuadRing 1 q omega1
  set w2 : QuadRingMod 1 q := QuadRingMod.ofQuadRing 1 q ⟨0, -1⟩
  have hsum : w1 + w2 = -1 := by apply QuadRingMod.ext <;> simp [w1, w2, QuadRingMod.ofQuadRing, omega1]
  have hprod : w1 * w2 = 1 := by apply QuadRingMod.ext <;> simp [w1, w2, QuadRingMod.ofQuadRing, omega1]
  have hfac : (y - 1) * (y - w1) * (y - w2) = 0 := by
    calc (y - 1) * (y - w1) * (y - w2)
        = (y - 1) * (y ^ 2 - (w1 + w2) * y + w1 * w2) := by ring
      _ = (y - 1) * (y ^ 2 + y + 1) := by rw [hsum, hprod]; ring
      _ = y ^ 3 - 1 := by ring
      _ = 0 := by rw [hy3, sub_self]
  rcases quadRingMod1_noZeroDiv hq hq3 hfac with h12 | h3
  · rcases quadRingMod1_noZeroDiv hq hq3 h12 with h1 | h2
    · exact ⟨⟨1, 0⟩, by decide, by rw [sub_eq_zero.mp h1]; apply QuadRingMod.ext <;> simp [QuadRingMod.ofQuadRing]⟩
    · exact ⟨⟨-1, 1⟩, by decide, by rw [sub_eq_zero.mp h2]; rfl⟩
  · exact ⟨⟨0, -1⟩, by decide, by rw [sub_eq_zero.mp h3]⟩

private noncomputable def cubicMod1Ring (q : ℕ) (_hq : q.Prime) (_hq3 : q % 3 = 2) (z : QuadRing 1) :
    QuadRing 1 :=
  if h : ∃ u ∈ cubeUnitFinset, QuadRingMod.ofQuadRing 1 q u =
      (QuadRingMod.ofQuadRing 1 q z) ^ ((q ^ 2 - 1) / 3)
  then h.choose else 1

private lemma cubicMod1Ring_spec {q : ℕ} (hq : q.Prime) (hq3 : q % 3 = 2)
    {z : QuadRing 1} (hcop : Nat.Coprime z.norm q) :
    cubicMod1Ring q hq hq3 z ∈ cubeUnitFinset ∧
      QuadRingMod.ofQuadRing 1 q (cubicMod1Ring q hq hq3 z) =
        (QuadRingMod.ofQuadRing 1 q z) ^ ((q ^ 2 - 1) / 3) := by
  have h := exists_cubeUnit_of_pow_cubic hq hq3 hcop
  simpa [cubicMod1Ring, h] using h.choose_spec

private lemma cubicMod1Ring_eq {q : ℕ} (hq : q.Prime) (hq3 : q % 3 = 2)
    {z u : QuadRing 1} (hcop : Nat.Coprime z.norm q) (hu : u ∈ cubeUnitFinset)
    (heq : QuadRingMod.ofQuadRing 1 q u = (QuadRingMod.ofQuadRing 1 q z) ^ ((q ^ 2 - 1) / 3)) :
    cubicMod1Ring q hq hq3 z = u := by
  obtain ⟨hmem, hspec⟩ := cubicMod1Ring_spec hq hq3 hcop
  exact ofQuadRing1_cubeUnit_inj hq hmem hu (hspec.trans heq.symm)

private lemma cubicMod1Ring_mul {q : ℕ} (hq : q.Prime) (hq3 : q % 3 = 2)
    {z w : QuadRing 1} (hz : Nat.Coprime z.norm q) (hw : Nat.Coprime w.norm q) :
    cubicMod1Ring q hq hq3 (z * w) =
      cubicMod1Ring q hq hq3 z * cubicMod1Ring q hq hq3 w := by
  have hzw : Nat.Coprime (z * w).norm q := by rw [norm_mul (hβ := Or.inr rfl)]; exact hz.mul_left hw
  obtain ⟨hz_m, hz_s⟩ := cubicMod1Ring_spec hq hq3 hz
  obtain ⟨hw_m, hw_s⟩ := cubicMod1Ring_spec hq hq3 hw
  have hprod_m : cubicMod1Ring q hq hq3 z * cubicMod1Ring q hq hq3 w ∈ cubeUnitFinset := by
    simp only [cubeUnitFinset, Finset.mem_insert, Finset.mem_singleton] at hz_m hw_m ⊢
    rcases hz_m with h1 | h1 | h1 <;> rcases hw_m with h2 | h2 | h2 <;> rw [h1, h2] <;> decide
  exact cubicMod1Ring_eq hq hq3 hzw hprod_m (by rw [map_mul, hz_s, hw_s, ← mul_pow, ← map_mul])

private lemma cubicMod1Ring_intCast {q : ℕ} (hq : q.Prime) (hq3 : q % 3 = 2)
    {d : ℤ} (hcop : Nat.Coprime d.natAbs q) :
    cubicMod1Ring q hq hq3 (d : QuadRing 1) = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hdn : Nat.Coprime ((d : QuadRing 1)).norm q := by
    rw [norm_intCast (hβ := Or.inr rfl), sq]; exact hcop.mul_left hcop
  refine cubicMod1Ring_eq hq hq3 hdn (by decide) ?_
  have hd_ne : (d : ZMod q) ≠ 0 := by
    intro h0
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd d q).mp h0
    have hq_dvd : q ∣ d.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)
    exact hq.not_dvd_one (hcop ▸ Nat.dvd_gcd hq_dvd dvd_rfl)
  have hdiv : (q ^ 2 - 1) / 3 = (q - 1) * ((q + 1) / 3) := by
    have h3 : 3 * ((q + 1) / 3) = q + 1 := by omega
    have hq1 : 1 ≤ q := hq.one_lt.le
    have h1 : 3 * ((q - 1) * ((q + 1) / 3)) + 1 = q ^ 2 := by zify [hq1]; nlinarith
    omega
  have hcast_pow : ∀ (a : ZMod q) (n : ℕ), (⟨a, 0⟩ : QuadRingMod 1 q) ^ n = ⟨a ^ n, 0⟩ := fun a n => by
    induction n with
    | zero => apply QuadRingMod.ext <;> simp
    | succ n ih => rw [pow_succ, ih]; apply QuadRingMod.ext <;> simp [pow_succ]
  have hd_eq : QuadRingMod.ofQuadRing 1 q (d : QuadRing 1) = ⟨(d : ZMod q), 0⟩ := by
    apply QuadRingMod.ext
    · change ((d : QuadRing 1).re : ZMod q) = (d : ZMod q); rw [QuadRing.intCast_re]
    · change ((d : QuadRing 1).im : ZMod q) = 0; rw [QuadRing.intCast_im, Int.cast_zero]
  rw [hd_eq, hdiv, pow_mul, hcast_pow, ZMod.pow_card_sub_one_eq_one hd_ne, hcast_pow, one_pow]
  apply QuadRingMod.ext <;> simp [QuadRingMod.ofQuadRing]

private lemma cubicMod1Ring_conj {q : ℕ} (hq : q.Prime) (hq3 : q % 3 = 2)
    {z : QuadRing 1} (hcop : Nat.Coprime z.norm q) :
    cubicMod1Ring q hq hq3 z.conj = (cubicMod1Ring q hq hq3 z).conj := by
  have hzc : Nat.Coprime z.conj.norm q := by rwa [QuadRing.norm_conj]
  obtain ⟨hm, hs⟩ := cubicMod1Ring_spec hq hq3 hcop
  have hcm : (cubicMod1Ring q hq hq3 z).conj ∈ cubeUnitFinset := by
    simp only [cubeUnitFinset, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
    rcases hm with h | h | h <;> rw [h] <;> decide
  refine cubicMod1Ring_eq hq hq3 hzc hcm ?_
  rw [QuadRingMod.ofQuadRing_conj, ← QuadRingMod.pow_prime_mod2_eq_conj hq hq3, hs,
    QuadRingMod.ofQuadRing_conj, ← QuadRingMod.pow_prime_mod2_eq_conj hq hq3,
    ← pow_mul, ← pow_mul, mul_comm]

private lemma cubicMod1Ring_periodic {q : ℕ} (hq : q.Prime) (hq3 : q % 3 = 2)
    (z : QuadRing 1) (k₁ k₂ : ℤ) :
    cubicMod1Ring q hq hq3 ⟨z.re + (q : ℤ) * k₁, z.im + (q : ℤ) * k₂⟩ =
      cubicMod1Ring q hq hq3 z := by
  simp only [cubicMod1Ring, QuadRingMod.ofQuadRing_periodic]

/-- Split cubic factor at prime `q ≡ 1 (mod 3)`. -/
private noncomputable def cubicSplit1Ring (q : ℕ) (hq : q.Prime) (hq3 : q % 3 = 1) (z : QuadRing 1) :
    QuadRing 1 :=
  let lam := (exists_primary1_of_prime hq hq3).choose
  let hlam := (exists_primary1_of_prime hq hq3).choose_spec.1
  chi3Ring hq hq3 lam hlam (modPi (Or.inr rfl) hq lam hlam z) *
    (chi3Ring hq hq3 lam hlam (modPi (Or.inr rfl) hq lam hlam z.conj)).conj

private lemma cubicSplit1Ring_mem_cubeUnits {q : ℕ} (hq : q.Prime) (hq3 : q % 3 = 1)
    {z : QuadRing 1} (hcop : Nat.Coprime z.norm q) :
    cubicSplit1Ring q hq hq3 z ∈ cubeUnitFinset := by
  set lam := (exists_primary1_of_prime hq hq3).choose
  set hlam := (exists_primary1_of_prime hq hq3).choose_spec.1
  have h1 := chi3Ring_mem_cubeUnits hq hq3 lam hlam (modPi_ne_zero_of_coprime (hβ := Or.inr rfl) hq lam hlam hcop)
  have h2 := chi3Ring_mem_cubeUnits hq hq3 lam hlam
    (modPi_ne_zero_of_coprime (hβ := Or.inr rfl) hq lam hlam (by rwa [QuadRing.norm_conj] : Nat.Coprime z.conj.norm q))
  simp only [cubicSplit1Ring, cubeUnitFinset, Finset.mem_insert, Finset.mem_singleton] at h1 h2 ⊢
  rcases h1 with ha | ha | ha <;> rcases h2 with hb | hb | hb <;> rw [ha, hb] <;> decide

private lemma cubicSplit1Ring_mul {q : ℕ} (hq : q.Prime) (hq3 : q % 3 = 1) (z w : QuadRing 1) :
    cubicSplit1Ring q hq hq3 (z * w) =
      cubicSplit1Ring q hq hq3 z * cubicSplit1Ring q hq hq3 w := by
  simp only [cubicSplit1Ring, QuadRing.conj_mul, map_mul, chi3Ring_mul]; ring

private lemma cubicSplit1Ring_intCast {q : ℕ} (hq : q.Prime) (hq3 : q % 3 = 1)
    {d : ℤ} (hcop : Nat.Coprime d.natAbs q) :
    cubicSplit1Ring q hq hq3 (d : QuadRing 1) = 1 := by
  set lam := (exists_primary1_of_prime hq hq3).choose
  set hlam := (exists_primary1_of_prime hq hq3).choose_spec.1
  have hdn : Nat.Coprime ((d : QuadRing 1)).norm q := by
    rw [norm_intCast (hβ := Or.inr rfl), sq]; exact hcop.mul_left hcop
  have hne : modPi (Or.inr rfl) hq lam hlam (d : QuadRing 1) ≠ 0 :=
    modPi_ne_zero_of_coprime (hβ := Or.inr rfl) hq lam hlam hdn
  have hm := chi3Ring_mem_cubeUnits hq hq3 lam hlam hne
  have hconj : ((d : QuadRing 1)).conj = (d : QuadRing 1) := by
    apply QuadRing.ext <;> simp [QuadRing.conj, QuadRing.intCast_re, QuadRing.intCast_im]
  change chi3Ring hq hq3 lam hlam (modPi (Or.inr rfl) hq lam hlam (d : QuadRing 1)) *
      (chi3Ring hq hq3 lam hlam (modPi (Or.inr rfl) hq lam hlam (d : QuadRing 1).conj)).conj = 1
  rw [hconj]
  simp only [cubeUnitFinset, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h | h | h <;> rw [h] <;> decide

private lemma cubicSplit1Ring_conj {q : ℕ} (hq : q.Prime) (hq3 : q % 3 = 1) (z : QuadRing 1) :
    cubicSplit1Ring q hq hq3 z.conj = (cubicSplit1Ring q hq hq3 z).conj := by
  simp only [cubicSplit1Ring, conj_conj, QuadRing.conj_mul, mul_comm]

private lemma cubicSplit1Ring_periodic {q : ℕ} (hq : q.Prime) (hq3 : q % 3 = 1)
    (z : QuadRing 1) (k₁ k₂ : ℤ) :
    cubicSplit1Ring q hq hq3 ⟨z.re + (q : ℤ) * k₁, z.im + (q : ℤ) * k₂⟩ =
      cubicSplit1Ring q hq hq3 z := by
  simp only [cubicSplit1Ring]
  have hc : (⟨z.re + (q : ℤ) * k₁, z.im + (q : ℤ) * k₂⟩ : QuadRing 1).conj =
      ⟨z.conj.re + (q : ℤ) * (k₁ + k₂), z.conj.im + (q : ℤ) * (-k₂)⟩ := by
    apply QuadRing.ext <;> simp [QuadRing.conj] <;> ring
  rw [hc, modPi_periodic, modPi_periodic]

/-- Prime-3 cubic factor `omega1 ^ ((z.im / 3 % 3).toNat)` on primary `z : QuadRing 1`. -/
private def threePrim1Ring (z : QuadRing 1) : QuadRing 1 :=
  omega1 ^ ((z.im / 3 % 3).toNat)

private lemma threePrim1Ring_mem_cubeUnits (z : QuadRing 1) :
    threePrim1Ring z ∈ cubeUnitFinset := by
  simp only [threePrim1Ring]
  have hlt : (z.im / 3 % 3).toNat < 3 := by
    have := Int.emod_nonneg (z.im / 3) (by norm_num : (3 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos (z.im / 3) (by norm_num : (0 : ℤ) < 3); omega
  set m := (z.im / 3 % 3).toNat; interval_cases m <;> decide

private lemma threePrim1Ring_mul {z w : QuadRing 1} (hz : isPrimary1 z) (hw : isPrimary1 w) :
    threePrim1Ring (z * w) = threePrim1Ring z * threePrim1Ring w := by
  rcases hz with ⟨hz1, hz2⟩; rcases hw with ⟨hw1, hw2⟩
  have hdiv : (z * w).im / 3 = z.re * (w.im / 3) + w.re * (z.im / 3) + 3 * (z.im / 3) * (w.im / 3) := by
    have hmul : (z * w).im = 3 * (z.re * (w.im / 3) + w.re * (z.im / 3) + 3 * (z.im / 3) * (w.im / 3)) := by
      simp only [QuadRing.mul_im]
      obtain ⟨y1, hy1⟩ : ∃ y1, z.im = 3 * y1 := ⟨z.im / 3, by omega⟩
      obtain ⟨y2, hy2⟩ : ∃ y2, w.im = 3 * y2 := ⟨w.im / 3, by omega⟩
      have : z.im / 3 = y1 := by omega
      have : w.im / 3 = y2 := by omega
      rw [‹z.im / 3 = y1›, ‹w.im / 3 = y2›, hy1, hy2]; ring
    omega
  have hmod3 : ((z * w).im / 3) % 3 = (z.im / 3 + w.im / 3) % 3 := by
    rw [hdiv]
    obtain ⟨k1, hk1⟩ : ∃ k1, z.re = 3 * k1 + 1 := ⟨(z.re - 1) / 3, by omega⟩
    obtain ⟨k2, hk2⟩ : ∃ k2, w.re = 3 * k2 + 1 := ⟨(w.re - 1) / 3, by omega⟩
    rw [hk1, hk2]
    have : (3 * k1 + 1) * (w.im / 3) + (3 * k2 + 1) * (z.im / 3) + 3 * (z.im / 3) * (w.im / 3) =
        (z.im / 3 + w.im / 3) + 3 * (k1 * (w.im / 3) + k2 * (z.im / 3) + (z.im / 3) * (w.im / 3)) := by ring
    rw [this]; omega
  simp only [threePrim1Ring, ← pow_add, hmod3]
  have h3 : omega1 ^ 3 = 1 := by decide
  have hsum : (z.im / 3 % 3).toNat + (w.im / 3 % 3).toNat =
      3 * (((z.im / 3 % 3).toNat + (w.im / 3 % 3).toNat) / 3) +
        ((z.im / 3 + w.im / 3) % 3).toNat := by
    have ha := Int.emod_nonneg (z.im / 3) (by norm_num : (3 : ℤ) ≠ 0)
    have hb := Int.emod_nonneg (w.im / 3) (by norm_num : (3 : ℤ) ≠ 0)
    have ha' := Int.emod_lt_of_pos (z.im / 3) (by norm_num : (0 : ℤ) < 3)
    have hb' := Int.emod_lt_of_pos (w.im / 3) (by norm_num : (0 : ℤ) < 3)
    have hadd : (z.im / 3 + w.im / 3) % 3 = (z.im / 3 % 3 + w.im / 3 % 3) % 3 := Int.add_emod _ _ _
    omega
  rw [hsum, pow_add, pow_mul, h3, one_pow, one_mul]

private lemma threePrim1Ring_conj {z : QuadRing 1} (hz : z.im % 3 = 0) :
    threePrim1Ring z.conj = (threePrim1Ring z).conj := by
  have hneg : (-z.im) / 3 = -(z.im / 3) := by omega
  simp only [threePrim1Ring, QuadRing.conj, hneg]
  have hc3 : (z.im / 3) % 3 = 0 ∨ (z.im / 3) % 3 = 1 ∨ (z.im / 3) % 3 = 2 := by omega
  rcases hc3 with h | h | h
  · rw [show (-(z.im / 3) % 3).toNat = 0 by omega, show (z.im / 3 % 3).toNat = 0 by omega]; decide
  · rw [show (-(z.im / 3) % 3).toNat = 2 by omega, show (z.im / 3 % 3).toNat = 1 by omega]; decide
  · rw [show (-(z.im / 3) % 3).toNat = 1 by omega, show (z.im / 3 % 3).toNat = 2 by omega]; decide

/-- Prime `q ≠ 3` cubic factor `chi3Ring ϖ q` as a function of `z : QuadRing 1`. -/
private noncomputable def nonThreePrimeFactor1Ring (q : ℕ) (z : QuadRing 1) : QuadRing 1 :=
  if hq : q.Prime then
    if hq3 : q % 3 = 2 then cubicMod1Ring q hq hq3 z
    else if hq1 : q % 3 = 1 then cubicSplit1Ring q hq hq1 z
    else 1
  else 1

private lemma nonThreePrimeFactor1Ring_mem_cubeUnits {q : ℕ} (hq : q.Prime) (hq3ne : q ≠ 3)
    {z : QuadRing 1} (hcop : Nat.Coprime z.norm q) :
    nonThreePrimeFactor1Ring q z ∈ cubeUnitFinset := by
  simp only [nonThreePrimeFactor1Ring, dif_pos hq]
  by_cases hq2 : q % 3 = 2
  · rw [dif_pos hq2]; exact (cubicMod1Ring_spec hq hq2 hcop).1
  · rw [dif_neg hq2]
    have hq1 : q % 3 = 1 := by
      have : q % 3 ≠ 0 := fun h0 => hq3ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (Nat.dvd_of_mod_eq_zero h0)).symm
      omega
    rw [dif_pos hq1]; exact cubicSplit1Ring_mem_cubeUnits hq hq1 hcop

private lemma nonThreePrimeFactor1Ring_mul {q : ℕ} (hq : q.Prime) (hq3ne : q ≠ 3)
    {z w : QuadRing 1} (hz : Nat.Coprime z.norm q) (hw : Nat.Coprime w.norm q) :
    nonThreePrimeFactor1Ring q (z * w) =
      nonThreePrimeFactor1Ring q z * nonThreePrimeFactor1Ring q w := by
  by_cases hq2 : q % 3 = 2
  · simp only [nonThreePrimeFactor1Ring, dif_pos hq, dif_pos hq2]; exact cubicMod1Ring_mul hq hq2 hz hw
  · have hq1 : q % 3 = 1 := by
      have : q % 3 ≠ 0 := fun h0 => hq3ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (Nat.dvd_of_mod_eq_zero h0)).symm
      omega
    simp only [nonThreePrimeFactor1Ring, dif_pos hq, dif_neg hq2, dif_pos hq1]; exact cubicSplit1Ring_mul hq hq1 z w

private lemma nonThreePrimeFactor1Ring_intCast {q : ℕ} (hq : q.Prime) (hq3ne : q ≠ 3)
    {d : ℤ} (hcop : Nat.Coprime d.natAbs q) :
    nonThreePrimeFactor1Ring q (d : QuadRing 1) = 1 := by
  by_cases hq2 : q % 3 = 2
  · simp only [nonThreePrimeFactor1Ring, dif_pos hq, dif_pos hq2]; exact cubicMod1Ring_intCast hq hq2 hcop
  · have hq1 : q % 3 = 1 := by
      have : q % 3 ≠ 0 := fun h0 => hq3ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (Nat.dvd_of_mod_eq_zero h0)).symm
      omega
    simp only [nonThreePrimeFactor1Ring, dif_pos hq, dif_neg hq2, dif_pos hq1]; exact cubicSplit1Ring_intCast hq hq1 hcop

private lemma nonThreePrimeFactor1Ring_conj {q : ℕ} (hq : q.Prime) (hq3ne : q ≠ 3)
    {z : QuadRing 1} (hcop : Nat.Coprime z.norm q) :
    nonThreePrimeFactor1Ring q z.conj = (nonThreePrimeFactor1Ring q z).conj := by
  by_cases hq2 : q % 3 = 2
  · simp only [nonThreePrimeFactor1Ring, dif_pos hq, dif_pos hq2]; exact cubicMod1Ring_conj hq hq2 hcop
  · have hq1 : q % 3 = 1 := by
      have : q % 3 ≠ 0 := fun h0 => hq3ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (Nat.dvd_of_mod_eq_zero h0)).symm
      omega
    simp only [nonThreePrimeFactor1Ring, dif_pos hq, dif_neg hq2, dif_pos hq1]; exact cubicSplit1Ring_conj hq hq1 z

private lemma nonThreePrimeFactor1Ring_periodic {q : ℕ} (hq : q.Prime) (hq3ne : q ≠ 3)
    (z : QuadRing 1) (k₁ k₂ : ℤ) :
    nonThreePrimeFactor1Ring q ⟨z.re + (q : ℤ) * k₁, z.im + (q : ℤ) * k₂⟩ =
      nonThreePrimeFactor1Ring q z := by
  by_cases hq2 : q % 3 = 2
  · simp only [nonThreePrimeFactor1Ring, dif_pos hq, dif_pos hq2]; exact cubicMod1Ring_periodic hq hq2 z k₁ k₂
  · have hq1 : q % 3 = 1 := by
      have : q % 3 ≠ 0 := fun h0 => hq3ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (Nat.dvd_of_mod_eq_zero h0)).symm
      omega
    simp only [nonThreePrimeFactor1Ring, dif_pos hq, dif_neg hq2, dif_pos hq1]; exact cubicSplit1Ring_periodic hq hq1 z k₁ k₂

private lemma nonThreePrimeFactor1Ring_eq_chi3Ring {p q : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1)
    (ϖ : QuadRing 1) (hϖn : ϖ.norm = p) (hϖp : isPrimary1 ϖ)
    (hq : q.Prime) (hq3ne : q ≠ 3) (hqp : q ≠ p) :
    nonThreePrimeFactor1Ring q ϖ = chi3Ring (Fact.out : p.Prime) hp3 ϖ hϖn (q : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hcop : Nat.Coprime ϖ.norm q := by
    rw [hϖn]; exact (Nat.coprime_primes hp hq).mpr hqp.symm
  have hqne : (q : ZMod p) ≠ 0 := by
    intro h0; exact hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp ((ZMod.natCast_eq_zero_iff q p).mp h0)).symm
  simp only [nonThreePrimeFactor1Ring, dif_pos hq]
  by_cases hq2 : q % 3 = 2
  · rw [dif_pos hq2]
    refine ofQuadRing1_cubeUnit_inj hq (cubicMod1Ring_spec hq hq2 hcop).1
      (chi3Ring_mem_cubeUnits hp hp3 ϖ hϖn hqne) ?_
    rw [(cubicMod1Ring_spec hq hq2 hcop).2, chi3Ring_prime_mod2 hp3 ϖ hϖn hϖp hq hq2 hqp]
  · rw [dif_neg hq2]
    have hq1 : q % 3 = 1 := by
      have : q % 3 ≠ 0 := fun h0 => hq3ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (Nat.dvd_of_mod_eq_zero h0)).symm
      omega
    rw [dif_pos hq1]
    set lam := (exists_primary1_of_prime hq hq1).choose
    set hlam := (exists_primary1_of_prime hq hq1).choose_spec.1
    refine modPi_cubeUnit_inj hq hq1 lam hlam (cubicSplit1Ring_mem_cubeUnits hq hq1 hcop)
      (chi3Ring_mem_cubeUnits hp hp3 ϖ hϖn hqne) ?_
    rw [chi3Ring_prime_mod1 hp3 ϖ hϖn hϖp hq hq1 hqp lam hlam]
    have h1 := modPi_chi3Ring hq hq1 lam hlam (modPi (Or.inr rfl) hq lam hlam ϖ)
    have h2 := modPi_chi3Ring hq hq1 lam hlam (modPi (Or.inr rfl) hq lam hlam ϖ.conj)
    have hne2 : modPi (Or.inr rfl) hq lam hlam ϖ.conj ≠ 0 :=
      modPi_ne_zero_of_coprime (hβ := Or.inr rfl) hq lam hlam (by rwa [QuadRing.norm_conj])
    have hu2 : (chi3Ring hq hq1 lam hlam (modPi (Or.inr rfl) hq lam hlam ϖ.conj)).norm = 1 := by
      have hm := chi3Ring_mem_cubeUnits hq hq1 lam hlam hne2
      simp only [cubeUnitFinset, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h <;> rw [h] <;> decide
    have hinv2 : modPi (Or.inr rfl) hq lam hlam
        (chi3Ring hq hq1 lam hlam (modPi (Or.inr rfl) hq lam hlam ϖ.conj)).conj =
        ((modPi (Or.inr rfl) hq lam hlam ϖ.conj) ^ ((q - 1) / 3))⁻¹ := by
      have : Fact q.Prime := ⟨hq⟩
      have hmul1 : modPi (Or.inr rfl) hq lam hlam
          (chi3Ring hq hq1 lam hlam (modPi (Or.inr rfl) hq lam hlam ϖ.conj)) *
          modPi (Or.inr rfl) hq lam hlam
            (chi3Ring hq hq1 lam hlam (modPi (Or.inr rfl) hq lam hlam ϖ.conj)).conj = 1 := by
        rw [← map_mul, QuadRing.mul_conj, ← norm_cast_int (hβ := Or.inr rfl), hu2]; simp
      rw [h2] at hmul1
      exact eq_inv_of_mul_eq_one_right hmul1
    change modPi (Or.inr rfl) hq lam hlam
        (chi3Ring hq hq1 lam hlam (modPi (Or.inr rfl) hq lam hlam ϖ) *
          (chi3Ring hq hq1 lam hlam (modPi (Or.inr rfl) hq lam hlam ϖ.conj)).conj) = _
    rw [map_mul, h1, hinv2]

/-- Cubic ring factor for any positive integer `N ≠ 0`: computes `chi3Ring ϖ N` on primary `ϖ`! -/
private noncomputable def cubicNatFactor1Ring (N : ℕ) (hN : N ≠ 0) (z : QuadRing 1) : QuadRing 1 :=
  let h := Nat.exists_eq_pow_mul_and_not_dvd hN 3 (by norm_num)
  let e3 := h.choose
  let N3 := h.choose_spec.choose
  (threePrim1Ring z) ^ e3 * (N3.primeFactorsList.map (fun q => nonThreePrimeFactor1Ring q z)).prod

private lemma cubicNatFactor1Ring_mem_cubeUnits (N : ℕ) (hN : N ≠ 0)
    {z : QuadRing 1} (hcop : Nat.Coprime z.norm N) :
    cubicNatFactor1Ring N hN z ∈ cubeUnitFinset := by
  dsimp only [cubicNatFactor1Ring]
  set h := Nat.exists_eq_pow_mul_and_not_dvd hN 3 (by norm_num)
  set e3 := h.choose
  set N3 := h.choose_spec.choose
  have hN3_dvd : N3 ∣ N := ⟨3 ^ e3, by rw [mul_comm]; exact h.choose_spec.choose_spec.2⟩
  have hN3_nd : ¬ (3 ∣ N3) := h.choose_spec.choose_spec.1
  have hmul_mem : ∀ a b : QuadRing 1, a ∈ cubeUnitFinset → b ∈ cubeUnitFinset → a * b ∈ cubeUnitFinset := by
    intro a b ha hb
    simp only [cubeUnitFinset, Finset.mem_insert, Finset.mem_singleton] at ha hb ⊢
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> decide
  have h1 : (threePrim1Ring z) ^ e3 ∈ cubeUnitFinset := by
    induction e3 with
    | zero => exact show (1 : QuadRing 1) ∈ cubeUnitFinset by decide
    | succ k ih => rw [pow_succ]; exact hmul_mem _ _ ih (threePrim1Ring_mem_cubeUnits z)
  have h2 : (N3.primeFactorsList.map (fun q => nonThreePrimeFactor1Ring q z)).prod ∈ cubeUnitFinset := by
    have hlist : ∀ L : List ℕ, (∀ q ∈ L, nonThreePrimeFactor1Ring q z ∈ cubeUnitFinset) →
        (L.map (fun q => nonThreePrimeFactor1Ring q z)).prod ∈ cubeUnitFinset := fun L => by
      induction L with
      | nil => intro _; exact show (1 : QuadRing 1) ∈ cubeUnitFinset by decide
      | cons q qs ih =>
        intro hL; simp only [List.map_cons, List.prod_cons]
        exact hmul_mem _ _ (hL q (by simp)) (ih (fun r hr => hL r (by simp [hr])))
    refine hlist N3.primeFactorsList fun q hqm => ?_
    have hq := Nat.prime_of_mem_primeFactorsList hqm
    have hq_dvd := Nat.dvd_of_mem_primeFactorsList hqm
    have hq3 : q ≠ 3 := fun h3 => hN3_nd (h3 ▸ hq_dvd)
    exact nonThreePrimeFactor1Ring_mem_cubeUnits hq hq3 (hcop.coprime_dvd_right (dvd_trans hq_dvd hN3_dvd))
  exact hmul_mem _ _ h1 h2

private lemma cubicNatFactor1Ring_mul (N : ℕ) (hN : N ≠ 0)
    {z w : QuadRing 1} (hzp : isPrimary1 z) (hwp : isPrimary1 w)
    (hz : Nat.Coprime z.norm N) (hw : Nat.Coprime w.norm N) :
    cubicNatFactor1Ring N hN (z * w) =
      cubicNatFactor1Ring N hN z * cubicNatFactor1Ring N hN w := by
  dsimp only [cubicNatFactor1Ring]
  set h := Nat.exists_eq_pow_mul_and_not_dvd hN 3 (by norm_num)
  set e3 := h.choose
  set N3 := h.choose_spec.choose
  have hN3_dvd : N3 ∣ N := ⟨3 ^ e3, by rw [mul_comm]; exact h.choose_spec.choose_spec.2⟩
  have hN3_nd : ¬ (3 ∣ N3) := h.choose_spec.choose_spec.1
  rw [threePrim1Ring_mul hzp hwp, mul_pow]
  have hprod : (N3.primeFactorsList.map (fun q => nonThreePrimeFactor1Ring q (z * w))).prod =
      (N3.primeFactorsList.map (fun q => nonThreePrimeFactor1Ring q z)).prod *
      (N3.primeFactorsList.map (fun q => nonThreePrimeFactor1Ring q w)).prod := by
    refine list_prod_map_mul N3.primeFactorsList _ _ _ fun q hqm => ?_
    have hq := Nat.prime_of_mem_primeFactorsList hqm
    have hq_dvd := Nat.dvd_of_mem_primeFactorsList hqm
    have hq3 : q ≠ 3 := fun h3 => hN3_nd (h3 ▸ hq_dvd)
    exact nonThreePrimeFactor1Ring_mul hq hq3 (hz.coprime_dvd_right (dvd_trans hq_dvd hN3_dvd))
      (hw.coprime_dvd_right (dvd_trans hq_dvd hN3_dvd))
  rw [hprod]; ring

private lemma cubicNatFactor1Ring_intCast (N : ℕ) (hN : N ≠ 0)
    {d : ℤ} (hcop : Nat.Coprime d.natAbs N) :
    cubicNatFactor1Ring N hN (d : QuadRing 1) = 1 := by
  dsimp only [cubicNatFactor1Ring]
  set h := Nat.exists_eq_pow_mul_and_not_dvd hN 3 (by norm_num)
  set N3 := h.choose_spec.choose
  have hN3_dvd : N3 ∣ N := ⟨3 ^ h.choose, by rw [mul_comm]; exact h.choose_spec.choose_spec.2⟩
  have hN3_nd : ¬ (3 ∣ N3) := h.choose_spec.choose_spec.1
  have h1 : (threePrim1Ring (d : QuadRing 1)) ^ h.choose = 1 := by simp [threePrim1Ring, QuadRing.intCast_im]
  have h2 : (N3.primeFactorsList.map (fun q => nonThreePrimeFactor1Ring q (d : QuadRing 1))).prod = 1 := by
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨q, hqm, rfl⟩ := List.mem_map.mp hx
    have hq := Nat.prime_of_mem_primeFactorsList hqm
    have hq_dvd := Nat.dvd_of_mem_primeFactorsList hqm
    have hq3 : q ≠ 3 := fun h3 => hN3_nd (h3 ▸ hq_dvd)
    exact nonThreePrimeFactor1Ring_intCast hq hq3 (hcop.coprime_dvd_right (dvd_trans hq_dvd hN3_dvd))
  rw [h1, h2, one_mul]

private lemma cubicNatFactor1Ring_conj (N : ℕ) (hN : N ≠ 0)
    {z : QuadRing 1} (hzp : isPrimary1 z) (hcop : Nat.Coprime z.norm N) :
    cubicNatFactor1Ring N hN z.conj = (cubicNatFactor1Ring N hN z).conj := by
  dsimp only [cubicNatFactor1Ring]
  set h := Nat.exists_eq_pow_mul_and_not_dvd hN 3 (by norm_num)
  set e3 := h.choose
  set N3 := h.choose_spec.choose
  have hN3_dvd : N3 ∣ N := ⟨3 ^ e3, by rw [mul_comm]; exact h.choose_spec.choose_spec.2⟩
  have hN3_nd : ¬ (3 ∣ N3) := h.choose_spec.choose_spec.1
  rw [QuadRing.conj_mul]
  congr 1
  · rw [threePrim1Ring_conj hzp.2, ← quadRing_conj_pow]
  · refine list_prod_map_conj N3.primeFactorsList _ _ fun q hqm => ?_
    have hq := Nat.prime_of_mem_primeFactorsList hqm
    have hq_dvd := Nat.dvd_of_mem_primeFactorsList hqm
    have hq3 : q ≠ 3 := fun h3 => hN3_nd (h3 ▸ hq_dvd)
    exact nonThreePrimeFactor1Ring_conj hq hq3 (hcop.coprime_dvd_right (dvd_trans hq_dvd hN3_dvd))

private lemma cubicNatFactor1Ring_periodic (N M : ℕ) (hN : N ≠ 0) (h9 : 9 ∣ M) (hNM : N ∣ M)
    (z : QuadRing 1) (k₁ k₂ : ℤ) :
    cubicNatFactor1Ring N hN ⟨z.re + (M : ℤ) * k₁, z.im + (M : ℤ) * k₂⟩ =
      cubicNatFactor1Ring N hN z := by
  dsimp only [cubicNatFactor1Ring]
  set h := Nat.exists_eq_pow_mul_and_not_dvd hN 3 (by norm_num)
  set N3 := h.choose_spec.choose
  have hN3_dvd : N3 ∣ N := ⟨3 ^ h.choose, by rw [mul_comm]; exact h.choose_spec.choose_spec.2⟩
  have hN3_nd : ¬ (3 ∣ N3) := h.choose_spec.choose_spec.1
  congr 1
  · congr 1
    simp only [threePrim1Ring]
    obtain ⟨c9, rfl⟩ := h9
    have hs : z.im + ((9 * c9 : ℕ) : ℤ) * k₂ = z.im + 9 * ((c9 : ℤ) * k₂) := by push_cast; ring
    rw [hs, show (z.im + 9 * ((c9 : ℤ) * k₂)) / 3 % 3 = z.im / 3 % 3 by omega]
  · congr 1
    refine List.map_congr_left fun q hqm => ?_
    have hq := Nat.prime_of_mem_primeFactorsList hqm
    have hq_dvd := Nat.dvd_of_mem_primeFactorsList hqm
    have hq3 : q ≠ 3 := fun h3 => hN3_nd (h3 ▸ hq_dvd)
    obtain ⟨c, hc⟩ : q ∣ M := dvd_trans hq_dvd (dvd_trans hN3_dvd hNM)
    have hEq : (⟨z.re + (M : ℤ) * k₁, z.im + (M : ℤ) * k₂⟩ : QuadRing 1) =
        ⟨z.re + (q : ℤ) * ((c : ℤ) * k₁), z.im + (q : ℤ) * ((c : ℤ) * k₂)⟩ := by
      apply QuadRing.ext <;> simp [hc] <;> ring
    rw [hEq, nonThreePrimeFactor1Ring_periodic hq hq3]

private lemma cubicNatFactor1Ring_eq_chi3Ring (N : ℕ) (hN : N ≠ 0)
    {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1) (ϖ : QuadRing 1) (hϖn : ϖ.norm = p)
    (hϖp : isPrimary1 ϖ) (hpN : ¬ (p ∣ N)) :
    cubicNatFactor1Ring N hN ϖ = chi3Ring (Fact.out : p.Prime) hp3 ϖ hϖn (N : ZMod p) := by
  have hp : p.Prime := Fact.out
  dsimp only [cubicNatFactor1Ring]
  set h := Nat.exists_eq_pow_mul_and_not_dvd hN 3 (by norm_num)
  set e3 := h.choose
  set N3 := h.choose_spec.choose
  have hfac : N = 3 ^ e3 * N3 := h.choose_spec.choose_spec.2
  have hN3_nd : ¬ (3 ∣ N3) := h.choose_spec.choose_spec.1
  have hN3_ne : N3 ≠ 0 := fun h0 => hN (by rw [hfac, h0, mul_zero])
  have hthree : (threePrim1Ring ϖ) ^ e3 = chi3Ring hp hp3 ϖ hϖn ((3 : ZMod p) ^ e3) := by
    have hpow : ∀ n : ℕ, (chi3Ring hp hp3 ϖ hϖn 3) ^ n = chi3Ring hp hp3 ϖ hϖn ((3 : ZMod p) ^ n) := fun n => by
      induction n with
      | zero => simp [chi3Ring_one]
      | succ k ih => rw [pow_succ, pow_succ, ih, ← chi3Ring_mul]
    rw [← hpow e3, chi3Ring_three hp3 ϖ hϖn hϖp]; rfl
  have hprod : (N3.primeFactorsList.map (fun q => nonThreePrimeFactor1Ring q ϖ)).prod =
      chi3Ring hp hp3 ϖ hϖn (N3 : ZMod p) := by
    have hlist : ∀ L : List ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 3 ∧ q ≠ p) →
        (L.map (fun q => nonThreePrimeFactor1Ring q ϖ)).prod = chi3Ring hp hp3 ϖ hϖn (L.prod : ZMod p) := by
      intro L
      induction L with
      | nil => intro _; simp [chi3Ring_one]
      | cons q qs ih =>
        intro hL
        obtain ⟨hq, hq3, hqp⟩ := hL q (by simp)
        simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
        rw [nonThreePrimeFactor1Ring_eq_chi3Ring hp3 ϖ hϖn hϖp hq hq3 hqp,
          ih (fun r hr => hL r (by simp [hr])), ← chi3Ring_mul]
    have hL_ok : ∀ q ∈ N3.primeFactorsList, q.Prime ∧ q ≠ 3 ∧ q ≠ p := by
      intro q hqm
      have hq := Nat.prime_of_mem_primeFactorsList hqm
      have hq_dvd := Nat.dvd_of_mem_primeFactorsList hqm
      exact ⟨hq, fun h3 => hN3_nd (h3 ▸ hq_dvd), fun hqp => hpN (dvd_trans (hqp ▸ hq_dvd) ⟨3 ^ e3, by rw [mul_comm]; exact hfac⟩)⟩
    rw [hlist N3.primeFactorsList hL_ok, Nat.prod_primeFactorsList hN3_ne]
  rw [hthree, hprod, ← chi3Ring_mul]
  congr 1
  conv_rhs => rw [hfac]
  push_cast; rfl

/-- Helper: quadratic character for `E_B` in the good-at-2 case (`B = 16 B₀, B₀ % 4 = 1`)
equals `jacobiSym (p : ℤ) B₀.natAbs` for every odd prime `p ∤ B₀`. -/
private lemma jacobi_good2_reciprocity {B₀ : ℤ} (hB0_mod4 : B₀ % 4 = 1)
    {p : ℕ} (_hp : p.Prime) (hp_odd : Odd p) :
    jacobiSym B₀ p = jacobiSym (p : ℤ) B₀.natAbs := by
  have hB0_odd : Odd B₀.natAbs := Nat.odd_iff.mpr (by rcases Int.natAbs_eq B₀ with h | h <;> omega)
  rcases Int.natAbs_eq B₀ with h | h
  · have hmod : B₀.natAbs % 4 = 1 := by omega
    conv_lhs => rw [h]
    exact jacobiSym.quadratic_reciprocity_one_mod_four hmod hp_odd
  · have hmod : B₀.natAbs % 4 = 3 := by omega
    conv_lhs => rw [h]
    rw [jacobiSym.neg _ hp_odd]
    rcases hp_odd with ⟨t, ht⟩
    have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases h4 with h1 | h3
    · have hc : ZMod.χ₄ p = 1 := by rw [ZMod.χ₄_nat_mod_four, h1]; decide
      rw [hc, one_mul, jacobiSym.quadratic_reciprocity_one_mod_four' hB0_odd h1]
    · have hc : ZMod.χ₄ p = -1 := by rw [ZMod.χ₄_nat_mod_four, h3]; decide
      rw [hc, jacobiSym.quadratic_reciprocity_three_mod_four hmod h3]; ring

/-- **Hecke multiplicative character for `E_B : y² = x³ + B` (`B ≠ 0`) on `QuadRing 1`:**
- When `16 ∣ B ∧ (B / 16) % 4 = 1` (good reduction at `p = 2`!): ODD conductor `M = 9 * (B / 16).natAbs`!
- Otherwise (bad additive reduction at `p = 2`): conductor `M = 36 * B.natAbs`! -/
private noncomputable def multCharB_good2 (B₀ : ℤ) (hB0 : B₀ ≠ 0) (_hB0_mod4 : B₀ % 4 = 1) :
    MultCharData 1 where
  hβ := Or.inr rfl
  M := 9 * B₀.natAbs
  hM := by have := Int.natAbs_pos.mpr hB0; omega
  ψ z :=
    if Nat.Coprime z.norm (9 * B₀.natAbs) then
      (toComplex (hβ := Or.inr rfl) (unit1 z))⁻¹ *
        ((jacobiSym (z.norm : ℤ) B₀.natAbs : ℤ) : ℂ) *
        toComplex (hβ := Or.inr rfl) (cubicNatFactor1Ring B₀.natAbs (Int.natAbs_ne_zero.mpr hB0) (prim1 z))
    else 0
  periodic z k₁ k₂ := by
    set M := 9 * B₀.natAbs
    set z' : QuadRing 1 := ⟨z.re + (M : ℤ) * k₁, z.im + (M : ℤ) * k₂⟩
    have hdiff : (z'.norm : ℤ) = (z.norm : ℤ) + (M : ℤ) *
        (2 * z.re * k₁ + (M : ℤ) * k₁ ^ 2 + z.re * k₂ + z.im * k₁ + (M : ℤ) * k₁ * k₂ +
          2 * z.im * k₂ + (M : ℤ) * k₂ ^ 2) := by
      rw [norm_cast_int (hβ := Or.inr rfl), norm_cast_int (hβ := Or.inr rfl)]
      simp only [normZ, qForm, z']; ring
    have hmodM : z'.norm % M = z.norm % M := by
      have : (z'.norm : ℤ) % (M : ℤ) = (z.norm : ℤ) % (M : ℤ) := by rw [hdiff, Int.add_mul_emod_self_left]
      omega
    have hcop_iff : Nat.Coprime z'.norm M ↔ Nat.Coprime z.norm M := by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm z'.norm, Nat.gcd_comm z.norm,
        Nat.gcd_rec M z'.norm, Nat.gcd_rec M z.norm, hmodM]
    by_cases hcop : Nat.Coprime z.norm M
    · rw [if_pos (hcop_iff.mpr hcop), if_pos hcop]
      have hu : unit1 z' = unit1 z := by
        have hEq : z' = ⟨z.re + 3 * (3 * (B₀.natAbs : ℤ) * k₁), z.im + 3 * (3 * (B₀.natAbs : ℤ) * k₂)⟩ := by
          apply QuadRing.ext <;> simp [z', M] <;> ring
        rw [hEq, unit1_periodic]
      have hjac : jacobiSym (z'.norm : ℤ) B₀.natAbs = jacobiSym (z.norm : ℤ) B₀.natAbs := by
        have hmodB : (z'.norm : ℤ) % (B₀.natAbs : ℤ) = (z.norm : ℤ) % (B₀.natAbs : ℤ) := by
          have : (z'.norm : ℤ) = (z.norm : ℤ) + (B₀.natAbs : ℤ) *
              (9 * (2 * z.re * k₁ + (M : ℤ) * k₁ ^ 2 + z.re * k₂ + z.im * k₁ + (M : ℤ) * k₁ * k₂ +
                2 * z.im * k₂ + (M : ℤ) * k₂ ^ 2)) := by
            rw [hdiff]; simp only [M]; push_cast; ring
          rw [this, Int.add_mul_emod_self_left]
        exact jacobiSym.mod_left' hmodB
      have hshift : ∃ t₁ t₂ : ℤ, prim1 z' = ⟨(prim1 z).re + (M : ℤ) * t₁, (prim1 z).im + (M : ℤ) * t₂⟩ := by
        have hsub : prim1 z' - prim1 z = (unit1 z).conj * (z' - z) := by simp only [prim1, hu]; ring
        have hdz : z' - z = ((M : ℤ) : QuadRing 1) * ⟨k₁, k₂⟩ := by
          apply QuadRing.ext <;> simp [z', QuadRing.mul_re, QuadRing.mul_im]
        set d := (unit1 z).conj * ⟨k₁, k₂⟩
        refine ⟨d.re, d.im, ?_⟩
        have h1 : prim1 z' = prim1 z + ((M : ℤ) : QuadRing 1) * d := by
          dsimp only [d]; linear_combination hsub + (unit1 z).conj * hdz
        rw [h1]; apply QuadRing.ext <;> simp [QuadRing.mul_re, QuadRing.mul_im]
      obtain ⟨t₁, t₂, hp_eq⟩ := hshift
      rw [hu, hjac, hp_eq, cubicNatFactor1Ring_periodic B₀.natAbs M (Int.natAbs_ne_zero.mpr hB0)
        (dvd_mul_right 9 _) (dvd_mul_left _ _)]
    · rw [if_neg (mt hcop_iff.mp hcop), if_neg hcop]
  map_one := by
    have hcop : Nat.Coprime (1 : QuadRing 1).norm (9 * B₀.natAbs) := by simp [QuadRing.norm_one]
    rw [if_pos hcop, unit1_of_isPrimary1 isPrimary1_one, prim1_of_isPrimary1 isPrimary1_one,
      QuadRing.norm_one, Nat.cast_one, jacobiSym.one_left,
      show (1 : QuadRing 1) = ((1 : ℤ) : QuadRing 1) by simp,
      cubicNatFactor1Ring_intCast B₀.natAbs (Int.natAbs_ne_zero.mpr hB0) (by simp)]
    simp
  map_mul z w := by
    by_cases hcop : Nat.Coprime (z * w).norm (9 * B₀.natAbs)
    · rw [norm_mul (hβ := Or.inr rfl)] at hcop
      obtain ⟨hz, hw⟩ := Nat.coprime_mul_iff_left.mp hcop
      rw [if_pos (by rw [norm_mul (hβ := Or.inr rfl)]; exact hcop), if_pos hz, if_pos hw]
      have hz3 : z.norm % 3 ≠ 0 := fun h0 =>
        Nat.prime_three.not_dvd_one ((hz.coprime_dvd_right (⟨3 * B₀.natAbs, by ring⟩ : 3 ∣ 9 * B₀.natAbs)) ▸
          Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) dvd_rfl)
      have hw3 : w.norm % 3 ≠ 0 := fun h0 =>
        Nat.prime_three.not_dvd_one ((hw.coprime_dvd_right (⟨3 * B₀.natAbs, by ring⟩ : 3 ∣ 9 * B₀.natAbs)) ▸
          Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) dvd_rfl)
      have hpzn : (prim1 z).norm = z.norm := by rw [prim1, norm_mul (hβ := Or.inr rfl), QuadRing.norm_conj, unit1_norm, one_mul]
      have hpwn : (prim1 w).norm = w.norm := by rw [prim1, norm_mul (hβ := Or.inr rfl), QuadRing.norm_conj, unit1_norm, one_mul]
      rw [unit1_mul hz3 hw3, prim1_mul hz3 hw3, norm_mul (hβ := Or.inr rfl), Nat.cast_mul, jacobiSym.mul_left,
        Int.cast_mul, cubicNatFactor1Ring_mul B₀.natAbs (Int.natAbs_ne_zero.mpr hB0)
          (isPrimary1_prim1 hz3) (isPrimary1_prim1 hw3)
          (hpzn ▸ hz.coprime_dvd_right (dvd_mul_left _ _))
          (hpwn ▸ hw.coprime_dvd_right (dvd_mul_left _ _)),
        RingHom.map_mul, RingHom.map_mul, mul_inv]
      ring
    · rw [if_neg hcop]
      rw [norm_mul (hβ := Or.inr rfl), Nat.coprime_mul_iff_left, not_and_or] at hcop
      rcases hcop with hz | hw
      · rw [if_neg hz, zero_mul]
      · rw [if_neg hw, mul_zero]
  unit_compat u hu := by
    have hcop : Nat.Coprime u.norm (9 * B₀.natAbs) := by rw [hu]; exact Nat.coprime_one_left _
    have hp1 : prim1 u = 1 := by
      rw [prim1, unit1_of_unit hu, mul_comm, QuadRing.mul_conj, ← norm_cast_int (hβ := Or.inr rfl), hu]; simp
    rw [if_pos hcop, unit1_of_unit hu, hu, Nat.cast_one, jacobiSym.one_left, hp1,
      show (1 : QuadRing 1) = ((1 : ℤ) : QuadRing 1) by simp,
      cubicNatFactor1Ring_intCast B₀.natAbs (Int.natAbs_ne_zero.mpr hB0) (by simp)]
    simp only [Int.cast_one, mul_one, map_one]
    have hne : toComplex (hβ := Or.inr rfl) u ≠ 0 := fun h0 => by
      have h0u : u = 0 := toComplex_injective (Or.inr rfl) (by rw [h0, map_zero])
      rw [h0u, QuadRing.norm_zero] at hu; exact zero_ne_one hu
    exact inv_mul_cancel₀ hne
  central_int d hcop := by
    have hd_cop : Nat.Coprime d.natAbs (9 * B₀.natAbs) := by
      have h1 : Nat.Coprime d.natAbs (discBeta 1 * (9 * B₀.natAbs)) := by
        simpa only [Int.gcd, Int.natAbs_natCast, Nat.Coprime] using hcop
      exact h1.coprime_dvd_right (dvd_mul_left _ _)
    have hdn : Nat.Coprime ((d : QuadRing 1)).norm (9 * B₀.natAbs) := by
      rw [norm_intCast (hβ := Or.inr rfl), sq]; exact hd_cop.mul_left hd_cop
    have hd3 : d % 3 ≠ 0 := fun h0 => by
      have h3 : 3 ∣ d.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (Int.dvd_of_emod_eq_zero h0))
      exact Nat.prime_three.not_dvd_one ((hd_cop.coprime_dvd_right (⟨3 * B₀.natAbs, by ring⟩ : 3 ∣ 9 * B₀.natAbs)) ▸
        Nat.dvd_gcd h3 dvd_rfl)
    have hgcdB : (d.natAbs : ℤ).gcd B₀.natAbs = 1 := by
      have h := hd_cop.coprime_dvd_right (dvd_mul_left _ _)
      simpa only [Int.gcd, Int.natAbs_natCast, Nat.Coprime] using h
    rw [if_pos hdn, unit1_intCast hd3, norm_intCast (hβ := Or.inr rfl), Nat.cast_pow,
      jacobiSym.sq_one' hgcdB]
    have hprim_int : ∃ s : ℤ, prim1 (d : QuadRing 1) = (s : QuadRing 1) ∧ s.natAbs = d.natAbs := by
      rw [prim1, unit1_intCast hd3]
      split_ifs
      · exact ⟨d, by apply QuadRing.ext <;> simp [QuadRing.conj, QuadRing.intCast_re, QuadRing.intCast_im], rfl⟩
      · exact ⟨-d, by apply QuadRing.ext <;> simp [QuadRing.conj, QuadRing.intCast_re, QuadRing.intCast_im], Int.natAbs_neg d⟩
    obtain ⟨s, hs_eq, hs_abs⟩ := hprim_int
    rw [hs_eq, cubicNatFactor1Ring_intCast B₀.natAbs (Int.natAbs_ne_zero.mpr hB0)
      (hs_abs ▸ hd_cop.coprime_dvd_right (dvd_mul_left _ _)),
      Int.cast_one, map_one, mul_one, mul_one]
    simp only [chiBeta, chiNeg3, show ¬ (1 = 0) by omega, ite_false]
    by_cases h3 : d % 3 = 1
    · rw [if_pos h3, if_pos h3, map_one, inv_one]
    · have h3' : d % 3 = 2 := by omega
      rw [if_neg h3, if_neg h3, if_pos h3', map_neg, map_one, inv_neg, inv_one]
  vanish_not_coprime z hnc := if_neg hnc

private noncomputable def multCharB_bad2 (B : ℤ) (hB : B ≠ 0) : MultCharData 1 where
  hβ := Or.inr rfl
  M := 36 * B.natAbs
  hM := by have := Int.natAbs_pos.mpr hB; omega
  ψ z :=
    if Nat.Coprime z.norm (36 * B.natAbs) then
      (toComplex (hβ := Or.inr rfl) (unit1 z))⁻¹ *
        ((jacobiSym B z.norm : ℤ) : ℂ) *
        toComplex (hβ := Or.inr rfl) (cubicNatFactor1Ring (4 * B.natAbs) (by have := Int.natAbs_pos.mpr hB; omega) (prim1 z))
    else 0
  periodic z k₁ k₂ := by
    set M := 36 * B.natAbs
    set z' : QuadRing 1 := ⟨z.re + (M : ℤ) * k₁, z.im + (M : ℤ) * k₂⟩
    have hdiff : (z'.norm : ℤ) = (z.norm : ℤ) + (M : ℤ) *
        (2 * z.re * k₁ + (M : ℤ) * k₁ ^ 2 + z.re * k₂ + z.im * k₁ + (M : ℤ) * k₁ * k₂ +
          2 * z.im * k₂ + (M : ℤ) * k₂ ^ 2) := by
      rw [norm_cast_int (hβ := Or.inr rfl), norm_cast_int (hβ := Or.inr rfl)]
      simp only [normZ, qForm, z']; ring
    have hmodM : z'.norm % M = z.norm % M := by
      have : (z'.norm : ℤ) % (M : ℤ) = (z.norm : ℤ) % (M : ℤ) := by rw [hdiff, Int.add_mul_emod_self_left]
      omega
    have hcop_iff : Nat.Coprime z'.norm M ↔ Nat.Coprime z.norm M := by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm z'.norm, Nat.gcd_comm z.norm,
        Nat.gcd_rec M z'.norm, Nat.gcd_rec M z.norm, hmodM]
    by_cases hcop : Nat.Coprime z.norm M
    · have hcop' := hcop_iff.mpr hcop
      rw [if_pos hcop', if_pos hcop]
      have hu : unit1 z' = unit1 z := by
        have hEq : z' = ⟨z.re + 3 * (12 * (B.natAbs : ℤ) * k₁), z.im + 3 * (12 * (B.natAbs : ℤ) * k₂)⟩ := by
          apply QuadRing.ext <;> simp [z', M] <;> ring
        rw [hEq, unit1_periodic]
      have hz_odd : Odd z.norm := Nat.coprime_two_right.mp (hcop.coprime_dvd_right ⟨18 * B.natAbs, by simp [M]; ring⟩)
      have hz'_odd : Odd z'.norm := Nat.coprime_two_right.mp (hcop'.coprime_dvd_right ⟨18 * B.natAbs, by simp [M]; ring⟩)
      have hjac : jacobiSym B z'.norm = jacobiSym B z.norm := by
        rw [jacobiSym.mod_right B hz'_odd, jacobiSym.mod_right B hz_odd]
        have hmod4B : z'.norm % (4 * B.natAbs) = z.norm % (4 * B.natAbs) := by
          have h4BM : 4 * B.natAbs ∣ M := ⟨9, by simp [M]; ring⟩
          rw [← Nat.mod_mod_of_dvd z'.norm h4BM, hmodM, Nat.mod_mod_of_dvd z.norm h4BM]
        rw [hmod4B]
      have hshift : ∃ t₁ t₂ : ℤ, prim1 z' = ⟨(prim1 z).re + (M : ℤ) * t₁, (prim1 z).im + (M : ℤ) * t₂⟩ := by
        have hsub : prim1 z' - prim1 z = (unit1 z).conj * (z' - z) := by simp only [prim1, hu]; ring
        have hdz : z' - z = ((M : ℤ) : QuadRing 1) * ⟨k₁, k₂⟩ := by
          apply QuadRing.ext <;> simp [z', QuadRing.mul_re, QuadRing.mul_im]
        set d := (unit1 z).conj * ⟨k₁, k₂⟩
        refine ⟨d.re, d.im, ?_⟩
        have h1 : prim1 z' = prim1 z + ((M : ℤ) : QuadRing 1) * d := by
          dsimp only [d]; linear_combination hsub + (unit1 z).conj * hdz
        rw [h1]; apply QuadRing.ext <;> simp [QuadRing.mul_re, QuadRing.mul_im]
      obtain ⟨t₁, t₂, hp_eq⟩ := hshift
      rw [hu, hjac, hp_eq, cubicNatFactor1Ring_periodic (4 * B.natAbs) M
        (by have := Int.natAbs_pos.mpr hB; omega) ⟨4 * B.natAbs, by simp [M]; ring⟩ ⟨9, by simp [M]; ring⟩]
    · rw [if_neg (mt hcop_iff.mp hcop), if_neg hcop]
  map_one := by
    have hcop : Nat.Coprime (1 : QuadRing 1).norm (36 * B.natAbs) := by simp [QuadRing.norm_one]
    rw [if_pos hcop, unit1_of_isPrimary1 isPrimary1_one, prim1_of_isPrimary1 isPrimary1_one,
      QuadRing.norm_one, jacobiSym.one_right,
      show (1 : QuadRing 1) = ((1 : ℤ) : QuadRing 1) by simp,
      cubicNatFactor1Ring_intCast (4 * B.natAbs) (by have := Int.natAbs_pos.mpr hB; omega) (by simp)]
    simp
  map_mul z w := by
    by_cases hcop : Nat.Coprime (z * w).norm (36 * B.natAbs)
    · rw [norm_mul (hβ := Or.inr rfl)] at hcop
      obtain ⟨hz, hw⟩ := Nat.coprime_mul_iff_left.mp hcop
      rw [if_pos (by rw [norm_mul (hβ := Or.inr rfl)]; exact hcop), if_pos hz, if_pos hw]
      have hz3 : z.norm % 3 ≠ 0 := fun h0 =>
        Nat.prime_three.not_dvd_one ((hz.coprime_dvd_right (⟨12 * B.natAbs, by ring⟩ : 3 ∣ 36 * B.natAbs)) ▸
          Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) dvd_rfl)
      have hw3 : w.norm % 3 ≠ 0 := fun h0 =>
        Nat.prime_three.not_dvd_one ((hw.coprime_dvd_right (⟨12 * B.natAbs, by ring⟩ : 3 ∣ 36 * B.natAbs)) ▸
          Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) dvd_rfl)
      have hpzn : (prim1 z).norm = z.norm := by rw [prim1, norm_mul (hβ := Or.inr rfl), QuadRing.norm_conj, unit1_norm, one_mul]
      have hpwn : (prim1 w).norm = w.norm := by rw [prim1, norm_mul (hβ := Or.inr rfl), QuadRing.norm_conj, unit1_norm, one_mul]
      have : NeZero z.norm := ⟨fun h0 => by rw [h0] at hz3; omega⟩
      have : NeZero w.norm := ⟨fun h0 => by rw [h0] at hw3; omega⟩
      rw [unit1_mul hz3 hw3, prim1_mul hz3 hw3, norm_mul (hβ := Or.inr rfl), jacobiSym.mul_right,
        Int.cast_mul, cubicNatFactor1Ring_mul (4 * B.natAbs) (by have := Int.natAbs_pos.mpr hB; omega)
          (isPrimary1_prim1 hz3) (isPrimary1_prim1 hw3)
          (hpzn ▸ hz.coprime_dvd_right ⟨9, by ring⟩)
          (hpwn ▸ hw.coprime_dvd_right ⟨9, by ring⟩),
        RingHom.map_mul, RingHom.map_mul, mul_inv]
      ring
    · rw [if_neg hcop]
      rw [norm_mul (hβ := Or.inr rfl), Nat.coprime_mul_iff_left, not_and_or] at hcop
      rcases hcop with hz | hw
      · rw [if_neg hz, zero_mul]
      · rw [if_neg hw, mul_zero]
  unit_compat u hu := by
    have hcop : Nat.Coprime u.norm (36 * B.natAbs) := by rw [hu]; exact Nat.coprime_one_left _
    have hp1 : prim1 u = 1 := by
      rw [prim1, unit1_of_unit hu, mul_comm, QuadRing.mul_conj, ← norm_cast_int (hβ := Or.inr rfl), hu]; simp
    rw [if_pos hcop, unit1_of_unit hu, hu, jacobiSym.one_right, hp1,
      show (1 : QuadRing 1) = ((1 : ℤ) : QuadRing 1) by simp,
      cubicNatFactor1Ring_intCast (4 * B.natAbs) (by have := Int.natAbs_pos.mpr hB; omega) (by simp)]
    simp only [Int.cast_one, mul_one, map_one]
    have hne : toComplex (hβ := Or.inr rfl) u ≠ 0 := fun h0 => by
      have h0u : u = 0 := toComplex_injective (Or.inr rfl) (by rw [h0, map_zero])
      rw [h0u, QuadRing.norm_zero] at hu; exact zero_ne_one hu
    exact inv_mul_cancel₀ hne
  central_int d hcop := by
    have hd_cop : Nat.Coprime d.natAbs (36 * B.natAbs) := by
      have h1 : Nat.Coprime d.natAbs (discBeta 1 * (36 * B.natAbs)) := by
        simpa only [Int.gcd, Int.natAbs_natCast, Nat.Coprime] using hcop
      exact h1.coprime_dvd_right (dvd_mul_left _ _)
    have hdn : Nat.Coprime ((d : QuadRing 1)).norm (36 * B.natAbs) := by
      rw [norm_intCast (hβ := Or.inr rfl), sq]; exact hd_cop.mul_left hd_cop
    have hd3 : d % 3 ≠ 0 := fun h0 => by
      have h3 : 3 ∣ d.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (Int.dvd_of_emod_eq_zero h0))
      exact Nat.prime_three.not_dvd_one ((hd_cop.coprime_dvd_right (⟨12 * B.natAbs, by ring⟩ : 3 ∣ 36 * B.natAbs)) ▸
        Nat.dvd_gcd h3 dvd_rfl)
    have hjac1 : jacobiSym B (d.natAbs ^ 2) = 1 := by
      have hd_odd : Odd d.natAbs := Nat.coprime_two_right.mp (hd_cop.coprime_dvd_right ⟨18 * B.natAbs, by ring⟩)
      have : NeZero d.natAbs := ⟨fun h0 => by rcases hd_odd with ⟨t, ht⟩; omega⟩
      rw [sq, jacobiSym.mul_right, ← sq]
      have hcopB : B.gcd d.natAbs = 1 := by
        have h := (hd_cop.coprime_dvd_right (dvd_mul_left _ _)).symm
        simpa only [Int.gcd, Int.natAbs_natCast, Nat.Coprime] using h
      exact jacobiSym.sq_one hcopB
    rw [if_pos hdn, unit1_intCast hd3, norm_intCast (hβ := Or.inr rfl), hjac1]
    have hprim_int : ∃ s : ℤ, prim1 (d : QuadRing 1) = (s : QuadRing 1) ∧ s.natAbs = d.natAbs := by
      rw [prim1, unit1_intCast hd3]
      split_ifs
      · exact ⟨d, by apply QuadRing.ext <;> simp [QuadRing.conj, QuadRing.intCast_re, QuadRing.intCast_im], rfl⟩
      · exact ⟨-d, by apply QuadRing.ext <;> simp [QuadRing.conj, QuadRing.intCast_re, QuadRing.intCast_im], Int.natAbs_neg d⟩
    obtain ⟨s, hs_eq, hs_abs⟩ := hprim_int
    rw [hs_eq, cubicNatFactor1Ring_intCast (4 * B.natAbs) (by have := Int.natAbs_pos.mpr hB; omega)
      (hs_abs ▸ hd_cop.coprime_dvd_right ⟨9, by ring⟩),
      Int.cast_one, map_one, mul_one, mul_one]
    simp only [chiBeta, chiNeg3, show ¬ (1 = 0) by omega, ite_false]
    by_cases h3 : d % 3 = 1
    · rw [if_pos h3, if_pos h3, map_one, inv_one]
    · have h3' : d % 3 = 2 := by omega
      rw [if_neg h3, if_neg h3, if_pos h3', map_neg, map_one, inv_neg, inv_one]
  vanish_not_coprime z hnc := if_neg hnc

private lemma multCharB_good2_phi_inert (B₀ : ℤ) (hB0 : B₀ ≠ 0) (hB0_mod4 : B₀ % 4 = 1)
    {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 2) (hpM : ¬ (p ∣ 9 * B₀.natAbs)) :
    (multCharB_good2 B₀ hB0 hB0_mod4).phi (p : QuadRing 1) = -(p : ℂ) := by
  have hcop : Nat.Coprime p (9 * B₀.natAbs) := hp.coprime_iff_not_dvd.mpr hpM
  have hcop_int : Int.gcd (p : ℤ) (discBeta 1 * (multCharB_good2 B₀ hB0 hB0_mod4).M : ℕ) = 1 := by
    have h3 : Nat.Coprime p 3 := hp.coprime_iff_not_dvd.mpr (fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd; omega)
    have hprod : Nat.Coprime p (discBeta 1 * (multCharB_good2 B₀ hB0 hB0_mod4).M) := by
      simpa only [discBeta, multCharB_good2] using h3.mul_right hcop
    simpa only [Int.gcd, Int.natAbs_natCast, Nat.Coprime] using hprod
  have hcast : (p : QuadRing 1) = ((p : ℤ) : QuadRing 1) := by simp
  rw [MultCharData.phi, hcast, (multCharB_good2 B₀ hB0 hB0_mod4).central_int (p : ℤ) hcop_int,
    map_intCast, Int.cast_natCast]
  simp only [chiBeta, chiNeg3, show ¬ (1 = 0) by omega, ite_false]
  rw [if_neg (by omega), if_pos (by omega)]
  ring

private lemma multCharB_bad2_phi_inert (B : ℤ) (hB : B ≠ 0)
    {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 2) (hpM : ¬ (p ∣ 36 * B.natAbs)) :
    (multCharB_bad2 B hB).phi (p : QuadRing 1) = -(p : ℂ) := by
  have hcop : Nat.Coprime p (36 * B.natAbs) := hp.coprime_iff_not_dvd.mpr hpM
  have hcop_int : Int.gcd (p : ℤ) (discBeta 1 * (multCharB_bad2 B hB).M : ℕ) = 1 := by
    have h3 : Nat.Coprime p 3 := hp.coprime_iff_not_dvd.mpr (fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd; omega)
    have hprod : Nat.Coprime p (discBeta 1 * (multCharB_bad2 B hB).M) := by
      simpa only [discBeta, multCharB_bad2] using h3.mul_right hcop
    simpa only [Int.gcd, Int.natAbs_natCast, Nat.Coprime] using hprod
  have hcast : (p : QuadRing 1) = ((p : ℤ) : QuadRing 1) := by simp
  rw [MultCharData.phi, hcast, (multCharB_bad2 B hB).central_int (p : ℤ) hcop_int,
    map_intCast, Int.cast_natCast]
  simp only [chiBeta, chiNeg3, show ¬ (1 = 0) by omega, ite_false]
  rw [if_neg (by omega), if_pos (by omega)]
  ring

private lemma multCharB_good2_phi_split (B₀ : ℤ) (hB0 : B₀ ≠ 0) (hB0_mod4 : B₀ % 4 = 1)
    {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1) (ϖ : QuadRing 1) (hϖn : ϖ.norm = p)
    (hϖp : isPrimary1 ϖ) (hpM : ¬ (p ∣ 9 * B₀.natAbs)) :
    let B := 16 * B₀
    (multCharB_good2 B₀ hB0 hB0_mod4).phi ϖ + (multCharB_good2 B₀ hB0 hB0_mod4).phi ϖ.conj =
      (-(∑ x : ZMod p, ((chi2Int p (x ^ 3 + (B : ZMod p)) : ℤ) : ℂ))) ∧
    (multCharB_good2 B₀ hB0 hB0_mod4).phi ϖ * (multCharB_good2 B₀ hB0 hB0_mod4).phi ϖ.conj = (p : ℂ) := by
  intro B
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hpB0_nat : ¬ (p ∣ B₀.natAbs) := fun hd => hpM (dvd_mul_of_dvd_right hd 9)
  have hpB : ¬ ((p : ℤ) ∣ B) := fun hd => by
    have h1 : p ∣ (16 * B₀).natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)
    rw [Int.natAbs_mul] at h1
    rcases hp.dvd_mul.mp h1 with h16 | hB0d
    · have := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 4 from h16)
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
    · exact hpB0_nat hB0d
  have hcop : Nat.Coprime ϖ.norm (9 * B₀.natAbs) := by rw [hϖn]; exact hp.coprime_iff_not_dvd.mpr hpM
  have hcop_c : Nat.Coprime ϖ.conj.norm (9 * B₀.natAbs) := by rwa [QuadRing.norm_conj]
  have hjac_eq : jacobiSym (p : ℤ) B₀.natAbs = chi2Int p (B : ZMod p) := by
    rw [← jacobi_good2_reciprocity hB0_mod4 hp hp_odd, chi2Int_cast_int, jacobiSym.legendreSym.to_jacobiSym]
    have h16 : jacobiSym (16 * B₀) p = jacobiSym B₀ p := by
      rw [show (16 : ℤ) * B₀ = 4 ^ 2 * B₀ by ring, jacobiSym.mul_left,
        jacobiSym.sq_one' (by
          have : Nat.Coprime 4 p := (hp.coprime_iff_not_dvd.mpr (fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from hd))))).symm
          simpa [Int.gcd] using this : (4 : ℤ).gcd p = 1), one_mul]
    exact h16.symm
  have hcub_eq : cubicNatFactor1Ring B₀.natAbs (Int.natAbs_ne_zero.mpr hB0) ϖ =
      chi3Ring hp hp3 ϖ hϖn (4 * (B : ZMod p)) := by
    rw [cubicNatFactor1Ring_eq_chi3Ring B₀.natAbs (Int.natAbs_ne_zero.mpr hB0) hp3 ϖ hϖn hϖp hpB0_nat]
    have h4B : (4 * (B : ZMod p)) = (4 : ZMod p) ^ 3 * (B₀ : ZMod p) := by
      simp only [B]; push_cast; ring
    have h4ne : (4 : ZMod p) ≠ 0 := by
      intro h40
      have h2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from (ZMod.natCast_eq_zero_iff 4 p).mp h40)
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
    have h4cube : chi3Ring hp hp3 ϖ hϖn ((4 : ZMod p) ^ 3) = 1 := by
      rw [pow_succ, pow_succ, pow_one, chi3Ring_mul, chi3Ring_mul]
      have hm := chi3Ring_mem_cubeUnits hp hp3 ϖ hϖn h4ne
      simp only [cubeUnitFinset, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h <;> rw [h] <;> decide
    rw [h4B, chi3Ring_mul, h4cube, one_mul]
    rcases Int.natAbs_eq B₀ with h | h
    · conv_rhs => rw [h]
      simp only [Int.cast_natCast]
    · conv_rhs => rw [h]
      rw [Int.cast_neg, Int.cast_natCast, show -(B₀.natAbs : ZMod p) = (-1) * (B₀.natAbs : ZMod p) by ring,
        chi3Ring_mul, chi3Ring_neg_one, one_mul]
  have hcop_p : Nat.Coprime p (9 * B₀.natAbs) := hϖn ▸ hcop
  have hψϖ : (multCharB_good2 B₀ hB0 hB0_mod4).ψ ϖ =
      ((chi2Int p (B : ZMod p) : ℤ) : ℂ) * chi3 hp hp3 ϖ hϖn (4 * (B : ZMod p)) := by
    simp only [multCharB_good2, hϖn, if_pos hcop_p, unit1_of_isPrimary1 hϖp, prim1_of_isPrimary1 hϖp,
      map_one, inv_one, one_mul, hjac_eq, hcub_eq]; rfl
  have hψϖc : (multCharB_good2 B₀ hB0 hB0_mod4).ψ ϖ.conj =
      ((chi2Int p (B : ZMod p) : ℤ) : ℂ) * starRingEnd ℂ (chi3 hp hp3 ϖ hϖn (4 * (B : ZMod p))) := by
    simp only [multCharB_good2, QuadRing.norm_conj, hϖn, if_pos hcop_p,
      unit1_of_isPrimary1 (isPrimary1_conj hϖp), prim1_of_isPrimary1 (isPrimary1_conj hϖp),
      map_one, inv_one, one_mul, hjac_eq]
    rw [cubicNatFactor1Ring_conj B₀.natAbs (Int.natAbs_ne_zero.mpr hB0) hϖp
      (hcop.coprime_dvd_right (dvd_mul_left _ _)), hcub_eq, toComplex_conj]; rfl
  constructor
  · rw [MultCharData.phi, MultCharData.phi, hψϖ, hψϖc]
    exact (ap_curveB_split hp3 ϖ hϖn hϖp hpB).symm
  · rw [MultCharData.phi, MultCharData.phi, hψϖ, hψϖc]
    have hB_ne : (B : ZMod p) ≠ 0 := fun h0 => hpB ((ZMod.intCast_zmod_eq_zero_iff_dvd B p).mp h0)
    have h4B_ne : 4 * (B : ZMod p) ≠ 0 := mul_ne_zero (by
      intro h40; exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from (ZMod.natCast_eq_zero_iff 4 p).mp h40)))) hB_ne
    have hc2 : ((chi2Int p (B : ZMod p) : ℤ) : ℂ) ^ 2 = 1 := by
      rw [← Int.cast_pow, chi2Int_sq_of_ne_zero p hB_ne, Int.cast_one]
    have hc3 : chi3 hp hp3 ϖ hϖn (4 * (B : ZMod p)) * starRingEnd ℂ (chi3 hp hp3 ϖ hϖn (4 * (B : ZMod p))) = 1 := by
      have hm := chi3Ring_mem_cubeUnits hp hp3 ϖ hϖn h4B_ne
      have hu : (chi3Ring hp hp3 ϖ hϖn (4 * (B : ZMod p))).norm = 1 := by
        simp only [cubeUnitFinset, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h <;> rw [h] <;> decide
      rw [chi3, ← toComplex_conj, ← RingHom.map_mul, QuadRing.mul_conj,
        ← norm_cast_int (hβ := Or.inr rfl), hu]; simp
    have hϖp_c : toComplex (hβ := Or.inr rfl) ϖ * toComplex (hβ := Or.inr rfl) ϖ.conj = (p : ℂ) := by
      rw [← RingHom.map_mul, QuadRing.mul_conj, ← norm_cast_int (hβ := Or.inr rfl), hϖn,
        map_intCast, Int.cast_natCast]
    calc ((chi2Int p (B : ZMod p) : ℤ) : ℂ) * chi3 hp hp3 ϖ hϖn (4 * (B : ZMod p)) *
            toComplex (hβ := Or.inr rfl) ϖ *
          (((chi2Int p (B : ZMod p) : ℤ) : ℂ) * starRingEnd ℂ (chi3 hp hp3 ϖ hϖn (4 * (B : ZMod p))) *
            toComplex (hβ := Or.inr rfl) ϖ.conj)
        = ((chi2Int p (B : ZMod p) : ℤ) : ℂ) ^ 2 *
          (chi3 hp hp3 ϖ hϖn (4 * (B : ZMod p)) * starRingEnd ℂ (chi3 hp hp3 ϖ hϖn (4 * (B : ZMod p)))) *
          (toComplex (hβ := Or.inr rfl) ϖ * toComplex (hβ := Or.inr rfl) ϖ.conj) := by ring
      _ = (p : ℂ) := by rw [hc2, hc3, hϖp_c, one_mul, one_mul]

private lemma multCharB_bad2_phi_split (B : ℤ) (hB : B ≠ 0)
    {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1) (ϖ : QuadRing 1) (hϖn : ϖ.norm = p)
    (hϖp : isPrimary1 ϖ) (hpM : ¬ (p ∣ 36 * B.natAbs)) :
    (multCharB_bad2 B hB).phi ϖ + (multCharB_bad2 B hB).phi ϖ.conj =
      (-(∑ x : ZMod p, ((chi2Int p (x ^ 3 + (B : ZMod p)) : ℤ) : ℂ))) ∧
    (multCharB_bad2 B hB).phi ϖ * (multCharB_bad2 B hB).phi ϖ.conj = (p : ℂ) := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hpB : ¬ ((p : ℤ) ∣ B) := fun hd => hpM (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)) 36)
  have hp4B : ¬ (p ∣ 4 * B.natAbs) := fun hd => hpM (dvd_trans hd ⟨9, by ring⟩)
  have hcop : Nat.Coprime ϖ.norm (36 * B.natAbs) := by rw [hϖn]; exact hp.coprime_iff_not_dvd.mpr hpM
  have hcop_c : Nat.Coprime ϖ.conj.norm (36 * B.natAbs) := by rwa [QuadRing.norm_conj]
  have hjac_eq : jacobiSym B p = chi2Int p (B : ZMod p) := by
    rw [chi2Int_cast_int, jacobiSym.legendreSym.to_jacobiSym]
  have hcub_eq : cubicNatFactor1Ring (4 * B.natAbs) (by have := Int.natAbs_pos.mpr hB; omega) ϖ =
      chi3Ring hp hp3 ϖ hϖn (4 * (B : ZMod p)) := by
    rw [cubicNatFactor1Ring_eq_chi3Ring (4 * B.natAbs) (by have := Int.natAbs_pos.mpr hB; omega) hp3 ϖ hϖn hϖp hp4B]
    rcases Int.natAbs_eq B with h | h
    · conv_rhs => rw [h]
      rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]
    · conv_rhs => rw [h]
      rw [Int.cast_neg, Int.cast_natCast,
        (show (4 : ZMod p) * -(B.natAbs : ZMod p) = (-1) * ((4 * B.natAbs : ℕ) : ZMod p) by push_cast; ring),
        chi3Ring_mul, chi3Ring_neg_one, one_mul]
  have hcop_p : Nat.Coprime p (36 * B.natAbs) := hϖn ▸ hcop
  have hψϖ : (multCharB_bad2 B hB).ψ ϖ =
      ((chi2Int p (B : ZMod p) : ℤ) : ℂ) * chi3 hp hp3 ϖ hϖn (4 * (B : ZMod p)) := by
    simp only [multCharB_bad2, hϖn, if_pos hcop_p, unit1_of_isPrimary1 hϖp, prim1_of_isPrimary1 hϖp,
      map_one, inv_one, one_mul, hjac_eq, hcub_eq]; rfl
  have hψϖc : (multCharB_bad2 B hB).ψ ϖ.conj =
      ((chi2Int p (B : ZMod p) : ℤ) : ℂ) * starRingEnd ℂ (chi3 hp hp3 ϖ hϖn (4 * (B : ZMod p))) := by
    simp only [multCharB_bad2, QuadRing.norm_conj, hϖn, if_pos hcop_p,
      unit1_of_isPrimary1 (isPrimary1_conj hϖp), prim1_of_isPrimary1 (isPrimary1_conj hϖp),
      map_one, inv_one, one_mul, hjac_eq]
    rw [cubicNatFactor1Ring_conj (4 * B.natAbs) (by have := Int.natAbs_pos.mpr hB; omega) hϖp
      (hcop.coprime_dvd_right ⟨9, by ring⟩), hcub_eq, toComplex_conj]; rfl
  constructor
  · rw [MultCharData.phi, MultCharData.phi, hψϖ, hψϖc]
    exact (ap_curveB_split hp3 ϖ hϖn hϖp hpB).symm
  · rw [MultCharData.phi, MultCharData.phi, hψϖ, hψϖc]
    have hB_ne : (B : ZMod p) ≠ 0 := fun h0 => hpB ((ZMod.intCast_zmod_eq_zero_iff_dvd B p).mp h0)
    have h4B_ne : 4 * (B : ZMod p) ≠ 0 := mul_ne_zero (by
      intro h40; exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from (ZMod.natCast_eq_zero_iff 4 p).mp h40)))) hB_ne
    have hc2 : ((chi2Int p (B : ZMod p) : ℤ) : ℂ) ^ 2 = 1 := by
      rw [← Int.cast_pow, chi2Int_sq_of_ne_zero p hB_ne, Int.cast_one]
    have hc3 : chi3 hp hp3 ϖ hϖn (4 * (B : ZMod p)) * starRingEnd ℂ (chi3 hp hp3 ϖ hϖn (4 * (B : ZMod p))) = 1 := by
      have hm := chi3Ring_mem_cubeUnits hp hp3 ϖ hϖn h4B_ne
      have hu : (chi3Ring hp hp3 ϖ hϖn (4 * (B : ZMod p))).norm = 1 := by
        simp only [cubeUnitFinset, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h <;> rw [h] <;> decide
      rw [chi3, ← toComplex_conj, ← RingHom.map_mul, QuadRing.mul_conj,
        ← norm_cast_int (hβ := Or.inr rfl), hu]; simp
    have hϖp_c : toComplex (hβ := Or.inr rfl) ϖ * toComplex (hβ := Or.inr rfl) ϖ.conj = (p : ℂ) := by
      rw [← RingHom.map_mul, QuadRing.mul_conj, ← norm_cast_int (hβ := Or.inr rfl), hϖn,
        map_intCast, Int.cast_natCast]
    calc ((chi2Int p (B : ZMod p) : ℤ) : ℂ) * chi3 hp hp3 ϖ hϖn (4 * (B : ZMod p)) *
            toComplex (hβ := Or.inr rfl) ϖ *
          (((chi2Int p (B : ZMod p) : ℤ) : ℂ) * starRingEnd ℂ (chi3 hp hp3 ϖ hϖn (4 * (B : ZMod p))) *
            toComplex (hβ := Or.inr rfl) ϖ.conj)
        = ((chi2Int p (B : ZMod p) : ℤ) : ℂ) ^ 2 *
          (chi3 hp hp3 ϖ hϖn (4 * (B : ZMod p)) * starRingEnd ℂ (chi3 hp hp3 ϖ hϖn (4 * (B : ZMod p)))) *
          (toComplex (hβ := Or.inr rfl) ϖ * toComplex (hβ := Or.inr rfl) ϖ.conj) := by ring
      _ = (p : ℂ) := by rw [hc2, hc3, hϖp_c, one_mul, one_mul]

end ReciprocityAndHeckeChars

/- ==========================================================================
   Section 5: Local Reduction, Euler Factors & Point Counts of `E_A`, `E_B`
   ========================================================================== -/

section LocalReduction

open IsDedekindDomain NumberField
open scoped WithZero

/- --- Part 5.1: HeightOneSpectrum (𝓞 ℚ) ↔ Rational Primes & Residue Field ≃+* ZMod p --- -/

private noncomputable def primeOfV (v : HeightOneSpectrum (𝓞 ℚ)) : ℕ :=
  (Submodule.IsPrincipal.generator (v.asIdeal.map Rat.ringOfIntegersEquiv.toRingHom)).natAbs

private lemma span_primeOfV (v : HeightOneSpectrum (𝓞 ℚ)) :
    Ideal.span {(primeOfV v : ℤ)} = v.asIdeal.map Rat.ringOfIntegersEquiv.toRingHom := by
  have hgen : Ideal.span
      {Submodule.IsPrincipal.generator (v.asIdeal.map Rat.ringOfIntegersEquiv.toRingHom)} =
      v.asIdeal.map Rat.ringOfIntegersEquiv.toRingHom :=
    Submodule.IsPrincipal.span_singleton_generator (v.asIdeal.map Rat.ringOfIntegersEquiv.toRingHom)
  have hassoc : Associated ((primeOfV v : ℤ))
      (Submodule.IsPrincipal.generator (v.asIdeal.map Rat.ringOfIntegersEquiv.toRingHom)) := by
    rw [Int.associated_iff_natAbs]
    exact Int.natAbs_natCast _
  rw [Ideal.span_singleton_eq_span_singleton.mpr hassoc, hgen]

private lemma primeOfV_prime (v : HeightOneSpectrum (𝓞 ℚ)) : (primeOfV v).Prime := by
  have hne : v.asIdeal.map Rat.ringOfIntegersEquiv.toRingHom ≠ ⊥ := by
    intro h0
    exact v.ne_bot ((Ideal.map_eq_bot_iff_of_injective Rat.ringOfIntegersEquiv.injective).mp h0)
  have hprime_ideal : (v.asIdeal.map Rat.ringOfIntegersEquiv.toRingHom).IsPrime :=
    Ideal.map_isPrime_of_equiv Rat.ringOfIntegersEquiv
  exact Int.prime_iff_natAbs_prime.mp
    (Submodule.IsPrincipal.prime_generator_of_isPrime _ hne)

private noncomputable def vOfPrime {p : ℕ} (hp : p.Prime) : HeightOneSpectrum (𝓞 ℚ) :=
  let I : Ideal (𝓞 ℚ) := (Ideal.span {(p : ℤ)}).comap Rat.ringOfIntegersEquiv.toRingHom
  { asIdeal := I
    isPrime := by
      have : (Ideal.span {(p : ℤ)}).IsPrime :=
        (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr
          (Nat.prime_iff_prime_int.mp hp)
      exact Ideal.comap_isPrime Rat.ringOfIntegersEquiv.toRingHom (Ideal.span {(p : ℤ)})
    ne_bot := by
      intro h0
      have hmem : Rat.ringOfIntegersEquiv.symm (p : ℤ) ∈ I := by
        change Rat.ringOfIntegersEquiv (Rat.ringOfIntegersEquiv.symm (p : ℤ)) ∈ Ideal.span {(p : ℤ)}
        rw [RingEquiv.apply_symm_apply]; exact Ideal.subset_span rfl
      rw [h0, Ideal.mem_bot] at hmem
      have h0p : (p : ℤ) = 0 := by
        have := congrArg Rat.ringOfIntegersEquiv hmem
        simpa using this
      exact hp.ne_zero (Int.natCast_eq_zero.mp h0p) }

private lemma primeOfV_vOfPrime {p : ℕ} (hp : p.Prime) : primeOfV (vOfPrime hp) = p := by
  have hmap : (vOfPrime hp).asIdeal.map Rat.ringOfIntegersEquiv.toRingHom = Ideal.span {(p : ℤ)} := by
    exact Ideal.map_comap_of_surjective _ Rat.ringOfIntegersEquiv.surjective _
  have hspan : Ideal.span {(primeOfV (vOfPrime hp) : ℤ)} = Ideal.span {(p : ℤ)} := by
    rw [span_primeOfV, hmap]
  have hassoc := Ideal.span_singleton_eq_span_singleton.mp hspan
  have hnat := Int.associated_iff_natAbs.mp hassoc
  simpa using hnat

private lemma primeOfV_injective : Function.Injective primeOfV := by
  intro v₁ v₂ hEq
  have hmap : v₁.asIdeal.map Rat.ringOfIntegersEquiv.toRingHom =
      v₂.asIdeal.map Rat.ringOfIntegersEquiv.toRingHom := by
    rw [← span_primeOfV, ← span_primeOfV, hEq]
  have h1 : v₁.asIdeal = v₂.asIdeal := by
    rw [← Ideal.comap_map_of_bijective Rat.ringOfIntegersEquiv.toRingHom
        Rat.ringOfIntegersEquiv.bijective (I := v₁.asIdeal),
      ← Ideal.comap_map_of_bijective Rat.ringOfIntegersEquiv.toRingHom
        Rat.ringOfIntegersEquiv.bijective (I := v₂.asIdeal), hmap]
  cases v₁; cases v₂; simpa using h1

private lemma rat_ringOfIntegersEquiv_symm_intCast (n : ℤ) :
    algebraMap (𝓞 ℚ) ℚ (Rat.ringOfIntegersEquiv.symm n) = (n : ℚ) := by
  have h1 : Rat.ringOfIntegersEquiv (n : 𝓞 ℚ) = n := map_intCast Rat.ringOfIntegersEquiv n
  have h2 : Rat.ringOfIntegersEquiv.symm n = (n : 𝓞 ℚ) := by
    apply Rat.ringOfIntegersEquiv.injective; rw [RingEquiv.apply_symm_apply, h1]
  rw [h2, map_intCast]

private lemma v_valuation_int_lt_one_iff (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℤ) :
    v.valuation ℚ (n : ℚ) < 1 ↔ ((primeOfV v : ℤ) ∣ n) := by
  have hval : v.valuation ℚ (n : ℚ) = v.intValuation (Rat.ringOfIntegersEquiv.symm n) := by
    rw [← rat_ringOfIntegersEquiv_symm_intCast n, HeightOneSpectrum.valuation_of_algebraMap]
  rw [hval, HeightOneSpectrum.intValuation_lt_one_iff_mem]
  have hmem : Rat.ringOfIntegersEquiv.symm n ∈ v.asIdeal ↔
      n ∈ v.asIdeal.map Rat.ringOfIntegersEquiv.toRingHom := by
    rw [Ideal.mem_map_iff_of_surjective Rat.ringOfIntegersEquiv.toRingHom Rat.ringOfIntegersEquiv.surjective]
    constructor
    · intro h; exact ⟨Rat.ringOfIntegersEquiv.symm n, h, RingEquiv.apply_symm_apply _ n⟩
    · rintro ⟨x, hx, hxn⟩
      have : x = Rat.ringOfIntegersEquiv.symm n := by
        apply Rat.ringOfIntegersEquiv.injective; rw [RingEquiv.apply_symm_apply]; exact hxn
      rwa [← this]
  rw [hmem, ← span_primeOfV, Ideal.mem_span_singleton]

private lemma v_valuation_int_le_one (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℤ) :
    v.valuation ℚ (n : ℚ) ≤ 1 := by
  rw [← rat_ringOfIntegersEquiv_symm_intCast n, HeightOneSpectrum.valuation_of_algebraMap]
  exact v.intValuation_le_one _

private lemma v_valuation_int_eq_one_iff (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℤ) :
    v.valuation ℚ (n : ℚ) = 1 ↔ ¬ ((primeOfV v : ℤ) ∣ n) := by
  constructor
  · intro h1 hd; exact absurd h1 (ne_of_lt ((v_valuation_int_lt_one_iff v n).mpr hd))
  · intro hnd
    exact le_antisymm (v_valuation_int_le_one v n)
      (le_of_not_gt (mt (v_valuation_int_lt_one_iff v n).mp hnd))

private lemma v_valued_coe_rat (v : HeightOneSpectrum (𝓞 ℚ)) (q : ℚ) :
    (Valued.v : Valuation (v.adicCompletion ℚ) ℤᵐ⁰) (algebraMap ℚ (v.adicCompletion ℚ) q) =
      v.valuation ℚ q :=
  HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v q

private lemma v_valuation_prime (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.valuation ℚ (primeOfV v : ℚ) = WithZero.exp (-1 : ℤ) := by
  let π₀ : 𝓞 ℚ := Rat.ringOfIntegersEquiv.symm (primeOfV v : ℤ)
  have hπ0_ne : π₀ ≠ 0 := by
    intro h0
    have := congrArg Rat.ringOfIntegersEquiv h0
    simp only [π₀, RingEquiv.apply_symm_apply, map_zero, Nat.cast_eq_zero] at this
    exact (primeOfV_prime v).ne_zero this
  have hspan : v.asIdeal = Ideal.span {π₀} := by
    have hmap : (Ideal.span {π₀}).map Rat.ringOfIntegersEquiv.toRingHom =
        Ideal.span {(primeOfV v : ℤ)} := by
      rw [Ideal.map_span, Set.image_singleton]
      simp [π₀]
    rw [← Ideal.comap_map_of_bijective Rat.ringOfIntegersEquiv.toRingHom
        Rat.ringOfIntegersEquiv.bijective (I := v.asIdeal),
      ← Ideal.comap_map_of_bijective Rat.ringOfIntegersEquiv.toRingHom
        Rat.ringOfIntegersEquiv.bijective (I := Ideal.span {π₀}),
      hmap, span_primeOfV]
  have hcast : (primeOfV v : ℚ) = algebraMap (𝓞 ℚ) ℚ π₀ := by
    have h := (rat_ringOfIntegersEquiv_symm_intCast (primeOfV v : ℤ)).symm
    simp only [Int.cast_natCast] at h
    exact h
  rw [hcast, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_singleton v hπ0_ne hspan]

private lemma valued_prime (v : HeightOneSpectrum (𝓞 ℚ)) :
    (Valued.v : Valuation (v.adicCompletion ℚ) ℤᵐ⁰) ((primeOfV v : ℕ) : v.adicCompletion ℚ) =
      WithZero.exp (-1 : ℤ) := by
  have h : ((primeOfV v : ℕ) : v.adicCompletion ℚ) =
      algebraMap ℚ (v.adicCompletion ℚ) (primeOfV v : ℚ) := by simp
  rw [h, v_valued_coe_rat, v_valuation_prime]

private lemma adicCompletion_valuation_eq_Valued (v : HeightOneSpectrum (𝓞 ℚ))
    (x : v.adicCompletion ℚ) :
    (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)).valuation
      (v.adicCompletion ℚ) x =
      (Valued.v : Valuation (v.adicCompletion ℚ) ℤᵐ⁰) x := by
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  let vD := (IsDiscreteValuationRing.maximalIdeal R).valuation K
  have hle : ∀ y : K, vD y ≤ 1 ↔ (Valued.v : Valuation K ℤᵐ⁰) y ≤ 1 := fun y => by
    constructor
    · intro h
      obtain ⟨r, rfl⟩ := IsDiscreteValuationRing.exists_lift_of_le_one h
      exact r.2
    · intro h
      exact HeightOneSpectrum.valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) (⟨y, h⟩ : R)
  have heq1 : ∀ y : K, vD y = 1 ↔ (Valued.v : Valuation K ℤᵐ⁰) y = 1 := fun y => by
    by_cases hy : y = 0
    · simp [hy]
    · have h1 : vD y = 1 ↔ vD y ≤ 1 ∧ vD y⁻¹ ≤ 1 := by
        rw [map_inv₀, inv_le_one_iff₀]
        have hne : vD y ≠ 0 := by simp [hy]
        constructor
        · intro h; exact ⟨h.le, Or.inr h.ge⟩
        · rintro ⟨hl, h0 | hg⟩
          · exact absurd (le_antisymm h0 zero_le) hne
          · exact le_antisymm hl hg
      have h2 : (Valued.v : Valuation K ℤᵐ⁰) y = 1 ↔
          (Valued.v : Valuation K ℤᵐ⁰) y ≤ 1 ∧ (Valued.v : Valuation K ℤᵐ⁰) y⁻¹ ≤ 1 := by
        rw [map_inv₀, inv_le_one_iff₀]
        have hne : (Valued.v : Valuation K ℤᵐ⁰) y ≠ 0 := by simp [hy]
        constructor
        · intro h; exact ⟨h.le, Or.inr h.ge⟩
        · rintro ⟨hl, h0 | hg⟩
          · exact absurd (le_antisymm h0 zero_le) hne
          · exact le_antisymm hl hg
      rw [h1, h2, hle y, hle y⁻¹]
  let πK : K := ((primeOfV v : ℕ) : K)
  have hπv : (Valued.v : Valuation K ℤᵐ⁰) πK = WithZero.exp (-1 : ℤ) := valued_prime v
  have hπ_le : (Valued.v : Valuation K ℤᵐ⁰) πK ≤ 1 := by
    rw [hπv, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega
  let πR : R := ⟨πK, hπ_le⟩
  have hπR_ne : πR ≠ 0 := by
    intro h0
    have hK : πK = 0 := congrArg Subtype.val h0
    rw [hK, map_zero] at hπv
    exact WithZero.exp_ne_zero hπv.symm
  have hmax : IsLocalRing.maximalIdeal R = Ideal.span {πR} := by
    ext r
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one,
      Ideal.mem_span_singleton]
    constructor
    · intro hne
      have hlt : (Valued.v : Valuation K ℤᵐ⁰) r.1 < 1 := lt_of_le_of_ne r.2 hne
      by_cases hr0 : r.1 = 0
      · exact ⟨0, Subtype.ext (by simp [hr0])⟩
      · have hrv0 : (Valued.v : Valuation K ℤᵐ⁰) r.1 ≠ 0 := by simp [hr0]
        obtain ⟨u, hu⟩ := WithZero.ne_zero_iff_exists.mp hrv0
        let k : ℤ := Multiplicative.toAdd u
        have hrk : (Valued.v : Valuation K ℤᵐ⁰) r.1 = WithZero.exp k := by
          rw [← hu]; rfl
        have hklt : k < 0 := by
          rw [hrk, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt; exact hlt
        have hq_le : (Valued.v : Valuation K ℤᵐ⁰) (r.1 / πK) ≤ 1 := by
          rw [map_div₀, hrk, hπv, ← WithZero.exp_sub, ← WithZero.exp_zero, WithZero.exp_le_exp]
          omega
        refine ⟨⟨r.1 / πK, hq_le⟩, Subtype.ext ?_⟩
        change r.1 = πK * (r.1 / πK)
        have hπK_ne : πK ≠ 0 := fun h0 => by
          rw [h0, map_zero] at hπv; exact WithZero.exp_ne_zero hπv.symm
        field_simp [hπK_ne]
    · rintro ⟨q, rfl⟩ h1
      have hmul : (Valued.v : Valuation K ℤᵐ⁰) (πR * q).1 =
          WithZero.exp (-1 : ℤ) * (Valued.v : Valuation K ℤᵐ⁰) q.1 := by
        change (Valued.v : Valuation K ℤᵐ⁰) (πK * q.1) = _
        rw [map_mul, hπv]
      rw [hmul] at h1
      have hlt : WithZero.exp (-1 : ℤ) * (Valued.v : Valuation K ℤᵐ⁰) q.1 < 1 := by
        calc WithZero.exp (-1 : ℤ) * (Valued.v : Valuation K ℤᵐ⁰) q.1
            ≤ WithZero.exp (-1 : ℤ) * 1 := mul_le_mul' le_rfl q.2
          _ = WithZero.exp (-1 : ℤ) := mul_one _
          _ < WithZero.exp (0 : ℤ) := WithZero.exp_lt_exp.mpr (by omega)
          _ = 1 := WithZero.exp_zero
      exact (ne_of_lt hlt) h1
  have hvD_π : vD πK = WithZero.exp (-1 : ℤ) := by
    have h1 : vD (algebraMap R K πR) =
        (IsDiscreteValuationRing.maximalIdeal R).intValuation πR :=
      HeightOneSpectrum.valuation_of_algebraMap _ _
    change vD (algebraMap R K πR) = _
    rw [h1]
    exact HeightOneSpectrum.intValuation_singleton (IsDiscreteValuationRing.maximalIdeal R) hπR_ne hmax
  change vD x = (Valued.v : Valuation K ℤᵐ⁰) x
  by_cases hx : x = 0
  · rw [hx, map_zero, map_zero]
  · have hxv0 : (Valued.v : Valuation K ℤᵐ⁰) x ≠ 0 := by simp [hx]
    obtain ⟨u, hu⟩ := WithZero.ne_zero_iff_exists.mp hxv0
    let k : ℤ := Multiplicative.toAdd u
    have hxk : (Valued.v : Valuation K ℤᵐ⁰) x = WithZero.exp k := by rw [← hu]; rfl
    have hπK_ne : πK ≠ 0 := fun h0 => by
      rw [h0, map_zero] at hπv; exact WithZero.exp_ne_zero hπv.symm
    let y : K := x * πK ^ k
    have hyv : (Valued.v : Valuation K ℤᵐ⁰) y = 1 := by
      dsimp only [y]
      rw [map_mul, map_zpow₀, hxk, hπv, ← WithZero.exp_zsmul, ← WithZero.exp_add]
      have : k + k • (-1 : ℤ) = 0 := by simp
      rw [this, WithZero.exp_zero]
    have hyvD : vD y = 1 := (heq1 y).mpr hyv
    have hx_eq : x = y * πK ^ (-k) := by
      dsimp only [y]
      rw [mul_assoc, ← zpow_add₀ hπK_ne, add_neg_cancel, zpow_zero, mul_one]
    conv_lhs => rw [hx_eq]
    rw [map_mul, map_zpow₀, hyvD, one_mul, hvD_π, ← WithZero.exp_zsmul, hxk]
    congr 1; simp

private lemma v_valuation_int_pow_mul_unit (v : HeightOneSpectrum (𝓞 ℚ)) (e : ℕ) (c : ℤ)
    (hc : ¬ ((primeOfV v : ℤ) ∣ c)) :
    v.valuation ℚ (((primeOfV v : ℤ) ^ e * c : ℤ) : ℚ) = WithZero.exp (-(e : ℤ)) := by
  push_cast
  rw [map_mul, map_pow, v_valuation_prime, (v_valuation_int_eq_one_iff v c).mpr hc, mul_one,
    ← WithZero.exp_nsmul]
  congr 1; simp

private lemma valued_int_pow_mul_unit (v : HeightOneSpectrum (𝓞 ℚ)) (e : ℕ) (c : ℤ)
    (hc : ¬ ((primeOfV v : ℤ) ∣ c)) :
    (Valued.v : Valuation (v.adicCompletion ℚ) ℤᵐ⁰) (((primeOfV v : ℤ) ^ e * c : ℤ) : v.adicCompletion ℚ) =
      WithZero.exp (-(e : ℤ)) := by
  have h : (((primeOfV v : ℤ) ^ e * c : ℤ) : v.adicCompletion ℚ) =
      algebraMap ℚ (v.adicCompletion ℚ) (((primeOfV v : ℤ) ^ e * c : ℤ) : ℚ) := by
    rw [map_intCast]
  rw [h, v_valued_coe_rat, v_valuation_int_pow_mul_unit v e c hc]

private lemma valued_int_eq_one_of_not_dvd (v : HeightOneSpectrum (𝓞 ℚ)) (c : ℤ)
    (hc : ¬ ((primeOfV v : ℤ) ∣ c)) :
    (Valued.v : Valuation (v.adicCompletion ℚ) ℤᵐ⁰) (c : v.adicCompletion ℚ) = 1 := by
  have h := valued_int_pow_mul_unit v 0 c hc
  simpa using h

private lemma valued_int_le_one (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℤ) :
    (Valued.v : Valuation (v.adicCompletion ℚ) ℤᵐ⁰) (n : v.adicCompletion ℚ) ≤ 1 := by
  have h : (n : v.adicCompletion ℚ) = algebraMap ℚ (v.adicCompletion ℚ) (n : ℚ) := by simp
  rw [h, v_valued_coe_rat]; exact v_valuation_int_le_one v n

private lemma exists_val_exp_of_ne_zero (v : HeightOneSpectrum (𝓞 ℚ)) {x : v.adicCompletion ℚ}
    (hx : x ≠ 0) :
    ∃ k : ℤ, (Valued.v : Valuation (v.adicCompletion ℚ) ℤᵐ⁰) x = WithZero.exp k := by
  have h0 : (Valued.v : Valuation (v.adicCompletion ℚ) ℤᵐ⁰) x ≠ 0 := by simp [hx]
  obtain ⟨u, hu⟩ := WithZero.ne_zero_iff_exists.mp h0
  exact ⟨Multiplicative.toAdd u, by rw [← hu]; rfl⟩

private lemma valued_le_exp_neg_one_of_lt_one (v : HeightOneSpectrum (𝓞 ℚ))
    {x : v.adicCompletion ℚ} (hx : (Valued.v : Valuation (v.adicCompletion ℚ) ℤᵐ⁰) x < 1) :
    (Valued.v : Valuation (v.adicCompletion ℚ) ℤᵐ⁰) x ≤ WithZero.exp (-1 : ℤ) := by
  by_cases h0 : x = 0
  · simp [h0]
  · obtain ⟨k, hk⟩ := exists_val_exp_of_ne_zero v h0
    rw [hk, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hx
    rw [hk, WithZero.exp_le_exp]; omega

/-- Canonical ring isomorphism `ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod (primeOfV v)`. -/
private noncomputable def residueFieldEquivZMod (v : HeightOneSpectrum (𝓞 ℚ)) :
    IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod (primeOfV v) := by
  set R := v.adicCompletionIntegers ℚ
  set K := v.adicCompletion ℚ
  let φ : ℤ →+* IsLocalRing.ResidueField R := (IsLocalRing.residue R).comp (Int.castRingHom R)
  have hker : RingHom.ker φ = Ideal.span {(primeOfV v : ℤ)} := by
    ext n
    rw [RingHom.mem_ker, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one,
      Ideal.mem_span_singleton]
    have hval : (Valued.v : Valuation K ℤᵐ⁰) ((Int.castRingHom R n : R) : K) =
        v.valuation ℚ (n : ℚ) := by
      have h1 : ((Int.castRingHom R n : R) : K) = algebraMap ℚ K (n : ℚ) := by
        change ((n : R) : K) = algebraMap ℚ K (n : ℚ); simp
      rw [h1, v_valued_coe_rat]
    rw [hval, v_valuation_int_eq_one_iff, not_not]
  have hsurj : Function.Surjective φ := by
    intro z
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
    have hnhds : {y : K | (Valued.v : Valuation K ℤᵐ⁰) (y - x.1) < 1} ∈ nhds x.1 := by
      rw [Valued.mem_nhds]
      refine ⟨1, fun y hy => ?_⟩
      change (Valued.v : Valuation K ℤᵐ⁰).restrict (y - x.1) < 1 at hy
      have h1 : (1 : MonoidWithZeroHom.ValueGroup₀
          (.ofClass (Valued.v : Valuation K ℤᵐ⁰))) =
          (Valued.v : Valuation K ℤᵐ⁰).restrict 1 := (map_one _).symm
      rw [h1, Valuation.restrict_lt_iff, map_one] at hy
      exact hy
    have hne : ({y : K | (Valued.v : Valuation K ℤᵐ⁰) (y - x.1) < 1} ∩
        Set.range (algebraMap ℚ K)).Nonempty :=
      mem_closure_iff_nhds.mp (HeightOneSpectrum.denseRange_algebraMap (K := ℚ) (v := v) x.1) _ hnhds
    obtain ⟨_, hclose, q, rfl⟩ := hne
    have hq_le : v.valuation ℚ q ≤ 1 := by
      rw [← v_valued_coe_rat v q]
      calc (Valued.v : Valuation K ℤᵐ⁰) (algebraMap ℚ K q)
          = (Valued.v : Valuation K ℤᵐ⁰) ((algebraMap ℚ K q - x.1) + x.1) := by rw [sub_add_cancel]
        _ ≤ max ((Valued.v : Valuation K ℤᵐ⁰) (algebraMap ℚ K q - x.1))
            ((Valued.v : Valuation K ℤᵐ⁰) x.1) := Valuation.map_add _ _ _
        _ ≤ max 1 1 := max_le_max hclose.le x.2
        _ = 1 := max_self 1
    have hp_ndvd_den : ¬ (primeOfV v ∣ q.den) := by
      intro hdvd
      have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
      have hp_ndvd_num : ¬ ((primeOfV v : ℤ) ∣ q.num) := by
        intro hnum
        have hnat : primeOfV v ∣ q.num.natAbs := Int.natCast_dvd.mp hnum
        exact (primeOfV_prime v).not_dvd_one (hcop ▸ Nat.dvd_gcd hnat hdvd)
      have hv_num : v.valuation ℚ (q.num : ℚ) = 1 :=
        (v_valuation_int_eq_one_iff v q.num).mpr hp_ndvd_num
      have hv_den : v.valuation ℚ (q.den : ℚ) < 1 := by
        have hd : ((primeOfV v : ℤ) ∣ (q.den : ℤ)) := Int.natCast_dvd_natCast.mpr hdvd
        simpa using (v_valuation_int_lt_one_iff v (q.den : ℤ)).mpr hd
      have hv_den0 : v.valuation ℚ (q.den : ℚ) ≠ 0 := by simp
      have hq_gt : 1 < v.valuation ℚ q := by
        rw [← Rat.num_div_den q, map_div₀, hv_num, one_div]
        exact (one_lt_inv₀ (zero_lt_iff.mpr hv_den0)).mpr hv_den
      exact not_lt_of_ge hq_le hq_gt
    have hcop_den : Nat.Coprime (primeOfV v) q.den :=
      (primeOfV_prime v).coprime_iff_not_dvd.mpr hp_ndvd_den
    let u : ℤ := Nat.gcdB (primeOfV v) q.den
    let w : ℤ := Nat.gcdA (primeOfV v) q.den
    have hbez : (primeOfV v : ℤ) * w + (q.den : ℤ) * u = 1 := by
      have h := Nat.gcd_eq_gcd_ab (primeOfV v) q.den
      rw [hcop_den.gcd_eq_one] at h; simpa [u, w] using h.symm
    let n : ℤ := q.num * u
    have hdiff_lt : (Valued.v : Valuation K ℤᵐ⁰) ((n : K) - algebraMap ℚ K q) < 1 := by
      have h1 : (n : K) - algebraMap ℚ K q = algebraMap ℚ K ((n : ℚ) - q) := by
        rw [map_sub, map_intCast]
      rw [h1, v_valued_coe_rat]
      have hq_eq : (n : ℚ) - q = (((q.den : ℤ) * n - q.num : ℤ) : ℚ) / (q.den : ℚ) := by
        have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
        conv_lhs => rw [← Rat.num_div_den q]
        push_cast; field_simp [hden0]
      rw [hq_eq, map_div₀]
      have hv_den1 : v.valuation ℚ (q.den : ℚ) = 1 := by
        have : ¬ ((primeOfV v : ℤ) ∣ (q.den : ℤ)) := fun h => hp_ndvd_den (Int.natCast_dvd_natCast.mp h)
        simpa using (v_valuation_int_eq_one_iff v (q.den : ℤ)).mpr this
      have hdvd_num : (primeOfV v : ℤ) ∣ (q.den : ℤ) * n - q.num :=
        ⟨-q.num * w, by dsimp only [n]; linear_combination q.num * hbez⟩
      rw [hv_den1, div_one]
      exact (v_valuation_int_lt_one_iff v _).mpr hdvd_num
    refine ⟨n, ?_⟩
    rw [RingHom.comp_apply, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
    have hlt : (Valued.v : Valuation K ℤᵐ⁰) (((Int.castRingHom R n - x : R) : K)) < 1 := by
      have hsub : (((Int.castRingHom R n - x : R) : K)) =
          ((n : K) - algebraMap ℚ K q) + (algebraMap ℚ K q - x.1) := by
        change (n : K) - x.1 = _; ring
      rw [hsub]
      calc (Valued.v : Valuation K ℤᵐ⁰) (((n : K) - algebraMap ℚ K q) + (algebraMap ℚ K q - x.1))
          ≤ max ((Valued.v : Valuation K ℤᵐ⁰) ((n : K) - algebraMap ℚ K q))
            ((Valued.v : Valuation K ℤᵐ⁰) (algebraMap ℚ K q - x.1)) := Valuation.map_add _ _ _
        _ < 1 := max_lt hdiff_lt hclose
    exact ne_of_lt hlt
  exact ((RingHom.quotientKerEquivOfSurjective hsurj).symm.trans
    (Ideal.quotientEquivAlgOfEq ℤ hker).toRingEquiv).trans
    (Int.quotientSpanNatEquivZMod (primeOfV v))

private lemma card_residueField_adicCompletion (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = primeOfV v := by
  rw [Nat.card_congr (residueFieldEquivZMod v).toEquiv]
  have : NeZero (primeOfV v) := ⟨(primeOfV_prime v).ne_zero⟩
  rw [Nat.card_eq_fintype_card, ZMod.card]

private lemma northcott_card_residueField_rat :
    Northcott (fun v : HeightOneSpectrum (𝓞 ℚ) =>
      Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) := by
  refine ⟨fun B => ?_⟩
  have hsub : {v : HeightOneSpectrum (𝓞 ℚ) |
      Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ≤ B} ⊆
      primeOfV ⁻¹' (Set.Iic B) := by
    intro v hv
    simp only [Set.mem_ofPred_eq, card_residueField_adicCompletion] at hv
    exact hv
  exact ((Set.finite_Iic B).preimage primeOfV_injective.injOn).subset hsub

/- --- Part 5.2: Extracting Prime-Power Coefficients of `W.LFunction` & Euler Factor Recurrences --- -/

private lemma ofPowerSeries_prime_pow_eq_zero {q p k : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hne : q ≠ p) (hk : 1 ≤ k) (f : PowerSeries ℤ) :
    ArithmeticFunction.ofPowerSeries q f (p ^ k) = 0 := by
  rw [ArithmeticFunction.ofPowerSeries_apply hq.one_lt, Function.extend_apply', Pi.zero_apply]
  rintro ⟨j, hj⟩
  rcases eq_or_ne j 0 with rfl | hj0
  · simp only [pow_zero] at hj
    have : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
    omega
  · have hq_dvd : q ∣ p ^ k := hj ▸ dvd_pow_self q hj0
    exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hq_dvd))

private lemma finset_prod_ofPowerSeries_prime_pow {s : Finset (HeightOneSpectrum (𝓞 ℚ))}
    {p : ℕ} (hp : p.Prime) (hv : vOfPrime hp ∈ s)
    (F : HeightOneSpectrum (𝓞 ℚ) → PowerSeries ℤ)
    (hF0 : ∀ w, (F w).constantCoeff = 1) (k : ℕ) :
    (∏ w ∈ s, ArithmeticFunction.ofPowerSeries
        (Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ))) (F w)) (p ^ k) =
      (F (vOfPrime hp)).coeff k := by
  classical
  have hsplit : (∏ w ∈ s, ArithmeticFunction.ofPowerSeries
      (Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ))) (F w)) =
      ArithmeticFunction.ofPowerSeries p (F (vOfPrime hp)) *
      ∏ w ∈ s.erase (vOfPrime hp), ArithmeticFunction.ofPowerSeries
        (Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ))) (F w) := by
    rw [← Finset.mul_prod_erase s _ hv, card_residueField_adicCompletion, primeOfV_vOfPrime hp]
  rw [hsplit, ArithmeticFunction.mul_apply]
  have hrest_zero : ∀ t : Finset (HeightOneSpectrum (𝓞 ℚ)), vOfPrime hp ∉ t →
      ∀ j : ℕ, 1 ≤ j →
      (∏ w ∈ t, ArithmeticFunction.ofPowerSeries
        (Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ))) (F w)) (p ^ j) = 0 := by
    intro t ht
    induction t using Finset.induction_on with
    | empty =>
      intro j hj
      rw [Finset.prod_empty, ArithmeticFunction.one_apply_ne]
      have : 1 < p ^ j := one_lt_pow₀ hp.one_lt (by omega)
      omega
    | insert a u ha ih =>
      intro j hj
      have hv_ne : a ≠ vOfPrime hp := fun h => ht (h ▸ Finset.mem_insert_self a u)
      have hv_u : vOfPrime hp ∉ u := fun h => ht (Finset.mem_insert_of_mem h)
      have hpa_ne : primeOfV a ≠ p := fun h => hv_ne (primeOfV_injective (h.trans (primeOfV_vOfPrime hp).symm))
      rw [Finset.prod_insert ha, ArithmeticFunction.mul_apply]
      refine Finset.sum_eq_zero fun d hd => ?_
      rw [Nat.mem_divisorsAntidiagonal] at hd
      obtain ⟨i₁, -, hd1⟩ := (Nat.dvd_prime_pow hp).mp ⟨d.2, hd.1.symm⟩
      obtain ⟨i₂, -, hd2⟩ := (Nat.dvd_prime_pow hp).mp ⟨d.1, by rw [mul_comm]; exact hd.1.symm⟩
      have hsum : i₁ + i₂ = j := by
        have hpow : p ^ (i₁ + i₂) = p ^ j := by rw [pow_add, ← hd1, ← hd2, hd.1]
        exact Nat.pow_right_injective hp.one_lt hpow
      by_cases hi1 : 1 ≤ i₁
      · rw [hd1, card_residueField_adicCompletion,
          ofPowerSeries_prime_pow_eq_zero (primeOfV_prime a) hp hpa_ne hi1, zero_mul]
      · have hi2 : 1 ≤ i₂ := by omega
        rw [hd2, ih hv_u i₂ hi2, mul_zero]
  have hrest_one : ∀ t : Finset (HeightOneSpectrum (𝓞 ℚ)),
      (∏ w ∈ t, ArithmeticFunction.ofPowerSeries
        (Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ))) (F w)) 1 = 1 := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a u ha ih =>
      rw [Finset.prod_insert ha, ArithmeticFunction.mul_apply, Nat.divisorsAntidiagonal_one,
        Finset.sum_singleton, ArithmeticFunction.ofPowerSeries_apply_one, hF0 a, ih, mul_one]
  rw [Finset.sum_eq_single (p ^ k, 1)]
  · rw [ArithmeticFunction.ofPowerSeries_apply_pow hp.one_lt, hrest_one, mul_one]
  · intro d hd hne
    rw [Nat.mem_divisorsAntidiagonal] at hd
    obtain ⟨i₂, -, hd2⟩ := (Nat.dvd_prime_pow hp).mp ⟨d.1, by rw [mul_comm]; exact hd.1.symm⟩
    have hi2_pos : 1 ≤ i₂ := by
      by_contra h0
      have h0' : i₂ = 0 := by omega
      rw [h0', pow_zero] at hd2
      rw [hd2, mul_one] at hd
      exact hne (Prod.ext hd.1 hd2)
    rw [hd2, hrest_zero _ (Finset.notMem_erase _ _) i₂ hi2_pos, mul_zero]
  · intro hnot
    exfalso; exact hnot (Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one _, (pow_pos hp.pos k).ne'⟩)

private lemma LFunction_prime_pow_eq_localPowerSeries (W : WeierstrassCurve ℚ)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    W.LFunction (p ^ k) =
      ((W.baseChange ((vOfPrime hp).adicCompletion ℚ)).localPowerSeries
        ((vOfPrime hp).adicCompletionIntegers ℚ)).coeff k := by
  let q : HeightOneSpectrum (𝓞 ℚ) → ℕ :=
    fun w => Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ))
  let F : HeightOneSpectrum (𝓞 ℚ) → PowerSeries ℤ :=
    fun w => (W.baseChange (w.adicCompletion ℚ)).localPowerSeries (w.adicCompletionIntegers ℚ)
  have hF0 : ∀ w, (F w).constantCoeff = 1 := fun w => by
    dsimp only [F, WeierstrassCurve.localPowerSeries]
    simp [PowerSeries.constantCoeff_invOfUnit]
  have hev := @ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries _ ℤ _ q
    northcott_card_residueField_rat F hF0 (p ^ k)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨s₀, hs₀⟩ := hev
  classical
  let s : Finset (HeightOneSpectrum (𝓞 ℚ)) := insert (vOfPrime hp) s₀
  have h1 := hs₀ s (Finset.subset_insert _ _)
  have h2 : W.LFunction (p ^ k) =
      ArithmeticFunction.eulerProduct (fun w => ArithmeticFunction.ofPowerSeries (q w) (F w)) (p ^ k) := rfl
  rw [h2, ← h1]
  exact finset_prod_ofPowerSeries_prime_pow hp (Finset.mem_insert_self _ _) F hF0 k

/-- Recurrence for `PowerSeries.invOfUnit (1 - C a * X + C q * X ^ 2) 1` directly from `P * f = 1`. -/
private lemma invOfUnit_quad_coeff_rec (a q : ℤ) :
    let P : Polynomial ℤ := 1 - Polynomial.C a * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2
    let f : PowerSeries ℤ := PowerSeries.invOfUnit (P : PowerSeries ℤ) 1
    f.coeff 0 = 1 ∧ f.coeff 1 = a ∧
      ∀ k : ℕ, f.coeff (k + 2) = a * f.coeff (k + 1) - q * f.coeff k := by
  intro P f
  have hP_eq : (P : PowerSeries ℤ) =
      1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2 := by
    dsimp only [P]
    simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow]
  have hP0 : PowerSeries.constantCoeff (P : PowerSeries ℤ) = (1 : ℤˣ) := by
    rw [hP_eq]; simp
  have hmul : (P : PowerSeries ℤ) * f = 1 := PowerSeries.mul_invOfUnit _ 1 hP0
  have hexp : f - PowerSeries.C a * (PowerSeries.X * f) +
      PowerSeries.C q * (PowerSeries.X * (PowerSeries.X * f)) = 1 := by
    calc f - PowerSeries.C a * (PowerSeries.X * f) +
          PowerSeries.C q * (PowerSeries.X * (PowerSeries.X * f))
        = (1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2) * f := by ring
      _ = 1 := by rw [← hP_eq, hmul]
  have hc0 : f.coeff 0 = 1 := by
    have := congrArg (PowerSeries.coeff 0) hexp
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul,
      mul_zero, sub_zero, add_zero, PowerSeries.coeff_one, ite_true] at this
    exact this
  have hc1 : f.coeff 1 = a := by
    have := congrArg (PowerSeries.coeff 1) hexp
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_zero_X_mul, hc0, mul_one, mul_zero, add_zero, PowerSeries.coeff_one,
      Nat.one_ne_zero, ite_false] at this
    omega
  refine ⟨hc0, hc1, fun k => ?_⟩
  have := congrArg (PowerSeries.coeff (k + 2)) hexp
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_one, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ite_false] at this
  omega

private lemma invOfUnit_one_coeff {k : ℕ} (hk : 1 ≤ k) :
    (PowerSeries.invOfUnit ((1 : Polynomial ℤ) : PowerSeries ℤ) 1).coeff k = 0 := by
  have h1 : PowerSeries.invOfUnit ((1 : Polynomial ℤ) : PowerSeries ℤ) 1 = 1 := by
    have hmul := PowerSeries.mul_invOfUnit ((1 : Polynomial ℤ) : PowerSeries ℤ) 1 (by simp)
    simpa using hmul
  rw [h1, PowerSeries.coeff_one, if_neg (by omega)]

private lemma invOfUnit_quad_zero_coeff (q : ℤ) (k : ℕ) :
    ((PowerSeries.invOfUnit
      ((1 - Polynomial.C 0 * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2 : Polynomial ℤ) :
        PowerSeries ℤ) 1).coeff k : ℂ) =
      if Even k then (-(q : ℂ)) ^ (k / 2) else 0 := by
  obtain ⟨hc0, hc1, hrec⟩ := invOfUnit_quad_coeff_rec 0 q
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => rw [hc0]; simp
    | 1 => rw [hc1]; simp
    | m + 2 =>
      have hm := hrec m
      simp only [zero_mul, zero_sub] at hm
      have hcast : ((PowerSeries.invOfUnit
          ((1 - Polynomial.C 0 * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2 : Polynomial ℤ) :
            PowerSeries ℤ) 1).coeff (m + 2) : ℂ) =
          -(q : ℂ) * ((PowerSeries.invOfUnit
            ((1 - Polynomial.C 0 * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2 : Polynomial ℤ) :
              PowerSeries ℤ) 1).coeff m : ℂ) := by
        rw [hm]; push_cast; ring
      rw [hcast, ih m (by omega)]
      by_cases hev : Even m
      · have hev2 : Even (m + 2) := by obtain ⟨t, ht⟩ := hev; exact ⟨t + 1, by omega⟩
        rw [if_pos hev, if_pos hev2, show (m + 2) / 2 = m / 2 + 1 by omega, pow_succ']
      · have hnev2 : ¬ Even (m + 2) := fun ⟨t, ht⟩ => hev ⟨t - 1, by omega⟩
        rw [if_neg hev, if_neg hnev2, mul_zero]

private lemma invOfUnit_quad_eq_geom (a q : ℤ) (α β : ℂ)
    (hsum : α + β = (a : ℂ)) (hprod : α * β = (q : ℂ)) (k : ℕ) :
    ((PowerSeries.invOfUnit
      ((1 - Polynomial.C a * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2 : Polynomial ℤ) :
        PowerSeries ℤ) 1).coeff k : ℂ) =
      ∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k - j) := by
  obtain ⟨hc0, hc1, hrec⟩ := invOfUnit_quad_coeff_rec a q
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => rw [hc0]; simp
    | 1 =>
      rw [hc1, Finset.sum_range_succ, Finset.sum_range_one]
      simp [add_comm, hsum]
    | m + 2 =>
      have hm := hrec m
      have hcast : ((PowerSeries.invOfUnit
          ((1 - Polynomial.C a * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2 : Polynomial ℤ) :
            PowerSeries ℤ) 1).coeff (m + 2) : ℂ) =
          (a : ℂ) * ((PowerSeries.invOfUnit
            ((1 - Polynomial.C a * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2 : Polynomial ℤ) :
              PowerSeries ℤ) 1).coeff (m + 1) : ℂ) -
          (q : ℂ) * ((PowerSeries.invOfUnit
            ((1 - Polynomial.C a * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2 : Polynomial ℤ) :
              PowerSeries ℤ) 1).coeff m : ℂ) := by
        exact_mod_cast hm
      rw [hcast, ih (m + 1) (by omega), ih m (by omega), ← hsum, ← hprod,
        ← QuadRing.geom_sum_recurrence α β m]

/- --- Part 5.3: Power-Free Scaling & Bad-Prime Additive Reduction --- -/

/-- Every nonzero integer `n` can be written as `d^k * m` with `d ≥ 1` and `m` `k`-th-power-free. -/
private lemma exists_pow_free_int {k : ℕ} (hk : 2 ≤ k) (n : ℤ) (hn : n ≠ 0) :
    ∃ (d : ℕ) (m : ℤ), 0 < d ∧ n = (d : ℤ) ^ k * m ∧ m ≠ 0 ∧
      ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ k ∣ m) := by
  suffices h : ∀ N : ℕ, ∀ n : ℤ, n.natAbs = N → n ≠ 0 →
      ∃ (d : ℕ) (m : ℤ), 0 < d ∧ n = (d : ℤ) ^ k * m ∧ m ≠ 0 ∧
        ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ k ∣ m) from h n.natAbs n rfl hn
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro n hN hn
    by_cases hpf : ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ k ∣ n)
    · exact ⟨1, n, one_pos, by simp, hn, hpf⟩
    · push Not at hpf
      obtain ⟨p, hp, q, hq⟩ := hpf
      have hq0 : q ≠ 0 := by rintro rfl; simp at hq; exact hn hq
      have hq_abs : q.natAbs < N := by
        have habs : N = p ^ k * q.natAbs := by
          rw [← hN, hq, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
        have hpk : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
        have hqpos : 0 < q.natAbs := Int.natAbs_pos.mpr hq0
        nlinarith
      obtain ⟨d, m, hd, rfl, hm0, hmpf⟩ := ih q.natAbs hq_abs q rfl hq0
      refine ⟨p * d, m, mul_pos hp.pos hd, ?_, hm0, hmpf⟩
      rw [hq, Nat.cast_mul, mul_pow, mul_assoc]

/-- Factor a nonzero integer `n` at a prime `p` as `n = p^e * c` with `p ∤ c`. -/
private lemma exists_prime_pow_factor_int {p : ℕ} (hp : p.Prime) {n : ℤ} (hn : n ≠ 0) :
    ∃ (e : ℕ) (c : ℤ), n = (p : ℤ) ^ e * c ∧ ¬ ((p : ℤ) ∣ c) := by
  suffices h : ∀ N : ℕ, ∀ n : ℤ, n.natAbs = N → n ≠ 0 →
      ∃ (e : ℕ) (c : ℤ), n = (p : ℤ) ^ e * c ∧ ¬ ((p : ℤ) ∣ c) from h n.natAbs n rfl hn
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro n hN hn
    by_cases hdvd : (p : ℤ) ∣ n
    · obtain ⟨q, hq⟩ := hdvd
      have hq0 : q ≠ 0 := by rintro rfl; simp at hq; exact hn hq
      have hq_abs : q.natAbs < N := by
        have habs : N = p * q.natAbs := by
          rw [← hN, hq, Int.natAbs_mul, Int.natAbs_natCast]
        nlinarith [hp.two_le, Int.natAbs_pos.mpr hq0]
      obtain ⟨e, c, rfl, hc⟩ := ih q.natAbs hq_abs q rfl hq0
      exact ⟨e + 1, c, by rw [hq, pow_succ']; ring, hc⟩
    · exact ⟨0, n, by simp, hdvd⟩

private lemma localPolynomial_eq_one_of_not_good_not_mult
    {v : HeightOneSpectrum (𝓞 ℚ)} (W : WeierstrassCurve (v.adicCompletion ℚ))
    (hng : ¬ (W.minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ))
    (hnm : ¬ (W.minimal (v.adicCompletionIntegers ℚ)).HasMultiplicativeReduction (v.adicCompletionIntegers ℚ)) :
    W.localPolynomial (v.adicCompletionIntegers ℚ) = 1 := by
  have hns : ¬ (W.minimal (v.adicCompletionIntegers ℚ)).HasSplitMultiplicativeReduction
      (v.adicCompletionIntegers ℚ) := fun h => hnm h.toHasMultiplicativeReduction
  simp only [WeierstrassCurve.localPolynomial, if_neg hng, if_neg hns, if_neg hnm]

/-- Any Weierstrass curve over `ℚ_v` isomorphic to `y² = x³ + A x` (`A` 4th-power-free)
has additive reduction (`localPolynomial = 1`) at every prime `p ∣ 8 * |A|`. -/
private lemma curveA_additive_at_bad (v : HeightOneSpectrum (𝓞 ℚ))
    (A : ℤ) (hA : A ≠ 0) (hApf : ∀ q : ℕ, q.Prime → ¬ ((q : ℤ) ^ 4 ∣ A))
    (hbad : primeOfV v ∣ 8 * A.natAbs)
    (W : WeierstrassCurve (v.adicCompletion ℚ))
    (C_iso : WeierstrassCurve.VariableChange (v.adicCompletion ℚ))
    (hiso : C_iso • W = (WeierstrassCurve.mk 0 0 0 (A : ℚ) 0).baseChange (v.adicCompletion ℚ)) :
    W.localPolynomial (v.adicCompletionIntegers ℚ) = 1 := by
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  let W₀ : WeierstrassCurve K := (WeierstrassCurve.mk 0 0 0 (A : ℚ) 0).baseChange K
  let W' : WeierstrassCurve K := W.minimal R
  have hW'_int : W'.IsIntegral R := inferInstance
  let C : WeierstrassCurve.VariableChange K := (W.exists_isMinimal R).choose * C_iso⁻¹
  have hCW : W' = C • W₀ := by
    dsimp only [W', C, W₀, WeierstrassCurve.minimal]
    rw [← hiso, mul_smul, inv_smul_smul]
  have hW0_a : W₀.a₁ = 0 ∧ W₀.a₂ = 0 ∧ W₀.a₃ = 0 ∧ W₀.a₄ = (A : K) ∧ W₀.a₆ = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [W₀, WeierstrassCurve.baseChange]
  have hW0_Δ : W₀.Δ = ((-64 : ℤ) : K) * (A : K) ^ 3 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, hW0_a.1, hW0_a.2.1, hW0_a.2.2.1,
      hW0_a.2.2.2.1, hW0_a.2.2.2.2]
    push_cast; ring
  have hW0_c4 : W₀.c₄ = ((-48 : ℤ) : K) * (A : K) := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      hW0_a.1, hW0_a.2.1, hW0_a.2.2.1, hW0_a.2.2.2.1]
    push_cast; ring
  have hc4_cube : W'.c₄ ^ 3 = (1728 : K) * W'.Δ := by
    rw [hCW, WeierstrassCurve.variableChange_c₄, WeierstrassCurve.variableChange_Δ,
      hW0_c4, hW0_Δ]
    push_cast; ring
  have hVal_coeff : (Valued.v : Valuation K ℤᵐ⁰) W'.a₁ ≤ 1 ∧
      (Valued.v : Valuation K ℤᵐ⁰) W'.a₂ ≤ 1 ∧
      (Valued.v : Valuation K ℤᵐ⁰) W'.a₃ ≤ 1 ∧
      (Valued.v : Valuation K ℤᵐ⁰) W'.a₄ ≤ 1 ∧
      (Valued.v : Valuation K ℤᵐ⁰) W'.a₆ ≤ 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [← WeierstrassCurve.integralModel_a₁_eq R W']; exact (W'.integralModel R).a₁.2
    · rw [← WeierstrassCurve.integralModel_a₂_eq R W']; exact (W'.integralModel R).a₂.2
    · rw [← WeierstrassCurve.integralModel_a₃_eq R W']; exact (W'.integralModel R).a₃.2
    · rw [← WeierstrassCurve.integralModel_a₄_eq R W']; exact (W'.integralModel R).a₄.2
    · rw [← WeierstrassCurve.integralModel_a₆_eq R W']; exact (W'.integralModel R).a₆.2
  have hΔ_le : (Valued.v : Valuation K ℤᵐ⁰) W'.Δ ≤ 1 := by
    rw [← WeierstrassCurve.integralModel_Δ_eq R W']; exact (W'.integralModel R).Δ.2
  have hΔ_ne_one : (Valued.v : Valuation K ℤᵐ⁰) W'.Δ ≠ 1 := by
    intro hΔ1
    obtain ⟨ku, hku⟩ := exists_val_exp_of_ne_zero v C.u.ne_zero
    have hku_inv : (Valued.v : Valuation K ℤᵐ⁰) ((C.u⁻¹ : Kˣ) : K) = WithZero.exp (-ku) := by
      rw [Units.val_inv_eq_inv_val, map_inv₀, hku, WithZero.exp_neg]
    have hp := primeOfV_prime v
    obtain ⟨e, c, hA_eq, hc_ndvd⟩ := exists_prime_pow_factor_int hp hA
    have he4 : e < 4 := by
      by_contra hge
      exact hApf (primeOfV v) hp ⟨(primeOfV v : ℤ) ^ (e - 4) * c, by
        rw [hA_eq, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega)]⟩
    have hvA : (Valued.v : Valuation K ℤᵐ⁰) (A : K) = WithZero.exp (-(e : ℤ)) := by
      rw [hA_eq]; exact valued_int_pow_mul_unit v e c hc_ndvd
    by_cases hp2 : primeOfV v = 2
    · have hv64 : (Valued.v : Valuation K ℤᵐ⁰) ((-64 : ℤ) : K) = WithZero.exp (-6 : ℤ) := by
        have h := valued_int_pow_mul_unit v 6 (-1) (by rw [hp2]; omega)
        rw [hp2] at h; simpa using h
      have hΔ_val : (Valued.v : Valuation K ℤᵐ⁰) W'.Δ =
          WithZero.exp (-12 * ku - 6 - 3 * (e : ℤ)) := by
        rw [hCW, WeierstrassCurve.variableChange_Δ, hW0_Δ, map_mul, map_mul, map_pow, map_pow,
          hku_inv, hv64, hvA, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul,
          ← WithZero.exp_add, ← WithZero.exp_add]
        congr 1; simp; ring
      rw [hΔ_val, ← WithZero.exp_zero, WithZero.exp_inj] at hΔ1
      have he2 : e = 2 := by omega
      have hku1 : ku = -1 := by omega
      have hv2 : (Valued.v : Valuation K ℤᵐ⁰) (2 : K) = WithZero.exp (-1 : ℤ) := by
        have h := valued_prime v; rw [hp2] at h; simpa using h
      have hv3 : (Valued.v : Valuation K ℤᵐ⁰) (3 : K) = 1 := by
        simpa using valued_int_eq_one_of_not_dvd v 3 (by rw [hp2]; omega)
      have hvu : (Valued.v : Valuation K ℤᵐ⁰) (C.u : K) = WithZero.exp (-1 : ℤ) := by rw [hku, hku1]
      have hvu_inv : (Valued.v : Valuation K ℤᵐ⁰) ((C.u⁻¹ : Kˣ) : K) = WithZero.exp (1 : ℤ) := by
        rw [hku_inv, hku1]; simp
      have ha1 := hVal_coeff.1
      have ha2 := hVal_coeff.2.1
      have ha3 := hVal_coeff.2.2.1
      have ha4 := hVal_coeff.2.2.2.1
      rw [hCW, WeierstrassCurve.variableChange_a₁, hW0_a.1, zero_add, map_mul, hvu_inv] at ha1
      rw [hCW, WeierstrassCurve.variableChange_a₂, hW0_a.2.1, hW0_a.1, mul_zero, sub_zero, zero_add,
        map_mul, map_pow, hvu_inv, ← WithZero.exp_nsmul] at ha2
      rw [hCW, WeierstrassCurve.variableChange_a₃, hW0_a.2.2.1, hW0_a.1, mul_zero, add_zero, zero_add,
        map_mul, map_pow, hvu_inv, ← WithZero.exp_nsmul] at ha3
      rw [hCW, WeierstrassCurve.variableChange_a₄, hW0_a.2.2.2.1, hW0_a.2.2.1, hW0_a.2.1, hW0_a.1,
        mul_zero, sub_zero, mul_zero, add_zero, mul_zero, sub_zero,
        map_mul, map_pow, hvu_inv, ← WithZero.exp_nsmul] at ha4
      have hvs : (Valued.v : Valuation K ℤᵐ⁰) C.s ≤ 1 := by
        rw [map_mul, hv2, ← mul_assoc, ← WithZero.exp_add] at ha1
        simpa using ha1
      have hvt : (Valued.v : Valuation K ℤᵐ⁰) C.t ≤ WithZero.exp (-2 : ℤ) := by
        rw [map_mul, hv2, ← mul_assoc, ← WithZero.exp_add] at ha3
        have h1 : WithZero.exp (2 : ℤ) * (Valued.v : Valuation K ℤᵐ⁰) C.t ≤ 1 := by
          simpa using ha3
        calc (Valued.v : Valuation K ℤᵐ⁰) C.t
            = WithZero.exp (-2 : ℤ) * (WithZero.exp (2 : ℤ) * (Valued.v : Valuation K ℤᵐ⁰) C.t) := by
                rw [← mul_assoc, ← WithZero.exp_add]; simp
          _ ≤ WithZero.exp (-2 : ℤ) * 1 := mul_le_mul' le_rfl h1
          _ = WithZero.exp (-2 : ℤ) := mul_one _
      have h3r_s2 : (Valued.v : Valuation K ℤᵐ⁰) (3 * C.r - C.s ^ 2) ≤ WithZero.exp (-2 : ℤ) := by
        have h1 : WithZero.exp (2 : ℤ) * (Valued.v : Valuation K ℤᵐ⁰) (3 * C.r - C.s ^ 2) ≤ 1 := by
          simpa using ha2
        calc (Valued.v : Valuation K ℤᵐ⁰) (3 * C.r - C.s ^ 2)
            = WithZero.exp (-2 : ℤ) * (WithZero.exp (2 : ℤ) *
                (Valued.v : Valuation K ℤᵐ⁰) (3 * C.r - C.s ^ 2)) := by
                rw [← mul_assoc, ← WithZero.exp_add]; simp
          _ ≤ WithZero.exp (-2 : ℤ) * 1 := mul_le_mul' le_rfl h1
          _ = WithZero.exp (-2 : ℤ) := mul_one _
      have hA_3r2_2st : (Valued.v : Valuation K ℤᵐ⁰) ((A : K) + 3 * C.r ^ 2 - 2 * C.s * C.t) ≤
          WithZero.exp (-4 : ℤ) := by
        have h1 : WithZero.exp (4 : ℤ) *
            (Valued.v : Valuation K ℤᵐ⁰) ((A : K) + 3 * C.r ^ 2 - 2 * C.s * C.t) ≤ 1 := by
          simpa using ha4
        calc (Valued.v : Valuation K ℤᵐ⁰) ((A : K) + 3 * C.r ^ 2 - 2 * C.s * C.t)
            = WithZero.exp (-4 : ℤ) * (WithZero.exp (4 : ℤ) *
                (Valued.v : Valuation K ℤᵐ⁰) ((A : K) + 3 * C.r ^ 2 - 2 * C.s * C.t)) := by
                rw [← mul_assoc, ← WithZero.exp_add]; simp
          _ ≤ WithZero.exp (-4 : ℤ) * 1 := mul_le_mul' le_rfl h1
          _ = WithZero.exp (-4 : ℤ) := mul_one _
      have h2st : (Valued.v : Valuation K ℤᵐ⁰) (2 * C.s * C.t) ≤ WithZero.exp (-3 : ℤ) := by
        rw [map_mul, map_mul, hv2]
        calc WithZero.exp (-1 : ℤ) * (Valued.v : Valuation K ℤᵐ⁰) C.s * (Valued.v : Valuation K ℤᵐ⁰) C.t
            ≤ WithZero.exp (-1 : ℤ) * 1 * WithZero.exp (-2 : ℤ) :=
              mul_le_mul' (mul_le_mul' le_rfl hvs) hvt
          _ = WithZero.exp (-3 : ℤ) := by rw [mul_one, ← WithZero.exp_add]; norm_num
      have hA_3r2 : (Valued.v : Valuation K ℤᵐ⁰) ((A : K) + 3 * C.r ^ 2) ≤ WithZero.exp (-3 : ℤ) := by
        have heq : (A : K) + 3 * C.r ^ 2 = ((A : K) + 3 * C.r ^ 2 - 2 * C.s * C.t) + 2 * C.s * C.t := by ring
        rw [heq]
        calc (Valued.v : Valuation K ℤᵐ⁰) (((A : K) + 3 * C.r ^ 2 - 2 * C.s * C.t) + 2 * C.s * C.t)
            ≤ max ((Valued.v : Valuation K ℤᵐ⁰) ((A : K) + 3 * C.r ^ 2 - 2 * C.s * C.t))
                ((Valued.v : Valuation K ℤᵐ⁰) (2 * C.s * C.t)) := Valuation.map_add _ _ _
          _ ≤ max (WithZero.exp (-4 : ℤ)) (WithZero.exp (-3 : ℤ)) := max_le_max hA_3r2_2st h2st
          _ = WithZero.exp (-3 : ℤ) := max_eq_right (WithZero.exp_le_exp.mpr (by omega))
      have hvA2 : (Valued.v : Valuation K ℤᵐ⁰) (A : K) = WithZero.exp (-2 : ℤ) := by
        rw [hvA, he2]; simp
      by_cases hvs1 : (Valued.v : Valuation K ℤᵐ⁰) C.s = 1
      · have hvr1 : (Valued.v : Valuation K ℤᵐ⁰) C.r = 1 := by
          have h3r : (Valued.v : Valuation K ℤᵐ⁰) (3 * C.r) = 1 := by
            have heq : 3 * C.r = (3 * C.r - C.s ^ 2) + C.s ^ 2 := by ring
            rw [heq, Valuation.map_add_eq_of_lt_right]
            · rw [map_pow, hvs1, one_pow]
            · rw [map_pow, hvs1, one_pow]
              exact lt_of_le_of_lt h3r_s2 (by rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by omega))
          rw [map_mul, hv3, one_mul] at h3r; exact h3r
        have hsum1 : (Valued.v : Valuation K ℤᵐ⁰) ((A : K) + 3 * C.r ^ 2) = 1 := by
          rw [Valuation.map_add_eq_of_lt_right]
          · rw [map_mul, hv3, map_pow, hvr1, one_pow, one_mul]
          · rw [hvA2, map_mul, hv3, map_pow, hvr1, one_pow, one_mul, ← WithZero.exp_zero]
            exact WithZero.exp_lt_exp.mpr (by omega)
        rw [hsum1, ← WithZero.exp_zero, WithZero.exp_le_exp] at hA_3r2; omega
      · have hvs_le : (Valued.v : Valuation K ℤᵐ⁰) C.s ≤ WithZero.exp (-1 : ℤ) :=
          valued_le_exp_neg_one_of_lt_one v (lt_of_le_of_ne hvs hvs1)
        have hvs2 : (Valued.v : Valuation K ℤᵐ⁰) (C.s ^ 2) ≤ WithZero.exp (-2 : ℤ) := by
          rw [map_pow]
          calc (Valued.v : Valuation K ℤᵐ⁰) C.s ^ 2
              ≤ WithZero.exp (-1 : ℤ) ^ 2 := pow_le_pow_left' hvs_le 2
            _ = WithZero.exp (-2 : ℤ) := by rw [← WithZero.exp_nsmul]; norm_num
        have hvr_le : (Valued.v : Valuation K ℤᵐ⁰) C.r ≤ WithZero.exp (-2 : ℤ) := by
          have h3r : (Valued.v : Valuation K ℤᵐ⁰) (3 * C.r) ≤ WithZero.exp (-2 : ℤ) := by
            have heq : 3 * C.r = (3 * C.r - C.s ^ 2) + C.s ^ 2 := by ring
            rw [heq]
            calc (Valued.v : Valuation K ℤᵐ⁰) ((3 * C.r - C.s ^ 2) + C.s ^ 2)
                ≤ max ((Valued.v : Valuation K ℤᵐ⁰) (3 * C.r - C.s ^ 2))
                    ((Valued.v : Valuation K ℤᵐ⁰) (C.s ^ 2)) := Valuation.map_add _ _ _
              _ ≤ WithZero.exp (-2 : ℤ) := max_le h3r_s2 hvs2
          rwa [map_mul, hv3, one_mul] at h3r
        have h3r2_le : (Valued.v : Valuation K ℤᵐ⁰) (3 * C.r ^ 2) ≤ WithZero.exp (-4 : ℤ) := by
          rw [map_mul, hv3, one_mul, map_pow]
          calc (Valued.v : Valuation K ℤᵐ⁰) C.r ^ 2
              ≤ WithZero.exp (-2 : ℤ) ^ 2 := pow_le_pow_left' hvr_le 2
            _ = WithZero.exp (-4 : ℤ) := by rw [← WithZero.exp_nsmul]; norm_num
        have hsum2 : (Valued.v : Valuation K ℤᵐ⁰) ((A : K) + 3 * C.r ^ 2) = WithZero.exp (-2 : ℤ) := by
          rw [Valuation.map_add_eq_of_lt_left, hvA2]
          rw [hvA2]
          exact lt_of_le_of_lt h3r2_le (WithZero.exp_lt_exp.mpr (by omega))
        rw [hsum2, WithZero.exp_le_exp] at hA_3r2; omega
    · have hp_dvd_A : primeOfV v ∣ A.natAbs := by
        have hcop8 : Nat.Coprime (primeOfV v) 8 := by
          have : Nat.Coprime (primeOfV v) 2 := (hp.coprime_iff_not_dvd).mpr (by
            intro hd; exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd))
          exact this.pow_right 3
        exact hcop8.dvd_of_dvd_mul_left hbad
      have he_pos : 1 ≤ e := by
        by_contra h0
        have he0 : e = 0 := by omega
        rw [he0, pow_zero, one_mul] at hA_eq
        exact hc_ndvd (hA_eq ▸ Int.natCast_dvd.mpr hp_dvd_A)
      have hv64 : (Valued.v : Valuation K ℤᵐ⁰) ((-64 : ℤ) : K) = 1 := by
        refine valued_int_eq_one_of_not_dvd v (-64) fun hd => ?_
        have h2 : primeOfV v ∣ 2 ^ 6 := Int.natCast_dvd_natCast.mp (by
          have := dvd_neg.mp hd; simpa using this)
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2))
      have hΔ_val : (Valued.v : Valuation K ℤᵐ⁰) W'.Δ =
          WithZero.exp (-12 * ku - 3 * (e : ℤ)) := by
        rw [hCW, WeierstrassCurve.variableChange_Δ, hW0_Δ, map_mul, map_mul, map_pow, map_pow,
          hku_inv, hv64, one_mul, hvA, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_add]
        congr 1; simp; ring
      rw [hΔ_val, ← WithZero.exp_zero, WithZero.exp_inj] at hΔ1
      omega
  have hΔ_lt : (Valued.v : Valuation K ℤᵐ⁰) W'.Δ < 1 := lt_of_le_of_ne hΔ_le hΔ_ne_one
  refine localPolynomial_eq_one_of_not_good_not_mult W ?_ ?_
  · intro hg
    have h1 := hg.goodReduction
    rw [adicCompletion_valuation_eq_Valued] at h1
    exact hΔ_ne_one h1
  · intro hm
    have hc4_1 := hm.multiplicativeReduction
    rw [adicCompletion_valuation_eq_Valued] at hc4_1
    have h1728 : (Valued.v : Valuation K ℤᵐ⁰) (1728 : K) ≤ 1 := by
      simpa using valued_int_le_one v 1728
    have hlt : (Valued.v : Valuation K ℤᵐ⁰) (W'.c₄ ^ 3) < 1 := by
      rw [hc4_cube, map_mul]
      exact lt_of_le_of_lt (mul_le_mul' h1728 le_rfl) (by simpa using hΔ_lt)
    rw [map_pow, hc4_1, one_pow] at hlt
    exact lt_irrefl 1 hlt

/-- Any Weierstrass curve over `ℚ_v` isomorphic to `y² = x³ + B` (`B` 6th-power-free)
has additive reduction (`localPolynomial = 1`) at every bad prime (`p = 3`, odd `p ∣ B`,
or `p = 2` when `¬ (16 ∣ B ∧ (B / 16) % 4 = 1)`). -/
private lemma curveB_additive_at_bad (v : HeightOneSpectrum (𝓞 ℚ))
    (B : ℤ) (hB : B ≠ 0) (hBpf : ∀ q : ℕ, q.Prime → ¬ ((q : ℤ) ^ 6 ∣ B))
    (hbad : primeOfV v = 3 ∨ (primeOfV v ≠ 2 ∧ primeOfV v ∣ B.natAbs) ∨
      (primeOfV v = 2 ∧ ¬ (16 ∣ B ∧ (B / 16) % 4 = 1)))
    (W : WeierstrassCurve (v.adicCompletion ℚ))
    (C_iso : WeierstrassCurve.VariableChange (v.adicCompletion ℚ))
    (hiso : C_iso • W = (WeierstrassCurve.mk 0 0 0 0 (B : ℚ)).baseChange (v.adicCompletion ℚ)) :
    W.localPolynomial (v.adicCompletionIntegers ℚ) = 1 := by
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  let W₀ : WeierstrassCurve K := (WeierstrassCurve.mk 0 0 0 0 (B : ℚ)).baseChange K
  let W' : WeierstrassCurve K := W.minimal R
  have hW'_int : W'.IsIntegral R := inferInstance
  let C : WeierstrassCurve.VariableChange K := (W.exists_isMinimal R).choose * C_iso⁻¹
  have hCW : W' = C • W₀ := by
    dsimp only [W', C, W₀, WeierstrassCurve.minimal]
    rw [← hiso, mul_smul, inv_smul_smul]
  have hW0_a : W₀.a₁ = 0 ∧ W₀.a₂ = 0 ∧ W₀.a₃ = 0 ∧ W₀.a₄ = 0 ∧ W₀.a₆ = (B : K) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [W₀, WeierstrassCurve.baseChange]
  have hW0_Δ : W₀.Δ = ((-432 : ℤ) : K) * (B : K) ^ 2 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, hW0_a.1, hW0_a.2.1, hW0_a.2.2.1,
      hW0_a.2.2.2.1, hW0_a.2.2.2.2]
    push_cast; ring
  have hW'_c4 : W'.c₄ = 0 := by
    rw [hCW, WeierstrassCurve.variableChange_c₄]
    have h0 : W₀.c₄ = 0 := by
      simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        hW0_a.1, hW0_a.2.1, hW0_a.2.2.1, hW0_a.2.2.2.1]
      ring
    rw [h0, mul_zero]
  have hVal_coeff : (Valued.v : Valuation K ℤᵐ⁰) W'.a₁ ≤ 1 ∧
      (Valued.v : Valuation K ℤᵐ⁰) W'.a₂ ≤ 1 ∧
      (Valued.v : Valuation K ℤᵐ⁰) W'.a₃ ≤ 1 ∧
      (Valued.v : Valuation K ℤᵐ⁰) W'.a₄ ≤ 1 ∧
      (Valued.v : Valuation K ℤᵐ⁰) W'.a₆ ≤ 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [← WeierstrassCurve.integralModel_a₁_eq R W']; exact (W'.integralModel R).a₁.2
    · rw [← WeierstrassCurve.integralModel_a₂_eq R W']; exact (W'.integralModel R).a₂.2
    · rw [← WeierstrassCurve.integralModel_a₃_eq R W']; exact (W'.integralModel R).a₃.2
    · rw [← WeierstrassCurve.integralModel_a₄_eq R W']; exact (W'.integralModel R).a₄.2
    · rw [← WeierstrassCurve.integralModel_a₆_eq R W']; exact (W'.integralModel R).a₆.2
  have hΔ_ne_one : (Valued.v : Valuation K ℤᵐ⁰) W'.Δ ≠ 1 := by
    intro hΔ1
    obtain ⟨ku, hku⟩ := exists_val_exp_of_ne_zero v C.u.ne_zero
    have hku_inv : (Valued.v : Valuation K ℤᵐ⁰) ((C.u⁻¹ : Kˣ) : K) = WithZero.exp (-ku) := by
      rw [Units.val_inv_eq_inv_val, map_inv₀, hku, WithZero.exp_neg]
    have hp := primeOfV_prime v
    obtain ⟨e, c, hB_eq, hc_ndvd⟩ := exists_prime_pow_factor_int hp hB
    have he6 : e < 6 := by
      by_contra hge
      exact hBpf (primeOfV v) hp ⟨(primeOfV v : ℤ) ^ (e - 6) * c, by
        rw [hB_eq, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega)]⟩
    have hvB : (Valued.v : Valuation K ℤᵐ⁰) (B : K) = WithZero.exp (-(e : ℤ)) := by
      rw [hB_eq]; exact valued_int_pow_mul_unit v e c hc_ndvd
    rcases hbad with hp3 | ⟨hp2, hp_dvd_B⟩ | ⟨hp2, hnot_good2⟩
    · have hv432 : (Valued.v : Valuation K ℤᵐ⁰) ((-432 : ℤ) : K) = WithZero.exp (-3 : ℤ) := by
        have h := valued_int_pow_mul_unit v 3 (-16) (by rw [hp3]; omega)
        rw [hp3] at h; simpa using h
      have hΔ_val : (Valued.v : Valuation K ℤᵐ⁰) W'.Δ =
          WithZero.exp (-12 * ku - 3 - 2 * (e : ℤ)) := by
        rw [hCW, WeierstrassCurve.variableChange_Δ, hW0_Δ, map_mul, map_mul, map_pow, map_pow,
          hku_inv, hv432, hvB, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul,
          ← WithZero.exp_add, ← WithZero.exp_add]
        congr 1; simp; ring
      rw [hΔ_val, ← WithZero.exp_zero, WithZero.exp_inj] at hΔ1
      omega
    · by_cases hp3 : primeOfV v = 3
      · have hv432 : (Valued.v : Valuation K ℤᵐ⁰) ((-432 : ℤ) : K) = WithZero.exp (-3 : ℤ) := by
          have h := valued_int_pow_mul_unit v 3 (-16) (by rw [hp3]; omega)
          rw [hp3] at h; simpa using h
        have hΔ_val : (Valued.v : Valuation K ℤᵐ⁰) W'.Δ =
            WithZero.exp (-12 * ku - 3 - 2 * (e : ℤ)) := by
          rw [hCW, WeierstrassCurve.variableChange_Δ, hW0_Δ, map_mul, map_mul, map_pow, map_pow,
            hku_inv, hv432, hvB, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul,
            ← WithZero.exp_add, ← WithZero.exp_add]
          congr 1; simp; ring
        rw [hΔ_val, ← WithZero.exp_zero, WithZero.exp_inj] at hΔ1
        omega
      · have he_pos : 1 ≤ e := by
          by_contra h0
          have he0 : e = 0 := by omega
          rw [he0, pow_zero, one_mul] at hB_eq
          exact hc_ndvd (hB_eq ▸ Int.natCast_dvd.mpr hp_dvd_B)
        have hv432 : (Valued.v : Valuation K ℤᵐ⁰) ((-432 : ℤ) : K) = 1 := by
          refine valued_int_eq_one_of_not_dvd v (-432) fun hd => ?_
          have hnat : primeOfV v ∣ 2 ^ 4 * 3 ^ 3 := Int.natCast_dvd_natCast.mp (by
            have := dvd_neg.mp hd; simpa using this)
          rcases hp.dvd_mul.mp hnat with h2 | h3
          · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2))
          · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3))
        have hΔ_val : (Valued.v : Valuation K ℤᵐ⁰) W'.Δ =
            WithZero.exp (-12 * ku - 2 * (e : ℤ)) := by
          rw [hCW, WeierstrassCurve.variableChange_Δ, hW0_Δ, map_mul, map_mul, map_pow, map_pow,
            hku_inv, hv432, one_mul, hvB, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul,
            ← WithZero.exp_add]
          congr 1; simp; ring
        rw [hΔ_val, ← WithZero.exp_zero, WithZero.exp_inj] at hΔ1
        omega
    · have hv432 : (Valued.v : Valuation K ℤᵐ⁰) ((-432 : ℤ) : K) = WithZero.exp (-4 : ℤ) := by
        have h := valued_int_pow_mul_unit v 4 (-27) (by rw [hp2]; omega)
        rw [hp2] at h; simpa using h
      have hΔ_val : (Valued.v : Valuation K ℤᵐ⁰) W'.Δ =
          WithZero.exp (-12 * ku - 4 - 2 * (e : ℤ)) := by
        rw [hCW, WeierstrassCurve.variableChange_Δ, hW0_Δ, map_mul, map_mul, map_pow, map_pow,
          hku_inv, hv432, hvB, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul,
          ← WithZero.exp_add, ← WithZero.exp_add]
        congr 1; simp; ring
      rw [hΔ_val, ← WithZero.exp_zero, WithZero.exp_inj] at hΔ1
      have he4 : e = 4 := by omega
      have hku1 : ku = -1 := by omega
      rw [he4, hp2] at hB_eq
      have hB16 : B = 16 * c := by simpa using hB_eq
      have hdiv16 : B / 16 = c := by rw [hB16]; omega
      have hc_odd : c % 2 = 1 := by
        rw [hp2] at hc_ndvd; omega
      have hc_mod4 : c % 4 = 3 := by
        have hne1 : c % 4 ≠ 1 := fun h1 => hnot_good2 ⟨⟨c, hB16⟩, by rw [hdiv16]; exact h1⟩
        omega
      have hv2 : (Valued.v : Valuation K ℤᵐ⁰) (2 : K) = WithZero.exp (-1 : ℤ) := by
        have h := valued_prime v; rw [hp2] at h; simpa using h
      have hv3 : (Valued.v : Valuation K ℤᵐ⁰) (3 : K) = 1 := by
        simpa using valued_int_eq_one_of_not_dvd v 3 (by rw [hp2]; omega)
      have hvu_inv : (Valued.v : Valuation K ℤᵐ⁰) ((C.u⁻¹ : Kˣ) : K) = WithZero.exp (1 : ℤ) := by
        rw [hku_inv, hku1]; simp
      have ha1 := hVal_coeff.1
      have ha3 := hVal_coeff.2.2.1
      have ha4 := hVal_coeff.2.2.2.1
      have ha6 := hVal_coeff.2.2.2.2
      rw [hCW, WeierstrassCurve.variableChange_a₁, hW0_a.1, zero_add, map_mul, hvu_inv] at ha1
      rw [hCW, WeierstrassCurve.variableChange_a₃, hW0_a.2.2.1, hW0_a.1, mul_zero, add_zero, zero_add,
        map_mul, map_pow, hvu_inv, ← WithZero.exp_nsmul] at ha3
      rw [hCW, WeierstrassCurve.variableChange_a₄, hW0_a.2.2.2.1, hW0_a.2.2.1, hW0_a.2.1, hW0_a.1,
        mul_zero, sub_zero, mul_zero, add_zero, mul_zero, sub_zero, zero_add,
        map_mul, map_pow, hvu_inv, ← WithZero.exp_nsmul] at ha4
      rw [hCW, WeierstrassCurve.variableChange_a₆, hW0_a.2.2.2.2, hW0_a.2.2.2.1, hW0_a.2.1,
        hW0_a.2.2.1, hW0_a.1, mul_zero, add_zero, mul_zero, add_zero, mul_zero, sub_zero,
        mul_zero, sub_zero, map_mul, map_pow, hvu_inv, ← WithZero.exp_nsmul] at ha6
      have hvs : (Valued.v : Valuation K ℤᵐ⁰) C.s ≤ 1 := by
        rw [map_mul, hv2, ← mul_assoc, ← WithZero.exp_add] at ha1
        simpa using ha1
      have hvt : (Valued.v : Valuation K ℤᵐ⁰) C.t ≤ WithZero.exp (-2 : ℤ) := by
        rw [map_mul, hv2, ← mul_assoc, ← WithZero.exp_add] at ha3
        have h1 : WithZero.exp (2 : ℤ) * (Valued.v : Valuation K ℤᵐ⁰) C.t ≤ 1 := by
          simpa using ha3
        calc (Valued.v : Valuation K ℤᵐ⁰) C.t
            = WithZero.exp (-2 : ℤ) * (WithZero.exp (2 : ℤ) * (Valued.v : Valuation K ℤᵐ⁰) C.t) := by
                rw [← mul_assoc, ← WithZero.exp_add]; simp
          _ ≤ WithZero.exp (-2 : ℤ) * 1 := mul_le_mul' le_rfl h1
          _ = WithZero.exp (-2 : ℤ) := mul_one _
      have h3r2_2st : (Valued.v : Valuation K ℤᵐ⁰) (3 * C.r ^ 2 - 2 * C.s * C.t) ≤
          WithZero.exp (-4 : ℤ) := by
        have h1 : WithZero.exp (4 : ℤ) *
            (Valued.v : Valuation K ℤᵐ⁰) (3 * C.r ^ 2 - 2 * C.s * C.t) ≤ 1 := by
          simpa using ha4
        calc (Valued.v : Valuation K ℤᵐ⁰) (3 * C.r ^ 2 - 2 * C.s * C.t)
            = WithZero.exp (-4 : ℤ) * (WithZero.exp (4 : ℤ) *
                (Valued.v : Valuation K ℤᵐ⁰) (3 * C.r ^ 2 - 2 * C.s * C.t)) := by
                rw [← mul_assoc, ← WithZero.exp_add]; simp
          _ ≤ WithZero.exp (-4 : ℤ) * 1 := mul_le_mul' le_rfl h1
          _ = WithZero.exp (-4 : ℤ) := mul_one _
      have h2st : (Valued.v : Valuation K ℤᵐ⁰) (2 * C.s * C.t) ≤ WithZero.exp (-3 : ℤ) := by
        rw [map_mul, map_mul, hv2]
        calc WithZero.exp (-1 : ℤ) * (Valued.v : Valuation K ℤᵐ⁰) C.s * (Valued.v : Valuation K ℤᵐ⁰) C.t
            ≤ WithZero.exp (-1 : ℤ) * 1 * WithZero.exp (-2 : ℤ) :=
              mul_le_mul' (mul_le_mul' le_rfl hvs) hvt
          _ = WithZero.exp (-3 : ℤ) := by rw [mul_one, ← WithZero.exp_add]; norm_num
      have hvr : (Valued.v : Valuation K ℤᵐ⁰) C.r ≤ WithZero.exp (-2 : ℤ) := by
        have h3r2 : (Valued.v : Valuation K ℤᵐ⁰) (3 * C.r ^ 2) ≤ WithZero.exp (-3 : ℤ) := by
          have heq : 3 * C.r ^ 2 = (3 * C.r ^ 2 - 2 * C.s * C.t) + 2 * C.s * C.t := by ring
          rw [heq]
          calc (Valued.v : Valuation K ℤᵐ⁰) ((3 * C.r ^ 2 - 2 * C.s * C.t) + 2 * C.s * C.t)
              ≤ max ((Valued.v : Valuation K ℤᵐ⁰) (3 * C.r ^ 2 - 2 * C.s * C.t))
                  ((Valued.v : Valuation K ℤᵐ⁰) (2 * C.s * C.t)) := Valuation.map_add _ _ _
            _ ≤ max (WithZero.exp (-4 : ℤ)) (WithZero.exp (-3 : ℤ)) := max_le_max h3r2_2st h2st
            _ = WithZero.exp (-3 : ℤ) := max_eq_right (WithZero.exp_le_exp.mpr (by omega))
        rw [map_mul, hv3, one_mul, map_pow] at h3r2
        by_cases hr0 : C.r = 0
        · simp [hr0]
        · obtain ⟨kr, hkr⟩ := exists_val_exp_of_ne_zero v hr0
          rw [hkr, ← WithZero.exp_nsmul, WithZero.exp_le_exp] at h3r2
          rw [hkr, WithZero.exp_le_exp]; simp at h3r2; omega
      have hB_r3_t2 : (Valued.v : Valuation K ℤᵐ⁰) ((B : K) + C.r ^ 3 - C.t ^ 2) ≤
          WithZero.exp (-6 : ℤ) := by
        have h1 : WithZero.exp (6 : ℤ) *
            (Valued.v : Valuation K ℤᵐ⁰) ((B : K) + C.r ^ 3 - C.t ^ 2) ≤ 1 := by
          simpa using ha6
        calc (Valued.v : Valuation K ℤᵐ⁰) ((B : K) + C.r ^ 3 - C.t ^ 2)
            = WithZero.exp (-6 : ℤ) * (WithZero.exp (6 : ℤ) *
                (Valued.v : Valuation K ℤᵐ⁰) ((B : K) + C.r ^ 3 - C.t ^ 2)) := by
                rw [← mul_assoc, ← WithZero.exp_add]; simp
          _ ≤ WithZero.exp (-6 : ℤ) * 1 := mul_le_mul' le_rfl h1
          _ = WithZero.exp (-6 : ℤ) := mul_one _
      have hr3 : (Valued.v : Valuation K ℤᵐ⁰) (C.r ^ 3) ≤ WithZero.exp (-6 : ℤ) := by
        rw [map_pow]
        calc (Valued.v : Valuation K ℤᵐ⁰) C.r ^ 3
            ≤ WithZero.exp (-2 : ℤ) ^ 3 := pow_le_pow_left' hvr 3
          _ = WithZero.exp (-6 : ℤ) := by rw [← WithZero.exp_nsmul]; norm_num
      have hB_t2 : (Valued.v : Valuation K ℤᵐ⁰) ((B : K) - C.t ^ 2) ≤ WithZero.exp (-6 : ℤ) := by
        have heq : (B : K) - C.t ^ 2 = ((B : K) + C.r ^ 3 - C.t ^ 2) + (-(C.r ^ 3)) := by ring
        rw [heq]
        calc (Valued.v : Valuation K ℤᵐ⁰) (((B : K) + C.r ^ 3 - C.t ^ 2) + (-(C.r ^ 3)))
            ≤ max ((Valued.v : Valuation K ℤᵐ⁰) ((B : K) + C.r ^ 3 - C.t ^ 2))
                ((Valued.v : Valuation K ℤᵐ⁰) (-(C.r ^ 3))) := Valuation.map_add _ _ _
          _ ≤ WithZero.exp (-6 : ℤ) := by rw [Valuation.map_neg]; exact max_le hB_r3_t2 hr3
      let t' : K := C.t / 4
      have hv4 : (Valued.v : Valuation K ℤᵐ⁰) (4 : K) = WithZero.exp (-2 : ℤ) := by
        have h : (4 : K) = (2 : K) ^ 2 := by norm_num
        rw [h, map_pow, hv2, ← WithZero.exp_nsmul]; norm_num
      have h4_ne : (4 : K) ≠ 0 := fun h0 => by
        rw [h0, map_zero] at hv4; exact WithZero.exp_ne_zero hv4.symm
      have hv16 : (Valued.v : Valuation K ℤᵐ⁰) (16 : K) = WithZero.exp (-4 : ℤ) := by
        have h : (16 : K) = (2 : K) ^ 4 := by norm_num
        rw [h, map_pow, hv2, ← WithZero.exp_nsmul]; norm_num
      have hvt' : (Valued.v : Valuation K ℤᵐ⁰) t' ≤ 1 := by
        dsimp only [t']; rw [map_div₀, hv4]
        calc (Valued.v : Valuation K ℤᵐ⁰) C.t / WithZero.exp (-2 : ℤ)
            ≤ WithZero.exp (-2 : ℤ) / WithZero.exp (-2 : ℤ) := div_le_div_of_nonneg_right hvt zero_le
          _ = 1 := div_self WithZero.exp_ne_zero
      have h16_ne : (16 : K) ≠ 0 := fun h0 => by
        rw [h0, map_zero] at hv16; exact WithZero.exp_ne_zero hv16.symm
      have hct' : (Valued.v : Valuation K ℤᵐ⁰) ((c : K) - t' ^ 2) ≤ WithZero.exp (-2 : ℤ) := by
        have heq : (B : K) - C.t ^ 2 = (16 : K) * ((c : K) - t' ^ 2) := by
          dsimp only [t']
          rw [hB16, Int.cast_mul, Int.cast_ofNat, mul_sub, div_pow,
            show (4 : K) ^ 2 = 16 by ring, mul_div_cancel₀ _ h16_ne]
        rw [heq, map_mul, hv16] at hB_t2
        calc (Valued.v : Valuation K ℤᵐ⁰) ((c : K) - t' ^ 2)
            = WithZero.exp (4 : ℤ) * (WithZero.exp (-4 : ℤ) *
                (Valued.v : Valuation K ℤᵐ⁰) ((c : K) - t' ^ 2)) := by
                rw [← mul_assoc, ← WithZero.exp_add]; simp
          _ ≤ WithZero.exp (4 : ℤ) * WithZero.exp (-6 : ℤ) := mul_le_mul' le_rfl hB_t2
          _ = WithZero.exp (-2 : ℤ) := by rw [← WithZero.exp_add]; norm_num
      have hres2 : (residueFieldEquivZMod v) (IsLocalRing.residue R (⟨t', hvt'⟩ : R)) = 0 ∨
          (residueFieldEquivZMod v) (IsLocalRing.residue R (⟨t', hvt'⟩ : R)) = 1 := by
        have h2 : ∀ z : ZMod (primeOfV v), z = 0 ∨ z = 1 := by
          rw [hp2]; intro z; fin_cases z
          · exact Or.inl rfl
          · exact Or.inr rfl
        exact h2 _
      rcases hres2 with hz0 | hz1
      · have hmem : (⟨t', hvt'⟩ : R) ∈ IsLocalRing.maximalIdeal R := by
          rw [← IsLocalRing.residue_eq_zero_iff]
          exact (residueFieldEquivZMod v).injective (by simpa using hz0)
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
          HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one] at hmem
        have hlt : (Valued.v : Valuation K ℤᵐ⁰) t' < 1 := lt_of_le_of_ne hvt' hmem
        have hle1 : (Valued.v : Valuation K ℤᵐ⁰) t' ≤ WithZero.exp (-1 : ℤ) :=
          valued_le_exp_neg_one_of_lt_one v hlt
        have hvc : (Valued.v : Valuation K ℤᵐ⁰) (c : K) = 1 :=
          valued_int_eq_one_of_not_dvd v c hc_ndvd
        have hsum1 : (Valued.v : Valuation K ℤᵐ⁰) ((c : K) - t' ^ 2) = 1 := by
          rw [sub_eq_add_neg, Valuation.map_add_eq_of_lt_left, hvc]
          rw [Valuation.map_neg, map_pow, hvc]
          calc (Valued.v : Valuation K ℤᵐ⁰) t' ^ 2
              ≤ WithZero.exp (-1 : ℤ) ^ 2 := pow_le_pow_left' hle1 2
            _ = WithZero.exp (-2 : ℤ) := by rw [← WithZero.exp_nsmul]; norm_num
            _ < WithZero.exp (0 : ℤ) := WithZero.exp_lt_exp.mpr (by omega)
            _ = 1 := WithZero.exp_zero
        rw [hsum1, ← WithZero.exp_zero, WithZero.exp_le_exp] at hct'; omega
      · have hmem : (⟨t', hvt'⟩ : R) - 1 ∈ IsLocalRing.maximalIdeal R := by
          rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_one]
          exact (residueFieldEquivZMod v).injective (by simpa using sub_eq_zero.mpr hz1)
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
          HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one] at hmem
        let δ : K := t' - 1
        have hδ_le : (Valued.v : Valuation K ℤᵐ⁰) δ ≤ WithZero.exp (-1 : ℤ) := by
          have h1 : (Valued.v : Valuation K ℤᵐ⁰) δ ≤ 1 := ((⟨t', hvt'⟩ : R) - 1).2
          exact valued_le_exp_neg_one_of_lt_one v (lt_of_le_of_ne h1 hmem)
        have hv_cm1 : (Valued.v : Valuation K ℤᵐ⁰) (((c - 1 : ℤ) : K)) = WithZero.exp (-1 : ℤ) := by
          have hcm1 : c - 1 = (primeOfV v : ℤ) ^ 1 * ((c - 1) / 2) := by rw [hp2]; omega
          rw [hcm1]
          exact valued_int_pow_mul_unit v 1 ((c - 1) / 2) (by rw [hp2]; omega)
        have hv_rest : (Valued.v : Valuation K ℤᵐ⁰) (-(2 * δ + δ ^ 2)) ≤ WithZero.exp (-2 : ℤ) := by
          rw [Valuation.map_neg]
          refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
          · rw [map_mul, hv2]
            calc WithZero.exp (-1 : ℤ) * (Valued.v : Valuation K ℤᵐ⁰) δ
                ≤ WithZero.exp (-1 : ℤ) * WithZero.exp (-1 : ℤ) := mul_le_mul' le_rfl hδ_le
              _ = WithZero.exp (-2 : ℤ) := by rw [← WithZero.exp_add]; norm_num
          · rw [map_pow]
            calc (Valued.v : Valuation K ℤᵐ⁰) δ ^ 2
                ≤ WithZero.exp (-1 : ℤ) ^ 2 := pow_le_pow_left' hδ_le 2
              _ = WithZero.exp (-2 : ℤ) := by rw [← WithZero.exp_nsmul]; norm_num
        have hsum_eq : (c : K) - t' ^ 2 = ((c - 1 : ℤ) : K) + (-(2 * δ + δ ^ 2)) := by
          dsimp only [δ]; push_cast; ring
        have hv_eq : (Valued.v : Valuation K ℤᵐ⁰) ((c : K) - t' ^ 2) = WithZero.exp (-1 : ℤ) := by
          rw [hsum_eq, Valuation.map_add_eq_of_lt_left, hv_cm1]
          rw [hv_cm1]
          exact lt_of_le_of_lt hv_rest (WithZero.exp_lt_exp.mpr (by omega))
        rw [hv_eq, WithZero.exp_le_exp] at hct'; omega
  refine localPolynomial_eq_one_of_not_good_not_mult W ?_ ?_
  · intro hg
    have h1 := hg.goodReduction
    rw [adicCompletion_valuation_eq_Valued] at h1
    exact hΔ_ne_one h1
  · intro hm
    have hc4_1 := hm.multiplicativeReduction
    rw [adicCompletion_valuation_eq_Valued, hW'_c4, map_zero] at hc4_1
    exact zero_ne_one hc4_1

/- --- Part 5.4: Good-Reduction Models, Integrality of Variable Changes & Point Counts --- -/

private lemma variableChange_integral_of_good (v : HeightOneSpectrum (𝓞 ℚ))
    (W₀ : WeierstrassCurve (v.adicCompletion ℚ))
    (D : WeierstrassCurve.VariableChange (v.adicCompletion ℚ))
    (hW0 : W₀.IsIntegral (v.adicCompletionIntegers ℚ))
    (hDW0 : (D • W₀).IsIntegral (v.adicCompletionIntegers ℚ))
    (hDu : (Valued.v : Valuation (v.adicCompletion ℚ) ℤᵐ⁰) (D.u : v.adicCompletion ℚ) = 1)
    (hspec : primeOfV v ≠ 2 ∨
      (primeOfV v = 2 ∧ W₀.a₁ = 0 ∧ W₀.a₂ = 0 ∧ W₀.a₃ = 1 ∧ W₀.a₄ = 0)) :
    (Valued.v : Valuation (v.adicCompletion ℚ) ℤᵐ⁰) D.r ≤ 1 ∧
    (Valued.v : Valuation (v.adicCompletion ℚ) ℤᵐ⁰) D.s ≤ 1 ∧
    (Valued.v : Valuation (v.adicCompletion ℚ) ℤᵐ⁰) D.t ≤ 1 := by
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  have h0_1 : (Valued.v : Valuation K ℤᵐ⁰) W₀.a₁ ≤ 1 := by
    rw [← WeierstrassCurve.integralModel_a₁_eq R W₀]; exact (W₀.integralModel R).a₁.2
  have h0_2 : (Valued.v : Valuation K ℤᵐ⁰) W₀.a₂ ≤ 1 := by
    rw [← WeierstrassCurve.integralModel_a₂_eq R W₀]; exact (W₀.integralModel R).a₂.2
  have h0_3 : (Valued.v : Valuation K ℤᵐ⁰) W₀.a₃ ≤ 1 := by
    rw [← WeierstrassCurve.integralModel_a₃_eq R W₀]; exact (W₀.integralModel R).a₃.2
  have h0_4 : (Valued.v : Valuation K ℤᵐ⁰) W₀.a₄ ≤ 1 := by
    rw [← WeierstrassCurve.integralModel_a₄_eq R W₀]; exact (W₀.integralModel R).a₄.2
  have h0_6 : (Valued.v : Valuation K ℤᵐ⁰) W₀.a₆ ≤ 1 := by
    rw [← WeierstrassCurve.integralModel_a₆_eq R W₀]; exact (W₀.integralModel R).a₆.2
  have hDu_inv : (Valued.v : Valuation K ℤᵐ⁰) ((D.u⁻¹ : Kˣ) : K) = 1 := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hDu, inv_one]
  have hd_1 : (Valued.v : Valuation K ℤᵐ⁰) (W₀.a₁ + 2 * D.s) ≤ 1 := by
    have h : (Valued.v : Valuation K ℤᵐ⁰) (D • W₀).a₁ ≤ 1 := by
      rw [← WeierstrassCurve.integralModel_a₁_eq R (D • W₀)]; exact ((D • W₀).integralModel R).a₁.2
    rw [WeierstrassCurve.variableChange_a₁, map_mul, hDu_inv, one_mul] at h; exact h
  have hd_2 : (Valued.v : Valuation K ℤᵐ⁰) (W₀.a₂ - D.s * W₀.a₁ + 3 * D.r - D.s ^ 2) ≤ 1 := by
    have h : (Valued.v : Valuation K ℤᵐ⁰) (D • W₀).a₂ ≤ 1 := by
      rw [← WeierstrassCurve.integralModel_a₂_eq R (D • W₀)]; exact ((D • W₀).integralModel R).a₂.2
    rw [WeierstrassCurve.variableChange_a₂, map_mul, map_pow, hDu_inv, one_pow, one_mul] at h; exact h
  have hd_3 : (Valued.v : Valuation K ℤᵐ⁰) (W₀.a₃ + D.r * W₀.a₁ + 2 * D.t) ≤ 1 := by
    have h : (Valued.v : Valuation K ℤᵐ⁰) (D • W₀).a₃ ≤ 1 := by
      rw [← WeierstrassCurve.integralModel_a₃_eq R (D • W₀)]; exact ((D • W₀).integralModel R).a₃.2
    rw [WeierstrassCurve.variableChange_a₃, map_mul, map_pow, hDu_inv, one_pow, one_mul] at h; exact h
  have hd_4 : (Valued.v : Valuation K ℤᵐ⁰)
      (W₀.a₄ - D.s * W₀.a₃ + 2 * D.r * W₀.a₂ - (D.t + D.r * D.s) * W₀.a₁ +
        3 * D.r ^ 2 - 2 * D.s * D.t) ≤ 1 := by
    have h : (Valued.v : Valuation K ℤᵐ⁰) (D • W₀).a₄ ≤ 1 := by
      rw [← WeierstrassCurve.integralModel_a₄_eq R (D • W₀)]; exact ((D • W₀).integralModel R).a₄.2
    rw [WeierstrassCurve.variableChange_a₄, map_mul, map_pow, hDu_inv, one_pow, one_mul] at h; exact h
  have hd_6 : (Valued.v : Valuation K ℤᵐ⁰)
      (W₀.a₆ + D.r * W₀.a₄ + D.r ^ 2 * W₀.a₂ + D.r ^ 3 - D.t * W₀.a₃ - D.t ^ 2 -
        D.r * D.t * W₀.a₁) ≤ 1 := by
    have h : (Valued.v : Valuation K ℤᵐ⁰) (D • W₀).a₆ ≤ 1 := by
      rw [← WeierstrassCurve.integralModel_a₆_eq R (D • W₀)]; exact ((D • W₀).integralModel R).a₆.2
    rw [WeierstrassCurve.variableChange_a₆, map_mul, map_pow, hDu_inv, one_pow, one_mul] at h; exact h
  rcases hspec with hp2 | ⟨hp2, ha1, ha2, ha3, ha4⟩
  · have hv2 : (Valued.v : Valuation K ℤᵐ⁰) (2 : K) = 1 := by
      refine valued_int_eq_one_of_not_dvd v 2 fun hd => ?_
      exact hp2 ((Nat.prime_dvd_prime_iff_eq (primeOfV_prime v) Nat.prime_two).mp
        (Int.natCast_dvd_natCast.mp hd))
    have hvs : (Valued.v : Valuation K ℤᵐ⁰) D.s ≤ 1 := by
      have h2s : (Valued.v : Valuation K ℤᵐ⁰) (2 * D.s) ≤ 1 := by
        have heq : 2 * D.s = (W₀.a₁ + 2 * D.s) + (-W₀.a₁) := by ring
        rw [heq]
        exact (Valuation.map_add _ _ _).trans (max_le hd_1 (by rw [Valuation.map_neg]; exact h0_1))
      rwa [map_mul, hv2, one_mul] at h2s
    have hvt_le : (Valued.v : Valuation K ℤᵐ⁰) D.t ≤ max 1 ((Valued.v : Valuation K ℤᵐ⁰) D.r) := by
      have h2t : (Valued.v : Valuation K ℤᵐ⁰) (2 * D.t) ≤ max 1 ((Valued.v : Valuation K ℤᵐ⁰) D.r) := by
        have heq : 2 * D.t = (W₀.a₃ + D.r * W₀.a₁ + 2 * D.t) + (-W₀.a₃ + -(D.r * W₀.a₁)) := by ring
        rw [heq]
        refine (Valuation.map_add _ _ _).trans (max_le (hd_3.trans (le_max_left _ _)) ?_)
        refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
        · rw [Valuation.map_neg]; exact h0_3.trans (le_max_left _ _)
        · rw [Valuation.map_neg, map_mul]
          exact (mul_le_mul' le_rfl h0_1).trans (by rw [mul_one]; exact le_max_right _ _)
      rwa [map_mul, hv2, one_mul] at h2t
    have hvr : (Valued.v : Valuation K ℤᵐ⁰) D.r ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have hvt_r : (Valued.v : Valuation K ℤᵐ⁰) D.t ≤ (Valued.v : Valuation K ℤᵐ⁰) D.r := by
        rwa [max_eq_right hgt.le] at hvt_le
      set ρ := (Valued.v : Valuation K ℤᵐ⁰) D.r
      have hρ1 : 1 < ρ := hgt
      have hρ2 : ρ < ρ ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_right (lt_trans zero_lt_one hρ1) hρ1
      have hρ3 : ρ ^ 2 < ρ ^ 3 := by
        conv_rhs => rw [pow_succ]
        exact lt_mul_of_one_lt_right (lt_trans zero_lt_one (lt_trans hρ1 hρ2)) hρ1
      have hrest : (Valued.v : Valuation K ℤᵐ⁰)
          (W₀.a₆ + D.r * W₀.a₄ + D.r ^ 2 * W₀.a₂ - D.t * W₀.a₃ - D.t ^ 2 - D.r * D.t * W₀.a₁) < ρ ^ 3 := by
        have h1 : (Valued.v : Valuation K ℤᵐ⁰) W₀.a₆ < ρ ^ 3 :=
          lt_of_le_of_lt h0_6 (lt_trans hρ1 (lt_trans hρ2 hρ3))
        have h2 : (Valued.v : Valuation K ℤᵐ⁰) (D.r * W₀.a₄) < ρ ^ 3 := by
          rw [map_mul]
          exact lt_of_le_of_lt ((mul_le_mul' le_rfl h0_4).trans (by rw [mul_one])) (lt_trans hρ2 hρ3)
        have h3 : (Valued.v : Valuation K ℤᵐ⁰) (D.r ^ 2 * W₀.a₂) < ρ ^ 3 := by
          rw [map_mul, map_pow]
          exact lt_of_le_of_lt ((mul_le_mul' le_rfl h0_2).trans (by rw [mul_one])) hρ3
        have h4 : (Valued.v : Valuation K ℤᵐ⁰) (D.t * W₀.a₃) < ρ ^ 3 := by
          rw [map_mul]
          exact lt_of_le_of_lt ((mul_le_mul' hvt_r h0_3).trans (by rw [mul_one])) (lt_trans hρ2 hρ3)
        have h5 : (Valued.v : Valuation K ℤᵐ⁰) (D.t ^ 2) < ρ ^ 3 := by
          rw [map_pow]
          exact lt_of_le_of_lt (pow_le_pow_left' hvt_r 2) hρ3
        have h6 : (Valued.v : Valuation K ℤᵐ⁰) (D.r * D.t * W₀.a₁) < ρ ^ 3 := by
          rw [map_mul, map_mul]
          have hrt : ρ * (Valued.v : Valuation K ℤᵐ⁰) D.t ≤ ρ ^ 2 := by
            rw [sq]; exact mul_le_mul' le_rfl hvt_r
          exact lt_of_le_of_lt ((mul_le_mul' hrt h0_1).trans (by rw [mul_one])) hρ3
        refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ h6)
        refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ h5)
        refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ h4)
        refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ h3)
        exact (Valuation.map_add _ _ _).trans_lt (max_lt h1 h2)
      have htot : (Valued.v : Valuation K ℤᵐ⁰)
          (W₀.a₆ + D.r * W₀.a₄ + D.r ^ 2 * W₀.a₂ + D.r ^ 3 - D.t * W₀.a₃ - D.t ^ 2 -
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
  · have hv2 : (Valued.v : Valuation K ℤᵐ⁰) (2 : K) < 1 := by
      have h := valued_prime v; rw [hp2] at h
      have h2 : (Valued.v : Valuation K ℤᵐ⁰) (2 : K) = WithZero.exp (-1 : ℤ) := by simpa using h
      rw [h2, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
    have hv3 : (Valued.v : Valuation K ℤᵐ⁰) (3 : K) = 1 := by
      simpa using valued_int_eq_one_of_not_dvd v 3 (by rw [hp2]; omega)
    rw [ha1, ha2, mul_zero, sub_zero, zero_add] at hd_2
    rw [ha1, ha2, ha3, ha4, mul_one, mul_zero, add_zero, mul_zero, sub_zero, zero_sub] at hd_4
    rw [ha1, ha2, ha3, ha4, mul_zero, add_zero, mul_zero, add_zero, mul_one, mul_zero, sub_zero] at hd_6
    have hvs : (Valued.v : Valuation K ℤᵐ⁰) D.s ≤ 1 := by
      by_contra hgt
      push Not at hgt
      set σ := (Valued.v : Valuation K ℤᵐ⁰) D.s
      have hσ1 : 1 < σ := hgt
      have hσ_pos : 0 < σ := lt_trans zero_lt_one hσ1
      have hσ2 : 1 < σ ^ 2 := by rw [sq]; exact lt_trans hσ1 (lt_mul_of_one_lt_right hσ_pos hσ1)
      have hvr : (Valued.v : Valuation K ℤᵐ⁰) D.r = σ ^ 2 := by
        have h3r : (Valued.v : Valuation K ℤᵐ⁰) (3 * D.r) = σ ^ 2 := by
          have heq : 3 * D.r = (3 * D.r - D.s ^ 2) + D.s ^ 2 := by ring
          rw [heq, Valuation.map_add_eq_of_lt_right]
          · rw [map_pow]
          · rw [map_pow]; exact lt_of_le_of_lt hd_2 hσ2
        rwa [map_mul, hv3, one_mul] at h3r
      have hvt : (Valued.v : Valuation K ℤᵐ⁰) D.t = σ ^ 3 := by
        set τ := (Valued.v : Valuation K ℤᵐ⁰) D.t
        have hσ3 : 1 < σ ^ 3 := by
          rw [pow_succ]; exact lt_trans hσ2 (lt_mul_of_one_lt_right (lt_trans zero_lt_one hσ2) hσ1)
        have hσ6 : σ ^ 3 < σ ^ 6 := by
          rw [show (6 : ℕ) = 3 + 3 by rfl, pow_add]
          exact lt_mul_of_one_lt_right (lt_trans zero_lt_one hσ3) hσ3
        have h1σ6 : 1 < σ ^ 6 := lt_trans hσ3 hσ6
        rcases lt_trichotomy τ (σ ^ 3) with hlt | heq | hgt'
        · exfalso
          have hrest : (Valued.v : Valuation K ℤᵐ⁰) (W₀.a₆ - D.t - D.t ^ 2) < σ ^ 6 := by
            have ht2 : (Valued.v : Valuation K ℤᵐ⁰) (D.t ^ 2) < σ ^ 6 := by
              rw [map_pow, show σ ^ 6 = (σ ^ 3) ^ 2 by rw [← pow_mul]]
              exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
            refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ ht2)
            exact (Valuation.map_sub _ _ _).trans_lt (max_lt (lt_of_le_of_lt h0_6 h1σ6) (lt_trans hlt hσ6))
          have htot : (Valued.v : Valuation K ℤᵐ⁰) (W₀.a₆ + D.r ^ 3 - D.t - D.t ^ 2) = σ ^ 6 := by
            have he : W₀.a₆ + D.r ^ 3 - D.t - D.t ^ 2 = (W₀.a₆ - D.t - D.t ^ 2) + D.r ^ 3 := by ring
            rw [he, Valuation.map_add_eq_of_lt_right]
            · rw [map_pow, hvr, ← pow_mul]
            · rw [map_pow, hvr, ← pow_mul]; exact hrest
          rw [htot] at hd_6; exact not_lt_of_ge hd_6 h1σ6
        · exact heq
        · exfalso
          have hτ1 : 1 < τ := lt_trans hσ3 hgt'
          have hτ2 : τ < τ ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_right (lt_trans zero_lt_one hτ1) hτ1
          have hσ6_lt : σ ^ 6 < τ ^ 2 := by
            rw [show σ ^ 6 = (σ ^ 3) ^ 2 by rw [← pow_mul]]
            exact pow_lt_pow_left₀ hgt' zero_le (by norm_num)
          have hrest : (Valued.v : Valuation K ℤᵐ⁰) (W₀.a₆ + D.r ^ 3 - D.t) < τ ^ 2 := by
            refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ hτ2)
            refine (Valuation.map_add _ _ _).trans_lt (max_lt (lt_of_le_of_lt h0_6 (lt_trans hτ1 hτ2)) ?_)
            rw [map_pow, hvr, ← pow_mul]; exact hσ6_lt
          have htot : (Valued.v : Valuation K ℤᵐ⁰) (W₀.a₆ + D.r ^ 3 - D.t - D.t ^ 2) = τ ^ 2 := by
            rw [sub_eq_add_neg, Valuation.map_add_eq_of_lt_right]
            · rw [Valuation.map_neg, map_pow]
            · rw [Valuation.map_neg, map_pow]; exact hrest
          rw [htot] at hd_6; exact not_lt_of_ge hd_6 (lt_trans hτ1 hτ2)
      have hσ4_gt : 1 < σ ^ 4 := by
        rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]
        exact lt_trans hσ2 (lt_mul_of_one_lt_right (lt_trans zero_lt_one hσ2) hσ2)
      have hσ_lt4 : σ < σ ^ 4 := by
        have hσ3 : 1 < σ ^ 3 := by
          rw [pow_succ]; exact lt_trans hσ2 (lt_mul_of_one_lt_right (lt_trans zero_lt_one hσ2) hσ1)
        rw [show (4 : ℕ) = 1 + 3 by rfl, pow_add, pow_one]
        exact lt_mul_of_one_lt_right hσ_pos hσ3
      have h2st_lt : (Valued.v : Valuation K ℤᵐ⁰) (2 * D.s * D.t) < σ ^ 4 := by
        rw [map_mul, map_mul, hvt]
        have heq : σ * σ ^ 3 = σ ^ 4 := by rw [← pow_succ']
        rw [mul_assoc, heq]
        exact mul_lt_of_lt_one_left (lt_trans zero_lt_one hσ4_gt) hv2
      have hrest4 : (Valued.v : Valuation K ℤᵐ⁰) (-D.s - 2 * D.s * D.t) < σ ^ 4 :=
        (Valuation.map_sub _ _ _).trans_lt (max_lt (by rw [Valuation.map_neg]; exact hσ_lt4) h2st_lt)
      have htot4 : (Valued.v : Valuation K ℤᵐ⁰) (-D.s + 3 * D.r ^ 2 - 2 * D.s * D.t) = σ ^ 4 := by
        have he : -D.s + 3 * D.r ^ 2 - 2 * D.s * D.t = (-D.s - 2 * D.s * D.t) + 3 * D.r ^ 2 := by ring
        rw [he, Valuation.map_add_eq_of_lt_right]
        · rw [map_mul, hv3, one_mul, map_pow, hvr, ← pow_mul]
        · rw [map_mul, hv3, one_mul, map_pow, hvr, ← pow_mul]; exact hrest4
      rw [htot4] at hd_4; exact not_lt_of_ge hd_4 hσ4_gt
    have hvr : (Valued.v : Valuation K ℤᵐ⁰) D.r ≤ 1 := by
      have h3r : (Valued.v : Valuation K ℤᵐ⁰) (3 * D.r) ≤ 1 := by
        have heq : 3 * D.r = (3 * D.r - D.s ^ 2) + D.s ^ 2 := by ring
        rw [heq]
        exact (Valuation.map_add _ _ _).trans
          (max_le hd_2 (by rw [map_pow]; exact pow_le_one₀ zero_le hvs))
      rwa [map_mul, hv3, one_mul] at h3r
    have hvt : (Valued.v : Valuation K ℤᵐ⁰) D.t ≤ 1 := by
      by_contra hgt
      push Not at hgt
      set τ := (Valued.v : Valuation K ℤᵐ⁰) D.t
      have hτ2 : τ < τ ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_right (lt_trans zero_lt_one hgt) hgt
      have hrest : (Valued.v : Valuation K ℤᵐ⁰) (W₀.a₆ + D.r ^ 3 - D.t) < τ ^ 2 := by
        refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ hτ2)
        refine (Valuation.map_add _ _ _).trans_lt (max_lt (lt_of_le_of_lt h0_6 (lt_trans hgt hτ2)) ?_)
        rw [map_pow]; exact lt_of_le_of_lt (pow_le_one₀ zero_le hvr) (lt_trans hgt hτ2)
      have htot : (Valued.v : Valuation K ℤᵐ⁰) (W₀.a₆ + D.r ^ 3 - D.t - D.t ^ 2) = τ ^ 2 := by
        rw [sub_eq_add_neg, Valuation.map_add_eq_of_lt_right]
        · rw [Valuation.map_neg, map_pow]
        · rw [Valuation.map_neg, map_pow]; exact hrest
      rw [htot] at hd_6; exact not_lt_of_ge hd_6 (lt_trans hgt hτ2)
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
  have heq : ∀ x y : F, (C • W).toAffine.Equation x y ↔ W.toAffine.Equation (f (x, y)).1 (f (x, y)).2 := by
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
        -(W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ + 3 * C.r ^ 2 - 2 * C.s * C.t) *
          x * (C.u : F) ^ 2 * pow_mul_pow_eq_one 4 hu +
        -(W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 - C.r * C.t * W.a₁) *
          pow_mul_pow_eq_one 6 hu
    constructor
    · intro h; rw [← hpoly, h, mul_zero]
    · intro h; rw [← hpoly] at h; exact (mul_eq_zero.mp h).resolve_left hu_ne
  exact
    { toFun := fun ⟨p, hp⟩ => ⟨f p, (heq p.1 p.2).mp hp⟩
      invFun := fun ⟨q, hq⟩ => ⟨g q, (heq (g q).1 (g q).2).mpr (by rw [hgf]; exact hq)⟩
      left_inv := fun ⟨p, _⟩ => Subtype.ext (hfg p)
      right_inv := fun ⟨q, _⟩ => Subtype.ext (hgf q) }

private lemma card_points_map_ringEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂] [Fintype F₂]
    (e : F₁ ≃+* F₂) (W : WeierstrassCurve F₁) [W.IsElliptic] :
    Nat.card W.toAffine.Point =
      Nat.card {p : F₂ × F₂ // (W.map e.toRingHom).toAffine.Equation p.1 p.2} + 1 := by
  let _ : W.toAffine.IsElliptic := inferInstance
  rw [Nat.card_congr W.toAffine.pointEquiv]
  have heq : ∀ p : F₁ × F₁, W.toAffine.Equation p.1 p.2 ↔
      (W.map e.toRingHom).toAffine.Equation (e p.1) (e p.2) := fun ⟨x, y⟩ => by
    rw [WeierstrassCurve.Affine.equation_iff', WeierstrassCurve.Affine.equation_iff']
    simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆]
    have hmap : e (y ^ 2 + W.a₁ * x * y + W.a₃ * y - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) =
        e y ^ 2 + e W.a₁ * e x * e y + e W.a₃ * e y -
          (e x ^ 3 + e W.a₂ * e x ^ 2 + e W.a₄ * e x + e W.a₆) := by
      simp [map_sub, map_add, map_mul, map_pow]
    change y ^ 2 + W.a₁ * x * y + W.a₃ * y - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) = 0 ↔
      e y ^ 2 + e W.a₁ * e x * e y + e W.a₃ * e y -
        (e x ^ 3 + e W.a₂ * e x ^ 2 + e W.a₄ * e x + e W.a₆) = 0
    rw [← hmap]; exact ⟨fun h => by rw [h, map_zero], fun h => e.injective (by rwa [map_zero])⟩
  have hsub : {p : F₁ × F₁ // W.toAffine.Equation p.1 p.2} ≃
      {q : F₂ × F₂ // (W.map e.toRingHom).toAffine.Equation q.1 q.2} :=
    { toFun := fun ⟨p, hp⟩ => ⟨(e p.1, e p.2), (heq p).mp hp⟩
      invFun := fun ⟨q, hq⟩ => ⟨(e.symm q.1, e.symm q.2), (heq _).mpr (by simpa using hq)⟩
      left_inv := fun ⟨⟨x, y⟩, _⟩ => by ext <;> simp
      right_inv := fun ⟨⟨x, y⟩, _⟩ => by ext <;> simp }
  change Nat.card (Option {p : F₁ × F₁ // W.toAffine.Equation p.1 p.2}) = _
  rw [Nat.card_congr (Equiv.optionCongr hsub)]
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option]

/-- If `W` over `ℚ_v` is isomorphic to an integral model `W₀ = W_Z.baseChange K` with
`Valued.v W₀.Δ = 1` (and satisfying `hspec`), then `W.localPolynomial R = 1 - C a * X + C p * X^2`
where `a = p - #{(x, y) ∈ (ZMod p)² | W_Z mod p = 0}`. -/
private lemma localPolynomial_of_good_model (v : HeightOneSpectrum (𝓞 ℚ))
    (W : WeierstrassCurve (v.adicCompletion ℚ))
    (W_Z : WeierstrassCurve ℤ)
    (C_iso : WeierstrassCurve.VariableChange (v.adicCompletion ℚ))
    (hiso : C_iso • W = W_Z.baseChange (v.adicCompletion ℚ))
    (hΔ1 : (Valued.v : Valuation (v.adicCompletion ℚ) ℤᵐ⁰)
      (W_Z.baseChange (v.adicCompletion ℚ)).Δ = 1)
    (hspec : primeOfV v ≠ 2 ∨
      (primeOfV v = 2 ∧ W_Z.a₁ = 0 ∧ W_Z.a₂ = 0 ∧ W_Z.a₃ = 1 ∧ W_Z.a₄ = 0)) :
    let p := primeOfV v
    let W_p : WeierstrassCurve (ZMod p) := W_Z.map (Int.castRingHom (ZMod p))
    let a : ℤ := (p : ℤ) - (Nat.card {xy : ZMod p × ZMod p // W_p.toAffine.Equation xy.1 xy.2} : ℤ)
    W.localPolynomial (v.adicCompletionIntegers ℚ) =
      1 - Polynomial.C a * Polynomial.X + Polynomial.C (p : ℤ) * Polynomial.X ^ 2 := by
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  let p := primeOfV v
  have hp : p.Prime := primeOfV_prime v
  have : Fact p.Prime := ⟨hp⟩
  let W₀ : WeierstrassCurve K := W_Z.baseChange K
  let W' : WeierstrassCurve K := W.minimal R
  have hW0_int : W₀.IsIntegral R := by
    refine ⟨W_Z.map (Int.castRingHom R), ?_⟩
    apply WeierstrassCurve.ext <;> simp [W₀, WeierstrassCurve.baseChange]
  have hW0_ΔD : (IsDiscreteValuationRing.maximalIdeal R).valuation K W₀.Δ = 1 := by
    rw [adicCompletion_valuation_eq_Valued]; exact hΔ1
  let D : WeierstrassCurve.VariableChange K := (W.exists_isMinimal R).choose * C_iso⁻¹
  have hDW : W' = D • W₀ := by
    dsimp only [W', D, W₀, WeierstrassCurve.minimal]
    rw [← hiso, mul_smul, inv_smul_smul]
  have hW'_int : (D • W₀).IsIntegral R := hDW ▸ (inferInstance : W'.IsIntegral R)
  have hW'_ΔD : (IsDiscreteValuationRing.maximalIdeal R).valuation K W'.Δ = 1 := by
    have hle : (IsDiscreteValuationRing.maximalIdeal R).valuation K W'.Δ ≤ 1 := by
      rw [← WeierstrassCurve.integralModel_Δ_eq R W']
      exact HeightOneSpectrum.valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) _
    have hge : 1 ≤ (IsDiscreteValuationRing.maximalIdeal R).valuation K W'.Δ := by
      have hmax := (inferInstance : W'.IsMinimal R).val_Δ_maximal
      have hD_int : (D⁻¹ • W').IsIntegral R := by
        rw [hDW, inv_smul_smul]; exact hW0_int
      have hle_aux : WeierstrassCurve.valuation_Δ_aux R ((1 : WeierstrassCurve.VariableChange K) • W') ≤
          WeierstrassCurve.valuation_Δ_aux R (D⁻¹ • W') := by
        rw [one_smul, hDW, inv_smul_smul]
        change (WeierstrassCurve.valuation_Δ_aux R (D • W₀)).1 ≤ (WeierstrassCurve.valuation_Δ_aux R W₀).1
        rw [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R (D • W₀),
          WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R W₀, hW0_ΔD, ← hDW]
        exact hle
      have h1 : (WeierstrassCurve.valuation_Δ_aux R (D⁻¹ • W')).1 ≤
          (WeierstrassCurve.valuation_Δ_aux R ((1 : WeierstrassCurve.VariableChange K) • W')).1 :=
        Subtype.coe_le_coe.mpr (hmax.2 hD_int hle_aux)
      rw [one_smul, hDW, inv_smul_smul,
        WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R W₀,
        WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R (D • W₀), hW0_ΔD, ← hDW] at h1
      exact h1
    exact le_antisymm hle hge
  have hgood : W'.HasGoodReduction R := ⟨hW'_ΔD⟩
  have hDu : (Valued.v : Valuation K ℤᵐ⁰) (D.u : K) = 1 := by
    have hΔ' : (Valued.v : Valuation K ℤᵐ⁰) W'.Δ = 1 := by
      rw [← adicCompletion_valuation_eq_Valued]; exact hW'_ΔD
    rw [hDW, WeierstrassCurve.variableChange_Δ, map_mul, map_pow, hΔ1, mul_one,
      Units.val_inv_eq_inv_val, map_inv₀, inv_pow, inv_eq_one] at hΔ'
    obtain ⟨ku, hku⟩ := exists_val_exp_of_ne_zero v D.u.ne_zero
    rw [hku, ← WithZero.exp_nsmul, ← WithZero.exp_zero, WithZero.exp_inj] at hΔ'
    rw [hku]; simp at hΔ'; rw [show ku = 0 by omega, WithZero.exp_zero]
  have hspecK : primeOfV v ≠ 2 ∨
      (primeOfV v = 2 ∧ W₀.a₁ = 0 ∧ W₀.a₂ = 0 ∧ W₀.a₃ = 1 ∧ W₀.a₄ = 0) := by
    rcases hspec with h | ⟨h2, h1, h2', h3, h4⟩
    · exact Or.inl h
    · exact Or.inr ⟨h2, by simp [W₀, WeierstrassCurve.baseChange, h1],
        by simp [W₀, WeierstrassCurve.baseChange, h2'],
        by simp [W₀, WeierstrassCurve.baseChange, h3],
        by simp [W₀, WeierstrassCurve.baseChange, h4]⟩
  obtain ⟨hDr, hDs, hDt⟩ := variableChange_integral_of_good v W₀ D hW0_int hW'_int hDu hspecK
  have hDu_unit : IsUnit (⟨(D.u : K), hDu.le⟩ : R) :=
    HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr hDu
  let D_R : WeierstrassCurve.VariableChange R :=
    ⟨hDu_unit.unit, ⟨D.r, hDr⟩, ⟨D.s, hDs⟩, ⟨D.t, hDt⟩⟩
  have hD_map : D_R.map (algebraMap R K) = D := by
    apply WeierstrassCurve.VariableChange.ext
    · apply Units.ext; rfl
    · rfl
    · rfl
    · rfl
  have hW'_intModel : W'.integralModel R = D_R • (W_Z.map (Int.castRingHom R)) := by
    have hinj := IsFractionRing.injective R K
    have hbase : (W'.integralModel R).map (algebraMap R K) =
        (D_R • (W_Z.map (Int.castRingHom R))).map (algebraMap R K) := by
      rw [← WeierstrassCurve.map_variableChange, hD_map]
      have h1 : (W'.integralModel R).map (algebraMap R K) = W' :=
        WeierstrassCurve.baseChange_integralModel_eq R W'
      have h2 : (W_Z.map (Int.castRingHom R)).map (algebraMap R K) = W₀ := by
        apply WeierstrassCurve.ext <;> simp [W₀, WeierstrassCurve.baseChange]
      rw [h1, h2, hDW]
    apply WeierstrassCurve.ext
    · exact hinj (congrArg WeierstrassCurve.a₁ hbase)
    · exact hinj (congrArg WeierstrassCurve.a₂ hbase)
    · exact hinj (congrArg WeierstrassCurve.a₃ hbase)
    · exact hinj (congrArg WeierstrassCurve.a₄ hbase)
    · exact hinj (congrArg WeierstrassCurve.a₆ hbase)
  have hred : W'.reduction R = (D_R.map (IsLocalRing.residue R)) •
      ((W_Z.map (Int.castRingHom R)).map (IsLocalRing.residue R)) := by
    rw [WeierstrassCurve.reduction, hW'_intModel, ← WeierstrassCurve.map_variableChange]
  let W_res : WeierstrassCurve (IsLocalRing.ResidueField R) :=
    (W_Z.map (Int.castRingHom R)).map (IsLocalRing.residue R)
  have hW_res_ell : W_res.IsElliptic := by
    have hred_ell : (W'.reduction R).IsElliptic :=
      (WeierstrassCurve.hasGoodReduction_iff_isElliptic_reduction R).mp hgood
    rw [WeierstrassCurve.isElliptic_iff] at hred_ell ⊢
    rw [hred, WeierstrassCurve.variableChange_Δ] at hred_ell
    exact isUnit_of_mul_isUnit_right hred_ell
  have : W_res.IsElliptic := hW_res_ell
  have hcard_eq : Nat.card (W'.reduction R).toAffine.Point =
      Nat.card {xy : ZMod p × ZMod p //
        (W_Z.map (Int.castRingHom (ZMod p))).toAffine.Equation xy.1 xy.2} + 1 := by
    rw [hred, card_points_variableChange W_res (D_R.map (IsLocalRing.residue R)),
      card_points_map_ringEquiv (residueFieldEquivZMod v) W_res]
    have hmap_eq : W_res.map (residueFieldEquivZMod v).toRingHom =
        W_Z.map (Int.castRingHom (ZMod p)) := by
      have hhom : ((residueFieldEquivZMod v).toRingHom.comp (IsLocalRing.residue R)).comp
          (Int.castRingHom R) = Int.castRingHom (ZMod p) := Subsingleton.elim _ _
      dsimp only [W_res]
      rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map, hhom]
    rw [hmap_eq]
  dsimp only [W', R, p] at hgood hcard_eq ⊢
  rw [WeierstrassCurve.localPolynomial, if_pos hgood, card_residueField_adicCompletion, hcard_eq]
  have ha_eq : (primeOfV v : ℤ) + 1 - ((Nat.card {xy : ZMod (primeOfV v) × ZMod (primeOfV v) //
      (W_Z.map (Int.castRingHom (ZMod (primeOfV v)))).toAffine.Equation xy.1 xy.2} + 1 : ℕ) : ℤ) =
      (primeOfV v : ℤ) - (Nat.card {xy : ZMod (primeOfV v) × ZMod (primeOfV v) //
        (W_Z.map (Int.castRingHom (ZMod (primeOfV v)))).toAffine.Equation xy.1 xy.2} : ℤ) := by
    push_cast; ring
  rw [ha_eq]

/-- Good-reduction local polynomial for `E_A : y² = x³ + A x` at `p ∤ 8 * |A|`. -/
private lemma curveA_good_localPolynomial {p : ℕ} [Fact p.Prime]
    (v : HeightOneSpectrum (𝓞 ℚ)) (hpv : primeOfV v = p)
    (A : ℤ) (hndvd : ¬ (p ∣ 8 * A.natAbs))
    (W : WeierstrassCurve (v.adicCompletion ℚ))
    (C_iso : WeierstrassCurve.VariableChange (v.adicCompletion ℚ))
    (hiso : C_iso • W = (WeierstrassCurve.mk 0 0 0 (A : ℚ) 0).baseChange (v.adicCompletion ℚ)) :
    let a : ℤ := -(∑ x : ZMod p, chi2Int p (x ^ 3 + (A : ZMod p) * x))
    W.localPolynomial (v.adicCompletionIntegers ℚ) =
      1 - Polynomial.C a * Polynomial.X + Polynomial.C (p : ℤ) * Polynomial.X ^ 2 := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := fun h2 => hndvd (by rw [h2]; exact ⟨4 * A.natAbs, by ring⟩)
  have hpA : ¬ (p ∣ A.natAbs) := fun hA => hndvd (dvd_mul_of_dvd_right hA 8)
  let W_Z : WeierstrassCurve ℤ := ⟨0, 0, 0, A, 0⟩
  have hiso' : C_iso • W = W_Z.baseChange (v.adicCompletion ℚ) := by
    rw [hiso]; ext <;> simp [W_Z, WeierstrassCurve.baseChange]
  have hΔ1 : (Valued.v : Valuation (v.adicCompletion ℚ) ℤᵐ⁰)
      (W_Z.baseChange (v.adicCompletion ℚ)).Δ = 1 := by
    have hΔZ : (W_Z.baseChange (v.adicCompletion ℚ)).Δ = ((-64 * A ^ 3 : ℤ) : v.adicCompletion ℚ) := by
      simp only [W_Z, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈, WeierstrassCurve.baseChange,
        WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
        WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, eq_intCast]
      push_cast; ring
    rw [hΔZ]
    refine valued_int_eq_one_of_not_dvd v (-64 * A ^ 3) fun hd => ?_
    rw [hpv] at hd
    have hnat : p ∣ 2 ^ 6 * A.natAbs ^ 3 := by
      have h1 := Int.natCast_dvd.mp hd
      simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
    rcases hp.dvd_mul.mp hnat with h2 | hA
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2))
    · exact hpA (hp.dvd_of_dvd_pow hA)
  have hloc := localPolynomial_of_good_model v W W_Z C_iso hiso' hΔ1 (Or.inl (hpv.symm ▸ hp2))
  have hcnt_v : Nat.card {xy : ZMod (primeOfV v) × ZMod (primeOfV v) //
      (W_Z.map (Int.castRingHom (ZMod (primeOfV v)))).toAffine.Equation xy.1 xy.2} =
      Nat.card {xy : ZMod p × ZMod p //
      (W_Z.map (Int.castRingHom (ZMod p))).toAffine.Equation xy.1 xy.2} := by
    cases hpv; rfl
  have hcnt : (Nat.card {xy : ZMod p × ZMod p //
      (W_Z.map (Int.castRingHom (ZMod p))).toAffine.Equation xy.1 xy.2} : ℤ) =
      (p : ℤ) + ∑ x : ZMod p, chi2Int p (x ^ 3 + (A : ZMod p) * x) := by
    classical
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hfilt : (Finset.univ.filter (fun xy : ZMod p × ZMod p =>
        (W_Z.map (Int.castRingHom (ZMod p))).toAffine.Equation xy.1 xy.2)).card =
        ∑ x : ZMod p, (Finset.univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 + (A : ZMod p) * x)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun xy _ => ⟨xy.1, xy.2⟩) ?_ ?_ ?_
      · intro xy hxy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma] at hxy ⊢
        rw [WeierstrassCurve.Affine.equation_iff] at hxy
        simp only [W_Z, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
          WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆,
          map_zero, zero_mul, add_zero, Int.coe_castRingHom] at hxy
        exact hxy
      · intro xy₁ _ xy₂ _ h; cases xy₁; cases xy₂; simpa using h
      · intro s hs
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hs
        refine ⟨(s.1, s.2), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, WeierstrassCurve.Affine.equation_iff,
          W_Z, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
          WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆,
          map_zero, zero_mul, add_zero, Int.coe_castRingHom]
        exact hs
    rw [hfilt, Nat.cast_sum]
    have hterm : ∀ x : ZMod p,
        ((Finset.univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 + (A : ZMod p) * x)).card : ℤ) =
          1 + chi2Int p (x ^ 3 + (A : ZMod p) * x) :=
      fun x => card_sq_eq_zmod hp2 (x ^ 3 + (A : ZMod p) * x)
    rw [Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  dsimp only at hloc ⊢
  rw [hloc, hcnt_v, hcnt, hpv]
  have ha_eq : (p : ℤ) - ((p : ℤ) + ∑ x : ZMod p, chi2Int p (x ^ 3 + (A : ZMod p) * x)) =
      -(∑ x : ZMod p, chi2Int p (x ^ 3 + (A : ZMod p) * x)) := by ring
  rw [ha_eq]

/-- Good-reduction local polynomial for `E_B : y² = x³ + B` at odd primes `p ≠ 2, 3`, `p ∤ |B|`. -/
private lemma curveB_good_odd_localPolynomial {p : ℕ} [Fact p.Prime]
    (v : HeightOneSpectrum (𝓞 ℚ)) (hpv : primeOfV v = p)
    (B : ℤ) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hpB : ¬ (p ∣ B.natAbs))
    (W : WeierstrassCurve (v.adicCompletion ℚ))
    (C_iso : WeierstrassCurve.VariableChange (v.adicCompletion ℚ))
    (hiso : C_iso • W = (WeierstrassCurve.mk 0 0 0 0 (B : ℚ)).baseChange (v.adicCompletion ℚ)) :
    let a : ℤ := -(∑ x : ZMod p, chi2Int p (x ^ 3 + (B : ZMod p)))
    W.localPolynomial (v.adicCompletionIntegers ℚ) =
      1 - Polynomial.C a * Polynomial.X + Polynomial.C (p : ℤ) * Polynomial.X ^ 2 := by
  have hp : p.Prime := Fact.out
  let W_Z : WeierstrassCurve ℤ := ⟨0, 0, 0, 0, B⟩
  have hiso' : C_iso • W = W_Z.baseChange (v.adicCompletion ℚ) := by
    rw [hiso]; ext <;> simp [W_Z, WeierstrassCurve.baseChange]
  have hΔ1 : (Valued.v : Valuation (v.adicCompletion ℚ) ℤᵐ⁰)
      (W_Z.baseChange (v.adicCompletion ℚ)).Δ = 1 := by
    have hΔZ : (W_Z.baseChange (v.adicCompletion ℚ)).Δ = ((-432 * B ^ 2 : ℤ) : v.adicCompletion ℚ) := by
      simp only [W_Z, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈, WeierstrassCurve.baseChange,
        WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
        WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, eq_intCast]
      push_cast; ring
    rw [hΔZ]
    refine valued_int_eq_one_of_not_dvd v (-432 * B ^ 2) fun hd => ?_
    rw [hpv] at hd
    have hnat : p ∣ 2 ^ 4 * 3 ^ 3 * B.natAbs ^ 2 := by
      have h1 := Int.natCast_dvd.mp hd
      simpa [Int.natAbs_mul, Int.natAbs_pow, mul_assoc] using h1
    rcases hp.dvd_mul.mp hnat with h23 | hB
    · rcases hp.dvd_mul.mp h23 with h2 | h3
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2))
      · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3))
    · exact hpB (hp.dvd_of_dvd_pow hB)
  have hloc := localPolynomial_of_good_model v W W_Z C_iso hiso' hΔ1 (Or.inl (hpv.symm ▸ hp2))
  have hcnt_v : Nat.card {xy : ZMod (primeOfV v) × ZMod (primeOfV v) //
      (W_Z.map (Int.castRingHom (ZMod (primeOfV v)))).toAffine.Equation xy.1 xy.2} =
      Nat.card {xy : ZMod p × ZMod p //
      (W_Z.map (Int.castRingHom (ZMod p))).toAffine.Equation xy.1 xy.2} := by
    cases hpv; rfl
  have hcnt : (Nat.card {xy : ZMod p × ZMod p //
      (W_Z.map (Int.castRingHom (ZMod p))).toAffine.Equation xy.1 xy.2} : ℤ) =
      (p : ℤ) + ∑ x : ZMod p, chi2Int p (x ^ 3 + (B : ZMod p)) := by
    classical
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hfilt : (Finset.univ.filter (fun xy : ZMod p × ZMod p =>
        (W_Z.map (Int.castRingHom (ZMod p))).toAffine.Equation xy.1 xy.2)).card =
        ∑ x : ZMod p, (Finset.univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 + (B : ZMod p))).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun xy _ => ⟨xy.1, xy.2⟩) ?_ ?_ ?_
      · intro xy hxy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma] at hxy ⊢
        rw [WeierstrassCurve.Affine.equation_iff] at hxy
        simp only [W_Z, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
          WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆,
          map_zero, zero_mul, add_zero, Int.coe_castRingHom] at hxy
        exact hxy
      · intro xy₁ _ xy₂ _ h; cases xy₁; cases xy₂; simpa using h
      · intro s hs
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hs
        refine ⟨(s.1, s.2), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, WeierstrassCurve.Affine.equation_iff,
          W_Z, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
          WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆,
          map_zero, zero_mul, add_zero, Int.coe_castRingHom]
        exact hs
    rw [hfilt, Nat.cast_sum]
    have hterm : ∀ x : ZMod p,
        ((Finset.univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 + (B : ZMod p))).card : ℤ) =
          1 + chi2Int p (x ^ 3 + (B : ZMod p)) :=
      fun x => card_sq_eq_zmod hp2 (x ^ 3 + (B : ZMod p))
    rw [Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  dsimp only at hloc ⊢
  rw [hloc, hcnt_v, hcnt, hpv]
  have ha_eq : (p : ℤ) - ((p : ℤ) + ∑ x : ZMod p, chi2Int p (x ^ 3 + (B : ZMod p))) =
      -(∑ x : ZMod p, chi2Int p (x ^ 3 + (B : ZMod p))) := by ring
  rw [ha_eq]

/-- Good-reduction local polynomial at `p = 2` for `E_B : y² = x³ + 16 B₀` (`B₀ ≡ 1 mod 4`):
the change of variables `(x, y) ↦ (4 x, 8 y + 4)` transforms `y² = x³ + 16 B₀` to the smooth
minimal model `y² + y = x³ + (B₀ - 1)/4` (`Δ = -27 B₀²` odd), with `a₂ = 0`. -/
private lemma curveB_good_two_localPolynomial (v : HeightOneSpectrum (𝓞 ℚ))
    (hp2 : primeOfV v = 2) (B₀ : ℤ) (hB0_mod4 : B₀ % 4 = 1)
    (W : WeierstrassCurve (v.adicCompletion ℚ))
    (C_iso : WeierstrassCurve.VariableChange (v.adicCompletion ℚ))
    (hiso : C_iso • W = (WeierstrassCurve.mk 0 0 0 0 ((16 * B₀ : ℤ) : ℚ)).baseChange (v.adicCompletion ℚ)) :
    W.localPolynomial (v.adicCompletionIntegers ℚ) =
      1 - Polynomial.C 0 * Polynomial.X + Polynomial.C 2 * Polynomial.X ^ 2 := by
  let K := v.adicCompletion ℚ
  let k : ℤ := (B₀ - 1) / 4
  have hk_eq : B₀ = 4 * k + 1 := by dsimp only [k]; omega
  let W_Z : WeierstrassCurve ℤ := ⟨0, 0, 1, 0, k⟩
  have h2_ne : (2 : K) ≠ 0 := by
    intro h0
    have := valued_prime v
    rw [hp2] at this
    have h2 : ((2 : ℕ) : K) = (2 : K) := by norm_num
    rw [h2, h0, map_zero] at this
    exact WithZero.exp_ne_zero this.symm
  let C₂ : WeierstrassCurve.VariableChange K := ⟨Units.mk0 (2 : K) h2_ne, 0, 0, 4⟩
  have hiso2 : (C₂ * C_iso) • W = W_Z.baseChange K := by
    rw [mul_smul, hiso]
    apply WeierstrassCurve.ext
    · simp [C₂, W_Z, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_a₁]
    · simp [C₂, W_Z, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_a₂]
    · simp only [C₂, W_Z, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_a₃,
        WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃, map_zero, map_one, zero_mul, add_zero,
        zero_add, Units.val_inv_eq_inv_val, Units.val_mk0]
      rw [inv_pow, show (2 : K) * 4 = (2 : K) ^ 3 by ring, inv_mul_cancel₀ (pow_ne_zero 3 h2_ne)]
    · simp [C₂, W_Z, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_a₄]
    · simp only [C₂, W_Z, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_a₆,
        WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
        WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_intCast,
        mul_zero, add_zero, zero_mul, sub_zero, zero_pow (by norm_num : 3 ≠ 0),
        Units.val_inv_eq_inv_val, Units.val_mk0, eq_intCast]
      rw [hk_eq]; simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_add, Int.cast_one]
      field_simp [h2_ne]; ring
  have hΔ1 : (Valued.v : Valuation K ℤᵐ⁰) (W_Z.baseChange K).Δ = 1 := by
    have hW_Z_Δ : W_Z.Δ = -27 * B₀ ^ 2 := by
      simp only [W_Z, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      rw [hk_eq]; ring
    have hΔZ : (W_Z.baseChange K).Δ = ((-27 * B₀ ^ 2 : ℤ) : K) := by
      rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, hW_Z_Δ, eq_intCast]
    rw [hΔZ]
    exact valued_int_eq_one_of_not_dvd v (-27 * B₀ ^ 2) (by
      rw [hp2]; intro hd
      have hodd : (-27 * B₀ ^ 2) % 2 = 1 := by
        rw [hk_eq]
        have : -27 * (4 * k + 1) ^ 2 = 2 * (-216 * k ^ 2 - 108 * k - 14) + 1 := by ring
        rw [this]; omega
      omega)
  have hloc := localPolynomial_of_good_model v W W_Z (C₂ * C_iso) hiso2 hΔ1
    (Or.inr ⟨hp2, rfl, rfl, rfl, rfl⟩)
  have hcnt : Nat.card {xy : ZMod (primeOfV v) × ZMod (primeOfV v) //
      (W_Z.map (Int.castRingHom (ZMod (primeOfV v)))).toAffine.Equation xy.1 xy.2} = 2 := by
    generalize hpeq : primeOfV v = p at hp2 ⊢
    subst hp2
    classical
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hdec : ∀ xy : ZMod 2 × ZMod 2,
        (W_Z.map (Int.castRingHom (ZMod 2))).toAffine.Equation xy.1 xy.2 ↔
          xy.2 ^ 2 + xy.2 = xy.1 ^ 3 + (k : ZMod 2) := fun ⟨x, y⟩ => by
      rw [WeierstrassCurve.Affine.equation_iff]
      simp [W_Z]
    have heq_f : (Finset.univ.filter (fun xy : ZMod 2 × ZMod 2 =>
        (W_Z.map (Int.castRingHom (ZMod 2))).toAffine.Equation xy.1 xy.2)) =
        Finset.univ.filter (fun xy : ZMod 2 × ZMod 2 => xy.2 ^ 2 + xy.2 = xy.1 ^ 3 + (k : ZMod 2)) := by
      ext xy; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdec]
    rw [heq_f]
    generalize (k : ZMod 2) = c
    fin_cases c <;> decide
  dsimp only at hloc
  rw [hloc, hcnt, hp2]
  simp

end LocalReduction

section PrimitiveConductor

/-- Symplectic pairing `symp(a, b) = a.re * b.im - a.im * b.re` on `QuadRing β`. -/
private def symp {β : ℕ} (a b : QuadRing β) : ℤ :=
  a.re * b.im - a.im * b.re

private lemma symp_eq_conj_mul_im {β : ℕ} (hβ : β = 0 ∨ β = 1) (a b : QuadRing β) :
    symp a b = (a.conj * b).im := by
  rcases hβ with rfl | rfl <;> simp only [symp, QuadRing.conj, QuadRing.mul_im] <;> ring

private lemma symp_mul_left {β : ℕ} (hβ : β = 0 ∨ β = 1) (a c b : QuadRing β) :
    symp (a * c) b = symp a (c.conj * b) := by
  rw [symp_eq_conj_mul_im hβ, symp_eq_conj_mul_im hβ, QuadRing.conj_mul,
    mul_assoc, mul_left_comm a.conj c.conj b, ← mul_assoc, mul_comm c.conj a.conj, mul_assoc]

private lemma symp_add_left {β : ℕ} (a₁ a₂ b : QuadRing β) :
    symp (a₁ + a₂) b = symp a₁ b + symp a₂ b := by
  simp only [symp, QuadRing.add_re, QuadRing.add_im]; ring

private lemma symp_sub_left {β : ℕ} (a₁ a₂ b : QuadRing β) :
    symp (a₁ - a₂) b = symp a₁ b - symp a₂ b := by
  simp only [symp, QuadRing.sub_re, QuadRing.sub_im]; ring

private lemma symp_int_mul_left {β : ℕ} (n : ℤ) (a b : QuadRing β) :
    symp (((n : ℤ) : QuadRing β) * a) b = n * symp a b := by
  simp only [symp, QuadRing.mul_re, QuadRing.mul_im, QuadRing.intCast_re, QuadRing.intCast_im]
  ring

private lemma symp_int_mul_right {β : ℕ} (n : ℤ) (a b : QuadRing β) :
    symp a (((n : ℤ) : QuadRing β) * b) = n * symp a b := by
  simp only [symp, QuadRing.mul_re, QuadRing.mul_im, QuadRing.intCast_re, QuadRing.intCast_im]
  ring

/-- `N ∣ symp k z` for all `k : QuadRing β` iff `(N : QuadRing β) ∣ z`. -/
private lemma intCast_dvd_of_forall_symp_dvd {β : ℕ} {N : ℕ} {z : QuadRing β}
    (h : ∀ k : QuadRing β, (N : ℤ) ∣ symp k z) : ((N : ℤ) : QuadRing β) ∣ z := by
  have h1 : (N : ℤ) ∣ z.im := by
    have := h ⟨1, 0⟩; simpa [symp] using this
  have h2 : (N : ℤ) ∣ z.re := by
    have := h ⟨0, -1⟩; simpa [symp] using this
  obtain ⟨q₁, hq1⟩ := h2
  obtain ⟨q₂, hq2⟩ := h1
  refine ⟨⟨q₁, q₂⟩, ?_⟩
  apply QuadRing.ext <;> simp [QuadRing.mul_re, QuadRing.mul_im, hq1, hq2]

/-- Two elements of `QuadRing β` are coprime if every common divisor has norm `1`. -/
private def IsCoprimeQuad {β : ℕ} (a b : QuadRing β) : Prop :=
  ∀ g : QuadRing β, g ∣ a → g ∣ b → g.norm = 1

private lemma isCoprimeQuad_iff_bezout {β : ℕ} (hβ : β = 0 ∨ β = 1) (a b : QuadRing β) :
    IsCoprimeQuad a b ↔ ∃ s t : QuadRing β, s * a + t * b = 1 := by
  constructor
  · intro hcop
    obtain ⟨d, s, t, hda, hdb, hst⟩ := QuadRing.exists_bezout (hβ := hβ) a b
    have hd1 : d.norm = 1 := hcop d hda hdb
    obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp ((QuadRing.isUnit_iff_norm_eq_one (hβ := hβ) d).mpr hd1)
    refine ⟨u * s, u * t, ?_⟩
    calc (u * s) * a + (u * t) * b = u * (s * a + t * b) := by ring
      _ = u * d := by rw [hst]
      _ = d * u := mul_comm _ _
      _ = 1 := hu
  · rintro ⟨s, t, hst⟩ g hga hgb
    have hg1 : g ∣ (1 : QuadRing β) := by
      rw [← hst]; exact dvd_add (dvd_mul_of_dvd_right hga s) (dvd_mul_of_dvd_right hgb t)
    exact (QuadRing.isUnit_iff_norm_eq_one (hβ := hβ) g).mp (isUnit_of_dvd_one hg1)

private lemma isCoprimeQuad_symm {β : ℕ} {a b : QuadRing β} (h : IsCoprimeQuad a b) :
    IsCoprimeQuad b a := fun g hgb hga => h g hga hgb

private lemma isCoprimeQuad_mul_left {β : ℕ} (hβ : β = 0 ∨ β = 1) {a b c : QuadRing β}
    (ha : IsCoprimeQuad a c) (hb : IsCoprimeQuad b c) : IsCoprimeQuad (a * b) c := by
  rw [isCoprimeQuad_iff_bezout hβ] at ha hb ⊢
  obtain ⟨s₁, t₁, h1⟩ := ha
  obtain ⟨s₂, t₂, h2⟩ := hb
  refine ⟨s₁ * s₂, s₁ * a * t₂ + t₁ * s₂ * b + t₁ * t₂ * c, ?_⟩
  have hmul : (s₁ * a + t₁ * c) * (s₂ * b + t₂ * c) = 1 := by rw [h1, h2, mul_one]
  linear_combination hmul

private lemma isCoprimeQuad_conj_iff {β : ℕ} {a b : QuadRing β} :
    IsCoprimeQuad a.conj b.conj ↔ IsCoprimeQuad a b := by
  constructor
  · intro h g hga hgb
    have hg1 : g.conj ∣ a.conj := by obtain ⟨k, rfl⟩ := hga; exact ⟨k.conj, QuadRing.conj_mul g k⟩
    have hg2 : g.conj ∣ b.conj := by obtain ⟨k, rfl⟩ := hgb; exact ⟨k.conj, QuadRing.conj_mul g k⟩
    simpa [QuadRing.norm_conj] using h g.conj hg1 hg2
  · intro h g hga hgb
    have hg1 : g.conj ∣ a := by
      obtain ⟨k, hk⟩ := hga
      refine ⟨k.conj, ?_⟩
      have := congrArg QuadRing.conj hk
      rw [QuadRing.conj_conj, QuadRing.conj_mul] at this; exact this
    have hg2 : g.conj ∣ b := by
      obtain ⟨k, hk⟩ := hgb
      refine ⟨k.conj, ?_⟩
      have := congrArg QuadRing.conj hk
      rw [QuadRing.conj_conj, QuadRing.conj_mul] at this; exact this
    simpa [QuadRing.norm_conj] using h g.conj hg1 hg2

private lemma isCoprimeQuad_of_dvd_sub {β : ℕ} {z w f : QuadRing β}
    (hsub : f ∣ z - w) (hw : IsCoprimeQuad w f) : IsCoprimeQuad z f := by
  intro g hgz hgf
  have hgw : g ∣ w := by
    have : w = z - (z - w) := by ring
    rw [this]; exact dvd_sub hgz (dvd_trans hgf hsub)
  exact hw g hgw hgf

private lemma isCoprimeQuad_intCast_of_coprime_norm {β : ℕ} (hβ : β = 0 ∨ β = 1) {z : QuadRing β} {M : ℕ}
    (hcop : Nat.Coprime z.norm M) : IsCoprimeQuad z ((M : ℤ) : QuadRing β) := by
  intro g hgz hgM
  have hgn1 : g.norm ∣ z.norm := by
    obtain ⟨k, rfl⟩ := hgz; rw [QuadRing.norm_mul (hβ := hβ)]; exact dvd_mul_right _ _
  have hgn2 : g.norm ∣ M ^ 2 := by
    obtain ⟨k, hk⟩ := hgM
    have := congrArg QuadRing.norm hk
    rw [QuadRing.norm_intCast (hβ := hβ), Int.natAbs_natCast, QuadRing.norm_mul (hβ := hβ)] at this
    exact ⟨k.norm, this⟩
  have hcop2 : Nat.Coprime z.norm (M ^ 2) := hcop.pow_right 2
  exact Nat.eq_one_of_dvd_one (hcop2 ▸ Nat.dvd_gcd hgn1 hgn2)

private lemma isCoprimeQuad_of_dvd_right {β : ℕ} {z f M : QuadRing β}
    (hfM : f ∣ M) (hcop : IsCoprimeQuad z M) : IsCoprimeQuad z f :=
  fun g hgz hgf => hcop g hgz (dvd_trans hgf hfM)

/-- Cancellation of nonzero factor in `QuadRing β`. -/
private lemma quad_mul_left_cancel {β : ℕ} (hβ : β = 0 ∨ β = 1) {a b c : QuadRing β}
    (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h0 : a * (b - c) = 0 := by linear_combination h
  rcases (QuadRing.mul_eq_zero_iff (hβ := hβ) a (b - c)).mp h0 with rfl | hbc
  · exact absurd rfl ha
  · exact sub_eq_zero.mp hbc

/-- Norm divisibility: if `g ∣ f` and `g.norm = f.norm` with `f ≠ 0`, then `f ∣ g`. -/
private lemma dvd_of_dvd_of_norm_eq {β : ℕ} (hβ : β = 0 ∨ β = 1) {g f : QuadRing β}
    (hgf : g ∣ f) (hnorm : g.norm = f.norm) (hf : f ≠ 0) : f ∣ g := by
  obtain ⟨k, hk⟩ := hgf
  have hfn : 0 < f.norm := (QuadRing.norm_pos_iff (hβ := hβ) f).mpr hf
  have hkn : k.norm = 1 := by
    have h1 := congrArg QuadRing.norm hk
    rw [QuadRing.norm_mul (hβ := hβ), hnorm] at h1
    exact Nat.eq_of_mul_eq_mul_left hfn (by simpa using h1.symm)
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp ((QuadRing.isUnit_iff_norm_eq_one (hβ := hβ) k).mpr hkn)
  exact ⟨u, by calc g = g * 1 := (mul_one g).symm
    _ = g * (k * u) := by rw [hu]
    _ = (g * k) * u := (mul_assoc _ _ _).symm
    _ = f * u := by rw [← hk]⟩

/-- Existence and properties of the primitive conductor `f₀` of a multiplicative character `mc`. -/
private structure PrimCondData {β : ℕ} (mc : QuadRing.MultCharData β) where
  f₀ : QuadRing β
  hf₀_ne : f₀ ≠ 0
  hf₀_dvd_M : f₀ ∣ ((mc.M : ℤ) : QuadRing β)
  hf₀_conj : f₀ ∣ f₀.conj
  periodic_all : ∀ z w : QuadRing β, f₀ ∣ z - w → mc.ψ z = mc.ψ w
  coprime_iff : ∀ z : QuadRing β, IsCoprimeQuad z f₀ ↔ Nat.Coprime z.norm mc.M
  primitive : ∀ g : QuadRing β, g ∣ f₀ → g.norm < f₀.norm →
    ∃ u : QuadRing β, IsCoprimeQuad u f₀ ∧ g ∣ u - 1 ∧ mc.ψ u ≠ 1

private lemma exists_primCondData {β : ℕ} (mc : QuadRing.MultCharData β)
    (hconj : ∀ z : QuadRing β, mc.ψ z.conj = star (mc.ψ z))
    (hnorm1 : ∀ z : QuadRing β, Nat.Coprime z.norm mc.M → ‖mc.ψ z‖ = 1)
    (hram : ∀ f : QuadRing β, f ≠ 0 → f ∣ ((mc.M : ℤ) : QuadRing β) →
      (∀ z w : QuadRing β, Nat.Coprime z.norm mc.M → Nat.Coprime w.norm mc.M →
        f ∣ z - w → mc.ψ z = mc.ψ w) →
      ∀ z : QuadRing β, IsCoprimeQuad z f → Nat.Coprime z.norm mc.M) :
    Nonempty (PrimCondData mc) := by
  let hβ := mc.hβ
  let IsPeriod : QuadRing β → Prop := fun f =>
    f ≠ 0 ∧ f ∣ ((mc.M : ℤ) : QuadRing β) ∧
      ∀ z w : QuadRing β, Nat.Coprime z.norm mc.M → Nat.Coprime w.norm mc.M →
        f ∣ z - w → mc.ψ z = mc.ψ w
  have hM_per : IsPeriod ((mc.M : ℤ) : QuadRing β) := by
    refine ⟨?_, dvd_rfl, fun z w _ _ hsub => ?_⟩
    · intro h0
      have hre := congrArg QuadRing.re h0
      simp only [QuadRing.intCast_re, QuadRing.zero_re] at hre
      exact (Nat.cast_ne_zero.mpr mc.hM.ne') hre
    · obtain ⟨k, hk⟩ := hsub
      have hzw : z = ⟨w.re + (mc.M : ℤ) * k.re, w.im + (mc.M : ℤ) * k.im⟩ := by
        have h1 : z = w + ((mc.M : ℤ) : QuadRing β) * k := by linear_combination hk
        rw [h1]; apply QuadRing.ext <;> simp [QuadRing.mul_re, QuadRing.mul_im]
      rw [hzw, mc.periodic]
  let P : ℕ → Prop := fun n => ∃ f : QuadRing β, f.norm = n ∧ IsPeriod f
  have hP_ne : ∃ n, P n := ⟨((mc.M : ℤ) : QuadRing β).norm, ((mc.M : ℤ) : QuadRing β), rfl, hM_per⟩
  classical
  let n₀ : ℕ := Nat.find hP_ne
  obtain ⟨f₀, hf₀_norm, hf₀_ne, hf₀_dvd_M, hf₀_per⟩ := Nat.find_spec hP_ne
  have hmin : ∀ f : QuadRing β, IsPeriod f → f₀.norm ≤ f.norm := fun f hf => by
    rw [hf₀_norm]; exact Nat.find_min' hP_ne ⟨f, rfl, hf⟩
  have hcop_iff : ∀ z : QuadRing β, IsCoprimeQuad z f₀ ↔ Nat.Coprime z.norm mc.M := by
    intro z
    refine ⟨hram f₀ hf₀_ne hf₀_dvd_M hf₀_per z, fun hcop => ?_⟩
    exact isCoprimeQuad_of_dvd_right hf₀_dvd_M (isCoprimeQuad_intCast_of_coprime_norm hβ hcop)
  have hper_all : ∀ z w : QuadRing β, f₀ ∣ z - w → mc.ψ z = mc.ψ w := by
    intro z w hsub
    by_cases hcz : IsCoprimeQuad z f₀
    · have hcw : IsCoprimeQuad w f₀ := by
        have hsub' : f₀ ∣ w - z := by obtain ⟨k, hk⟩ := hsub; exact ⟨-k, by linear_combination -hk⟩
        exact isCoprimeQuad_of_dvd_sub hsub' hcz
      exact hf₀_per z w ((hcop_iff z).mp hcz) ((hcop_iff w).mp hcw) hsub
    · have hcw : ¬ IsCoprimeQuad w f₀ := fun hw => hcz (isCoprimeQuad_of_dvd_sub hsub hw)
      rw [mc.vanish_not_coprime z (mt (hcop_iff z).mpr hcz),
        mc.vanish_not_coprime w (mt (hcop_iff w).mpr hcw)]
  have hconj_per : IsPeriod f₀.conj := by
    refine ⟨?_, ?_, fun z w hz hw hsub => ?_⟩
    · intro h0
      have := congrArg QuadRing.conj h0
      rw [QuadRing.conj_conj] at this; exact hf₀_ne this
    · obtain ⟨k, hk⟩ := hf₀_dvd_M
      refine ⟨k.conj, ?_⟩
      have := congrArg QuadRing.conj hk
      rw [QuadRing.conj_mul] at this
      have hMc : (((mc.M : ℤ) : QuadRing β)).conj = ((mc.M : ℤ) : QuadRing β) := by
        apply QuadRing.ext <;> simp [QuadRing.conj]
      rwa [hMc] at this
    · have hzc : Nat.Coprime z.conj.norm mc.M := by rwa [QuadRing.norm_conj]
      have hwc : Nat.Coprime w.conj.norm mc.M := by rwa [QuadRing.norm_conj]
      have hsubc : f₀ ∣ z.conj - w.conj := by
        obtain ⟨k, hk⟩ := hsub
        refine ⟨k.conj, ?_⟩
        have h1 := congrArg QuadRing.conj hk
        have hsub_conj : (z - w).conj = z.conj - w.conj := by
          apply QuadRing.ext <;> simp [QuadRing.conj] <;> ring
        rw [hsub_conj, QuadRing.conj_mul, QuadRing.conj_conj] at h1
        exact h1
      have hEq := hf₀_per z.conj w.conj hzc hwc hsubc
      rw [hconj z, hconj w] at hEq
      exact star_injective hEq
  -- Prove `f₀ ∣ f₀.conj` via gcd of `f₀` and `f₀.conj`
  have hf₀_conj : f₀ ∣ f₀.conj := by
    obtain ⟨d, s, t, hdf0, hdf0c, hst⟩ := QuadRing.exists_bezout (hβ := hβ) f₀ f₀.conj
    have hd_ne : d ≠ 0 := by
      intro hd0; rw [hd0, zero_dvd_iff] at hdf0; exact hf₀_ne hdf0
    have hd_per : IsPeriod d := by
      refine ⟨hd_ne, dvd_trans hdf0 hf₀_dvd_M, fun z w hz hw hsub => ?_⟩
      obtain ⟨c, hc⟩ := hsub
      let u : QuadRing β := w + (c * s) * f₀
      have hu_sub_w : f₀ ∣ u - w := ⟨c * s, by dsimp only [u]; ring⟩
      have hu_cop : Nat.Coprime u.norm mc.M := by
        rw [← hcop_iff u]
        exact isCoprimeQuad_of_dvd_sub hu_sub_w ((hcop_iff w).mpr hw)
      have hz_sub_u : f₀.conj ∣ z - u := ⟨c * t, by
        dsimp only [u]
        have hzw : z - w = c * (s * f₀ + t * f₀.conj) := by rw [← hst, hc]; ring
        linear_combination hzw⟩
      calc mc.ψ z = mc.ψ u := hconj_per.2.2 z u hz hu_cop hz_sub_u
        _ = mc.ψ w := hf₀_per u w hu_cop hw hu_sub_w
    have hd_norm_ge : f₀.norm ≤ d.norm := hmin d hd_per
    have hd_norm_le : d.norm ≤ f₀.norm := by
      obtain ⟨k, hk⟩ := hdf0
      have hfn : 0 < f₀.norm := (QuadRing.norm_pos_iff (hβ := hβ) f₀).mpr hf₀_ne
      have h1 := congrArg QuadRing.norm hk
      rw [QuadRing.norm_mul (hβ := hβ)] at h1
      have hk0 : 0 < k.norm := by
        by_contra h0
        have hk0' : k.norm = 0 := by omega
        rw [hk0', mul_zero] at h1; omega
      nlinarith
    have hf0_dvd_d : f₀ ∣ d := dvd_of_dvd_of_norm_eq hβ hdf0 (le_antisymm hd_norm_le hd_norm_ge) hf₀_ne
    exact dvd_trans hf0_dvd_d hdf0c
  -- Primitivity of `f₀`
  have hprim : ∀ g : QuadRing β, g ∣ f₀ → g.norm < f₀.norm →
      ∃ u : QuadRing β, IsCoprimeQuad u f₀ ∧ g ∣ u - 1 ∧ mc.ψ u ≠ 1 := by
    intro g hgf hglt
    have hg_ne : g ≠ 0 := by
      intro hg0; rw [hg0, zero_dvd_iff] at hgf; exact hf₀_ne hgf
    have hg_not_per : ¬ IsPeriod g := fun hgp => absurd (hmin g hgp) (not_le_of_gt hglt)
    have hnot : ¬ ∀ z w : QuadRing β, Nat.Coprime z.norm mc.M → Nat.Coprime w.norm mc.M →
        g ∣ z - w → mc.ψ z = mc.ψ w := fun hall =>
      hg_not_per ⟨hg_ne, dvd_trans hgf hf₀_dvd_M, hall⟩
    simp only [not_forall] at hnot
    obtain ⟨z, w, hz, hw, hsub, hne⟩ := hnot
    have hwc : IsCoprimeQuad w f₀ := (hcop_iff w).mpr hw
    obtain ⟨winv, t, hbez⟩ := (isCoprimeQuad_iff_bezout hβ w f₀).mp hwc
    let u : QuadRing β := z * winv
    have hwinv_cop : IsCoprimeQuad winv f₀ :=
      (isCoprimeQuad_iff_bezout hβ winv f₀).mpr ⟨w, t, by linear_combination hbez⟩
    have hu_cop : IsCoprimeQuad u f₀ :=
      isCoprimeQuad_mul_left hβ ((hcop_iff z).mpr hz) hwinv_cop
    have hgu : g ∣ u - 1 := by
      have h1 : u - 1 = (z - w) * winv - t * f₀ := by dsimp only [u]; linear_combination hbez
      rw [h1]
      exact dvd_sub (dvd_mul_of_dvd_left hsub winv) (dvd_mul_of_dvd_right hgf t)
    have hψw_ne : mc.ψ w ≠ 0 := by
      intro h0; have h1 := hnorm1 w hw; rw [h0, norm_zero] at h1; norm_num at h1
    have hψ_winv : mc.ψ winv * mc.ψ w = 1 := by
      rw [← mc.map_mul]
      have hww : f₀ ∣ winv * w - 1 := ⟨-t, by linear_combination hbez⟩
      rw [hper_all (winv * w) 1 hww, mc.map_one]
    have hψu_ne : mc.ψ u ≠ 1 := by
      intro h1
      have hmul : mc.ψ z * mc.ψ winv = 1 := by simpa [u, mc.map_mul] using h1
      have heq : mc.ψ z = mc.ψ w := by
        calc mc.ψ z = mc.ψ z * (mc.ψ winv * mc.ψ w) := by rw [hψ_winv, mul_one]
          _ = (mc.ψ z * mc.ψ winv) * mc.ψ w := by ring
          _ = mc.ψ w := by rw [hmul, one_mul]
      exact hne heq
    exact ⟨u, hu_cop, hgu, hψu_ne⟩
  exact ⟨⟨f₀, hf₀_ne, hf₀_dvd_M, hf₀_conj, hper_all, hcop_iff, hprim⟩⟩

/-- Canonical representative of `z : QuadRing β` in `Finset.range N ×ˢ Finset.range N`. -/
private def modBox {β : ℕ} (N : ℕ) (z : QuadRing β) : ℕ × ℕ :=
  ((z.re % (N : ℤ)).toNat, (z.im % (N : ℤ)).toNat)

private lemma modBox_mem {β : ℕ} {N : ℕ} (hN : 0 < N) (z : QuadRing β) :
    modBox N z ∈ Finset.range N ×ˢ Finset.range N := by
  have hNZ : (0 : ℤ) < N := Nat.cast_pos.mpr hN
  simp only [modBox, Finset.mem_product, Finset.mem_range]
  exact ⟨by have := Int.emod_nonneg z.re hNZ.ne'; have := Int.emod_lt_of_pos z.re hNZ; omega,
         by have := Int.emod_nonneg z.im hNZ.ne'; have := Int.emod_lt_of_pos z.im hNZ; omega⟩

private lemma intCast_dvd_sub_modBox {β : ℕ} {N : ℕ} (hN : 0 < N) (z : QuadRing β) :
    ((N : ℤ) : QuadRing β) ∣ z - ⟨((modBox N z).1 : ℤ), ((modBox N z).2 : ℤ)⟩ := by
  have hNZ : (0 : ℤ) < N := Nat.cast_pos.mpr hN
  have h1 : (((modBox N z).1 : ℤ)) = z.re % (N : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg z.re hNZ.ne')
  have h2 : (((modBox N z).2 : ℤ)) = z.im % (N : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg z.im hNZ.ne')
  refine ⟨⟨z.re / (N : ℤ), z.im / (N : ℤ)⟩, ?_⟩
  apply QuadRing.ext
  · simp only [QuadRing.sub_re, QuadRing.mul_re, QuadRing.intCast_re, QuadRing.intCast_im,
      zero_mul, sub_zero, h1]
    linarith [Int.emod_add_mul_ediv z.re (N : ℤ)]
  · simp only [QuadRing.sub_im, QuadRing.mul_im, QuadRing.intCast_re, QuadRing.intCast_im,
      zero_mul, add_zero, h2]
    linarith [Int.emod_add_mul_ediv z.im (N : ℤ)]

private lemma modBox_eq_of_mem {β : ℕ} {N : ℕ} {r : ℕ × ℕ} (hr : r ∈ Finset.range N ×ˢ Finset.range N) :
    modBox N (⟨(r.1 : ℤ), (r.2 : ℤ)⟩ : QuadRing β) = r := by
  simp only [Finset.mem_product, Finset.mem_range] at hr
  simp only [modBox]
  ext
  · have : ((r.1 : ℤ) % (N : ℤ)) = (r.1 : ℤ) := by
      exact_mod_cast Nat.mod_eq_of_lt hr.1
    rw [this]; exact Int.toNat_natCast r.1
  · have : ((r.2 : ℤ) % (N : ℤ)) = (r.2 : ℤ) := by
      exact_mod_cast Nat.mod_eq_of_lt hr.2
    rw [this]; exact Int.toNat_natCast r.2

/-- Multiplication by `u` with `IsCoprimeQuad u (N : QuadRing β)` permutes `Finset.range N ×ˢ Finset.range N` via `modBox`. -/
private lemma sum_modBox_mul_bij {β : ℕ} (hβ : β = 0 ∨ β = 1) {N : ℕ} (hN : 0 < N)
    (u : QuadRing β) (hu : IsCoprimeQuad u ((N : ℤ) : QuadRing β))
    (g : QuadRing β → ℂ)
    (hg_per : ∀ z w : QuadRing β, ((N : ℤ) : QuadRing β) ∣ z - w → g z = g w) :
    (∑ r ∈ Finset.range N ×ˢ Finset.range N, g (u * ⟨(r.1 : ℤ), (r.2 : ℤ)⟩)) =
      ∑ r ∈ Finset.range N ×ˢ Finset.range N, g ⟨(r.1 : ℤ), (r.2 : ℤ)⟩ := by
  obtain ⟨uinv, t, hbez⟩ := (isCoprimeQuad_iff_bezout hβ u ((N : ℤ) : QuadRing β)).mp hu
  refine Finset.sum_bij (fun r _ => modBox N (u * ⟨(r.1 : ℤ), (r.2 : ℤ)⟩))
    (fun r _ => modBox_mem hN _) ?_ ?_ ?_
  · intro r₁ hr₁ r₂ hr₂ hEq
    have h1 := intCast_dvd_sub_modBox (β := β) hN (u * (⟨(r₁.1 : ℤ), (r₁.2 : ℤ)⟩ : QuadRing β))
    have h2 := intCast_dvd_sub_modBox (β := β) hN (u * (⟨(r₂.1 : ℤ), (r₂.2 : ℤ)⟩ : QuadRing β))
    rw [hEq] at h1
    have hdiff : ((N : ℤ) : QuadRing β) ∣ u * ((⟨(r₁.1 : ℤ), (r₁.2 : ℤ)⟩ : QuadRing β) - ⟨(r₂.1 : ℤ), (r₂.2 : ℤ)⟩) := by
      have : u * ((⟨(r₁.1 : ℤ), (r₁.2 : ℤ)⟩ : QuadRing β) - ⟨(r₂.1 : ℤ), (r₂.2 : ℤ)⟩) =
          (u * ⟨(r₁.1 : ℤ), (r₁.2 : ℤ)⟩ - ⟨((modBox N (u * (⟨(r₂.1 : ℤ), (r₂.2 : ℤ)⟩ : QuadRing β))).1 : ℤ),
            ((modBox N (u * (⟨(r₂.1 : ℤ), (r₂.2 : ℤ)⟩ : QuadRing β))).2 : ℤ)⟩) -
          (u * ⟨(r₂.1 : ℤ), (r₂.2 : ℤ)⟩ - ⟨((modBox N (u * (⟨(r₂.1 : ℤ), (r₂.2 : ℤ)⟩ : QuadRing β))).1 : ℤ),
            ((modBox N (u * (⟨(r₂.1 : ℤ), (r₂.2 : ℤ)⟩ : QuadRing β))).2 : ℤ)⟩) := by ring
      rw [this]; exact dvd_sub h1 h2
    have hr_diff : ((N : ℤ) : QuadRing β) ∣
        (⟨(r₁.1 : ℤ), (r₁.2 : ℤ)⟩ - ⟨(r₂.1 : ℤ), (r₂.2 : ℤ)⟩ : QuadRing β) := by
      set d := (⟨(r₁.1 : ℤ), (r₁.2 : ℤ)⟩ - ⟨(r₂.1 : ℤ), (r₂.2 : ℤ)⟩ : QuadRing β)
      have hdecomp : d = uinv * (u * d) + (t * d) * ((N : ℤ) : QuadRing β) := by
        linear_combination d * hbez.symm
      rw [hdecomp]
      exact dvd_add (dvd_mul_of_dvd_right hdiff uinv) (dvd_mul_left _ _)
    obtain ⟨k, hk⟩ := hr_diff
    simp only [Finset.mem_product, Finset.mem_range] at hr₁ hr₂
    have hre := congrArg QuadRing.re hk
    have him := congrArg QuadRing.im hk
    simp only [QuadRing.sub_re, QuadRing.sub_im, QuadRing.mul_re, QuadRing.mul_im,
      QuadRing.intCast_re, QuadRing.intCast_im, zero_mul, sub_zero, add_zero] at hre him
    have hk1 : k.re = 0 := by
      have h1 : (r₁.1 : ℤ) < N := by exact_mod_cast hr₁.1
      have h2 : (r₂.1 : ℤ) < N := by exact_mod_cast hr₂.1
      nlinarith
    have hk2 : k.im = 0 := by
      have h1 : (r₁.2 : ℤ) < N := by exact_mod_cast hr₁.2
      have h2 : (r₂.2 : ℤ) < N := by exact_mod_cast hr₂.2
      nlinarith
    rw [hk1, mul_zero] at hre
    rw [hk2, mul_zero] at him
    ext <;> omega
  · intro s hs
    let r0 := modBox N (uinv * (⟨(s.1 : ℤ), (s.2 : ℤ)⟩ : QuadRing β))
    refine ⟨r0, modBox_mem hN _, ?_⟩
    have hr0 := intCast_dvd_sub_modBox (β := β) hN (uinv * (⟨(s.1 : ℤ), (s.2 : ℤ)⟩ : QuadRing β))
    have hprod : ((N : ℤ) : QuadRing β) ∣
        u * ⟨(r0.1 : ℤ), (r0.2 : ℤ)⟩ - ⟨(s.1 : ℤ), (s.2 : ℤ)⟩ := by
      set zs : QuadRing β := ⟨(s.1 : ℤ), (s.2 : ℤ)⟩
      have h1 : u * ⟨(r0.1 : ℤ), (r0.2 : ℤ)⟩ - zs =
          -(u * (uinv * zs - ⟨(r0.1 : ℤ), (r0.2 : ℤ)⟩)) - (t * zs) * ((N : ℤ) : QuadRing β) := by
        linear_combination zs * hbez
      rw [h1]
      exact dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_right hr0 u)) (dvd_mul_left _ _)
    obtain ⟨k, hk⟩ := hprod
    have hre : (u * (⟨(r0.1 : ℤ), (r0.2 : ℤ)⟩ : QuadRing β)).re - (s.1 : ℤ) = (N : ℤ) * k.re := by
      have h := congrArg QuadRing.re hk
      rw [QuadRing.sub_re] at h
      have hr : (((N : ℤ) : QuadRing β) * k).re = (N : ℤ) * k.re := by simp
      rw [hr] at h; exact h
    have him : (u * (⟨(r0.1 : ℤ), (r0.2 : ℤ)⟩ : QuadRing β)).im - (s.2 : ℤ) = (N : ℤ) * k.im := by
      have h := congrArg QuadRing.im hk
      rw [QuadRing.sub_im] at h
      have hi : (((N : ℤ) : QuadRing β) * k).im = (N : ℤ) * k.im := by simp
      rw [hi] at h; exact h
    have hmod_re : (u * (⟨(r0.1 : ℤ), (r0.2 : ℤ)⟩ : QuadRing β)).re % (N : ℤ) = (s.1 : ℤ) % (N : ℤ) := by
      have : (u * (⟨(r0.1 : ℤ), (r0.2 : ℤ)⟩ : QuadRing β)).re = (s.1 : ℤ) + (N : ℤ) * k.re := by linarith
      rw [this, Int.add_mul_emod_self_left]
    have hmod_im : (u * (⟨(r0.1 : ℤ), (r0.2 : ℤ)⟩ : QuadRing β)).im % (N : ℤ) = (s.2 : ℤ) % (N : ℤ) := by
      have : (u * (⟨(r0.1 : ℤ), (r0.2 : ℤ)⟩ : QuadRing β)).im = (s.2 : ℤ) + (N : ℤ) * k.im := by linarith
      rw [this, Int.add_mul_emod_self_left]
    have hEq : modBox N (u * ⟨(r0.1 : ℤ), (r0.2 : ℤ)⟩) = modBox N (⟨(s.1 : ℤ), (s.2 : ℤ)⟩ : QuadRing β) := by
      simp only [modBox, hmod_re, hmod_im]
    rw [hEq, modBox_eq_of_mem hs]
  · intro r _
    exact hg_per _ _ (intCast_dvd_sub_modBox hN _)

/-- Translation by any `a : QuadRing β` permutes `Finset.range N ×ˢ Finset.range N` via `modBox`. -/
private lemma sum_modBox_add_bij {β : ℕ} {N : ℕ} (hN : 0 < N)
    (a : QuadRing β) (g : QuadRing β → ℂ)
    (hg_per : ∀ z w : QuadRing β, ((N : ℤ) : QuadRing β) ∣ z - w → g z = g w) :
    (∑ r ∈ Finset.range N ×ˢ Finset.range N, g (⟨(r.1 : ℤ), (r.2 : ℤ)⟩ + a)) =
      ∑ r ∈ Finset.range N ×ˢ Finset.range N, g ⟨(r.1 : ℤ), (r.2 : ℤ)⟩ := by
  refine Finset.sum_bij (fun r _ => modBox N (⟨(r.1 : ℤ), (r.2 : ℤ)⟩ + a))
    (fun r _ => modBox_mem hN _) ?_ ?_ ?_
  · intro r₁ hr₁ r₂ hr₂ hEq
    have h1 := intCast_dvd_sub_modBox (β := β) hN ((⟨(r₁.1 : ℤ), (r₁.2 : ℤ)⟩ : QuadRing β) + a)
    have h2 := intCast_dvd_sub_modBox (β := β) hN ((⟨(r₂.1 : ℤ), (r₂.2 : ℤ)⟩ : QuadRing β) + a)
    rw [hEq] at h1
    have hdiff : ((N : ℤ) : QuadRing β) ∣
        (⟨(r₁.1 : ℤ), (r₁.2 : ℤ)⟩ - ⟨(r₂.1 : ℤ), (r₂.2 : ℤ)⟩ : QuadRing β) := by
      have : (⟨(r₁.1 : ℤ), (r₁.2 : ℤ)⟩ - ⟨(r₂.1 : ℤ), (r₂.2 : ℤ)⟩ : QuadRing β) =
          (⟨(r₁.1 : ℤ), (r₁.2 : ℤ)⟩ + a - ⟨((modBox N ((⟨(r₂.1 : ℤ), (r₂.2 : ℤ)⟩ : QuadRing β) + a)).1 : ℤ),
            ((modBox N ((⟨(r₂.1 : ℤ), (r₂.2 : ℤ)⟩ : QuadRing β) + a)).2 : ℤ)⟩) -
          (⟨(r₂.1 : ℤ), (r₂.2 : ℤ)⟩ + a - ⟨((modBox N ((⟨(r₂.1 : ℤ), (r₂.2 : ℤ)⟩ : QuadRing β) + a)).1 : ℤ),
            ((modBox N ((⟨(r₂.1 : ℤ), (r₂.2 : ℤ)⟩ : QuadRing β) + a)).2 : ℤ)⟩) := by ring
      rw [this]; exact dvd_sub h1 h2
    obtain ⟨k, hk⟩ := hdiff
    simp only [Finset.mem_product, Finset.mem_range] at hr₁ hr₂
    have hre := congrArg QuadRing.re hk
    have him := congrArg QuadRing.im hk
    simp only [QuadRing.sub_re, QuadRing.sub_im, QuadRing.mul_re, QuadRing.mul_im,
      QuadRing.intCast_re, QuadRing.intCast_im, zero_mul, sub_zero, add_zero] at hre him
    have hk1 : k.re = 0 := by
      have h1 : (r₁.1 : ℤ) < N := by exact_mod_cast hr₁.1
      have h2 : (r₂.1 : ℤ) < N := by exact_mod_cast hr₂.1
      nlinarith
    have hk2 : k.im = 0 := by
      have h1 : (r₁.2 : ℤ) < N := by exact_mod_cast hr₁.2
      have h2 : (r₂.2 : ℤ) < N := by exact_mod_cast hr₂.2
      nlinarith
    rw [hk1, mul_zero] at hre
    rw [hk2, mul_zero] at him
    ext <;> omega
  · intro s hs
    let r0 := modBox N ((⟨(s.1 : ℤ), (s.2 : ℤ)⟩ : QuadRing β) - a)
    refine ⟨r0, modBox_mem hN _, ?_⟩
    have hr0 := intCast_dvd_sub_modBox (β := β) hN ((⟨(s.1 : ℤ), (s.2 : ℤ)⟩ : QuadRing β) - a)
    have hsum : ((N : ℤ) : QuadRing β) ∣
        (⟨(r0.1 : ℤ), (r0.2 : ℤ)⟩ + a) - ⟨(s.1 : ℤ), (s.2 : ℤ)⟩ := by
      have : (⟨(r0.1 : ℤ), (r0.2 : ℤ)⟩ + a) - ⟨(s.1 : ℤ), (s.2 : ℤ)⟩ =
          -(⟨(s.1 : ℤ), (s.2 : ℤ)⟩ - a - ⟨(r0.1 : ℤ), (r0.2 : ℤ)⟩) := by ring
      rw [this]; exact dvd_neg.mpr hr0
    obtain ⟨k, hk⟩ := hsum
    have hre := congrArg QuadRing.re hk
    have him := congrArg QuadRing.im hk
    simp only [QuadRing.sub_re, QuadRing.sub_im, QuadRing.mul_re, QuadRing.mul_im,
      QuadRing.intCast_re, QuadRing.intCast_im, zero_mul, sub_zero, add_zero] at hre him
    have hmod_re : (⟨(r0.1 : ℤ), (r0.2 : ℤ)⟩ + a).re % (N : ℤ) = (s.1 : ℤ) % (N : ℤ) := by
      have : (⟨(r0.1 : ℤ), (r0.2 : ℤ)⟩ + a).re = (s.1 : ℤ) + (N : ℤ) * k.re := by linarith
      rw [this, Int.add_mul_emod_self_left]
    have hmod_im : (⟨(r0.1 : ℤ), (r0.2 : ℤ)⟩ + a).im % (N : ℤ) = (s.2 : ℤ) % (N : ℤ) := by
      have : (⟨(r0.1 : ℤ), (r0.2 : ℤ)⟩ + a).im = (s.2 : ℤ) + (N : ℤ) * k.im := by linarith
      rw [this, Int.add_mul_emod_self_left]
    have hEq : modBox N (⟨(r0.1 : ℤ), (r0.2 : ℤ)⟩ + a) = modBox N (⟨(s.1 : ℤ), (s.2 : ℤ)⟩ : QuadRing β) := by
      simp only [modBox, hmod_re, hmod_im]
    rw [hEq, modBox_eq_of_mem hs]
  · intro r _
    exact hg_per _ _ (intCast_dvd_sub_modBox hN _)

/-- The 2D Gauss sum `G(w) = ∑_{r ∈ [0, N)^2} ψ(r) * exp(2πi * symp(r, w) / N)`. -/
private noncomputable def quadGaussSum {β : ℕ} (mc : QuadRing.MultCharData β) (N : ℕ) (w : QuadRing β) : ℂ :=
  ∑ r ∈ Finset.range N ×ˢ Finset.range N,
    mc.ψ ⟨(r.1 : ℤ), (r.2 : ℤ)⟩ * eUnit ((symp ⟨(r.1 : ℤ), (r.2 : ℤ)⟩ w : ℝ) / (N : ℝ))

/-- **2D Primitive Gauss Sum Factorization Theorem:**
For a primitive conductor `pc : PrimCondData mc` with `N = pc.f₀.norm`:
1. `quadGaussSum mc N w = 0` whenever `¬ pc.f₀ ∣ w`;
2. `quadGaussSum mc N (pc.f₀ * w') = quadGaussSum mc N pc.f₀ * mc.ψ w'` for ALL `w' : QuadRing β`! -/
private lemma quadGaussSum_vanish_of_not_dvd {β : ℕ} (mc : QuadRing.MultCharData β) (pc : PrimCondData mc)
    (w : QuadRing β) (hndvd : ¬ pc.f₀ ∣ w) :
    quadGaussSum mc pc.f₀.norm w = 0 := by
  let hβ := mc.hβ
  let N := pc.f₀.norm
  have hN_pos : 0 < N := (QuadRing.norm_pos_iff (hβ := hβ) pc.f₀).mpr pc.hf₀_ne
  have hN_eq : ((N : ℤ) : QuadRing β) = pc.f₀ * pc.f₀.conj := by
    rw [QuadRing.mul_conj, ← QuadRing.norm_cast_int (hβ := hβ)]
  have hnot_all : ¬ ∀ k : QuadRing β, (N : ℤ) ∣ symp k (pc.f₀.conj * w) := by
    intro hall
    have hdvdN : ((N : ℤ) : QuadRing β) ∣ pc.f₀.conj * w := intCast_dvd_of_forall_symp_dvd hall
    rw [hN_eq, mul_comm pc.f₀ pc.f₀.conj] at hdvdN
    obtain ⟨q, hq⟩ := hdvdN
    have hfc_ne : pc.f₀.conj ≠ 0 := by
      intro h0
      have h0c : (0 : QuadRing β).conj = 0 := by apply QuadRing.ext <;> simp [QuadRing.conj]
      have := congrArg QuadRing.conj h0
      rw [QuadRing.conj_conj, h0c] at this
      exact pc.hf₀_ne this
    have hw_eq : w = pc.f₀ * q :=
      quad_mul_left_cancel hβ hfc_ne (by linear_combination hq)
    exact hndvd ⟨q, hw_eq⟩
  simp only [not_forall] at hnot_all
  obtain ⟨k, hk⟩ := hnot_all
  have hphase_ne : eUnit ((symp (pc.f₀ * k) w : ℝ) / (N : ℝ)) ≠ 1 := by
    intro h1
    have harg : Complex.exp (2 * π * I * (((symp (pc.f₀ * k) w : ℝ) / (N : ℝ) : ℝ) : ℂ)) = 1 := h1
    rw [Complex.exp_eq_one_iff] at harg
    obtain ⟨m, hm⟩ := harg
    have h2pi : (2 * (π : ℂ) * I) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    have hrat : (((symp (pc.f₀ * k) w : ℝ) / (N : ℝ) : ℝ) : ℂ) = (m : ℂ) :=
      mul_left_cancel₀ h2pi (by linear_combination hm)
    have hratR : (symp (pc.f₀ * k) w : ℝ) / (N : ℝ) = (m : ℝ) := Complex.ofReal_injective hrat
    have hN_neR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
    have hZ : symp (pc.f₀ * k) w = (N : ℤ) * m := by
      have : (symp (pc.f₀ * k) w : ℝ) = (N : ℝ) * (m : ℝ) := by
        rw [← hratR]; field_simp [hN_neR]
      exact_mod_cast this
    have hs : symp (pc.f₀ * k) w = symp k (pc.f₀.conj * w) := by
      rw [mul_comm pc.f₀ k, symp_mul_left hβ]
    rw [hs] at hZ
    exact hk ⟨m, hZ⟩
  let g : QuadRing β → ℂ := fun z => mc.ψ z * eUnit ((symp z w : ℝ) / (N : ℝ))
  have hg_per : ∀ z₁ z₂ : QuadRing β, ((N : ℤ) : QuadRing β) ∣ z₁ - z₂ → g z₁ = g z₂ := by
    intro z₁ z₂ hsub
    have hf0_sub : pc.f₀ ∣ z₁ - z₂ := dvd_trans (hN_eq ▸ dvd_mul_right pc.f₀ pc.f₀.conj) hsub
    have hψ := pc.periodic_all z₁ z₂ hf0_sub
    obtain ⟨q, hq⟩ := hsub
    have hs : (N : ℤ) ∣ symp z₁ w - symp z₂ w := by
      rw [← symp_sub_left, hq, symp_int_mul_left]; exact dvd_mul_right _ _
    dsimp only [g]
    rw [hψ, eUnit_div_eq_of_dvd hN_pos.ne' hs]
  have hshift := sum_modBox_add_bij hN_pos (pc.f₀ * k) g hg_per
  have hmul : quadGaussSum mc N w =
      eUnit ((symp (pc.f₀ * k) w : ℝ) / (N : ℝ)) * quadGaussSum mc N w := by
    calc quadGaussSum mc N w
        = ∑ r ∈ Finset.range N ×ˢ Finset.range N, g ⟨(r.1 : ℤ), (r.2 : ℤ)⟩ := rfl
      _ = ∑ r ∈ Finset.range N ×ˢ Finset.range N, g (⟨(r.1 : ℤ), (r.2 : ℤ)⟩ + pc.f₀ * k) := hshift.symm
      _ = ∑ r ∈ Finset.range N ×ˢ Finset.range N,
            eUnit ((symp (pc.f₀ * k) w : ℝ) / (N : ℝ)) * g ⟨(r.1 : ℤ), (r.2 : ℤ)⟩ := by
          refine Finset.sum_congr rfl fun r _ => ?_
          dsimp only [g]
          have hψ : mc.ψ (⟨(r.1 : ℤ), (r.2 : ℤ)⟩ + pc.f₀ * k) = mc.ψ ⟨(r.1 : ℤ), (r.2 : ℤ)⟩ :=
            pc.periodic_all _ _ ⟨k, by ring⟩
          rw [hψ, symp_add_left, Int.cast_add, add_div, eUnit_add]; ring
      _ = eUnit ((symp (pc.f₀ * k) w : ℝ) / (N : ℝ)) * quadGaussSum mc N w := by
          rw [← Finset.mul_sum]; rfl
  have hzero : (1 - eUnit ((symp (pc.f₀ * k) w : ℝ) / (N : ℝ))) * quadGaussSum mc N w = 0 := by
    linear_combination hmul
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hphase_ne.symm)

private lemma quadGaussSum_mul_f₀ {β : ℕ} (mc : QuadRing.MultCharData β) (pc : PrimCondData mc)
    (hconj : ∀ z : QuadRing β, mc.ψ z.conj = star (mc.ψ z))
    (hnorm1 : ∀ z : QuadRing β, Nat.Coprime z.norm mc.M → ‖mc.ψ z‖ = 1)
    (w : QuadRing β) :
    quadGaussSum mc pc.f₀.norm (pc.f₀ * w) = quadGaussSum mc pc.f₀.norm pc.f₀ * mc.ψ w := by
  let hβ := mc.hβ
  let N := pc.f₀.norm
  have hN_pos : 0 < N := (QuadRing.norm_pos_iff (hβ := hβ) pc.f₀).mpr pc.hf₀_ne
  have hN_eq : ((N : ℤ) : QuadRing β) = pc.f₀ * pc.f₀.conj := by
    rw [QuadRing.mul_conj, ← QuadRing.norm_cast_int (hβ := hβ)]
  have hcop_N_of_f0 : ∀ u : QuadRing β, IsCoprimeQuad u pc.f₀ →
      IsCoprimeQuad u ((N : ℤ) : QuadRing β) := by
    intro u hu
    rw [hN_eq]
    have hfc_dvd : pc.f₀.conj ∣ pc.f₀ := by
      have := congrArg QuadRing.conj (Classical.choose_spec pc.hf₀_conj)
      rw [QuadRing.conj_conj, QuadRing.conj_mul] at this
      exact ⟨(Classical.choose pc.hf₀_conj).conj, this⟩
    have hufc : IsCoprimeQuad u pc.f₀.conj := isCoprimeQuad_of_dvd_right hfc_dvd hu
    exact isCoprimeQuad_symm (isCoprimeQuad_mul_left hβ (isCoprimeQuad_symm hu) (isCoprimeQuad_symm hufc))
  by_cases hcop : IsCoprimeQuad w pc.f₀
  · have hwc_cop_f0 : IsCoprimeQuad w.conj pc.f₀ := by
      have h1 : IsCoprimeQuad w.conj pc.f₀.conj := isCoprimeQuad_conj_iff.mpr hcop
      exact isCoprimeQuad_of_dvd_right pc.hf₀_conj h1
    have hwc_cop_N : IsCoprimeQuad w.conj ((N : ℤ) : QuadRing β) := hcop_N_of_f0 w.conj hwc_cop_f0
    let g : QuadRing β → ℂ := fun z => mc.ψ z * eUnit ((symp z pc.f₀ : ℝ) / (N : ℝ))
    have hg_per : ∀ z₁ z₂ : QuadRing β, ((N : ℤ) : QuadRing β) ∣ z₁ - z₂ → g z₁ = g z₂ := by
      intro z₁ z₂ hsub
      have hf0_sub : pc.f₀ ∣ z₁ - z₂ := dvd_trans (hN_eq ▸ dvd_mul_right pc.f₀ pc.f₀.conj) hsub
      obtain ⟨q, hq⟩ := hsub
      have hs : (N : ℤ) ∣ symp z₁ pc.f₀ - symp z₂ pc.f₀ := by
        rw [← symp_sub_left, hq, symp_int_mul_left]; exact dvd_mul_right _ _
      dsimp only [g]
      rw [pc.periodic_all z₁ z₂ hf0_sub, eUnit_div_eq_of_dvd hN_pos.ne' hs]
    have hbij := sum_modBox_mul_bij hβ hN_pos w.conj hwc_cop_N g hg_per
    have hmul_eq : mc.ψ w.conj * quadGaussSum mc N (pc.f₀ * w) = quadGaussSum mc N pc.f₀ := by
      rw [quadGaussSum, Finset.mul_sum]
      trans (∑ r ∈ Finset.range N ×ˢ Finset.range N, g (w.conj * ⟨(r.1 : ℤ), (r.2 : ℤ)⟩))
      · refine Finset.sum_congr rfl fun r _ => ?_
        dsimp only [g]
        rw [mc.map_mul, mul_assoc]
        congr 1; congr 1
        have hs : symp ⟨(r.1 : ℤ), (r.2 : ℤ)⟩ (pc.f₀ * w) =
            symp (w.conj * ⟨(r.1 : ℤ), (r.2 : ℤ)⟩) pc.f₀ := by
          rw [mul_comm w.conj _, symp_mul_left hβ, QuadRing.conj_conj, mul_comm w pc.f₀]
        rw [hs]
      · exact hbij
    have hψ_prod : mc.ψ w * mc.ψ w.conj = 1 := by
      rw [hconj w]
      change mc.ψ w * (starRingEnd ℂ) (mc.ψ w) = 1
      rw [Complex.mul_conj', hnorm1 w ((pc.coprime_iff w).mp hcop)]
      norm_num
    calc quadGaussSum mc N (pc.f₀ * w)
        = (mc.ψ w * mc.ψ w.conj) * quadGaussSum mc N (pc.f₀ * w) := by rw [hψ_prod, one_mul]
      _ = mc.ψ w * (mc.ψ w.conj * quadGaussSum mc N (pc.f₀ * w)) := by ring
      _ = mc.ψ w * quadGaussSum mc N pc.f₀ := by rw [hmul_eq]
      _ = quadGaussSum mc N pc.f₀ * mc.ψ w := mul_comm _ _
  · rw [mc.vanish_not_coprime w (mt (pc.coprime_iff w).mpr hcop), mul_zero]
    -- `¬ IsCoprimeQuad w pc.f₀` gives a common divisor `d` with `1 < d.norm`, hence prime `π ∣ w, π ∣ f₀`
    have hex_d : ∃ d : QuadRing β, d ∣ w ∧ d ∣ pc.f₀ ∧ 1 < d.norm := by
      simp only [IsCoprimeQuad, not_forall] at hcop
      obtain ⟨d, hdw, hdf, hd1⟩ := hcop
      have hd_ne : d ≠ 0 := fun hd0 => pc.hf₀_ne (zero_dvd_iff.mp (hd0 ▸ hdf))
      have hd_pos : 0 < d.norm := (QuadRing.norm_pos_iff (hβ := hβ) d).mpr hd_ne
      exact ⟨d, hdw, hdf, by omega⟩
    obtain ⟨d, hdw, hdf, hd1⟩ := hex_d
    obtain ⟨ϖ, hϖp, hϖd⟩ := QuadRing.exists_prime_dvd (hβ := hβ) hd1
    have hϖw : ϖ ∣ w := dvd_trans hϖd hdw
    have hϖf : ϖ ∣ pc.f₀ := dvd_trans hϖd hdf
    -- `ϖ.conj ∣ w.conj` and `ϖ.conj ∣ f₀` (since `f₀.conj ∣ f₀`)
    have hϖcw : ϖ.conj ∣ w.conj := by obtain ⟨k, hk⟩ := hϖw; exact ⟨k.conj, by rw [hk, QuadRing.conj_mul]⟩
    have hϖcf : ϖ.conj ∣ pc.f₀ := by
      have h1 : ϖ.conj ∣ pc.f₀.conj := by obtain ⟨k, hk⟩ := hϖf; exact ⟨k.conj, by rw [hk, QuadRing.conj_mul]⟩
      have hfc_dvd : pc.f₀.conj ∣ pc.f₀ := by
        have := congrArg QuadRing.conj (Classical.choose_spec pc.hf₀_conj)
        rw [QuadRing.conj_conj, QuadRing.conj_mul] at this
        exact ⟨(Classical.choose pc.hf₀_conj).conj, this⟩
      exact dvd_trans h1 hfc_dvd
    obtain ⟨g, hg_eq⟩ := hϖcf
    have hϖn_gt : 1 < ϖ.norm := by
      have hne0 : ϖ ≠ 0 := hϖp.ne_zero
      have hpos : 0 < ϖ.norm := (QuadRing.norm_pos_iff (hβ := hβ) ϖ).mpr hne0
      have hne1 : ϖ.norm ≠ 1 := fun h1 => hϖp.not_isUnit ((QuadRing.isUnit_iff_norm_eq_one (hβ := hβ) ϖ).mpr h1)
      omega
    have hgn_lt : g.norm < pc.f₀.norm := by
      have h1 := congrArg QuadRing.norm hg_eq
      rw [QuadRing.norm_mul (hβ := hβ), QuadRing.norm_conj] at h1
      have hg_pos : 0 < g.norm := by
        by_contra h0
        have hg0 : g.norm = 0 := by omega
        rw [hg0, mul_zero] at h1
        exact ((QuadRing.norm_pos_iff (hβ := hβ) pc.f₀).mpr pc.hf₀_ne).ne' h1
      nlinarith
    obtain ⟨u, hu_cop, hgu, hu_ne1⟩ := pc.primitive g ⟨ϖ.conj, by rw [mul_comm, hg_eq]⟩ hgn_lt
    have hu_cop_N : IsCoprimeQuad u ((N : ℤ) : QuadRing β) := hcop_N_of_f0 u hu_cop
    let F : QuadRing β → ℂ := fun z => mc.ψ z * eUnit ((symp z (pc.f₀ * w) : ℝ) / (N : ℝ))
    have hF_per : ∀ z₁ z₂ : QuadRing β, ((N : ℤ) : QuadRing β) ∣ z₁ - z₂ → F z₁ = F z₂ := by
      intro z₁ z₂ hsub
      have hf0_sub : pc.f₀ ∣ z₁ - z₂ := dvd_trans (hN_eq ▸ dvd_mul_right pc.f₀ pc.f₀.conj) hsub
      obtain ⟨q, hq⟩ := hsub
      have hs : (N : ℤ) ∣ symp z₁ (pc.f₀ * w) - symp z₂ (pc.f₀ * w) := by
        rw [← symp_sub_left, hq, symp_int_mul_left]; exact dvd_mul_right _ _
      dsimp only [F]
      rw [pc.periodic_all z₁ z₂ hf0_sub, eUnit_div_eq_of_dvd hN_pos.ne' hs]
    have hbij := sum_modBox_mul_bij hβ hN_pos u hu_cop_N F hF_per
    -- Phase invariance under `z ↦ u * z`: `f₀ ∣ (u - 1) * w.conj`
    have hf0_dvd_uw : pc.f₀ ∣ (u - 1) * w.conj := by
      obtain ⟨a, ha⟩ := hgu
      obtain ⟨b, hb⟩ := hϖcw
      refine ⟨a * b, ?_⟩
      rw [ha, hb, hg_eq]; ring
    have hmul_eq : quadGaussSum mc N (pc.f₀ * w) = mc.ψ u * quadGaussSum mc N (pc.f₀ * w) := by
      calc quadGaussSum mc N (pc.f₀ * w)
          = ∑ r ∈ Finset.range N ×ˢ Finset.range N, F ⟨(r.1 : ℤ), (r.2 : ℤ)⟩ := rfl
        _ = ∑ r ∈ Finset.range N ×ˢ Finset.range N, F (u * ⟨(r.1 : ℤ), (r.2 : ℤ)⟩) := hbij.symm
        _ = ∑ r ∈ Finset.range N ×ˢ Finset.range N, mc.ψ u * F ⟨(r.1 : ℤ), (r.2 : ℤ)⟩ := by
            refine Finset.sum_congr rfl fun r _ => ?_
            dsimp only [F]
            rw [mc.map_mul, mul_assoc]
            congr 1; congr 1
            refine eUnit_div_eq_of_dvd hN_pos.ne' ?_
            have hsub_s : symp (u * ⟨(r.1 : ℤ), (r.2 : ℤ)⟩) (pc.f₀ * w) -
                symp ⟨(r.1 : ℤ), (r.2 : ℤ)⟩ (pc.f₀ * w) =
                symp ((u - 1) * w.conj * ⟨(r.1 : ℤ), (r.2 : ℤ)⟩) pc.f₀ := by
              rw [← symp_sub_left,
                show u * (⟨(r.1 : ℤ), (r.2 : ℤ)⟩ : QuadRing β) - ⟨(r.1 : ℤ), (r.2 : ℤ)⟩ =
                  (u - 1) * ⟨(r.1 : ℤ), (r.2 : ℤ)⟩ by ring,
                show (u - 1) * w.conj * (⟨(r.1 : ℤ), (r.2 : ℤ)⟩ : QuadRing β) =
                  ((u - 1) * ⟨(r.1 : ℤ), (r.2 : ℤ)⟩) * w.conj by ring]
              symm
              rw [symp_mul_left hβ, QuadRing.conj_conj, mul_comm w pc.f₀]
            rw [hsub_s]
            obtain ⟨c, hc⟩ := hf0_dvd_uw
            rw [hc, show pc.f₀ * c * ⟨(r.1 : ℤ), (r.2 : ℤ)⟩ =
                (c * ⟨(r.1 : ℤ), (r.2 : ℤ)⟩) * pc.f₀ by ring,
              symp_mul_left hβ, mul_comm pc.f₀.conj pc.f₀, ← hN_eq,
              show ((N : ℤ) : QuadRing β) = ((N : ℤ) : QuadRing β) * 1 by ring,
              symp_int_mul_right]
            exact dvd_mul_right _ _
        _ = mc.ψ u * quadGaussSum mc N (pc.f₀ * w) := by rw [← Finset.mul_sum]; rfl
    have hzero : (1 - mc.ψ u) * quadGaussSum mc N (pc.f₀ * w) = 0 := by linear_combination hmul_eq
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hu_ne1.symm)

/-- Normalized real-axis Hecke theta series `Θ(y) = (1/w_β) ∑_{v ∈ ℤ²} ψ(v) ι_β(v) exp(-c₀ y Q_β(v))`. -/
private noncomputable def heckeThetaReal {β : ℕ} (mc : QuadRing.MultCharData β) (N : ℕ) (y : ℝ) : ℂ :=
  ((QuadRing.unitCount β : ℂ)⁻¹) * ∑' v : ℤ × ℤ,
    mc.ψ ⟨v.1, v.2⟩ * iotaC β (v.1 : ℂ) (v.2 : ℂ) *
      Complex.exp (-((2 * π * y / Real.sqrt ((discBeta β : ℝ) * (N : ℝ)) : ℝ) : ℂ) *
        (qForm β v.1 v.2 : ℂ))

/-- Summability of the lattice sum defining `heckeThetaReal` for `y > 0`. -/
private lemma heckeThetaReal_summable {β : ℕ} (mc : QuadRing.MultCharData β) {N : ℕ} (hN : 0 < N)
    {y : ℝ} (hy : 0 < y) :
    Summable (fun v : ℤ × ℤ =>
      mc.ψ ⟨v.1, v.2⟩ * iotaC β (v.1 : ℂ) (v.2 : ℂ) *
        Complex.exp (-((2 * π * y / Real.sqrt ((discBeta β : ℝ) * (N : ℝ)) : ℝ) : ℂ) *
          (qForm β v.1 v.2 : ℂ))) := by
  obtain ⟨B, hB, hχ⟩ := mc.toHecke.bounded
  let c₀ : ℝ := 2 * π * y / Real.sqrt ((discBeta β : ℝ) * (N : ℝ))
  have hDpos : (0 : ℝ) < discBeta β := Nat.cast_pos.mpr (discBeta_pos mc.hβ)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hc0 : 0 < c₀ := by
    dsimp only [c₀]; exact div_pos (by positivity) (Real.sqrt_pos.mpr (mul_pos hDpos hNpos))
  have hmaj : Summable (fun v : ℤ × ℤ =>
      B * (2 * (|(v.1 : ℝ)| + |(v.2 : ℝ)|)) *
        Real.exp (-(c₀ / 2) * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2))) := by
    have h1 := (summable_abs_pow_mul_exp_neg_sq (by linarith : 0 < c₀ / 2) 0 1).mul_of_nonneg
      (summable_abs_pow_mul_exp_neg_sq (by linarith : 0 < c₀ / 2) 0 0)
      (fun _ => by positivity) (fun _ => by positivity)
    have h2 := (summable_abs_pow_mul_exp_neg_sq (by linarith : 0 < c₀ / 2) 0 0).mul_of_nonneg
      (summable_abs_pow_mul_exp_neg_sq (by linarith : 0 < c₀ / 2) 0 1)
      (fun _ => by positivity) (fun _ => by positivity)
    refine ((h1.add h2).mul_left (2 * B)).congr fun ⟨x, y'⟩ => ?_
    simp only [pow_one, pow_zero, one_mul, add_zero]
    have hexp : Real.exp (-(c₀ / 2) * ((x : ℝ) ^ 2 + (y' : ℝ) ^ 2)) =
        Real.exp (-(c₀ / 2) * (x : ℝ) ^ 2) * Real.exp (-(c₀ / 2) * (y' : ℝ) ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  refine Summable.of_norm_bounded hmaj fun ⟨x, y'⟩ => ?_
  rw [norm_mul, norm_mul, Complex.norm_exp]
  have hre_exp : (-((c₀ : ℂ)) * (qForm β x y' : ℂ)).re = -c₀ * (qForm β x y' : ℝ) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre_exp]
  have hχb : ‖mc.ψ ⟨x, y'⟩‖ ≤ B := hχ (x, y')
  have hiota : ‖iotaC β (x : ℂ) (y' : ℂ)‖ ≤ 2 * (|(x : ℝ)| + |(y' : ℝ)|) := by
    rw [iotaC]
    have hDle : Real.sqrt (discBeta β : ℝ) ≤ 2 := by
      rcases mc.hβ with h0 | h1
      · rw [h0]; simp only [discBeta, Nat.sub_zero, Nat.cast_ofNat]
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      · rw [h1]; simp only [discBeta, Nat.reduceSub, Nat.cast_ofNat]
        calc Real.sqrt 3 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
          _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hβle : (β : ℝ) ≤ 1 := by
      rcases mc.hβ with h0 | h1
      · rw [h0]; norm_num
      · rw [h1]; norm_num
    have h1 : ‖(x : ℂ) + ((β : ℂ) / 2) * (y' : ℂ)‖ ≤ |(x : ℝ)| + |(y' : ℝ)| := by
      calc ‖(x : ℂ) + ((β : ℂ) / 2) * (y' : ℂ)‖
          ≤ ‖(x : ℂ)‖ + ‖((β : ℂ) / 2) * (y' : ℂ)‖ := norm_add_le _ _
        _ = |(x : ℝ)| + ((β : ℝ) / 2) * |(y' : ℝ)| := by
            rw [Complex.norm_intCast, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_ofNat,
              Complex.norm_intCast]
        _ ≤ |(x : ℝ)| + |(y' : ℝ)| := by nlinarith [abs_nonneg (y' : ℝ)]
    have h2 : ‖I * ((Real.sqrt (discBeta β) : ℂ) / 2) * (y' : ℂ)‖ ≤ |(y' : ℝ)| := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_ofNat, Complex.norm_intCast]
      nlinarith [abs_nonneg (y' : ℝ)]
    calc ‖((x : ℂ) + ((β : ℂ) / 2) * (y' : ℂ)) + I * ((Real.sqrt (discBeta β) : ℂ) / 2) * (y' : ℂ)‖
        ≤ ‖(x : ℂ) + ((β : ℂ) / 2) * (y' : ℂ)‖ + ‖I * ((Real.sqrt (discBeta β) : ℂ) / 2) * (y' : ℂ)‖ :=
          norm_add_le _ _
      _ ≤ (|(x : ℝ)| + |(y' : ℝ)|) + |(y' : ℝ)| := add_le_add h1 h2
      _ ≤ 2 * (|(x : ℝ)| + |(y' : ℝ)|) := by linarith [abs_nonneg (x : ℝ)]
  have hqlb : ((x : ℝ) ^ 2 + (y' : ℝ) ^ 2) / 2 ≤ (qForm β x y' : ℝ) := by
    have h := qForm_lower_bound mc.hβ x y'
    have hR : ((x ^ 2 + y' ^ 2 : ℤ) : ℝ) ≤ (2 * qForm β x y' : ℤ) := by exact_mod_cast h
    push_cast at hR; linarith
  have hexp_le : Real.exp (-c₀ * (qForm β x y' : ℝ)) ≤
      Real.exp (-(c₀ / 2) * ((x : ℝ) ^ 2 + (y' : ℝ) ^ 2)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  calc ‖mc.ψ ⟨x, y'⟩‖ * ‖iotaC β (x : ℂ) (y' : ℂ)‖ * Real.exp (-c₀ * (qForm β x y' : ℝ))
      ≤ B * (2 * (|(x : ℝ)| + |(y' : ℝ)|)) * Real.exp (-c₀ * (qForm β x y' : ℝ)) := by
        gcongr
    _ ≤ B * (2 * (|(x : ℝ)| + |(y' : ℝ)|)) * Real.exp (-(c₀ / 2) * ((x : ℝ) ^ 2 + (y' : ℝ) ^ 2)) := by
        gcongr

/-- Splitting a `ℤ × ℤ` tsum modulo `N > 0`. -/
private lemma tsum_int_prod_mod_split {N : ℕ} (hN : 0 < N) {f : ℤ × ℤ → ℂ} (hf : Summable f) :
    (∑' v : ℤ × ℤ, f v) =
      ∑ r ∈ Finset.range N ×ˢ Finset.range N,
        ∑' w : ℤ × ℤ, f ((r.1 : ℤ) + (N : ℤ) * w.1, (r.2 : ℤ) + (N : ℤ) * w.2) := by
  let S := Finset.range N ×ˢ Finset.range N
  have hNZ : (0 : ℤ) < N := Nat.cast_pos.mpr hN
  let e : S × (ℤ × ℤ) ≃ ℤ × ℤ :=
    { toFun := fun ⟨⟨r, _⟩, w⟩ => ((r.1 : ℤ) + (N : ℤ) * w.1, (r.2 : ℤ) + (N : ℤ) * w.2)
      invFun := fun v =>
        (⟨((v.1 % (N : ℤ)).toNat, (v.2 % (N : ℤ)).toNat), by
          simp only [S, Finset.mem_product, Finset.mem_range]
          exact ⟨by have := Int.emod_nonneg v.1 hNZ.ne'; have := Int.emod_lt_of_pos v.1 hNZ; omega,
                 by have := Int.emod_nonneg v.2 hNZ.ne'; have := Int.emod_lt_of_pos v.2 hNZ; omega⟩⟩,
         (v.1 / (N : ℤ), v.2 / (N : ℤ)))
      left_inv := fun ⟨⟨⟨r₁, r₂⟩, hr⟩, ⟨w₁, w₂⟩⟩ => by
        simp only [S, Finset.mem_product, Finset.mem_range] at hr
        have h1 : ((r₁ : ℤ) + (N : ℤ) * w₁) % (N : ℤ) = (r₁ : ℤ) := by
          rw [Int.add_mul_emod_self_left]; exact_mod_cast Nat.mod_eq_of_lt hr.1
        have h2 : ((r₂ : ℤ) + (N : ℤ) * w₂) % (N : ℤ) = (r₂ : ℤ) := by
          rw [Int.add_mul_emod_self_left]; exact_mod_cast Nat.mod_eq_of_lt hr.2
        have hd1 : ((r₁ : ℤ) + (N : ℤ) * w₁) / (N : ℤ) = w₁ := by
          rw [Int.add_mul_ediv_left _ _ hNZ.ne']
          have : (r₁ : ℤ) / (N : ℤ) = 0 := by exact_mod_cast Nat.div_eq_of_lt hr.1
          omega
        have hd2 : ((r₂ : ℤ) + (N : ℤ) * w₂) / (N : ℤ) = w₂ := by
          rw [Int.add_mul_ediv_left _ _ hNZ.ne']
          have : (r₂ : ℤ) / (N : ℤ) = 0 := by exact_mod_cast Nat.div_eq_of_lt hr.2
          omega
        ext <;> simp [h1, h2, hd1, hd2]
      right_inv := fun ⟨v₁, v₂⟩ => by
        have h1 : (((v₁ % (N : ℤ)).toNat : ℤ)) = v₁ % (N : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg v₁ hNZ.ne')
        have h2 : (((v₂ % (N : ℤ)).toNat : ℤ)) = v₂ % (N : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg v₂ hNZ.ne')
        ext <;> simp only [h1, h2, Int.emod_add_mul_ediv] }
  have hfe : Summable (fun p : S × (ℤ × ℤ) => f (e p)) := hf.comp_injective e.injective
  rw [← e.tsum_eq f, hfe.tsum_prod' (fun r => hfe.prod_factor r), tsum_fintype]
  exact Finset.sum_coe_sort S (fun r => ∑' w : ℤ × ℤ, f ((r.1 : ℤ) + (N : ℤ) * w.1, (r.2 : ℤ) + (N : ℤ) * w.2))

/-- Functional equation step for `heckeThetaReal` via 2D harmonic Poisson summation. -/
private lemma heckeThetaReal_func_eq_step {β : ℕ} (mc : QuadRing.MultCharData β) (pc : PrimCondData mc)
    (hconj : ∀ z : QuadRing β, mc.ψ z.conj = star (mc.ψ z))
    (hnorm1 : ∀ z : QuadRing β, Nat.Coprime z.norm mc.M → ‖mc.ψ z‖ = 1) :
    let N := pc.f₀.norm
    let ε : ℂ := -(QuadRing.toComplex (hβ := mc.hβ) pc.f₀ * quadGaussSum mc N pc.f₀) / ((N : ℂ) ^ 2)
    ∀ y : ℝ, 0 < y → heckeThetaReal mc N y = ε / (y : ℂ) ^ 2 * heckeThetaReal mc N (1 / y) := by
  intro N ε y hy
  let hβ := mc.hβ
  have hN_pos : 0 < N := (QuadRing.norm_pos_iff (hβ := hβ) pc.f₀).mpr pc.hf₀_ne
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hN_eq : ((N : ℤ) : QuadRing β) = pc.f₀ * pc.f₀.conj := by
    rw [QuadRing.mul_conj, ← QuadRing.norm_cast_int (hβ := hβ)]
  have hDpos : (0 : ℝ) < discBeta β := Nat.cast_pos.mpr (discBeta_pos hβ)
  have hDne : (discBeta β : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (discBeta_ne_zero hβ)
  have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  let sqDN : ℝ := Real.sqrt ((discBeta β : ℝ) * (N : ℝ))
  have hsqDN_pos : 0 < sqDN := Real.sqrt_pos.mpr (mul_pos hDpos (Nat.cast_pos.mpr hN_pos))
  have hsqDN_sq : sqDN ^ 2 = (discBeta β : ℝ) * (N : ℝ) :=
    Real.sq_sqrt (mul_nonneg hDpos.le (Nat.cast_nonneg N))
  let tN : ℝ := 2 * y * (N : ℝ) ^ 2 / sqDN
  have htN_pos : 0 < tN := div_pos (by positivity) hsqDN_pos
  have hsumm := heckeThetaReal_summable mc hN_pos hy
  rw [heckeThetaReal, tsum_int_prod_mod_split hN_pos hsumm]
  have hinner : ∀ r ∈ Finset.range N ×ˢ Finset.range N,
      (∑' w : ℤ × ℤ,
        mc.ψ ⟨(r.1 : ℤ) + (N : ℤ) * w.1, (r.2 : ℤ) + (N : ℤ) * w.2⟩ *
          iotaC β (((r.1 : ℤ) + (N : ℤ) * w.1 : ℤ) : ℂ) (((r.2 : ℤ) + (N : ℤ) * w.2 : ℤ) : ℂ) *
          Complex.exp (-((2 * π * y / sqDN : ℝ) : ℂ) *
            (qForm β ((r.1 : ℤ) + (N : ℤ) * w.1) ((r.2 : ℤ) + (N : ℤ) * w.2) : ℂ))) =
      (-1 / ((N : ℂ) ^ 2 * (y : ℂ) ^ 2)) *
        ∑' w : ℤ × ℤ,
          mc.ψ ⟨(r.1 : ℤ), (r.2 : ℤ)⟩ *
            eUnit ((symp (β := β) ⟨(r.1 : ℤ), (r.2 : ℤ)⟩ ⟨w.1, w.2⟩ : ℝ) / (N : ℝ)) *
              iotaC β (w.1 : ℂ) (w.2 : ℂ) *
              Complex.exp (-((2 * π / (y * (N : ℝ) * sqDN) : ℝ) : ℂ) * (qForm β w.1 w.2 : ℂ)) := by
      intro r _
      let α₁ : ℝ := (r.1 : ℝ) / (N : ℝ)
      let α₂ : ℝ := (r.2 : ℝ) / (N : ℝ)
      have hψr : ∀ w : ℤ × ℤ,
          mc.ψ ⟨(r.1 : ℤ) + (N : ℤ) * w.1, (r.2 : ℤ) + (N : ℤ) * w.2⟩ = mc.ψ ⟨(r.1 : ℤ), (r.2 : ℤ)⟩ := by
        intro w
        refine pc.periodic_all _ _ (dvd_trans (hN_eq ▸ dvd_mul_right pc.f₀ pc.f₀.conj) ⟨⟨w.1, w.2⟩, ?_⟩)
        apply QuadRing.ext <;> simp [QuadRing.mul_re, QuadRing.mul_im]
      have hrewrite : ∀ w : ℤ × ℤ,
          mc.ψ ⟨(r.1 : ℤ) + (N : ℤ) * w.1, (r.2 : ℤ) + (N : ℤ) * w.2⟩ *
            iotaC β (((r.1 : ℤ) + (N : ℤ) * w.1 : ℤ) : ℂ) (((r.2 : ℤ) + (N : ℤ) * w.2 : ℤ) : ℂ) *
            Complex.exp (-((2 * π * y / sqDN : ℝ) : ℂ) *
              (qForm β ((r.1 : ℤ) + (N : ℤ) * w.1) ((r.2 : ℤ) + (N : ℤ) * w.2) : ℂ)) =
          (mc.ψ ⟨(r.1 : ℤ), (r.2 : ℤ)⟩ * (N : ℂ)) *
            (iotaC β ((w.1 : ℂ) + (α₁ : ℂ)) ((w.2 : ℂ) + (α₂ : ℂ)) *
              Complex.exp (-π * (tN : ℂ) * qFormC β ((w.1 : ℂ) + (α₁ : ℂ)) ((w.2 : ℂ) + (α₂ : ℂ)))) := by
        intro w
        rw [hψr w]
        have hiota_scale :
            iotaC β (((r.1 : ℤ) + (N : ℤ) * w.1 : ℤ) : ℂ) (((r.2 : ℤ) + (N : ℤ) * w.2 : ℤ) : ℂ) =
              (N : ℂ) * iotaC β ((w.1 : ℂ) + (α₁ : ℂ)) ((w.2 : ℂ) + (α₂ : ℂ)) := by
          simp only [iotaC, α₁, α₂]; push_cast; field_simp [hN_ne]; ring
        have hq_scale :
            -((2 * π * y / sqDN : ℝ) : ℂ) *
              (qForm β ((r.1 : ℤ) + (N : ℤ) * w.1) ((r.2 : ℤ) + (N : ℤ) * w.2) : ℂ) =
            -π * (tN : ℂ) * qFormC β ((w.1 : ℂ) + (α₁ : ℂ)) ((w.2 : ℂ) + (α₂ : ℂ)) := by
          simp only [qForm, qFormC, tN, α₁, α₂]; push_cast
          have hsqne : (sqDN : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqDN_pos.ne'
          field_simp [hN_ne, hsqne]; ring
        rw [hiota_scale, hq_scale]; ring
      simp_rw [hrewrite]
      rw [tsum_mul_left, poisson_2d_harmonic hβ (by simpa using htN_pos : (0 : ℝ) < (tN : ℂ).re) α₁ α₂]
      have hpref : (N : ℂ) * -(4 / ((discBeta β : ℂ) * (tN : ℂ) ^ 2)) =
          -1 / ((N : ℂ) ^ 2 * (y : ℂ) ^ 2) := by
        have hsqC : (sqDN : ℂ) ^ 2 = (discBeta β : ℂ) * (N : ℂ) := by exact_mod_cast hsqDN_sq
        have hsqne : (sqDN : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqDN_pos.ne'
        dsimp only [tN]; push_cast
        field_simp [hDne, hN_ne, hyC, hsqne]
        rw [hsqC]; ring
      have hdual_exp : ∀ w : ℤ × ℤ,
          -(4 * π / ((discBeta β : ℂ) * (tN : ℂ))) * qFormC β (w.1 : ℂ) (w.2 : ℂ) =
          -((2 * π / (y * (N : ℝ) * sqDN) : ℝ) : ℂ) * (qForm β w.1 w.2 : ℂ) := by
        intro w
        have hsqC : (sqDN : ℂ) ^ 2 = (discBeta β : ℂ) * (N : ℂ) := by exact_mod_cast hsqDN_sq
        have hsqne : (sqDN : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqDN_pos.ne'
        have hqeq : qFormC β (w.1 : ℂ) (w.2 : ℂ) = (qForm β w.1 w.2 : ℂ) := by
          simp only [qFormC, qForm]; push_cast; ring
        rw [hqeq]
        congr 1
        dsimp only [tN]; push_cast
        field_simp [hDne, hN_ne, hyC, hsqne]
        rw [hsqC]; ring
      have hphase : ∀ w : ℤ × ℤ,
          Complex.exp (2 * π * I * ((α₁ : ℂ) * (w.2 : ℂ) - (α₂ : ℂ) * (w.1 : ℂ))) =
          eUnit ((symp (β := β) ⟨(r.1 : ℤ), (r.2 : ℤ)⟩ ⟨w.1, w.2⟩ : ℝ) / (N : ℝ)) := by
        intro w
        simp only [eUnit, symp, α₁, α₂]; congr 1; push_cast; field_simp [hN_ne]
      rw [mul_comm (mc.ψ ⟨(r.1 : ℤ), (r.2 : ℤ)⟩) (N : ℂ), mul_assoc,
        mul_left_comm (mc.ψ ⟨(r.1 : ℤ), (r.2 : ℤ)⟩) _, ← mul_assoc, hpref, mul_assoc, ← tsum_mul_left]
      congr 1
      refine tsum_congr fun w => ?_
      rw [← mul_assoc 2 (π : ℂ) I, hphase w, hdual_exp w]; ring
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  -- Swap finite sum over `r` and infinite sum over `w`
  have hterm_summ : ∀ r ∈ Finset.range N ×ˢ Finset.range N,
      Summable (fun w : ℤ × ℤ =>
        mc.ψ ⟨(r.1 : ℤ), (r.2 : ℤ)⟩ *
          eUnit ((symp (β := β) ⟨(r.1 : ℤ), (r.2 : ℤ)⟩ ⟨w.1, w.2⟩ : ℝ) / (N : ℝ)) *
          iotaC β (w.1 : ℂ) (w.2 : ℂ) *
          Complex.exp (-((2 * π / (y * (N : ℝ) * sqDN) : ℝ) : ℂ) * (qForm β w.1 w.2 : ℂ))) := by
    intro r _
    have hbase := poisson_2d_rhs_summable hβ (by simpa using htN_pos : (0 : ℝ) < (tN : ℂ).re)
      ((r.1 : ℝ) / (N : ℝ)) ((r.2 : ℝ) / (N : ℝ))
    refine (hbase.mul_left (mc.ψ ⟨(r.1 : ℤ), (r.2 : ℤ)⟩)).congr fun w => ?_
    have hsqC : (sqDN : ℂ) ^ 2 = (discBeta β : ℂ) * (N : ℂ) := by exact_mod_cast hsqDN_sq
    have hsqne : (sqDN : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqDN_pos.ne'
    have hphase : Complex.exp (2 * π * I * ((((r.1 : ℝ) / (N : ℝ) : ℝ) : ℂ) * (w.2 : ℂ) -
        (((r.2 : ℝ) / (N : ℝ) : ℝ) : ℂ) * (w.1 : ℂ))) =
        eUnit ((symp (β := β) ⟨(r.1 : ℤ), (r.2 : ℤ)⟩ ⟨w.1, w.2⟩ : ℝ) / (N : ℝ)) := by
      simp only [eUnit, symp]; congr 1; push_cast; field_simp [hN_ne]
    have hdual : -(4 * π / ((discBeta β : ℂ) * (tN : ℂ))) * qFormC β (w.1 : ℂ) (w.2 : ℂ) =
        -((2 * π / (y * (N : ℝ) * sqDN) : ℝ) : ℂ) * (qForm β w.1 w.2 : ℂ) := by
      have hqeq : qFormC β (w.1 : ℂ) (w.2 : ℂ) = (qForm β w.1 w.2 : ℂ) := by
        simp only [qFormC, qForm]; push_cast; ring
      rw [hqeq]; congr 1; dsimp only [tN]; push_cast; field_simp [hDne, hN_ne, hyC, hsqne]
      rw [hsqC]; ring
    rw [hphase, hdual]; ring
  rw [← Summable.tsum_finsetSum hterm_summ]
  have hfactor : ∀ w : ℤ × ℤ,
      (∑ r ∈ Finset.range N ×ˢ Finset.range N,
        mc.ψ ⟨(r.1 : ℤ), (r.2 : ℤ)⟩ *
          eUnit ((symp (β := β) ⟨(r.1 : ℤ), (r.2 : ℤ)⟩ ⟨w.1, w.2⟩ : ℝ) / (N : ℝ)) *
          iotaC β (w.1 : ℂ) (w.2 : ℂ) *
          Complex.exp (-((2 * π / (y * (N : ℝ) * sqDN) : ℝ) : ℂ) * (qForm β w.1 w.2 : ℂ))) =
      quadGaussSum mc N ⟨w.1, w.2⟩ * iotaC β (w.1 : ℂ) (w.2 : ℂ) *
        Complex.exp (-((2 * π / (y * (N : ℝ) * sqDN) : ℝ) : ℂ) * (qForm β w.1 w.2 : ℂ)) := by
    intro w
    rw [quadGaussSum, Finset.sum_mul, Finset.sum_mul]
  simp_rw [hfactor]
  -- Reindex the `w`-sum over multiples `w = f₀ * w'` via `tsum_eq_tsum_of_ne_zero_bij`
  let g_dual : ℤ × ℤ → ℂ := fun w =>
    quadGaussSum mc N ⟨w.1, w.2⟩ * iotaC β (w.1 : ℂ) (w.2 : ℂ) *
      Complex.exp (-((2 * π / (y * (N : ℝ) * sqDN) : ℝ) : ℂ) * (qForm β w.1 w.2 : ℂ))
  let g_orig : ℤ × ℤ → ℂ := fun v =>
    (QuadRing.toComplex (hβ := hβ) pc.f₀ * quadGaussSum mc N pc.f₀) *
      (mc.ψ ⟨v.1, v.2⟩ * iotaC β (v.1 : ℂ) (v.2 : ℂ) *
        Complex.exp (-((2 * π * (1 / y) / sqDN : ℝ) : ℂ) * (qForm β v.1 v.2 : ℂ)))
  have htsum_eq : (∑' w : ℤ × ℤ, g_dual w) = ∑' v : ℤ × ℤ, g_orig v := by
    refine tsum_eq_tsum_of_ne_zero_bij (fun v => let p := pc.f₀ * ⟨v.1.1, v.1.2⟩; (p.re, p.im))
      ?_ ?_ ?_
    · intro ⟨v₁, _⟩ ⟨v₂, _⟩ hEq
      have hmul : pc.f₀ * ⟨v₁.1, v₁.2⟩ = pc.f₀ * ⟨v₂.1, v₂.2⟩ :=
        QuadRing.ext (congrArg Prod.fst hEq) (congrArg Prod.snd hEq)
      have hv := quad_mul_left_cancel hβ pc.hf₀_ne hmul
      exact Subtype.ext (Prod.ext (congrArg QuadRing.re hv) (congrArg QuadRing.im hv))
    · intro w hw
      have hw_ne : g_dual w ≠ 0 := hw
      have hdvd : pc.f₀ ∣ (⟨w.1, w.2⟩ : QuadRing β) := by
        by_contra hndvd
        exact hw_ne (by dsimp only [g_dual]; rw [quadGaussSum_vanish_of_not_dvd mc pc ⟨w.1, w.2⟩ hndvd]; ring)
      obtain ⟨q, hq⟩ := hdvd
      have hq_val : g_orig (q.re, q.im) = g_dual w := by
        have h1 : (⟨w.1, w.2⟩ : QuadRing β) = pc.f₀ * ⟨q.re, q.im⟩ := hq
        have hiota_eq : iotaC β (w.1 : ℂ) (w.2 : ℂ) =
            QuadRing.toComplex (hβ := hβ) pc.f₀ * iotaC β (q.re : ℂ) (q.im : ℂ) := by
          change QuadRing.toComplex (hβ := hβ) ⟨w.1, w.2⟩ =
            QuadRing.toComplex (hβ := hβ) pc.f₀ * QuadRing.toComplex (hβ := hβ) ⟨q.re, q.im⟩
          rw [h1, RingHom.map_mul]
        have hqform_eq : (qForm β w.1 w.2 : ℂ) = (N : ℂ) * (qForm β q.re q.im : ℂ) := by
          have hnz : (⟨w.1, w.2⟩ : QuadRing β).normZ = (N : ℤ) * (⟨q.re, q.im⟩ : QuadRing β).normZ := by
            rw [h1, QuadRing.normZ_mul, ← QuadRing.norm_cast_int (hβ := hβ)]
          exact_mod_cast hnz
        have hexp_eq :
            -((2 * π / (y * (N : ℝ) * sqDN) : ℝ) : ℂ) * (qForm β w.1 w.2 : ℂ) =
            -((2 * π * (1 / y) / sqDN : ℝ) : ℂ) * (qForm β q.re q.im : ℂ) := by
          rw [hqform_eq]; push_cast
          have hsqne : (sqDN : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqDN_pos.ne'
          field_simp [hN_ne, hyC, hsqne]
        dsimp only [g_orig, g_dual]
        rw [h1, quadGaussSum_mul_f₀ mc pc hconj hnorm1 ⟨q.re, q.im⟩, hiota_eq, hexp_eq]
        ring
      refine ⟨⟨(q.re, q.im), fun h0 => hw_ne (hq_val ▸ h0)⟩, ?_⟩
      exact Prod.ext (congrArg QuadRing.re hq.symm) (congrArg QuadRing.im hq.symm)
    · intro ⟨v, _⟩
      set p := pc.f₀ * ⟨v.1, v.2⟩
      have hp : (⟨p.re, p.im⟩ : QuadRing β) = pc.f₀ * ⟨v.1, v.2⟩ := rfl
      have hiota_eq : iotaC β (p.re : ℂ) (p.im : ℂ) =
          QuadRing.toComplex (hβ := hβ) pc.f₀ * iotaC β (v.1 : ℂ) (v.2 : ℂ) := by
        change QuadRing.toComplex (hβ := hβ) p = QuadRing.toComplex (hβ := hβ) pc.f₀ * QuadRing.toComplex (hβ := hβ) ⟨v.1, v.2⟩
        rw [RingHom.map_mul]
      have hqform_eq : (qForm β p.re p.im : ℂ) = (N : ℂ) * (qForm β v.1 v.2 : ℂ) := by
        have hnz : p.normZ = (N : ℤ) * (⟨v.1, v.2⟩ : QuadRing β).normZ := by
          dsimp only [p]; rw [QuadRing.normZ_mul, ← QuadRing.norm_cast_int (hβ := hβ)]
        exact_mod_cast hnz
      have hexp_eq :
          -((2 * π / (y * (N : ℝ) * sqDN) : ℝ) : ℂ) * (qForm β p.re p.im : ℂ) =
          -((2 * π * (1 / y) / sqDN : ℝ) : ℂ) * (qForm β v.1 v.2 : ℂ) := by
        rw [hqform_eq]; push_cast
        have hsqne : (sqDN : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqDN_pos.ne'
        field_simp [hN_ne, hyC, hsqne]
      dsimp only [g_orig, g_dual]
      rw [hp, quadGaussSum_mul_f₀ mc pc hconj hnorm1 ⟨v.1, v.2⟩, hiota_eq, hexp_eq]
      ring
  change ((QuadRing.unitCount β : ℂ)⁻¹) * ((-1 / ((N : ℂ) ^ 2 * (y : ℂ) ^ 2)) * ∑' w : ℤ × ℤ, g_dual w) =
    ε / (y : ℂ) ^ 2 * heckeThetaReal mc N (1 / y)
  rw [htsum_eq]
  have hpull : (∑' v : ℤ × ℤ, g_orig v) =
      (QuadRing.toComplex (hβ := hβ) pc.f₀ * quadGaussSum mc N pc.f₀) *
        ∑' v : ℤ × ℤ, mc.ψ ⟨v.1, v.2⟩ * iotaC β (v.1 : ℂ) (v.2 : ℂ) *
          Complex.exp (-((2 * π * (1 / y) / sqDN : ℝ) : ℂ) * (qForm β v.1 v.2 : ℂ)) :=
    tsum_mul_left
  rw [hpull, heckeThetaReal]
  dsimp only [ε]
  ring

/-- Shell expansion of `heckeThetaReal`: `heckeThetaReal mc N y = ∑' n, mc.coeff n * exp(-c₀ y n)`. -/
private lemma heckeThetaReal_eq_tsum_coeff {β : ℕ} (mc : QuadRing.MultCharData β) {N : ℕ} (hN : 0 < N)
    {y : ℝ} (hy : 0 < y) :
    let c₀ : ℝ := 2 * π / Real.sqrt ((discBeta β : ℝ) * (N : ℝ))
    heckeThetaReal mc N y = ∑' n : ℕ, mc.coeff n * Complex.exp (-((c₀ * y : ℝ) : ℂ) * (n : ℂ)) := by
  intro c₀
  let hβ := mc.hβ
  have hsumm := heckeThetaReal_summable mc hN hy
  let g : ℤ × ℤ → ℂ := fun v =>
    mc.ψ ⟨v.1, v.2⟩ * iotaC β (v.1 : ℂ) (v.2 : ℂ) *
      Complex.exp (-((2 * π * y / Real.sqrt ((discBeta β : ℝ) * (N : ℝ)) : ℝ) : ℂ) *
        (qForm β v.1 v.2 : ℂ))
  let fN : ℤ × ℤ → ℕ := fun v => (qForm β v.1 v.2).toNat
  let eFib := Equiv.sigmaFiberEquiv fN
  have hgs : Summable (fun p : Σ n : ℕ, {v : ℤ × ℤ // fN v = n} => g p.2.1) :=
    hsumm.comp_injective eFib.injective
  have hfib : (∑' v : ℤ × ℤ, g v) =
      ∑' n : ℕ, ∑' v : {v : ℤ × ℤ // fN v = n}, g v.1 := by
    rw [← eFib.tsum_eq g]
    exact hgs.tsum_sigma' (fun n => hgs.sigma_factor n)
  rw [heckeThetaReal]
  change ((QuadRing.unitCount β : ℂ)⁻¹) * ∑' v : ℤ × ℤ, g v = _
  rw [hfib, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have hset : {v : ℤ × ℤ | (qForm β v.1 v.2).toNat = n} = (latticeShell β n : Set (ℤ × ℤ)) := by
    ext v
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_latticeShell_iff hβ]
    constructor
    · intro h
      have hnn : 0 ≤ qForm β v.1 v.2 := by
        have := qForm_lower_bound hβ v.1 v.2
        nlinarith [sq_nonneg v.1, sq_nonneg v.2]
      omega
    · intro h; rw [h]; exact Int.toNat_natCast n
  have hsub_eq : (∑' v : {v : ℤ × ℤ // fN v = n}, g v.1) =
      ∑ v ∈ latticeShell β n, g v := by
    have h1 : (∑' v : {v : ℤ × ℤ // fN v = n}, g v.1) =
        ∑' v : (latticeShell β n : Set (ℤ × ℤ)), g v.1 := by
      refine Equiv.tsum_eq (Equiv.setCongr hset) (fun v => g v.1)
    rw [h1, tsum_fintype]
    exact Finset.sum_coe_sort (latticeShell β n) g
  rw [hsub_eq, QuadRing.MultCharData.coeff, thetaCoeff, mul_assoc]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hqv : qForm β v.1 v.2 = (n : ℤ) := (mem_latticeShell_iff hβ n v).mp hv
  change mc.ψ ⟨v.1, v.2⟩ * iotaC β (v.1 : ℂ) (v.2 : ℂ) *
      Complex.exp (-((2 * π * y / Real.sqrt ((discBeta β : ℝ) * (N : ℝ)) : ℝ) : ℂ) *
        (qForm β v.1 v.2 : ℂ)) =
    mc.ψ ⟨v.1, v.2⟩ * iotaC β (v.1 : ℂ) (v.2 : ℂ) *
      Complex.exp (-((c₀ * y : ℝ) : ℂ) * (n : ℂ))
  rw [hqv]; congr 1; congr 1; dsimp only [c₀]; push_cast; ring

/-- Polynomial bound on `‖mc.coeff n‖` for `mc : QuadRing.MultCharData β`. -/
private lemma multCharData_coeff_norm_le {β : ℕ} (mc : QuadRing.MultCharData β) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, ‖mc.coeff n‖ ≤ K * ((n : ℝ) + 1) ^ 3 := by
  let hβ := mc.hβ
  obtain ⟨B, hB, hχ⟩ := mc.toHecke.bounded
  refine ⟨(B + 1) * 200, by positivity, fun n => ?_⟩
  rw [QuadRing.MultCharData.coeff, thetaCoeff, norm_mul, norm_inv]
  have hw : (1 : ℝ) ≤ ‖(QuadRing.unitCount β : ℂ)‖ := by
    rw [Complex.norm_natCast]
    rcases hβ with h0 | h1
    · rw [h0]; norm_num [QuadRing.unitCount]
    · rw [h1]; norm_num [QuadRing.unitCount]
  have hinv : (‖(QuadRing.unitCount β : ℂ)‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hw
  have hsum_le : ‖∑ v ∈ latticeShell β n, mc.toHecke.χ v * iotaC β (v.1 : ℂ) (v.2 : ℂ)‖ ≤
      ((latticeShell β n).card : ℝ) * (B * (8 * (n : ℝ))) := by
    refine (norm_sum_le _ _).trans ?_
    calc (∑ v ∈ latticeShell β n, ‖mc.toHecke.χ v * iotaC β (v.1 : ℂ) (v.2 : ℂ)‖)
        ≤ ∑ _v ∈ latticeShell β n, (B * (8 * (n : ℝ))) := by
          refine Finset.sum_le_sum fun v hv => ?_
          rw [norm_mul]
          have hv_bd : |(v.1 : ℝ)| ≤ 2 * (n : ℝ) ∧ |(v.2 : ℝ)| ≤ 2 * (n : ℝ) := by
            simp only [latticeShell, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hv
            exact ⟨abs_le.mpr ⟨by exact_mod_cast hv.1.1.1, by exact_mod_cast hv.1.1.2⟩,
                   abs_le.mpr ⟨by exact_mod_cast hv.1.2.1, by exact_mod_cast hv.1.2.2⟩⟩
          have hiota : ‖iotaC β (v.1 : ℂ) (v.2 : ℂ)‖ ≤ 8 * (n : ℝ) := by
            rw [iotaC]
            have hDle : Real.sqrt (discBeta β : ℝ) ≤ 2 := by
              rcases hβ with h0 | h1
              · rw [h0]; simp only [discBeta, Nat.sub_zero, Nat.cast_ofNat]
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
              · rw [h1]; simp only [discBeta, Nat.reduceSub, Nat.cast_ofNat]
                calc Real.sqrt 3 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
                  _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            have hβle : (β : ℝ) ≤ 1 := by
              rcases hβ with h0 | h1
              · rw [h0]; norm_num
              · rw [h1]; norm_num
            have h1 : ‖(v.1 : ℂ)‖ = |(v.1 : ℝ)| := Complex.norm_intCast v.1
            have h2 : ‖((β : ℂ) / 2) * (v.2 : ℂ)‖ ≤ |(v.2 : ℝ)| := by
              rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_ofNat, Complex.norm_intCast]
              nlinarith [abs_nonneg (v.2 : ℝ)]
            have h3 : ‖I * ((Real.sqrt (discBeta β) : ℂ) / 2) * (v.2 : ℂ)‖ ≤ |(v.2 : ℝ)| := by
              rw [norm_mul, norm_mul, Complex.norm_I, one_mul, norm_div, Complex.norm_real,
                Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_ofNat, Complex.norm_intCast]
              nlinarith [abs_nonneg (v.2 : ℝ)]
            calc ‖((v.1 : ℂ) + ((β : ℂ) / 2) * (v.2 : ℂ)) +
                    I * ((Real.sqrt (discBeta β) : ℂ) / 2) * (v.2 : ℂ)‖
                ≤ ‖(v.1 : ℂ)‖ + ‖((β : ℂ) / 2) * (v.2 : ℂ)‖ +
                    ‖I * ((Real.sqrt (discBeta β) : ℂ) / 2) * (v.2 : ℂ)‖ :=
                  (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
              _ ≤ |(v.1 : ℝ)| + |(v.2 : ℝ)| + |(v.2 : ℝ)| := by linarith
              _ ≤ 8 * (n : ℝ) := by linarith
          exact mul_le_mul (hχ v) hiota (norm_nonneg _) hB
      _ = ((latticeShell β n).card : ℝ) * (B * (8 * (n : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : ((latticeShell β n).card : ℝ) ≤ (4 * (n : ℝ) + 1) ^ 2 := by
    have hsub : latticeShell β n ⊆
        (Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ))) ×ˢ (Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ))) :=
      Finset.filter_subset _ _
    have hc := Finset.card_le_card hsub
    rw [Finset.card_product, Int.card_Icc] at hc
    have h4 : (2 * (n : ℤ) + 1 - -(2 * (n : ℤ))).toNat = 4 * n + 1 := by omega
    rw [h4] at hc
    have hcR : ((latticeShell β n).card : ℝ) ≤ ((4 * n + 1) * (4 * n + 1) : ℕ) := by
      exact_mod_cast hc
    push_cast at hcR; nlinarith
  calc (‖(QuadRing.unitCount β : ℂ)‖)⁻¹ * ‖∑ v ∈ latticeShell β n, mc.toHecke.χ v * iotaC β (v.1 : ℂ) (v.2 : ℂ)‖
      ≤ 1 * (((latticeShell β n).card : ℝ) * (B * (8 * (n : ℝ)))) :=
        mul_le_mul hinv hsum_le (norm_nonneg _) zero_le_one
    _ ≤ (4 * (n : ℝ) + 1) ^ 2 * (B * (8 * (n : ℝ))) := by
        rw [one_mul]; exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ (B + 1) * 200 * ((n : ℝ) + 1) ^ 3 := by
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have h1 : (4 * (n : ℝ) + 1) ^ 2 * (8 * (n : ℝ)) ≤ 200 * ((n : ℝ) + 1) ^ 3 := by
          nlinarith [sq_nonneg ((n : ℝ) + 1)]
        have h2 : (4 * (n : ℝ) + 1) ^ 2 * (B * (8 * (n : ℝ))) =
            B * ((4 * (n : ℝ) + 1) ^ 2 * (8 * (n : ℝ))) := by ring
        rw [h2]
        nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ (n : ℝ) + 1) 3]

private lemma add_one_cube_le_eight_mul_four_pow (n : ℕ) : ((n : ℝ) + 1) ^ 3 ≤ 8 * (4 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    cases k with
    | zero => norm_num
    | succ m =>
      push_cast at ih ⊢
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have h1 : ((m : ℝ) + 1 + 1 + 1) ^ 3 ≤ 4 * ((m : ℝ) + 1 + 1) ^ 3 := by
        nlinarith [sq_nonneg ((m : ℝ) + 2)]
      calc ((m : ℝ) + 1 + 1 + 1) ^ 3 ≤ 4 * ((m : ℝ) + 1 + 1) ^ 3 := h1
        _ ≤ 4 * (8 * (4 : ℝ) ^ (m + 1)) := by linarith
        _ = 8 * (4 : ℝ) ^ (m + 1 + 1) := by rw [pow_succ]; ring

/-- Nonvanishing of `heckeThetaReal mc N` at sufficiently large `y > 0` (since `mc.coeff 1 = 1`). -/
private lemma heckeThetaReal_exists_ne_zero {β : ℕ} (mc : QuadRing.MultCharData β) {N : ℕ} (hN : 0 < N) :
    ∃ y : ℝ, 0 < y ∧ heckeThetaReal mc N y ≠ 0 := by
  let hβ := mc.hβ
  have hDpos : (0 : ℝ) < discBeta β := Nat.cast_pos.mpr (discBeta_pos hβ)
  let c₀ : ℝ := 2 * π / Real.sqrt ((discBeta β : ℝ) * (N : ℝ))
  have hc0 : 0 < c₀ := div_pos (by positivity) (Real.sqrt_pos.mpr (mul_pos hDpos (Nat.cast_pos.mpr hN)))
  obtain ⟨K, hK_pos, hcoeff_bd⟩ := multCharData_coeff_norm_le mc
  let u₀ : ℝ := max 4 (Real.log (64 * K + 1) + 4)
  have hu0_pos : 0 < u₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let y₀ : ℝ := u₀ / c₀
  have hy0_pos : 0 < y₀ := div_pos hu0_pos hc0
  have hu0_eq : c₀ * y₀ = u₀ := mul_div_cancel₀ u₀ hc0.ne'
  refine ⟨y₀, hy0_pos, ?_⟩
  rw [heckeThetaReal_eq_tsum_coeff mc hN hy0_pos, hu0_eq]
  have htsumm : Summable (fun n : ℕ => mc.coeff n * Complex.exp (-((u₀ : ℝ) : ℂ) * (n : ℂ))) := by
    have hgeom : Summable (fun n : ℕ => (K * 8) * (4 * Real.exp (-u₀)) ^ n) := by
      refine (summable_geometric_of_lt_one (by positivity) ?_).mul_left _
      have h4 : (4 : ℝ) ≤ u₀ := le_max_left _ _
      have hexp : Real.exp (-u₀) ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by linarith)
      have h4e : Real.exp 4 > 8 := by
        calc Real.exp 4 = Real.exp (((4 : ℕ) : ℝ) * 1) := by norm_num
          _ = (Real.exp 1) ^ 4 := by rw [Real.exp_nat_mul]
          _ ≥ 2 ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 4
          _ > 8 := by norm_num
      have hinv : Real.exp (-4) < 1 / 8 := by
        rw [Real.exp_neg]; exact inv_lt_of_inv_lt₀ (by norm_num) (by norm_num; exact h4e)
      linarith
    refine Summable.of_norm_bounded hgeom fun n => ?_
    rw [norm_mul, Complex.norm_exp]
    have hre : (-((u₀ : ℝ) : ℂ) * (n : ℂ)).re = -u₀ * (n : ℝ) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hre]
    have hpow : ((n : ℝ) + 1) ^ 3 ≤ 8 * (4 : ℝ) ^ n := add_one_cube_le_eight_mul_four_pow n
    have hexp_pow : Real.exp (-u₀ * (n : ℝ)) = (Real.exp (-u₀)) ^ n := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hexp_pow, mul_pow]
    calc ‖mc.coeff n‖ * (Real.exp (-u₀)) ^ n
        ≤ (K * ((n : ℝ) + 1) ^ 3) * (Real.exp (-u₀)) ^ n := by gcongr; exact hcoeff_bd n
      _ ≤ (K * (8 * (4 : ℝ) ^ n)) * (Real.exp (-u₀)) ^ n := by gcongr
      _ = K * 8 * ((4 : ℝ) ^ n * (Real.exp (-u₀)) ^ n) := by ring
  have hsucc : Summable (fun n : ℕ => mc.coeff (n + 1) * Complex.exp (-((u₀ : ℝ) : ℂ) * ((n + 1 : ℕ) : ℂ))) :=
    htsumm.comp_injective Nat.succ_injective
  rw [htsumm.tsum_eq_zero_add, hsucc.tsum_eq_zero_add]
  have hc0_eq : mc.coeff 0 = 0 := by simp [QuadRing.MultCharData.coeff, thetaCoeff_zero]
  have hc1_eq : mc.coeff 1 = 1 := mc.coeff_one
  rw [hc0_eq, zero_mul, zero_add, hc1_eq, one_mul]
  have hlead : Complex.exp (-((u₀ : ℝ) : ℂ) * ((0 + 1 : ℕ) : ℂ)) = ((Real.exp (-u₀) : ℝ) : ℂ) := by
    simp [Complex.ofReal_exp]
  rw [hlead]
  have htail_lt :
      ‖∑' k : ℕ, mc.coeff (k + 1 + 1) * Complex.exp (-((u₀ : ℝ) : ℂ) * ((k + 1 + 1 : ℕ) : ℂ))‖ <
        Real.exp (-u₀) := by
    let r : ℝ := 4 * Real.exp (-u₀)
    have hr_pos : 0 < r := by positivity
    have hr_le : r ≤ 1 / 4 := by
      have h4 : (4 : ℝ) ≤ u₀ := le_max_left _ _
      have h4e : Real.exp 4 ≥ 16 := by
        calc Real.exp 4 = Real.exp (((4 : ℕ) : ℝ) * 1) := by norm_num
          _ = (Real.exp 1) ^ 4 := by rw [Real.exp_nat_mul]
          _ ≥ 2 ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 4
          _ = 16 := by norm_num
      have hinv : Real.exp (-u₀) ≤ 1 / 16 := by
        calc Real.exp (-u₀) ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by linarith)
          _ = (Real.exp 4)⁻¹ := Real.exp_neg 4
          _ ≤ 16⁻¹ := inv_anti₀ (by norm_num) h4e
          _ = 1 / 16 := by norm_num
      dsimp only [r]; linarith
    have hgeom2 : Summable (fun k : ℕ => (K * 8 * r ^ 2) * r ^ k) :=
      (summable_geometric_of_lt_one hr_pos.le (by linarith)).mul_left _
    have hbd : ∀ k : ℕ,
        ‖mc.coeff (k + 1 + 1) * Complex.exp (-((u₀ : ℝ) : ℂ) * ((k + 1 + 1 : ℕ) : ℂ))‖ ≤
          (K * 8 * r ^ 2) * r ^ k := by
      intro k
      rw [norm_mul, Complex.norm_exp]
      have hre : (-((u₀ : ℝ) : ℂ) * ((k + 1 + 1 : ℕ) : ℂ)).re = -u₀ * ((k + 2 : ℕ) : ℝ) := by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [hre]
      have hpow : (((k + 2 : ℕ) : ℝ) + 1) ^ 3 ≤ 8 * (4 : ℝ) ^ (k + 2) :=
        add_one_cube_le_eight_mul_four_pow (k + 2)
      have hexp_pow : Real.exp (-u₀ * ((k + 2 : ℕ) : ℝ)) = (Real.exp (-u₀)) ^ (k + 2) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hexp_pow]
      calc ‖mc.coeff (k + 1 + 1)‖ * (Real.exp (-u₀)) ^ (k + 2)
          ≤ (K * (((k + 2 : ℕ) : ℝ) + 1) ^ 3) * (Real.exp (-u₀)) ^ (k + 2) := by
            gcongr; exact hcoeff_bd (k + 2)
        _ ≤ (K * (8 * (4 : ℝ) ^ (k + 2))) * (Real.exp (-u₀)) ^ (k + 2) := by gcongr
        _ = (K * 8 * r ^ 2) * r ^ k := by dsimp only [r]; rw [mul_pow, pow_add, pow_add]; ring
    have htsum_bd := norm_tsum_le_tsum_norm (htsumm.comp_injective (Nat.succ_injective.comp Nat.succ_injective)).norm
    have hle1 : ‖∑' k : ℕ, mc.coeff (k + 1 + 1) * Complex.exp (-((u₀ : ℝ) : ℂ) * ((k + 1 + 1 : ℕ) : ℂ))‖ ≤
        ∑' k : ℕ, (K * 8 * r ^ 2) * r ^ k :=
      htsum_bd.trans (Summable.tsum_le_tsum hbd
        (htsumm.comp_injective (Nat.succ_injective.comp Nat.succ_injective)).norm hgeom2)
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le (by linarith)] at hle1
    have hlog_bd : (64 * K + 1) * Real.exp (-u₀) ≤ Real.exp (-4) := by
      have hu_ge : Real.log (64 * K + 1) + 4 ≤ u₀ := le_max_right _ _
      have hpos64 : 0 < 64 * K + 1 := by positivity
      calc (64 * K + 1) * Real.exp (-u₀)
          = Real.exp (Real.log (64 * K + 1) - u₀) := by
            rw [Real.exp_sub, Real.exp_log hpos64, div_eq_mul_inv, ← Real.exp_neg]
        _ ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by linarith)
    have he4_lt : Real.exp (-4) < 1 / 10 := by
      have h4e : Real.exp 4 > 10 := by
        calc Real.exp 4 = Real.exp (((4 : ℕ) : ℝ) * 1) := by norm_num
          _ = (Real.exp 1) ^ 4 := by rw [Real.exp_nat_mul]
          _ ≥ 2 ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 4
          _ > 10 := by norm_num
      rw [Real.exp_neg]; exact inv_lt_of_inv_lt₀ (by norm_num) (by norm_num; exact h4e)
    have hr2_eq : K * 8 * r ^ 2 * (1 - r)⁻¹ ≤ 32 * K * 8 * (Real.exp (-u₀)) ^ 2 := by
      have hinv_le : (1 - r)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      calc K * 8 * r ^ 2 * (1 - r)⁻¹ ≤ K * 8 * r ^ 2 * 2 :=
            mul_le_mul_of_nonneg_left hinv_le (by positivity)
        _ = 32 * K * 8 * (Real.exp (-u₀)) ^ 2 := by dsimp only [r]; ring
    calc ‖∑' k : ℕ, mc.coeff (k + 1 + 1) * Complex.exp (-((u₀ : ℝ) : ℂ) * ((k + 1 + 1 : ℕ) : ℂ))‖
        ≤ K * 8 * r ^ 2 * (1 - r)⁻¹ := hle1
      _ ≤ 32 * K * 8 * (Real.exp (-u₀)) ^ 2 := hr2_eq
      _ = (256 * K * Real.exp (-u₀)) * Real.exp (-u₀) := by ring
      _ < 1 * Real.exp (-u₀) := by
          gcongr
          have h1 : 256 * K * Real.exp (-u₀) ≤ 4 * ((64 * K + 1) * Real.exp (-u₀)) := by
            nlinarith [Real.exp_pos (-u₀)]
          linarith
      _ = Real.exp (-u₀) := one_mul _
  intro hzero
  have hneg : ∑' k : ℕ, mc.coeff (k + 1 + 1) * Complex.exp (-((u₀ : ℝ) : ℂ) * ((k + 1 + 1 : ℕ) : ℂ)) =
      -((Real.exp (-u₀) : ℝ) : ℂ) := by linear_combination hzero
  rw [hneg, norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)] at htail_lt
  exact lt_irrefl _ htail_lt

/-- **Main Theorem of Part 6A — Exact Hecke Functional Equation on `(0, ∞)`:**
For any `mc : QuadRing.MultCharData β` with primitive conductor `pc : PrimCondData mc`,
let `N := pc.f₀.norm` and `ε := -(toComplex pc.f₀ * quadGaussSum mc N pc.f₀) / (N : ℂ) ^ 2`.
Then `heckeThetaReal mc N y = (ε / y ^ 2) * heckeThetaReal mc N (1 / y)` for all `y > 0`,
`ε ^ 2 = 1`, and `‖ε‖ = 1`! -/
private theorem heckeThetaReal_func_eq {β : ℕ} (mc : QuadRing.MultCharData β) (pc : PrimCondData mc)
    (hconj : ∀ z : QuadRing β, mc.ψ z.conj = star (mc.ψ z))
    (hnorm1 : ∀ z : QuadRing β, Nat.Coprime z.norm mc.M → ‖mc.ψ z‖ = 1) :
    let N := pc.f₀.norm
    let ε : ℂ := -(QuadRing.toComplex (hβ := mc.hβ) pc.f₀ * quadGaussSum mc N pc.f₀) / ((N : ℂ) ^ 2)
    (∀ y : ℝ, 0 < y → heckeThetaReal mc N y = ε / (y : ℂ) ^ 2 * heckeThetaReal mc N (1 / y)) ∧
      ε ^ 2 = 1 ∧ ‖ε‖ = 1 := by
  intro N ε
  have hN_pos : 0 < N := (QuadRing.norm_pos_iff (hβ := mc.hβ) pc.f₀).mpr pc.hf₀_ne
  have hstep : ∀ y : ℝ, 0 < y →
      heckeThetaReal mc N y = ε / (y : ℂ) ^ 2 * heckeThetaReal mc N (1 / y) :=
    heckeThetaReal_func_eq_step mc pc hconj hnorm1
  obtain ⟨y₀, hy0, hne0⟩ := heckeThetaReal_exists_ne_zero mc hN_pos
  have hsq : ε ^ 2 = 1 := by
    have h1 := hstep y₀ hy0
    have h2 := hstep (1 / y₀) (one_div_pos.mpr hy0)
    rw [one_div_one_div] at h2
    rw [h2] at h1
    have hy0C : (y₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0.ne'
    have h3 : heckeThetaReal mc N y₀ = ε ^ 2 * heckeThetaReal mc N y₀ := by
      have hdiv : ε / (y₀ : ℂ) ^ 2 * (ε / ((1 / y₀ : ℝ) : ℂ) ^ 2 * heckeThetaReal mc N y₀) =
          ε ^ 2 * heckeThetaReal mc N y₀ := by
        push_cast; field_simp [hy0C]
      rw [← hdiv]; exact h1
    have h4 : (ε ^ 2 - 1) * heckeThetaReal mc N y₀ = 0 := by linear_combination -h3
    exact sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_right hne0)
  have hnorm_ε : ‖ε‖ = 1 := by
    have h1 : ‖ε‖ ^ 2 = 1 := by rw [← norm_pow, hsq, norm_one]
    nlinarith [norm_nonneg ε]
  exact ⟨hstep, hsq, hnorm_ε⟩

end PrimitiveConductor

section MellinContinuation

/-- Exact norm of `iotaC β x y` is `√(Q_β(x, y))`. -/
private lemma norm_iotaC_eq_sqrt_qForm {β : ℕ} (hβ : β = 0 ∨ β = 1) (x y : ℤ) :
    ‖iotaC β (x : ℂ) (y : ℂ)‖ = Real.sqrt (qForm β x y : ℝ) := by
  have hsq : ‖iotaC β (x : ℂ) (y : ℂ)‖ ^ 2 = (qForm β x y : ℝ) := by
    rw [← Complex.normSq_eq_norm_sq, iotaC, Complex.normSq_apply]
    have hre : ((x : ℂ) + ((β : ℂ) / 2) * (y : ℂ) +
        I * ((Real.sqrt (discBeta β) : ℂ) / 2) * (y : ℂ)).re =
        (x : ℝ) + ((β : ℝ) / 2) * (y : ℝ) := by
      simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    have him : ((x : ℂ) + ((β : ℂ) / 2) * (y : ℂ) +
        I * ((Real.sqrt (discBeta β) : ℂ) / 2) * (y : ℂ)).im =
        (Real.sqrt (discBeta β : ℝ) / 2) * (y : ℝ) := by
      simp [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    rw [hre, him]
    have hDsq : (Real.sqrt (discBeta β : ℝ)) ^ 2 = 4 - (β : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (Nat.cast_nonneg _)]
      rcases hβ with rfl | rfl <;> norm_num [discBeta]
    simp only [qForm]; push_cast
    nlinarith [hDsq]
  have hnn : 0 ≤ (qForm β x y : ℝ) := by
    have h := qForm_lower_bound hβ x y
    have hR : ((x ^ 2 + y ^ 2 : ℤ) : ℝ) ≤ (2 * qForm β x y : ℤ) := by exact_mod_cast h
    push_cast at hR; nlinarith [sq_nonneg (x : ℝ), sq_nonneg (y : ℝ)]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- Sharp cardinality bound on `latticeShell β n`: for each `x`, at most 2 values of `y` solve `x² + βxy + y² = n`,
so `(latticeShell β n).card ≤ 12 * √n` for `n ≥ 1`. -/
private lemma card_latticeShell_le {β : ℕ} (hβ : β = 0 ∨ β = 1) {n : ℕ} (hn : 1 ≤ n) :
    ((latticeShell β n).card : ℝ) ≤ 12 * Real.sqrt (n : ℝ) := by
  let Sx : Finset ℤ := Finset.Icc (-(Nat.sqrt (2 * n) : ℤ)) (Nat.sqrt (2 * n) : ℤ)
  have hx_mem : ∀ v ∈ latticeShell β n, v.1 ∈ Sx := by
    intro v hv
    have hq : qForm β v.1 v.2 = (n : ℤ) := (mem_latticeShell_iff hβ n v).mp hv
    have hlb : v.1 ^ 2 + v.2 ^ 2 ≤ 2 * (n : ℤ) := by
      rw [← hq]; exact qForm_lower_bound hβ v.1 v.2
    have hxsq : v.1 ^ 2 ≤ 2 * (n : ℤ) := by nlinarith [sq_nonneg v.2]
    have hxnat : v.1.natAbs ^ 2 ≤ 2 * n := by
      have hZ : (v.1.natAbs : ℤ) ^ 2 ≤ 2 * (n : ℤ) := by rw [Int.natAbs_sq]; exact hxsq
      exact_mod_cast hZ
    have hxle : v.1.natAbs ≤ Nat.sqrt (2 * n) := Nat.le_sqrt.mpr (by simpa [sq] using hxnat)
    simp only [Sx, Finset.mem_Icc]
    have h1 : -(v.1.natAbs : ℤ) ≤ v.1 ∧ v.1 ≤ (v.1.natAbs : ℤ) :=
      ⟨neg_le_of_abs_le (by simp), le_of_abs_le (by simp)⟩
    omega
  -- Partition `latticeShell β n` by `Prod.fst` into fibers over `Sx`
  have hpart : (latticeShell β n).card =
      ∑ x ∈ Sx, ((latticeShell β n).filter (fun v => v.1 = x)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext v
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun hv => ⟨v.1, hx_mem v hv, hv, rfl⟩, fun ⟨_, _, hv, _⟩ => hv⟩
    · intro x₁ _ x₂ _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      simp only [Finset.mem_filter] at hv₁ hv₂
      exact hne (hv₁.2.symm.trans hv₂.2)
  have hfib_le : ∀ x ∈ Sx, ((latticeShell β n).filter (fun v => v.1 = x)).card ≤ 2 := by
    intro x _
    let F := (latticeShell β n).filter (fun v => v.1 = x)
    by_cases hne : F.Nonempty
    · obtain ⟨v₀, hv₀⟩ := hne
      have hsub : F ⊆ {(x, v₀.2), (x, -((β : ℤ) * x) - v₀.2)} := by
        intro v hv
        simp only [F, Finset.mem_filter] at hv hv₀
        have hq := (mem_latticeShell_iff hβ n v).mp hv.1
        have hq0 := (mem_latticeShell_iff hβ n v₀).mp hv₀.1
        rw [hv.2] at hq
        rw [hv₀.2] at hq0
        have hdiff : (v.2 - v₀.2) * (v.2 + v₀.2 + (β : ℤ) * x) = 0 := by
          simp only [qForm] at hq hq0; linear_combination hq - hq0
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases mul_eq_zero.mp hdiff with h1 | h2
        · left; exact Prod.ext hv.2 (sub_eq_zero.mp h1)
        · right; exact Prod.ext hv.2 (by linarith)
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
    · have hFe : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      change F.card ≤ 2
      rw [hFe, Finset.card_empty]; omega
  have hcard_nat : (latticeShell β n).card ≤ 2 * Sx.card := by
    rw [hpart]
    calc (∑ x ∈ Sx, ((latticeShell β n).filter (fun v => v.1 = x)).card)
        ≤ ∑ _x ∈ Sx, 2 := Finset.sum_le_sum hfib_le
      _ = Sx.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 2 * Sx.card := mul_comm _ _
  have hSx_card : Sx.card = 2 * Nat.sqrt (2 * n) + 1 := by
    simp only [Sx, Int.card_Icc]; omega
  have hsq_le : (Nat.sqrt (2 * n) : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (by positivity)]
    have h1 : (Nat.sqrt (2 * n)) ^ 2 ≤ 2 * n := by simpa [sq] using Nat.sqrt_le (2 * n)
    exact_mod_cast h1
  have hsq2 : Real.sqrt (2 * (n : ℝ)) ≤ 2 * Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_mul (by norm_num)]
    have : Real.sqrt 2 ≤ 2 := by
      calc Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  have h1_le_sq : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg _)]; norm_num; exact_mod_cast hn
  have hR : ((latticeShell β n).card : ℝ) ≤ 2 * (2 * (Nat.sqrt (2 * n) : ℝ) + 1) := by
    have h1 : (latticeShell β n).card ≤ 2 * (2 * Nat.sqrt (2 * n) + 1) := hSx_card ▸ hcard_nat
    exact_mod_cast h1
  linarith

/-- Sharp linear bound `‖mc.coeff n‖ ≤ C * n` for all `n : ℕ`. -/
private lemma multCharData_coeff_linear_bound {β : ℕ} (mc : QuadRing.MultCharData β) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖mc.coeff n‖ ≤ C * (n : ℝ) := by
  let hβ := mc.hβ
  obtain ⟨B, hB, hχ⟩ := mc.toHecke.bounded
  refine ⟨12 * (B + 1), by positivity, fun n => ?_⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [QuadRing.MultCharData.coeff, thetaCoeff_zero]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    rw [QuadRing.MultCharData.coeff, thetaCoeff, norm_mul, norm_inv]
    have hw : (1 : ℝ) ≤ ‖(QuadRing.unitCount β : ℂ)‖ := by
      rw [Complex.norm_natCast]
      rcases hβ with h0 | h1
      · rw [h0]; norm_num [QuadRing.unitCount]
      · rw [h1]; norm_num [QuadRing.unitCount]
    have hinv : (‖(QuadRing.unitCount β : ℂ)‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hw
    have hsum : ‖∑ v ∈ latticeShell β n, mc.toHecke.χ v * iotaC β (v.1 : ℂ) (v.2 : ℂ)‖ ≤
        ((latticeShell β n).card : ℝ) * (B * Real.sqrt (n : ℝ)) := by
      refine (norm_sum_le _ _).trans ?_
      calc (∑ v ∈ latticeShell β n, ‖mc.toHecke.χ v * iotaC β (v.1 : ℂ) (v.2 : ℂ)‖)
          ≤ ∑ _v ∈ latticeShell β n, (B * Real.sqrt (n : ℝ)) := by
            refine Finset.sum_le_sum fun v hv => ?_
            rw [norm_mul, norm_iotaC_eq_sqrt_qForm hβ, (mem_latticeShell_iff hβ n v).mp hv,
              Int.cast_natCast]
            exact mul_le_mul_of_nonneg_right (hχ v) (Real.sqrt_nonneg _)
        _ = ((latticeShell β n).card : ℝ) * (B * Real.sqrt (n : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hcard := card_latticeShell_le hβ hn1
    have hsq_sq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
    calc (‖(QuadRing.unitCount β : ℂ)‖)⁻¹ * ‖∑ v ∈ latticeShell β n, mc.toHecke.χ v * iotaC β (v.1 : ℂ) (v.2 : ℂ)‖
        ≤ 1 * (((latticeShell β n).card : ℝ) * (B * Real.sqrt (n : ℝ))) :=
          mul_le_mul hinv hsum (norm_nonneg _) zero_le_one
      _ ≤ (12 * Real.sqrt (n : ℝ)) * (B * Real.sqrt (n : ℝ)) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 12 * B * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
      _ = 12 * B * (n : ℝ) := by rw [hsq_sq]
      _ ≤ 12 * (B + 1) * (n : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- Exponential decay of `heckeThetaReal mc N y` for `y ≥ 1` (and continuity on `(0, ∞)`). -/
private lemma heckeThetaReal_exp_decay {β : ℕ} (mc : QuadRing.MultCharData β) {N : ℕ} (hN : 0 < N) :
    let c₀ : ℝ := 2 * π / Real.sqrt ((discBeta β : ℝ) * (N : ℝ))
    ∃ K : ℝ, 0 < K ∧ ∀ y : ℝ, 1 ≤ y →
      ‖heckeThetaReal mc N y‖ ≤ K * Real.exp (-(c₀ / 2) * y) := by
  intro c₀
  have hDpos : (0 : ℝ) < discBeta β := Nat.cast_pos.mpr (discBeta_pos mc.hβ)
  have hc0 : 0 < c₀ := div_pos (by positivity) (Real.sqrt_pos.mpr (mul_pos hDpos (Nat.cast_pos.mpr hN)))
  obtain ⟨C, hC, hcoeff⟩ := multCharData_coeff_linear_bound mc
  -- Bound `n * exp(-(c₀/2) * n) ≤ (2 / c₀) * exp(-(c₀/4) * n)` for all `n ≥ 1`, and `exp(-(c₀/2)*n*y) ≤ exp(-(c₀/2)*y) * exp(-(c₀/2)*(n-1))`
  let r : ℝ := Real.exp (-(c₀ / 2))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsum_nr : Summable (fun n : ℕ => (n : ℝ) * r ^ n) := by
    have h1 : Summable (fun n : ℕ => (2 / (c₀ / 2)) * (Real.exp (-(c₀ / 4))) ^ n) :=
      (summable_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (by linarith))).mul_left _
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) h1
    have hne : (n : ℝ) * (c₀ / 4) ≤ Real.exp ((n : ℝ) * (c₀ / 4)) := by
      linarith [Real.add_one_le_exp ((n : ℝ) * (c₀ / 4))]
    have hdiv : (n : ℝ) * Real.exp (-(c₀ / 4) * (n : ℝ)) ≤ 4 / c₀ := by
      have hpos : 0 < Real.exp ((n : ℝ) * (c₀ / 4)) := Real.exp_pos _
      rw [show -(c₀ / 4) * (n : ℝ) = -((n : ℝ) * (c₀ / 4)) by ring, Real.exp_neg, ← div_eq_mul_inv,
        div_le_iff₀ hpos]
      have : (n : ℝ) ≤ (4 / c₀) * ((n : ℝ) * (c₀ / 4)) := by field_simp [hc0.ne']; rfl
      nlinarith [div_pos (by norm_num : (0 : ℝ) < 4) hc0]
    have hexp_split : r ^ n = Real.exp (-(c₀ / 4) * (n : ℝ)) * (Real.exp (-(c₀ / 4))) ^ n := by
      dsimp only [r]
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    rw [hexp_split]
    calc (n : ℝ) * (Real.exp (-(c₀ / 4) * (n : ℝ)) * (Real.exp (-(c₀ / 4))) ^ n)
        = ((n : ℝ) * Real.exp (-(c₀ / 4) * (n : ℝ))) * (Real.exp (-(c₀ / 4))) ^ n := by ring
      _ ≤ (4 / c₀) * (Real.exp (-(c₀ / 4))) ^ n := by gcongr
      _ = 2 / (c₀ / 2) * (Real.exp (-(c₀ / 4))) ^ n := by ring
  let S : ℝ := ∑' n : ℕ, (n : ℝ) * r ^ n
  have hS_nn : 0 ≤ S := tsum_nonneg fun _ => by positivity
  refine ⟨C * (S + 1), by positivity, fun y hy => ?_⟩
  have hy_pos : 0 < y := by linarith
  rw [heckeThetaReal_eq_tsum_coeff mc hN hy_pos]
  have hterm_bd : ∀ n : ℕ,
      ‖mc.coeff n * Complex.exp (-((c₀ * y : ℝ) : ℂ) * (n : ℂ))‖ ≤
        (C * Real.exp (-(c₀ / 2) * y)) * ((n : ℝ) * r ^ n) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [QuadRing.MultCharData.coeff, thetaCoeff_zero]
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
      rw [norm_mul, Complex.norm_exp]
      have hre : (-((c₀ * y : ℝ) : ℂ) * (n : ℂ)).re = -(c₀ * y) * (n : ℝ) := by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [hre]
      have hexp_le : Real.exp (-(c₀ * y) * (n : ℝ)) ≤ Real.exp (-(c₀ / 2) * y) * r ^ n := by
        dsimp only [r]
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        have hny : y + (n : ℝ) ≤ 2 * (y * (n : ℝ)) := by nlinarith
        have hmul := mul_le_mul_of_nonneg_left hny hc0.le
        exact Real.exp_le_exp.mpr (by linarith)
      calc ‖mc.coeff n‖ * Real.exp (-(c₀ * y) * (n : ℝ))
          ≤ (C * (n : ℝ)) * (Real.exp (-(c₀ / 2) * y) * r ^ n) :=
            mul_le_mul (hcoeff n) hexp_le (Real.exp_nonneg _) (by positivity)
        _ = (C * Real.exp (-(c₀ / 2) * y)) * ((n : ℝ) * r ^ n) := by ring
  have hdom : Summable (fun n : ℕ => (C * Real.exp (-(c₀ / 2) * y)) * ((n : ℝ) * r ^ n)) :=
    hsum_nr.mul_left _
  have hsumm_norm : Summable (fun n : ℕ => ‖mc.coeff n * Complex.exp (-((c₀ * y : ℝ) : ℂ) * (n : ℂ))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_bd hdom
  calc ‖∑' n : ℕ, mc.coeff n * Complex.exp (-((c₀ * y : ℝ) : ℂ) * (n : ℂ))‖
      ≤ ∑' n : ℕ, ‖mc.coeff n * Complex.exp (-((c₀ * y : ℝ) : ℂ) * (n : ℂ))‖ :=
        norm_tsum_le_tsum_norm hsumm_norm
    _ ≤ ∑' n : ℕ, (C * Real.exp (-(c₀ / 2) * y)) * ((n : ℝ) * r ^ n) :=
        Summable.tsum_le_tsum hterm_bd hsumm_norm hdom
    _ = C * Real.exp (-(c₀ / 2) * y) * S := tsum_mul_left
    _ ≤ C * (S + 1) * Real.exp (-(c₀ / 2) * y) := by nlinarith [Real.exp_pos (-(c₀ / 2) * y)]

/-- Continuity of `heckeThetaReal mc N` on `(0, ∞)`. -/
private lemma heckeThetaReal_continuousOn {β : ℕ} (mc : QuadRing.MultCharData β) {N : ℕ} (hN : 0 < N) :
    ContinuousOn (heckeThetaReal mc N) (Ioi (0 : ℝ)) := by
  let hβ := mc.hβ
  have hDpos : (0 : ℝ) < discBeta β := Nat.cast_pos.mpr (discBeta_pos hβ)
  let c₀ : ℝ := 2 * π / Real.sqrt ((discBeta β : ℝ) * (N : ℝ))
  have hc0 : 0 < c₀ := div_pos (by positivity) (Real.sqrt_pos.mpr (mul_pos hDpos (Nat.cast_pos.mpr hN)))
  obtain ⟨C, hC, hcoeff⟩ := multCharData_coeff_linear_bound mc
  intro y₀ hy₀
  have hy₀_pos : 0 < y₀ := hy₀
  let δ : ℝ := y₀ / 2
  have hδ_pos : 0 < δ := by positivity
  -- Uniform bound on `Ioo δ (y₀ + 1)` via `exp(-c₀ δ n)`
  let r : ℝ := Real.exp (-(c₀ * δ))
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have hsum_maj : Summable (fun n : ℕ => C * (n : ℝ) * r ^ n) := by
    have h1 : Summable (fun n : ℕ => (C * (2 / (c₀ * δ))) * (Real.exp (-(c₀ * δ / 2))) ^ n) :=
      (summable_geometric_of_lt_one (Real.exp_nonneg _)
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)))).mul_left _
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) h1
    have hne : (n : ℝ) * (c₀ * δ / 2) ≤ Real.exp ((n : ℝ) * (c₀ * δ / 2)) := by
      linarith [Real.add_one_le_exp ((n : ℝ) * (c₀ * δ / 2))]
    have hdiv : (n : ℝ) * Real.exp (-(c₀ * δ / 2) * (n : ℝ)) ≤ 2 / (c₀ * δ) := by
      have hpos : 0 < Real.exp ((n : ℝ) * (c₀ * δ / 2)) := Real.exp_pos _
      rw [show -(c₀ * δ / 2) * (n : ℝ) = -((n : ℝ) * (c₀ * δ / 2)) by ring, Real.exp_neg,
        ← div_eq_mul_inv, div_le_iff₀ hpos]
      have hcd_ne : c₀ * δ ≠ 0 := (mul_pos hc0 hδ_pos).ne'
      have : (n : ℝ) = (2 / (c₀ * δ)) * ((n : ℝ) * (c₀ * δ / 2)) := by field_simp [hcd_ne]
      nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) (mul_pos hc0 hδ_pos)]
    have hexp_split : r ^ n = Real.exp (-(c₀ * δ / 2) * (n : ℝ)) * (Real.exp (-(c₀ * δ / 2))) ^ n := by
      dsimp only [r]; rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    rw [hexp_split]
    calc C * (n : ℝ) * (Real.exp (-(c₀ * δ / 2) * (n : ℝ)) * (Real.exp (-(c₀ * δ / 2))) ^ n)
        = C * ((n : ℝ) * Real.exp (-(c₀ * δ / 2) * (n : ℝ))) * (Real.exp (-(c₀ * δ / 2))) ^ n := by ring
      _ ≤ C * (2 / (c₀ * δ)) * (Real.exp (-(c₀ * δ / 2))) ^ n := by gcongr
  have hcont_on_Ioi : ContinuousOn (fun y : ℝ => ∑' n : ℕ, mc.coeff n * Complex.exp (-((c₀ * y : ℝ) : ℂ) * (n : ℂ)))
      (Ioi δ) := by
    refine continuousOn_tsum (u := fun n : ℕ => C * (n : ℝ) * r ^ n) ?_ hsum_maj ?_
    · intro n
      refine Continuous.continuousOn ?_
      exact continuous_const.mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).neg.mul continuous_const))
    · intro n y hy
      rw [norm_mul, Complex.norm_exp]
      have hre : (-((c₀ * y : ℝ) : ℂ) * (n : ℂ)).re = -(c₀ * y) * (n : ℝ) := by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [hre]
      have hexp : Real.exp (-(c₀ * y) * (n : ℝ)) ≤ r ^ n := by
        dsimp only [r]; rw [← Real.exp_nat_mul]
        have hlt : δ < y := hy
        have hmul : (c₀ * (n : ℝ)) * δ ≤ (c₀ * (n : ℝ)) * y :=
          mul_le_mul_of_nonneg_left hlt.le (mul_nonneg hc0.le (Nat.cast_nonneg n))
        exact Real.exp_le_exp.mpr (by linarith)
      exact mul_le_mul (hcoeff n) hexp (Real.exp_nonneg _) (by positivity)
  have hcont_at : ContinuousAt (fun y : ℝ => ∑' n : ℕ, mc.coeff n * Complex.exp (-((c₀ * y : ℝ) : ℂ) * (n : ℂ))) y₀ :=
    hcont_on_Ioi.continuousAt (Ioi_mem_nhds (by dsimp only [δ]; linarith))
  have heq : heckeThetaReal mc N =ᶠ[𝓝 y₀] fun y : ℝ => ∑' n : ℕ, mc.coeff n * Complex.exp (-((c₀ * y : ℝ) : ℂ) * (n : ℂ)) := by
    filter_upwards [Ioi_mem_nhds hy₀_pos] with y hy
    exact heckeThetaReal_eq_tsum_coeff mc hN hy
  exact (hcont_at.congr heq.symm).continuousWithinAt

/-- Exponential beats any real power on `[1, ∞)`: `∫_{y ∈ Ioi 1} y^R * exp(-c * y) < ∞` for `c > 0`. -/
private lemma integrableOn_rpow_mul_exp_Ioi {c : ℝ} (hc : 0 < c) (R : ℝ) :
    IntegrableOn (fun y : ℝ => y ^ R * Real.exp (-c * y)) (Ioi (1 : ℝ)) := by
  let k : ℕ := max 0 ⌈R⌉₊ + 1
  have hR_le : R ≤ (k : ℝ) := by
    have : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
    have hk : (⌈R⌉₊ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : ⌈R⌉₊ ≤ k)
    linarith
  have hmaj : IntegrableOn (fun y : ℝ => ((k.factorial : ℝ) * (2 / c) ^ k) * Real.exp (-(c / 2) * y))
      (Ioi (1 : ℝ)) := by
    have h1 : IntegrableOn (fun y : ℝ => Real.exp (-(c / 2) * y)) (Ioi (0 : ℝ)) := by
      simpa [neg_mul] using integrableOn_exp_mul_Ioi (by linarith : -(c / 2) < 0) (0 : ℝ)
    exact (h1.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul _
  refine hmaj.mono' ?_ ?_
  · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi)
    refine ContinuousOn.mul ?_ (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    exact fun y hy => (Real.continuousAt_rpow_const y R (Or.inl (by linarith [show (1 : ℝ) < y from hy]))).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy1 : (1 : ℝ) ≤ y := le_of_lt hy
    have hy0 : 0 < y := by linarith
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hy0.le R) (Real.exp_nonneg _))]
    have hpow : y ^ R ≤ y ^ k := by
      calc y ^ R ≤ y ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hy1 hR_le
        _ = y ^ k := Real.rpow_natCast y k
    have hexp_k : ((c / 2) * y) ^ k / (k.factorial : ℝ) ≤ Real.exp ((c / 2) * y) :=
      Real.pow_div_factorial_le_exp _ (by positivity) k
    have hyk_exp : y ^ k * Real.exp (-(c / 2) * y) ≤ (k.factorial : ℝ) * (2 / c) ^ k := by
      have hpos : 0 < Real.exp ((c / 2) * y) := Real.exp_pos _
      rw [show -(c / 2) * y = -((c / 2) * y) by ring, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hpos]
      have h1 : y ^ k = ((k.factorial : ℝ) * (2 / c) ^ k) * (((c / 2) * y) ^ k / (k.factorial : ℝ)) := by
        have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hcc : (2 / c) ^ k * (c / 2) ^ k = 1 := by
          rw [← mul_pow, show (2 / c) * (c / 2) = 1 by field_simp [hc.ne'], one_pow]
        symm
        calc ((k.factorial : ℝ) * (2 / c) ^ k) * (((c / 2) * y) ^ k / (k.factorial : ℝ))
            = ((2 / c) ^ k * (c / 2) ^ k) * y ^ k * ((k.factorial : ℝ) / (k.factorial : ℝ)) := by
              rw [mul_pow]; ring
          _ = y ^ k := by rw [hcc, div_self hk0]; ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left hexp_k (by positivity)
    have hexp_split : Real.exp (-c * y) = Real.exp (-(c / 2) * y) * Real.exp (-(c / 2) * y) := by
      rw [← Real.exp_add]; congr 1; ring
    calc y ^ R * Real.exp (-c * y)
        ≤ y ^ k * (Real.exp (-(c / 2) * y) * Real.exp (-(c / 2) * y)) := by
          rw [← hexp_split]; exact mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
      _ = (y ^ k * Real.exp (-(c / 2) * y)) * Real.exp (-(c / 2) * y) := by ring
      _ ≤ ((k.factorial : ℝ) * (2 / c) ^ k) * Real.exp (-(c / 2) * y) :=
          mul_le_mul_of_nonneg_right hyk_exp (Real.exp_nonneg _)

/-- Upper incomplete Mellin transform `I(s) = ∫_{y ∈ Ioi 1} heckeThetaReal mc N y * y^(s - 1) dy`. -/
private noncomputable def heckeMellinUpper {β : ℕ} (mc : QuadRing.MultCharData β) (N : ℕ) (s : ℂ) : ℂ :=
  ∫ y in Ioi (1 : ℝ), heckeThetaReal mc N y * (y : ℂ) ^ (s - 1)

/-- `heckeMellinUpper mc N` is an entire function of `s : ℂ`. -/
private lemma heckeMellinUpper_differentiable {β : ℕ} (mc : QuadRing.MultCharData β) {N : ℕ} (hN : 0 < N) :
    Differentiable ℂ (heckeMellinUpper mc N) := by
  let hβ := mc.hβ
  have hDpos : (0 : ℝ) < discBeta β := Nat.cast_pos.mpr (discBeta_pos hβ)
  let c₀ : ℝ := 2 * π / Real.sqrt ((discBeta β : ℝ) * (N : ℝ))
  have hc0 : 0 < c₀ := div_pos (by positivity) (Real.sqrt_pos.mpr (mul_pos hDpos (Nat.cast_pos.mpr hN)))
  obtain ⟨K, hK, hdecay⟩ := heckeThetaReal_exp_decay mc hN
  have hcont := heckeThetaReal_continuousOn mc hN
  intro s₀
  let bound : ℝ → ℝ := fun y => K * (y ^ (s₀.re + 1) * Real.exp (-(c₀ / 2) * y))
  have hbound_int : IntegrableOn bound (Ioi (1 : ℝ)) :=
    (integrableOn_rpow_mul_exp_Ioi (by linarith : 0 < c₀ / 2) (s₀.re + 1)).const_mul K
  have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (fun y : ℝ => heckeThetaReal mc N y * (y : ℂ) ^ (s - 1))
      (volume.restrict (Ioi (1 : ℝ))) := by
    refine Filter.Eventually.of_forall fun s => ?_
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (hcont.mono (Ioi_subset_Ioi zero_le_one)).mul ?_
    intro y hy
    have hy0 : (0 : ℝ) < y := by linarith [show (1 : ℝ) < y from hy]
    exact (Complex.continuousAt_ofReal_cpow_const y (s - 1) (Or.inr hy0.ne')).continuousWithinAt
  have hF_int : IntegrableOn (fun y : ℝ => heckeThetaReal mc N y * (y : ℂ) ^ (s₀ - 1)) (Ioi (1 : ℝ)) := by
    refine hbound_int.mono' (hF_meas.self_of_nhds) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy1 : (1 : ℝ) ≤ y := le_of_lt hy
    have hy0 : 0 < y := by linarith
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
    simp only [Complex.sub_re, Complex.one_re, bound]
    calc ‖heckeThetaReal mc N y‖ * y ^ (s₀.re - 1)
        ≤ (K * Real.exp (-(c₀ / 2) * y)) * y ^ (s₀.re + 1) :=
          mul_le_mul (hdecay y hy1) (Real.rpow_le_rpow_of_exponent_le hy1 (by linarith))
            (Real.rpow_nonneg hy0.le _) (by positivity)
      _ = K * (y ^ (s₀.re + 1) * Real.exp (-(c₀ / 2) * y)) := by ring
  have hF'_meas : AEStronglyMeasurable
      (fun y : ℝ => heckeThetaReal mc N y * ((y : ℂ) ^ (s₀ - 1) * Complex.log (y : ℂ)))
      (volume.restrict (Ioi (1 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (hcont.mono (Ioi_subset_Ioi zero_le_one)).mul ?_
    refine ContinuousOn.mul (fun y hy => ?_) ?_
    · have hy0 : (0 : ℝ) < y := by linarith [show (1 : ℝ) < y from hy]
      exact (Complex.continuousAt_ofReal_cpow_const y (s₀ - 1) (Or.inr hy0.ne')).continuousWithinAt
    · have hlog_cont : ContinuousOn (fun y : ℝ => ((Real.log y : ℝ) : ℂ)) (Ioi (1 : ℝ)) :=
        Complex.continuous_ofReal.comp_continuousOn
          (Real.continuousOn_log.mono fun y hy => (by linarith [show (1 : ℝ) < y from hy] : y ≠ 0))
      exact hlog_cont.congr fun y hy =>
        (Complex.ofReal_log (by linarith [show (1 : ℝ) < y from hy] : (0 : ℝ) ≤ y)).symm
  have h_diff : ∀ᵐ y ∂(volume.restrict (Ioi (1 : ℝ))), ∀ s ∈ Metric.ball s₀ 1,
      HasDerivAt (fun z : ℂ => heckeThetaReal mc N y * (y : ℂ) ^ (z - 1))
        (heckeThetaReal mc N y * ((y : ℂ) ^ (s - 1) * Complex.log (y : ℂ))) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy s _
    have hy0 : (0 : ℝ) < y := by linarith [show (1 : ℝ) < y from hy]
    have h1 : HasDerivAt (fun z : ℂ => (y : ℂ) ^ (z - 1)) ((y : ℂ) ^ (s - 1) * Complex.log (y : ℂ)) s := by
      have hd := (hasDerivAt_id s).sub_const (1 : ℂ)
      simpa [mul_one] using hd.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hy0.ne'))
    exact h1.const_mul (heckeThetaReal mc N y)
  have h_bound : ∀ᵐ y ∂(volume.restrict (Ioi (1 : ℝ))), ∀ s ∈ Metric.ball s₀ 1,
      ‖heckeThetaReal mc N y * ((y : ℂ) ^ (s - 1) * Complex.log (y : ℂ))‖ ≤ bound y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy s hs
    have hy1 : (1 : ℝ) ≤ y := le_of_lt hy
    have hy0 : 0 < y := by linarith
    have hsre : s.re ≤ s₀.re + 1 := by
      have h1 : |s.re - s₀.re| ≤ ‖s - s₀‖ := Complex.abs_re_le_norm (s - s₀)
      have h2 : ‖s - s₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hs
      linarith [(abs_le.mp (h1.trans h2.le)).2]
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0,
      ← Complex.ofReal_log hy0.le, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hy1)]
    simp only [Complex.sub_re, Complex.one_re, bound]
    have hlog_le : Real.log y ≤ y := by linarith [Real.log_le_sub_one_of_pos hy0]
    have hrpow : y ^ (s.re - 1) * Real.log y ≤ y ^ (s₀.re + 1) := by
      calc y ^ (s.re - 1) * Real.log y
          ≤ y ^ s₀.re * y := mul_le_mul (Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)) hlog_le
            (Real.log_nonneg hy1) (Real.rpow_nonneg hy0.le _)
        _ = y ^ (s₀.re + 1) := by rw [Real.rpow_add hy0, Real.rpow_one]
    calc ‖heckeThetaReal mc N y‖ * (y ^ (s.re - 1) * Real.log y)
        ≤ (K * Real.exp (-(c₀ / 2) * y)) * y ^ (s₀.re + 1) :=
          mul_le_mul (hdecay y hy1) hrpow (mul_nonneg (Real.rpow_nonneg hy0.le _) (Real.log_nonneg hy1))
            (by positivity)
      _ = K * (y ^ (s₀.re + 1) * Real.exp (-(c₀ / 2) * y)) := by ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ zero_lt_one)
    hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2.differentiableAt

/-- Term-by-term Mellin identity on `Re s ≥ 3`:
`(A : ℂ)^(-s) * (I s + ε * I (2 - s)) = Gamma s * LSeries mc.coeff s` where `A = √(D_β N) / (2π)`. -/
private lemma heckeMellin_eq_gamma_mul_LSeries {β : ℕ} (mc : QuadRing.MultCharData β) (pc : PrimCondData mc)
    (hconj : ∀ z : QuadRing β, mc.ψ z.conj = star (mc.ψ z))
    (hnorm1 : ∀ z : QuadRing β, Nat.Coprime z.norm mc.M → ‖mc.ψ z‖ = 1) :
    let N := pc.f₀.norm
    let A : ℝ := Real.sqrt ((discBeta β : ℝ) * (N : ℝ)) / (2 * π)
    let ε : ℂ := -(QuadRing.toComplex (hβ := mc.hβ) pc.f₀ * quadGaussSum mc N pc.f₀) / ((N : ℂ) ^ 2)
    ∀ s : ℂ, 3 ≤ s.re →
      (A : ℂ) ^ (-s) * (heckeMellinUpper mc N s + ε * heckeMellinUpper mc N (2 - s)) =
        Gamma s * LSeries mc.coeff s := by
  intro N A ε s hs3
  let hβ := mc.hβ
  have hN_pos : 0 < N := (QuadRing.norm_pos_iff (hβ := hβ) pc.f₀).mpr pc.hf₀_ne
  have hDpos : (0 : ℝ) < discBeta β := Nat.cast_pos.mpr (discBeta_pos hβ)
  have hA_pos : 0 < A := div_pos (Real.sqrt_pos.mpr (mul_pos hDpos (Nat.cast_pos.mpr hN_pos))) (by positivity)
  let c₀ : ℝ := 2 * π / Real.sqrt ((discBeta β : ℝ) * (N : ℝ))
  have hc0 : 0 < c₀ := div_pos (by positivity) (Real.sqrt_pos.mpr (mul_pos hDpos (Nat.cast_pos.mpr hN_pos)))
  have hAc0 : A * c₀ = 1 := by
    dsimp only [A, c₀]
    have hsqne : Real.sqrt ((discBeta β : ℝ) * (N : ℝ)) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos hDpos (Nat.cast_pos.mpr hN_pos))).ne'
    field_simp [hsqne, Real.pi_ne_zero]
  obtain ⟨hfe, hε_sq, _⟩ := heckeThetaReal_func_eq mc pc hconj hnorm1
  have hs_pos : 0 < s.re := by linarith
  -- Step 1: Change of variables `y ↦ 1/y` on `(0, 1)` gives `∫_{Ioo 0 1} Θ(y) y^(s-1) = ε * I(2 - s)`
  have hlow : (∫ y in Ioo (0 : ℝ) 1, heckeThetaReal mc N y * (y : ℂ) ^ (s - 1)) =
      ε * heckeMellinUpper mc N (2 - s) := by
    rw [heckeMellinUpper, ← integral_const_mul]
    -- Use `MeasureTheory.integral_comp_inv_Ioo` or `integral_image_eq_integral_abs_deriv_smul` for `y ↦ y⁻¹` on `Ioi 1`!
    have hmaps : MapsTo (fun u : ℝ => u⁻¹) (Ioi (1 : ℝ)) (Ioo (0 : ℝ) 1) := fun u hu =>
      ⟨inv_pos.mpr (by linarith [show (1 : ℝ) < u from hu]), inv_lt_one_of_one_lt₀ hu⟩
    have himg : (fun u : ℝ => u⁻¹) '' Ioi (1 : ℝ) = Ioo (0 : ℝ) 1 := by
      ext y; simp only [mem_image, mem_Ioi, mem_Ioo]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ hu⟩
      · rintro ⟨hy0, hy1⟩; exact ⟨y⁻¹, one_lt_inv₀ hy0 |>.mpr hy1, inv_inv y⟩
    rw [← himg]
    have hinj : InjOn (fun u : ℝ => u⁻¹) (Ioi (1 : ℝ)) := fun u _ v _ h => inv_injective h
    have hderiv : ∀ u ∈ Ioi (1 : ℝ), HasDerivWithinAt (fun x : ℝ => x⁻¹) (-(u ^ 2)⁻¹) (Ioi (1 : ℝ)) u :=
      fun u hu => (hasDerivAt_inv (by linarith [show (1 : ℝ) < u from hu] : u ≠ 0)).hasDerivWithinAt
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu0 : 0 < u := by linarith [show (1 : ℝ) < u from hu]
    have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
    rw [abs_neg, abs_of_pos (inv_pos.mpr (pow_pos hu0 2)), Complex.real_smul]
    have hfe_u := hfe u⁻¹ (inv_pos.mpr hu0)
    rw [one_div, inv_inv] at hfe_u
    rw [hfe_u]
    have hpow1 : ((u⁻¹ : ℝ) : ℂ) ^ (s - 1) = (u : ℂ) ^ (1 - s) := by
      have huinv0 : (0 : ℝ) < u⁻¹ := inv_pos.mpr hu0
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr huinv0.ne'),
        Complex.cpow_def_of_ne_zero huC, ← Complex.ofReal_log huinv0.le, Real.log_inv,
        Complex.ofReal_neg, Complex.ofReal_log hu0.le]
      congr 1; ring
    have hpow2 : (((u ^ 2)⁻¹ : ℝ) : ℂ) * (ε / ((u⁻¹ : ℝ) : ℂ) ^ 2 * heckeThetaReal mc N u * (u : ℂ) ^ (1 - s)) =
        ε * (heckeThetaReal mc N u * (u : ℂ) ^ ((2 - s) - 1)) := by
      have hexp : (2 - s) - 1 = 1 - s := by ring
      rw [hexp]; push_cast; field_simp [huC]
    rw [hpow1, hpow2]
  -- Step 2: Combine `(0, 1)` and `(1, ∞)` into `Ioi 0`
  have hint_upper : IntegrableOn (fun y : ℝ => heckeThetaReal mc N y * (y : ℂ) ^ (s - 1)) (Ioi (1 : ℝ)) := by
    obtain ⟨K, _, hdecay⟩ := heckeThetaReal_exp_decay mc hN_pos
    refine ((integrableOn_rpow_mul_exp_Ioi (by linarith : 0 < c₀ / 2) (s.re - 1)).const_mul K).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine ((heckeThetaReal_continuousOn mc hN_pos).mono (Ioi_subset_Ioi zero_le_one)).mul fun y hy => ?_
      exact (Complex.continuousAt_ofReal_cpow_const y (s - 1)
        (Or.inr (by linarith [show (1 : ℝ) < y from hy] : y ≠ 0))).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy0 : 0 < y := by linarith [show (1 : ℝ) < y from hy]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
      simp only [Complex.sub_re, Complex.one_re]
      calc ‖heckeThetaReal mc N y‖ * y ^ (s.re - 1)
          ≤ (K * Real.exp (-(c₀ / 2) * y)) * y ^ (s.re - 1) :=
            mul_le_mul_of_nonneg_right (hdecay y (le_of_lt hy)) (Real.rpow_nonneg hy0.le _)
        _ = K * (y ^ (s.re - 1) * Real.exp (-(c₀ / 2) * y)) := by ring
  have hint_lower : IntegrableOn (fun y : ℝ => heckeThetaReal mc N y * (y : ℂ) ^ (s - 1)) (Ioo (0 : ℝ) 1) := by
    -- Pull back via `y ↦ y⁻¹` to `Ioi 1` where `‖Θ(1/u) * u^(1-s) * u^(-2)‖ = ‖Θ(u)‖ * u^(1 - s.re)` is integrable!
    obtain ⟨K, _, hdecay⟩ := heckeThetaReal_exp_decay mc hN_pos
    have hint_u : IntegrableOn (fun u : ℝ => ε * (heckeThetaReal mc N u * (u : ℂ) ^ ((2 - s) - 1))) (Ioi (1 : ℝ)) := by
      refine ((integrableOn_rpow_mul_exp_Ioi (by linarith : 0 < c₀ / 2) (1 - s.re)).const_mul (‖ε‖ * K)).mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        refine continuousOn_const.mul (((heckeThetaReal_continuousOn mc hN_pos).mono (Ioi_subset_Ioi zero_le_one)).mul fun u hu => ?_)
        exact (Complex.continuousAt_ofReal_cpow_const u ((2 - s) - 1)
          (Or.inr (by linarith [show (1 : ℝ) < u from hu] : u ≠ 0))).continuousWithinAt
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu0 : 0 < u := by linarith [show (1 : ℝ) < u from hu]
        rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0]
        have hre : ((2 - s) - 1).re = 1 - s.re := by simp; ring
        rw [hre]
        calc ‖ε‖ * (‖heckeThetaReal mc N u‖ * u ^ (1 - s.re))
            ≤ ‖ε‖ * ((K * Real.exp (-(c₀ / 2) * u)) * u ^ (1 - s.re)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hdecay u (le_of_lt hu))
                (Real.rpow_nonneg hu0.le _)) (norm_nonneg _)
          _ = ‖ε‖ * K * (u ^ (1 - s.re) * Real.exp (-(c₀ / 2) * u)) := by ring
    have himg : (fun u : ℝ => u⁻¹) '' Ioi (1 : ℝ) = Ioo (0 : ℝ) 1 := by
      ext y; simp only [mem_image, mem_Ioi, mem_Ioo]
      exact ⟨fun ⟨u, hu, h⟩ => h ▸ ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ hu⟩,
             fun ⟨hy0, hy1⟩ => ⟨y⁻¹, (one_lt_inv₀ hy0).mpr hy1, inv_inv y⟩⟩
    rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun u hu => (hasDerivAt_inv (by linarith [show (1 : ℝ) < u from hu] : u ≠ 0)).hasDerivWithinAt)
      (fun u _ v _ h => inv_injective h)]
    refine hint_u.congr_fun (fun u hu => ?_) measurableSet_Ioi
    have hu0 : 0 < u := by linarith [show (1 : ℝ) < u from hu]
    have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
    rw [abs_neg, abs_of_pos (inv_pos.mpr (pow_pos hu0 2)), Complex.real_smul]
    have hfe_u := hfe u⁻¹ (inv_pos.mpr hu0)
    rw [one_div, inv_inv] at hfe_u
    rw [hfe_u]
    have hpow1 : ((u⁻¹ : ℝ) : ℂ) ^ (s - 1) = (u : ℂ) ^ (1 - s) := by
      have huinv0 : (0 : ℝ) < u⁻¹ := inv_pos.mpr hu0
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr huinv0.ne'),
        Complex.cpow_def_of_ne_zero huC, ← Complex.ofReal_log huinv0.le, Real.log_inv,
        Complex.ofReal_neg, Complex.ofReal_log hu0.le]
      congr 1; ring
    rw [hpow1]
    have hexp : (2 - s) - 1 = 1 - s := by ring
    dsimp only [ε, N]
    rw [hexp]; push_cast; field_simp [huC]
  have hcombine : heckeMellinUpper mc N s + ε * heckeMellinUpper mc N (2 - s) =
      ∫ y in Ioi (0 : ℝ), heckeThetaReal mc N y * (y : ℂ) ^ (s - 1) := by
    rw [← hlow, heckeMellinUpper, add_comm]
    let U : Set ℝ := Set.Ioo (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ)
    have hsub : U = Set.Ioi (0 : ℝ) \ {(1 : ℝ)} := by
      ext x; simp only [U, Set.mem_union, Set.mem_Ioo, Set.mem_Ioi, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro (⟨h0, h1⟩ | h1)
        · exact ⟨h0, h1.ne⟩
        · exact ⟨by linarith, h1.ne'⟩
      · rintro ⟨h0, hne⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨h0, hlt⟩
        · exact Or.inr hgt
    have hunion : U =ᵐ[volume] Set.Ioi (0 : ℝ) := by
      rw [hsub]
      exact sdiff_ae_eq_self.mpr (measure_mono_null (Set.inter_subset_right) (measure_singleton 1))
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) :=
      Set.disjoint_left.mpr fun x hx1 hx2 => not_lt.mpr (le_of_lt hx1.2) hx2
    rw [← setIntegral_union hdisj measurableSet_Ioi hint_lower hint_upper]
    exact setIntegral_congr_set hunion
  rw [hcombine]
  -- Step 3: Change variables `y = A * t` on `Ioi 0`: `(A : ℂ)^(-s) * ∫_0^∞ Θ(y) y^(s-1) = ∫_0^∞ Θ(A t) t^(s-1)`
  have hscale : (A : ℂ) ^ (-s) * (∫ y in Ioi (0 : ℝ), heckeThetaReal mc N y * (y : ℂ) ^ (s - 1)) =
      ∫ t in Ioi (0 : ℝ), heckeThetaReal mc N (A * t) * (t : ℂ) ^ (s - 1) := by
    rw [← integral_const_mul]
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi (fun y : ℝ =>
      (A : ℂ) ^ (-s) * (heckeThetaReal mc N y * (y : ℂ) ^ (s - 1))) (0 : ℝ) hA_pos
    rw [mul_zero] at hcomp
    -- `hcomp : ∫ t in Ioi 0, f (A * t) = A⁻¹ • ∫ y in Ioi 0, f y`, so `∫ y in Ioi 0, f y = A • ∫ t in Ioi 0, f (A * t)`
    have hsmul : (∫ y in Ioi (0 : ℝ), (A : ℂ) ^ (-s) * (heckeThetaReal mc N y * (y : ℂ) ^ (s - 1))) =
        (A : ℂ) * ∫ t in Ioi (0 : ℝ), (A : ℂ) ^ (-s) * (heckeThetaReal mc N (A * t) * ((A * t : ℝ) : ℂ) ^ (s - 1)) := by
      have h1 := congrArg (fun z : ℂ => (A : ℂ) * z) hcomp
      rw [Complex.real_smul, ← mul_assoc] at h1
      have hAA : (A : ℂ) * ((A⁻¹ : ℝ) : ℂ) = 1 := by
        rw [Complex.ofReal_inv, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hA_pos.ne')]
      rw [hAA, one_mul] at h1
      exact h1.symm
    rw [hsmul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := ht
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hA_pos.le ht0.le]
    have hApow : (A : ℂ) * ((A : ℂ) ^ (-s) * (A : ℂ) ^ (s - 1)) = 1 := by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hA_pos.ne'),
        show -s + (s - 1) = (-1 : ℂ) by ring, Complex.cpow_neg_one,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hA_pos.ne')]
    calc (A : ℂ) * ((A : ℂ) ^ (-s) * (heckeThetaReal mc N (A * t) * ((A : ℂ) ^ (s - 1) * (t : ℂ) ^ (s - 1))))
        = ((A : ℂ) * ((A : ℂ) ^ (-s) * (A : ℂ) ^ (s - 1))) * (heckeThetaReal mc N (A * t) * (t : ℂ) ^ (s - 1)) := by ring
      _ = heckeThetaReal mc N (A * t) * (t : ℂ) ^ (s - 1) := by rw [hApow, one_mul]
  rw [hscale]
  -- Step 4: Expand `heckeThetaReal mc N (A * t) = ∑' n, mc.coeff n * exp(-n * t)` and integrate term-by-term!
  have hexpand : ∀ t ∈ Ioi (0 : ℝ),
      heckeThetaReal mc N (A * t) * (t : ℂ) ^ (s - 1) =
        ∑' n : ℕ, mc.coeff n * Complex.exp (-((n : ℝ) : ℂ) * (t : ℂ)) * (t : ℂ) ^ (s - 1) := by
    intro t ht
    rw [heckeThetaReal_eq_tsum_coeff mc hN_pos (mul_pos hA_pos ht), ← tsum_mul_right]
    refine tsum_congr fun n => ?_
    have hcAt : c₀ * (A * t) = t := by rw [← mul_assoc, mul_comm c₀ A, hAc0, one_mul]
    rw [hcAt]; congr 1; congr 1; congr 1; push_cast; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hexpand]
  -- Compute each term's integral and its norm integral!
  obtain ⟨C, hC, hcoeff⟩ := multCharData_coeff_linear_bound mc
  have hterm_int : ∀ n : ℕ,
      IntegrableOn (fun t : ℝ => mc.coeff n * Complex.exp (-((n : ℝ) : ℂ) * (t : ℂ)) * (t : ℂ) ^ (s - 1))
        (Ioi (0 : ℝ)) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [QuadRing.MultCharData.coeff, thetaCoeff_zero]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hgam : IntegrableOn (fun u : ℝ => Complex.exp (-(u : ℂ)) * (u : ℂ) ^ (s - 1)) (Ioi (0 : ℝ)) := by
        simpa [Complex.ofReal_exp, Complex.ofReal_neg] using Complex.GammaIntegral_convergent hs_pos
      have hcomp : IntegrableOn (fun t : ℝ =>
          Complex.exp (-(((n : ℝ) * t : ℝ) : ℂ)) * (((n : ℝ) * t : ℝ) : ℂ) ^ (s - 1)) (Ioi (0 : ℝ)) := by
        have hind := ((integrable_indicator_iff measurableSet_Ioi).mpr hgam).comp_mul_left' hn_pos.ne'
        rw [← integrable_indicator_iff measurableSet_Ioi]
        refine hind.congr (Filter.Eventually.of_forall fun t => ?_)
        by_cases ht : (0 : ℝ) < t
        · have hnt : (0 : ℝ) < (n : ℝ) * t := mul_pos hn_pos ht
          simp only [Set.indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht),
            Set.indicator_of_mem (show (n : ℝ) * t ∈ Ioi (0 : ℝ) from hnt)]
        · have hnt : ¬ ((0 : ℝ) < (n : ℝ) * t) := fun h => ht (pos_of_mul_pos_right h hn_pos.le)
          simp only [Set.indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht),
            Set.indicator_of_notMem (show (n : ℝ) * t ∉ Ioi (0 : ℝ) from hnt)]
      refine IntegrableOn.congr_fun (hcomp.const_mul (mc.coeff n * (n : ℂ) ^ (1 - s))) (fun t ht => ?_) measurableSet_Ioi
      have ht0 : 0 < t := ht
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hn_pos.le ht0.le]
      have hpow : (n : ℂ) ^ (1 - s) * (n : ℂ) ^ (s - 1) = 1 := by
        rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn0), show 1 - s + (s - 1) = 0 by ring,
          Complex.cpow_zero]
      have hexp : -(((n : ℝ) : ℂ) * (t : ℂ)) = -((n : ℝ) : ℂ) * (t : ℂ) := by ring
      rw [hexp]
      calc (mc.coeff n * (n : ℂ) ^ (1 - s)) *
              (Complex.exp (-((n : ℝ) : ℂ) * (t : ℂ)) * (((n : ℝ) : ℂ) ^ (s - 1) * (t : ℂ) ^ (s - 1)))
          = mc.coeff n * ((n : ℂ) ^ (1 - s) * (n : ℂ) ^ (s - 1)) *
              (Complex.exp (-((n : ℝ) : ℂ) * (t : ℂ)) * (t : ℂ) ^ (s - 1)) := by push_cast; ring
        _ = mc.coeff n * Complex.exp (-((n : ℝ) : ℂ) * (t : ℂ)) * (t : ℂ) ^ (s - 1) := by rw [hpow, mul_one]; ring
  have hterm_norm_int : ∀ n : ℕ,
      (∫ t in Ioi (0 : ℝ), ‖mc.coeff n * Complex.exp (-((n : ℝ) : ℂ) * (t : ℂ)) * (t : ℂ) ^ (s - 1)‖) ≤
        C * Real.Gamma s.re * (if n = 0 then 0 else ((n : ℝ) ^ (2 : ℕ))⁻¹) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [QuadRing.MultCharData.coeff, thetaCoeff_zero]
    · rw [if_neg hn0]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
      have hrewrite : ∀ t ∈ Ioi (0 : ℝ),
          ‖mc.coeff n * Complex.exp (-((n : ℝ) : ℂ) * (t : ℂ)) * (t : ℂ) ^ (s - 1)‖ =
            (‖mc.coeff n‖ * (n : ℝ) ^ (1 - s.re)) *
              (Real.exp (-((n : ℝ) * t)) * ((n : ℝ) * t) ^ (s.re - 1)) := by
        intro t ht
        have ht0 : 0 < t := ht
        rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
        have hre : (-((n : ℝ) : ℂ) * (t : ℂ)).re = -((n : ℝ) * t) := by
          rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
        rw [hre, Complex.sub_re, Complex.one_re, Real.mul_rpow hn_pos.le ht0.le]
        have hnp : (n : ℝ) ^ (1 - s.re) * (n : ℝ) ^ (s.re - 1) = 1 := by
          rw [← Real.rpow_add hn_pos, show 1 - s.re + (s.re - 1) = 0 by ring, Real.rpow_zero]
        calc ‖mc.coeff n‖ * Real.exp (-((n : ℝ) * t)) * t ^ (s.re - 1)
            = ‖mc.coeff n‖ * ((n : ℝ) ^ (1 - s.re) * (n : ℝ) ^ (s.re - 1)) *
                (Real.exp (-((n : ℝ) * t)) * t ^ (s.re - 1)) := by rw [hnp, mul_one]; ring
          _ = ‖mc.coeff n‖ * (n : ℝ) ^ (1 - s.re) *
                (Real.exp (-((n : ℝ) * t)) * ((n : ℝ) ^ (s.re - 1) * t ^ (s.re - 1))) := by ring
      rw [setIntegral_congr_fun measurableSet_Ioi hrewrite, integral_const_mul]
      have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
        (fun u : ℝ => Real.exp (-u) * u ^ (s.re - 1)) (0 : ℝ) hn_pos
      rw [mul_zero, smul_eq_mul] at hcomp
      rw [hcomp, ← Real.Gamma_eq_integral hs_pos]
      have hpow_le : (n : ℝ) * (n : ℝ) ^ (1 - s.re) * (n : ℝ)⁻¹ ≤ ((n : ℝ) ^ (2 : ℕ))⁻¹ := by
        have h1 : (n : ℝ) * (n : ℝ) ^ (1 - s.re) * (n : ℝ)⁻¹ = (n : ℝ) ^ (1 - s.re) := by
          field_simp [hn_pos.ne']
        rw [h1, ← Real.rpow_natCast, ← Real.rpow_neg hn_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; linarith)
      have hG_nn : 0 ≤ Real.Gamma s.re := (Real.Gamma_pos_of_pos hs_pos).le
      calc ‖mc.coeff n‖ * (n : ℝ) ^ (1 - s.re) * ((n : ℝ)⁻¹ * Real.Gamma s.re)
          ≤ (C * (n : ℝ)) * (n : ℝ) ^ (1 - s.re) * ((n : ℝ)⁻¹ * Real.Gamma s.re) := by
            gcongr; exact hcoeff n
        _ = C * Real.Gamma s.re * ((n : ℝ) * (n : ℝ) ^ (1 - s.re) * (n : ℝ)⁻¹) := by ring
        _ ≤ C * Real.Gamma s.re * ((n : ℝ) ^ (2 : ℕ))⁻¹ := by gcongr
  have htsum_norm_ne_top :
      (∑' n : ℕ, ∫⁻ t in Ioi (0 : ℝ), ‖mc.coeff n * Complex.exp (-((n : ℝ) : ℂ) * (t : ℂ)) * (t : ℂ) ^ (s - 1)‖ₑ) ≠ ⊤ := by
    have hsum_real : Summable (fun n : ℕ => C * Real.Gamma s.re * (if n = 0 then 0 else ((n : ℝ) ^ (2 : ℕ))⁻¹)) := by
      have hG : 0 ≤ Real.Gamma s.re := (Real.Gamma_pos_of_pos hs_pos).le
      have h2 : Summable (fun n : ℕ => ((n : ℝ) ^ (2 : ℕ))⁻¹) := by simp
      refine (h2.mul_left (C * Real.Gamma s.re)).of_nonneg_of_le (fun n => by
        split_ifs
        · simp
        · positivity) (fun n => ?_)
      split_ifs
      · simp; positivity
      · exact le_rfl
    have hsum_int : Summable (fun n : ℕ => ∫ t in Ioi (0 : ℝ),
        ‖mc.coeff n * Complex.exp (-((n : ℝ) : ℂ) * (t : ℂ)) * (t : ℂ) ^ (s - 1)‖) :=
      Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) hterm_norm_int hsum_real
    have hlt : (∑' n : ℕ, ∫⁻ t in Ioi (0 : ℝ), ‖mc.coeff n * Complex.exp (-((n : ℝ) : ℂ) * (t : ℂ)) * (t : ℂ) ^ (s - 1)‖ₑ) < ⊤ := by
      have heq : ∀ n : ℕ,
          (∫⁻ t in Ioi (0 : ℝ), ‖mc.coeff n * Complex.exp (-((n : ℝ) : ℂ) * (t : ℂ)) * (t : ℂ) ^ (s - 1)‖ₑ) =
            ENNReal.ofReal (∫ t in Ioi (0 : ℝ),
              ‖mc.coeff n * Complex.exp (-((n : ℝ) : ℂ) * (t : ℂ)) * (t : ℂ) ^ (s - 1)‖) := fun n => by
        rw [ofReal_integral_norm_eq_lintegral_enorm (hterm_int n)]
      simp_rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg fun _ => norm_nonneg _) hsum_int]
      exact ENNReal.ofReal_lt_top
    exact hlt.ne
  rw [MeasureTheory.integral_tsum (fun n => (hterm_int n).aestronglyMeasurable) htsum_norm_ne_top]
  -- Evaluate each term integral: `mc.coeff n * (n : ℂ)^(-s) * Gamma s`
  have hterm_eval : ∀ n : ℕ,
      (∫ t in Ioi (0 : ℝ), mc.coeff n * Complex.exp (-((n : ℝ) : ℂ) * (t : ℂ)) * (t : ℂ) ^ (s - 1)) =
        Gamma s * LSeries.term mc.coeff s n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [QuadRing.MultCharData.coeff, thetaCoeff_zero, LSeries.term]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hrew : ∀ t ∈ Ioi (0 : ℝ),
          mc.coeff n * Complex.exp (-((n : ℝ) : ℂ) * (t : ℂ)) * (t : ℂ) ^ (s - 1) =
            (mc.coeff n * (n : ℂ) ^ (1 - s)) *
              (Complex.exp (-(((n : ℝ) * t : ℝ) : ℂ)) * (((n : ℝ) * t : ℝ) : ℂ) ^ (s - 1)) := by
        intro t ht
        have ht0 : 0 < t := ht
        rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hn_pos.le ht0.le]
        have hpow : (n : ℂ) ^ (1 - s) * (n : ℂ) ^ (s - 1) = 1 := by
          rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn0), show 1 - s + (s - 1) = 0 by ring,
            Complex.cpow_zero]
        have hexp : -(((n : ℝ) : ℂ) * (t : ℂ)) = -((n : ℝ) : ℂ) * (t : ℂ) := by ring
        rw [hexp]
        calc mc.coeff n * Complex.exp (-((n : ℝ) : ℂ) * (t : ℂ)) * (t : ℂ) ^ (s - 1)
            = mc.coeff n * ((n : ℂ) ^ (1 - s) * (n : ℂ) ^ (s - 1)) *
                (Complex.exp (-((n : ℝ) : ℂ) * (t : ℂ)) * (t : ℂ) ^ (s - 1)) := by rw [hpow, mul_one]; ring
          _ = (mc.coeff n * (n : ℂ) ^ (1 - s)) *
                (Complex.exp (-((n : ℝ) : ℂ) * (t : ℂ)) * (((n : ℝ) : ℂ) ^ (s - 1) * (t : ℂ) ^ (s - 1))) := by
              push_cast; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hrew, integral_const_mul]
      have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
        (fun u : ℝ => Complex.exp (-(u : ℂ)) * (u : ℂ) ^ (s - 1)) (0 : ℝ) hn_pos
      rw [mul_zero, Complex.real_smul] at hcomp
      have hGint : (∫ u in Ioi (0 : ℝ), Complex.exp (-(u : ℂ)) * (u : ℂ) ^ (s - 1)) = Gamma s := by
        rw [Complex.Gamma_eq_integral hs_pos]
        refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
        rw [← Complex.ofReal_neg, Complex.ofReal_exp]
      rw [hcomp, hGint]
      rw [LSeries.term_of_ne_zero hn0]
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      have hpow : (n : ℂ) ^ (1 - s) * (((n : ℝ)⁻¹ : ℝ) : ℂ) = ((n : ℂ) ^ s)⁻¹ := by
        rw [Complex.ofReal_inv, Complex.ofReal_natCast, ← Complex.cpow_neg_one,
          ← Complex.cpow_add _ _ hnC, show (1 - s) + (-1 : ℂ) = -s by ring, Complex.cpow_neg]
      calc (mc.coeff n * (n : ℂ) ^ (1 - s)) * ((((n : ℝ)⁻¹ : ℝ) : ℂ) * Gamma s)
          = Gamma s * (mc.coeff n * ((n : ℂ) ^ (1 - s) * (((n : ℝ)⁻¹ : ℝ) : ℂ))) := by ring
        _ = Gamma s * (mc.coeff n / (n : ℂ) ^ s) := by rw [hpow, div_eq_mul_inv]
  simp_rw [hterm_eval]
  rw [tsum_mul_left, LSeries]

/-- **Main Theorem of Part 6B:** Given `mc : QuadRing.MultCharData β` with `pc : PrimCondData mc`,
`hconj`, `hnorm1`, and an elliptic curve `E : WeierstrassCurve.Affine ℚ` whose `LFunction` agrees with `mc.coeff`
for all `n ≥ 1`, produces `(A, ε, F)` satisfying ALL 6 clauses of `R2...H1`! -/
private theorem exists_funcEq_of_multChar {β : ℕ} (mc : QuadRing.MultCharData β) (pc : PrimCondData mc)
    (hconj : ∀ z : QuadRing β, mc.ψ z.conj = star (mc.ψ z))
    (hnorm1 : ∀ z : QuadRing β, Nat.Coprime z.norm mc.M → ‖mc.ψ z‖ = 1)
    (E : WeierstrassCurve.Affine ℚ)
    (hL_eq : ∀ n : ℕ, 1 ≤ n → mc.coeff n = (E.LFunction n : ℂ)) :
    ∃ (A : ℝ) (ε : ℂ) (F : ℂ → ℂ), 0 < A ∧ ‖ε‖ = 1 ∧ Differentiable ℂ F ∧
      (∀ s : ℂ, 3 ≤ s.re → F s = Gamma s * E.LSeries s) ∧
      (∀ s : ℂ, F s = ε * (A : ℂ) ^ (2 - 2 * s) * F (2 - s)) ∧
      ∃ M ≥ 0, ∃ D : ℝ, ∀ s : ℂ, s.re ∈ Icc (-1 : ℝ) 3 →
        ‖F s‖ ≤ M * Real.exp (D * |s.im|) := by
  let hβ := mc.hβ
  let N := pc.f₀.norm
  have hN_pos : 0 < N := (QuadRing.norm_pos_iff (hβ := hβ) pc.f₀).mpr pc.hf₀_ne
  have hDpos : (0 : ℝ) < discBeta β := Nat.cast_pos.mpr (discBeta_pos hβ)
  let A : ℝ := Real.sqrt ((discBeta β : ℝ) * (N : ℝ)) / (2 * π)
  have hA_pos : 0 < A := div_pos (Real.sqrt_pos.mpr (mul_pos hDpos (Nat.cast_pos.mpr hN_pos))) (by positivity)
  have hA_ne : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA_pos.ne'
  let ε : ℂ := -(QuadRing.toComplex (hβ := hβ) pc.f₀ * quadGaussSum mc N pc.f₀) / ((N : ℂ) ^ 2)
  obtain ⟨_, hε_sq, hε_norm⟩ := heckeThetaReal_func_eq mc pc hconj hnorm1
  let F : ℂ → ℂ := fun s => (A : ℂ) ^ (-s) * (heckeMellinUpper mc N s + ε * heckeMellinUpper mc N (2 - s))
  refine ⟨A, ε, F, hA_pos, hε_norm, ?_, ?_, ?_, ?_⟩
  · -- Entireness
    have hI := heckeMellinUpper_differentiable mc hN_pos
    have h1 : Differentiable ℂ (fun s : ℂ => (A : ℂ) ^ (-s)) :=
      fun s => ((hasDerivAt_id s).neg.const_cpow (Or.inl hA_ne)).differentiableAt
    have h2 : Differentiable ℂ (fun s : ℂ => heckeMellinUpper mc N (2 - s)) :=
      hI.comp (differentiable_const (2 : ℂ) |>.sub differentiable_id)
    exact h1.mul (hI.add (h2.const_mul ε))
  · -- Agreement with `Gamma s * E.LSeries s` for `3 ≤ s.re`
    intro s hs3
    have h1 := heckeMellin_eq_gamma_mul_LSeries mc pc hconj hnorm1 s hs3
    change (A : ℂ) ^ (-s) * (heckeMellinUpper mc N s + ε * heckeMellinUpper mc N (2 - s)) = Gamma s * E.LSeries s
    rw [h1]
    congr 1
    change LSeries mc.coeff s = LSeries (fun n => (E.LFunction n : ℂ)) s
    unfold LSeries
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn0, LSeries.term_of_ne_zero hn0, hL_eq n (Nat.one_le_iff_ne_zero.mpr hn0)]
  · -- Exact functional equation `F s = ε * A^(2 - 2*s) * F (2 - s)`
    intro s
    dsimp only [F]
    have h2s : 2 - (2 - s) = s := by ring
    rw [h2s]
    have hApow : (A : ℂ) ^ (2 - 2 * s) * (A : ℂ) ^ (-(2 - s)) = (A : ℂ) ^ (-s) := by
      rw [← Complex.cpow_add _ _ hA_ne]; congr 1; ring
    calc (A : ℂ) ^ (-s) * (heckeMellinUpper mc N s + ε * heckeMellinUpper mc N (2 - s))
        = (A : ℂ) ^ (-s) * (ε * heckeMellinUpper mc N (2 - s) + ε ^ 2 * heckeMellinUpper mc N s) := by
          rw [hε_sq, one_mul, add_comm]
      _ = ε * ((A : ℂ) ^ (2 - 2 * s) * (A : ℂ) ^ (-(2 - s))) *
            (heckeMellinUpper mc N (2 - s) + ε * heckeMellinUpper mc N s) := by
          rw [hApow]; ring
      _ = ε * (A : ℂ) ^ (2 - 2 * s) *
            ((A : ℂ) ^ (-(2 - s)) * (heckeMellinUpper mc N (2 - s) + ε * heckeMellinUpper mc N s)) := by ring
  · -- Vertical strip bound with `D = 0`!
    let c₀ : ℝ := 2 * π / Real.sqrt ((discBeta β : ℝ) * (N : ℝ))
    have hc0 : 0 < c₀ := div_pos (by positivity) (Real.sqrt_pos.mpr (mul_pos hDpos (Nat.cast_pos.mpr hN_pos)))
    obtain ⟨K, hK, hdecay⟩ := heckeThetaReal_exp_decay mc hN_pos
    let J : ℝ := ∫ y in Ioi (1 : ℝ), K * (y ^ (2 : ℝ) * Real.exp (-(c₀ / 2) * y))
    have hJ_int : IntegrableOn (fun y : ℝ => K * (y ^ (2 : ℝ) * Real.exp (-(c₀ / 2) * y))) (Ioi (1 : ℝ)) :=
      (integrableOn_rpow_mul_exp_Ioi (by linarith : 0 < c₀ / 2) 2).const_mul K
    have hJ_nn : 0 ≤ J := integral_nonneg fun y => by
      by_cases hy : 0 ≤ y
      · exact mul_nonneg hK.le (mul_nonneg (Real.rpow_nonneg hy _) (Real.exp_nonneg _))
      · have : y ^ (2 : ℝ) = y ^ (2 : ℕ) := Real.rpow_two y
        rw [this]; positivity
    have hI_le : ∀ z : ℂ, z.re ≤ 3 → ‖heckeMellinUpper mc N z‖ ≤ J := by
      intro z hz
      rw [heckeMellinUpper]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine setIntegral_mono_on ?_ hJ_int measurableSet_Ioi fun y hy => ?_
      · refine (hJ_int.mono' ?_ ?_).norm
        · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
          refine ((heckeThetaReal_continuousOn mc hN_pos).mono (Ioi_subset_Ioi zero_le_one)).mul fun y hy => ?_
          exact (Complex.continuousAt_ofReal_cpow_const y (z - 1)
            (Or.inr (by linarith [show (1 : ℝ) < y from hy] : y ≠ 0))).continuousWithinAt
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
          have hy1 : (1 : ℝ) ≤ y := le_of_lt hy
          have hy0 : 0 < y := by linarith
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
          simp only [Complex.sub_re, Complex.one_re]
          calc ‖heckeThetaReal mc N y‖ * y ^ (z.re - 1)
              ≤ (K * Real.exp (-(c₀ / 2) * y)) * y ^ (2 : ℝ) :=
                mul_le_mul (hdecay y hy1) (Real.rpow_le_rpow_of_exponent_le hy1 (by linarith))
                  (Real.rpow_nonneg hy0.le _) (by positivity)
            _ = K * (y ^ (2 : ℝ) * Real.exp (-(c₀ / 2) * y)) := by ring
      · have hy1 : (1 : ℝ) ≤ y := le_of_lt hy
        have hy0 : 0 < y := by linarith
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
        simp only [Complex.sub_re, Complex.one_re]
        calc ‖heckeThetaReal mc N y‖ * y ^ (z.re - 1)
            ≤ (K * Real.exp (-(c₀ / 2) * y)) * y ^ (2 : ℝ) :=
              mul_le_mul (hdecay y hy1) (Real.rpow_le_rpow_of_exponent_le hy1 (by linarith))
                (Real.rpow_nonneg hy0.le _) (by positivity)
          _ = K * (y ^ (2 : ℝ) * Real.exp (-(c₀ / 2) * y)) := by ring
    let M₀ : ℝ := max (A ^ (1 : ℝ)) (A ^ (-3 : ℝ))
    have hM0_nn : 0 ≤ M₀ := le_trans (Real.rpow_nonneg hA_pos.le _) (le_max_left _ _)
    refine ⟨M₀ * (2 * J), by positivity, 0, fun s hs => ?_⟩
    simp only [zero_mul, Real.exp_zero, mul_one]
    dsimp only [F]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hA_pos, Complex.neg_re]
    have hA_bd : A ^ (-s.re) ≤ M₀ := by
      by_cases hA1 : 1 ≤ A
      · exact (Real.rpow_le_rpow_of_exponent_le hA1 (by linarith [hs.1])).trans (le_max_left _ _)
      · have hAlt : A ≤ 1 := le_of_not_ge hA1
        exact (Real.rpow_le_rpow_of_exponent_ge hA_pos hAlt (by linarith [hs.2])).trans (le_max_right _ _)
    have hsum_bd : ‖heckeMellinUpper mc N s + ε * heckeMellinUpper mc N (2 - s)‖ ≤ 2 * J := by
      have h1 := hI_le s hs.2
      have h2 := hI_le (2 - s) (by simp only [Complex.sub_re]; norm_num; linarith [hs.1])
      calc ‖heckeMellinUpper mc N s + ε * heckeMellinUpper mc N (2 - s)‖
          ≤ ‖heckeMellinUpper mc N s‖ + ‖ε * heckeMellinUpper mc N (2 - s)‖ := norm_add_le _ _
        _ = ‖heckeMellinUpper mc N s‖ + ‖ε‖ * ‖heckeMellinUpper mc N (2 - s)‖ := by rw [norm_mul]
        _ ≤ J + 1 * J := by rw [hε_norm]; linarith
        _ = 2 * J := by ring
    exact mul_le_mul hA_bd hsum_bd (norm_nonneg _) hM0_nn

end MellinContinuation

section VerifyChars

/- ==========================================================================
   Part 6C.1: Shared CRT, Coprimality, and Finite-Field Generator Lemmas
   ========================================================================== -/

private lemma quadRing_crt {β : ℕ} (hβ : β = 0 ∨ β = 1) {a b : QuadRing β}
    (hcop : IsCoprimeQuad a b) (x y : QuadRing β) :
    ∃ u : QuadRing β, a ∣ u - x ∧ b ∣ u - y := by
  obtain ⟨s, t, hst⟩ := (isCoprimeQuad_iff_bezout hβ a b).mp hcop
  refine ⟨x + (y - x) * (s * a), ⟨(y - x) * s, by ring⟩, ⟨(x - y) * t, ?_⟩⟩
  linear_combination (y - x) * hst

private lemma isCoprimeQuad_of_prime_norm_not_dvd {β p : ℕ} (hβ : β = 0 ∨ β = 1) (hp : p.Prime)
    {ϖ f : QuadRing β} (hϖ : ϖ.norm = p) (hnd : ¬ ϖ ∣ f) : IsCoprimeQuad ϖ f := by
  intro g hgϖ hgf
  have hgn : g.norm ∣ p := by
    obtain ⟨k, hk⟩ := hgϖ
    exact ⟨k.norm, by rw [← hϖ, hk, QuadRing.norm_mul (hβ := hβ)]⟩
  rcases hp.eq_one_or_self_of_dvd g.norm hgn with h1 | hp'
  · exact h1
  · exfalso
    have hϖne : ϖ ≠ 0 := (QuadRing.norm_pos_iff (hβ := hβ) ϖ).mp (by rw [hϖ]; exact hp.pos)
    have hϖg : ϖ ∣ g := dvd_of_dvd_of_norm_eq hβ hgϖ (hp'.trans hϖ.symm) hϖne
    exact hnd (dvd_trans hϖg hgf)

private lemma isCoprimeQuad_of_inert_not_dvd {β q : ℕ} (hβ : β = 0 ∨ β = 1) (hq : q.Prime)
    (hinert : ∀ z : QuadRing β, z.norm ≠ q) {f : QuadRing β}
    (hnd : ¬ ((q : ℤ) : QuadRing β) ∣ f) : IsCoprimeQuad ((q : ℤ) : QuadRing β) f := by
  intro g hgq hgf
  have hgn : g.norm ∣ q ^ 2 := by
    obtain ⟨k, hk⟩ := hgq
    have hn : (((q : ℤ) : QuadRing β)).norm = q ^ 2 := by
      rw [QuadRing.norm_intCast (hβ := hβ)]; simp
    exact ⟨k.norm, by rw [← hn, hk, QuadRing.norm_mul (hβ := hβ)]⟩
  obtain ⟨k, hk_le, hgn_eq⟩ := (Nat.dvd_prime_pow hq).mp hgn
  interval_cases k
  · simpa using hgn_eq
  · exfalso; exact hinert g (by simpa using hgn_eq)
  · exfalso
    have hqne : ((q : ℤ) : QuadRing β) ≠ 0 := by
      intro h0
      have hr := congrArg QuadRing.re h0
      simp only [QuadRing.intCast_re, QuadRing.zero_re] at hr
      exact hq.ne_zero (Int.ofNat.inj hr)
    have hqn : (((q : ℤ) : QuadRing β)).norm = q ^ 2 := by
      rw [QuadRing.norm_intCast (hβ := hβ)]; simp
    have hqg : ((q : ℤ) : QuadRing β) ∣ g := dvd_of_dvd_of_norm_eq hβ hgq (hgn_eq.trans hqn.symm) hqne
    exact hnd (dvd_trans hqg hgf)

private lemma isCoprimeQuad_of_coprime_norm {β : ℕ} (hβ : β = 0 ∨ β = 1) {a b : QuadRing β}
    (hcop : Nat.Coprime a.norm b.norm) : IsCoprimeQuad a b := by
  intro g hga hgb
  have h1 : g.norm ∣ a.norm := by
    obtain ⟨k, rfl⟩ := hga; rw [QuadRing.norm_mul (hβ := hβ)]; exact dvd_mul_right _ _
  have h2 : g.norm ∣ b.norm := by
    obtain ⟨k, rfl⟩ := hgb; rw [QuadRing.norm_mul (hβ := hβ)]; exact dvd_mul_right _ _
  exact Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd h1 h2)

private lemma isCoprimeQuad_pow_left {β : ℕ} (hβ : β = 0 ∨ β = 1) {a b : QuadRing β}
    (h : IsCoprimeQuad a b) (k : ℕ) : IsCoprimeQuad (a ^ k) b := by
  induction k with
  | zero =>
    rw [pow_zero]; intro g hg _
    exact (QuadRing.isUnit_iff_norm_eq_one (hβ := hβ) g).mp (isUnit_of_dvd_one hg)
  | succ k ih =>
    rw [pow_succ]; exact isCoprimeQuad_mul_left hβ ih h

private lemma norm_mod_of_intCast_dvd_sub {β : ℕ} (hβ : β = 0 ∨ β = 1) {N : ℕ} {u x : QuadRing β}
    (h : ((N : ℤ) : QuadRing β) ∣ u - x) : (u.norm : ℤ) ≡ (x.norm : ℤ) [ZMOD (N : ℤ)] := by
  obtain ⟨k, hk⟩ := h
  have hu : u = x + ((N : ℤ) : QuadRing β) * k := by linear_combination hk
  rw [Int.ModEq, QuadRing.norm_cast_int (hβ := hβ), QuadRing.norm_cast_int (hβ := hβ)]
  have hre : u.re = x.re + (N : ℤ) * k.re := by rw [hu]; simp [QuadRing.mul_re]
  have him : u.im = x.im + (N : ℤ) * k.im := by rw [hu]; simp [QuadRing.mul_im]
  rcases hβ with rfl | rfl
  · simp only [QuadRing.normZ, qForm, hre, him, Nat.cast_zero]
    have hd : (x.re + (N : ℤ) * k.re) ^ 2 + 0 * (x.re + (N : ℤ) * k.re) * (x.im + (N : ℤ) * k.im) +
        (x.im + (N : ℤ) * k.im) ^ 2 =
        (x.re ^ 2 + 0 * x.re * x.im + x.im ^ 2) +
          (N : ℤ) * (2 * x.re * k.re + (N : ℤ) * k.re ^ 2 + 2 * x.im * k.im + (N : ℤ) * k.im ^ 2) := by ring
    rw [hd, Int.add_mul_emod_self_left]
  · simp only [QuadRing.normZ, qForm, hre, him, Nat.cast_one]
    have hd : (x.re + (N : ℤ) * k.re) ^ 2 + 1 * (x.re + (N : ℤ) * k.re) * (x.im + (N : ℤ) * k.im) +
        (x.im + (N : ℤ) * k.im) ^ 2 =
        (x.re ^ 2 + 1 * x.re * x.im + x.im ^ 2) +
          (N : ℤ) * (2 * x.re * k.re + (N : ℤ) * k.re ^ 2 + x.re * k.im + x.im * k.re +
            (N : ℤ) * k.re * k.im + 2 * x.im * k.im + (N : ℤ) * k.im ^ 2) := by ring
    rw [hd, Int.add_mul_emod_self_left]

private lemma nat_coprime_norm_of_intCast_dvd_sub_unit {β : ℕ} (hβ : β = 0 ∨ β = 1) {N : ℕ}
    {u x : QuadRing β} (h : ((N : ℤ) : QuadRing β) ∣ u - x) (hx : x.norm = 1) :
    Nat.Coprime u.norm N := by
  have hm := norm_mod_of_intCast_dvd_sub hβ h
  rw [hx, Nat.cast_one] at hm
  have hmod : u.norm % N = 1 % N := by
    have : ((u.norm % N : ℕ) : ℤ) = ((1 % N : ℕ) : ℤ) := by
      simpa [Int.ModEq, Int.natCast_emod] using hm
    exact Int.ofNat.inj this
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod]
  by_cases hN1 : N = 1
  · subst hN1; simp
  · by_cases hN0 : N = 0
    · subst hN0; simp
    · have h1N : 1 % N = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1N, Nat.gcd_one_left]

private lemma dvd_sub_iff_shift {β : ℕ} {N : ℕ} {u x : QuadRing β} :
    ((N : ℤ) : QuadRing β) ∣ u - x ↔
      ∃ k₁ k₂ : ℤ, u = ⟨x.re + (N : ℤ) * k₁, x.im + (N : ℤ) * k₂⟩ := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k.re, k.im, ?_⟩
    have hu : u = x + ((N : ℤ) : QuadRing β) * k := by linear_combination hk
    rw [hu]; apply QuadRing.ext <;> simp [QuadRing.mul_re, QuadRing.mul_im]
  · rintro ⟨k₁, k₂, rfl⟩
    refine ⟨⟨k₁, k₂⟩, ?_⟩
    apply QuadRing.ext <;> simp [QuadRing.mul_re, QuadRing.mul_im]

private lemma exists_prim_root_of_finite_domain (R : Type*) [CommRing R] [IsDomain R] [Fintype R] :
    ∃ x : R, x ≠ 0 ∧ ∀ d : ℕ, 0 < d → d < Fintype.card R - 1 → x ^ d ≠ 1 := by
  classical
  let _ : Field R := (Finite.isField_of_domain R).toField
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Rˣ)
  refine ⟨(u : R), u.ne_zero, fun d hd hlt hpow => ?_⟩
  have hu_pow : u ^ d = 1 := Units.ext (by simpa using hpow)
  have hord : orderOf u = Fintype.card Rˣ := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card]
  have hcard : Fintype.card Rˣ = Fintype.card R - 1 := Fintype.card_units R
  have hdvd : orderOf u ∣ d := orderOf_dvd_of_pow_eq_one hu_pow
  have hle : orderOf u ≤ d := Nat.le_of_dvd hd hdvd
  omega

private lemma exists_quadRingMod0_gen {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 3) :
    ∃ g : QuadRing 0, Nat.Coprime g.norm q ∧
      (quarticMod0Ring q hq hq4 g = ⟨0, 1⟩ ∨ quarticMod0Ring q hq hq4 g = ⟨0, -1⟩) := by
  have : Fact q.Prime := ⟨hq⟩
  let _ : NoZeroDivisors (QuadRingMod 0 q) := ⟨fun h => quadRingMod0_noZeroDiv hq hq4 h⟩
  let _ : Nontrivial (QuadRingMod 0 q) := ⟨⟨0, 1, fun h => by
    have hr := congrArg QuadRingMod.re h
    exact zero_ne_one hr⟩⟩
  let _ : IsDomain (QuadRingMod 0 q) := NoZeroDivisors.to_isDomain _
  let e : ZMod q × ZMod q ≃ QuadRingMod 0 q :=
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun z => (z.re, z.im)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let _ : Fintype (QuadRingMod 0 q) := Fintype.ofEquiv (ZMod q × ZMod q) e
  have hcard : Fintype.card (QuadRingMod 0 q) = q ^ 2 := by
    rw [Fintype.card_congr e.symm, Fintype.card_prod, ZMod.card, sq]
  obtain ⟨x, hx0, hgen⟩ := exists_prim_root_of_finite_domain (QuadRingMod 0 q)
  let g : QuadRing 0 := ⟨(x.re.val : ℤ), (x.im.val : ℤ)⟩
  have hgx : QuadRingMod.ofQuadRing 0 q g = x := by
    apply QuadRingMod.ext
    · change ((x.re.val : ℤ) : ZMod q) = x.re; simp
    · change ((x.im.val : ℤ) : ZMod q) = x.im; simp
  have hcop : Nat.Coprime g.norm q := by
    refine (hq.coprime_iff_not_dvd.mpr fun hd => ?_).symm
    have hnorm0 : (g.norm : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff g.norm q).mpr hd
    have hmul : x * QuadRingMod.ofQuadRing 0 q g.conj = 0 := by
      rw [← hgx, ← map_mul, QuadRing.mul_conj, ← QuadRing.norm_cast_int (hβ := Or.inl rfl)]
      apply QuadRingMod.ext
      · simp [QuadRingMod.ofQuadRing, hnorm0]
      · simp [QuadRingMod.ofQuadRing]
    rcases quadRingMod0_noZeroDiv hq hq4 hmul with h1 | h2
    · exact hx0 h1
    · have hc : QuadRingMod.ofQuadRing 0 q g.conj = 0 := h2
      have hre := congrArg QuadRingMod.re hc
      have him := congrArg QuadRingMod.im hc
      simp only [QuadRingMod.ofQuadRing, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        QuadRing.conj, g, QuadRingMod.zero_re, QuadRingMod.zero_im, Int.cast_natCast,
        ZMod.natCast_zmod_val, Int.cast_neg, neg_eq_zero, Nat.cast_zero, zero_mul, add_zero] at hre him
      exact hx0 (QuadRingMod.ext hre him)
  obtain ⟨hmem, hspec⟩ := quarticMod0Ring_spec hq hq4 hcop
  have hsq_ne : quarticMod0Ring q hq hq4 g ^ 2 ≠ 1 := by
    intro hsq
    have h1 : QuadRingMod.ofQuadRing 0 q (quarticMod0Ring q hq hq4 g ^ 2) = 1 := by
      rw [hsq, map_one]
    rw [map_pow, hspec, hgx, ← pow_mul] at h1
    have hq1 : 3 ≤ q := by have := hq.two_le; omega
    have hq9 : 9 ≤ q ^ 2 := by nlinarith
    have h4 : 4 ∣ q ^ 2 - 1 := by
      have hqs : q ^ 2 = (q - 1) * (q + 1) + 1 := by zify [show 1 ≤ q by omega]; ring
      rw [hqs, Nat.add_sub_cancel]; exact dvd_mul_of_dvd_right (by omega : 4 ∣ q + 1) _
    have hd_pos : 0 < (q ^ 2 - 1) / 4 * 2 := by omega
    have hd_lt : (q ^ 2 - 1) / 4 * 2 < Fintype.card (QuadRingMod 0 q) - 1 := by
      rw [hcard]
      have hmul4 := Nat.mul_div_cancel' h4
      omega
    exact hgen _ hd_pos hd_lt h1
  refine ⟨g, hcop, ?_⟩
  simp only [QuadRing.unitFinset, ite_true, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h
  · exfalso; rw [h] at hsq_ne; exact hsq_ne (by decide)
  · exfalso; rw [h] at hsq_ne; exact hsq_ne (by decide)
  · exact Or.inl h
  · exact Or.inr h

private lemma exists_quadRingMod1_gen {q : ℕ} (hq : q.Prime) (hq3 : q % 3 = 2) (hq2 : q ≠ 2) :
    ∃ g : QuadRing 1, Nat.Coprime g.norm q ∧
      jacobiSym (g.norm : ℤ) q = -1 ∧
      (cubicMod1Ring q hq hq3 g = omega1 ∨ cubicMod1Ring q hq hq3 g = omega1 ^ 2) := by
  have : Fact q.Prime := ⟨hq⟩
  let _ : NoZeroDivisors (QuadRingMod 1 q) := ⟨fun h => quadRingMod1_noZeroDiv hq hq3 h⟩
  let _ : Nontrivial (QuadRingMod 1 q) := ⟨⟨0, 1, fun h => by
    have hr := congrArg QuadRingMod.re h
    exact zero_ne_one hr⟩⟩
  let _ : IsDomain (QuadRingMod 1 q) := NoZeroDivisors.to_isDomain _
  let e : ZMod q × ZMod q ≃ QuadRingMod 1 q :=
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun z => (z.re, z.im)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let _ : Fintype (QuadRingMod 1 q) := Fintype.ofEquiv (ZMod q × ZMod q) e
  have hcard : Fintype.card (QuadRingMod 1 q) = q ^ 2 := by
    rw [Fintype.card_congr e.symm, Fintype.card_prod, ZMod.card, sq]
  obtain ⟨x, hx0, hgen⟩ := exists_prim_root_of_finite_domain (QuadRingMod 1 q)
  let g : QuadRing 1 := ⟨(x.re.val : ℤ), (x.im.val : ℤ)⟩
  have hgx : QuadRingMod.ofQuadRing 1 q g = x := by
    apply QuadRingMod.ext
    · change ((x.re.val : ℤ) : ZMod q) = x.re; simp
    · change ((x.im.val : ℤ) : ZMod q) = x.im; simp
  have hcop : Nat.Coprime g.norm q := by
    refine (hq.coprime_iff_not_dvd.mpr fun hd => ?_).symm
    have hnorm0 : (g.norm : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff g.norm q).mpr hd
    have hmul : x * QuadRingMod.ofQuadRing 1 q g.conj = 0 := by
      rw [← hgx, ← map_mul, QuadRing.mul_conj, ← QuadRing.norm_cast_int (hβ := Or.inr rfl)]
      apply QuadRingMod.ext
      · simp [QuadRingMod.ofQuadRing, hnorm0]
      · simp [QuadRingMod.ofQuadRing]
    rcases quadRingMod1_noZeroDiv hq hq3 hmul with h1 | h2
    · exact hx0 h1
    · have hre := congrArg QuadRingMod.re h2
      have him := congrArg QuadRingMod.im h2
      simp only [QuadRingMod.ofQuadRing, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        QuadRing.conj, g, QuadRingMod.zero_re, QuadRingMod.zero_im, Int.cast_add, Int.cast_natCast,
        ZMod.natCast_zmod_val, Int.cast_neg, neg_eq_zero, Nat.cast_one, one_mul] at hre him
      rw [him, add_zero] at hre
      exact hx0 (QuadRingMod.ext hre him)
  have hq5 : 5 ≤ q := by have := hq.two_le; omega
  -- Norm of `g` is a non-square mod `q`: `x^(q+1) = ⟨g.norm, 0⟩`, so if `(g.norm)^((q-1)/2) = 1` then `x^((q^2-1)/2) = 1`!
  have hjac : jacobiSym (g.norm : ℤ) q = -1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    have hne : ((g.norm : ℤ) : ZMod q) ≠ 0 := by
      intro h0
      have hd := (ZMod.natCast_eq_zero_iff g.norm q).mp (by simpa using h0)
      exact hq.not_dvd_one (hcop ▸ Nat.dvd_gcd hd dvd_rfl)
    have hnot_sq : ¬ IsSquare ((g.norm : ℤ) : ZMod q) := by
      rintro ⟨a, ha⟩
      have ha0 : a ≠ 0 := fun h0 => hne (by rw [ha, h0, mul_zero])
      have hpow_half : ((g.norm : ℤ) : ZMod q) ^ ((q - 1) / 2) = 1 := by
        rw [ha, ← sq, ← pow_mul, mul_comm 2, Nat.div_mul_cancel (by
          have := hq.odd_of_ne_two hq2; rcases this with ⟨k, hk⟩; omega)]
        exact ZMod.pow_card_sub_one_eq_one ha0
      have hcast_pow : ∀ (a : ZMod q) (n : ℕ), (⟨a, 0⟩ : QuadRingMod 1 q) ^ n = ⟨a ^ n, 0⟩ := fun a n => by
        induction n with
        | zero => apply QuadRingMod.ext <;> simp
        | succ n ih => rw [pow_succ, ih]; apply QuadRingMod.ext <;> simp [pow_succ]
      have hq1 : x ^ (q + 1) = ⟨(g.norm : ZMod q), 0⟩ := by
        rw [← hgx, pow_succ, QuadRingMod.pow_prime_mod2_eq_conj hq hq3, ← QuadRingMod.ofQuadRing_conj,
          ← map_mul, mul_comm g.conj g, QuadRing.mul_conj, ← QuadRing.norm_cast_int (hβ := Or.inr rfl)]
        apply QuadRingMod.ext <;> simp [QuadRingMod.ofQuadRing]
      have hx_half : x ^ ((q + 1) * ((q - 1) / 2)) = 1 := by
        rw [pow_mul, hq1, hcast_pow]
        have h1 : (g.norm : ZMod q) ^ ((q - 1) / 2) = 1 := by simpa using hpow_half
        rw [h1]; rfl
      have hd_pos : 0 < (q + 1) * ((q - 1) / 2) := by
        have : 2 ≤ (q - 1) / 2 := by omega
        positivity
      have hd_lt : (q + 1) * ((q - 1) / 2) < Fintype.card (QuadRingMod 1 q) - 1 := by
        rw [hcard]
        have hqs : (q + 1) * (q - 1) = q ^ 2 - 1 := by
          zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring
        have h2 : 2 * ((q - 1) / 2) = q - 1 := by
          have := hq.odd_of_ne_two hq2; rcases this with ⟨k, hk⟩; omega
        nlinarith
      exact hgen _ hd_pos hd_lt hx_half
    exact (legendreSym.eq_neg_one_iff q).mpr hnot_sq
  -- `cubicMod1Ring q hq hq3 g ≠ 1`
  obtain ⟨hmem, hspec⟩ := cubicMod1Ring_spec hq hq3 hcop
  have hne1 : cubicMod1Ring q hq hq3 g ≠ 1 := by
    intro h1
    have hx3 : x ^ ((q ^ 2 - 1) / 3) = 1 := by
      rw [← hgx, ← hspec, h1, map_one]
    have h3 : 3 ∣ q ^ 2 - 1 := by
      have hqs : q ^ 2 = (q - 1) * (q + 1) + 1 := by zify [show 1 ≤ q by omega]; ring
      rw [hqs, Nat.add_sub_cancel]; exact dvd_mul_of_dvd_right (by omega : 3 ∣ q + 1) _
    have hq25 : 25 ≤ q ^ 2 := by nlinarith
    have hd_pos : 0 < (q ^ 2 - 1) / 3 := by omega
    have hd_lt : (q ^ 2 - 1) / 3 < Fintype.card (QuadRingMod 1 q) - 1 := by
      rw [hcard]; omega
    exact hgen _ hd_pos hd_lt hx3
  refine ⟨g, hcop, hjac, ?_⟩
  simp only [cubeUnitFinset, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h
  · exact absurd h hne1
  · exact Or.inl h
  · exact Or.inr (by rw [h]; decide)

/- ==========================================================================
   Part 6C.2: Conjugation, Norm-1, and Full Ramification for `multCharA`
   ========================================================================== -/

private lemma unit0_conj {z : QuadRing 0} (hodd : z.norm % 2 = 1) : unit0 z.conj = (unit0 z).conj := by
  symm
  refine unit0_unique (by rw [QuadRing.norm_conj]; exact unit0_norm z) ?_
  rw [QuadRing.conj_conj]
  have h1 : unit0 z * z.conj = ((unit0 z).conj * z).conj := by
    rw [QuadRing.conj_mul, QuadRing.conj_conj]
  rw [h1]
  exact isPrimary0_conj (isPrimary0_prim0 hodd)

private lemma prim0_conj {z : QuadRing 0} (hodd : z.norm % 2 = 1) : prim0 z.conj = (prim0 z).conj := by
  simp only [prim0, unit0_conj hodd, QuadRing.conj_mul]

private lemma twoPrim0Ring_conj {z : QuadRing 0} (hz : isPrimary0 z) :
    twoPrim0Ring z.conj = (twoPrim0Ring z).conj := by
  have hev : z.im % 2 = 0 := hz.2.1
  have hneg : (-z.im) / 2 = -(z.im / 2) := by omega
  simp only [twoPrim0Ring, QuadRing.conj, hneg]
  have hm : (z.im / 2) % 4 = 0 ∨ (z.im / 2) % 4 = 1 ∨ (z.im / 2) % 4 = 2 ∨ (z.im / 2) % 4 = 3 := by omega
  rcases hm with h | h | h | h
  · rw [show (-(z.im / 2) % 4).toNat = 0 by omega, show (z.im / 2 % 4).toNat = 0 by omega]; decide
  · rw [show (-(z.im / 2) % 4).toNat = 3 by omega, show (z.im / 2 % 4).toNat = 1 by omega]; decide
  · rw [show (-(z.im / 2) % 4).toNat = 2 by omega, show (z.im / 2 % 4).toNat = 2 by omega]; decide
  · rw [show (-(z.im / 2) % 4).toNat = 1 by omega, show (z.im / 2 % 4).toNat = 3 by omega]; decide

private lemma signPrim0Ring_conj {z : QuadRing 0} (hz : isPrimary0 z) :
    signPrim0Ring z.conj = (signPrim0Ring z).conj := by
  have hev : z.im % 2 = 0 := hz.2.1
  have hneg : (-z.im) / 2 = -(z.im / 2) := by omega
  simp only [signPrim0Ring, QuadRing.conj, hneg]
  by_cases h0 : (z.im / 2) % 2 = 0
  · rw [if_pos (by omega), if_pos h0]; decide
  · rw [if_neg (by omega), if_neg h0]; decide

private lemma multCharA_conj (A : ℤ) (hA : A ≠ 0) (z : QuadRing 0) :
    (multCharA A hA).ψ z.conj = star ((multCharA A hA).ψ z) := by
  simp only [multCharA, QuadRing.norm_conj]
  by_cases hcop : Nat.Coprime z.norm (8 * A.natAbs)
  · rw [if_pos hcop, if_pos hcop]
    have hodd : z.norm % 2 = 1 :=
      Nat.odd_iff.mp (Nat.coprime_two_right.mp (hcop.coprime_dvd_right ⟨4 * A.natAbs, by ring⟩))
    have hpz := isPrimary0_prim0 hodd
    have hpzn : (prim0 z).norm = z.norm := by
      rw [prim0, QuadRing.norm_mul (hβ := Or.inl rfl), QuadRing.norm_conj, unit0_norm, one_mul]
    rw [unit0_conj hodd, prim0_conj hodd]
    have hrf : multCharA_ringFactor A hA (prim0 z).conj = (multCharA_ringFactor A hA (prim0 z)).conj := by
      dsimp only [multCharA_ringFactor]
      set h := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hA) 2 (by norm_num)
      set e2 := h.choose
      set Aodd := h.choose_spec.choose
      have hAodd_dvd : Aodd ∣ A.natAbs := ⟨2 ^ e2, by rw [mul_comm]; exact h.choose_spec.choose_spec.2⟩
      have hAodd_odd : ¬ (2 ∣ Aodd) := h.choose_spec.choose_spec.1
      rw [QuadRing.conj_mul, QuadRing.conj_mul]
      congr 1
      · congr 1
        · split_ifs
          · exact signPrim0Ring_conj hpz
          · decide
        · rw [twoPrim0Ring_conj hpz]; exact (quadRing_conj_pow _ _).symm
      · have hlist : ∀ L : List ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q ∣ Aodd) →
            (L.map (fun q => oddPrimeFactor0Ring q (prim0 z).conj)).prod =
              ((L.map (fun q => oddPrimeFactor0Ring q (prim0 z))).prod).conj := by
          intro L
          induction L with
          | nil => intro _; apply QuadRing.ext <;> simp [QuadRing.conj]
          | cons q qs ih =>
            intro hL
            obtain ⟨hq, hq2, hqd⟩ := hL q (by simp)
            simp only [List.map_cons, List.prod_cons, QuadRing.conj_mul]
            rw [oddPrimeFactor0Ring_conj hq hq2 hpz
              (hpzn ▸ hcop.coprime_dvd_right (dvd_trans hqd (dvd_trans hAodd_dvd (dvd_mul_left _ _)))),
              ih (fun r hr => hL r (by simp [hr]))]
        exact hlist Aodd.primeFactorsList fun q hqm =>
          ⟨Nat.prime_of_mem_primeFactorsList hqm,
           fun h2 => hAodd_odd (h2 ▸ Nat.dvd_of_mem_primeFactorsList hqm),
           Nat.dvd_of_mem_primeFactorsList hqm⟩
    rw [hrf, QuadRing.toComplex_conj (hβ := Or.inl rfl), QuadRing.toComplex_conj (hβ := Or.inl rfl),
      star_mul, star_inv₀, star_inv₀, mul_comm]
    rfl
  · rw [if_neg hcop, if_neg hcop, star_zero]

private lemma norm_toComplex_eq_one_of_norm_eq_one {β : ℕ} (hβ : β = 0 ∨ β = 1) {u : QuadRing β}
    (hu : u.norm = 1) : ‖QuadRing.toComplex (hβ := hβ) u‖ = 1 := by
  have h1 : QuadRing.toComplex (hβ := hβ) u * starRingEnd ℂ (QuadRing.toComplex (hβ := hβ) u) = 1 := by
    rw [← QuadRing.toComplex_conj (hβ := hβ), ← map_mul, QuadRing.mul_conj,
      ← QuadRing.norm_cast_int (hβ := hβ), hu]; simp
  have hsq : ‖QuadRing.toComplex (hβ := hβ) u‖ ^ 2 = 1 := by
    have h2 := congrArg Complex.re h1
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at h2
    exact h2
  nlinarith [norm_nonneg (QuadRing.toComplex (hβ := hβ) u)]

private lemma multCharA_norm_one (A : ℤ) (hA : A ≠ 0) (z : QuadRing 0)
    (hcop : Nat.Coprime z.norm (multCharA A hA).M) : ‖(multCharA A hA).ψ z‖ = 1 := by
  simp only [multCharA] at hcop ⊢
  rw [if_pos hcop, norm_mul, norm_inv, norm_inv]
  have h1 := norm_toComplex_eq_one_of_norm_eq_one (Or.inl rfl) (unit0_norm z)
  have hodd : z.norm % 2 = 1 :=
    Nat.odd_iff.mp (Nat.coprime_two_right.mp (hcop.coprime_dvd_right ⟨4 * A.natAbs, by ring⟩))
  have hpzn : (prim0 z).norm = z.norm := by
    rw [prim0, QuadRing.norm_mul (hβ := Or.inl rfl), QuadRing.norm_conj, unit0_norm, one_mul]
  have hrf_u := multCharA_ringFactor_mem_units A hA (hpzn ▸ hcop)
  have h2 := norm_toComplex_eq_one_of_norm_eq_one (Or.inl rfl)
    ((QuadRing.mem_unitFinset_iff (hβ := Or.inl rfl) _).mp hrf_u)
  rw [h1, h2]; norm_num

private lemma dvd_one_add_i_of_two_dvd_norm {z : QuadRing 0} (h : 2 ∣ z.norm) :
    (⟨1, 1⟩ : QuadRing 0) ∣ z := by
  have hz : z.re ^ 2 + z.im ^ 2 = (z.norm : ℤ) := by
    rw [QuadRing.norm_cast_int (hβ := Or.inl rfl)]; simp [QuadRing.normZ, qForm]
  have hpar : (z.re + z.im) % 2 = 0 := by
    obtain ⟨k, hk⟩ := h
    have h2 : z.re ^ 2 + z.im ^ 2 = 2 * (k : ℤ) := by rw [hz, hk]; push_cast; ring
    have hsq : ∀ t : ℤ, t ^ 2 % 2 = t % 2 := fun t => by
      have : t % 2 = 0 ∨ t % 2 = 1 := by omega
      rcases this with ht | ht
      · have h2t : t = 2 * (t / 2) := by omega
        rw [h2t]; ring_nf; omega
      · have h2t : t = 2 * (t / 2) + 1 := by omega
        rw [h2t]; ring_nf; omega
    have h1 := hsq z.re; have h2' := hsq z.im
    omega
  refine ⟨⟨(z.re + z.im) / 2, (z.im - z.re) / 2⟩, ?_⟩
  apply QuadRing.ext <;> simp [QuadRing.mul_re, QuadRing.mul_im] <;> omega

private lemma dvd_inert0_of_dvd_norm {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 3)
    {z : QuadRing 0} (h : q ∣ z.norm) : ((q : ℤ) : QuadRing 0) ∣ z := by
  have : Fact q.Prime := ⟨hq⟩
  have hnorm0 : (z.norm : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff z.norm q).mpr h
  have hmul : QuadRingMod.ofQuadRing 0 q z * QuadRingMod.ofQuadRing 0 q z.conj = 0 := by
    rw [← map_mul, QuadRing.mul_conj, ← QuadRing.norm_cast_int (hβ := Or.inl rfl)]
    apply QuadRingMod.ext
    · simp [QuadRingMod.ofQuadRing, hnorm0]
    · simp [QuadRingMod.ofQuadRing]
  have hz0 : QuadRingMod.ofQuadRing 0 q z = 0 := by
    rcases quadRingMod0_noZeroDiv hq hq4 hmul with h1 | h2
    · exact h1
    · have hre := congrArg QuadRingMod.re h2
      have him := congrArg QuadRingMod.im h2
      simp only [QuadRingMod.ofQuadRing, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        QuadRing.conj, QuadRingMod.zero_re, QuadRingMod.zero_im, Int.cast_neg, neg_eq_zero,
        Nat.cast_zero, zero_mul, add_zero] at hre him
      exact QuadRingMod.ext hre him
  have hre : (q : ℤ) ∣ z.re := (ZMod.intCast_zmod_eq_zero_iff_dvd z.re q).mp (congrArg QuadRingMod.re hz0)
  have him : (q : ℤ) ∣ z.im := (ZMod.intCast_zmod_eq_zero_iff_dvd z.im q).mp (congrArg QuadRingMod.im hz0)
  obtain ⟨a, ha⟩ := hre; obtain ⟨b, hb⟩ := him
  refine ⟨⟨a, b⟩, ?_⟩
  apply QuadRing.ext <;> simp [QuadRing.mul_re, QuadRing.mul_im, ha, hb]

private lemma dvd_split_or_conj_of_dvd_norm {β q : ℕ} (hβ : β = 0 ∨ β = 1) (hq : q.Prime)
    (lam : QuadRing β) (hlam : lam.norm = q) {z : QuadRing β} (h : q ∣ z.norm) :
    lam ∣ z ∨ lam.conj ∣ z := by
  have : Fact q.Prime := ⟨hq⟩
  have hprod : modPi hβ hq lam hlam z * modPi hβ hq lam hlam z.conj = 0 := by
    rw [← map_mul, QuadRing.mul_conj, ← QuadRing.norm_cast_int (hβ := hβ), map_intCast,
      Int.cast_natCast]
    exact (ZMod.natCast_eq_zero_iff z.norm q).mpr h
  rcases mul_eq_zero.mp hprod with h1 | h2
  · exact Or.inl (dvd_of_modPi_eq_zero hβ hq lam hlam h1)
  · right
    obtain ⟨k, hk⟩ := dvd_of_modPi_eq_zero hβ hq lam hlam h2
    refine ⟨k.conj, ?_⟩
    have := congrArg QuadRing.conj hk
    rw [QuadRing.conj_conj, QuadRing.conj_mul] at this
    exact this

private lemma lam_not_dvd_conj0 {q : ℕ} (hq : q.Prime) {lam : QuadRing 0} (hlam : lam.norm = q)
    (hp : isPrimary0 lam) : ¬ lam ∣ lam.conj := by
  intro hd
  obtain ⟨u, hu⟩ := hd
  have hun : u.norm = 1 := by
    have h1 := congrArg QuadRing.norm hu
    rw [QuadRing.norm_conj, QuadRing.norm_mul (hβ := Or.inl rfl), hlam] at h1
    exact Nat.eq_of_mul_eq_mul_left hq.pos (h1.symm.trans (mul_one q).symm)
  have hu1 : u = 1 := by
    have hpc := isPrimary0_conj hp
    have huc := unit0_unique (u := u.conj) (by rw [QuadRing.norm_conj]; exact hun)
      (by rw [QuadRing.conj_conj, mul_comm, ← hu]; exact hpc)
    rw [unit0_of_isPrimary0 hp] at huc
    have := congrArg QuadRing.conj huc
    rw [QuadRing.conj_conj, show (1 : QuadRing 0).conj = 1 by decide] at this; exact this
  rw [hu1, mul_one] at hu
  have him : lam.im = 0 := by
    have hi := congrArg QuadRing.im hu; simp only [QuadRing.conj] at hi; omega
  have hsq : lam.re.natAbs ^ 2 = q := by
    have h1 : (lam.norm : ℤ) = lam.re ^ 2 := by
      rw [QuadRing.norm_cast_int (hβ := Or.inl rfl)]; simp [QuadRing.normZ, qForm, him]
    rw [hlam, ← Int.natAbs_sq lam.re] at h1
    exact_mod_cast h1.symm
  have hdvd : lam.re.natAbs ∣ q := ⟨lam.re.natAbs, by rw [← hsq, sq]⟩
  rcases hq.eq_one_or_self_of_dvd _ hdvd with h1 | hq'
  · rw [h1] at hsq; norm_num at hsq; exact hq.ne_one hsq.symm
  · rw [hq'] at hsq; have := hq.two_le; nlinarith

private lemma lam_not_dvd_conj1 {q : ℕ} (hq : q.Prime) {lam : QuadRing 1} (hlam : lam.norm = q)
    (hp : isPrimary1 lam) : ¬ lam ∣ lam.conj := by
  intro hd
  obtain ⟨u, hu⟩ := hd
  have hun : u.norm = 1 := by
    have h1 := congrArg QuadRing.norm hu
    rw [QuadRing.norm_conj, QuadRing.norm_mul (hβ := Or.inr rfl), hlam] at h1
    exact Nat.eq_of_mul_eq_mul_left hq.pos (h1.symm.trans (mul_one q).symm)
  have hu1 : u = 1 := by
    have hpc := isPrimary1_conj hp
    have huc := unit1_unique (u := u.conj) (by rw [QuadRing.norm_conj]; exact hun)
      (by rw [QuadRing.conj_conj, mul_comm, ← hu]; exact hpc)
    rw [unit1_of_isPrimary1 hp] at huc
    have := congrArg QuadRing.conj huc
    rw [QuadRing.conj_conj, show (1 : QuadRing 1).conj = 1 by decide] at this; exact this
  rw [hu1, mul_one] at hu
  have him : lam.im = 0 := by
    have hi := congrArg QuadRing.im hu; simp only [QuadRing.conj] at hi; omega
  have hsq : lam.re.natAbs ^ 2 = q := by
    have h1 : (lam.norm : ℤ) = lam.re ^ 2 := by
      rw [QuadRing.norm_cast_int (hβ := Or.inr rfl)]; simp [QuadRing.normZ, qForm, him]
    rw [hlam, ← Int.natAbs_sq lam.re] at h1
    exact_mod_cast h1.symm
  have hdvd : lam.re.natAbs ∣ q := ⟨lam.re.natAbs, by rw [← hsq, sq]⟩
  rcases hq.eq_one_or_self_of_dvd _ hdvd with h1 | hq'
  · rw [h1] at hsq; norm_num at hsq; exact hq.ne_one hsq.symm
  · rw [hq'] at hsq; have := hq.two_le; nlinarith

private lemma multCharA_hram (A₀ : ℤ) (hA0 : A₀ ≠ 0)
    (hA0_pf : ∀ p : ℕ, p.Prime → ¬ (p ^ 4 ∣ A₀.natAbs)) :
    let mc := multCharA A₀ hA0
    ∀ f : QuadRing 0, f ≠ 0 → f ∣ ((mc.M : ℤ) : QuadRing 0) →
      (∀ z w : QuadRing 0, Nat.Coprime z.norm mc.M → Nat.Coprime w.norm mc.M →
        f ∣ z - w → mc.ψ z = mc.ψ w) →
      ∀ z : QuadRing 0, IsCoprimeQuad z f → Nat.Coprime z.norm mc.M := by
  intro mc f hf_ne _hf_dvd hf_per
  -- Step 1: `⟨1, 1⟩ ∣ f`
  have h2_dvd : (⟨1, 1⟩ : QuadRing 0) ∣ f := by
    by_contra hnd
    have hcop2f : IsCoprimeQuad (⟨1, 1⟩ : QuadRing 0) f :=
      isCoprimeQuad_of_prime_norm_not_dvd (Or.inl rfl) Nat.prime_two (by decide) hnd
    have hf_odd : f.norm % 2 = 1 := by
      by_contra hne
      have hd : 2 ∣ f.norm := Nat.dvd_of_mod_eq_zero (by omega)
      exact hnd (dvd_one_add_i_of_two_dvd_norm hd)
    set h := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hA0) 2 (by norm_num)
    set e2 := h.choose
    set Aodd := h.choose_spec.choose
    have hfac : A₀.natAbs = 2 ^ e2 * Aodd := h.choose_spec.choose_spec.2
    have hAodd_odd : ¬ (2 ∣ Aodd) := h.choose_spec.choose_spec.1
    have hcop8 : IsCoprimeQuad ((8 : ℤ) : QuadRing 0) (((Aodd : ℤ) : QuadRing 0) * f) := by
      apply isCoprimeQuad_of_coprime_norm (Or.inl rfl)
      rw [QuadRing.norm_mul (hβ := Or.inl rfl), QuadRing.norm_intCast (hβ := Or.inl rfl),
        QuadRing.norm_intCast (hβ := Or.inl rfl)]
      have h8 : (8 : ℤ).natAbs ^ 2 = 2 ^ 6 := by decide
      rw [h8]
      refine Nat.Coprime.pow_left 6 (Nat.prime_two.coprime_iff_not_dvd.mpr ?_)
      intro h2
      rcases Nat.prime_two.dvd_mul.mp h2 with hA | hf2
      · exact hAodd_odd (Nat.prime_two.dvd_of_dvd_pow (by simpa using hA))
      · omega
    obtain ⟨v, hv8, hvAf⟩ := quadRing_crt (Or.inl rfl) hcop8 1 ⟨0, 1⟩
    have hvA : ((Aodd : ℤ) : QuadRing 0) ∣ v - ⟨0, 1⟩ := dvd_trans (dvd_mul_right _ _) hvAf
    have hvf : f ∣ v - ⟨0, 1⟩ := dvd_trans (dvd_mul_left _ _) hvAf
    have hv_cop8 : Nat.Coprime v.norm 8 := nat_coprime_norm_of_intCast_dvd_sub_unit (Or.inl rfl) hv8 (by decide)
    have hv_copA : Nat.Coprime v.norm Aodd := nat_coprime_norm_of_intCast_dvd_sub_unit (Or.inl rfl) hvA (by decide)
    have hv_copM : Nat.Coprime v.norm mc.M := by
      change Nat.Coprime v.norm (8 * A₀.natAbs)
      rw [hfac, ← mul_assoc]
      have h2v : Nat.Coprime v.norm 2 := hv_cop8.coprime_dvd_right (by decide : 2 ∣ 8)
      exact (hv_cop8.mul_right (h2v.pow_right e2)).mul_right hv_copA
    have hi_copM : Nat.Coprime (⟨0, 1⟩ : QuadRing 0).norm mc.M := by
      rw [show (⟨0, 1⟩ : QuadRing 0).norm = 1 by decide]; exact Nat.coprime_one_left _
    have heq := hf_per v ⟨0, 1⟩ hv_copM hi_copM hvf
    -- `mc.ψ ⟨0, 1⟩ = -I`
    have hψi : mc.ψ ⟨0, 1⟩ = -I := by
      have hu := mc.unit_compat ⟨0, 1⟩ (by decide)
      have htc : QuadRing.toComplex (hβ := Or.inl rfl) ⟨0, 1⟩ = I := by
        simp [QuadRing.toComplex, iotaC, discBeta]
        have h4 : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [h4]; push_cast; ring
      rw [htc] at hu
      calc mc.ψ ⟨0, 1⟩ = mc.ψ ⟨0, 1⟩ * I * (-I) := by rw [mul_assoc]; simp
        _ = 1 * (-I) := by rw [hu]
        _ = -I := one_mul _
    -- Meanwhile `mc.ψ v` is real (`±1`)!
    obtain ⟨k₁, k₂, hv_eq⟩ := dvd_sub_iff_shift.mp hv8
    have hvp : isPrimary0 v := by
      refine ⟨by rw [hv_eq]; simp; omega, by rw [hv_eq]; simp; omega, by rw [hv_eq]; simp; omega⟩
    have hvu : unit0 v = 1 := unit0_of_isPrimary0 hvp
    have hvpr : prim0 v = v := prim0_of_isPrimary0 hvp
    have hv_real : multCharA_ringFactor A₀ hA0 v = 1 ∨ multCharA_ringFactor A₀ hA0 v = -1 := by
      dsimp only [multCharA_ringFactor]
      change (if 0 < A₀ then signPrim0Ring v else 1) * (twoPrim0Ring v) ^ e2 *
          (Aodd.primeFactorsList.map (fun q => oddPrimeFactor0Ring q v)).prod = 1 ∨ _
      have hs1 : signPrim0Ring v = 1 := by
        simp only [signPrim0Ring, hv_eq, QuadRing.one_im, zero_add, Nat.cast_ofNat]
        rw [if_pos (by omega)]
      have ht1 : twoPrim0Ring v = 1 := by
        simp only [twoPrim0Ring, hv_eq, QuadRing.one_im, zero_add, Nat.cast_ofNat]
        rw [show (8 * k₂ / 2 % 4).toNat = 0 by omega, pow_zero]
      have h1 : (if 0 < A₀ then signPrim0Ring v else 1) = 1 := by split_ifs <;> [exact hs1; rfl]
      have h2 : (twoPrim0Ring v) ^ e2 = 1 := by rw [ht1, one_pow]
      rw [h1, h2, one_mul, one_mul]
      -- Each `oddPrimeFactor0Ring q v ∈ {1, -1}`!
      have hlist : ∀ L : List ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q ∣ Aodd) →
          (L.map (fun q => oddPrimeFactor0Ring q v)).prod = 1 ∨
            (L.map (fun q => oddPrimeFactor0Ring q v)).prod = -1 := by
        intro L
        induction L with
        | nil => intro _; exact Or.inl rfl
        | cons q qs ih =>
          intro hL
          obtain ⟨hq, hq2, hqd⟩ := hL q (by simp)
          have hq_val : oddPrimeFactor0Ring q v = 1 ∨ oddPrimeFactor0Ring q v = -1 := by
            have hvq : ((q : ℤ) : QuadRing 0) ∣ v - ⟨0, 1⟩ := by
              obtain ⟨c, hc⟩ := hqd
              exact dvd_trans ⟨(c : ℤ), by rw [hc]; push_cast; rfl⟩ hvA
            obtain ⟨t₁, t₂, hvt⟩ := dvd_sub_iff_shift.mp hvq
            by_cases hq4 : q % 4 = 3
            · simp only [oddPrimeFactor0Ring, dif_pos hq, dif_pos hq4, hs1, one_mul]
              rw [hvt, quarticMod0Ring_periodic]
              have hq8 : 8 ∣ q ^ 2 - 1 := by
                have hqs : q ^ 2 = (q - 1) * (q + 1) + 1 := by zify [hq.one_lt.le]; ring
                rw [hqs, Nat.add_sub_cancel]
                have h2a : 2 ∣ q - 1 := by omega
                have h4b : 4 ∣ q + 1 := by omega
                obtain ⟨a, ha⟩ := h2a; obtain ⟨b, hb⟩ := h4b
                exact ⟨a * b, by rw [ha, hb]; ring⟩
              have hev : Even ((q ^ 2 - 1) / 4) := by
                obtain ⟨m, hm⟩ := hq8
                exact ⟨m, by omega⟩
              rcases hev with ⟨m, hm⟩
              have hpow : (QuadRingMod.ofQuadRing 0 q ⟨0, 1⟩) ^ ((q ^ 2 - 1) / 4) =
                  QuadRingMod.ofQuadRing 0 q ((-1 : QuadRing 0) ^ m) := by
                rw [hm, ← two_mul, pow_mul, map_pow]
                congr 1
                apply QuadRingMod.ext <;> simp [QuadRingMod.ofQuadRing, sq]
              have hqm := quarticMod0Ring_eq hq hq4 (by rw [show (⟨0, 1⟩ : QuadRing 0).norm = 1 by decide]; exact Nat.coprime_one_left _)
                (by rcases Nat.even_or_odd m with hm2 | hm2 <;> [rw [hm2.neg_one_pow]; rw [hm2.neg_one_pow]] <;> decide)
                hpow.symm
              rw [hqm]
              rcases Nat.even_or_odd m with hm2 | hm2
              · left; exact hm2.neg_one_pow
              · right; exact hm2.neg_one_pow
            · have hq1 : q % 4 = 1 := by have := hq.eq_two_or_odd.resolve_left hq2; omega
              simp only [oddPrimeFactor0Ring, dif_pos hq, dif_neg hq4, dif_pos hq1]
              rw [hvt, quarticSplit0Ring_periodic]
              dsimp only [quarticSplit0Ring]
              set lam := (exists_primary0_of_prime hq hq1).choose
              set hlam := (exists_primary0_of_prime hq hq1).choose_spec.1
              have hi_ne : modPi (Or.inl rfl) hq lam hlam ⟨0, 1⟩ ≠ 0 :=
                modPi_ne_zero_of_coprime (hβ := Or.inl rfl) hq lam hlam
                  (by rw [show (⟨0, 1⟩ : QuadRing 0).norm = 1 by decide]; exact Nat.coprime_one_left _)
              have hic : (⟨0, 1⟩ : QuadRing 0).conj = (-1 : QuadRing 0) * ⟨0, 1⟩ := by decide
              rw [hic, map_mul, map_neg, map_one, chi4Ring_mul, QuadRing.conj_mul]
              have hu1 := chi4Ring_mem_units hq hq1 lam hlam hi_ne
              have hprod1 : chi4Ring hq hq1 lam hlam (modPi (Or.inl rfl) hq lam hlam ⟨0, 1⟩) *
                  (chi4Ring hq hq1 lam hlam (modPi (Or.inl rfl) hq lam hlam ⟨0, 1⟩)).conj = 1 := by
                rw [QuadRing.mul_conj, ← QuadRing.norm_cast_int (hβ := Or.inl rfl),
                  (QuadRing.mem_unitFinset_iff (hβ := Or.inl rfl) _).mp hu1]; simp
              have hrearr : chi4Ring hq hq1 lam hlam (modPi (Or.inl rfl) hq lam hlam ⟨0, 1⟩) *
                  ((chi4Ring hq hq1 lam hlam (-1)).conj *
                    (chi4Ring hq hq1 lam hlam (modPi (Or.inl rfl) hq lam hlam ⟨0, 1⟩)).conj) =
                  (chi4Ring hq hq1 lam hlam (-1)).conj := by
                calc _ = (chi4Ring hq hq1 lam hlam (modPi (Or.inl rfl) hq lam hlam ⟨0, 1⟩) *
                      (chi4Ring hq hq1 lam hlam (modPi (Or.inl rfl) hq lam hlam ⟨0, 1⟩)).conj) *
                      (chi4Ring hq hq1 lam hlam (-1)).conj := by ring
                  _ = _ := by rw [hprod1, one_mul]
              rw [hrearr]
              have hneg1 := chi4Ring_neg_one hq hq1 lam hlam (exists_primary0_of_prime hq hq1).choose_spec.2.1
              rw [hneg1, Int.cast_neg, Int.cast_one]
              rcases Nat.even_or_odd (lam.im / 2).natAbs with he | ho
              · left; rw [he.neg_one_pow]; decide
              · right; rw [ho.neg_one_pow]; decide
          simp only [List.map_cons, List.prod_cons]
          rcases hq_val with hq1 | hq1 <;> rcases ih (fun r hr => hL r (by simp [hr])) with hqs | hqs
          · left; rw [hq1, hqs]; ring
          · right; rw [hq1, hqs]; ring
          · right; rw [hq1, hqs]; ring
          · left; rw [hq1, hqs]; ring
      exact hlist Aodd.primeFactorsList fun q hqm =>
        ⟨Nat.prime_of_mem_primeFactorsList hqm,
         fun h2 => hAodd_odd (h2 ▸ Nat.dvd_of_mem_primeFactorsList hqm),
         Nat.dvd_of_mem_primeFactorsList hqm⟩
    have hψv_im : (mc.ψ v).im = 0 := by
      have hv_copM' : Nat.Coprime v.norm (8 * A₀.natAbs) := hv_copM
      simp only [mc, multCharA, if_pos hv_copM', hvu, hvpr, map_one, inv_one, one_mul]
      rcases hv_real with h1 | h1 <;> simp [h1]
    rw [heq, hψi] at hψv_im
    norm_num at hψv_im
  -- Step 2: Every odd prime `q ∣ A₀.natAbs` divides `f` (both `lam` and `lam.conj` if split, or `q` if inert)
  have hodd_dvd : ∀ (q : ℕ) (hq : q.Prime), q ≠ 2 → q ∣ A₀.natAbs →
      (q % 4 = 3 → ((q : ℤ) : QuadRing 0) ∣ f) ∧
      (∀ hq1 : q % 4 = 1,
        let lam := (exists_primary0_of_prime hq hq1).choose
        lam ∣ f ∧ lam.conj ∣ f) := by
    intro q hq hq2 hqA
    have : Fact q.Prime := ⟨hq⟩
    set hq_ex := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hA0) q hq.ne_one
    set eq_ := hq_ex.choose
    set B := hq_ex.choose_spec.choose
    have hq_nd_B : ¬ (q ∣ B) := hq_ex.choose_spec.choose_spec.1
    have hA_fac : A₀.natAbs = q ^ eq_ * B := hq_ex.choose_spec.choose_spec.2
    have heq_pos : 1 ≤ eq_ := by
      by_contra h0
      have he0 : eq_ = 0 := by omega
      rw [he0, pow_zero, one_mul] at hA_fac
      exact hq_nd_B (hA_fac ▸ hqA)
    have heq_le : eq_ ≤ 3 := by
      by_contra h4
      have hge : 4 ≤ eq_ := by omega
      exact hA0_pf q hq (dvd_trans (pow_dvd_pow q hge) ⟨B, hA_fac⟩)
    -- Also unpack `Aodd` from `multCharA_ringFactor`
    set h2_ex := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hA0) 2 (by norm_num)
    set e2 := h2_ex.choose
    set Aodd := h2_ex.choose_spec.choose
    have hAodd_fac : A₀.natAbs = 2 ^ e2 * Aodd := h2_ex.choose_spec.choose_spec.2
    have hAodd_odd : ¬ (2 ∣ Aodd) := h2_ex.choose_spec.choose_spec.1
    have hAodd_ne : Aodd ≠ 0 := fun h0 => (Int.natAbs_ne_zero.mpr hA0) (by rw [hAodd_fac, h0, mul_zero])
    have hq_count : Aodd.primeFactorsList.count q = eq_ := by
      rw [Nat.primeFactorsList_count_eq, Nat.factorization_def Aodd hq]
      have h1 : padicValNat q A₀.natAbs = eq_ := by
        rw [hA_fac, padicValNat.mul (pow_ne_zero eq_ hq.ne_zero)
          (fun h0 => (Int.natAbs_ne_zero.mpr hA0) (by rw [hA_fac, h0, mul_zero])),
          padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hq_nd_B, add_zero]
      have h2 : padicValNat q A₀.natAbs = padicValNat q Aodd := by
        rw [hAodd_fac, padicValNat.mul (pow_ne_zero e2 (by norm_num)) hAodd_ne,
          padicValNat.eq_zero_of_not_dvd (fun hd => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
            (hq.dvd_of_dvd_pow hd))), zero_add]
      omega
    -- Helper: if `u ≡ 1 mod (8 * B)` and `Nat.Coprime u.norm q`, then `multCharA_ringFactor A₀ hA0 u = (oddPrimeFactor0Ring q u) ^ eq_`
    have hrf_at_q : ∀ u : QuadRing 0,
        (((8 * B : ℕ) : ℤ) : QuadRing 0) ∣ u - 1 → Nat.Coprime u.norm q →
        mc.ψ u = (QuadRing.toComplex (hβ := Or.inl rfl) ((oddPrimeFactor0Ring q u) ^ eq_))⁻¹ := by
      intro u hu8B huq
      have hu8 : ((8 : ℤ) : QuadRing 0) ∣ u - 1 :=
        dvd_trans ⟨(B : ℤ), by push_cast; ring⟩ hu8B
      obtain ⟨k₁, k₂, hu_eq⟩ := dvd_sub_iff_shift.mp hu8
      have hup : isPrimary0 u :=
        ⟨by rw [hu_eq]; simp; omega, by rw [hu_eq]; simp; omega, by rw [hu_eq]; simp; omega⟩
      have hu_cop8B : Nat.Coprime u.norm (8 * B) :=
        nat_coprime_norm_of_intCast_dvd_sub_unit (Or.inl rfl) hu8B (by decide)
      have hu_copM : Nat.Coprime u.norm (8 * A₀.natAbs) := by
        rw [hA_fac]
        have h1 : Nat.Coprime u.norm 8 := hu_cop8B.coprime_dvd_right (dvd_mul_right 8 B)
        have h2 : Nat.Coprime u.norm B := hu_cop8B.coprime_dvd_right (dvd_mul_left B 8)
        exact h1.mul_right ((huq.pow_right eq_).mul_right h2)
      simp only [mc, multCharA, if_pos hu_copM, unit0_of_isPrimary0 hup, prim0_of_isPrimary0 hup,
        map_one, inv_one, one_mul]
      congr 2
      dsimp only [multCharA_ringFactor]
      change (if 0 < A₀ then signPrim0Ring u else 1) * (twoPrim0Ring u) ^ e2 *
          (Aodd.primeFactorsList.map (fun r => oddPrimeFactor0Ring r u)).prod =
          (oddPrimeFactor0Ring q u) ^ eq_
      have hs1 : signPrim0Ring u = 1 := by
        simp only [signPrim0Ring, hu_eq, QuadRing.one_im, zero_add, Nat.cast_ofNat]; rw [if_pos (by omega)]
      have ht1 : twoPrim0Ring u = 1 := by
        simp only [twoPrim0Ring, hu_eq, QuadRing.one_im, zero_add, Nat.cast_ofNat]
        rw [show (8 * k₂ / 2 % 4).toNat = 0 by omega, pow_zero]
      rw [show (if 0 < A₀ then signPrim0Ring u else 1) = 1 by split_ifs <;> [exact hs1; rfl],
        ht1, one_pow, one_mul, one_mul]
      -- For `r ≠ q` in `Aodd.primeFactorsList`, `4 * r ∣ 8 * B`, so `oddPrimeFactor0Ring r u = 1`!
      have hother : ∀ r ∈ Aodd.primeFactorsList, r ≠ q → oddPrimeFactor0Ring r u = 1 := by
        intro r hrm hrq
        have hr : r.Prime := Nat.prime_of_mem_primeFactorsList hrm
        have hr2 : r ≠ 2 := fun h2 => hAodd_odd (h2 ▸ Nat.dvd_of_mem_primeFactorsList hrm)
        have hr_dvd_A : r ∣ A₀.natAbs := dvd_trans (Nat.dvd_of_mem_primeFactorsList hrm)
          ⟨2 ^ e2, by rw [mul_comm]; exact hAodd_fac⟩
        have hr_dvd_B : r ∣ B := by
          rw [hA_fac] at hr_dvd_A
          rcases hr.dvd_mul.mp hr_dvd_A with hqp | hB
          · exact absurd ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hqp)) hrq
          · exact hB
        obtain ⟨c, hc⟩ := hr_dvd_B
        have hur : (((4 * r : ℕ) : ℤ) : QuadRing 0) ∣ u - 1 :=
          dvd_trans ⟨(2 * c : ℤ), by rw [hc]; push_cast; ring⟩ hu8B
        obtain ⟨t₁, t₂, hut⟩ := dvd_sub_iff_shift.mp hur
        have hut' : u = ⟨(1 : QuadRing 0).re + (4 * r : ℤ) * t₁, (1 : QuadRing 0).im + (4 * r : ℤ) * t₂⟩ := by
          simpa using hut
        rw [hut', oddPrimeFactor0Ring_periodic hr hr2]
        simpa using oddPrimeFactor0Ring_intCast hr hr2 (by simp : Nat.Coprime (1 : ℤ).natAbs r)
      have hprod_eq : ∀ L : List ℕ, (∀ r ∈ L, r ≠ q → oddPrimeFactor0Ring r u = 1) →
          (L.map (fun r => oddPrimeFactor0Ring r u)).prod = (oddPrimeFactor0Ring q u) ^ (L.count q) := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons r rs ih =>
          intro hL
          simp only [List.map_cons, List.prod_cons, List.count_cons]
          by_cases hrq : r = q
          · subst hrq
            rw [beq_self_eq_true, if_pos rfl, pow_succ, mul_comm,
              ih (fun s hs hsq => hL s (by simp [hs]) hsq)]
          · rw [beq_eq_false_iff_ne.mpr hrq, if_neg (by simp), add_zero, hL r (by simp) hrq, one_mul,
              ih (fun s hs hsq => hL s (by simp [hs]) hsq)]
      rw [hprod_eq Aodd.primeFactorsList hother, hq_count]
    constructor
    · -- Inert case `q % 4 = 3`
      intro hq4
      by_contra hnd
      have hcop_q_f : IsCoprimeQuad ((q : ℤ) : QuadRing 0) f :=
        isCoprimeQuad_of_inert_not_dvd (Or.inl rfl) hq (inert0_of_prime hq4) hnd
      have hcop_q_8B : IsCoprimeQuad ((q : ℤ) : QuadRing 0) (((8 * B : ℕ) : ℤ) : QuadRing 0) := by
        apply isCoprimeQuad_of_coprime_norm (Or.inl rfl)
        rw [QuadRing.norm_intCast (hβ := Or.inl rfl), QuadRing.norm_intCast (hβ := Or.inl rfl)]
        simp only [Int.natAbs_natCast]
        refine (Nat.Coprime.pow_left 2 (Nat.Coprime.pow_right 2 ?_))
        exact hq.coprime_iff_not_dvd.mpr fun hd => by
          rcases hq.dvd_mul.mp hd with h8 | hB
          · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
              (hq.dvd_of_dvd_pow (show q ∣ 2 ^ 3 from h8)))
          · exact hq_nd_B hB
      have hcop_all : IsCoprimeQuad ((q : ℤ) : QuadRing 0) ((((8 * B : ℕ) : ℤ) : QuadRing 0) * f) :=
        isCoprimeQuad_symm (isCoprimeQuad_mul_left (Or.inl rfl)
          (isCoprimeQuad_symm hcop_q_8B) (isCoprimeQuad_symm hcop_q_f))
      obtain ⟨g, hg_cop, hg_val⟩ := exists_quadRingMod0_gen hq hq4
      obtain ⟨u, huq_sub, hu8Bf⟩ := quadRing_crt (Or.inl rfl) hcop_all g 1
      have hu8B : (((8 * B : ℕ) : ℤ) : QuadRing 0) ∣ u - 1 := dvd_trans (dvd_mul_right _ _) hu8Bf
      have huf : f ∣ u - 1 := dvd_trans (dvd_mul_left _ _) hu8Bf
      have hu_cop_q : Nat.Coprime u.norm q := by
        have hm := norm_mod_of_intCast_dvd_sub (Or.inl rfl) huq_sub
        have hmod : u.norm % q = g.norm % q := by
          have : ((u.norm % q : ℕ) : ℤ) = ((g.norm % q : ℕ) : ℤ) := by
            simpa [Int.ModEq, Int.natCast_emod] using hm
          exact Int.ofNat.inj this
        rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod, ← Nat.gcd_rec, Nat.gcd_comm]
        exact hg_cop
      have hu_copM : Nat.Coprime u.norm mc.M := by
        change Nat.Coprime u.norm (8 * A₀.natAbs)
        rw [hA_fac]
        have hu8B_cop := nat_coprime_norm_of_intCast_dvd_sub_unit (Or.inl rfl) hu8B (by decide)
        exact (hu8B_cop.coprime_dvd_right (dvd_mul_right 8 B)).mul_right
          ((hu_cop_q.pow_right eq_).mul_right (hu8B_cop.coprime_dvd_right (dvd_mul_left B 8)))
      have heq := hf_per u 1 hu_copM (by rw [QuadRing.norm_one]; exact Nat.coprime_one_left _) huf
      rw [mc.map_one, hrf_at_q u hu8B hu_cop_q] at heq
      -- Compute `oddPrimeFactor0Ring q u`
      have hu8 : ((8 : ℤ) : QuadRing 0) ∣ u - 1 := dvd_trans ⟨(B : ℤ), by push_cast; ring⟩ hu8B
      obtain ⟨k₁, k₂, hu_eq⟩ := dvd_sub_iff_shift.mp hu8
      have hs1 : signPrim0Ring u = 1 := by
        simp only [signPrim0Ring, hu_eq, QuadRing.one_im, zero_add]; rw [if_pos (by omega)]
      obtain ⟨t₁, t₂, hut⟩ := dvd_sub_iff_shift.mp huq_sub
      have hop : oddPrimeFactor0Ring q u = quarticMod0Ring q hq hq4 g := by
        simp only [oddPrimeFactor0Ring, dif_pos hq, dif_pos hq4, hs1, one_mul]
        rw [hut, quarticMod0Ring_periodic]
      rw [hop] at heq
      have hpow_eq1 : (quarticMod0Ring q hq hq4 g) ^ eq_ = 1 := by
        apply toComplex_injective (Or.inl rfl)
        rw [map_one]
        exact inv_eq_one.mp heq
      rcases hg_val with hg1 | hg1 <;> rw [hg1] at hpow_eq1 <;>
        (interval_cases eq_ <;> exact absurd hpow_eq1 (by decide))
    · -- Split case `q % 4 = 1`
      intro hq1
      dsimp only
      set lam := (exists_primary0_of_prime hq hq1).choose
      have hlam : lam.norm = q := (exists_primary0_of_prime hq hq1).choose_spec.1
      have hlam_p : isPrimary0 lam := (exists_primary0_of_prime hq hq1).choose_spec.2.1
      have hlam_nc : ¬ lam ∣ lam.conj := lam_not_dvd_conj0 hq hlam hlam_p
      have hlam_cop_conj : IsCoprimeQuad lam lam.conj :=
        isCoprimeQuad_of_prime_norm_not_dvd (Or.inl rfl) hq hlam hlam_nc
      -- Pick generator `g` of `(ZMod q)ˣ` so `chi4Ring g ∈ {⟨0, 1⟩, ⟨0, -1⟩}`!
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
      have hg_ord : orderOf g = q - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
          ZMod.card_units_eq_totient, Nat.totient_prime hq]
      have hchi_sq_ne : (chi4Ring hq hq1 lam hlam (g : ZMod q)) ^ 2 ≠ 1 := by
        intro hsq
        have h1 := congrArg (modPi (Or.inl rfl) hq lam hlam) hsq
        rw [map_pow, map_one, modPi_chi4Ring hq hq1 lam hlam, ← pow_mul] at h1
        have hgu : g ^ ((q - 1) / 4 * 2) = 1 := Units.ext (by simpa using h1)
        have hdvd := orderOf_dvd_of_pow_eq_one hgu
        rw [hg_ord] at hdvd
        have hq5 : 5 ≤ q := by have := hq.two_le; omega
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
      have hchi_val : chi4Ring hq hq1 lam hlam (g : ZMod q) = ⟨0, 1⟩ ∨
          chi4Ring hq hq1 lam hlam (g : ZMod q) = ⟨0, -1⟩ := by
        have hm := chi4Ring_mem_units hq hq1 lam hlam g.ne_zero
        simp only [QuadRing.unitFinset, ite_true, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h | h
        · exfalso; rw [h] at hchi_sq_ne; exact hchi_sq_ne (by decide)
        · exfalso; rw [h] at hchi_sq_ne; exact hchi_sq_ne (by decide)
        · exact Or.inl h
        · exact Or.inr h
      let gZ : ℤ := ((g : ZMod q).val : ℤ)
      have hgZ_mod : modPi (Or.inl rfl) hq lam hlam (gZ : QuadRing 0) = (g : ZMod q) := by
        rw [map_intCast]; simp [gZ]
      have hcop_lam_8B : IsCoprimeQuad lam (((8 * B : ℕ) : ℤ) : QuadRing 0) := by
        apply isCoprimeQuad_of_coprime_norm (Or.inl rfl)
        rw [hlam, QuadRing.norm_intCast (hβ := Or.inl rfl), Int.natAbs_natCast]
        refine Nat.Coprime.pow_right 2 (hq.coprime_iff_not_dvd.mpr fun hd => ?_)
        rcases hq.dvd_mul.mp hd with h8 | hB
        · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
            (hq.dvd_of_dvd_pow (show q ∣ 2 ^ 3 from h8)))
        · exact hq_nd_B hB
      constructor
      · -- `lam ∣ f`
        by_contra hnd
        have hcop_lam_f := isCoprimeQuad_of_prime_norm_not_dvd (Or.inl rfl) hq hlam hnd
        have hcop_all : IsCoprimeQuad lam ((((8 * B : ℕ) : ℤ) : QuadRing 0) * lam.conj * f) :=
          isCoprimeQuad_symm (isCoprimeQuad_mul_left (Or.inl rfl)
            (isCoprimeQuad_mul_left (Or.inl rfl) (isCoprimeQuad_symm hcop_lam_8B) (isCoprimeQuad_symm hlam_cop_conj))
            (isCoprimeQuad_symm hcop_lam_f))
        obtain ⟨u, hulam, hu_rest⟩ := quadRing_crt (Or.inl rfl) hcop_all (gZ : QuadRing 0) 1
        have hu8B : (((8 * B : ℕ) : ℤ) : QuadRing 0) ∣ u - 1 :=
          dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hu_rest
        have hulc : lam.conj ∣ u - 1 :=
          dvd_trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) hu_rest
        have huf : f ∣ u - 1 := dvd_trans (dvd_mul_left _ _) hu_rest
        have hmu : modPi (Or.inl rfl) hq lam hlam u = (g : ZMod q) := by
          obtain ⟨k, hk⟩ := hulam
          have hu_eq : u = (gZ : QuadRing 0) + lam * k := by linear_combination hk
          rw [hu_eq, map_add, map_mul, modPi_self, zero_mul, add_zero, hgZ_mod]
        have hmuc : modPi (Or.inl rfl) hq lam hlam u.conj = 1 := by
          obtain ⟨k, hk⟩ := hulc
          have hc : u.conj = 1 + lam * k.conj := by
            have h1 := congrArg QuadRing.conj hk
            have hsc : (u - 1).conj = u.conj - 1 := by apply QuadRing.ext <;> simp [QuadRing.conj]
            rw [hsc, QuadRing.conj_mul, QuadRing.conj_conj] at h1
            linear_combination h1
          rw [hc, map_add, map_mul, modPi_self, zero_mul, add_zero, map_one]
        have hu_cop_q : Nat.Coprime u.norm q := by
          refine (hq.coprime_iff_not_dvd.mpr fun hd => ?_).symm
          have h0 : modPi (Or.inl rfl) hq lam hlam u * modPi (Or.inl rfl) hq lam hlam u.conj = 0 := by
            rw [← map_mul, QuadRing.mul_conj, ← QuadRing.norm_cast_int (hβ := Or.inl rfl),
              map_intCast, Int.cast_natCast]
            exact (ZMod.natCast_eq_zero_iff u.norm q).mpr hd
          rw [hmu, hmuc, mul_one] at h0
          exact g.ne_zero h0
        have hu_copM : Nat.Coprime u.norm mc.M := by
          change Nat.Coprime u.norm (8 * A₀.natAbs)
          rw [hA_fac]
          have hu8B_cop := nat_coprime_norm_of_intCast_dvd_sub_unit (Or.inl rfl) hu8B (by decide)
          exact (hu8B_cop.coprime_dvd_right (dvd_mul_right 8 B)).mul_right
            ((hu_cop_q.pow_right eq_).mul_right (hu8B_cop.coprime_dvd_right (dvd_mul_left B 8)))
        have heq := hf_per u 1 hu_copM (by rw [QuadRing.norm_one]; exact Nat.coprime_one_left _) huf
        rw [mc.map_one, hrf_at_q u hu8B hu_cop_q] at heq
        have hop : oddPrimeFactor0Ring q u = chi4Ring hq hq1 lam hlam (g : ZMod q) := by
          simp only [oddPrimeFactor0Ring, dif_pos hq, dif_neg (by omega : ¬ q % 4 = 3), dif_pos hq1,
            quarticSplit0Ring]
          change chi4Ring hq hq1 lam hlam (modPi (Or.inl rfl) hq lam hlam u) *
              (chi4Ring hq hq1 lam hlam (modPi (Or.inl rfl) hq lam hlam u.conj)).conj = _
          rw [hmu, hmuc, chi4Ring_one, show (1 : QuadRing 0).conj = 1 by decide, mul_one]
        rw [hop] at heq
        have hpow_eq1 : (chi4Ring hq hq1 lam hlam (g : ZMod q)) ^ eq_ = 1 := by
          apply toComplex_injective (Or.inl rfl)
          rw [map_one]; exact inv_eq_one.mp heq
        rcases hchi_val with h1 | h1 <;> rw [h1] at hpow_eq1 <;>
          (interval_cases eq_ <;> exact absurd hpow_eq1 (by decide))
      · -- `lam.conj ∣ f`
        by_contra hnd
        have hlamc_norm : lam.conj.norm = q := by rw [QuadRing.norm_conj]; exact hlam
        have hcop_lamc_f := isCoprimeQuad_of_prime_norm_not_dvd (Or.inl rfl) hq hlamc_norm hnd
        have hcop_lamc_8B : IsCoprimeQuad lam.conj (((8 * B : ℕ) : ℤ) : QuadRing 0) := by
          apply isCoprimeQuad_of_coprime_norm (Or.inl rfl)
          rw [hlamc_norm, QuadRing.norm_intCast (hβ := Or.inl rfl), Int.natAbs_natCast]
          refine Nat.Coprime.pow_right 2 (hq.coprime_iff_not_dvd.mpr fun hd => ?_)
          rcases hq.dvd_mul.mp hd with h8 | hB
          · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
              (hq.dvd_of_dvd_pow (show q ∣ 2 ^ 3 from h8)))
          · exact hq_nd_B hB
        have hcop_all : IsCoprimeQuad lam.conj ((((8 * B : ℕ) : ℤ) : QuadRing 0) * lam * f) :=
          isCoprimeQuad_symm (isCoprimeQuad_mul_left (Or.inl rfl)
            (isCoprimeQuad_mul_left (Or.inl rfl) (isCoprimeQuad_symm hcop_lamc_8B) hlam_cop_conj)
            (isCoprimeQuad_symm hcop_lamc_f))
        obtain ⟨u, hulamc, hu_rest⟩ := quadRing_crt (Or.inl rfl) hcop_all (gZ : QuadRing 0) 1
        have hu8B : (((8 * B : ℕ) : ℤ) : QuadRing 0) ∣ u - 1 :=
          dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hu_rest
        have hulam : lam ∣ u - 1 :=
          dvd_trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) hu_rest
        have huf : f ∣ u - 1 := dvd_trans (dvd_mul_left _ _) hu_rest
        have hmu : modPi (Or.inl rfl) hq lam hlam u = 1 := by
          obtain ⟨k, hk⟩ := hulam
          have hu_eq : u = 1 + lam * k := by linear_combination hk
          rw [hu_eq, map_add, map_mul, modPi_self, zero_mul, add_zero, map_one]
        have hmuc : modPi (Or.inl rfl) hq lam hlam u.conj = (g : ZMod q) := by
          obtain ⟨k, hk⟩ := hulamc
          have hc : u.conj = (gZ : QuadRing 0) + lam * k.conj := by
            have h1 := congrArg QuadRing.conj hk
            have hgc : ((gZ : QuadRing 0)).conj = (gZ : QuadRing 0) := by
              apply QuadRing.ext <;> simp [QuadRing.conj]
            have hsc : (u - (gZ : QuadRing 0)).conj = u.conj - (gZ : QuadRing 0) := by
              apply QuadRing.ext <;> simp [QuadRing.conj]
            rw [hsc, QuadRing.conj_mul, QuadRing.conj_conj] at h1
            linear_combination h1
          rw [hc, map_add, map_mul, modPi_self, zero_mul, add_zero, hgZ_mod]
        have hu_cop_q : Nat.Coprime u.norm q := by
          refine (hq.coprime_iff_not_dvd.mpr fun hd => ?_).symm
          have h0 : modPi (Or.inl rfl) hq lam hlam u * modPi (Or.inl rfl) hq lam hlam u.conj = 0 := by
            rw [← map_mul, QuadRing.mul_conj, ← QuadRing.norm_cast_int (hβ := Or.inl rfl),
              map_intCast, Int.cast_natCast]
            exact (ZMod.natCast_eq_zero_iff u.norm q).mpr hd
          rw [hmu, hmuc, one_mul] at h0
          exact g.ne_zero h0
        have hu_copM : Nat.Coprime u.norm mc.M := by
          change Nat.Coprime u.norm (8 * A₀.natAbs)
          rw [hA_fac]
          have hu8B_cop := nat_coprime_norm_of_intCast_dvd_sub_unit (Or.inl rfl) hu8B (by decide)
          exact (hu8B_cop.coprime_dvd_right (dvd_mul_right 8 B)).mul_right
            ((hu_cop_q.pow_right eq_).mul_right (hu8B_cop.coprime_dvd_right (dvd_mul_left B 8)))
        have heq := hf_per u 1 hu_copM (by rw [QuadRing.norm_one]; exact Nat.coprime_one_left _) huf
        rw [mc.map_one, hrf_at_q u hu8B hu_cop_q] at heq
        have hop : oddPrimeFactor0Ring q u = (chi4Ring hq hq1 lam hlam (g : ZMod q)).conj := by
          simp only [oddPrimeFactor0Ring, dif_pos hq, dif_neg (by omega : ¬ q % 4 = 3), dif_pos hq1,
            quarticSplit0Ring]
          change chi4Ring hq hq1 lam hlam (modPi (Or.inl rfl) hq lam hlam u) *
              (chi4Ring hq hq1 lam hlam (modPi (Or.inl rfl) hq lam hlam u.conj)).conj = _
          rw [hmu, hmuc, chi4Ring_one, one_mul]
        rw [hop] at heq
        have hpow_eq1 : ((chi4Ring hq hq1 lam hlam (g : ZMod q)).conj) ^ eq_ = 1 := by
          apply toComplex_injective (Or.inl rfl)
          rw [map_one]; exact inv_eq_one.mp heq
        rcases hchi_val with h1 | h1 <;> rw [h1] at hpow_eq1 <;>
          (interval_cases eq_ <;> exact absurd hpow_eq1 (by decide))
  -- Step 3: Conclude `IsCoprimeQuad z f → Nat.Coprime z.norm mc.M`
  intro z hzf
  by_contra hnc
  obtain ⟨q, hq, hqz, hqM⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  change q ∣ 8 * A₀.natAbs at hqM
  by_cases hq2 : q = 2
  · subst hq2
    have h1 := dvd_one_add_i_of_two_dvd_norm hqz
    have hgn := hzf ⟨1, 1⟩ h1 h2_dvd
    exact absurd hgn (by decide)
  · have hqA : q ∣ A₀.natAbs := by
      rcases hq.dvd_mul.mp hqM with h8 | hA
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
          (hq.dvd_of_dvd_pow (show q ∣ 2 ^ 3 from h8))) hq2
      · exact hA
    have hmod4 : q % 4 = 1 ∨ q % 4 = 3 := by have := hq.eq_two_or_odd.resolve_left hq2; omega
    rcases hmod4 with hq1 | hq4
    · obtain ⟨hlam_f, hlamc_f⟩ := (hodd_dvd q hq hq2 hqA).2 hq1
      set lam := (exists_primary0_of_prime hq hq1).choose
      have hlam : lam.norm = q := (exists_primary0_of_prime hq hq1).choose_spec.1
      rcases dvd_split_or_conj_of_dvd_norm (Or.inl rfl) hq lam hlam hqz with h1 | h2
      · exact hq.ne_one (hlam ▸ hzf lam h1 hlam_f)
      · exact hq.ne_one ((QuadRing.norm_conj lam ▸ hlam) ▸ hzf lam.conj h2 hlamc_f)
    · have hqf := (hodd_dvd q hq hq2 hqA).1 hq4
      have hqz' := dvd_inert0_of_dvd_norm hq hq4 hqz
      have hgn := hzf ((q : ℤ) : QuadRing 0) hqz' hqf
      rw [QuadRing.norm_intCast (hβ := Or.inl rfl), Int.natAbs_natCast] at hgn
      have := hq.two_le; nlinarith

/- ==========================================================================
   Part 6C.3: Conjugation, Norm-1, and Full Ramification for `multCharB_good2` & `multCharB_bad2`
   ========================================================================== -/

private lemma unit1_conj {z : QuadRing 1} (h3 : z.norm % 3 ≠ 0) : unit1 z.conj = (unit1 z).conj := by
  symm
  refine unit1_unique (by rw [QuadRing.norm_conj]; exact unit1_norm z) ?_
  rw [QuadRing.conj_conj]
  have h1 : unit1 z * z.conj = ((unit1 z).conj * z).conj := by
    rw [QuadRing.conj_mul, QuadRing.conj_conj]
  rw [h1]
  exact isPrimary1_conj (isPrimary1_prim1 h3)

private lemma prim1_conj {z : QuadRing 1} (h3 : z.norm % 3 ≠ 0) : prim1 z.conj = (prim1 z).conj := by
  simp only [prim1, unit1_conj h3, QuadRing.conj_mul]

private lemma multCharB_good2_conj (B₀ : ℤ) (hB0 : B₀ ≠ 0) (hB0_mod4 : B₀ % 4 = 1) (z : QuadRing 1) :
    (multCharB_good2 B₀ hB0 hB0_mod4).ψ z.conj = star ((multCharB_good2 B₀ hB0 hB0_mod4).ψ z) := by
  simp only [multCharB_good2, QuadRing.norm_conj]
  by_cases hcop : Nat.Coprime z.norm (9 * B₀.natAbs)
  · rw [if_pos hcop, if_pos hcop]
    have hz3 : z.norm % 3 ≠ 0 := fun h0 => by
      have h3 : Nat.Coprime z.norm 3 := hcop.coprime_dvd_right ⟨3 * B₀.natAbs, by ring⟩
      exact Nat.prime_three.not_dvd_one (h3 ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) dvd_rfl)
    have hpz := isPrimary1_prim1 hz3
    have hpzn : (prim1 z).norm = z.norm := by
      rw [prim1, QuadRing.norm_mul (hβ := Or.inr rfl), QuadRing.norm_conj, unit1_norm, one_mul]
    rw [unit1_conj hz3, prim1_conj hz3,
      cubicNatFactor1Ring_conj B₀.natAbs (Int.natAbs_ne_zero.mpr hB0) hpz
        (hpzn ▸ hcop.coprime_dvd_right (dvd_mul_left _ _)),
      QuadRing.toComplex_conj (hβ := Or.inr rfl), QuadRing.toComplex_conj (hβ := Or.inr rfl)]
    simp only [star_mul, star_inv₀, Complex.star_def, map_intCast]
    ring
  · rw [if_neg hcop, if_neg hcop, star_zero]

private lemma multCharB_bad2_conj (B : ℤ) (hB : B ≠ 0) (z : QuadRing 1) :
    (multCharB_bad2 B hB).ψ z.conj = star ((multCharB_bad2 B hB).ψ z) := by
  simp only [multCharB_bad2, QuadRing.norm_conj]
  by_cases hcop : Nat.Coprime z.norm (36 * B.natAbs)
  · rw [if_pos hcop, if_pos hcop]
    have hz3 : z.norm % 3 ≠ 0 := fun h0 => by
      have h3 : Nat.Coprime z.norm 3 := hcop.coprime_dvd_right ⟨12 * B.natAbs, by ring⟩
      exact Nat.prime_three.not_dvd_one (h3 ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) dvd_rfl)
    have hpz := isPrimary1_prim1 hz3
    have hpzn : (prim1 z).norm = z.norm := by
      rw [prim1, QuadRing.norm_mul (hβ := Or.inr rfl), QuadRing.norm_conj, unit1_norm, one_mul]
    rw [unit1_conj hz3, prim1_conj hz3,
      cubicNatFactor1Ring_conj (4 * B.natAbs) (by have := Int.natAbs_pos.mpr hB; omega) hpz
        (hpzn ▸ hcop.coprime_dvd_right ⟨9, by ring⟩),
      QuadRing.toComplex_conj (hβ := Or.inr rfl), QuadRing.toComplex_conj (hβ := Or.inr rfl)]
    simp only [star_mul, star_inv₀, Complex.star_def, map_intCast]
    ring
  · rw [if_neg hcop, if_neg hcop, star_zero]

private lemma norm_jacobiSym_eq_one_of_coprime {a : ℤ} {b : ℕ} (_hb : b ≠ 0) (hcop : Nat.Coprime a.natAbs b) :
    ‖((jacobiSym a b : ℤ) : ℂ)‖ = 1 := by
  have hne : jacobiSym a b ≠ 0 := by
    intro h0
    have h1 := (jacobiSym.eq_zero_iff.mp h0).2
    have h2 : a.gcd b = 1 := by simpa [Int.gcd, Nat.Coprime] using hcop
    exact h1 h2
  rcases jacobiSym.trichotomy a b with h | h | h
  · exact absurd h hne
  · rw [h]; norm_num
  · rw [h]; norm_num

private lemma multCharB_good2_norm_one (B₀ : ℤ) (hB0 : B₀ ≠ 0) (hB0_mod4 : B₀ % 4 = 1) (z : QuadRing 1)
    (hcop : Nat.Coprime z.norm (multCharB_good2 B₀ hB0 hB0_mod4).M) :
    ‖(multCharB_good2 B₀ hB0 hB0_mod4).ψ z‖ = 1 := by
  simp only [multCharB_good2] at hcop ⊢
  rw [if_pos hcop, norm_mul, norm_mul, norm_inv]
  have h1 := norm_toComplex_eq_one_of_norm_eq_one (Or.inr rfl) (unit1_norm z)
  have h2 : ‖((jacobiSym (z.norm : ℤ) B₀.natAbs : ℤ) : ℂ)‖ = 1 :=
    norm_jacobiSym_eq_one_of_coprime (Int.natAbs_ne_zero.mpr hB0)
      (by simpa using hcop.coprime_dvd_right (dvd_mul_left _ _))
  have hpzn : (prim1 z).norm = z.norm := by
    rw [prim1, QuadRing.norm_mul (hβ := Or.inr rfl), QuadRing.norm_conj, unit1_norm, one_mul]
  have hcu := cubicNatFactor1Ring_mem_cubeUnits B₀.natAbs (Int.natAbs_ne_zero.mpr hB0)
    (hpzn ▸ hcop.coprime_dvd_right (dvd_mul_left _ _))
  have h3 : ‖QuadRing.toComplex (hβ := Or.inr rfl)
      (cubicNatFactor1Ring B₀.natAbs (Int.natAbs_ne_zero.mpr hB0) (prim1 z))‖ = 1 := by
    apply norm_toComplex_eq_one_of_norm_eq_one (Or.inr rfl)
    simp only [cubeUnitFinset, Finset.mem_insert, Finset.mem_singleton] at hcu
    rcases hcu with h | h | h <;> rw [h] <;> decide
  rw [h1, h2, h3]; norm_num

private lemma multCharB_bad2_norm_one (B : ℤ) (hB : B ≠ 0) (z : QuadRing 1)
    (hcop : Nat.Coprime z.norm (multCharB_bad2 B hB).M) :
    ‖(multCharB_bad2 B hB).ψ z‖ = 1 := by
  simp only [multCharB_bad2] at hcop ⊢
  rw [if_pos hcop, norm_mul, norm_mul, norm_inv]
  have h1 := norm_toComplex_eq_one_of_norm_eq_one (Or.inr rfl) (unit1_norm z)
  have hzn0 : z.norm ≠ 0 := by
    intro h0; rw [h0, Nat.coprime_zero_left] at hcop
    have := Int.natAbs_pos.mpr hB; omega
  have h2 : ‖((jacobiSym B z.norm : ℤ) : ℂ)‖ = 1 :=
    norm_jacobiSym_eq_one_of_coprime hzn0 (hcop.coprime_dvd_right (dvd_mul_left _ _)).symm
  have hpzn : (prim1 z).norm = z.norm := by
    rw [prim1, QuadRing.norm_mul (hβ := Or.inr rfl), QuadRing.norm_conj, unit1_norm, one_mul]
  have hcu := cubicNatFactor1Ring_mem_cubeUnits (4 * B.natAbs) (by have := Int.natAbs_pos.mpr hB; omega)
    (hpzn ▸ hcop.coprime_dvd_right ⟨9, by ring⟩)
  have h3 : ‖QuadRing.toComplex (hβ := Or.inr rfl)
      (cubicNatFactor1Ring (4 * B.natAbs) (by have := Int.natAbs_pos.mpr hB; omega) (prim1 z))‖ = 1 := by
    apply norm_toComplex_eq_one_of_norm_eq_one (Or.inr rfl)
    simp only [cubeUnitFinset, Finset.mem_insert, Finset.mem_singleton] at hcu
    rcases hcu with h | h | h <;> rw [h] <;> decide
  rw [h1, h2, h3]; norm_num

private lemma dvd_one_add_omega_of_three_dvd_norm {z : QuadRing 1} (h : 3 ∣ z.norm) :
    (⟨1, 1⟩ : QuadRing 1) ∣ z := by
  have hz : z.re ^ 2 + z.re * z.im + z.im ^ 2 = (z.norm : ℤ) := by
    rw [QuadRing.norm_cast_int (hβ := Or.inr rfl)]; simp [QuadRing.normZ, qForm]
  have hpar : (z.im - z.re) % 3 = 0 := by
    obtain ⟨k, hk⟩ := h
    have h3 : (z.im - z.re) ^ 2 + 3 * z.re * z.im = 3 * (k : ℤ) := by
      have : (z.im - z.re) ^ 2 + 3 * z.re * z.im = z.re ^ 2 + z.re * z.im + z.im ^ 2 := by ring
      rw [this, hz, hk]; push_cast; ring
    have hsq : ∀ t : ℤ, t ^ 2 % 3 = 0 → t % 3 = 0 := fun t ht => by
      have : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
      rcases this with h0 | h1 | h2
      · exact h0
      · exfalso
        have h3t : t = 3 * (t / 3) + 1 := by omega
        rw [h3t] at ht; ring_nf at ht; omega
      · exfalso
        have h3t : t = 3 * (t / 3) + 2 := by omega
        rw [h3t] at ht; ring_nf at ht; omega
    have hmod3 : (z.im - z.re) ^ 2 % 3 = 0 := by
      have : (z.im - z.re) ^ 2 = 3 * ((k : ℤ) - z.re * z.im) := by linarith
      rw [this]; omega
    exact hsq (z.im - z.re) hmod3
  refine ⟨⟨(2 * z.re + z.im) / 3, (z.im - z.re) / 3⟩, ?_⟩
  apply QuadRing.ext <;> simp [QuadRing.mul_re, QuadRing.mul_im] <;> omega

private lemma dvd_inert1_of_dvd_norm {q : ℕ} (hq : q.Prime) (hq3 : q % 3 = 2)
    {z : QuadRing 1} (h : q ∣ z.norm) : ((q : ℤ) : QuadRing 1) ∣ z := by
  have : Fact q.Prime := ⟨hq⟩
  have hnorm0 : (z.norm : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff z.norm q).mpr h
  have hmul : QuadRingMod.ofQuadRing 1 q z * QuadRingMod.ofQuadRing 1 q z.conj = 0 := by
    rw [← map_mul, QuadRing.mul_conj, ← QuadRing.norm_cast_int (hβ := Or.inr rfl)]
    apply QuadRingMod.ext
    · simp [QuadRingMod.ofQuadRing, hnorm0]
    · simp [QuadRingMod.ofQuadRing]
  have hz0 : QuadRingMod.ofQuadRing 1 q z = 0 := by
    rcases quadRingMod1_noZeroDiv hq hq3 hmul with h1 | h2
    · exact h1
    · have hre := congrArg QuadRingMod.re h2
      have him := congrArg QuadRingMod.im h2
      simp only [QuadRingMod.ofQuadRing, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        QuadRing.conj, QuadRingMod.zero_re, QuadRingMod.zero_im, Int.cast_add, Int.cast_neg,
        neg_eq_zero, Nat.cast_one, one_mul] at hre him
      rw [him, add_zero] at hre
      exact QuadRingMod.ext hre him
  have hre : (q : ℤ) ∣ z.re := (ZMod.intCast_zmod_eq_zero_iff_dvd z.re q).mp (congrArg QuadRingMod.re hz0)
  have him : (q : ℤ) ∣ z.im := (ZMod.intCast_zmod_eq_zero_iff_dvd z.im q).mp (congrArg QuadRingMod.im hz0)
  obtain ⟨a, ha⟩ := hre; obtain ⟨b, hb⟩ := him
  refine ⟨⟨a, b⟩, ?_⟩
  apply QuadRing.ext <;> simp [QuadRing.mul_re, QuadRing.mul_im, ha, hb]

private lemma neg_one_pow_mul_omega_ne_one {e : ℕ} (he1 : 1 ≤ e) (he5 : e ≤ 5) {c : QuadRing 1}
    (hc : c = omega1 ∨ c = omega1 ^ 2) :
    ((-1 : ℂ) ^ e) * QuadRing.toComplex (hβ := Or.inr rfl) (c ^ e) ≠ 1 := by
  have hsqrt : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h_im_ne : ∀ w : QuadRing 1, w = omega1 ∨ w = omega1 ^ 2 →
      (QuadRing.toComplex (hβ := Or.inr rfl) w).im ≠ 0 := by
    intro w hw
    rcases hw with rfl | rfl
    · have him : (QuadRing.toComplex (hβ := Or.inr rfl) omega1).im = Real.sqrt 3 / 2 := by
        simp [QuadRing.toComplex, iotaC, omega1, discBeta]
      rw [him]; linarith
    · rw [show omega1 ^ 2 = (⟨0, -1⟩ : QuadRing 1) by decide]
      have him : (QuadRing.toComplex (hβ := Or.inr rfl) ⟨0, -1⟩).im = -(Real.sqrt 3 / 2) := by
        simp [QuadRing.toComplex, iotaC, discBeta]
      rw [him]; linarith
  have h_ne1_of_im : ∀ (s : ℂ) (w : QuadRing 1), s = 1 ∨ s = -1 →
      (w = omega1 ∨ w = omega1 ^ 2) → s * QuadRing.toComplex (hβ := Or.inr rfl) w ≠ 1 := by
    intro s w hs hw h
    have hi := congrArg Complex.im h
    rcases hs with rfl | rfl
    · rw [one_mul, Complex.one_im] at hi; exact h_im_ne w hw hi
    · rw [neg_one_mul, Complex.neg_im, Complex.one_im, neg_eq_zero] at hi; exact h_im_ne w hw hi
  rcases hc with rfl | rfl <;> interval_cases e
  · rw [pow_one, pow_one]; exact h_ne1_of_im (-1) omega1 (Or.inr rfl) (Or.inl rfl)
  · rw [show (-1 : ℂ) ^ 2 = 1 by norm_num]; exact h_ne1_of_im 1 (omega1 ^ 2) (Or.inl rfl) (Or.inr rfl)
  · rw [show omega1 ^ 3 = 1 by decide, map_one]; norm_num
  · rw [show (-1 : ℂ) ^ 4 = 1 by norm_num, show omega1 ^ 4 = omega1 by decide]
    exact h_ne1_of_im 1 omega1 (Or.inl rfl) (Or.inl rfl)
  · rw [show (-1 : ℂ) ^ 5 = -1 by norm_num, show omega1 ^ 5 = omega1 ^ 2 by decide]
    exact h_ne1_of_im (-1) (omega1 ^ 2) (Or.inr rfl) (Or.inr rfl)
  · rw [pow_one, pow_one]; exact h_ne1_of_im (-1) (omega1 ^ 2) (Or.inr rfl) (Or.inr rfl)
  · rw [show (-1 : ℂ) ^ 2 = 1 by norm_num, show (omega1 ^ 2) ^ 2 = omega1 by decide]
    exact h_ne1_of_im 1 omega1 (Or.inl rfl) (Or.inl rfl)
  · rw [show (omega1 ^ 2) ^ 3 = 1 by decide, map_one]; norm_num
  · rw [show (-1 : ℂ) ^ 4 = 1 by norm_num, show (omega1 ^ 2) ^ 4 = omega1 ^ 2 by decide]
    exact h_ne1_of_im 1 (omega1 ^ 2) (Or.inl rfl) (Or.inr rfl)
  · rw [show (-1 : ℂ) ^ 5 = -1 by norm_num, show (omega1 ^ 2) ^ 5 = omega1 by decide]
    exact h_ne1_of_im (-1) omega1 (Or.inr rfl) (Or.inl rfl)

private lemma multCharB_good2_hram (B₀ : ℤ) (hB0 : B₀ ≠ 0) (hB0_mod4 : B₀ % 4 = 1)
    (hB0_pf : ∀ p : ℕ, p.Prime → ¬ (p ^ 6 ∣ B₀.natAbs)) :
    let mc := multCharB_good2 B₀ hB0 hB0_mod4
    ∀ f : QuadRing 1, f ≠ 0 → f ∣ ((mc.M : ℤ) : QuadRing 1) →
      (∀ z w : QuadRing 1, Nat.Coprime z.norm mc.M → Nat.Coprime w.norm mc.M →
        f ∣ z - w → mc.ψ z = mc.ψ w) →
      ∀ z : QuadRing 1, IsCoprimeQuad z f → Nat.Coprime z.norm mc.M := by
  intro mc f _hf_ne _hf_dvd hf_per
  -- Step 1: `⟨1, 1⟩ ∣ f` (the prime above 3, norm 3)
  have h3_dvd : (⟨1, 1⟩ : QuadRing 1) ∣ f := by
    by_contra hnd
    have hf3 : f.norm % 3 ≠ 0 := fun h0 => hnd (dvd_one_add_omega_of_three_dvd_norm (Nat.dvd_of_mod_eq_zero h0))
    set h3 := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hB0) 3 (by norm_num)
    set e3 := h3.choose
    set Bno3 := h3.choose_spec.choose
    have hfac3 : B₀.natAbs = 3 ^ e3 * Bno3 := h3.choose_spec.choose_spec.2
    have hBno3_nd : ¬ (3 ∣ Bno3) := h3.choose_spec.choose_spec.1
    have hcop9 : IsCoprimeQuad ((9 : ℤ) : QuadRing 1) (((Bno3 : ℤ) : QuadRing 1) * f) := by
      apply isCoprimeQuad_of_coprime_norm (Or.inr rfl)
      rw [QuadRing.norm_mul (hβ := Or.inr rfl), QuadRing.norm_intCast (hβ := Or.inr rfl),
        QuadRing.norm_intCast (hβ := Or.inr rfl)]
      have h9 : (9 : ℤ).natAbs ^ 2 = 3 ^ 4 := by decide
      rw [h9]
      refine Nat.Coprime.pow_left 4 (Nat.prime_three.coprime_iff_not_dvd.mpr fun h3d => ?_)
      rcases Nat.prime_three.dvd_mul.mp h3d with hB | hf'
      · exact hBno3_nd (Nat.prime_three.dvd_of_dvd_pow (by simpa using hB))
      · exact hf3 (Nat.mod_eq_zero_of_dvd hf')
    obtain ⟨v, hv9, hvBf⟩ := quadRing_crt (Or.inr rfl) hcop9 1 (-1)
    have hvB : ((Bno3 : ℤ) : QuadRing 1) ∣ v - (-1) := dvd_trans (dvd_mul_right _ _) hvBf
    have hvf : f ∣ v - (-1) := dvd_trans (dvd_mul_left _ _) hvBf
    have hv_cop9 := nat_coprime_norm_of_intCast_dvd_sub_unit (Or.inr rfl) hv9 (by decide)
    have hv_copB := nat_coprime_norm_of_intCast_dvd_sub_unit (Or.inr rfl) hvB (by decide)
    have hv_copM : Nat.Coprime v.norm (9 * B₀.natAbs) := by
      rw [hfac3, ← mul_assoc]
      have h3v : Nat.Coprime v.norm 3 := hv_cop9.coprime_dvd_right (by decide : 3 ∣ 9)
      exact (hv_cop9.mul_right (h3v.pow_right e3)).mul_right hv_copB
    have hn1_copM : Nat.Coprime (-1 : QuadRing 1).norm mc.M := by
      rw [show (-1 : QuadRing 1).norm = 1 by decide]; exact Nat.coprime_one_left _
    have heq := hf_per v (-1) hv_copM hn1_copM hvf
    have hψn1 : mc.ψ (-1) = -1 := by
      have hu := mc.unit_compat (-1) (by decide)
      rw [map_neg, map_one] at hu; linear_combination -hu
    -- Compute `mc.ψ v = 1`!
    obtain ⟨k₁, k₂, hv_eq⟩ := dvd_sub_iff_shift.mp hv9
    have hvp : isPrimary1 v := ⟨by rw [hv_eq]; simp; omega, by rw [hv_eq]; simp; omega⟩
    have hv_mod9 : (v.norm : ℤ) % 9 = 1 := by
      have := norm_mod_of_intCast_dvd_sub (Or.inr rfl) hv9
      rw [show (1 : QuadRing 1).norm = 1 by decide] at this; simpa [Int.ModEq] using this
    have hv_modBno3 : (v.norm : ℤ) ≡ 1 [ZMOD (Bno3 : ℤ)] := by
      have := norm_mod_of_intCast_dvd_sub (Or.inr rfl) hvB
      rwa [show (-1 : QuadRing 1).norm = 1 by decide] at this
    have hjac1 : jacobiSym (v.norm : ℤ) B₀.natAbs = 1 := by
      have : NeZero Bno3 := ⟨fun h0 => (Int.natAbs_ne_zero.mpr hB0) (by rw [hfac3, h0, mul_zero])⟩
      rw [hfac3, jacobiSym.mul_right, jacobiSym.pow_right]
      have h3j : jacobiSym (v.norm : ℤ) 3 = 1 := by
        rw [jacobiSym.mod_left (v.norm : ℤ) 3, Nat.cast_ofNat]
        have : (v.norm : ℤ) % 3 = 1 := by omega
        rw [this]; exact jacobiSym.one_left 3
      have hBj : jacobiSym (v.norm : ℤ) Bno3 = 1 := by
        rw [jacobiSym.mod_left' hv_modBno3, jacobiSym.one_left]
      rw [h3j, one_pow, hBj, one_mul]
    have hcub1 : cubicNatFactor1Ring B₀.natAbs (Int.natAbs_ne_zero.mpr hB0) v = 1 := by
      dsimp only [cubicNatFactor1Ring]
      change (threePrim1Ring v) ^ e3 * (Bno3.primeFactorsList.map (fun q => nonThreePrimeFactor1Ring q v)).prod = 1
      have ht1 : threePrim1Ring v = 1 := by
        simp only [threePrim1Ring, hv_eq, QuadRing.one_im, zero_add, Nat.cast_ofNat]
        rw [show (9 * k₂ / 3 % 3).toNat = 0 by omega, pow_zero]
      rw [ht1, one_pow, one_mul]
      refine List.prod_eq_one fun x hx => ?_
      obtain ⟨q, hqm, rfl⟩ := List.mem_map.mp hx
      have hq : q.Prime := Nat.prime_of_mem_primeFactorsList hqm
      have hqd : q ∣ Bno3 := Nat.dvd_of_mem_primeFactorsList hqm
      have hq3 : q ≠ 3 := fun h3' => hBno3_nd (h3' ▸ hqd)
      obtain ⟨c, hc⟩ := hqd
      have hvq : ((q : ℤ) : QuadRing 1) ∣ v - (-1) := dvd_trans ⟨(c : ℤ), by rw [hc]; push_cast; rfl⟩ hvB
      obtain ⟨t₁, t₂, hvt⟩ := dvd_sub_iff_shift.mp hvq
      rw [hvt, nonThreePrimeFactor1Ring_periodic hq hq3]
      simpa using nonThreePrimeFactor1Ring_intCast hq hq3 (by simp : Nat.Coprime (-1 : ℤ).natAbs q)
    have hψv : mc.ψ v = 1 := by
      simp only [mc, multCharB_good2, if_pos hv_copM, unit1_of_isPrimary1 hvp, prim1_of_isPrimary1 hvp,
        hjac1, hcub1]
      simp
    rw [hψv, hψn1] at heq
    norm_num at heq
  -- Step 2: Every prime `q ∣ B₀.natAbs` with `q ≠ 3` (hence `q ≥ 5`) divides `f`!
  have hq_dvd_f : ∀ (q : ℕ) (hq : q.Prime), q ≠ 3 → q ∣ B₀.natAbs →
      (q % 3 = 2 → ((q : ℤ) : QuadRing 1) ∣ f) ∧
      (∀ hq1 : q % 3 = 1,
        let lam := (exists_primary1_of_prime hq hq1).choose
        lam ∣ f ∧ lam.conj ∣ f) := by
    intro q hq hq3ne hqB
    have : Fact q.Prime := ⟨hq⟩
    have hq2 : q ≠ 2 := by
      intro h2; subst h2
      have hodd : B₀.natAbs % 2 = 1 := by omega
      obtain ⟨c, hc⟩ := hqB; omega
    set hq_ex := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hB0) q hq.ne_one
    set eq_ := hq_ex.choose
    set B' := hq_ex.choose_spec.choose
    have hq_nd_B' : ¬ (q ∣ B') := hq_ex.choose_spec.choose_spec.1
    have hB_fac : B₀.natAbs = q ^ eq_ * B' := hq_ex.choose_spec.choose_spec.2
    have heq_pos : 1 ≤ eq_ := by
      by_contra h0; have he0 : eq_ = 0 := by omega
      rw [he0, pow_zero, one_mul] at hB_fac; exact hq_nd_B' (hB_fac ▸ hqB)
    have heq_le : eq_ ≤ 5 := by
      by_contra h6; exact hB0_pf q hq (dvd_trans (pow_dvd_pow q (by omega : 6 ≤ eq_)) ⟨B', hB_fac⟩)
    set h3_ex := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hB0) 3 (by norm_num)
    set e3 := h3_ex.choose
    set Bno3 := h3_ex.choose_spec.choose
    have hBno3_fac : B₀.natAbs = 3 ^ e3 * Bno3 := h3_ex.choose_spec.choose_spec.2
    have hBno3_nd : ¬ (3 ∣ Bno3) := h3_ex.choose_spec.choose_spec.1
    have hBno3_ne : Bno3 ≠ 0 := fun h0 => (Int.natAbs_ne_zero.mpr hB0) (by rw [hBno3_fac, h0, mul_zero])
    have hq_count : Bno3.primeFactorsList.count q = eq_ := by
      rw [Nat.primeFactorsList_count_eq, Nat.factorization_def Bno3 hq]
      have h1 : padicValNat q B₀.natAbs = eq_ := by
        rw [hB_fac, padicValNat.mul (pow_ne_zero eq_ hq.ne_zero)
          (fun h0 => (Int.natAbs_ne_zero.mpr hB0) (by rw [hB_fac, h0, mul_zero])),
          padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hq_nd_B', add_zero]
      have h2 : padicValNat q B₀.natAbs = padicValNat q Bno3 := by
        rw [hBno3_fac, padicValNat.mul (pow_ne_zero e3 (by norm_num)) hBno3_ne,
          padicValNat.eq_zero_of_not_dvd (fun hd => hq3ne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp
            (hq.dvd_of_dvd_pow hd))), zero_add]
      omega
    -- Helper: if `u ≡ 1 mod (9 * B')` and `Nat.Coprime u.norm q`, evaluate `mc.ψ u`!
    have hψ_at_q : ∀ u : QuadRing 1, (((9 * B' : ℕ) : ℤ) : QuadRing 1) ∣ u - 1 → Nat.Coprime u.norm q →
        mc.ψ u = ((jacobiSym (u.norm : ℤ) q : ℤ) : ℂ) ^ eq_ *
          QuadRing.toComplex (hβ := Or.inr rfl) ((nonThreePrimeFactor1Ring q u) ^ eq_) := by
      intro u hu9B huq
      have hu9 : ((9 : ℤ) : QuadRing 1) ∣ u - 1 := dvd_trans ⟨(B' : ℤ), by push_cast; ring⟩ hu9B
      have huB' : ((B' : ℤ) : QuadRing 1) ∣ u - 1 := dvd_trans ⟨(9 : ℤ), by push_cast; ring⟩ hu9B
      obtain ⟨k₁, k₂, hu_eq⟩ := dvd_sub_iff_shift.mp hu9
      have hup : isPrimary1 u := ⟨by rw [hu_eq]; simp; omega, by rw [hu_eq]; simp; omega⟩
      have hu_cop9B := nat_coprime_norm_of_intCast_dvd_sub_unit (Or.inr rfl) hu9B (by decide)
      have hu_copM : Nat.Coprime u.norm (9 * B₀.natAbs) := by
        rw [hB_fac]
        exact (hu_cop9B.coprime_dvd_right (dvd_mul_right 9 B')).mul_right
          ((huq.pow_right eq_).mul_right (hu_cop9B.coprime_dvd_right (dvd_mul_left B' 9)))
      simp only [mc, multCharB_good2, if_pos hu_copM, unit1_of_isPrimary1 hup, prim1_of_isPrimary1 hup,
        map_one, inv_one, one_mul]
      have hjac : jacobiSym (u.norm : ℤ) B₀.natAbs = (jacobiSym (u.norm : ℤ) q) ^ eq_ := by
        have : NeZero B' := ⟨fun h0 => (Int.natAbs_ne_zero.mpr hB0) (by rw [hB_fac, h0, mul_zero])⟩
        rw [hB_fac, jacobiSym.mul_right, jacobiSym.pow_right]
        have hB'j : jacobiSym (u.norm : ℤ) B' = 1 := by
          have hm := norm_mod_of_intCast_dvd_sub (Or.inr rfl) huB'
          rw [show (1 : QuadRing 1).norm = 1 by decide] at hm
          rw [jacobiSym.mod_left' hm, Nat.cast_one, jacobiSym.one_left]
        rw [hB'j, mul_one]
      have hcub : cubicNatFactor1Ring B₀.natAbs (Int.natAbs_ne_zero.mpr hB0) u =
          (nonThreePrimeFactor1Ring q u) ^ eq_ := by
        dsimp only [cubicNatFactor1Ring]
        change (threePrim1Ring u) ^ e3 * (Bno3.primeFactorsList.map (fun r => nonThreePrimeFactor1Ring r u)).prod =
          (nonThreePrimeFactor1Ring q u) ^ eq_
        have ht1 : threePrim1Ring u = 1 := by
          simp only [threePrim1Ring, hu_eq, QuadRing.one_im, zero_add, Nat.cast_ofNat]
          rw [show (9 * k₂ / 3 % 3).toNat = 0 by omega, pow_zero]
        rw [ht1, one_pow, one_mul]
        have hother : ∀ r ∈ Bno3.primeFactorsList, r ≠ q → nonThreePrimeFactor1Ring r u = 1 := by
          intro r hrm hrq
          have hr : r.Prime := Nat.prime_of_mem_primeFactorsList hrm
          have hr3 : r ≠ 3 := fun h3' => hBno3_nd (h3' ▸ Nat.dvd_of_mem_primeFactorsList hrm)
          have hr_dvd_B' : r ∣ B' := by
            have hrB0 : r ∣ B₀.natAbs := dvd_trans (Nat.dvd_of_mem_primeFactorsList hrm)
              ⟨3 ^ e3, by rw [mul_comm]; exact hBno3_fac⟩
            rw [hB_fac] at hrB0
            rcases hr.dvd_mul.mp hrB0 with hqp | hB'd
            · exact absurd ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hqp)) hrq
            · exact hB'd
          obtain ⟨c, hc⟩ := hr_dvd_B'
          have hur : ((r : ℤ) : QuadRing 1) ∣ u - 1 := dvd_trans ⟨(c : ℤ), by rw [hc]; push_cast; rfl⟩ huB'
          obtain ⟨t₁, t₂, hut⟩ := dvd_sub_iff_shift.mp hur
          rw [hut, nonThreePrimeFactor1Ring_periodic hr hr3]
          simpa using nonThreePrimeFactor1Ring_intCast hr hr3 (by simp : Nat.Coprime (1 : ℤ).natAbs r)
        have hprod_eq : ∀ L : List ℕ, (∀ r ∈ L, r ≠ q → nonThreePrimeFactor1Ring r u = 1) →
            (L.map (fun r => nonThreePrimeFactor1Ring r u)).prod = (nonThreePrimeFactor1Ring q u) ^ (L.count q) := by
          intro L
          induction L with
          | nil => intro _; simp
          | cons r rs ih =>
            intro hL
            simp only [List.map_cons, List.prod_cons, List.count_cons]
            by_cases hrq : r = q
            · subst hrq
              rw [beq_self_eq_true, if_pos rfl, pow_succ, mul_comm,
                ih (fun s hs hsq => hL s (by simp [hs]) hsq)]
            · rw [beq_eq_false_iff_ne.mpr hrq, if_neg (by simp), add_zero, hL r (by simp) hrq, one_mul,
                ih (fun s hs hsq => hL s (by simp [hs]) hsq)]
        rw [hprod_eq Bno3.primeFactorsList hother, hq_count]
      rw [hjac, hcub]; push_cast; rfl
    constructor
    · -- Inert `q % 3 = 2` (`q ≥ 5`)
      intro hq3
      by_contra hnd
      have hcop_q_f := isCoprimeQuad_of_inert_not_dvd (Or.inr rfl) hq (inert1_of_prime hq3) hnd
      have hcop_q_9B : IsCoprimeQuad ((q : ℤ) : QuadRing 1) (((9 * B' : ℕ) : ℤ) : QuadRing 1) := by
        apply isCoprimeQuad_of_coprime_norm (Or.inr rfl)
        rw [QuadRing.norm_intCast (hβ := Or.inr rfl), QuadRing.norm_intCast (hβ := Or.inr rfl)]
        simp only [Int.natAbs_natCast]
        refine Nat.Coprime.pow_left 2 (Nat.Coprime.pow_right 2 (hq.coprime_iff_not_dvd.mpr fun hd => ?_))
        rcases hq.dvd_mul.mp hd with h9 | hB'd
        · exact hq3ne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp
            (hq.dvd_of_dvd_pow (show q ∣ 3 ^ 2 from h9)))
        · exact hq_nd_B' hB'd
      have hcop_all : IsCoprimeQuad ((q : ℤ) : QuadRing 1) ((((9 * B' : ℕ) : ℤ) : QuadRing 1) * f) :=
        isCoprimeQuad_symm (isCoprimeQuad_mul_left (Or.inr rfl)
          (isCoprimeQuad_symm hcop_q_9B) (isCoprimeQuad_symm hcop_q_f))
      obtain ⟨g, hg_cop, hg_jac, hg_cub⟩ := exists_quadRingMod1_gen hq hq3 hq2
      obtain ⟨u, huq_sub, hu_rest⟩ := quadRing_crt (Or.inr rfl) hcop_all g 1
      have hu9B : (((9 * B' : ℕ) : ℤ) : QuadRing 1) ∣ u - 1 := dvd_trans (dvd_mul_right _ _) hu_rest
      have huf : f ∣ u - 1 := dvd_trans (dvd_mul_left _ _) hu_rest
      have hm_q := norm_mod_of_intCast_dvd_sub (Or.inr rfl) huq_sub
      have hu_cop_q : Nat.Coprime u.norm q := by
        have hmod : u.norm % q = g.norm % q := by
          have : ((u.norm % q : ℕ) : ℤ) = ((g.norm % q : ℕ) : ℤ) := by
            simpa [Int.ModEq, Int.natCast_emod] using hm_q
          exact Int.ofNat.inj this
        rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod, ← Nat.gcd_rec, Nat.gcd_comm]
        exact hg_cop
      have hu_copM : Nat.Coprime u.norm (9 * B₀.natAbs) := by
        rw [hB_fac]
        have hu9B_cop := nat_coprime_norm_of_intCast_dvd_sub_unit (Or.inr rfl) hu9B (by decide)
        exact (hu9B_cop.coprime_dvd_right (dvd_mul_right 9 B')).mul_right
          ((hu_cop_q.pow_right eq_).mul_right (hu9B_cop.coprime_dvd_right (dvd_mul_left B' 9)))
      have heq := hf_per u 1 hu_copM (by rw [QuadRing.norm_one]; exact Nat.coprime_one_left _) huf
      rw [mc.map_one, hψ_at_q u hu9B hu_cop_q] at heq
      have hjac_u : jacobiSym (u.norm : ℤ) q = -1 := by
        rw [jacobiSym.mod_left' hm_q, hg_jac]
      obtain ⟨t₁, t₂, hut⟩ := dvd_sub_iff_shift.mp huq_sub
      have hcub_u : nonThreePrimeFactor1Ring q u = cubicMod1Ring q hq hq3 g := by
        simp only [nonThreePrimeFactor1Ring, dif_pos hq, dif_pos hq3, hut, cubicMod1Ring_periodic]
      rw [hjac_u, hcub_u] at heq
      exact neg_one_pow_mul_omega_ne_one heq_pos heq_le hg_cub (by simpa using heq)
    · -- Split `q % 3 = 1`
      intro hq1
      dsimp only
      set lam := (exists_primary1_of_prime hq hq1).choose
      have hlam : lam.norm = q := (exists_primary1_of_prime hq hq1).choose_spec.1
      have hlam_p : isPrimary1 lam := (exists_primary1_of_prime hq hq1).choose_spec.2.1
      have hlam_nc : ¬ lam ∣ lam.conj := lam_not_dvd_conj1 hq hlam hlam_p
      have hlam_cop_conj : IsCoprimeQuad lam lam.conj :=
        isCoprimeQuad_of_prime_norm_not_dvd (Or.inr rfl) hq hlam hlam_nc
      -- Pick generator `g` of `(ZMod q)ˣ`: `legendreSym q g = -1` AND `chi3Ring g ∈ {omega1, omega1^2}`!
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
      have hg_ord : orderOf g = q - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
          ZMod.card_units_eq_totient, Nat.totient_prime hq]
      have hq7 : 7 ≤ q := by rcases hq.odd_of_ne_two hq2 with ⟨k, hk⟩; have := hq.two_le; omega
      let gZ : ℤ := ((g : ZMod q).val : ℤ)
      have hgZ_mod : modPi (Or.inr rfl) hq lam hlam (gZ : QuadRing 1) = (g : ZMod q) := by
        rw [map_intCast]; simp [gZ]
      have hg_jac : jacobiSym gZ q = -1 := by
        rw [← jacobiSym.legendreSym.to_jacobiSym]
        refine (legendreSym.eq_neg_one_iff q).mpr ?_
        rintro ⟨a, ha⟩
        have ha' : (g : ZMod q) = a ^ 2 := by simpa [gZ, sq] using ha
        have ha0 : a ≠ 0 := fun h0 => g.ne_zero (by rw [ha', h0, zero_pow (by norm_num)])
        have h2q : 2 ∣ q - 1 := by rcases hq.odd_of_ne_two hq2 with ⟨k, hk⟩; exact ⟨k, by omega⟩
        have hgu : g ^ ((q - 1) / 2) = 1 := Units.ext <| by
          simp only [Units.val_pow_eq_pow_val, Units.val_one, ha', ← pow_mul, Nat.mul_div_cancel' h2q]
          exact ZMod.pow_card_sub_one_eq_one ha0
        have hle := Nat.le_of_dvd (by omega) (hg_ord ▸ orderOf_dvd_of_pow_eq_one hgu)
        omega
      have hchi_ne1 : chi3Ring hq hq1 lam hlam (g : ZMod q) ≠ 1 := by
        intro h1
        have h2 := congrArg (modPi (Or.inr rfl) hq lam hlam) h1
        rw [map_one, modPi_chi3Ring hq hq1 lam hlam] at h2
        have hgu : g ^ ((q - 1) / 3) = 1 := Units.ext (by simpa using h2)
        have hle := Nat.le_of_dvd (by omega) (hg_ord ▸ orderOf_dvd_of_pow_eq_one hgu)
        omega
      have hchi_val : chi3Ring hq hq1 lam hlam (g : ZMod q) = omega1 ∨
          chi3Ring hq hq1 lam hlam (g : ZMod q) = omega1 ^ 2 := by
        have hm := chi3Ring_mem_cubeUnits hq hq1 lam hlam g.ne_zero
        simp only [cubeUnitFinset, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact absurd h hchi_ne1
        · exact Or.inl h
        · exact Or.inr (by rw [h]; decide)
      have hcop_lam_9B : IsCoprimeQuad lam (((9 * B' : ℕ) : ℤ) : QuadRing 1) := by
        apply isCoprimeQuad_of_coprime_norm (Or.inr rfl)
        rw [hlam, QuadRing.norm_intCast (hβ := Or.inr rfl), Int.natAbs_natCast]
        refine Nat.Coprime.pow_right 2 (hq.coprime_iff_not_dvd.mpr fun hd => ?_)
        rcases hq.dvd_mul.mp hd with h9 | hB'd
        · exact hq3ne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp
            (hq.dvd_of_dvd_pow (show q ∣ 3 ^ 2 from h9)))
        · exact hq_nd_B' hB'd
      constructor
      · -- `lam ∣ f`
        by_contra hnd
        have hcop_lam_f := isCoprimeQuad_of_prime_norm_not_dvd (Or.inr rfl) hq hlam hnd
        have hcop_all : IsCoprimeQuad lam ((((9 * B' : ℕ) : ℤ) : QuadRing 1) * lam.conj * f) :=
          isCoprimeQuad_symm (isCoprimeQuad_mul_left (Or.inr rfl)
            (isCoprimeQuad_mul_left (Or.inr rfl) (isCoprimeQuad_symm hcop_lam_9B) (isCoprimeQuad_symm hlam_cop_conj))
            (isCoprimeQuad_symm hcop_lam_f))
        obtain ⟨u, hulam, hu_rest⟩ := quadRing_crt (Or.inr rfl) hcop_all (gZ : QuadRing 1) 1
        have hu9B : (((9 * B' : ℕ) : ℤ) : QuadRing 1) ∣ u - 1 :=
          dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hu_rest
        have hulc : lam.conj ∣ u - 1 := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) hu_rest
        have huf : f ∣ u - 1 := dvd_trans (dvd_mul_left _ _) hu_rest
        have hmu : modPi (Or.inr rfl) hq lam hlam u = (g : ZMod q) := by
          obtain ⟨k, hk⟩ := hulam
          have hu_eq : u = (gZ : QuadRing 1) + lam * k := by linear_combination hk
          rw [hu_eq, map_add, map_mul, modPi_self, zero_mul, add_zero, hgZ_mod]
        have hmuc : modPi (Or.inr rfl) hq lam hlam u.conj = 1 := by
          obtain ⟨k, hk⟩ := hulc
          have hc : u.conj = 1 + lam * k.conj := by
            have h1 := congrArg QuadRing.conj hk
            have hsc : (u - 1).conj = u.conj - 1 := by
              apply QuadRing.ext
              · simp [QuadRing.conj]; ring
              · simp [QuadRing.conj]
            rw [hsc, QuadRing.conj_mul, QuadRing.conj_conj] at h1
            linear_combination h1
          rw [hc, map_add, map_mul, modPi_self, zero_mul, add_zero, map_one]
        have hunorm_mod : (u.norm : ZMod q) = (g : ZMod q) := by
          have h1 : modPi (Or.inr rfl) hq lam hlam ((u.norm : ℤ) : QuadRing 1) = (g : ZMod q) := by
            rw [QuadRing.norm_cast_int (hβ := Or.inr rfl), ← QuadRing.mul_conj, map_mul, hmu, hmuc, mul_one]
          simpa using h1
        have hu_cop_q : Nat.Coprime u.norm q :=
          (hq.coprime_iff_not_dvd.mpr fun hd => g.ne_zero (by rw [← hunorm_mod, (ZMod.natCast_eq_zero_iff u.norm q).mpr hd])).symm
        have hu_copM : Nat.Coprime u.norm mc.M := by
          change Nat.Coprime u.norm (9 * B₀.natAbs)
          rw [hB_fac]
          have hu9B_cop := nat_coprime_norm_of_intCast_dvd_sub_unit (Or.inr rfl) hu9B (by decide)
          exact (hu9B_cop.coprime_dvd_right (dvd_mul_right 9 B')).mul_right
            ((hu_cop_q.pow_right eq_).mul_right (hu9B_cop.coprime_dvd_right (dvd_mul_left B' 9)))
        have heq := hf_per u 1 hu_copM (by rw [QuadRing.norm_one]; exact Nat.coprime_one_left _) huf
        rw [mc.map_one, hψ_at_q u hu9B hu_cop_q] at heq
        have hjac_u : jacobiSym (u.norm : ℤ) q = -1 := by
          have hmod : (u.norm : ℤ) ≡ gZ [ZMOD (q : ℤ)] :=
            (ZMod.intCast_eq_intCast_iff _ _ q).mp (by simpa [gZ] using hunorm_mod)
          rw [jacobiSym.mod_left' hmod, hg_jac]
        have hcub_u : nonThreePrimeFactor1Ring q u = chi3Ring hq hq1 lam hlam (g : ZMod q) := by
          simp only [nonThreePrimeFactor1Ring, dif_pos hq, dif_neg (by omega : ¬ q % 3 = 2), dif_pos hq1,
            cubicSplit1Ring]
          change chi3Ring hq hq1 lam hlam (modPi (Or.inr rfl) hq lam hlam u) *
              (chi3Ring hq hq1 lam hlam (modPi (Or.inr rfl) hq lam hlam u.conj)).conj = _
          rw [hmu, hmuc, chi3Ring_one, show (1 : QuadRing 1).conj = 1 by decide, mul_one]
        rw [hjac_u, hcub_u] at heq
        exact neg_one_pow_mul_omega_ne_one heq_pos heq_le hchi_val (by simpa using heq)
      · -- `lam.conj ∣ f`
        by_contra hnd
        have hlamc_norm : lam.conj.norm = q := by rw [QuadRing.norm_conj]; exact hlam
        have hcop_lamc_f := isCoprimeQuad_of_prime_norm_not_dvd (Or.inr rfl) hq hlamc_norm hnd
        have hcop_lamc_9B : IsCoprimeQuad lam.conj (((9 * B' : ℕ) : ℤ) : QuadRing 1) := by
          apply isCoprimeQuad_of_coprime_norm (Or.inr rfl)
          rw [hlamc_norm, QuadRing.norm_intCast (hβ := Or.inr rfl), Int.natAbs_natCast]
          refine Nat.Coprime.pow_right 2 (hq.coprime_iff_not_dvd.mpr fun hd => ?_)
          rcases hq.dvd_mul.mp hd with h9 | hB'd
          · exact hq3ne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp
              (hq.dvd_of_dvd_pow (show q ∣ 3 ^ 2 from h9)))
          · exact hq_nd_B' hB'd
        have hcop_all : IsCoprimeQuad lam.conj ((((9 * B' : ℕ) : ℤ) : QuadRing 1) * lam * f) :=
          isCoprimeQuad_symm (isCoprimeQuad_mul_left (Or.inr rfl)
            (isCoprimeQuad_mul_left (Or.inr rfl) (isCoprimeQuad_symm hcop_lamc_9B) hlam_cop_conj)
            (isCoprimeQuad_symm hcop_lamc_f))
        obtain ⟨u, hulamc, hu_rest⟩ := quadRing_crt (Or.inr rfl) hcop_all (gZ : QuadRing 1) 1
        have hu9B : (((9 * B' : ℕ) : ℤ) : QuadRing 1) ∣ u - 1 :=
          dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hu_rest
        have hulam : lam ∣ u - 1 := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) hu_rest
        have huf : f ∣ u - 1 := dvd_trans (dvd_mul_left _ _) hu_rest
        have hmu : modPi (Or.inr rfl) hq lam hlam u = 1 := by
          obtain ⟨k, hk⟩ := hulam
          have hu_eq : u = 1 + lam * k := by linear_combination hk
          rw [hu_eq, map_add, map_mul, modPi_self, zero_mul, add_zero, map_one]
        have hmuc : modPi (Or.inr rfl) hq lam hlam u.conj = (g : ZMod q) := by
          obtain ⟨k, hk⟩ := hulamc
          have hc : u.conj = (gZ : QuadRing 1) + lam * k.conj := by
            have h1 := congrArg QuadRing.conj hk
            have hsc : (u - (gZ : QuadRing 1)).conj = u.conj - (gZ : QuadRing 1) := by
              apply QuadRing.ext
              · simp [QuadRing.conj]; ring
              · simp [QuadRing.conj]
            rw [hsc, QuadRing.conj_mul, QuadRing.conj_conj] at h1
            linear_combination h1
          rw [hc, map_add, map_mul, modPi_self, zero_mul, add_zero, hgZ_mod]
        have hunorm_mod : (u.norm : ZMod q) = (g : ZMod q) := by
          have h1 : modPi (Or.inr rfl) hq lam hlam ((u.norm : ℤ) : QuadRing 1) = (g : ZMod q) := by
            rw [QuadRing.norm_cast_int (hβ := Or.inr rfl), ← QuadRing.mul_conj, map_mul, hmu, hmuc, one_mul]
          simpa using h1
        have hu_cop_q : Nat.Coprime u.norm q :=
          (hq.coprime_iff_not_dvd.mpr fun hd => g.ne_zero (by rw [← hunorm_mod, (ZMod.natCast_eq_zero_iff u.norm q).mpr hd])).symm
        have hu_copM : Nat.Coprime u.norm mc.M := by
          change Nat.Coprime u.norm (9 * B₀.natAbs)
          rw [hB_fac]
          have hu9B_cop := nat_coprime_norm_of_intCast_dvd_sub_unit (Or.inr rfl) hu9B (by decide)
          exact (hu9B_cop.coprime_dvd_right (dvd_mul_right 9 B')).mul_right
            ((hu_cop_q.pow_right eq_).mul_right (hu9B_cop.coprime_dvd_right (dvd_mul_left B' 9)))
        have heq := hf_per u 1 hu_copM (by rw [QuadRing.norm_one]; exact Nat.coprime_one_left _) huf
        rw [mc.map_one, hψ_at_q u hu9B hu_cop_q] at heq
        have hjac_u : jacobiSym (u.norm : ℤ) q = -1 := by
          have hmod : (u.norm : ℤ) ≡ gZ [ZMOD (q : ℤ)] :=
            (ZMod.intCast_eq_intCast_iff _ _ q).mp (by simpa [gZ] using hunorm_mod)
          rw [jacobiSym.mod_left' hmod, hg_jac]
        have hcub_u : nonThreePrimeFactor1Ring q u = (chi3Ring hq hq1 lam hlam (g : ZMod q)).conj := by
          simp only [nonThreePrimeFactor1Ring, dif_pos hq, dif_neg (by omega : ¬ q % 3 = 2), dif_pos hq1,
            cubicSplit1Ring]
          change chi3Ring hq hq1 lam hlam (modPi (Or.inr rfl) hq lam hlam u) *
              (chi3Ring hq hq1 lam hlam (modPi (Or.inr rfl) hq lam hlam u.conj)).conj = _
          rw [hmu, hmuc, chi3Ring_one, one_mul]
        rw [hjac_u, hcub_u] at heq
        have hconj_val : (chi3Ring hq hq1 lam hlam (g : ZMod q)).conj = omega1 ∨
            (chi3Ring hq hq1 lam hlam (g : ZMod q)).conj = omega1 ^ 2 := by
          rcases hchi_val with h | h <;> rw [h]
          · right; decide
          · left; decide
        exact neg_one_pow_mul_omega_ne_one heq_pos heq_le hconj_val (by simpa using heq)
  -- Step 3: Conclude `IsCoprimeQuad z f → Nat.Coprime z.norm mc.M`
  intro z hzf
  by_contra hnc
  obtain ⟨q, hq, hqz, hqM⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  change q ∣ 9 * B₀.natAbs at hqM
  by_cases hq3 : q = 3
  · subst hq3
    exact absurd (hzf ⟨1, 1⟩ (dvd_one_add_omega_of_three_dvd_norm hqz) h3_dvd) (by decide)
  · have hqB : q ∣ B₀.natAbs := by
      rcases hq.dvd_mul.mp hqM with h9 | hB
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp
          (hq.dvd_of_dvd_pow (show q ∣ 3 ^ 2 from h9))) hq3
      · exact hB
    have hmod3 : q % 3 = 1 ∨ q % 3 = 2 := by
      have : q % 3 ≠ 0 := fun h0 => hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (Nat.dvd_of_mod_eq_zero h0)).symm
      omega
    rcases hmod3 with hq1 | hq2m
    · obtain ⟨hlam_f, hlamc_f⟩ := (hq_dvd_f q hq hq3 hqB).2 hq1
      set lam := (exists_primary1_of_prime hq hq1).choose
      have hlam : lam.norm = q := (exists_primary1_of_prime hq hq1).choose_spec.1
      rcases dvd_split_or_conj_of_dvd_norm (Or.inr rfl) hq lam hlam hqz with h1 | h2
      · exact hq.ne_one (hlam ▸ hzf lam h1 hlam_f)
      · exact hq.ne_one ((QuadRing.norm_conj lam ▸ hlam) ▸ hzf lam.conj h2 hlamc_f)
    · have hqf := (hq_dvd_f q hq hq3 hqB).1 hq2m
      have hgn := hzf ((q : ℤ) : QuadRing 1) (dvd_inert1_of_dvd_norm hq hq2m hqz) hqf
      rw [QuadRing.norm_intCast (hβ := Or.inr rfl), Int.natAbs_natCast] at hgn
      have := hq.two_le; nlinarith

private lemma jacobiSym_int_eq_one_of_mod_eight_and_odd {B : ℤ} (hB0 : B ≠ 0) {n : ℕ}
    (hn8 : n % 8 = 1) (hB : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ B.natAbs → (n : ℤ) ≡ 1 [ZMOD (p : ℤ)]) :
    jacobiSym B n = 1 := by
  have hn_odd : Odd n := ⟨n / 2, by omega⟩
  have hn4 : n % 4 = 1 := by omega
  have hB_sign : B = (if 0 ≤ B then 1 else -1) * (B.natAbs : ℤ) := by
    by_cases h0 : 0 ≤ B
    · rw [if_pos h0, one_mul, Int.natAbs_of_nonneg h0]
    · rw [if_neg h0]; omega
  rw [hB_sign, jacobiSym.mul_left]
  have hs : jacobiSym (if 0 ≤ B then 1 else -1) n = 1 := by
    split_ifs
    · exact jacobiSym.one_left n
    · rw [jacobiSym.at_neg_one hn_odd, ZMod.χ₄_nat_mod_four, hn4]; decide
  rw [hs, one_mul]
  have hBn0 : B.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hB0
  have hprod : ∀ L : List ℕ, (∀ p ∈ L, p.Prime ∧ (p = 2 ∨ (p ≠ 2 ∧ (n : ℤ) ≡ 1 [ZMOD (p : ℤ)]))) →
      jacobiSym (L.prod : ℤ) n = 1 := by
    intro L
    induction L with
    | nil => intro _; simp [jacobiSym.one_left]
    | cons p ps ih =>
      intro hL
      obtain ⟨hp, hp_case⟩ := hL p (by simp)
      simp only [List.prod_cons, Nat.cast_mul, jacobiSym.mul_left]
      have hp1 : jacobiSym (p : ℤ) n = 1 := by
        rcases hp_case with rfl | ⟨hp2, hmod⟩
        · rw [Nat.cast_ofNat, jacobiSym.at_two hn_odd, ZMod.χ₈_nat_mod_eight, hn8]; decide
        · have hp_odd : Odd p := hp.odd_of_ne_two hp2
          rw [jacobiSym.quadratic_reciprocity_one_mod_four' hp_odd hn4,
            jacobiSym.mod_left' hmod, jacobiSym.one_left]
      rw [hp1, one_mul, ih (fun r hr => hL r (by simp [hr]))]
  rw [← Nat.prod_primeFactorsList hBn0]
  exact hprod B.natAbs.primeFactorsList fun p hpm => by
    have hp := Nat.prime_of_mem_primeFactorsList hpm
    by_cases hp2 : p = 2
    · exact ⟨hp, Or.inl hp2⟩
    · exact ⟨hp, Or.inr ⟨hp2, hB p hp hp2 (Nat.dvd_of_mem_primeFactorsList hpm)⟩⟩

private lemma multCharB_bad2_hram (B₁ : ℤ) (hB1 : B₁ ≠ 0)
    (hB1_pf : ∀ p : ℕ, p.Prime → ¬ (p ^ 6 ∣ B₁.natAbs))
    (hbad2 : ¬ (16 ∣ B₁ ∧ (B₁ / 16) % 4 = 1)) :
    let mc := multCharB_bad2 B₁ hB1
    ∀ f : QuadRing 1, f ≠ 0 → f ∣ ((mc.M : ℤ) : QuadRing 1) →
      (∀ z w : QuadRing 1, Nat.Coprime z.norm mc.M → Nat.Coprime w.norm mc.M →
        f ∣ z - w → mc.ψ z = mc.ψ w) →
      ∀ z : QuadRing 1, IsCoprimeQuad z f → Nat.Coprime z.norm mc.M := by
  intro mc f _hf_ne _hf_dvd hf_per
  -- Step 1: `⟨1, 1⟩ ∣ f` (the prime above 3, norm 3)
  have h3_dvd : (⟨1, 1⟩ : QuadRing 1) ∣ f := by
    by_contra hnd
    have hf3 : f.norm % 3 ≠ 0 := fun h0 => hnd (dvd_one_add_omega_of_three_dvd_norm (Nat.dvd_of_mod_eq_zero h0))
    set h3 := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hB1) 3 (by norm_num)
    set e3 := h3.choose
    set Bno3 := h3.choose_spec.choose
    have hfac3 : B₁.natAbs = 3 ^ e3 * Bno3 := h3.choose_spec.choose_spec.2
    have hBno3_nd : ¬ (3 ∣ Bno3) := h3.choose_spec.choose_spec.1
    have hcop9 : IsCoprimeQuad ((9 : ℤ) : QuadRing 1) ((((8 * Bno3 : ℕ) : ℤ) : QuadRing 1) * f) := by
      apply isCoprimeQuad_of_coprime_norm (Or.inr rfl)
      rw [QuadRing.norm_mul (hβ := Or.inr rfl), QuadRing.norm_intCast (hβ := Or.inr rfl),
        QuadRing.norm_intCast (hβ := Or.inr rfl)]
      have h9 : (9 : ℤ).natAbs ^ 2 = 3 ^ 4 := by decide
      rw [h9]
      refine Nat.Coprime.pow_left 4 (Nat.prime_three.coprime_iff_not_dvd.mpr fun h3d => ?_)
      rcases Nat.prime_three.dvd_mul.mp h3d with h8B | hf'
      · have h3_8B : 3 ∣ 8 * Bno3 :=
          Nat.prime_three.dvd_of_dvd_pow (by simpa [Int.natAbs_mul] using h8B : 3 ∣ (8 * Bno3) ^ 2)
        rcases Nat.prime_three.dvd_mul.mp h3_8B with h8 | hB
        · omega
        · exact hBno3_nd hB
      · exact hf3 (Nat.mod_eq_zero_of_dvd hf')
    obtain ⟨v, hv9, hv8Bf⟩ := quadRing_crt (Or.inr rfl) hcop9 1 (-1)
    have hv8B : (((8 * Bno3 : ℕ) : ℤ) : QuadRing 1) ∣ v - (-1) := dvd_trans (dvd_mul_right _ _) hv8Bf
    have hvf : f ∣ v - (-1) := dvd_trans (dvd_mul_left _ _) hv8Bf
    have hv_cop9 := nat_coprime_norm_of_intCast_dvd_sub_unit (Or.inr rfl) hv9 (by decide)
    have hv_cop8B := nat_coprime_norm_of_intCast_dvd_sub_unit (Or.inr rfl) hv8B (by decide)
    have hv_copM : Nat.Coprime v.norm (36 * B₁.natAbs) := by
      rw [hfac3]
      have h3v : Nat.Coprime v.norm 3 := hv_cop9.coprime_dvd_right (by decide : 3 ∣ 9)
      have h4v : Nat.Coprime v.norm 4 := hv_cop8B.coprime_dvd_right ⟨2 * Bno3, by ring⟩
      have hBv : Nat.Coprime v.norm Bno3 := hv_cop8B.coprime_dvd_right (dvd_mul_left Bno3 8)
      rw [show 36 * (3 ^ e3 * Bno3) = 4 * 9 * (3 ^ e3 * Bno3) by ring]
      exact (h4v.mul_right hv_cop9).mul_right ((h3v.pow_right e3).mul_right hBv)
    have hn1_copM : Nat.Coprime (-1 : QuadRing 1).norm mc.M := by
      rw [show (-1 : QuadRing 1).norm = 1 by decide]; exact Nat.coprime_one_left _
    have heq := hf_per v (-1) hv_copM hn1_copM hvf
    have hψn1 : mc.ψ (-1) = -1 := by
      have hu := mc.unit_compat (-1) (by decide)
      rw [map_neg, map_one] at hu; linear_combination -hu
    obtain ⟨k₁, k₂, hv_eq⟩ := dvd_sub_iff_shift.mp hv9
    have hvp : isPrimary1 v := ⟨by rw [hv_eq]; simp; omega, by rw [hv_eq]; simp; omega⟩
    have hv_mod9 : (v.norm : ℤ) ≡ 1 [ZMOD 9] := by
      have := norm_mod_of_intCast_dvd_sub (Or.inr rfl) hv9
      rwa [show (1 : QuadRing 1).norm = 1 by decide] at this
    have hv_mod8B : (v.norm : ℤ) ≡ 1 [ZMOD ((8 * Bno3 : ℕ) : ℤ)] := by
      have := norm_mod_of_intCast_dvd_sub (Or.inr rfl) hv8B
      rwa [show (-1 : QuadRing 1).norm = 1 by decide] at this
    have hv_mod8 : v.norm % 8 = 1 := by
      have h8 : (v.norm : ℤ) ≡ 1 [ZMOD 8] := hv_mod8B.of_dvd ⟨(Bno3 : ℤ), by push_cast; ring⟩
      have : ((v.norm % 8 : ℕ) : ℤ) = ((1 % 8 : ℕ) : ℤ) := by
        simpa [Int.ModEq, Int.natCast_emod] using h8
      exact Int.ofNat.inj this
    have hjac1 : jacobiSym B₁ v.norm = 1 := by
      refine jacobiSym_int_eq_one_of_mod_eight_and_odd hB1 hv_mod8 fun p hp hp2 hpB => ?_
      by_cases hp3 : p = 3
      · subst hp3; exact hv_mod9.of_dvd (by decide : (3 : ℤ) ∣ 9)
      · have hpBno3 : p ∣ Bno3 := by
          rw [hfac3] at hpB
          rcases hp.dvd_mul.mp hpB with h3p | hBn
          · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3p)) hp3
          · exact hBn
        obtain ⟨c, hc⟩ := hpBno3
        exact hv_mod8B.of_dvd ⟨(8 * c : ℤ), by rw [hc]; push_cast; ring⟩
    have hcub1 : cubicNatFactor1Ring (4 * B₁.natAbs) (by have := Int.natAbs_pos.mpr hB1; omega) v = 1 := by
      dsimp only [cubicNatFactor1Ring]
      have h4B_ne : 4 * B₁.natAbs ≠ 0 := by have := Int.natAbs_pos.mpr hB1; omega
      set h3_4 := Nat.exists_eq_pow_mul_and_not_dvd h4B_ne 3 (by norm_num)
      have hfac34 : 4 * B₁.natAbs = 3 ^ h3_4.choose * h3_4.choose_spec.choose := h3_4.choose_spec.choose_spec.2
      have hnd34 : ¬ (3 ∣ h3_4.choose_spec.choose) := h3_4.choose_spec.choose_spec.1
      have ht1 : threePrim1Ring v = 1 := by
        simp only [threePrim1Ring, hv_eq, QuadRing.one_im, zero_add, Nat.cast_ofNat]
        rw [show (9 * k₂ / 3 % 3).toNat = 0 by omega, pow_zero]
      rw [ht1, one_pow, one_mul]
      refine List.prod_eq_one fun x hx => ?_
      obtain ⟨q, hqm, rfl⟩ := List.mem_map.mp hx
      have hq : q.Prime := Nat.prime_of_mem_primeFactorsList hqm
      have hqd : q ∣ h3_4.choose_spec.choose := Nat.dvd_of_mem_primeFactorsList hqm
      have hq3 : q ≠ 3 := fun h3' => hnd34 (h3' ▸ hqd)
      have hq_dvd_4B : q ∣ 4 * B₁.natAbs := dvd_trans hqd ⟨3 ^ h3_4.choose, hfac34.trans (mul_comm _ _)⟩
      have hq_dvd_8Bno3 : q ∣ 8 * Bno3 := by
        rcases hq.dvd_mul.mp hq_dvd_4B with h4 | hB
        · exact dvd_trans h4 ⟨2 * Bno3, by ring⟩
        · rw [hfac3] at hB
          rcases hq.dvd_mul.mp hB with h3p | hBn
          · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h3p)) hq3
          · exact dvd_mul_of_dvd_right hBn 8
      obtain ⟨c, hc⟩ := hq_dvd_8Bno3
      have hvq : ((q : ℤ) : QuadRing 1) ∣ v - (-1) := dvd_trans ⟨(c : ℤ), by rw [hc]; push_cast; rfl⟩ hv8B
      obtain ⟨t₁, t₂, hvt⟩ := dvd_sub_iff_shift.mp hvq
      rw [hvt, nonThreePrimeFactor1Ring_periodic hq hq3]
      simpa using nonThreePrimeFactor1Ring_intCast hq hq3 (by simp : Nat.Coprime (-1 : ℤ).natAbs q)
    have hψv : mc.ψ v = 1 := by
      simp only [mc, multCharB_bad2, if_pos hv_copM, unit1_of_isPrimary1 hvp, prim1_of_isPrimary1 hvp,
        hjac1, hcub1]
      simp
    rw [hψv, hψn1] at heq
    norm_num at heq
  -- Step 2: `(2 : QuadRing 1) ∣ f` (2 is inert in `QuadRing 1`)
  have h2_dvd : ((2 : ℤ) : QuadRing 1) ∣ f := by
    by_contra hnd
    have hcop2f := isCoprimeQuad_of_inert_not_dvd (Or.inr rfl) Nat.prime_two (inert1_of_prime (by norm_num)) hnd
    set h2_ex := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hB1) 2 (by norm_num)
    set e2 := h2_ex.choose
    set Bodd := h2_ex.choose_spec.choose
    have hBodd_odd : ¬ (2 ∣ Bodd) := h2_ex.choose_spec.choose_spec.1
    have hB_fac2 : B₁.natAbs = 2 ^ e2 * Bodd := h2_ex.choose_spec.choose_spec.2
    have he2_le : e2 ≤ 5 := by
      by_contra h6; exact hB1_pf 2 Nat.prime_two (dvd_trans (pow_dvd_pow 2 (by omega : 6 ≤ e2)) ⟨Bodd, hB_fac2⟩)
    have hcop8 : IsCoprimeQuad ((8 : ℤ) : QuadRing 1) ((((9 * Bodd : ℕ) : ℤ) : QuadRing 1) * f) := by
      have h2_9B : IsCoprimeQuad ((2 : ℤ) : QuadRing 1) (((9 * Bodd : ℕ) : ℤ) : QuadRing 1) := by
        apply isCoprimeQuad_of_coprime_norm (Or.inr rfl)
        rw [QuadRing.norm_intCast (hβ := Or.inr rfl), QuadRing.norm_intCast (hβ := Or.inr rfl)]
        simp only [Int.natAbs_natCast]
        refine Nat.Coprime.pow_left 2 (Nat.Coprime.pow_right 2 (Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => ?_))
        rcases Nat.prime_two.dvd_mul.mp hd with h9 | hBo
        · omega
        · exact hBodd_odd hBo
      have h2_all : IsCoprimeQuad ((2 : ℤ) : QuadRing 1) ((((9 * Bodd : ℕ) : ℤ) : QuadRing 1) * f) :=
        isCoprimeQuad_symm (isCoprimeQuad_mul_left (Or.inr rfl) (isCoprimeQuad_symm h2_9B) (isCoprimeQuad_symm hcop2f))
      have h8_eq : ((8 : ℤ) : QuadRing 1) = ((2 : ℤ) : QuadRing 1) ^ 3 := by decide
      rw [h8_eq]; exact isCoprimeQuad_pow_left (Or.inr rfl) h2_all 3
    -- Helper to evaluate `cubicNatFactor1Ring (4 * B₁.natAbs) u` when `u ≡ 1 mod (9 * Bodd)` and `u.norm` is odd!
    have hcub_at_2 : ∀ u : QuadRing 1, (((9 * Bodd : ℕ) : ℤ) : QuadRing 1) ∣ u - 1 →
        cubicNatFactor1Ring (4 * B₁.natAbs) (by have := Int.natAbs_pos.mpr hB1; omega) u =
          (cubicMod1Ring 2 Nat.prime_two (by norm_num) u) ^ (e2 + 2) := by
      intro u hu9B
      have hu9 : ((9 : ℤ) : QuadRing 1) ∣ u - 1 := dvd_trans ⟨(Bodd : ℤ), by push_cast; ring⟩ hu9B
      have huBo : ((Bodd : ℤ) : QuadRing 1) ∣ u - 1 := dvd_trans ⟨(9 : ℤ), by push_cast; ring⟩ hu9B
      obtain ⟨k₁, k₂, hu_eq⟩ := dvd_sub_iff_shift.mp hu9
      dsimp only [cubicNatFactor1Ring]
      have h4B_ne : 4 * B₁.natAbs ≠ 0 := by have := Int.natAbs_pos.mpr hB1; omega
      set h3_4 := Nat.exists_eq_pow_mul_and_not_dvd h4B_ne 3 (by norm_num)
      set N3 := h3_4.choose_spec.choose
      have hfac34 : 4 * B₁.natAbs = 3 ^ h3_4.choose * N3 := h3_4.choose_spec.choose_spec.2
      have hnd34 : ¬ (3 ∣ N3) := h3_4.choose_spec.choose_spec.1
      have hN3_ne : N3 ≠ 0 := fun h0 => h4B_ne (by rw [hfac34, h0, mul_zero])
      have ht1 : threePrim1Ring u = 1 := by
        simp only [threePrim1Ring, hu_eq, QuadRing.one_im, zero_add, Nat.cast_ofNat]
        rw [show (9 * k₂ / 3 % 3).toNat = 0 by omega, pow_zero]
      rw [ht1, one_pow, one_mul]
      have h2_count : N3.primeFactorsList.count 2 = e2 + 2 := by
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        rw [Nat.primeFactorsList_count_eq, Nat.factorization_def N3 Nat.prime_two]
        have h1 : padicValNat 2 (4 * B₁.natAbs) = e2 + 2 := by
          rw [hB_fac2, show 4 * (2 ^ e2 * Bodd) = 2 ^ (e2 + 2) * Bodd by ring,
            padicValNat.mul (pow_ne_zero _ (by norm_num))
              (fun h0 => (Int.natAbs_ne_zero.mpr hB1) (by rw [hB_fac2, h0, mul_zero])),
            padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hBodd_odd, add_zero]
        have h2 : padicValNat 2 (4 * B₁.natAbs) = padicValNat 2 N3 := by
          rw [hfac34, padicValNat.mul (pow_ne_zero _ (by norm_num)) hN3_ne,
            padicValNat.eq_zero_of_not_dvd (fun hd => by
              have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two Nat.prime_three).mp (Nat.prime_two.dvd_of_dvd_pow hd)
              omega), zero_add]
        omega
      have hother : ∀ r ∈ N3.primeFactorsList, r ≠ 2 → nonThreePrimeFactor1Ring r u = 1 := by
        intro r hrm hr2
        have hr : r.Prime := Nat.prime_of_mem_primeFactorsList hrm
        have hr3 : r ≠ 3 := fun h3' => hnd34 (h3' ▸ Nat.dvd_of_mem_primeFactorsList hrm)
        have hr_4B : r ∣ 4 * B₁.natAbs := dvd_trans (Nat.dvd_of_mem_primeFactorsList hrm)
          ⟨3 ^ h3_4.choose, hfac34.trans (mul_comm _ _)⟩
        have hr_Bo : r ∣ Bodd := by
          rw [hB_fac2, show 4 * (2 ^ e2 * Bodd) = 2 ^ (e2 + 2) * Bodd by ring] at hr_4B
          rcases hr.dvd_mul.mp hr_4B with h2p | hBo
          · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h2p)) hr2
          · exact hBo
        obtain ⟨c, hc⟩ := hr_Bo
        have hur : ((r : ℤ) : QuadRing 1) ∣ u - 1 := dvd_trans ⟨(c : ℤ), by rw [hc]; push_cast; rfl⟩ huBo
        obtain ⟨t₁, t₂, hut⟩ := dvd_sub_iff_shift.mp hur
        rw [hut, nonThreePrimeFactor1Ring_periodic hr hr3]
        simpa using nonThreePrimeFactor1Ring_intCast hr hr3 (by simp : Nat.Coprime (1 : ℤ).natAbs r)
      have hprod_eq : ∀ L : List ℕ, (∀ r ∈ L, r ≠ 2 → nonThreePrimeFactor1Ring r u = 1) →
          (L.map (fun r => nonThreePrimeFactor1Ring r u)).prod = (nonThreePrimeFactor1Ring 2 u) ^ (L.count 2) := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons r rs ih =>
          intro hL
          simp only [List.map_cons, List.prod_cons, List.count_cons]
          by_cases hr2 : r = 2
          · subst hr2
            rw [beq_self_eq_true, if_pos rfl, pow_succ, mul_comm,
              ih (fun s hs hs2 => hL s (by simp [hs]) hs2)]
          · rw [beq_eq_false_iff_ne.mpr hr2, if_neg (by simp), add_zero, hL r (by simp) hr2, one_mul,
              ih (fun s hs hs2 => hL s (by simp [hs]) hs2)]
      rw [hprod_eq N3.primeFactorsList hother, h2_count]
      simp [nonThreePrimeFactor1Ring, Nat.prime_two]
    -- Now split by `(e2 + 2) % 3 ≠ 0`, `e2 = 1`, `e2 = 4`!
    by_cases hmod3 : (e2 + 2) % 3 ≠ 0
    · obtain ⟨u, hu8, hu_rest⟩ := quadRing_crt (Or.inr rfl) hcop8 omega1 1
      have hu9B : (((9 * Bodd : ℕ) : ℤ) : QuadRing 1) ∣ u - 1 := dvd_trans (dvd_mul_right _ _) hu_rest
      have huf : f ∣ u - 1 := dvd_trans (dvd_mul_left _ _) hu_rest
      have hu_cop8 := nat_coprime_norm_of_intCast_dvd_sub_unit (Or.inr rfl) hu8 (by decide)
      have hu_cop9B := nat_coprime_norm_of_intCast_dvd_sub_unit (Or.inr rfl) hu9B (by decide)
      have hu_copM : Nat.Coprime u.norm (36 * B₁.natAbs) := by
        rw [hB_fac2, show 36 * (2 ^ e2 * Bodd) = 2 ^ (e2 + 2) * (9 * Bodd) by ring]
        exact ((hu_cop8.coprime_dvd_right (by decide : 2 ∣ 8)).pow_right (e2 + 2)).mul_right hu_cop9B
      have heq := hf_per u 1 hu_copM (by rw [QuadRing.norm_one]; exact Nat.coprime_one_left _) huf
      have hu9 : ((9 : ℤ) : QuadRing 1) ∣ u - 1 := dvd_trans ⟨(Bodd : ℤ), by push_cast; ring⟩ hu9B
      obtain ⟨k₁, k₂, hu_eq⟩ := dvd_sub_iff_shift.mp hu9
      have hup : isPrimary1 u := ⟨by rw [hu_eq]; simp; omega, by rw [hu_eq]; simp; omega⟩
      have hu_mod8 : u.norm % 8 = 1 := by
        have hm := norm_mod_of_intCast_dvd_sub (Or.inr rfl) hu8
        rw [show omega1.norm = 1 by decide] at hm
        have : ((u.norm % 8 : ℕ) : ℤ) = ((1 % 8 : ℕ) : ℤ) := by simpa [Int.ModEq, Int.natCast_emod] using hm
        exact Int.ofNat.inj this
      have hjac1 : jacobiSym B₁ u.norm = 1 := by
        refine jacobiSym_int_eq_one_of_mod_eight_and_odd hB1 hu_mod8 fun p hp hp2 hpB => ?_
        have hpBo : p ∣ Bodd := by
          rw [hB_fac2] at hpB
          rcases hp.dvd_mul.mp hpB with h2p | hBo
          · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2p)) hp2
          · exact hBo
        obtain ⟨c, hc⟩ := hpBo
        have hm := norm_mod_of_intCast_dvd_sub (Or.inr rfl) hu9B
        rw [show (1 : QuadRing 1).norm = 1 by decide] at hm
        exact hm.of_dvd ⟨(9 * c : ℤ), by rw [hc]; push_cast; ring⟩
      have hcub2 : cubicMod1Ring 2 Nat.prime_two (by norm_num) u = omega1 := by
        have hu2 : ((2 : ℤ) : QuadRing 1) ∣ u - omega1 := dvd_trans ⟨(4 : ℤ), by decide⟩ hu8
        obtain ⟨t₁, t₂, hut⟩ := dvd_sub_iff_shift.mp hu2
        rw [hut, cubicMod1Ring_periodic]
        exact cubicMod1Ring_eq Nat.prime_two (by norm_num)
          (by rw [show omega1.norm = 1 by decide]; exact Nat.coprime_one_left _)
          (by decide : omega1 ∈ cubeUnitFinset) (by simp)
      rw [mc.map_one] at heq
      simp only [mc, multCharB_bad2, if_pos hu_copM, unit1_of_isPrimary1 hup, prim1_of_isPrimary1 hup,
        hjac1, hcub_at_2 u hu9B, hcub2, map_one, inv_one, one_mul, Int.cast_one] at heq
      have hpow1 : omega1 ^ (e2 + 2) = 1 := by
        apply toComplex_injective (Or.inr rfl); rwa [map_one]
      have hcases : e2 = 0 ∨ e2 = 2 ∨ e2 = 3 ∨ e2 = 5 := by omega
      rcases hcases with h | h | h | h <;> rw [h] at hpow1 <;> exact absurd hpow1 (by decide)
    · have he2_14 : e2 = 1 ∨ e2 = 4 := by omega
      rcases he2_14 with he1 | he4
      · -- `e2 = 1`: use `x₀ = ⟨1, 4⟩` (`norm = 21 ≡ 5 mod 8`, `x₀ ≡ 1 mod 2`)
        obtain ⟨u, hu8, hu_rest⟩ := quadRing_crt (Or.inr rfl) hcop8 ⟨1, 4⟩ 1
        have hu9B : (((9 * Bodd : ℕ) : ℤ) : QuadRing 1) ∣ u - 1 := dvd_trans (dvd_mul_right _ _) hu_rest
        have huf : f ∣ u - 1 := dvd_trans (dvd_mul_left _ _) hu_rest
        have hu_mod8 : u.norm % 8 = 5 := by
          have hm := norm_mod_of_intCast_dvd_sub (Or.inr rfl) hu8
          rw [show (⟨1, 4⟩ : QuadRing 1).norm = 21 by decide] at hm
          have : ((u.norm % 8 : ℕ) : ℤ) = ((21 % 8 : ℕ) : ℤ) := by simpa [Int.ModEq, Int.natCast_emod] using hm
          have := Int.ofNat.inj this; omega
        have hu_odd : Odd u.norm := ⟨u.norm / 2, by omega⟩
        have hu_cop2 : Nat.Coprime u.norm 2 := Nat.coprime_two_right.mpr hu_odd
        have hu_cop9B := nat_coprime_norm_of_intCast_dvd_sub_unit (Or.inr rfl) hu9B (by decide)
        have hu_copM : Nat.Coprime u.norm (36 * B₁.natAbs) := by
          rw [hB_fac2, show 36 * (2 ^ e2 * Bodd) = 2 ^ (e2 + 2) * (9 * Bodd) by ring]
          exact (hu_cop2.pow_right (e2 + 2)).mul_right hu_cop9B
        have heq := hf_per u 1 hu_copM (by rw [QuadRing.norm_one]; exact Nat.coprime_one_left _) huf
        have hu9 : ((9 : ℤ) : QuadRing 1) ∣ u - 1 := dvd_trans ⟨(Bodd : ℤ), by push_cast; ring⟩ hu9B
        obtain ⟨k₁, k₂, hu_eq⟩ := dvd_sub_iff_shift.mp hu9
        have hup : isPrimary1 u := ⟨by rw [hu_eq]; simp; omega, by rw [hu_eq]; simp; omega⟩
        have hcub2 : cubicMod1Ring 2 Nat.prime_two (by norm_num) u = 1 := by
          have hu2 : ((2 : ℤ) : QuadRing 1) ∣ u - 1 := by
            obtain ⟨c, hc⟩ := hu8
            refine ⟨⟨0, 2⟩ + ((4 : ℤ) : QuadRing 1) * c, ?_⟩
            have h1 : u - 1 = (u - ⟨1, 4⟩) + (⟨1, 4⟩ - 1) := by ring
            have h2 : (⟨1, 4⟩ : QuadRing 1) - 1 = ((2 : ℤ) : QuadRing 1) * ⟨0, 2⟩ := by decide
            have h3 : ((8 : ℤ) : QuadRing 1) = ((2 : ℤ) : QuadRing 1) * ((4 : ℤ) : QuadRing 1) := by decide
            rw [h1, hc, h2, h3]; ring
          obtain ⟨t₁, t₂, hut⟩ := dvd_sub_iff_shift.mp hu2
          rw [hut, cubicMod1Ring_periodic]
          simpa using cubicMod1Ring_intCast Nat.prime_two (by norm_num) (by simp : Nat.Coprime (1 : ℤ).natAbs 2)
        have hjac : jacobiSym B₁ u.norm = -1 := by
          have hB_sign : B₁ = (if 0 ≤ B₁ then 1 else -1) * (2 * (Bodd : ℤ)) := by
            have h1 : (B₁.natAbs : ℤ) = 2 * (Bodd : ℤ) := by rw [hB_fac2, he1]; push_cast; ring
            by_cases h0 : 0 ≤ B₁
            · rw [if_pos h0, one_mul, ← h1, Int.natAbs_of_nonneg h0]
            · rw [if_neg h0]; omega
          rw [hB_sign, jacobiSym.mul_left, jacobiSym.mul_left]
          have hs : jacobiSym (if 0 ≤ B₁ then 1 else -1) u.norm = 1 := by
            split_ifs
            · exact jacobiSym.one_left _
            · rw [jacobiSym.at_neg_one hu_odd, ZMod.χ₄_nat_mod_four, show u.norm % 4 = 1 by omega]; decide
          have h2j : jacobiSym 2 u.norm = -1 := by
            rw [jacobiSym.at_two hu_odd, ZMod.χ₈_nat_mod_eight, hu_mod8]; decide
          have hBoj : jacobiSym (Bodd : ℤ) u.norm = 1 := by
            have hBo_odd : Odd Bodd := Nat.odd_iff.mpr (by
              by_contra h0; exact hBodd_odd (Nat.dvd_of_mod_eq_zero (by omega)))
            have hm := norm_mod_of_intCast_dvd_sub (Or.inr rfl) hu9B
            rw [show (1 : QuadRing 1).norm = 1 by decide] at hm
            rw [jacobiSym.quadratic_reciprocity_one_mod_four' hBo_odd (by omega : u.norm % 4 = 1),
              jacobiSym.mod_left' (hm.of_dvd ⟨9, by push_cast; ring⟩), Nat.cast_one, jacobiSym.one_left]
          rw [hs, h2j, hBoj]; ring
        rw [mc.map_one] at heq
        simp only [mc, multCharB_bad2, if_pos hu_copM, unit1_of_isPrimary1 hup, prim1_of_isPrimary1 hup,
          hjac, hcub_at_2 u hu9B, hcub2, one_pow, map_one, inv_one, one_mul, mul_one] at heq
        norm_num at heq
      · -- `e2 = 4`: `B₁ = 16 * B₀` with `B₀ % 4 = 3` (odd)! Use `x₀ = ⟨1, 2⟩` (`norm = 7 ≡ 3 mod 4`, `x₀ ≡ 1 mod 2`)
        obtain ⟨u, hu8, hu_rest⟩ := quadRing_crt (Or.inr rfl) hcop8 ⟨1, 2⟩ 1
        have hu9B : (((9 * Bodd : ℕ) : ℤ) : QuadRing 1) ∣ u - 1 := dvd_trans (dvd_mul_right _ _) hu_rest
        have huf : f ∣ u - 1 := dvd_trans (dvd_mul_left _ _) hu_rest
        have hu_mod8 : u.norm % 8 = 7 := by
          have hm := norm_mod_of_intCast_dvd_sub (Or.inr rfl) hu8
          rw [show (⟨1, 2⟩ : QuadRing 1).norm = 7 by decide] at hm
          have : ((u.norm % 8 : ℕ) : ℤ) = ((7 % 8 : ℕ) : ℤ) := by simpa [Int.ModEq, Int.natCast_emod] using hm
          have := Int.ofNat.inj this; omega
        have hu_odd : Odd u.norm := ⟨u.norm / 2, by omega⟩
        have hu_cop2 : Nat.Coprime u.norm 2 := Nat.coprime_two_right.mpr hu_odd
        have hu_cop9B := nat_coprime_norm_of_intCast_dvd_sub_unit (Or.inr rfl) hu9B (by decide)
        have hu_copM : Nat.Coprime u.norm (36 * B₁.natAbs) := by
          rw [hB_fac2, show 36 * (2 ^ e2 * Bodd) = 2 ^ (e2 + 2) * (9 * Bodd) by ring]
          exact (hu_cop2.pow_right (e2 + 2)).mul_right hu_cop9B
        have heq := hf_per u 1 hu_copM (by rw [QuadRing.norm_one]; exact Nat.coprime_one_left _) huf
        have hu9 : ((9 : ℤ) : QuadRing 1) ∣ u - 1 := dvd_trans ⟨(Bodd : ℤ), by push_cast; ring⟩ hu9B
        obtain ⟨k₁, k₂, hu_eq⟩ := dvd_sub_iff_shift.mp hu9
        have hup : isPrimary1 u := ⟨by rw [hu_eq]; simp; omega, by rw [hu_eq]; simp; omega⟩
        have hcub2 : cubicMod1Ring 2 Nat.prime_two (by norm_num) u = 1 := by
          have hu2 : ((2 : ℤ) : QuadRing 1) ∣ u - 1 := by
            obtain ⟨c, hc⟩ := hu8
            refine ⟨⟨0, 1⟩ + ((4 : ℤ) : QuadRing 1) * c, ?_⟩
            have h1 : u - 1 = (u - ⟨1, 2⟩) + (⟨1, 2⟩ - 1) := by ring
            have h2 : (⟨1, 2⟩ : QuadRing 1) - 1 = ((2 : ℤ) : QuadRing 1) * ⟨0, 1⟩ := by decide
            have h3 : ((8 : ℤ) : QuadRing 1) = ((2 : ℤ) : QuadRing 1) * ((4 : ℤ) : QuadRing 1) := by decide
            rw [h1, hc, h2, h3]; ring
          obtain ⟨t₁, t₂, hut⟩ := dvd_sub_iff_shift.mp hu2
          rw [hut, cubicMod1Ring_periodic]
          simpa using cubicMod1Ring_intCast Nat.prime_two (by norm_num) (by simp : Nat.Coprime (1 : ℤ).natAbs 2)
        have hjac : jacobiSym B₁ u.norm = -1 := by
          have h16 : (16 : ℤ) ∣ B₁ := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (by rw [hB_fac2, he4]; exact ⟨Bodd, by ring⟩))
          have hB0_mod4 : (B₁ / 16) % 4 = 3 := by
            have hne1 : (B₁ / 16) % 4 ≠ 1 := fun h1 => hbad2 ⟨h16, h1⟩
            have hodd_q : (B₁ / 16).natAbs = Bodd := by
              have h16eq : B₁ = 16 * (B₁ / 16) := by obtain ⟨c, hc⟩ := h16; rw [hc]; omega
              have hna : B₁.natAbs = 16 * (B₁ / 16).natAbs := by
                have := congrArg Int.natAbs h16eq; rw [Int.natAbs_mul] at this; simpa using this
              rw [hB_fac2, he4] at hna; omega
            have hBo_odd : Bodd % 2 = 1 := by
              by_contra h0; exact hBodd_odd (Nat.dvd_of_mod_eq_zero (by omega))
            omega
          have hB1_eq : B₁ = 4 ^ 2 * (B₁ / 16) := by obtain ⟨c, hc⟩ := h16; rw [hc]; omega
          rw [hB1_eq, jacobiSym.mul_left, jacobiSym.sq_one' (by
            have h4u : Nat.Coprime 4 u.norm := (hu_cop2.symm).pow_left 2
            simpa [Int.gcd, Nat.Coprime] using h4u), one_mul]
          have hhm := norm_mod_of_intCast_dvd_sub (Or.inr rfl) hu9B
          rw [show (1 : QuadRing 1).norm = 1 by decide] at hhm
          have hmodBo : (u.norm : ℤ) ≡ 1 [ZMOD (Bodd : ℤ)] := hhm.of_dvd ⟨9, by push_cast; ring⟩
          have hBo_odd : Odd Bodd := Nat.odd_iff.mpr (by
            by_contra h0; exact hBodd_odd (Nat.dvd_of_mod_eq_zero (by omega)))
          have hodd_q : (B₁ / 16).natAbs = Bodd := by
            have h16eq : B₁ = 16 * (B₁ / 16) := by obtain ⟨c, hc⟩ := h16; rw [hc]; omega
            have hna : B₁.natAbs = 16 * (B₁ / 16).natAbs := by
              have := congrArg Int.natAbs h16eq; rw [Int.natAbs_mul] at this; simpa using this
            rw [hB_fac2, he4] at hna; omega
          by_cases hpos : 0 ≤ B₁ / 16
          · have hq_eq : B₁ / 16 = (Bodd : ℤ) := by rw [← hodd_q, Int.natAbs_of_nonneg hpos]
            have hBo4 : Bodd % 4 = 3 := by omega
            rw [hq_eq, jacobiSym.quadratic_reciprocity_three_mod_four hBo4 (by omega : u.norm % 4 = 3),
              jacobiSym.mod_left' hmodBo, jacobiSym.one_left]
          · have hq_eq : B₁ / 16 = -(Bodd : ℤ) := by omega
            have hBo4 : Bodd % 4 = 1 := by omega
            rw [hq_eq, show -(Bodd : ℤ) = (-1) * (Bodd : ℤ) by ring, jacobiSym.mul_left,
              jacobiSym.at_neg_one hu_odd, ZMod.χ₄_nat_mod_four, show u.norm % 4 = 3 by omega,
              jacobiSym.quadratic_reciprocity_one_mod_four hBo4 hu_odd,
              jacobiSym.mod_left' hmodBo, jacobiSym.one_left]
            decide
        rw [mc.map_one] at heq
        simp only [mc, multCharB_bad2, if_pos hu_copM, unit1_of_isPrimary1 hup, prim1_of_isPrimary1 hup,
          hjac, hcub_at_2 u hu9B, hcub2, one_pow, map_one, inv_one, one_mul, mul_one] at heq
        norm_num at heq
  -- Step 3: Every prime `q ≥ 5` dividing `B₁.natAbs` divides `f`!
  have hq_dvd_f : ∀ (q : ℕ) (hq : q.Prime), q ≠ 2 → q ≠ 3 → q ∣ B₁.natAbs →
      (q % 3 = 2 → ((q : ℤ) : QuadRing 1) ∣ f) ∧
      (∀ hq1 : q % 3 = 1,
        let lam := (exists_primary1_of_prime hq hq1).choose
        lam ∣ f ∧ lam.conj ∣ f) := by
    intro q hq hq2 hq3ne hqB
    have : Fact q.Prime := ⟨hq⟩
    set hq_ex := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hB1) q hq.ne_one
    set eq_ := hq_ex.choose
    set B' := hq_ex.choose_spec.choose
    have hq_nd_B' : ¬ (q ∣ B') := hq_ex.choose_spec.choose_spec.1
    have hB_fac : B₁.natAbs = q ^ eq_ * B' := hq_ex.choose_spec.choose_spec.2
    have heq_pos : 1 ≤ eq_ := by
      by_contra h0; have he0 : eq_ = 0 := by omega
      rw [he0, pow_zero, one_mul] at hB_fac; exact hq_nd_B' (hB_fac ▸ hqB)
    have heq_le : eq_ ≤ 5 := by
      by_contra h6; exact hB1_pf q hq (dvd_trans (pow_dvd_pow q (by omega : 6 ≤ eq_)) ⟨B', hB_fac⟩)
    have h4B_ne : 4 * B₁.natAbs ≠ 0 := by have := Int.natAbs_pos.mpr hB1; omega
    set h3_4 := Nat.exists_eq_pow_mul_and_not_dvd h4B_ne 3 (by norm_num)
    set N3 := h3_4.choose_spec.choose
    have hfac34 : 4 * B₁.natAbs = 3 ^ h3_4.choose * N3 := h3_4.choose_spec.choose_spec.2
    have hnd34 : ¬ (3 ∣ N3) := h3_4.choose_spec.choose_spec.1
    have hN3_ne : N3 ≠ 0 := fun h0 => h4B_ne (by rw [hfac34, h0, mul_zero])
    have hq_count : N3.primeFactorsList.count q = eq_ := by
      rw [Nat.primeFactorsList_count_eq, Nat.factorization_def N3 hq]
      have hB'_ne : B' ≠ 0 := fun h0 => (Int.natAbs_ne_zero.mpr hB1) (by rw [hB_fac, h0, mul_zero])
      have h1 : padicValNat q (4 * B₁.natAbs) = eq_ := by
        rw [padicValNat.mul (by norm_num) (Int.natAbs_ne_zero.mpr hB1),
          padicValNat.eq_zero_of_not_dvd (show ¬ (q ∣ 4) from fun hd => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
            (hq.dvd_of_dvd_pow (show q ∣ 2 ^ 2 from hd)))), zero_add,
          hB_fac, padicValNat.mul (pow_ne_zero eq_ hq.ne_zero) hB'_ne,
          padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hq_nd_B', add_zero]
      have h2 : padicValNat q (4 * B₁.natAbs) = padicValNat q N3 := by
        rw [hfac34, padicValNat.mul (pow_ne_zero _ (by norm_num)) hN3_ne,
          padicValNat.eq_zero_of_not_dvd (fun hd => hq3ne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp
            (hq.dvd_of_dvd_pow hd))), zero_add]
      omega
    -- Helper: if `u ≡ 1 mod (72 * B')` and `Nat.Coprime u.norm q`, evaluate `mc.ψ u`!
    have hψ_at_q : ∀ u : QuadRing 1, (((72 * B' : ℕ) : ℤ) : QuadRing 1) ∣ u - 1 → Nat.Coprime u.norm q →
        mc.ψ u = ((jacobiSym (u.norm : ℤ) q : ℤ) : ℂ) ^ eq_ *
          QuadRing.toComplex (hβ := Or.inr rfl) ((nonThreePrimeFactor1Ring q u) ^ eq_) := by
      intro u hu72B huq
      have hu9 : ((9 : ℤ) : QuadRing 1) ∣ u - 1 := dvd_trans ⟨(8 * B' : ℤ), by push_cast; ring⟩ hu72B
      have hu8 : ((8 : ℤ) : QuadRing 1) ∣ u - 1 := dvd_trans ⟨(9 * B' : ℤ), by push_cast; ring⟩ hu72B
      have huB' : ((B' : ℤ) : QuadRing 1) ∣ u - 1 := dvd_trans ⟨(72 : ℤ), by push_cast; ring⟩ hu72B
      obtain ⟨k₁, k₂, hu_eq⟩ := dvd_sub_iff_shift.mp hu9
      have hup : isPrimary1 u := ⟨by rw [hu_eq]; simp; omega, by rw [hu_eq]; simp; omega⟩
      have hu_cop72B := nat_coprime_norm_of_intCast_dvd_sub_unit (Or.inr rfl) hu72B (by decide)
      have hu_copM : Nat.Coprime u.norm (36 * B₁.natAbs) := by
        rw [hB_fac]
        exact (hu_cop72B.coprime_dvd_right ⟨2 * B', by ring⟩).mul_right
          ((huq.pow_right eq_).mul_right (hu_cop72B.coprime_dvd_right (dvd_mul_left B' 72)))
      simp only [mc, multCharB_bad2, if_pos hu_copM, unit1_of_isPrimary1 hup, prim1_of_isPrimary1 hup,
        map_one, inv_one, one_mul]
      have hu_mod8 : u.norm % 8 = 1 := by
        have hm := norm_mod_of_intCast_dvd_sub (Or.inr rfl) hu8
        rw [show (1 : QuadRing 1).norm = 1 by decide] at hm
        have : ((u.norm % 8 : ℕ) : ℤ) = ((1 % 8 : ℕ) : ℤ) := by simpa [Int.ModEq, Int.natCast_emod] using hm
        exact Int.ofNat.inj this
      have hjac : jacobiSym B₁ u.norm = (jacobiSym (u.norm : ℤ) q) ^ eq_ := by
        have hB_split : B₁ = ((if 0 ≤ B₁ then 1 else -1) * (B' : ℤ)) * (q : ℤ) ^ eq_ := by
          have h1 : (B₁.natAbs : ℤ) = (q : ℤ) ^ eq_ * (B' : ℤ) := by rw [hB_fac]; push_cast; ring
          by_cases h0 : 0 ≤ B₁
          · rw [if_pos h0, one_mul, mul_comm, ← h1, Int.natAbs_of_nonneg h0]
          · rw [if_neg h0]
            have hneg : B₁ = -(B₁.natAbs : ℤ) := by omega
            rw [hneg, h1]; ring
        have hleft_ne : (if 0 ≤ B₁ then (1 : ℤ) else -1) * (B' : ℤ) ≠ 0 := by
          have hB'_ne : B' ≠ 0 := fun h0 => (Int.natAbs_ne_zero.mpr hB1) (by rw [hB_fac, h0, mul_zero])
          split_ifs <;> simp [hB'_ne]
        rw [hB_split, jacobiSym.mul_left, jacobiSym.pow_left]
        have hleft1 : jacobiSym ((if 0 ≤ B₁ then 1 else -1) * (B' : ℤ)) u.norm = 1 := by
          refine jacobiSym_int_eq_one_of_mod_eight_and_odd hleft_ne hu_mod8 fun p hp hp2 hpB' => ?_
          have hpB'' : p ∣ B' := by
            have hna : ((if 0 ≤ B₁ then (1 : ℤ) else -1) * (B' : ℤ)).natAbs = B' := by
              split_ifs <;> simp
            rwa [hna] at hpB'
          obtain ⟨c, hc⟩ := hpB''
          have hm := norm_mod_of_intCast_dvd_sub (Or.inr rfl) huB'
          rw [show (1 : QuadRing 1).norm = 1 by decide] at hm
          exact hm.of_dvd ⟨(c : ℤ), by rw [hc]; push_cast; rfl⟩
        have hqr : jacobiSym (q : ℤ) u.norm = jacobiSym (u.norm : ℤ) q :=
          jacobiSym.quadratic_reciprocity_one_mod_four' (hq.odd_of_ne_two hq2) (by omega : u.norm % 4 = 1)
        rw [hleft1, one_mul, hqr]
      have hcub : cubicNatFactor1Ring (4 * B₁.natAbs) h4B_ne u =
          (nonThreePrimeFactor1Ring q u) ^ eq_ := by
        dsimp only [cubicNatFactor1Ring]
        have ht1 : threePrim1Ring u = 1 := by
          simp only [threePrim1Ring, hu_eq, QuadRing.one_im, zero_add, Nat.cast_ofNat]
          rw [show (9 * k₂ / 3 % 3).toNat = 0 by omega, pow_zero]
        rw [ht1, one_pow, one_mul]
        have hother : ∀ r ∈ N3.primeFactorsList, r ≠ q → nonThreePrimeFactor1Ring r u = 1 := by
          intro r hrm hrq
          have hr : r.Prime := Nat.prime_of_mem_primeFactorsList hrm
          have hr3 : r ≠ 3 := fun h3' => hnd34 (h3' ▸ Nat.dvd_of_mem_primeFactorsList hrm)
          have hr_4B : r ∣ 4 * B₁.natAbs := dvd_trans (Nat.dvd_of_mem_primeFactorsList hrm)
            ⟨3 ^ h3_4.choose, hfac34.trans (mul_comm _ _)⟩
          have hr_72B : r ∣ 72 * B' := by
            rcases hr.dvd_mul.mp hr_4B with h4 | hB
            · exact dvd_trans h4 ⟨18 * B', by ring⟩
            · rw [hB_fac] at hB
              rcases hr.dvd_mul.mp hB with hqp | hB'd
              · exact absurd ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hqp)) hrq
              · exact dvd_mul_of_dvd_right hB'd 72
          obtain ⟨c, hc⟩ := hr_72B
          have hur : ((r : ℤ) : QuadRing 1) ∣ u - 1 := dvd_trans ⟨(c : ℤ), by rw [hc]; push_cast; rfl⟩ hu72B
          obtain ⟨t₁, t₂, hut⟩ := dvd_sub_iff_shift.mp hur
          rw [hut, nonThreePrimeFactor1Ring_periodic hr hr3]
          simpa using nonThreePrimeFactor1Ring_intCast hr hr3 (by simp : Nat.Coprime (1 : ℤ).natAbs r)
        have hprod_eq : ∀ L : List ℕ, (∀ r ∈ L, r ≠ q → nonThreePrimeFactor1Ring r u = 1) →
            (L.map (fun r => nonThreePrimeFactor1Ring r u)).prod = (nonThreePrimeFactor1Ring q u) ^ (L.count q) := by
          intro L
          induction L with
          | nil => intro _; simp
          | cons r rs ih =>
            intro hL
            simp only [List.map_cons, List.prod_cons, List.count_cons]
            by_cases hrq : r = q
            · subst hrq
              rw [beq_self_eq_true, if_pos rfl, pow_succ, mul_comm,
                ih (fun s hs hsq => hL s (by simp [hs]) hsq)]
            · rw [beq_eq_false_iff_ne.mpr hrq, if_neg (by simp), add_zero, hL r (by simp) hrq, one_mul,
                ih (fun s hs hsq => hL s (by simp [hs]) hsq)]
        rw [hprod_eq N3.primeFactorsList hother, hq_count]
      rw [hjac, hcub]; push_cast; rfl
    have hcop_q_72B : ∀ a : QuadRing 1, a.norm = q ∨ a.norm = q ^ 2 →
        IsCoprimeQuad a (((72 * B' : ℕ) : ℤ) : QuadRing 1) := by
      intro a ha
      apply isCoprimeQuad_of_coprime_norm (Or.inr rfl)
      rw [QuadRing.norm_intCast (hβ := Or.inr rfl), Int.natAbs_natCast]
      have hq72B : Nat.Coprime q (72 * B') := hq.coprime_iff_not_dvd.mpr fun hd => by
        rcases hq.dvd_mul.mp hd with h72 | hB'd
        · have h72' : q ∣ 2 ^ 3 * 3 ^ 2 := h72
          rcases hq.dvd_mul.mp h72' with h2p | h3p
          · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2p))
          · exact hq3ne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h3p))
        · exact hq_nd_B' hB'd
      rcases ha with h1 | h2
      · rw [h1]; exact hq72B.pow_right 2
      · rw [h2]; exact (hq72B.pow_left 2).pow_right 2
    constructor
    · -- Inert `q % 3 = 2` (`q ≥ 5`)
      intro hq3
      by_contra hnd
      have hcop_q_f := isCoprimeQuad_of_inert_not_dvd (Or.inr rfl) hq (inert1_of_prime hq3) hnd
      have hcop_q_72 := hcop_q_72B ((q : ℤ) : QuadRing 1)
        (Or.inr (by rw [QuadRing.norm_intCast (hβ := Or.inr rfl)]; simp))
      have hcop_all : IsCoprimeQuad ((q : ℤ) : QuadRing 1) ((((72 * B' : ℕ) : ℤ) : QuadRing 1) * f) :=
        isCoprimeQuad_symm (isCoprimeQuad_mul_left (Or.inr rfl)
          (isCoprimeQuad_symm hcop_q_72) (isCoprimeQuad_symm hcop_q_f))
      obtain ⟨g, hg_cop, hg_jac, hg_cub⟩ := exists_quadRingMod1_gen hq hq3 hq2
      obtain ⟨u, huq_sub, hu_rest⟩ := quadRing_crt (Or.inr rfl) hcop_all g 1
      have hu72B : (((72 * B' : ℕ) : ℤ) : QuadRing 1) ∣ u - 1 := dvd_trans (dvd_mul_right _ _) hu_rest
      have huf : f ∣ u - 1 := dvd_trans (dvd_mul_left _ _) hu_rest
      have hm_q := norm_mod_of_intCast_dvd_sub (Or.inr rfl) huq_sub
      have hu_cop_q : Nat.Coprime u.norm q := by
        have hmod : u.norm % q = g.norm % q := by
          have : ((u.norm % q : ℕ) : ℤ) = ((g.norm % q : ℕ) : ℤ) := by
            simpa [Int.ModEq, Int.natCast_emod] using hm_q
          exact Int.ofNat.inj this
        rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod, ← Nat.gcd_rec, Nat.gcd_comm]
        exact hg_cop
      have hu_copM : Nat.Coprime u.norm (36 * B₁.natAbs) := by
        rw [hB_fac]
        have hu72B_cop := nat_coprime_norm_of_intCast_dvd_sub_unit (Or.inr rfl) hu72B (by decide)
        exact (hu72B_cop.coprime_dvd_right ⟨2 * B', by ring⟩).mul_right
          ((hu_cop_q.pow_right eq_).mul_right (hu72B_cop.coprime_dvd_right (dvd_mul_left B' 72)))
      have heq := hf_per u 1 hu_copM (by rw [QuadRing.norm_one]; exact Nat.coprime_one_left _) huf
      rw [mc.map_one, hψ_at_q u hu72B hu_cop_q] at heq
      have hjac_u : jacobiSym (u.norm : ℤ) q = -1 := by rw [jacobiSym.mod_left' hm_q, hg_jac]
      obtain ⟨t₁, t₂, hut⟩ := dvd_sub_iff_shift.mp huq_sub
      have hcub_u : nonThreePrimeFactor1Ring q u = cubicMod1Ring q hq hq3 g := by
        simp only [nonThreePrimeFactor1Ring, dif_pos hq, dif_pos hq3, hut, cubicMod1Ring_periodic]
      rw [hjac_u, hcub_u] at heq
      exact neg_one_pow_mul_omega_ne_one heq_pos heq_le hg_cub (by simpa using heq)
    · -- Split `q % 3 = 1`
      intro hq1
      dsimp only
      set lam := (exists_primary1_of_prime hq hq1).choose
      have hlam : lam.norm = q := (exists_primary1_of_prime hq hq1).choose_spec.1
      have hlam_p : isPrimary1 lam := (exists_primary1_of_prime hq hq1).choose_spec.2.1
      have hlam_nc : ¬ lam ∣ lam.conj := lam_not_dvd_conj1 hq hlam hlam_p
      have hlam_cop_conj : IsCoprimeQuad lam lam.conj :=
        isCoprimeQuad_of_prime_norm_not_dvd (Or.inr rfl) hq hlam hlam_nc
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
      have hg_ord : orderOf g = q - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
          ZMod.card_units_eq_totient, Nat.totient_prime hq]
      have hq7 : 7 ≤ q := by rcases hq.odd_of_ne_two hq2 with ⟨k, hk⟩; have := hq.two_le; omega
      let gZ : ℤ := ((g : ZMod q).val : ℤ)
      have hgZ_mod : modPi (Or.inr rfl) hq lam hlam (gZ : QuadRing 1) = (g : ZMod q) := by
        rw [map_intCast]; simp [gZ]
      have hg_jac : jacobiSym gZ q = -1 := by
        rw [← jacobiSym.legendreSym.to_jacobiSym]
        refine (legendreSym.eq_neg_one_iff q).mpr ?_
        rintro ⟨a, ha⟩
        have ha' : (g : ZMod q) = a ^ 2 := by simpa [gZ, sq] using ha
        have ha0 : a ≠ 0 := fun h0 => g.ne_zero (by rw [ha', h0, zero_pow (by norm_num)])
        have h2q : 2 ∣ q - 1 := by rcases hq.odd_of_ne_two hq2 with ⟨k, hk⟩; exact ⟨k, by omega⟩
        have hgu : g ^ ((q - 1) / 2) = 1 := Units.ext <| by
          simp only [Units.val_pow_eq_pow_val, Units.val_one, ha', ← pow_mul, Nat.mul_div_cancel' h2q]
          exact ZMod.pow_card_sub_one_eq_one ha0
        have hle := Nat.le_of_dvd (by omega) (hg_ord ▸ orderOf_dvd_of_pow_eq_one hgu)
        omega
      have hchi_ne1 : chi3Ring hq hq1 lam hlam (g : ZMod q) ≠ 1 := by
        intro h1
        have h2 := congrArg (modPi (Or.inr rfl) hq lam hlam) h1
        rw [map_one, modPi_chi3Ring hq hq1 lam hlam] at h2
        have hgu : g ^ ((q - 1) / 3) = 1 := Units.ext (by simpa using h2)
        have hle := Nat.le_of_dvd (by omega) (hg_ord ▸ orderOf_dvd_of_pow_eq_one hgu)
        omega
      have hchi_val : chi3Ring hq hq1 lam hlam (g : ZMod q) = omega1 ∨
          chi3Ring hq hq1 lam hlam (g : ZMod q) = omega1 ^ 2 := by
        have hm := chi3Ring_mem_cubeUnits hq hq1 lam hlam g.ne_zero
        simp only [cubeUnitFinset, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact absurd h hchi_ne1
        · exact Or.inl h
        · exact Or.inr (by rw [h]; decide)
      constructor
      · -- `lam ∣ f`
        by_contra hnd
        have hcop_lam_f := isCoprimeQuad_of_prime_norm_not_dvd (Or.inr rfl) hq hlam hnd
        have hcop_all : IsCoprimeQuad lam ((((72 * B' : ℕ) : ℤ) : QuadRing 1) * lam.conj * f) :=
          isCoprimeQuad_symm (isCoprimeQuad_mul_left (Or.inr rfl)
            (isCoprimeQuad_mul_left (Or.inr rfl) (isCoprimeQuad_symm (hcop_q_72B lam (Or.inl hlam)))
              (isCoprimeQuad_symm hlam_cop_conj))
            (isCoprimeQuad_symm hcop_lam_f))
        obtain ⟨u, hulam, hu_rest⟩ := quadRing_crt (Or.inr rfl) hcop_all (gZ : QuadRing 1) 1
        have hu72B : (((72 * B' : ℕ) : ℤ) : QuadRing 1) ∣ u - 1 :=
          dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hu_rest
        have hulc : lam.conj ∣ u - 1 := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) hu_rest
        have huf : f ∣ u - 1 := dvd_trans (dvd_mul_left _ _) hu_rest
        have hmu : modPi (Or.inr rfl) hq lam hlam u = (g : ZMod q) := by
          obtain ⟨k, hk⟩ := hulam
          have hu_eq : u = (gZ : QuadRing 1) + lam * k := by linear_combination hk
          rw [hu_eq, map_add, map_mul, modPi_self, zero_mul, add_zero, hgZ_mod]
        have hmuc : modPi (Or.inr rfl) hq lam hlam u.conj = 1 := by
          obtain ⟨k, hk⟩ := hulc
          have hc : u.conj = 1 + lam * k.conj := by
            have h1 := congrArg QuadRing.conj hk
            have hsc : (u - 1).conj = u.conj - 1 := by
              apply QuadRing.ext
              · simp [QuadRing.conj]; ring
              · simp [QuadRing.conj]
            rw [hsc, QuadRing.conj_mul, QuadRing.conj_conj] at h1
            linear_combination h1
          rw [hc, map_add, map_mul, modPi_self, zero_mul, add_zero, map_one]
        have hunorm_mod : (u.norm : ZMod q) = (g : ZMod q) := by
          have h1 : modPi (Or.inr rfl) hq lam hlam ((u.norm : ℤ) : QuadRing 1) = (g : ZMod q) := by
            rw [QuadRing.norm_cast_int (hβ := Or.inr rfl), ← QuadRing.mul_conj, map_mul, hmu, hmuc, mul_one]
          simpa using h1
        have hu_cop_q : Nat.Coprime u.norm q :=
          (hq.coprime_iff_not_dvd.mpr fun hd => g.ne_zero (by rw [← hunorm_mod, (ZMod.natCast_eq_zero_iff u.norm q).mpr hd])).symm
        have hu_copM : Nat.Coprime u.norm (36 * B₁.natAbs) := by
          rw [hB_fac]
          have hu72B_cop := nat_coprime_norm_of_intCast_dvd_sub_unit (Or.inr rfl) hu72B (by decide)
          exact (hu72B_cop.coprime_dvd_right ⟨2 * B', by ring⟩).mul_right
            ((hu_cop_q.pow_right eq_).mul_right (hu72B_cop.coprime_dvd_right (dvd_mul_left B' 72)))
        have heq := hf_per u 1 hu_copM (by rw [QuadRing.norm_one]; exact Nat.coprime_one_left _) huf
        rw [mc.map_one, hψ_at_q u hu72B hu_cop_q] at heq
        have hjac_u : jacobiSym (u.norm : ℤ) q = -1 := by
          have hmod : (u.norm : ℤ) ≡ gZ [ZMOD (q : ℤ)] :=
            (ZMod.intCast_eq_intCast_iff _ _ q).mp (by simpa [gZ] using hunorm_mod)
          rw [jacobiSym.mod_left' hmod, hg_jac]
        have hcub_u : nonThreePrimeFactor1Ring q u = chi3Ring hq hq1 lam hlam (g : ZMod q) := by
          simp only [nonThreePrimeFactor1Ring, dif_pos hq, dif_neg (by omega : ¬ q % 3 = 2), dif_pos hq1,
            cubicSplit1Ring]
          change chi3Ring hq hq1 lam hlam (modPi (Or.inr rfl) hq lam hlam u) *
              (chi3Ring hq hq1 lam hlam (modPi (Or.inr rfl) hq lam hlam u.conj)).conj = _
          rw [hmu, hmuc, chi3Ring_one, show (1 : QuadRing 1).conj = 1 by decide, mul_one]
        rw [hjac_u, hcub_u] at heq
        exact neg_one_pow_mul_omega_ne_one heq_pos heq_le hchi_val (by simpa using heq)
      · -- `lam.conj ∣ f`
        by_contra hnd
        have hlamc_norm : lam.conj.norm = q := by rw [QuadRing.norm_conj]; exact hlam
        have hcop_lamc_f := isCoprimeQuad_of_prime_norm_not_dvd (Or.inr rfl) hq hlamc_norm hnd
        have hcop_all : IsCoprimeQuad lam.conj ((((72 * B' : ℕ) : ℤ) : QuadRing 1) * lam * f) :=
          isCoprimeQuad_symm (isCoprimeQuad_mul_left (Or.inr rfl)
            (isCoprimeQuad_mul_left (Or.inr rfl) (isCoprimeQuad_symm (hcop_q_72B lam.conj (Or.inl hlamc_norm)))
              hlam_cop_conj)
            (isCoprimeQuad_symm hcop_lamc_f))
        obtain ⟨u, hulamc, hu_rest⟩ := quadRing_crt (Or.inr rfl) hcop_all (gZ : QuadRing 1) 1
        have hu72B : (((72 * B' : ℕ) : ℤ) : QuadRing 1) ∣ u - 1 :=
          dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hu_rest
        have hulam : lam ∣ u - 1 := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) hu_rest
        have huf : f ∣ u - 1 := dvd_trans (dvd_mul_left _ _) hu_rest
        have hmu : modPi (Or.inr rfl) hq lam hlam u = 1 := by
          obtain ⟨k, hk⟩ := hulam
          have hu_eq : u = 1 + lam * k := by linear_combination hk
          rw [hu_eq, map_add, map_mul, modPi_self, zero_mul, add_zero, map_one]
        have hmuc : modPi (Or.inr rfl) hq lam hlam u.conj = (g : ZMod q) := by
          obtain ⟨k, hk⟩ := hulamc
          have hc : u.conj = (gZ : QuadRing 1) + lam * k.conj := by
            have h1 := congrArg QuadRing.conj hk
            have hsc : (u - (gZ : QuadRing 1)).conj = u.conj - (gZ : QuadRing 1) := by
              apply QuadRing.ext
              · simp [QuadRing.conj]; ring
              · simp [QuadRing.conj]
            rw [hsc, QuadRing.conj_mul, QuadRing.conj_conj] at h1
            linear_combination h1
          rw [hc, map_add, map_mul, modPi_self, zero_mul, add_zero, hgZ_mod]
        have hunorm_mod : (u.norm : ZMod q) = (g : ZMod q) := by
          have h1 : modPi (Or.inr rfl) hq lam hlam ((u.norm : ℤ) : QuadRing 1) = (g : ZMod q) := by
            rw [QuadRing.norm_cast_int (hβ := Or.inr rfl), ← QuadRing.mul_conj, map_mul, hmu, hmuc, one_mul]
          simpa using h1
        have hu_cop_q : Nat.Coprime u.norm q :=
          (hq.coprime_iff_not_dvd.mpr fun hd => g.ne_zero (by rw [← hunorm_mod, (ZMod.natCast_eq_zero_iff u.norm q).mpr hd])).symm
        have hu_copM : Nat.Coprime u.norm (36 * B₁.natAbs) := by
          rw [hB_fac]
          have hu72B_cop := nat_coprime_norm_of_intCast_dvd_sub_unit (Or.inr rfl) hu72B (by decide)
          exact (hu72B_cop.coprime_dvd_right ⟨2 * B', by ring⟩).mul_right
            ((hu_cop_q.pow_right eq_).mul_right (hu72B_cop.coprime_dvd_right (dvd_mul_left B' 72)))
        have heq := hf_per u 1 hu_copM (by rw [QuadRing.norm_one]; exact Nat.coprime_one_left _) huf
        rw [mc.map_one, hψ_at_q u hu72B hu_cop_q] at heq
        have hjac_u : jacobiSym (u.norm : ℤ) q = -1 := by
          have hmod : (u.norm : ℤ) ≡ gZ [ZMOD (q : ℤ)] :=
            (ZMod.intCast_eq_intCast_iff _ _ q).mp (by simpa [gZ] using hunorm_mod)
          rw [jacobiSym.mod_left' hmod, hg_jac]
        have hcub_u : nonThreePrimeFactor1Ring q u = (chi3Ring hq hq1 lam hlam (g : ZMod q)).conj := by
          simp only [nonThreePrimeFactor1Ring, dif_pos hq, dif_neg (by omega : ¬ q % 3 = 2), dif_pos hq1,
            cubicSplit1Ring]
          change chi3Ring hq hq1 lam hlam (modPi (Or.inr rfl) hq lam hlam u) *
              (chi3Ring hq hq1 lam hlam (modPi (Or.inr rfl) hq lam hlam u.conj)).conj = _
          rw [hmu, hmuc, chi3Ring_one, one_mul]
        rw [hjac_u, hcub_u] at heq
        have hconj_val : (chi3Ring hq hq1 lam hlam (g : ZMod q)).conj = omega1 ∨
            (chi3Ring hq hq1 lam hlam (g : ZMod q)).conj = omega1 ^ 2 := by
          rcases hchi_val with h | h <;> rw [h]
          · right; decide
          · left; decide
        exact neg_one_pow_mul_omega_ne_one heq_pos heq_le hconj_val (by simpa using heq)
  -- Step 4: Conclude `IsCoprimeQuad z f → Nat.Coprime z.norm mc.M`
  intro z hzf
  by_contra hnc
  obtain ⟨q, hq, hqz, hqM⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  change q ∣ 36 * B₁.natAbs at hqM
  by_cases hq2 : q = 2
  · subst hq2
    have hgn := hzf ((2 : ℤ) : QuadRing 1) (dvd_inert1_of_dvd_norm Nat.prime_two (by norm_num) hqz) h2_dvd
    rw [QuadRing.norm_intCast (hβ := Or.inr rfl)] at hgn; norm_num at hgn
  · by_cases hq3 : q = 3
    · subst hq3
      exact absurd (hzf ⟨1, 1⟩ (dvd_one_add_omega_of_three_dvd_norm hqz) h3_dvd) (by decide)
    · have hqB : q ∣ B₁.natAbs := by
        rcases hq.dvd_mul.mp hqM with h36 | hB
        · have h36' : q ∣ 2 ^ 2 * 3 ^ 2 := h36
          rcases hq.dvd_mul.mp h36' with h2p | h3p
          · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2p)) hq2
          · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h3p)) hq3
        · exact hB
      have hmod3 : q % 3 = 1 ∨ q % 3 = 2 := by
        have : q % 3 ≠ 0 := fun h0 => hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (Nat.dvd_of_mod_eq_zero h0)).symm
        omega
      rcases hmod3 with hq1 | hq2m
      · obtain ⟨hlam_f, hlamc_f⟩ := (hq_dvd_f q hq hq2 hq3 hqB).2 hq1
        set lam := (exists_primary1_of_prime hq hq1).choose
        have hlam : lam.norm = q := (exists_primary1_of_prime hq hq1).choose_spec.1
        rcases dvd_split_or_conj_of_dvd_norm (Or.inr rfl) hq lam hlam hqz with h1 | h2
        · exact hq.ne_one (hlam ▸ hzf lam h1 hlam_f)
        · exact hq.ne_one ((QuadRing.norm_conj lam ▸ hlam) ▸ hzf lam.conj h2 hlamc_f)
      · have hqf := (hq_dvd_f q hq hq2 hq3 hqB).1 hq2m
        have hgn := hzf ((q : ℤ) : QuadRing 1) (dvd_inert1_of_dvd_norm hq hq2m hqz) hqf
        rw [QuadRing.norm_intCast (hβ := Or.inr rfl), Int.natAbs_natCast] at hgn
        have := hq.two_le; nlinarith

/- ==========================================================================
   Part 6C.4: Multiplicativity of `E.LFunction` and Full CM Functional Equations
   ========================================================================== -/

private lemma LFunction_rat_isMultiplicative (W : WeierstrassCurve ℚ) :
    W.LFunction.IsMultiplicative := by
  unfold WeierstrassCurve.LFunction
  refine ArithmeticFunction.isMultiplicative_eulerProduct _ fun v => ?_
  unfold WeierstrassCurve.localEulerFactor
  have hcard : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = primeOfV v :=
    card_residueField_adicCompletion v
  have hp : IsPrimePow (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) := by
    rw [hcard]; exact (primeOfV_prime v).isPrimePow
  have hc1 : ((W.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)).constantCoeff = 1 := by
    simp [WeierstrassCurve.localPowerSeries, PowerSeries.constantCoeff_invOfUnit]
  exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ hp _ hc1

private lemma multChar_coeff_eq_LFunction_all {β : ℕ} (mc : QuadRing.MultCharData β) (E : WeierstrassCurve ℚ)
    (hprime_pow : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k → mc.coeff (p ^ k) = (E.LFunction (p ^ k) : ℂ)) :
    ∀ n : ℕ, 1 ≤ n → mc.coeff n = (E.LFunction n : ℂ) := by
  have hmul := LFunction_rat_isMultiplicative E
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases eq_or_ne n 1 with rfl | hn1
    · rw [mc.coeff_one, hmul.1, Int.cast_one]
    · set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      have : Fact p.Prime := ⟨hp⟩
      set k := padicValNat p n
      have hpn : p ∣ n := Nat.minFac_dvd n
      have hk1 : 1 ≤ k := one_le_padicValNat_of_dvd (by omega) hpn
      have hpk_dvd : p ^ k ∣ n := pow_padicValNat_dvd
      obtain ⟨m, hm⟩ := hpk_dvd
      have hm_pos : 1 ≤ m := by
        by_contra h0; have hm0 : m = 0 := by omega
        rw [hm0, mul_zero] at hm; omega
      have hpm : ¬ (p ∣ m) := by
        intro hd
        have h1 : p ^ (k + 1) ∣ n := by
          obtain ⟨c, hc⟩ := hd; rw [hm, hc]; exact ⟨c, by ring⟩
        have hle := padicValNat_dvd_iff_le (by omega : n ≠ 0) |>.mp h1
        omega
      have hcop : Nat.Coprime (p ^ k) m := (hp.coprime_iff_not_dvd.mpr hpm).pow_left k
      have hm_lt : m < n := by
        have hp2 : 2 ≤ p ^ k := (hp.two_le).trans (Nat.le_self_pow (by omega) p)
        nlinarith
      rw [hm, mc.coeff_mul_coprime hcop, hmul.2 hcop, Int.cast_mul, hprime_pow p hp k hk1, ih m hm_lt hm_pos]

/-- Full analytic continuation + functional equation + vertical strip bound for `y² = x³ + A x` (`A ≠ 0`). -/
private theorem cm_funcEq_j1728 (A : ℤ) (hA : A ≠ 0) :
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), 0⟩
    ∃ (A₀ : ℝ) (ε : ℂ) (F : ℂ → ℂ), 0 < A₀ ∧ ‖ε‖ = 1 ∧ Differentiable ℂ F ∧
      (∀ s : ℂ, 3 ≤ s.re → F s = Gamma s * E.LSeries s) ∧
      (∀ s : ℂ, F s = ε * (A₀ : ℂ) ^ (2 - 2 * s) * F (2 - s)) ∧
      ∃ M ≥ 0, ∃ D : ℝ, ∀ s : ℂ, s.re ∈ Icc (-1 : ℝ) 3 →
        ‖F s‖ ≤ M * Real.exp (D * |s.im|) := by
  intro E
  obtain ⟨d, A₀, hd_pos, hA_eq, hA0_ne, hA0_pf⟩ := exists_pow_free_int (k := 4) (by norm_num) A hA
  let mc : QuadRing.MultCharData 0 := multCharA A₀ hA0_ne
  have hA0_pf' : ∀ p : ℕ, p.Prime → ¬ (p ^ 4 ∣ A₀.natAbs) := fun p hp hd =>
    hA0_pf p hp (Int.dvd_natAbs.mp (by exact_mod_cast hd))
  have hpc_ne := exists_primCondData mc (multCharA_conj A₀ hA0_ne) (multCharA_norm_one A₀ hA0_ne)
    (multCharA_hram A₀ hA0_ne hA0_pf')
  obtain ⟨pc⟩ := hpc_ne
  refine exists_funcEq_of_multChar mc pc (multCharA_conj A₀ hA0_ne) (multCharA_norm_one A₀ hA0_ne) E ?_
  refine multChar_coeff_eq_LFunction_all mc E fun p hp k hk => ?_
  have hL : E.LFunction (p ^ k) =
      ((E.baseChange ((vOfPrime hp).adicCompletion ℚ)).localPowerSeries
        ((vOfPrime hp).adicCompletionIntegers ℚ)).coeff k :=
    LFunction_prime_pow_eq_localPowerSeries E hp k
  rw [hL]
  set v := vOfPrime hp
  set K := v.adicCompletion ℚ
  set R := v.adicCompletionIntegers ℚ
  have hpv : primeOfV v = p := primeOfV_vOfPrime hp
  have hd_ne : algebraMap ℚ K (d : ℚ) ≠ 0 :=
    (map_ne_zero (algebraMap ℚ K)).mpr (Nat.cast_ne_zero.mpr hd_pos.ne')
  let C_iso : WeierstrassCurve.VariableChange K := ⟨Units.mk0 (algebraMap ℚ K (d : ℚ)) hd_ne, 0, 0, 0⟩
  have hiso : C_iso • (E.baseChange K) = (WeierstrassCurve.mk 0 0 0 (A₀ : ℚ) 0).baseChange K := by
    ext
    · simp [C_iso, E, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_a₁]
    · simp [C_iso, E, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_a₂]
    · simp [C_iso, E, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_a₃]
    · simp only [C_iso, E, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_a₄,
        WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
        WeierstrassCurve.map_a₄, map_zero, mul_zero, sub_zero, add_zero,
        zero_pow (by norm_num : 2 ≠ 0), Units.val_inv_eq_inv_val, Units.val_mk0]
      have hA_K : algebraMap ℚ K (A : ℚ) = algebraMap ℚ K (d : ℚ) ^ 4 * algebraMap ℚ K (A₀ : ℚ) := by
        rw [hA_eq]; push_cast; simp
      rw [hA_K, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 4 hd_ne), one_mul]
    · simp [C_iso, E, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_a₆]
  by_cases hbad : p ∣ 8 * A₀.natAbs
  · have hloc : (E.baseChange K).localPolynomial R = 1 :=
      curveA_additive_at_bad v A₀ hA0_ne hA0_pf (hpv ▸ hbad) _ C_iso hiso
    rw [mc.coeff_prime_pow_of_dvd hp hbad hk, WeierstrassCurve.localPowerSeries, hloc,
      invOfUnit_one_coeff hk, Int.cast_zero]
  · have : Fact p.Prime := ⟨hp⟩
    have hloc := curveA_good_localPolynomial v hpv A₀ hbad _ C_iso hiso
    have hp2 : p ≠ 2 := fun h2 => hbad (by rw [h2]; exact ⟨4 * A₀.natAbs, by ring⟩)
    have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by have := hp.eq_two_or_odd.resolve_left hp2; omega
    rcases hmod4 with hp4 | hp4
    · obtain ⟨ϖ, hϖn, hϖp, hsplit⟩ := exists_primary0_of_prime hp hp4
      rw [mc.coeff_prime_pow_split hp hϖn hsplit k]
      obtain ⟨hsum, hprod⟩ := multCharA_phi_split A₀ hA0_ne hp4 ϖ hϖn hϖp hbad
      dsimp only at hloc
      rw [WeierstrassCurve.localPowerSeries, hloc]
      symm
      exact invOfUnit_quad_eq_geom _ (p : ℤ) (mc.phi ϖ) (mc.phi ϖ.conj)
        (by simpa using hsum) (by simpa using hprod) k
    · have hinert := inert0_of_prime hp4
      rw [mc.coeff_prime_pow_inert hp hinert k, multCharA_phi_inert A₀ hA0_ne hp hp4 hbad]
      have hap0 : -(∑ x : ZMod p, chi2Int p (x ^ 3 + (A₀ : ZMod p) * x)) = 0 := by
        rw [ap_curveA_inert hp4 A₀, neg_zero]
      dsimp only at hloc
      rw [WeierstrassCurve.localPowerSeries, hloc, hap0]
      symm
      simpa using invOfUnit_quad_zero_coeff (p : ℤ) k

/-- Full analytic continuation + functional equation + vertical strip bound for `y² = x³ + B` (`B ≠ 0`). -/
private theorem cm_funcEq_j0 (B : ℤ) (hB : B ≠ 0) :
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, 0, (B : ℚ)⟩
    ∃ (A₀ : ℝ) (ε : ℂ) (F : ℂ → ℂ), 0 < A₀ ∧ ‖ε‖ = 1 ∧ Differentiable ℂ F ∧
      (∀ s : ℂ, 3 ≤ s.re → F s = Gamma s * E.LSeries s) ∧
      (∀ s : ℂ, F s = ε * (A₀ : ℂ) ^ (2 - 2 * s) * F (2 - s)) ∧
      ∃ M ≥ 0, ∃ D : ℝ, ∀ s : ℂ, s.re ∈ Icc (-1 : ℝ) 3 →
        ‖F s‖ ≤ M * Real.exp (D * |s.im|) := by
  intro E
  obtain ⟨d, B₁, hd_pos, hB_eq, hB1_ne, hB1_pf⟩ := exists_pow_free_int (k := 6) (by norm_num) B hB
  by_cases hgood2 : 16 ∣ B₁ ∧ (B₁ / 16) % 4 = 1
  · let B₀ : ℤ := B₁ / 16
    have hB1_16 : B₁ = 16 * B₀ := by obtain ⟨c, hc⟩ := hgood2.1; dsimp only [B₀]; rw [hc]; omega
    have hB0_ne : B₀ ≠ 0 := by intro h0; rw [h0, mul_zero] at hB1_16; exact hB1_ne hB1_16
    have hB0_mod4 : B₀ % 4 = 1 := hgood2.2
    have hB0_pf : ∀ p : ℕ, p.Prime → ¬ (p ^ 6 ∣ B₀.natAbs) := fun p hp hd =>
      hB1_pf p hp (by
        rw [hB1_16]
        exact dvd_mul_of_dvd_right (Int.dvd_natAbs.mp (by exact_mod_cast hd)) 16)
    let mc : QuadRing.MultCharData 1 := multCharB_good2 B₀ hB0_ne hB0_mod4
    obtain ⟨pc⟩ := exists_primCondData mc (multCharB_good2_conj B₀ hB0_ne hB0_mod4)
      (multCharB_good2_norm_one B₀ hB0_ne hB0_mod4) (multCharB_good2_hram B₀ hB0_ne hB0_mod4 hB0_pf)
    refine exists_funcEq_of_multChar mc pc (multCharB_good2_conj B₀ hB0_ne hB0_mod4)
      (multCharB_good2_norm_one B₀ hB0_ne hB0_mod4) E ?_
    refine multChar_coeff_eq_LFunction_all mc E fun p hp k hk => ?_
    have hL : E.LFunction (p ^ k) =
        ((E.baseChange ((vOfPrime hp).adicCompletion ℚ)).localPowerSeries
          ((vOfPrime hp).adicCompletionIntegers ℚ)).coeff k :=
      LFunction_prime_pow_eq_localPowerSeries E hp k
    rw [hL]
    set v := vOfPrime hp
    set K := v.adicCompletion ℚ
    set R := v.adicCompletionIntegers ℚ
    have hpv : primeOfV v = p := primeOfV_vOfPrime hp
    have hd_ne : algebraMap ℚ K (d : ℚ) ≠ 0 :=
      (map_ne_zero (algebraMap ℚ K)).mpr (Nat.cast_ne_zero.mpr hd_pos.ne')
    let C_iso : WeierstrassCurve.VariableChange K := ⟨Units.mk0 (algebraMap ℚ K (d : ℚ)) hd_ne, 0, 0, 0⟩
    have hiso : C_iso • (E.baseChange K) = (WeierstrassCurve.mk 0 0 0 0 (B₁ : ℚ)).baseChange K := by
      ext
      · simp [C_iso, E, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_a₁]
      · simp [C_iso, E, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_a₂]
      · simp [C_iso, E, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_a₃]
      · simp [C_iso, E, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_a₄]
      · simp only [C_iso, E, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_a₆,
          WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
          WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, mul_zero, add_zero,
          sub_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0),
          Units.val_inv_eq_inv_val, Units.val_mk0]
        have hB_K : algebraMap ℚ K (B : ℚ) = algebraMap ℚ K (d : ℚ) ^ 6 * algebraMap ℚ K (B₁ : ℚ) := by
          rw [hB_eq]; push_cast; simp
        rw [hB_K, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 6 hd_ne), one_mul]
    by_cases hbad : p ∣ 9 * B₀.natAbs
    · have hbad_v : primeOfV v = 3 ∨ (primeOfV v ≠ 2 ∧ primeOfV v ∣ B₁.natAbs) ∨
          (primeOfV v = 2 ∧ ¬ (16 ∣ B₁ ∧ (B₁ / 16) % 4 = 1)) := by
        rw [hpv]
        rcases hp.dvd_mul.mp hbad with h9 | hB0d
        · left; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
            (hp.dvd_of_dvd_pow (show p ∣ 3 ^ 2 from h9))
        · right; left
          refine ⟨fun h2 => ?_, by rw [hB1_16, Int.natAbs_mul]; exact dvd_mul_of_dvd_right hB0d _⟩
          rw [h2] at hB0d; have hodd : B₀.natAbs % 2 = 1 := by omega
          obtain ⟨q, hq⟩ := hB0d; omega
      have hloc := curveB_additive_at_bad v B₁ hB1_ne hB1_pf hbad_v _ C_iso hiso
      rw [mc.coeff_prime_pow_of_dvd hp hbad hk, WeierstrassCurve.localPowerSeries, hloc,
        invOfUnit_one_coeff hk, Int.cast_zero]
    · have hp3 : p ≠ 3 := fun h3 => hbad (by rw [h3]; exact ⟨3 * B₀.natAbs, by ring⟩)
      have hpB0 : ¬ (p ∣ B₀.natAbs) := fun h => hbad (dvd_mul_of_dvd_right h 9)
      by_cases hp2 : p = 2
      · have hp3_mod : p % 3 = 2 := by omega
        have hinert := inert1_of_prime hp3_mod
        rw [mc.coeff_prime_pow_inert hp hinert k,
          multCharB_good2_phi_inert B₀ hB0_ne hB0_mod4 hp hp3_mod hbad]
        have hiso16 : C_iso • (E.baseChange K) =
            (WeierstrassCurve.mk 0 0 0 0 ((16 * B₀ : ℤ) : ℚ)).baseChange K := by rw [hiso, hB1_16]
        have hloc := curveB_good_two_localPolynomial v (hpv.trans hp2) B₀ hB0_mod4 _ C_iso hiso16
        rw [WeierstrassCurve.localPowerSeries, hloc, hp2]
        symm
        simpa using invOfUnit_quad_zero_coeff (2 : ℤ) k
      · have hpB1 : ¬ (p ∣ B₁.natAbs) := by
          rw [hB1_16, Int.natAbs_mul]; intro hd
          rcases hp.dvd_mul.mp hd with h16 | h0
          · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
              (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 4 from h16)))
          · exact hpB0 h0
        have : Fact p.Prime := ⟨hp⟩
        have hloc := curveB_good_odd_localPolynomial v hpv B₁ hp2 hp3 hpB1 _ C_iso hiso
        have hmod3 : p % 3 = 1 ∨ p % 3 = 2 := by
          have : p % 3 ≠ 0 := fun h0 =>
            hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
          omega
        rcases hmod3 with hp3m | hp3m
        · obtain ⟨ϖ, hϖn, hϖp, hsplit⟩ := exists_primary1_of_prime hp hp3m
          rw [mc.coeff_prime_pow_split hp hϖn hsplit k]
          obtain ⟨hsum, hprod⟩ := multCharB_good2_phi_split B₀ hB0_ne hB0_mod4 hp3m ϖ hϖn hϖp hbad
          dsimp only at hloc
          rw [WeierstrassCurve.localPowerSeries, hloc, hB1_16]
          symm
          exact invOfUnit_quad_eq_geom _ (p : ℤ) (mc.phi ϖ) (mc.phi ϖ.conj)
            (by simpa using hsum) (by simpa using hprod) k
        · have hinert := inert1_of_prime hp3m
          rw [mc.coeff_prime_pow_inert hp hinert k,
            multCharB_good2_phi_inert B₀ hB0_ne hB0_mod4 hp hp3m hbad]
          have hap0 : -(∑ x : ZMod p, chi2Int p (x ^ 3 + (B₁ : ZMod p))) = 0 := by
            rw [ap_curveB_inert hp3m hp2 B₁, neg_zero]
          dsimp only at hloc
          rw [WeierstrassCurve.localPowerSeries, hloc, hap0]
          symm
          simpa using invOfUnit_quad_zero_coeff (p : ℤ) k
  · let mc : QuadRing.MultCharData 1 := multCharB_bad2 B₁ hB1_ne
    have hB1_pf' : ∀ p : ℕ, p.Prime → ¬ (p ^ 6 ∣ B₁.natAbs) := fun p hp hd =>
      hB1_pf p hp (Int.dvd_natAbs.mp (by exact_mod_cast hd))
    obtain ⟨pc⟩ := exists_primCondData mc (multCharB_bad2_conj B₁ hB1_ne)
      (multCharB_bad2_norm_one B₁ hB1_ne) (multCharB_bad2_hram B₁ hB1_ne hB1_pf' hgood2)
    refine exists_funcEq_of_multChar mc pc (multCharB_bad2_conj B₁ hB1_ne)
      (multCharB_bad2_norm_one B₁ hB1_ne) E ?_
    refine multChar_coeff_eq_LFunction_all mc E fun p hp k hk => ?_
    have hL : E.LFunction (p ^ k) =
        ((E.baseChange ((vOfPrime hp).adicCompletion ℚ)).localPowerSeries
          ((vOfPrime hp).adicCompletionIntegers ℚ)).coeff k :=
      LFunction_prime_pow_eq_localPowerSeries E hp k
    rw [hL]
    set v := vOfPrime hp
    set K := v.adicCompletion ℚ
    set R := v.adicCompletionIntegers ℚ
    have hpv : primeOfV v = p := primeOfV_vOfPrime hp
    have hd_ne : algebraMap ℚ K (d : ℚ) ≠ 0 :=
      (map_ne_zero (algebraMap ℚ K)).mpr (Nat.cast_ne_zero.mpr hd_pos.ne')
    let C_iso : WeierstrassCurve.VariableChange K := ⟨Units.mk0 (algebraMap ℚ K (d : ℚ)) hd_ne, 0, 0, 0⟩
    have hiso : C_iso • (E.baseChange K) = (WeierstrassCurve.mk 0 0 0 0 (B₁ : ℚ)).baseChange K := by
      ext
      · simp [C_iso, E, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_a₁]
      · simp [C_iso, E, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_a₂]
      · simp [C_iso, E, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_a₃]
      · simp [C_iso, E, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_a₄]
      · simp only [C_iso, E, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_a₆,
          WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
          WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, mul_zero, add_zero,
          sub_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0),
          Units.val_inv_eq_inv_val, Units.val_mk0]
        have hB_K : algebraMap ℚ K (B : ℚ) = algebraMap ℚ K (d : ℚ) ^ 6 * algebraMap ℚ K (B₁ : ℚ) := by
          rw [hB_eq]; push_cast; simp
        rw [hB_K, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 6 hd_ne), one_mul]
    by_cases hbad : p ∣ 36 * B₁.natAbs
    · have hbad_v : primeOfV v = 3 ∨ (primeOfV v ≠ 2 ∧ primeOfV v ∣ B₁.natAbs) ∨
          (primeOfV v = 2 ∧ ¬ (16 ∣ B₁ ∧ (B₁ / 16) % 4 = 1)) := by
        rw [hpv]
        by_cases hp2 : p = 2
        · right; right; exact ⟨hp2, hgood2⟩
        · rcases hp.dvd_mul.mp hbad with h36 | hB1d
          · left
            have h36' : p ∣ 2 ^ 2 * 3 ^ 2 := h36
            rcases hp.dvd_mul.mp h36' with h2 | h3
            · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)) hp2
            · exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3)
          · right; left; exact ⟨hp2, hB1d⟩
      have hloc := curveB_additive_at_bad v B₁ hB1_ne hB1_pf hbad_v _ C_iso hiso
      rw [mc.coeff_prime_pow_of_dvd hp hbad hk, WeierstrassCurve.localPowerSeries, hloc,
        invOfUnit_one_coeff hk, Int.cast_zero]
    · have hp2 : p ≠ 2 := fun h2 => hbad (by rw [h2]; exact ⟨18 * B₁.natAbs, by ring⟩)
      have hp3 : p ≠ 3 := fun h3 => hbad (by rw [h3]; exact ⟨12 * B₁.natAbs, by ring⟩)
      have hpB1 : ¬ (p ∣ B₁.natAbs) := fun h => hbad (dvd_mul_of_dvd_right h 36)
      have : Fact p.Prime := ⟨hp⟩
      have hloc := curveB_good_odd_localPolynomial v hpv B₁ hp2 hp3 hpB1 _ C_iso hiso
      have hmod3 : p % 3 = 1 ∨ p % 3 = 2 := by
        have : p % 3 ≠ 0 := fun h0 =>
          hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
        omega
      rcases hmod3 with hp3m | hp3m
      · obtain ⟨ϖ, hϖn, hϖp, hsplit⟩ := exists_primary1_of_prime hp hp3m
        rw [mc.coeff_prime_pow_split hp hϖn hsplit k]
        obtain ⟨hsum, hprod⟩ := multCharB_bad2_phi_split B₁ hB1_ne hp3m ϖ hϖn hϖp hbad
        dsimp only at hloc
        rw [WeierstrassCurve.localPowerSeries, hloc]
        symm
        exact invOfUnit_quad_eq_geom _ (p : ℤ) (mc.phi ϖ) (mc.phi ϖ.conj)
          (by simpa using hsum) (by simpa using hprod) k
      · have hinert := inert1_of_prime hp3m
        rw [mc.coeff_prime_pow_inert hp hinert k,
          multCharB_bad2_phi_inert B₁ hB1_ne hp hp3m hbad]
        have hap0 : -(∑ x : ZMod p, chi2Int p (x ^ 3 + (B₁ : ZMod p))) = 0 := by
          rw [ap_curveB_inert hp3m hp2 B₁, neg_zero]
        dsimp only at hloc
        rw [WeierstrassCurve.localPowerSeries, hloc, hap0]
        symm
        simpa using invOfUnit_quad_zero_coeff (p : ℤ) k

end VerifyChars

/- ==========================================================================
   Part 6D.1: L-Function Transport Along Number-Field Isomorphisms & Variable Changes
   (Transport lemmas `heightOne_asIdeal_map`, `adicValuation_eq_of_ringEquiv`,
   `isIntegral_map_of_commute`, `continuous_of_valued_ringHom`, `adicCompletion_transport`,
   `card_point_variableChange_eq`, `splitPoly_variableChange`,
   `localPolynomial_eq_of_isMinimal`, `localPolynomial_eq_of_isMinimal_eq`,
   `localEulerFactor_map_eq`, and `LFunction_map_eq` adapted from @carterleffen's
   `WeierstrassCurve.Affine.NumberField.weakBSD.R1.lean`.)
   ========================================================================== -/

section LSeriesTransport

open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField

private lemma heightOne_asIdeal_map {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (v : HeightOneSpectrum R) :
    (HeightOneSpectrum.equivOfRingEquiv e v).asIdeal = v.asIdeal.map e.toRingHom := by
  change v.asIdeal.comap e.symm.toRingHom = _
  exact Ideal.comap_symm e

private lemma adicValuation_eq_of_ringEquiv {R S F L : Type*}
    [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
    [Field F] [Field L] [Algebra R F] [Algebra S L] [IsFractionRing R F] [IsFractionRing S L]
    (eR : R ≃+* S) (eF : F ≃+* L)
    (he : ∀ a, eF (algebraMap R F a) = algebraMap S L (eR a))
    (v : HeightOneSpectrum R) (x : F) :
    (HeightOneSpectrum.equivOfRingEquiv eR v).valuation L (eF x) = v.valuation F x := by
  classical
  let w := HeightOneSpectrum.equivOfRingEquiv eR v
  let φ : Ideal R ≃* Ideal S :=
    { toFun := Ideal.map eR.toRingHom
      invFun := Ideal.comap eR.toRingHom
      left_inv := fun _ ↦ Ideal.comap_map_of_bijective eR.toRingHom eR.bijective
      right_inv := Ideal.map_comap_eq_self_of_equiv eR
      map_mul' := Ideal.map_mul eR.toRingHom }
  have hv (a : R) : (HeightOneSpectrum.equivOfRingEquiv eR v).intValuation (eR a) = v.intValuation a := by
    by_cases ha : a = 0
    · simp [ha]
    change w.intValuation (eR a) = v.intValuation a
    rw [w.intValuation_eq_exp_neg_multiplicity ((map_ne_zero_iff eR eR.injective).mpr ha),
      v.intValuation_eq_exp_neg_multiplicity ha]
    have hm := emultiplicity_map_eq φ (a := v.asIdeal) (b := Ideal.span {a})
    change emultiplicity (v.asIdeal.map eR.toRingHom) ((Ideal.span {a}).map eR.toRingHom) = _ at hm
    rw [← heightOne_asIdeal_map, Ideal.map_span, Set.image_singleton] at hm
    change emultiplicity w.asIdeal (Ideal.span {eR a}) = _ at hm
    rw [multiplicity_eq_of_emultiplicity_eq hm]
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective R x
  simp only [map_div₀, he, HeightOneSpectrum.valuation_of_algebraMap, hv]

private lemma isIntegral_map_of_commute {R S F L : Type*} [CommRing R] [CommRing S]
    [Field F] [Field L] [Algebra R F] [Algebra S L] (eR : R →+* S) (eF : F →+* L)
    (he : eF.comp (algebraMap R F) = (algebraMap S L).comp eR)
    {W : WeierstrassCurve F} (h : IsIntegral R W) : IsIntegral S (W.map eF) := by
  obtain ⟨U, rfl⟩ := h.integral
  exact ⟨⟨U.map eR, by simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, he]⟩⟩

private lemma continuous_of_valued_ringHom {A B Γ : Type*}
    [Ring A] [Ring B] [LinearOrderedCommGroupWithZero Γ]
    [Valued A Γ] [Valued B Γ] (f : A →+* B)
    (hs : Function.Surjective (Valued.v : Valuation A Γ))
    (hf : ∀ a, Valued.v (f a) = (Valued.v : Valuation A Γ) a) : Continuous f := by
  apply (uniformContinuous_of_continuousAt_zero f.toAddMonoidHom ?_).continuous
  simp only [ContinuousAt, map_zero]
  rw [(Valued.hasBasis_nhds_zero A Γ).tendsto_iff (Valued.hasBasis_nhds_zero B Γ)]
  intro γ _
  obtain ⟨a, ha⟩ := hs (MonoidWithZeroHom.ValueGroup₀.embedding γ.val)
  have ha' : (Valued.v : Valuation A Γ) a =
      MonoidWithZeroHom.ValueGroup₀.embedding γ.val := ha
  have hn : (Valued.v (R := A)).restrict a ≠ 0 := by
    intro hz
    have hh := congrArg (fun y ↦ MonoidWithZeroHom.ValueGroup₀.embedding y) hz
    change _ = MonoidWithZeroHom.ValueGroup₀.embedding 0 at hh
    rw [show MonoidWithZeroHom.ValueGroup₀.embedding ((Valued.v (R := A)).restrict a) =
      (Valued.v : Valuation A Γ) a from MonoidWithZeroHom.ValueGroup₀.embedding_restrict₀ _,
      ha', map_zero] at hh
    exact γ.ne_zero (MonoidWithZeroHom.ValueGroup₀.embedding_injective hh)
  refine ⟨Units.mk0 _ hn, trivial, fun b hb ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, Units.val_mk0, Valuation.restrict_lt_iff] at hb
  change (Valued.v (R := B)).restrict (f b) < γ.val
  rw [Valuation.restrict_lt_iff_lt_embedding, hf, ← ha']
  exact hb

open scoped WithZeroTopology in
private lemma adicCompletion_transport {F L : Type*} [Field F] [NumberField F]
    [Field L] [NumberField L] (e : F ≃+* L)
    (eR : 𝓞 F ≃+* 𝓞 L) (he : ∀ a, e (algebraMap (𝓞 F) F a) = algebraMap (𝓞 L) L (eR a))
    (v : HeightOneSpectrum (𝓞 F)) :
    let w := HeightOneSpectrum.equivOfRingEquiv eR v
    ∃ (eV : v.adicCompletion F ≃+* w.adicCompletion L)
      (eI : v.adicCompletionIntegers F ≃+* w.adicCompletionIntegers L),
      (∀ a, eV (algebraMap F (v.adicCompletion F) a) =
        algebraMap L (w.adicCompletion L) (e a)) ∧
      (∀ a, eV (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F) a) =
        algebraMap (w.adicCompletionIntegers L) (w.adicCompletion L) (eI a)) := by
  let w := HeightOneSpectrum.equivOfRingEquiv eR v
  let g := WithVal.congr (v.valuation F) (w.valuation L) e
  have hv := adicValuation_eq_of_ringEquiv eR e he v
  have hg (x : WithVal (v.valuation F)) : Valued.v (g x) = Valued.v x :=
    hv x.ofVal
  have hh (x : WithVal (w.valuation L)) : Valued.v (g.symm x) = Valued.v x := by
    simpa only [g.apply_symm_apply] using (hg (g.symm x)).symm
  have hsurjF : Function.Surjective (Valued.v : Valuation (WithVal (v.valuation F)) _) :=
    (v.valuation_surjective F).comp (WithVal.equiv _).surjective
  have hsurjL : Function.Surjective (Valued.v : Valuation (WithVal (w.valuation L)) _) :=
    (w.valuation_surjective L).comp (WithVal.equiv _).surjective
  have hc := continuous_of_valued_ringHom g.toRingHom hsurjF hg
  have hc' := continuous_of_valued_ringHom g.symm.toRingHom hsurjL hh
  let G := UniformSpace.Completion.mapRingEquiv g hc hc'
  let eV := (adicCompletion.equiv F v).trans (G.trans (adicCompletion.equiv L w).symm)
  have hG (x : WithVal (v.valuation F)) :
      G (x : (v.valuation F).Completion) = (g x : (w.valuation L).Completion) :=
    UniformSpace.Completion.mapRingHom_coe hc x
  have heV (a : F) : eV (algebraMap F (v.adicCompletion F) a) =
      algebraMap L (w.adicCompletion L) (e a) := by
    apply adicCompletion.ext
    exact hG (WithVal.toVal _ a)
  have hcont : Continuous eV :=
    (adicCompletion.continuous_ofCompletion L w).comp
      (UniformSpace.Completion.continuous_map.comp (adicCompletion.continuous_toCompletion F v))
  have hvF := Valued.continuous_valuation_of_surjective (valuedAdicCompletion_surjective F v)
  have hvL := Valued.continuous_valuation_of_surjective (valuedAdicCompletion_surjective L w)
  have hval (x : v.adicCompletion F) : Valued.v (eV x) = Valued.v x := by
    apply congrFun ((denseRange_algebraMap F v).equalizer (hvL.comp hcont) hvF ?_) x
    funext a
    change Valued.v (eV (algebraMap F (v.adicCompletion F) a)) =
      Valued.v (algebraMap F (v.adicCompletion F) a)
    rw [heV]
    exact (valuedAdicCompletion_eq_valuation' (v := w) (e a)).trans
      ((hv a).trans (valuedAdicCompletion_eq_valuation' (v := v) a).symm)
  have hm (x : v.adicCompletion F) :
      eV x ∈ w.adicCompletionIntegers L ↔ x ∈ v.adicCompletionIntegers F := by
    rw [mem_adicCompletionIntegers, mem_adicCompletionIntegers, hval]
  let eI : v.adicCompletionIntegers F ≃+* w.adicCompletionIntegers L :=
    { toFun := fun a ↦ ⟨eV a, (hm a).2 a.property⟩
      invFun := fun a ↦ ⟨eV.symm a, (hm _).1 (by simpa only [eV.apply_symm_apply] using a.property)⟩
      left_inv := fun a ↦ Subtype.ext (eV.symm_apply_apply a)
      right_inv := fun a ↦ Subtype.ext (eV.apply_symm_apply a)
      map_mul' := fun a b ↦ Subtype.ext (eV.map_mul a b)
      map_add' := fun a b ↦ Subtype.ext (eV.map_add a b) }
  exact ⟨eV, eI, heV, fun _ ↦ rfl⟩

private lemma card_point_variableChange_eq {F : Type*} [Field F] (W : WeierstrassCurve F)
    (C : VariableChange F) :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point := by
  have hns : ∀ (C : VariableChange F) (W : WeierstrassCurve F) (x y : F),
      (C • W).toAffine.Nonsingular x y →
        W.toAffine.Nonsingular (C.u ^ 2 * x + C.r) (C.u ^ 3 * y + C.s * C.u ^ 2 * x + C.t) := by
    intro C W x y h
    rw [WeierstrassCurve.Affine.nonsingular_iff_variableChange] at h ⊢
    set W0 := VariableChange.mk 1 (C.u ^ 2 * x + C.r) 0 (C.u ^ 3 * y + C.s * C.u ^ 2 * x + C.t) • W
    set D : VariableChange F := ⟨C.u, 0, C.s, 0⟩
    have hcomp : VariableChange.mk 1 x 0 y * C = D *
        VariableChange.mk 1 (C.u ^ 2 * x + C.r) 0 (C.u ^ 3 * y + C.s * C.u ^ 2 * x + C.t) := by
      ext <;> simp [D, VariableChange.mul_def] <;> ring
    have hsmul : VariableChange.mk 1 x 0 y • (C • W) = D • W0 := by
      rw [← mul_smul, hcomp, mul_smul]
    rw [hsmul] at h
    rw [WeierstrassCurve.Affine.nonsingular_zero] at h ⊢
    simp only [D, variableChange_a₆, variableChange_a₃, variableChange_a₄, zero_mul, mul_zero,
      add_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0)] at h
    have hu0 : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := C.u⁻¹.ne_zero
    have ha6 : W0.a₆ = 0 := (mul_eq_zero.mp h.1).resolve_left (pow_ne_zero 6 hu0)
    refine ⟨ha6, ?_⟩
    rcases h.2 with ha3 | ha4
    · left; intro h0; exact ha3 (by rw [h0, mul_zero])
    · by_cases h3 : W0.a₃ = 0
      · right; intro h4; exact ha4 (by rw [h3, h4]; ring)
      · exact Or.inl h3
  refine Nat.card_congr
    { toFun := fun P => match P with
        | .zero => .zero
        | .some x y h => .some _ _ (hns C W x y h)
      invFun := fun P => match P with
        | .zero => .zero
        | .some x y h => .some _ _ (hns C⁻¹ (C • W) x y (by simpa [inv_smul_smul] using h))
      left_inv := fun P => by
        cases P with
        | zero => rfl
        | some x y h =>
          simp only [WeierstrassCurve.Affine.Point.some.injEq, VariableChange.inv_def,
            Units.val_inv_eq_inv_val]
          constructor <;> field_simp [C.u.ne_zero] <;> ring
      right_inv := fun P => by
        cases P with
        | zero => rfl
        | some x y h =>
          simp only [WeierstrassCurve.Affine.Point.some.injEq, VariableChange.inv_def,
            Units.val_inv_eq_inv_val]
          constructor <;> field_simp [C.u.ne_zero] <;> ring }

private lemma splitPoly_variableChange {F : Type*} [Field F] (W : WeierstrassCurve F)
    (C : VariableChange F) :
    let Q (E : WeierstrassCurve F) : Polynomial F :=
      Polynomial.C E.c₄ * Polynomial.X ^ 2 + Polynomial.C (E.a₁ * E.c₄) * Polynomial.X -
        Polynomial.C (54 * E.b₆ - 3 * E.b₂ * E.b₄ + E.a₂ * E.c₄)
    Q (C • W) = Polynomial.C ((C.u⁻¹ : Fˣ) ^ 6 : F) *
      (Q W).comp (Polynomial.C (C.u : F) * Polynomial.X + Polynomial.C C.s) := by
  intro Q
  have hcomp :
      (Q W).comp (Polynomial.C (C.u : F) * Polynomial.X + Polynomial.C C.s) =
      Polynomial.C (W.c₄ * (C.u : F) ^ 2) * Polynomial.X ^ 2 +
      Polynomial.C (W.c₄ * (2 * (C.u : F) * C.s + W.a₁ * (C.u : F))) * Polynomial.X +
      Polynomial.C (W.c₄ * C.s ^ 2 + W.a₁ * W.c₄ * C.s -
        (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)) := by
    simp only [Q, Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp,
      Polynomial.pow_comp, Polynomial.C_comp, Polynomial.X_comp, map_add, map_sub, map_mul,
      map_pow, map_ofNat, Polynomial.ofNat_comp]
    ring
  rw [hcomp]
  have hrhs :
      Polynomial.C ((C.u⁻¹ : Fˣ) ^ 6 : F) *
        (Polynomial.C (W.c₄ * (C.u : F) ^ 2) * Polynomial.X ^ 2 +
        Polynomial.C (W.c₄ * (2 * (C.u : F) * C.s + W.a₁ * (C.u : F))) * Polynomial.X +
        Polynomial.C (W.c₄ * C.s ^ 2 + W.a₁ * W.c₄ * C.s -
          (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄))) =
      Polynomial.C (((C.u⁻¹ : Fˣ) : F) ^ 6 * (W.c₄ * (C.u : F) ^ 2)) * Polynomial.X ^ 2 +
      Polynomial.C (((C.u⁻¹ : Fˣ) : F) ^ 6 * (W.c₄ * (2 * (C.u : F) * C.s + W.a₁ * (C.u : F)))) *
        Polynomial.X +
      Polynomial.C (((C.u⁻¹ : Fˣ) : F) ^ 6 * (W.c₄ * C.s ^ 2 + W.a₁ * W.c₄ * C.s -
        (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄))) := by
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
    ring
  rw [hrhs]
  have h0 : -((54 * (C • W).b₆ - 3 * (C • W).b₂ * (C • W).b₄ + (C • W).a₂ * (C • W).c₄)) =
      ((C.u⁻¹ : Fˣ) : F) ^ 6 * (W.c₄ * C.s ^ 2 + W.a₁ * W.c₄ * C.s -
        (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)) := by
    simp only [b₂, b₄, b₆, c₄, variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, variableChange_a₆]
    ring
  have h1 : (C • W).a₁ * (C • W).c₄ =
      ((C.u⁻¹ : Fˣ) : F) ^ 6 * (W.c₄ * (2 * (C.u : F) * C.s + W.a₁ * (C.u : F))) := by
    simp only [variableChange_a₁, variableChange_c₄, Units.val_inv_eq_inv_val]
    field_simp [C.u.ne_zero]; ring
  have h2 : (C • W).c₄ = ((C.u⁻¹ : Fˣ) : F) ^ 6 * (W.c₄ * (C.u : F) ^ 2) := by
    simp only [variableChange_c₄, Units.val_inv_eq_inv_val]
    field_simp [C.u.ne_zero]
  have hQ : Q (C • W) =
      Polynomial.C ((C • W).c₄) * Polynomial.X ^ 2 +
      Polynomial.C ((C • W).a₁ * (C • W).c₄) * Polynomial.X +
      Polynomial.C (-(54 * (C • W).b₆ - 3 * (C • W).b₂ * (C • W).b₄ + (C • W).a₂ * (C • W).c₄)) := by
    simp only [Q, map_neg, sub_eq_add_neg]
  rw [hQ, h0, h1, h2]

open Polynomial in
private lemma variableChange_integral_parameters {R F : Type*}
    [CommRing R] [IsDomain R] [IsLocalRing R] [IsIntegrallyClosed R]
    [Field F] [Algebra R F] [IsFractionRing R F]
    (A B : WeierstrassCurve R) (r s t : F)
    (h₁ : 2 * s = algebraMap R F (B.a₁ - A.a₁))
    (h₂ : 3 * r = s ^ 2 + algebraMap R F A.a₁ * s + algebraMap R F (B.a₂ - A.a₂))
    (h₃ : 2 * t = algebraMap R F (B.a₃ - A.a₃) - algebraMap R F A.a₁ * r)
    (h₄ : algebraMap R F A.a₁ * t = 3 * r ^ 2 + 2 * algebraMap R F A.a₂ * r -
      algebraMap R F B.a₃ * s + algebraMap R F (A.a₄ - B.a₄))
    (h₆ : t ^ 2 = r ^ 3 + algebraMap R F A.a₂ * r ^ 2 + algebraMap R F A.a₄ * r -
      (algebraMap R F A.a₃ + algebraMap R F A.a₁ * r) * t + algebraMap R F (A.a₆ - B.a₆)) :
    (∃ x, algebraMap R F x = r) ∧ (∃ x, algebraMap R F x = s) ∧
      (∃ x, algebraMap R F x = t) := by
  let j := algebraMap R F
  have inv_unit (u : Rˣ) : j (↑u⁻¹ : R) * j (u : R) = 1 := by
    rw [← map_mul, show (↑u⁻¹ : R) * ↑u = 1 from u.inv_val, map_one]
  have hunit : IsUnit (2 : R) ∨ IsUnit (3 : R) := by
    have h := IsLocalRing.isUnit_or_isUnit_one_sub_self (-(2 : R))
    rw [show 1 - (-(2 : R)) = 3 by ring] at h
    exact h.imp (fun h₂ ↦ by simpa only [neg_neg] using h₂.neg) id
  have hrs : IsIntegral R r ∧ IsIntegral R s := by
    rcases hunit with ⟨u, hu⟩ | ⟨u, hu⟩
    · have hunit₂ : j (↑u⁻¹ : R) * 2 = 1 := by
        have h := inv_unit u; rw [hu] at h; simpa only [j, map_ofNat] using h
      have hs : j ((↑u⁻¹ : R) * (B.a₁ - A.a₁)) = s := by
        rw [map_mul, ← h₁, ← mul_assoc, hunit₂, one_mul]
      let q : R[X] := C (↑u⁻¹ : R) * (C (B.a₃ - A.a₃) - C A.a₁ * X)
      have hq : q.eval₂ j r = t := by
        simp only [q, eval₂_mul, eval₂_sub, eval₂_C, eval₂_X]
        rw [← h₃, ← mul_assoc, hunit₂, one_mul]
      let p : R[X] := X ^ 3 + C A.a₂ * X ^ 2 + C A.a₄ * X -
        (C A.a₃ + C A.a₁ * X) * q + C (A.a₆ - B.a₆) - q ^ 2
      have hm : p.Monic := by dsimp only [p, q]; monicity!
      exact ⟨⟨p, hm, by
        change p.eval₂ j r = 0
        simp only [p, eval₂_pow, eval₂_add, eval₂_sub, eval₂_C, eval₂_mul, eval₂_X, hq]
        linear_combination -h₆⟩, hs ▸ isIntegral_algebraMap⟩
    · have hunit₃ : j (↑u⁻¹ : R) * 3 = 1 := by
        have h := inv_unit u; rw [hu] at h; simpa only [j, map_ofNat] using h
      let g : R[X] := X ^ 2 + C A.a₁ * X + C (B.a₂ - A.a₂)
      have hg : g.eval₂ j s = 3 * r := by
        simp only [g, eval₂_add, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X]; exact h₂.symm
      let q : R[X] := C (↑u⁻¹ : R) * g
      have hq : q.eval₂ j s = r := by
        simp only [q, eval₂_mul, eval₂_C, hg]; rw [← mul_assoc, hunit₃, one_mul]
      let p : R[X] := g ^ 2 + C A.a₂ * C 2 * g - C 3 * C B.a₃ * X + C 3 * C (A.a₄ - B.a₄)
      have hp : p.eval₂ j s = 3 * j A.a₁ * t := by
        simp only [p, eval₂_add, eval₂_sub, eval₂_pow, eval₂_mul, eval₂_C, eval₂_X, hg]
        simp only [j, map_ofNat]; linear_combination -3 * h₄
      let P : R[X] := p ^ 2 - (C 9 * C A.a₁ ^ 2 *
        (q ^ 3 + C A.a₂ * q ^ 2 + C A.a₄ * q + C (A.a₆ - B.a₆)) -
        C 3 * C A.a₁ * (C A.a₃ + C A.a₁ * q) * p)
      have hm : P.Monic := by dsimp only [P, p, q, g]; monicity!
      have hs : IsIntegral R s := ⟨P, hm, by
        change P.eval₂ j s = 0
        simp only [P, eval₂_pow, eval₂_add, eval₂_sub, eval₂_C, eval₂_mul, hq, hp]
        simp only [j, map_ofNat]; linear_combination 9 * (algebraMap R F A.a₁) ^ 2 * h₆⟩
      have hr : IsIntegral R r := by
        obtain ⟨s₀, hs₀⟩ := IsIntegrallyClosed.isIntegral_iff.mp hs
        have H : j (↑u⁻¹ * (s₀ ^ 2 + A.a₁ * s₀ + (B.a₂ - A.a₂))) = r := by
          rw [← hq]; simp only [q, g, eval₂_mul, eval₂_C, eval₂_add, eval₂_pow, eval₂_X, map_mul,
            map_add, map_pow, j, hs₀]
        exact H ▸ isIntegral_algebraMap
      exact ⟨hr, hs⟩
  obtain ⟨r₀, hr₀⟩ := IsIntegrallyClosed.isIntegral_iff.mp hrs.1
  have ht : IsIntegral R t := by
    let p : R[X] := X ^ 2 + (C A.a₃ + C A.a₁ * C r₀) * X -
      (C r₀ ^ 3 + C A.a₂ * C r₀ ^ 2 + C A.a₄ * C r₀ + C (A.a₆ - B.a₆))
    refine ⟨p, by dsimp only [p]; monicity!, ?_⟩
    simp only [p, eval₂_pow, eval₂_add, eval₂_sub, eval₂_C, eval₂_mul, eval₂_X, hr₀]
    linear_combination h₆
  exact ⟨⟨r₀, hr₀⟩, IsIntegrallyClosed.isIntegral_iff.mp hrs.2,
    IsIntegrallyClosed.isIntegral_iff.mp ht⟩

private lemma integralModels_variableChange_of_discr_val_eq {R F : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field F]
    [Algebra R F] [IsFractionRing R F] (A B : WeierstrassCurve R) (C : VariableChange F)
    (hC : C • (A⁄F) = B⁄F) (hΔ : (A⁄F).Δ ≠ 0)
    (hval : (IsDiscreteValuationRing.maximalIdeal R).valuation F (A⁄F).Δ =
      (IsDiscreteValuationRing.maximalIdeal R).valuation F (B⁄F).Δ) :
    ∃ D : VariableChange R, D • A = B := by
  let v := IsDiscreteValuationRing.maximalIdeal R
  let j := algebraMap R F
  have hv : v.valuation F (C.u : F) = 1 := by
    rw [← hC, variableChange_Δ, map_mul, map_pow] at hval
    have Hcancel : 1 * v.valuation F (A⁄F).Δ =
        v.valuation F (↑C.u⁻¹ : F) ^ 12 * v.valuation F (A⁄F).Δ := by
      simpa only [one_mul] using hval
    have H := mul_right_cancel₀ ((v.valuation F).ne_zero_iff.mpr hΔ) Hcancel
    have H' := (pow_eq_one_iff_of_nonneg (zero_le (a := v.valuation F (↑C.u⁻¹ : F)))
      (by decide : (12 : ℕ) ≠ 0)).mp H.symm
    rw [Units.val_inv_eq_inv_val, map_inv₀, inv_eq_one] at H'
    exact H'
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : R, j u₀ = C.u := by
    apply HeightOneSpectrum.mem_integers_of_valuation_le_one F (C.u : F)
    intro w
    have hw : w = v := by
      apply HeightOneSpectrum.ext
      exact IsLocalRing.eq_maximalIdeal (w.isPrime.isMaximal w.ne_bot)
    rw [hw, hv]
  have hu' : IsUnit u₀ := by
    apply IsLocalRing.notMem_maximalIdeal.mp
    apply (v.valuation_eq_one_iff_notMem (K := F)).mp
    change v.valuation F (j u₀) = 1
    rw [hu₀, hv]
  let u := hu'.unit
  have hu : j (↑u : R) = C.u := hu'.unit_spec ▸ hu₀
  let T : VariableChange F := ⟨1, C.r, C.s, C.t⟩
  let B' : WeierstrassCurve R := ⟨(u : R) * B.a₁, (u : R) ^ 2 * B.a₂,
    (u : R) ^ 3 * B.a₃, (u : R) ^ 4 * B.a₄, (u : R) ^ 6 * B.a₆⟩
  have hscale (n : ℕ) (x y : F) (h : (↑C.u⁻¹ : F) ^ n * x = y) : (C.u : F) ^ n * y = x := by
    rw [← h, ← mul_assoc, ← mul_pow, show (C.u : F) * ↑C.u⁻¹ = 1 from C.u.val_inv,
      one_pow, one_mul]
  have H₁ := congrArg WeierstrassCurve.a₁ hC
  have H₂ := congrArg WeierstrassCurve.a₂ hC
  have H₃ := congrArg WeierstrassCurve.a₃ hC
  have H₄ := congrArg WeierstrassCurve.a₄ hC
  have H₆ := congrArg WeierstrassCurve.a₆ hC
  simp only [variableChange_def, WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
    at H₁ H₂ H₃ H₄ H₆
  have K₁ := hscale 1 _ _ (by simpa only [pow_one] using H₁)
  have K₂ := hscale 2 _ _ H₂
  have K₃ := hscale 3 _ _ H₃
  have K₄ := hscale 4 _ _ H₄
  have K₆ := hscale 6 _ _ H₆
  simp only [pow_one] at K₁
  have hT : T • (A⁄F) = B'⁄F := by
    ext1
    all_goals
      simp only [T, variableChange_def, inv_one, Units.val_one, one_pow, one_mul,
        WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, B', map_mul, map_pow]
      rw [show algebraMap R F (u : R) = C.u from hu]
      first | exact K₁.symm | exact K₂.symm | exact K₃.symm | exact K₄.symm | exact K₆.symm
  have h₁ := congrArg WeierstrassCurve.a₁ hT
  have h₂ := congrArg WeierstrassCurve.a₂ hT
  have h₃ := congrArg WeierstrassCurve.a₃ hT
  have h₄ := congrArg WeierstrassCurve.a₄ hT
  have h₆ := congrArg WeierstrassCurve.a₆ hT
  simp only [T, variableChange_def, inv_one, Units.val_one, one_pow, one_mul,
    WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆] at h₁ h₂ h₃ h₄ h₆
  obtain ⟨⟨r₀, hr₀⟩, ⟨s₀, hs₀⟩, ⟨t₀, ht₀⟩⟩ :=
    variableChange_integral_parameters A B' C.r C.s C.t
      (by rw [map_sub]; linear_combination h₁)
      (by rw [map_sub]; linear_combination h₂)
      (by rw [map_sub]; linear_combination h₃)
      (by rw [map_sub]; linear_combination -h₄ - C.s * h₃)
      (by rw [map_sub]; linear_combination -h₆)
  let D : VariableChange R := ⟨u, r₀, s₀, t₀⟩
  have hDC : D.map j = C := by ext <;> [exact hu; exact hr₀; exact hs₀; exact ht₀]
  refine ⟨D, ?_⟩
  have h := (map_variableChange A D j).symm.trans (hDC.symm ▸ hC)
  ext1
  all_goals
    apply IsFractionRing.injective R F
    first
    | exact congrArg WeierstrassCurve.a₁ h
    | exact congrArg WeierstrassCurve.a₂ h
    | exact congrArg WeierstrassCurve.a₃ h
    | exact congrArg WeierstrassCurve.a₄ h
    | exact congrArg WeierstrassCurve.a₆ h

open Classical in
private lemma localPolynomial_eq_of_isMinimal {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {W : WeierstrassCurve K} [hE : W.IsElliptic]
    {C : VariableChange K} [hW : IsMinimal R W] [hCW : IsMinimal R (C • W)] :
    let q : ℤ := Nat.card (ResidueField R)
    let a₁ : ℤ := q + 1 - (Nat.card (W.reduction R).toAffine.Point)
    let a₂ : ℤ := q + 1 - (Nat.card ((C • W).reduction R).toAffine.Point)
    (if W.HasGoodReduction R then 1 - Polynomial.C a₁ * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2
      else if W.HasSplitMultiplicativeReduction R then 1 - Polynomial.X
      else if W.HasMultiplicativeReduction R then 1 + Polynomial.X
      else 1) =
    (if (C • W).HasGoodReduction R then 1 - Polynomial.C a₂ * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2
      else if (C • W).HasSplitMultiplicativeReduction R then 1 - Polynomial.X
      else if (C • W).HasMultiplicativeReduction R then 1 + Polynomial.X
      else 1) := by
  have hW_int : IsIntegral R W := inferInstance
  have hCW_int : IsIntegral R (C • W) := inferInstance
  have hΔ_le1 : (IsDiscreteValuationRing.maximalIdeal R).valuation K (C • W).Δ ≤
      (IsDiscreteValuationRing.maximalIdeal R).valuation K W.Δ := by
    have hm := hW.val_Δ_maximal.2 hCW_int
    simp only [one_smul] at hm
    have hle : valuation_Δ_aux R (C • W) ≤ valuation_Δ_aux R W := by
      rcases le_total (valuation_Δ_aux R (C • W)) (valuation_Δ_aux R W) with h | h
      · exact h
      · exact hm h
    rw [← valuation_Δ_aux_eq_of_isIntegral R, ← valuation_Δ_aux_eq_of_isIntegral R]
    exact hle
  have hΔ_le2 : (IsDiscreteValuationRing.maximalIdeal R).valuation K W.Δ ≤
      (IsDiscreteValuationRing.maximalIdeal R).valuation K (C • W).Δ := by
    have hinv : C⁻¹ • (C • W) = W := inv_smul_smul C W
    have hinv_int : IsIntegral R (C⁻¹ • (C • W)) := hinv.symm ▸ hW_int
    have hm := hCW.val_Δ_maximal.2 hinv_int
    simp only [one_smul] at hm
    have hle : valuation_Δ_aux R (C⁻¹ • (C • W)) ≤ valuation_Δ_aux R (C • W) := by
      rcases le_total (valuation_Δ_aux R (C⁻¹ • (C • W))) (valuation_Δ_aux R (C • W)) with h | h
      · exact h
      · exact hm h
    let _ := hinv_int
    conv_lhs => rw [← hinv]
    rw [← valuation_Δ_aux_eq_of_isIntegral R, ← valuation_Δ_aux_eq_of_isIntegral R]
    exact hle
  have hΔ : (IsDiscreteValuationRing.maximalIdeal R).valuation K (C • W).Δ =
      (IsDiscreteValuationRing.maximalIdeal R).valuation K W.Δ := le_antisymm hΔ_le1 hΔ_le2
  have hΔ0 : W.Δ ≠ 0 := by rw [← W.coe_Δ']; exact W.Δ'.ne_zero
  have hu : (IsDiscreteValuationRing.maximalIdeal R).valuation K (C.u : K) = 1 := by
    have hval := hΔ.symm
    rw [variableChange_Δ, map_mul, map_pow] at hval
    have Hcancel : 1 * (IsDiscreteValuationRing.maximalIdeal R).valuation K W.Δ =
        (IsDiscreteValuationRing.maximalIdeal R).valuation K (↑C.u⁻¹ : K) ^ 12 *
          (IsDiscreteValuationRing.maximalIdeal R).valuation K W.Δ := by
      simpa only [one_mul] using hval
    have H := mul_right_cancel₀ (((IsDiscreteValuationRing.maximalIdeal R).valuation K).ne_zero_iff.mpr hΔ0) Hcancel
    have H' := (pow_eq_one_iff_of_nonneg
      (zero_le (a := (IsDiscreteValuationRing.maximalIdeal R).valuation K (↑C.u⁻¹ : K)))
      (by decide : (12 : ℕ) ≠ 0)).mp H.symm
    rw [Units.val_inv_eq_inv_val, map_inv₀, inv_eq_one] at H'
    exact H'
  have hA : (integralModel R W)⁄K = W := baseChange_integralModel_eq R W
  have hB : (integralModel R (C • W))⁄K = C • W := baseChange_integralModel_eq R (C • W)
  obtain ⟨CR, hCR⟩ := integralModels_variableChange_of_discr_val_eq
    (integralModel R W) (integralModel R (C • W)) C (by rw [hA, hB]) (by rw [hA]; exact hΔ0)
    (by rw [hA, hB]; exact hΔ.symm)
  set Cκ : VariableChange (ResidueField R) := CR.map (residue R)
  have hred : (C • W).reduction R = Cκ • W.reduction R := by
    simp only [reduction, ← hCR, ← WeierstrassCurve.map_variableChange, Cκ]
  have hcard : Nat.card ((C • W).reduction R).toAffine.Point = Nat.card (W.reduction R).toAffine.Point := by
    rw [hred]; exact card_point_variableChange_eq (W.reduction R) Cκ
  have hc4 : (IsDiscreteValuationRing.maximalIdeal R).valuation K (C • W).c₄ =
      (IsDiscreteValuationRing.maximalIdeal R).valuation K W.c₄ := by
    rw [variableChange_c₄, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu, inv_one,
      one_pow, one_mul]
  have hgood : W.HasGoodReduction R ↔ (C • W).HasGoodReduction R := by
    simp only [hasGoodReduction_iff, hW, hCW, true_and, hΔ]
  have hmult : W.HasMultiplicativeReduction R ↔ (C • W).HasMultiplicativeReduction R := by
    simp only [hasMultiplicativeReduction_iff, hW, hCW, true_and, hΔ, hc4]
  have hsplit : W.HasSplitMultiplicativeReduction R ↔ (C • W).HasSplitMultiplicativeReduction R := by
    simp only [hasSplitMultiplicativeReduction_iff, hmult]
    refine exists_congr fun _ => ?_
    have hmap : ∀ E : WeierstrassCurve R,
        Polynomial.map (algebraMap R (ResidueField R))
          (Polynomial.C E.c₄ * Polynomial.X ^ 2 + Polynomial.C (E.a₁ * E.c₄) * Polynomial.X -
            Polynomial.C (54 * E.b₆ - 3 * E.b₂ * E.b₄ + E.a₂ * E.c₄)) =
        Polynomial.C (E.map (residue R)).c₄ * Polynomial.X ^ 2 +
          Polynomial.C ((E.map (residue R)).a₁ * (E.map (residue R)).c₄) * Polynomial.X -
          Polynomial.C (54 * (E.map (residue R)).b₆ -
            3 * (E.map (residue R)).b₂ * (E.map (residue R)).b₄ +
            (E.map (residue R)).a₂ * (E.map (residue R)).c₄) := by
      intro E
      have hres : algebraMap R (ResidueField R) = residue R := rfl
      rw [hres]
      simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_C, Polynomial.map_X, Polynomial.map_ofNat, map_sub, map_add, map_mul,
        map_ofNat, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_b₂,
        WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆, WeierstrassCurve.map_c₄]
    rw [hmap, hmap]
    change Polynomial.Splits _ ↔ Polynomial.Splits _
    have hpoly := splitPoly_variableChange (W.reduction R) Cκ
    have hred' : (integralModel R (C • W)).map (residue R) = Cκ • (integralModel R W).map (residue R) := hred
    rw [hred']
    dsimp only [reduction] at hpoly
    rw [hpoly]
    have hdeg_lin : ∀ a b : ResidueField R,
        (Polynomial.C a * Polynomial.X + Polynomial.C b).degree ≤ 1 := fun a b => by
      have h1 : (Polynomial.C a * Polynomial.X).degree ≤ 1 :=
        (Polynomial.degree_mul_le _ _).trans <| by
          have hC : (Polynomial.C a).degree ≤ 0 := Polynomial.degree_C_le
          have hX : (Polynomial.X : Polynomial (ResidueField R)).degree ≤ 1 := Polynomial.degree_X_le
          simpa using add_le_add hC hX
      exact (Polynomial.degree_add_le _ _).trans
        (max_le h1 (Polynomial.degree_C_le.trans (by norm_num)))
    constructor
    · intro hs
      have h1 := Polynomial.Splits.comp_of_degree_le_one hs (hdeg_lin (Cκ.u : ResidueField R) Cκ.s)
      exact (Polynomial.Splits.C _).mul h1
    · intro hs
      have h1 : (Polynomial.C (W.reduction R).c₄ * Polynomial.X ^ 2 +
            Polynomial.C ((W.reduction R).a₁ * (W.reduction R).c₄) * Polynomial.X -
            Polynomial.C (54 * (W.reduction R).b₆ - 3 * (W.reduction R).b₂ * (W.reduction R).b₄ +
              (W.reduction R).a₂ * (W.reduction R).c₄)).comp
            (Polynomial.C (Cκ.u : ResidueField R) * Polynomial.X + Polynomial.C Cκ.s) |>.Splits := by
        have hmul := (Polynomial.Splits.C ((Cκ.u : ResidueField R) ^ 6)).mul hs
        have hcancel : Polynomial.C ((Cκ.u : ResidueField R) ^ 6) *
            Polynomial.C ((Cκ.u⁻¹ : (ResidueField R)ˣ) ^ 6 : ResidueField R) = 1 := by
          rw [← Polynomial.C_mul, ← mul_pow, Cκ.u.mul_inv, one_pow, map_one]
        rwa [← mul_assoc, hcancel, one_mul] at hmul
      have hinv := Polynomial.Splits.comp_of_degree_le_one h1
        (hdeg_lin ((Cκ.u⁻¹ : (ResidueField R)ˣ) : ResidueField R)
          (-((Cκ.u⁻¹ : (ResidueField R)ˣ) : ResidueField R) * Cκ.s))
      have hcancel : (Polynomial.C (Cκ.u : ResidueField R) * Polynomial.X + Polynomial.C Cκ.s).comp
          (Polynomial.C ((Cκ.u⁻¹ : (ResidueField R)ˣ) : ResidueField R) * Polynomial.X +
            Polynomial.C (-((Cκ.u⁻¹ : (ResidueField R)ˣ) : ResidueField R) * Cκ.s)) =
          Polynomial.X := by
        simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
        have hu' : (Cκ.u : ResidueField R) * (Cκ.u⁻¹ : (ResidueField R)ˣ) = 1 := Cκ.u.mul_inv
        rw [mul_add, ← mul_assoc, ← Polynomial.C_mul, hu', map_one, one_mul, ← Polynomial.C_mul]
        have : (Cκ.u : ResidueField R) * (-((Cκ.u⁻¹ : (ResidueField R)ˣ) : ResidueField R) * Cκ.s) +
            Cκ.s = 0 := by linear_combination -Cκ.s * hu'
        rw [add_assoc, ← Polynomial.C_add, this, map_zero, add_zero]
      rwa [Polynomial.comp_assoc, hcancel, Polynomial.comp_X] at hinv
  simp only [hgood, hsplit, hmult, hcard]

open Classical in
private lemma localPolynomial_eq_of_isMinimal_eq {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W₁ W₂ : WeierstrassCurve K) [hE : W₁.IsElliptic] [hW₁ : IsMinimal R W₁] [hW₂ : IsMinimal R W₂]
    (C : WeierstrassCurve.VariableChange K) (hEq : W₂ = C • W₁) :
    (if W₁.HasGoodReduction R then
        1 - Polynomial.C ((Nat.card (ResidueField R) : ℤ) + 1 -
          (Nat.card (W₁.reduction R).toAffine.Point : ℤ)) * Polynomial.X +
          Polynomial.C (Nat.card (ResidueField R) : ℤ) * Polynomial.X ^ 2
      else if W₁.HasSplitMultiplicativeReduction R then 1 - Polynomial.X
      else if W₁.HasMultiplicativeReduction R then 1 + Polynomial.X
      else 1) =
    (if W₂.HasGoodReduction R then
        1 - Polynomial.C ((Nat.card (ResidueField R) : ℤ) + 1 -
          (Nat.card (W₂.reduction R).toAffine.Point : ℤ)) * Polynomial.X +
          Polynomial.C (Nat.card (ResidueField R) : ℤ) * Polynomial.X ^ 2
      else if W₂.HasSplitMultiplicativeReduction R then 1 - Polynomial.X
      else if W₂.HasMultiplicativeReduction R then 1 + Polynomial.X
      else 1) := by
  subst hEq
  exact localPolynomial_eq_of_isMinimal (W := W₁) (C := C) (hE := hE) (hW := hW₁) (hCW := hW₂)

private lemma localEulerFactor_map_eq {R₁ R₂ : Type*} [CommRing R₁] [IsDomain R₁]
    [IsDiscreteValuationRing R₁]
    [CommRing R₂] [IsDomain R₂] [IsDiscreteValuationRing R₂]
    {K₁ K₂ : Type*} [Field K₁] [Algebra R₁ K₁] [IsFractionRing R₁ K₁]
    [Field K₂] [Algebra R₂ K₂] [IsFractionRing R₂ K₂]
    (eR : R₁ ≃+* R₂) (eK : K₁ ≃+* K₂)
    (hcomm : ∀ r : R₁, eK (algebraMap R₁ K₁ r) = algebraMap R₂ K₂ (eR r))
    (W : WeierstrassCurve K₁) [hE : W.IsElliptic] :
    (W.map eK.toRingHom).localEulerFactor R₂ = W.localEulerFactor R₁ := by
  have hcomm_symm : ∀ r : R₂, eK.symm (algebraMap R₂ K₂ r) = algebraMap R₁ K₁ (eR.symm r) := by
    intro r; apply eK.injective; rw [eK.apply_symm_apply, hcomm, eR.apply_symm_apply]
  have heq_max : HeightOneSpectrum.equivOfRingEquiv eR (IsDiscreteValuationRing.maximalIdeal R₁) =
      IsDiscreteValuationRing.maximalIdeal R₂ := by
    apply HeightOneSpectrum.ext; rw [heightOne_asIdeal_map]
    exact IsLocalRing.map_ringEquiv_maximalIdeal eR
  have hval : ∀ x : K₁,
      (IsDiscreteValuationRing.maximalIdeal R₂).valuation K₂ (eK.toRingHom x) =
        (IsDiscreteValuationRing.maximalIdeal R₁).valuation K₁ x := by
    intro x
    have hv := adicValuation_eq_of_ringEquiv eR eK hcomm (IsDiscreteValuationRing.maximalIdeal R₁) x
    rwa [heq_max] at hv
  have hint_iff : ∀ E : WeierstrassCurve K₁, IsIntegral R₁ E ↔ IsIntegral R₂ (E.map eK.toRingHom) := by
    intro E; constructor
    · intro hI; exact isIntegral_map_of_commute eR.toRingHom eK.toRingHom (RingHom.ext hcomm) hI
    · intro hI
      have h1 : (E.map eK.toRingHom).map eK.symm.toRingHom = E := by
        rw [WeierstrassCurve.map_map]
        have hcomp : eK.symm.toRingHom.comp eK.toRingHom = RingHom.id K₁ := by ext x; simp
        rw [hcomp, WeierstrassCurve.map_id]
      have h2 := isIntegral_map_of_commute eR.symm.toRingHom eK.symm.toRingHom (RingHom.ext hcomm_symm) hI
      rwa [h1] at h2
  set W₁ := W.minimal R₁ with hW₁_def
  have hW₁_min : IsMinimal R₁ W₁ := inferInstance
  have hW₁_int : IsIntegral R₁ W₁ := inferInstance
  have hW₁_map_int : IsIntegral R₂ (W₁.map eK.toRingHom) := (hint_iff W₁).mp hW₁_int
  have hW₁_map_min : IsMinimal R₂ (W₁.map eK.toRingHom) := by
    refine ⟨⟨by simpa [one_smul] using hW₁_map_int, ?_⟩⟩
    intro C₂ hC₂ hle
    have hC₁_int : IsIntegral R₁ (C₂.map eK.symm.toRingHom • W₁) := by
      rw [hint_iff, ← WeierstrassCurve.map_variableChange]
      have : (C₂.map eK.symm.toRingHom).map eK.toRingHom = C₂ := by ext <;> simp [VariableChange.map]
      rw [this]; exact hC₂
    have hval_C : (IsDiscreteValuationRing.maximalIdeal R₂).valuation K₂ (C₂ • W₁.map eK.toRingHom).Δ =
        (IsDiscreteValuationRing.maximalIdeal R₁).valuation K₁ (C₂.map eK.symm.toRingHom • W₁).Δ := by
      have : (C₂.map eK.symm.toRingHom • W₁).map eK.toRingHom = C₂ • W₁.map eK.toRingHom := by
        rw [← WeierstrassCurve.map_variableChange]; congr 1; ext <;> simp [VariableChange.map]
      rw [← this, WeierstrassCurve.map_Δ, hval]
    have hval_1 : (IsDiscreteValuationRing.maximalIdeal R₂).valuation K₂
          ((1 : VariableChange K₂) • W₁.map eK.toRingHom).Δ =
        (IsDiscreteValuationRing.maximalIdeal R₁).valuation K₁ ((1 : VariableChange K₁) • W₁).Δ := by
      simp only [one_smul, WeierstrassCurve.map_Δ, hval]
    have hle1 : valuation_Δ_aux R₁ ((1 : VariableChange K₁) • W₁) ≤
        valuation_Δ_aux R₁ (C₂.map eK.symm.toRingHom • W₁) := by
      change (valuation_Δ_aux R₁ ((1 : VariableChange K₁) • W₁) : WithZero (Multiplicative ℤ)) ≤ _
      have hle' : (valuation_Δ_aux R₂ ((1 : VariableChange K₂) • W₁.map eK.toRingHom) :
          WithZero (Multiplicative ℤ)) ≤
          (valuation_Δ_aux R₂ (C₂ • W₁.map eK.toRingHom) : WithZero (Multiplicative ℤ)) := hle
      have h1' : IsIntegral R₂ ((1 : VariableChange K₂) • W₁.map eK.toRingHom) := by
        simpa [one_smul] using hW₁_map_int
      have h1'' : IsIntegral R₁ ((1 : VariableChange K₁) • W₁) := by simpa [one_smul] using hW₁_int
      rw [valuation_Δ_aux_eq_of_isIntegral (hW := h1'),
        valuation_Δ_aux_eq_of_isIntegral (hW := hC₂), hval_1, hval_C] at hle'
      rw [valuation_Δ_aux_eq_of_isIntegral (hW := h1''),
        valuation_Δ_aux_eq_of_isIntegral (hW := hC₁_int)]
      exact hle'
    have hge1 := hW₁_min.val_Δ_maximal.2 hC₁_int hle1
    change (valuation_Δ_aux R₂ (C₂ • W₁.map eK.toRingHom) : WithZero (Multiplicative ℤ)) ≤ _
    have hge1' : (valuation_Δ_aux R₁ (C₂.map eK.symm.toRingHom • W₁) : WithZero (Multiplicative ℤ)) ≤
        (valuation_Δ_aux R₁ ((1 : VariableChange K₁) • W₁) : WithZero (Multiplicative ℤ)) := hge1
    have h1' : IsIntegral R₂ ((1 : VariableChange K₂) • W₁.map eK.toRingHom) := by
      simpa [one_smul] using hW₁_map_int
    have h1'' : IsIntegral R₁ ((1 : VariableChange K₁) • W₁) := by simpa [one_smul] using hW₁_int
    rw [valuation_Δ_aux_eq_of_isIntegral (hW := h1''),
      valuation_Δ_aux_eq_of_isIntegral (hW := hC₁_int)] at hge1'
    rw [valuation_Δ_aux_eq_of_isIntegral (hW := h1'),
      valuation_Δ_aux_eq_of_isIntegral (hW := hC₂), hval_1, hval_C]
    exact hge1'
  set C₁ := (W.exists_isMinimal R₁).choose
  set C₂ := ((W.map eK.toRingHom).exists_isMinimal R₂).choose
  set W₂ := (W.map eK.toRingHom).minimal R₂
  have hW₁_ell : (W₁.map eK.toRingHom).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ, hW₁_def, WeierstrassCurve.minimal,
      WeierstrassCurve.variableChange_Δ]
    exact (((Units.isUnit _).pow 12).mul (W.isElliptic_iff.mp hE)).map eK.toRingHom
  have hW₂_eq : W₂ = (C₂ * (C₁.map eK.toRingHom)⁻¹) • (W₁.map eK.toRingHom) := by
    change C₂ • (W.map eK.toRingHom) = (C₂ * (C₁.map eK.toRingHom)⁻¹) • ((C₁ • W).map eK.toRingHom)
    rw [← WeierstrassCurve.map_variableChange, mul_smul, inv_smul_smul]
  have hpoly_min := localPolynomial_eq_of_isMinimal_eq (R := R₂)
    (W₁ := W₁.map eK.toRingHom) (W₂ := W₂) (C := C₂ * (C₁.map eK.toRingHom)⁻¹)
    (hE := hW₁_ell) (hW₁ := hW₁_map_min) hW₂_eq
  have : IsLocalHom eR.toRingHom :=
    ⟨fun a ha => by
      obtain ⟨u, hu⟩ := ha
      exact isUnit_iff_exists_inv.mpr ⟨eR.symm (u⁻¹ : R₂ˣ), eR.injective (by simp [hu])⟩⟩
  set eκ : ResidueField R₁ ≃+* ResidueField R₂ := ResidueField.mapEquiv eR
  have hq : Nat.card (ResidueField R₂) = Nat.card (ResidueField R₁) := Nat.card_congr eκ.symm.toEquiv
  have hIM : integralModel R₂ (W₁.map eK.toRingHom) = (integralModel R₁ W₁).map eR.toRingHom := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective R₂ K₂)
    change (integralModel R₂ (W₁.map eK.toRingHom))⁄K₂ =
      ((integralModel R₁ W₁).map eR.toRingHom).map (algebraMap R₂ K₂)
    rw [baseChange_integralModel_eq, WeierstrassCurve.map_map]
    conv_lhs => rw [← baseChange_integralModel_eq R₁ W₁]
    change ((integralModel R₁ W₁).map (algebraMap R₁ K₁)).map eK.toRingHom = _
    rw [WeierstrassCurve.map_map]; congr 1; ext r; exact hcomm r
  have hred : (W₁.map eK.toRingHom).reduction R₂ = (W₁.reduction R₁).map eκ.toRingHom := by
    simp only [reduction, hIM, WeierstrassCurve.map_map]; rfl
  have hcard : Nat.card ((W₁.map eK.toRingHom).reduction R₂).toAffine.Point =
      Nat.card (W₁.reduction R₁).toAffine.Point := by
    rw [hred]
    refine Nat.card_congr
      { toFun := fun P => match P with
          | .zero => .zero
          | .some x y h => .some (eκ.symm x) (eκ.symm y) <| by
              have hx : eκ.toRingHom (eκ.symm x) = x := eκ.apply_symm_apply x
              have hy : eκ.toRingHom (eκ.symm y) = y := eκ.apply_symm_apply y
              rw [← hx, ← hy] at h
              exact (WeierstrassCurve.Affine.map_nonsingular (W := (W₁.reduction R₁).toAffine)
                eκ.injective (eκ.symm x) (eκ.symm y)).mp h
        invFun := fun P => match P with
          | .zero => .zero
          | .some x y h => .some (eκ x) (eκ y) <|
              (WeierstrassCurve.Affine.map_nonsingular (W := (W₁.reduction R₁).toAffine)
                eκ.injective x y).mpr h
        left_inv := fun P => by cases P <;> simp [eκ.apply_symm_apply]
        right_inv := fun P => by cases P <;> simp [eκ.symm_apply_apply] }
  have hgood : (W₁.map eK.toRingHom).HasGoodReduction R₂ ↔ W₁.HasGoodReduction R₁ := by
    simp only [hasGoodReduction_iff, hW₁_map_min, hW₁_min, true_and, WeierstrassCurve.map_Δ, hval]
  have hmult : (W₁.map eK.toRingHom).HasMultiplicativeReduction R₂ ↔
      W₁.HasMultiplicativeReduction R₁ := by
    simp only [hasMultiplicativeReduction_iff, hW₁_map_min, hW₁_min, true_and,
      WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄, hval]
  have hsplit : (W₁.map eK.toRingHom).HasSplitMultiplicativeReduction R₂ ↔
      W₁.HasSplitMultiplicativeReduction R₁ := by
    simp only [hasSplitMultiplicativeReduction_iff, hmult]
    refine exists_congr fun _ => ?_
    have hmap : Polynomial.map (algebraMap R₂ (ResidueField R₂))
        (Polynomial.C (integralModel R₂ (W₁.map eK.toRingHom)).c₄ * Polynomial.X ^ 2 +
          Polynomial.C ((integralModel R₂ (W₁.map eK.toRingHom)).a₁ *
            (integralModel R₂ (W₁.map eK.toRingHom)).c₄) * Polynomial.X -
          Polynomial.C (54 * (integralModel R₂ (W₁.map eK.toRingHom)).b₆ -
            3 * (integralModel R₂ (W₁.map eK.toRingHom)).b₂ *
              (integralModel R₂ (W₁.map eK.toRingHom)).b₄ +
            (integralModel R₂ (W₁.map eK.toRingHom)).a₂ *
              (integralModel R₂ (W₁.map eK.toRingHom)).c₄)) =
        Polynomial.map eκ.toRingHom (Polynomial.map (algebraMap R₁ (ResidueField R₁))
          (Polynomial.C (integralModel R₁ W₁).c₄ * Polynomial.X ^ 2 +
            Polynomial.C ((integralModel R₁ W₁).a₁ * (integralModel R₁ W₁).c₄) * Polynomial.X -
            Polynomial.C (54 * (integralModel R₁ W₁).b₆ -
              3 * (integralModel R₁ W₁).b₂ * (integralModel R₁ W₁).b₄ +
              (integralModel R₁ W₁).a₂ * (integralModel R₁ W₁).c₄))) := by
      have hres1 : algebraMap R₁ (ResidueField R₁) = residue R₁ := rfl
      have hres2 : algebraMap R₂ (ResidueField R₂) = residue R₂ := rfl
      rw [hres1, hres2, Polynomial.map_map, hIM]
      have hcomp : eκ.toRingHom.comp (residue R₁) = (residue R₂).comp eR.toRingHom := by
        ext r; exact ResidueField.map_residue eR.toRingHom r
      rw [hcomp, ← Polynomial.map_map]
      congr 1
      simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_C, Polynomial.map_X, Polynomial.map_ofNat, map_sub, map_add, map_mul,
        map_ofNat, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_b₂,
        WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆, WeierstrassCurve.map_c₄]
    rw [hmap]
    exact ⟨fun hs => by
      have := hs.map eκ.symm.toRingHom
      have hcomp : eκ.symm.toRingHom.comp eκ.toRingHom = RingHom.id _ := by ext x; simp
      rwa [Polynomial.map_map, hcomp, Polynomial.map_id] at this,
      fun hs => hs.map eκ.toRingHom⟩
  have hpoly : (W.map eK.toRingHom).localPolynomial R₂ = W.localPolynomial R₁ := by
    unfold WeierstrassCurve.localPolynomial
    rw [← hpoly_min]
    by_cases hg : HasGoodReduction R₁ W₁
    · rw [if_pos (hgood.mpr hg), if_pos hg, hq, hcard]
    · rw [if_neg (mt hgood.mp hg), if_neg hg]
      by_cases hs : HasSplitMultiplicativeReduction R₁ W₁
      · rw [if_pos (hsplit.mpr hs), if_pos hs]
      · rw [if_neg (mt hsplit.mp hs), if_neg hs]
        by_cases hm : HasMultiplicativeReduction R₁ W₁
        · rw [if_pos (hmult.mpr hm), if_pos hm]
        · rw [if_neg (mt hmult.mp hm), if_neg hm]
  unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
  rw [hq, hpoly]

private lemma LFunction_map_eq {K₁ K₂ : Type*} [Field K₁] [NumberField K₁]
    [Field K₂] [NumberField K₂] (e : K₁ ≃+* K₂)
    (W : WeierstrassCurve K₁) [hE : W.IsElliptic] :
    (W.map e.toRingHom).LFunction = W.LFunction := by
  let f : K₁ ≃ₐ[ℚ] K₂ := AlgEquiv.ofRingEquiv (f := e) (fun _ ↦ by simp)
  let eR : 𝓞 K₁ ≃+* 𝓞 K₂ := (f.restrictScalars ℤ).mapIntegralClosure.toRingEquiv
  let eP := HeightOneSpectrum.equivOfRingEquiv eR
  have hlocal : ∀ v : HeightOneSpectrum (𝓞 K₁),
      ((W.map e.toRingHom).baseChange ((eP v).adicCompletion K₂)).localEulerFactor
          ((eP v).adicCompletionIntegers K₂) =
        (W.baseChange (v.adicCompletion K₁)).localEulerFactor (v.adicCompletionIntegers K₁) := by
    intro v
    obtain ⟨ev, eI, hV, hI⟩ := adicCompletion_transport e eR (fun _ ↦ rfl) v
    have hbc_eq : (W.map e.toRingHom).baseChange ((eP v).adicCompletion K₂) =
        (W.baseChange (v.adicCompletion K₁)).map ev.toRingHom := by
      change (W.map e.toRingHom).map (algebraMap K₂ ((eP v).adicCompletion K₂)) =
        (W.map (algebraMap K₁ (v.adicCompletion K₁))).map ev.toRingHom
      rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map]
      exact congrArg W.map (RingHom.ext hV).symm
    have hEll_v : (W.baseChange (v.adicCompletion K₁)).IsElliptic := by
      rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
      exact (W.isElliptic_iff.mp hE).map _
    rw [hbc_eq]
    exact localEulerFactor_map_eq eI ev hI (W.baseChange (v.adicCompletion K₁)) (hE := hEll_v)
  let _ : UniformSpace (ArithmeticFunction ℤ) :=
    let _ : UniformSpace ℤ := ⊥
    .comap ((↑) : ArithmeticFunction ℤ → (ℕ → ℤ)) inferInstance
  unfold WeierstrassCurve.LFunction ArithmeticFunction.eulerProduct
  rw [← eP.tprod_eq]
  congr 1; funext v; exact hlocal v

/-- `VariableChange` invariance of `WeierstrassCurve.LFunction` over any number field. -/
private lemma LFunction_variableChange_eq {K : Type*} [Field K] [NumberField K]
    (C : VariableChange K) (W : WeierstrassCurve K) [hE : W.IsElliptic] :
    (C • W).LFunction = W.LFunction := by
  have hlocal : ∀ v : HeightOneSpectrum (𝓞 K),
      ((C • W).baseChange (v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K) =
        (W.baseChange (v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K) := by
    intro v
    set K_v := v.adicCompletion K
    set R_v := v.adicCompletionIntegers K
    set W_v := W.baseChange K_v
    set C_v := C.map (algebraMap K K_v)
    have hbc : (C • W).baseChange K_v = C_v • W_v :=
      (WeierstrassCurve.map_variableChange (W := W) (C := C) (φ := algebraMap K K_v)).symm
    rw [hbc]
    have hEll_v : W_v.IsElliptic := by
      change (W.map (algebraMap K K_v)).IsElliptic
      rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ]
      exact (W.isElliptic_iff.mp hE).map _
    set D₁ := (W_v.exists_isMinimal R_v).choose
    set D₂ := ((C_v • W_v).exists_isMinimal R_v).choose
    set W₁ := W_v.minimal R_v
    set W₂ := (C_v • W_v).minimal R_v
    have hW₁_ell : W₁.IsElliptic := by
      change (D₁ • W_v).IsElliptic
      rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.variableChange_Δ]
      exact ((Units.isUnit _).pow 12).mul (W_v.isElliptic_iff.mp hEll_v)
    have hW₂_eq : W₂ = (D₂ * C_v * D₁⁻¹) • W₁ := by
      change D₂ • (C_v • W_v) = (D₂ * C_v * D₁⁻¹) • (D₁ • W_v)
      rw [mul_assoc, mul_smul, mul_smul, inv_smul_smul]
    have hpoly : (C_v • W_v).localPolynomial R_v = W_v.localPolynomial R_v := by
      unfold WeierstrassCurve.localPolynomial
      exact (localPolynomial_eq_of_isMinimal_eq (R := R_v) (W₁ := W₁) (W₂ := W₂)
        (C := D₂ * C_v * D₁⁻¹) (hE := hW₁_ell) hW₂_eq).symm
    unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
    rw [hpoly]
  unfold WeierstrassCurve.LFunction
  congr 1; funext v; exact hlocal v

/- ==========================================================================
   Part 6D.2: `[K : ℚ] = 1` Reduction and Short Integral CM Model (`j = 0` or `j = 1728`)
   ========================================================================== -/

private lemma ringEquiv_rat_of_finrank_eq_one (K : Type) [Field K] [NumberField K]
    (h1 : Module.finrank ℚ K = 1) : Nonempty (K ≃+* ℚ) := by
  have hinj : Function.Injective (Algebra.linearMap ℚ K) := (algebraMap ℚ K).injective
  have hsurj : Function.Surjective (Algebra.linearMap ℚ K) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [Module.finrank_self, h1])).mp hinj
  exact ⟨(RingEquiv.ofBijective (algebraMap ℚ K) ⟨hinj, hsurj⟩).symm⟩

private lemma exists_short_int_model_of_j_zero_or_1728 (E : WeierstrassCurve.Affine ℚ) [hE : E.IsElliptic]
    (hj : E.j = 0 ∨ E.j = 1728) :
    (∃ A : ℤ, A ≠ 0 ∧ E.LSeries = (WeierstrassCurve.mk 0 0 0 (A : ℚ) 0).LSeries) ∨
    (∃ B : ℤ, B ≠ 0 ∧ E.LSeries = (WeierstrassCurve.mk 0 0 0 0 (B : ℚ)).LSeries) := by
  -- Step 1: Move `E` to short Weierstrass form `W₁ = C₁ • E = ⟨0, 0, 0, p, q⟩`!
  let C₁ : VariableChange ℚ := ⟨1, -E.b₂ / 12, -E.a₁ / 2, -(E.a₃ / 2) + E.a₁ * E.b₂ / 24⟩
  set W₁ : WeierstrassCurve ℚ := C₁ • E
  have ha1 : W₁.a₁ = 0 := by
    simp [W₁, C₁, WeierstrassCurve.variableChange_a₁]; ring
  have ha2 : W₁.a₂ = 0 := by
    simp [W₁, C₁, WeierstrassCurve.variableChange_a₂, WeierstrassCurve.b₂]; ring
  have ha3 : W₁.a₃ = 0 := by
    simp [W₁, C₁, WeierstrassCurve.variableChange_a₃]; ring
  have hW₁_ell : W₁.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.variableChange_Δ]
    exact ((Units.isUnit _).pow 12).mul (E.isElliptic_iff.mp hE)
  have hW₁_Δ_ne : W₁.Δ ≠ 0 := by
    have := W₁.isElliptic_iff.mp hW₁_ell
    exact isUnit_iff_ne_zero.mp this
  have hW₁_j : W₁.j = 0 ∨ W₁.j = 1728 := by
    have hjeq : W₁.j = E.j := WeierstrassCurve.variableChange_j (W := E) (C := C₁)
    rwa [hjeq]
  set p := W₁.a₄
  set q := W₁.a₆
  have hc4_eq : W₁.c₄ = -48 * p := by
    simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, ha1, ha2, ha3, p]; ring
  have hΔ_eq : W₁.Δ = -16 * (4 * p ^ 3 + 27 * q ^ 2) := by
    simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, ha1, ha2, ha3, p, q]; ring
  have hj_eq : W₁.j * W₁.Δ = W₁.c₄ ^ 3 := by
    change (↑W₁.Δ'⁻¹ * W₁.c₄ ^ 3) * W₁.Δ = W₁.c₄ ^ 3
    rw [← W₁.coe_Δ', mul_comm, ← mul_assoc, Units.mul_inv, one_mul]
  -- Helper to show `(C • W₁).LSeries = E.LSeries` for any `C : VariableChange ℚ`
  have hL_eq : ∀ C : VariableChange ℚ, E.LSeries = (C • W₁).LSeries := fun C => by
    unfold WeierstrassCurve.LSeries
    rw [LFunction_variableChange_eq C W₁, LFunction_variableChange_eq C₁ E]
  rcases hW₁_j with hj0 | hj1728
  · -- `j = 0` ⇒ `p = 0`, `q ≠ 0`
    have hp0 : p = 0 := by
      rw [hj0, zero_mul, hc4_eq] at hj_eq
      have h1 : (-48 * p) ^ 3 = 0 := hj_eq.symm
      have h2 : -48 * p = 0 := eq_zero_of_pow_eq_zero h1
      linarith
    have hq0 : q ≠ 0 := by
      intro h0; rw [hp0, h0] at hΔ_eq; norm_num at hΔ_eq; exact hW₁_Δ_ne hΔ_eq
    let d : ℕ := q.den
    have hd_pos : 0 < d := q.pos
    have hd_ne : ((d : ℚ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hd_pos.ne')
    let C₂ : VariableChange ℚ := ⟨Units.mk0 (d : ℚ)⁻¹ hd_ne, 0, 0, 0⟩
    let B : ℤ := q.num * (d : ℤ) ^ 5
    have hB_ne : B ≠ 0 := by
      refine mul_ne_zero ?_ (pow_ne_zero 5 (Nat.cast_ne_zero.mpr hd_pos.ne'))
      exact Rat.num_ne_zero.mpr hq0
    have hmodel : C₂ • W₁ = WeierstrassCurve.mk 0 0 0 0 (B : ℚ) := by
      ext
      · simp [C₂, WeierstrassCurve.variableChange_a₁, ha1]
      · simp [C₂, WeierstrassCurve.variableChange_a₂, ha1, ha2]
      · simp [C₂, WeierstrassCurve.variableChange_a₃, ha1, ha3]
      · simp [C₂, WeierstrassCurve.variableChange_a₄, ha1, ha2, ha3, show W₁.a₄ = 0 from hp0]
      · simp only [C₂, WeierstrassCurve.variableChange_a₆, ha1, ha2, ha3, show W₁.a₄ = 0 from hp0,
          mul_zero, add_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0),
          zero_pow (by norm_num : 3 ≠ 0), Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv]
        have hq_rat : (W₁.a₆ : ℚ) = (q.num : ℚ) / (d : ℚ) := (Rat.num_div_den q).symm
        rw [hq_rat]
        have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
        dsimp only [B]; push_cast; field_simp [hdq]
    right
    refine ⟨B, hB_ne, ?_⟩
    rw [hL_eq C₂, hmodel]
  · -- `j = 1728` ⇒ `q = 0`, `p ≠ 0`
    have hq0 : q = 0 := by
      rw [hj1728, hc4_eq, hΔ_eq] at hj_eq
      have hsq : q ^ 2 = 0 := by linarith
      exact eq_zero_of_pow_eq_zero hsq
    have hp0 : p ≠ 0 := by
      intro h0; rw [h0, hq0] at hΔ_eq; norm_num at hΔ_eq; exact hW₁_Δ_ne hΔ_eq
    let d : ℕ := p.den
    have hd_pos : 0 < d := p.pos
    have hd_ne : ((d : ℚ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hd_pos.ne')
    let C₂ : VariableChange ℚ := ⟨Units.mk0 (d : ℚ)⁻¹ hd_ne, 0, 0, 0⟩
    let A : ℤ := p.num * (d : ℤ) ^ 3
    have hA_ne : A ≠ 0 := by
      refine mul_ne_zero ?_ (pow_ne_zero 3 (Nat.cast_ne_zero.mpr hd_pos.ne'))
      exact Rat.num_ne_zero.mpr hp0
    have hmodel : C₂ • W₁ = WeierstrassCurve.mk 0 0 0 (A : ℚ) 0 := by
      ext
      · simp [C₂, WeierstrassCurve.variableChange_a₁, ha1]
      · simp [C₂, WeierstrassCurve.variableChange_a₂, ha1, ha2]
      · simp [C₂, WeierstrassCurve.variableChange_a₃, ha1, ha3]
      · simp only [C₂, WeierstrassCurve.variableChange_a₄, ha1, ha2, ha3,
          mul_zero, add_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0),
          Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv]
        have hp_rat : (W₁.a₄ : ℚ) = (p.num : ℚ) / (d : ℚ) := (Rat.num_div_den p).symm
        rw [hp_rat]
        have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
        dsimp only [A]; push_cast; field_simp [hdq]
      · simp [C₂, WeierstrassCurve.variableChange_a₆, ha1, ha2, ha3, show W₁.a₆ = 0 from hq0]
    left
    refine ⟨A, hA_ne, ?_⟩
    rw [hL_eq C₂, hmodel]

end LSeriesTransport

/-- The reciprocal Gamma function `s ↦ (Complex.Gamma s)⁻¹` is entire on `ℂ`. -/
private lemma differentiable_inv_Gamma : Differentiable ℂ (fun s : ℂ => (Complex.Gamma s)⁻¹) := by
  intro s
  by_cases hre : 0 < s.re
  · exact (Complex.differentiableAt_Gamma s (fun m => by
      intro h0
      have hre0 : s.re = -(m : ℝ) := by
        have := congrArg Complex.re h0
        simpa using this
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith)).inv (Complex.Gamma_ne_zero_of_re_pos hre)
  · have hs_lt : s.re < 1 := by linarith
    have hopen : IsOpen {z : ℂ | z.re < 1} := isOpen_lt Complex.continuous_re continuous_const
    have heq : (fun z : ℂ => (Complex.Gamma z)⁻¹) =ᶠ[𝓝 s]
        (fun z : ℂ => Complex.sin (π * z) * Complex.Gamma (1 - z) / (π : ℂ)) := by
      filter_upwards [hopen.mem_nhds hs_lt] with z hz
      have h1z : 0 < (1 - z).re := by simp; linarith
      have hG1z_ne : Complex.Gamma (1 - z) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos h1z
      have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      by_cases hpole : ∃ m : ℕ, z = -(m : ℂ)
      · obtain ⟨m, rfl⟩ := hpole
        rw [Complex.Gamma_neg_nat_eq_zero, inv_zero]
        have hsin0 : Complex.sin (π * -(m : ℂ)) = 0 := by
          rw [mul_neg, Complex.sin_neg, mul_comm, Complex.sin_nat_mul_pi, neg_zero]
        rw [hsin0, zero_mul, zero_div]
      · have hGz_ne : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero (fun m hm => hpole ⟨m, hm⟩)
        have hrefl := Complex.Gamma_mul_Gamma_one_sub z
        have hsin_ne : Complex.sin (π * z) ≠ 0 := by
          intro h0
          rw [h0, div_zero] at hrefl
          exact mul_ne_zero hGz_ne hG1z_ne hrefl
        field_simp [hGz_ne, hpi_ne]
        have h1 : Complex.Gamma z * Complex.Gamma (1 - z) * Complex.sin (π * z) = (π : ℂ) := by
          rw [hrefl, div_mul_cancel₀ _ hsin_ne]
        linear_combination h1.symm
    have hdiff_rhs : DifferentiableAt ℂ
        (fun z : ℂ => Complex.sin (π * z) * Complex.Gamma (1 - z) / (π : ℂ)) s := by
      have h1 : DifferentiableAt ℂ (fun z : ℂ => Complex.sin ((π : ℂ) * z)) s :=
        ((differentiableAt_const (π : ℂ)).mul differentiableAt_id).csin
      have h2 : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (1 - z)) s := by
        have h1s : 0 < (1 - s).re := by simp; linarith
        refine (Complex.differentiableAt_Gamma (1 - s) (fun m hm => ?_)).comp s
          ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id)
        have hre0 : (1 - s).re = -(m : ℝ) := by
          have := congrArg Complex.re hm; simpa using this
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith
      exact (h1.mul h2).div_const (π : ℂ)
    exact hdiff_rhs.congr_of_eventuallyEq heq

/-- If `‖a n‖ ≤ (Nat.divisors n).card * √n` for all `n ≥ 1`, then `LSeriesSummable a s` for `3/2 < s.re`. -/
private lemma lSeriesSummable_of_divisor_sqrt_bound {a : ℕ → ℂ}
    (hbd : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ ((Nat.divisors n).card : ℝ) * Real.sqrt (n : ℝ))
    {s : ℂ} (hs : 3 / 2 < s.re) : LSeriesSummable a s := by
  let w : ℂ := s - (1 / 2 : ℂ)
  have hw : 1 < w.re := by simp [w]; linarith
  have hz : LSeriesSummable (fun n => ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) n)) w :=
    ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hw
  have hzz : LSeriesSummable
      (fun n => (((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * ArithmeticFunction.zeta) n)) w :=
    ArithmeticFunction.LSeriesSummable_mul hz hz
  refine Summable.of_norm_bounded (g := fun n => ‖LSeries.term
      (fun k => (((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * ArithmeticFunction.zeta) k)) w n‖)
      hzz.norm fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [LSeries.term]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hzz_val : ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * ArithmeticFunction.zeta) n =
        ((Nat.divisors n).card : ℂ) := by
      rw [ArithmeticFunction.mul_apply]
      have h1 : ∀ x ∈ Nat.divisorsAntidiagonal n,
          (ArithmeticFunction.zeta : ArithmeticFunction ℂ) x.1 *
            (ArithmeticFunction.zeta : ArithmeticFunction ℂ) x.2 = 1 := by
        intro x hx
        have hne1 : x.1 ≠ 0 := (Nat.fst_mem_divisors_of_mem_antidiagonal hx |> Nat.pos_of_mem_divisors).ne'
        have hne2 : x.2 ≠ 0 := (Nat.snd_mem_divisors_of_mem_antidiagonal hx |> Nat.pos_of_mem_divisors).ne'
        simp [ArithmeticFunction.zeta_apply, hne1, hne2]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : (Nat.divisorsAntidiagonal n).card = (Nat.divisors n).card := by
        refine Finset.card_bij (fun x _ => x.1)
          (fun x hx => Nat.fst_mem_divisors_of_mem_antidiagonal hx)
          (fun x hx y hy hxy => ?_)
          (fun d hd => ⟨(d, n / d), Nat.mem_divisorsAntidiagonal.mpr
            ⟨Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd), hn0⟩, rfl⟩)
        have hx' := (Nat.mem_divisorsAntidiagonal.mp hx).1
        have hy' := (Nat.mem_divisorsAntidiagonal.mp hy).1
        have hpos : 0 < x.1 := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hx)
        ext
        · exact hxy
        · rw [← hxy] at hy'
          exact Nat.eq_of_mul_eq_mul_left hpos (hx'.trans hy'.symm)
      rw [hcard]
    rw [LSeries.term_of_ne_zero hn0, LSeries.term_of_ne_zero hn0, norm_div, norm_div, hzz_val,
      Complex.norm_natCast, Complex.norm_natCast_cpow_of_pos (by omega),
      Complex.norm_natCast_cpow_of_pos (by omega)]
    have hwre : w.re = s.re - 1 / 2 := by simp [w]
    rw [hwre, Real.rpow_sub hn_pos, div_div_eq_mul_div, ← Real.sqrt_eq_rpow]
    exact div_le_div_of_nonneg_right (hbd n hn1) (Real.rpow_nonneg hn_pos.le _)

/-- Tail bound `∑' n, (if N ≤ n then 1 / (n : ℝ)^2 else 0) ≤ 2 / N` for `1 ≤ N`. -/
private lemma tsum_inv_sq_tail_le {N : ℕ} (hN : 1 ≤ N) :
    (∑' n : ℕ, if N ≤ n then (1 : ℝ) / ((n : ℝ) ^ 2) else 0) ≤ 2 / (N : ℝ) := by
  have hsum_inv_sq : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) := by
    simp only [one_div]
    exact Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
  have htele : ∀ n : ℕ, 2 ≤ n →
      (1 : ℝ) / ((n : ℝ) ^ 2) ≤ (1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      have : 1 ≤ n - 1 := by omega
      positivity
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast]
    rw [div_sub_div _ _ (by linarith) hn_pos.ne']
    rw [div_le_div_iff₀ (by positivity) (by nlinarith)]
    nlinarith
  have hpart : ∀ M : ℕ, (∑ n ∈ Finset.range M, if N ≤ n then (1 : ℝ) / ((n : ℝ) ^ 2) else 0) ≤ 2 / (N : ℝ) := by
    intro M
    rcases eq_or_ne N 1 with rfl | hN2
    · -- For N = 1, 1/1^2 + ∑_{n=2}^{M-1} (1/(n-1) - 1/n) = 1 + (1 - 1/(M-1)) ≤ 2
      have hbd_step : ∀ k : ℕ,
          (∑ n ∈ Finset.range k, if 1 ≤ n then (1 : ℝ) / ((n : ℝ) ^ 2) else 0) ≤
            if k ≤ 1 then 0 else 2 - 1 / ((k - 1 : ℕ) : ℝ) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ]
          rcases eq_or_ne k 0 with rfl | hk1
          · simp
          · rcases eq_or_ne k 1 with rfl | hk2
            · norm_num
            · have hk_ge2 : 2 ≤ k := by omega
              rw [if_neg (by omega : ¬ k ≤ 1)] at ih
              rw [if_pos (by omega : 1 ≤ k), if_neg (by omega : ¬ k + 1 ≤ 1)]
              have ht := htele k hk_ge2
              have hsub : k + 1 - 1 = k := by omega
              rw [hsub]
              linarith
      refine (hbd_step M).trans ?_
      split_ifs
      · positivity
      · have : (0 : ℝ) ≤ 1 / ((M - 1 : ℕ) : ℝ) := by positivity
        linarith
    · have hN_ge2 : 2 ≤ N := by omega
      have hbd_step : ∀ k : ℕ,
          (∑ n ∈ Finset.range k, if N ≤ n then (1 : ℝ) / ((n : ℝ) ^ 2) else 0) ≤
            if k ≤ N then 0 else 1 / ((N - 1 : ℕ) : ℝ) - 1 / ((k - 1 : ℕ) : ℝ) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ]
          by_cases hk : k < N
          · rw [if_neg (by omega), add_zero, if_pos (by omega)]
            rw [if_pos (by omega)] at ih; exact ih
          · by_cases hkeq : k = N
            · subst hkeq
              rw [if_pos (le_refl _)] at ih
              rw [if_pos (le_refl _), if_neg (by omega : ¬ k + 1 ≤ k)]
              have hsub : k + 1 - 1 = k := by omega
              rw [hsub]
              linarith [htele k hN_ge2]
            · have hk_gt : N < k := by omega
              rw [if_neg (by omega : ¬ k ≤ N)] at ih
              rw [if_pos (by omega : N ≤ k), if_neg (by omega : ¬ k + 1 ≤ N)]
              have hsub : k + 1 - 1 = k := by omega
              rw [hsub]
              linarith [htele k (by omega)]
      refine (hbd_step M).trans ?_
      split_ifs
      · positivity
      · have h1 : (0 : ℝ) ≤ 1 / ((M - 1 : ℕ) : ℝ) := by positivity
        have h2 : (1 : ℝ) / ((N - 1 : ℕ) : ℝ) ≤ 2 / (N : ℝ) := by
          have hN2' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge2
          have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
          rw [hcast, div_le_div_iff₀ (by linarith) (by linarith)]
          linarith
        linarith
  have hsumm : Summable (fun n : ℕ => if N ≤ n then (1 : ℝ) / ((n : ℝ) ^ 2) else 0) :=
    Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
      (fun n => by split_ifs; exact le_refl _; positivity) hsum_inv_sq
  exact le_of_tendsto hsumm.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall hpart)

/-- Bound on `LSeries.logMul^[m] a n` for `n ≥ 1`. -/
private lemma norm_logMul_iterate (a : ℕ → ℂ) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ‖(LSeries.logMul^[m] a) n‖ = (Real.log (n : ℝ)) ^ m * ‖a n‖ := by
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', LSeries.logMul, norm_mul,
      show Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) from (Complex.ofReal_log hn_nn).symm,
      Complex.norm_real, Real.norm_of_nonneg hlog_nn, ih, pow_succ', mul_assoc]

/-- Elementary bound `(Real.log n)^m ≤ m! * n` for `n ≥ 1`. -/
private lemma log_pow_le_factorial_mul (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (Real.log (n : ℝ)) ^ m ≤ (m.factorial : ℝ) * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have h1 := Real.pow_div_factorial_le_exp (Real.log (n : ℝ)) hlog_nn m
  rw [Real.exp_log hn_pos] at h1
  have hmf : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [div_le_iff₀ hmf] at h1
  linarith

/-- Core bridge from completed entire `F₀ = Γ(s) · E.LSeries s` + divisor/linear bounds to
`HasseWeil.HasAnalyticContinuation E F` and Taylor-truncation convergence at `s = 1`. -/
private lemma hasAnalyticContinuation_and_taylor_of_completed
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (F₀ : ℂ → ℂ) (hF₀_diff : Differentiable ℂ F₀)
    (hF₀_eq : ∀ s : ℂ, 3 ≤ s.re → F₀ s = Complex.Gamma s * E.LSeries s)
    (hdiv_bd : ∀ n : ℕ, 1 ≤ n → ‖(E.LFunction n : ℂ)‖ ≤ ((Nat.divisors n).card : ℝ) * Real.sqrt (n : ℝ))
    (C_a : ℝ) (hCa_nn : 0 ≤ C_a) (hlin_bd : ∀ n : ℕ, ‖(E.LFunction n : ℂ)‖ ≤ C_a * (n : ℝ)) :
    let a : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
    let T (j K : ℕ) : ℂ :=
      ∑ k ∈ Finset.range K, (k.factorial : ℂ)⁻¹ *
        ((-1 : ℂ) ^ (k + j) * (∑ n ∈ Finset.range (4096 ^ K),
          LSeries.term (LSeries.logMul^[k + j] a) 4 n)) * (1 - 4 : ℂ) ^ k
    ∃ F : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E F ∧
      ∀ j : ℕ, Tendsto (T j) atTop (𝓝 (iteratedDeriv j F 1)) := by
  intro a T
  let F : ℂ → ℂ := fun s => F₀ s * (Complex.Gamma s)⁻¹
  have hF_diff : Differentiable ℂ F := hF₀_diff.mul differentiable_inv_Gamma
  have hF_an : ∀ z : ℂ, AnalyticAt ℂ F z :=
    fun z => (Complex.analyticOnNhd_univ_iff_differentiable.mpr hF_diff) z (Set.mem_univ z)
  have habs_le : LSeries.abscissaOfAbsConv a ≤ ((3 / 2 : ℝ) : EReal) := by
    refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun x hx => ?_
    exact lSeriesSummable_of_divisor_sqrt_bound hdiv_bd (by simpa using hx)
  have hL_an : AnalyticOnNhd ℂ (LSeries a) {s : ℂ | 3 / 2 < s.re} := by
    rw [Complex.analyticOnNhd_iff_differentiableOn (isOpen_lt continuous_const Complex.continuous_re)]
    refine (LSeries_differentiableOn a).mono fun s hs => ?_
    exact lt_of_le_of_lt habs_le (EReal.coe_lt_coe_iff.mpr hs)
  have hF_eq_L : ∀ s : ℂ, 3 / 2 < s.re → F s = E.LSeries s := by
    have hU_open : IsOpen {s : ℂ | (3 / 2 : ℝ) < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have hU_pre : IsPreconnected {s : ℂ | (3 / 2 : ℝ) < s.re} :=
      (convex_halfSpace_re_gt (3 / 2 : ℝ)).isPreconnected
    have h4_mem : (4 : ℂ) ∈ {s : ℂ | (3 / 2 : ℝ) < s.re} := by norm_num
    have hev : F =ᶠ[𝓝 (4 : ℂ)] LSeries a := by
      have h3_open : IsOpen {s : ℂ | (3 : ℝ) < s.re} :=
        isOpen_lt continuous_const Complex.continuous_re
      filter_upwards [h3_open.mem_nhds (by norm_num : (3 : ℝ) < (4 : ℂ).re)] with s hs
      have hGne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
      show F₀ s * (Complex.Gamma s)⁻¹ = LSeries a s
      rw [hF₀_eq s hs.le, mul_comm (Complex.Gamma s), mul_assoc, mul_inv_cancel₀ hGne, mul_one]
      rfl
    have heq := (Complex.analyticOnNhd_univ_iff_differentiable.mpr hF_diff |>.mono
      (Set.subset_univ _)).eqOn_of_preconnected_of_eventuallyEq hL_an hU_pre h4_mem hev
    intro s hs
    exact heq hs
  refine ⟨F, ⟨hF_an, hF_eq_L⟩, fun j => ?_⟩
  -- Step 1: Exact Taylor partial sums of `g := iteratedDeriv j F` around `4` converge to `g 1`.
  have hg_diff : Differentiable ℂ (iteratedDeriv j F) := by
    induction j with
    | zero => simpa using hF_diff
    | succ j ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv
  let R₁ : NNReal := 1
  have hpr := hg_diff.hasFPowerSeriesOnBall (4 : ℂ) (R := R₁) one_pos
  have hsum_exact : HasSum
      (fun k : ℕ => (k.factorial : ℂ)⁻¹ * iteratedDeriv (k + j) F 4 * (1 - 4 : ℂ) ^ k)
      (iteratedDeriv j F 1) := by
    have hs0 := hpr.hasSum_sub (by simp : (1 : ℂ) ∈ Metric.eball 4 ⊤)
    refine hs0.congr_fun fun k => ?_
    have hcoeff : cauchyPowerSeries (iteratedDeriv j F) 4 R₁ k (fun _ => (1 : ℂ) - 4) =
        (1 - 4 : ℂ) ^ k * cauchyPowerSeries (iteratedDeriv j F) 4 R₁ k (fun _ => 1) := by
      have hsm : (fun _ : Fin k => (1 : ℂ) - 4) = fun _ => ((1 : ℂ) - 4) • (1 : ℂ) := by
        ext; simp
      rw [hsm, ContinuousMultilinearMap.map_smul_univ]
      simp [smul_eq_mul]
    have hfact := hpr.factorial_smul 1 k
    simp only [nsmul_eq_mul] at hfact
    have hkf_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hval : cauchyPowerSeries (iteratedDeriv j F) 4 R₁ k (fun _ => 1) =
        (k.factorial : ℂ)⁻¹ * iteratedDeriv k (iteratedDeriv j F) 4 := by
      rw [← iteratedDeriv_eq_iteratedFDeriv] at hfact
      rw [← hfact, inv_mul_cancel_left₀ hkf_ne]
    have hit : iteratedDeriv k (iteratedDeriv j F) 4 = iteratedDeriv (k + j) F 4 := by
      simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]
    rw [hcoeff, hval, hit]
    ring
  -- Step 2: Identify `iteratedDeriv m F 4 = (-1)^m * LSeries (LSeries.logMul^[m] a) 4`.
  have hderiv4 : ∀ m : ℕ, iteratedDeriv m F 4 = (-1 : ℂ) ^ m * LSeries (LSeries.logMul^[m] a) 4 := by
    intro m
    have hev : F =ᶠ[𝓝 (4 : ℂ)] LSeries a := by
      have hopen : IsOpen {s : ℂ | (3 / 2 : ℝ) < s.re} :=
        isOpen_lt continuous_const Complex.continuous_re
      filter_upwards [hopen.mem_nhds (by norm_num : (3 / 2 : ℝ) < (4 : ℂ).re)] with s hs
      exact hF_eq_L s hs
    rw [hev.iteratedDeriv_eq m]
    exact LSeries_iteratedDeriv m (lt_of_le_of_lt habs_le (EReal.coe_lt_coe_iff.mpr (by norm_num)))
  -- Step 3: Define exact partial sum `S_exact` and show `S_exact K → iteratedDeriv j F 1`.
  let S_exact (K : ℕ) : ℂ :=
    ∑ k ∈ Finset.range K, (k.factorial : ℂ)⁻¹ *
      ((-1 : ℂ) ^ (k + j) * LSeries (LSeries.logMul^[k + j] a) 4) * (1 - 4 : ℂ) ^ k
  have hS_tend : Tendsto S_exact atTop (𝓝 (iteratedDeriv j F 1)) := by
    have h1 := hsum_exact.tendsto_sum_nat
    refine h1.congr fun K => Finset.sum_congr rfl fun k _ => ?_
    rw [hderiv4 (k + j)]
  -- Step 4: Bound truncation error `‖S_exact K - T j K‖ ≤ (2 * C_a * j! * 2^j) * (6 / 4096)^K → 0`.
  have herr_tend : Tendsto (fun K => S_exact K - T j K) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let Mconst : ℝ := 2 * C_a * (j.factorial : ℝ) * (2 : ℝ) ^ j
    have hM_nn : 0 ≤ Mconst := by positivity
    have hgeom : Tendsto (fun K : ℕ => Mconst * ((6 : ℝ) / 4096) ^ K) atTop (𝓝 0) := by
      have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 6 / 4096) (by norm_num)
      simpa using h0.const_mul Mconst
    refine squeeze_zero_norm' ?_ hgeom
    filter_upwards [Filter.eventually_ge_atTop 1] with K hK1
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hdiff_eq : S_exact K - T j K =
        ∑ k ∈ Finset.range K, (k.factorial : ℂ)⁻¹ *
          ((-1 : ℂ) ^ (k + j) * (LSeries (LSeries.logMul^[k + j] a) 4 -
            ∑ n ∈ Finset.range (4096 ^ K), LSeries.term (LSeries.logMul^[k + j] a) 4 n)) *
          (1 - 4 : ℂ) ^ k := by
      simp only [S_exact, T, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hdiff_eq]
    have hN1 : 1 ≤ 4096 ^ K := Nat.one_le_pow K 4096 (by norm_num)
    have hterm_bd : ∀ k ∈ Finset.range K,
        ‖(k.factorial : ℂ)⁻¹ *
          ((-1 : ℂ) ^ (k + j) * (LSeries (LSeries.logMul^[k + j] a) 4 -
            ∑ n ∈ Finset.range (4096 ^ K), LSeries.term (LSeries.logMul^[k + j] a) 4 n)) *
          (1 - 4 : ℂ) ^ k‖ ≤
        (Mconst / ((4096 : ℝ) ^ K)) * (6 : ℝ) ^ k := by
      intro k hk
      have hsumm_m : LSeriesSummable (LSeries.logMul^[k + j] a) 4 := by
        apply LSeriesSummable_of_abscissaOfAbsConv_lt_re
        rw [LSeries.absicssaOfAbsConv_logPowMul]
        exact lt_of_le_of_lt habs_le (EReal.coe_lt_coe_iff.mpr (by norm_num))
      have htail_eq : LSeries (LSeries.logMul^[k + j] a) 4 -
          ∑ n ∈ Finset.range (4096 ^ K), LSeries.term (LSeries.logMul^[k + j] a) 4 n =
          ∑' n : ℕ, if 4096 ^ K ≤ n then LSeries.term (LSeries.logMul^[k + j] a) 4 n else 0 := by
        have hsplit := hsumm_m.hasSum
        have hfin_summ : Summable (fun n : ℕ =>
            if n < 4096 ^ K then LSeries.term (LSeries.logMul^[k + j] a) 4 n else 0) :=
          summable_of_ne_finset_zero (s := Finset.range (4096 ^ K)) fun n hn => by
            rw [if_neg (Finset.mem_range.not.mp hn)]
        have h1 : HasSum (fun n : ℕ => if n < 4096 ^ K then LSeries.term (LSeries.logMul^[k + j] a) 4 n else 0)
            (∑ n ∈ Finset.range (4096 ^ K), LSeries.term (LSeries.logMul^[k + j] a) 4 n) := by
          have hts := hfin_summ.hasSum
          have hts_eq : (∑' n : ℕ, if n < 4096 ^ K then LSeries.term (LSeries.logMul^[k + j] a) 4 n else 0) =
              ∑ n ∈ Finset.range (4096 ^ K), LSeries.term (LSeries.logMul^[k + j] a) 4 n := by
            rw [tsum_eq_sum (s := Finset.range (4096 ^ K)) (fun n hn => by
              rw [if_neg (Finset.mem_range.not.mp hn)])]
            exact Finset.sum_congr rfl fun n hn => if_pos (Finset.mem_range.mp hn)
          rwa [hts_eq] at hts
        have hsub := hsplit.sub h1
        have hfun : (fun n : ℕ => LSeries.term (LSeries.logMul^[k + j] a) 4 n -
            if n < 4096 ^ K then LSeries.term (LSeries.logMul^[k + j] a) 4 n else 0) =
            (fun n : ℕ => if 4096 ^ K ≤ n then LSeries.term (LSeries.logMul^[k + j] a) 4 n else 0) := by
          funext n
          by_cases hlt : n < 4096 ^ K
          · rw [if_pos hlt, if_neg (by omega), sub_self]
          · rw [if_neg hlt, if_pos (by omega), sub_zero]
        rw [hfun] at hsub
        exact hsub.tsum_eq.symm
      have htail_norm : ‖LSeries (LSeries.logMul^[k + j] a) 4 -
          ∑ n ∈ Finset.range (4096 ^ K), LSeries.term (LSeries.logMul^[k + j] a) 4 n‖ ≤
          C_a * ((k + j).factorial : ℝ) * (2 / ((4096 : ℝ) ^ K)) := by
        rw [htail_eq]
        have hdom_summ : Summable (fun n : ℕ => if 4096 ^ K ≤ n then
            C_a * ((k + j).factorial : ℝ) * ((1 : ℝ) / ((n : ℝ) ^ 2)) else 0) := by
          have h1 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) := by
            simp only [one_div]
            exact Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
          refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
            (fun n => by split_ifs; exact le_refl _; positivity) (h1.mul_left _)
        have hpw : ∀ n : ℕ, ‖if 4096 ^ K ≤ n then LSeries.term (LSeries.logMul^[k + j] a) 4 n else 0‖ ≤
            if 4096 ^ K ≤ n then C_a * ((k + j).factorial : ℝ) * ((1 : ℝ) / ((n : ℝ) ^ 2)) else 0 := by
          intro n
          split_ifs with hn
          · have hn1 : 1 ≤ n := hN1.trans hn
            have hn0 : n ≠ 0 := by omega
            have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
            rw [LSeries.term_of_ne_zero hn0, norm_div, norm_logMul_iterate a (k + j) hn1,
              Complex.norm_natCast_cpow_of_pos (by omega)]
            have h4re : ((4 : ℂ).re : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
            rw [h4re, Real.rpow_natCast]
            have hlog_bd := log_pow_le_factorial_mul (k + j) hn1
            have ha_bd : ‖a n‖ ≤ C_a * (n : ℝ) := hlin_bd n
            have hnum : (Real.log (n : ℝ)) ^ (k + j) * ‖a n‖ ≤
                (((k + j).factorial : ℝ) * (n : ℝ)) * (C_a * (n : ℝ)) :=
              mul_le_mul hlog_bd ha_bd (norm_nonneg _) (by positivity)
            calc (Real.log (n : ℝ)) ^ (k + j) * ‖a n‖ / (n : ℝ) ^ 4
                ≤ (((k + j).factorial : ℝ) * (n : ℝ)) * (C_a * (n : ℝ)) / (n : ℝ) ^ 4 :=
                  div_le_div_of_nonneg_right hnum (by positivity)
              _ = C_a * ((k + j).factorial : ℝ) * (1 / (n : ℝ) ^ 2) := by
                  field_simp [hn_pos.ne']
          · simp
        refine (norm_tsum_le_tsum_norm ?_).trans ?_
        · exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpw hdom_summ
        · calc (∑' n : ℕ, ‖if 4096 ^ K ≤ n then LSeries.term (LSeries.logMul^[k + j] a) 4 n else 0‖)
              ≤ ∑' n : ℕ, if 4096 ^ K ≤ n then C_a * ((k + j).factorial : ℝ) * ((1 : ℝ) / ((n : ℝ) ^ 2)) else 0 :=
                Summable.tsum_le_tsum hpw
                  (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpw hdom_summ) hdom_summ
            _ = C_a * ((k + j).factorial : ℝ) * (∑' n : ℕ, if 4096 ^ K ≤ n then (1 : ℝ) / ((n : ℝ) ^ 2) else 0) := by
                rw [← tsum_mul_left]
                congr 1; funext n; split_ifs <;> ring
            _ ≤ C_a * ((k + j).factorial : ℝ) * (2 / ((4096 ^ K : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left (tsum_inv_sq_tail_le hN1) (by positivity)
            _ = C_a * ((k + j).factorial : ℝ) * (2 / ((4096 : ℝ) ^ K)) := by push_cast; rfl
      -- Combine with `(k!)⁻¹ * 3^k` and `(k + j)! / k! = j! * choose (k + j) j ≤ j! * 2^(k + j)`
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_mul, norm_pow, norm_neg,
        norm_one, one_pow, one_mul, norm_pow]
      have h14 : ‖(1 - 4 : ℂ)‖ = 3 := by
        have : (1 - 4 : ℂ) = ((-3 : ℝ) : ℂ) := by norm_num
        rw [this, Complex.norm_real, Real.norm_eq_abs]; norm_num
      rw [h14]
      have hcomb : ((k + j).factorial : ℝ) / (k.factorial : ℝ) ≤ (j.factorial : ℝ) * (2 : ℝ) ^ (k + j) := by
        have hch : (k + j).choose j * (j.factorial * k.factorial) = (k + j).factorial := by
          have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left j k)
          rw [Nat.add_sub_cancel] at this
          linarith
        have hch_le : (k + j).choose j ≤ 2 ^ (k + j) := Nat.choose_le_two_pow (k + j) j
        have hkf_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
        rw [div_le_iff₀ hkf_pos]
        have hcast : ((k + j).factorial : ℝ) = ((k + j).choose j : ℝ) * ((j.factorial : ℝ) * (k.factorial : ℝ)) := by
          exact_mod_cast hch.symm
        rw [hcast]
        have hch_le' : ((k + j).choose j : ℝ) ≤ (2 : ℝ) ^ (k + j) := by exact_mod_cast hch_le
        calc ((k + j).choose j : ℝ) * ((j.factorial : ℝ) * (k.factorial : ℝ))
            ≤ (2 : ℝ) ^ (k + j) * ((j.factorial : ℝ) * (k.factorial : ℝ)) :=
              mul_le_mul_of_nonneg_right hch_le' (by positivity)
          _ = (j.factorial : ℝ) * (2 : ℝ) ^ (k + j) * (k.factorial : ℝ) := by ring
      calc (k.factorial : ℝ)⁻¹ *
            ‖LSeries (LSeries.logMul^[k + j] a) 4 -
              ∑ n ∈ Finset.range (4096 ^ K), LSeries.term (LSeries.logMul^[k + j] a) 4 n‖ * 3 ^ k
          ≤ (k.factorial : ℝ)⁻¹ * (C_a * ((k + j).factorial : ℝ) * (2 / (4096 : ℝ) ^ K)) * 3 ^ k := by
            gcongr
        _ = (2 * C_a / (4096 : ℝ) ^ K) * (((k + j).factorial : ℝ) / (k.factorial : ℝ)) * 3 ^ k := by ring
        _ ≤ (2 * C_a / (4096 : ℝ) ^ K) * ((j.factorial : ℝ) * (2 : ℝ) ^ (k + j)) * 3 ^ k := by
            gcongr
        _ = (Mconst / (4096 : ℝ) ^ K) * (6 : ℝ) ^ k := by
            dsimp only [Mconst]
            rw [pow_add, show (6 : ℝ) ^ k = (2 : ℝ) ^ k * (3 : ℝ) ^ k by rw [← mul_pow]; norm_num]
            ring
    refine (norm_sum_le _ _).trans ?_
    calc (∑ k ∈ Finset.range K, ‖(k.factorial : ℂ)⁻¹ *
            ((-1 : ℂ) ^ (k + j) * (LSeries (LSeries.logMul^[k + j] a) 4 -
              ∑ n ∈ Finset.range (4096 ^ K), LSeries.term (LSeries.logMul^[k + j] a) 4 n)) *
            (1 - 4 : ℂ) ^ k‖)
        ≤ ∑ k ∈ Finset.range K, (Mconst / (4096 : ℝ) ^ K) * (6 : ℝ) ^ k :=
          Finset.sum_le_sum hterm_bd
      _ = (Mconst / (4096 : ℝ) ^ K) * (∑ k ∈ Finset.range K, (6 : ℝ) ^ k) := by
          rw [← Finset.mul_sum]
      _ ≤ (Mconst / (4096 : ℝ) ^ K) * (6 : ℝ) ^ K := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hgs := geom_sum_eq (by norm_num : (6 : ℝ) ≠ 1) K
          rw [hgs]
          have : (6 : ℝ) ^ K ≥ 1 := one_le_pow₀ (by norm_num)
          linarith
      _ = Mconst * ((6 : ℝ) / 4096) ^ K := by rw [div_pow]; ring
  have hT_eq : T j = fun K => S_exact K - (S_exact K - T j K) := by funext K; ring
  rw [hT_eq]
  simpa using hS_tend.sub herr_tend

/- ==========================================================================
   Part 6E: Divisor-Sqrt Bound, Entire Continuation, and Taylor Convergence at s = 1
   ========================================================================== -/

section TaylorContinuation

open WeierstrassCurve NumberField IsDedekindDomain

/-- Divisor-times-sqrt coefficient bound for any `QuadRing.MultCharData β` with unit-modulus `ψ`
and ramified prime dividing `mc.M`. -/
private lemma multCharData_coeff_divisor_sqrt_bound {β : ℕ} (mc : QuadRing.MultCharData β)
    (hnorm1 : ∀ z : QuadRing β, Nat.Coprime z.norm mc.M → ‖mc.ψ z‖ = 1)
    (hram : (β = 0 → 2 ∣ mc.M) ∧ (β = 1 → 3 ∣ mc.M)) :
    ∀ n : ℕ, 1 ≤ n → ‖mc.coeff n‖ ≤ ((Nat.divisors n).card : ℝ) * Real.sqrt (n : ℝ) := by
  have hphi_le : ∀ z : QuadRing β, ‖mc.phi z‖ ≤ Real.sqrt (z.norm : ℝ) := by
    intro z
    rw [QuadRing.MultCharData.phi, norm_mul]
    by_cases hcop : Nat.Coprime z.norm mc.M
    · rw [hnorm1 z hcop, one_mul]
      have hnormC : QuadRing.toComplex (hβ := mc.hβ) z *
          starRingEnd ℂ (QuadRing.toComplex (hβ := mc.hβ) z) = (z.norm : ℂ) := by
        rw [← QuadRing.toComplex_conj, ← RingHom.map_mul, QuadRing.mul_conj,
          ← QuadRing.norm_cast_int (hβ := mc.hβ), map_intCast, Int.cast_natCast]
      have hnsq : ‖QuadRing.toComplex (hβ := mc.hβ) z‖ ^ 2 = (z.norm : ℝ) := by
        have h1 : Complex.normSq (QuadRing.toComplex (hβ := mc.hβ) z) = (z.norm : ℝ) := by
          have h2 := congrArg Complex.re hnormC
          rwa [Complex.mul_conj, Complex.ofReal_re, Complex.natCast_re] at h2
        rw [Complex.sq_norm, h1]
      rw [← hnsq, Real.sqrt_sq (norm_nonneg _)]
    · rw [mc.vanish_not_coprime z hcop, norm_zero, zero_mul]
      exact Real.sqrt_nonneg _
  have hprime_pow : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k →
      ‖mc.coeff (p ^ k)‖ ≤ ((Nat.divisors (p ^ k)).card : ℝ) * Real.sqrt ((p ^ k : ℕ) : ℝ) := by
    intro p hp k hk
    have hcard_pk : (Nat.divisors (p ^ k)).card = k + 1 := by
      rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
    have hsqrt_pow : ∀ m : ℕ, Real.sqrt ((p : ℝ) ^ m) = Real.sqrt (p : ℝ) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ j ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg (Nat.cast_nonneg p) j), ih, pow_succ]
    rw [hcard_pk, Nat.cast_pow, hsqrt_pow k]
    by_cases hpM : p ∣ mc.M
    · rw [mc.coeff_prime_pow_of_dvd hp hpM hk, norm_zero]; positivity
    · have hsplit_bd : ∀ ϖ : QuadRing β, ϖ.norm = p → ¬ (ϖ ∣ ϖ.conj) →
          ‖mc.coeff (p ^ k)‖ ≤ ((k + 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ) ^ k := by
        intro ϖ hϖn hsplit
        rw [mc.coeff_prime_pow_split hp hϖn hsplit k]
        refine (norm_sum_le _ _).trans ?_
        have hterm : ∀ j ∈ Finset.range (k + 1),
            ‖mc.phi ϖ ^ j * mc.phi ϖ.conj ^ (k - j)‖ ≤ Real.sqrt (p : ℝ) ^ k := by
          intro j hj
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [norm_mul, norm_pow, norm_pow]
          have h1 : ‖mc.phi ϖ‖ ^ j ≤ Real.sqrt (p : ℝ) ^ j := by
            gcongr; simpa [hϖn] using hphi_le ϖ
          have h2 : ‖mc.phi ϖ.conj‖ ^ (k - j) ≤ Real.sqrt (p : ℝ) ^ (k - j) := by
            gcongr; simpa [QuadRing.norm_conj, hϖn] using hphi_le ϖ.conj
          calc ‖mc.phi ϖ‖ ^ j * ‖mc.phi ϖ.conj‖ ^ (k - j)
              ≤ Real.sqrt (p : ℝ) ^ j * Real.sqrt (p : ℝ) ^ (k - j) :=
                mul_le_mul h1 h2 (by positivity) (by positivity)
            _ = Real.sqrt (p : ℝ) ^ (j + (k - j)) := (pow_add _ _ _).symm
            _ = Real.sqrt (p : ℝ) ^ k := by rw [Nat.add_sub_cancel' hjk]
        calc (∑ j ∈ Finset.range (k + 1), ‖mc.phi ϖ ^ j * mc.phi ϖ.conj ^ (k - j)‖)
            ≤ ∑ _j ∈ Finset.range (k + 1), Real.sqrt (p : ℝ) ^ k := Finset.sum_le_sum hterm
          _ = ((k + 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ) ^ k := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hinert_bd : (∀ z : QuadRing β, z.norm ≠ p) →
          ‖mc.coeff (p ^ k)‖ ≤ ((k + 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ) ^ k := by
        intro hinert
        rw [mc.coeff_prime_pow_inert hp hinert k]
        split_ifs with hev
        · rw [norm_pow]
          have hpn : ((p : QuadRing β)).norm = p ^ 2 := by
            simpa using QuadRing.norm_intCast (hβ := mc.hβ) (p : ℤ)
          have hp_le : ‖mc.phi (p : QuadRing β)‖ ≤ (p : ℝ) := by
            have h1 := hphi_le (p : QuadRing β)
            rw [hpn, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg p)] at h1
            exact h1
          have hpow_le : ‖mc.phi (p : QuadRing β)‖ ^ (k / 2) ≤ (p : ℝ) ^ (k / 2) := by
            gcongr
          have hsq_eq : (p : ℝ) ^ (k / 2) = Real.sqrt (p : ℝ) ^ k := by
            obtain ⟨m, hm⟩ := hev
            have hk2 : k / 2 = m := by omega
            have h2m : k = 2 * m := by omega
            rw [hk2, h2m, pow_mul, Real.sq_sqrt (Nat.cast_nonneg p)]
          rw [hsq_eq] at hpow_le
          have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
          nlinarith [pow_nonneg (Real.sqrt_nonneg (p : ℝ)) k]
        · rw [norm_zero]; positivity
      rcases mc.hβ with hβ0 | hβ1
      · subst hβ0
        have hp2 : p ≠ 2 := fun h2 => hpM (h2 ▸ hram.1 rfl)
        have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by
          have := hp.eq_two_or_odd.resolve_left hp2; omega
        rcases hmod4 with hp4 | hp4
        · obtain ⟨ϖ, hϖn, _, hsplit⟩ := exists_primary0_of_prime hp hp4
          exact hsplit_bd ϖ hϖn hsplit
        · exact hinert_bd (inert0_of_prime hp4)
      · subst hβ1
        have hp3 : p ≠ 3 := fun h3 => hpM (h3 ▸ hram.2 rfl)
        have hmod3 : p % 3 = 1 ∨ p % 3 = 2 := by
          have : p % 3 ≠ 0 := fun h0 =>
            hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
          omega
        rcases hmod3 with hp3m | hp3m
        · obtain ⟨ϖ, hϖn, _, hsplit⟩ := exists_primary1_of_prime hp hp3m
          exact hsplit_bd ϖ hϖn hsplit
        · exact hinert_bd (inert1_of_prime hp3m)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases eq_or_ne n 1 with rfl | hn1
    · rw [mc.coeff_one]; norm_num
    · set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      have : Fact p.Prime := ⟨hp⟩
      set k := padicValNat p n
      have hpn : p ∣ n := Nat.minFac_dvd n
      have hk1 : 1 ≤ k := one_le_padicValNat_of_dvd (by omega) hpn
      obtain ⟨m, hm⟩ := (pow_padicValNat_dvd : p ^ k ∣ n)
      have hm_pos : 1 ≤ m := by
        by_contra h0; have hm0 : m = 0 := by omega
        rw [hm0, mul_zero] at hm; omega
      have hpm : ¬ (p ∣ m) := by
        intro hd
        have h1 : p ^ (k + 1) ∣ n := by
          obtain ⟨q, hq⟩ := hd; rw [hm, hq]; exact ⟨q, by ring⟩
        have hle := (padicValNat_dvd_iff_le (by omega : n ≠ 0)).mp h1
        omega
      have hcop : Nat.Coprime (p ^ k) m := (hp.coprime_iff_not_dvd.mpr hpm).pow_left k
      have hm_lt : m < n := by
        have hp2 : 2 ≤ p ^ k := hp.two_le.trans (Nat.le_self_pow (by omega) p)
        nlinarith
      have hdiv_mul : (Nat.divisors (p ^ k * m)).card = (Nat.divisors (p ^ k)).card * (Nat.divisors m).card := by
        have hsig : ∀ t : ℕ, (Nat.divisors t).card = ArithmeticFunction.sigma 0 t := fun t => by
          rw [ArithmeticFunction.sigma_apply]
          have h1 : (∑ d ∈ t.divisors, d ^ 0) = ∑ _d ∈ t.divisors, (1 : ℕ) :=
            Finset.sum_congr rfl fun d _ => pow_zero d
          rw [h1, Finset.sum_const, smul_eq_mul, mul_one]
        rw [hsig, hsig, hsig]
        exact ArithmeticFunction.isMultiplicative_sigma.2 hcop
      rw [hm, mc.coeff_mul_coprime hcop, norm_mul, hdiv_mul, Nat.cast_mul, Nat.cast_mul,
        Real.sqrt_mul (Nat.cast_nonneg _)]
      calc ‖mc.coeff (p ^ k)‖ * ‖mc.coeff m‖
          ≤ (((Nat.divisors (p ^ k)).card : ℝ) * Real.sqrt ((p ^ k : ℕ) : ℝ)) *
            (((Nat.divisors m).card : ℝ) * Real.sqrt (m : ℝ)) :=
            mul_le_mul (hprime_pow p hp k hk1) (ih m hm_lt hm_pos) (norm_nonneg _)
              (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
        _ = ((Nat.divisors (p ^ k)).card : ℝ) * ((Nat.divisors m).card : ℝ) *
            (Real.sqrt ((p ^ k : ℕ) : ℝ) * Real.sqrt (m : ℝ)) := by ring

/-- Strengthened CM analytic continuation + divisor/linear coefficient bounds for `y² = x³ + A x` (`A ≠ 0`). -/
private lemma cm_completed_and_bounds_j1728 (A : ℤ) (hA : A ≠ 0) :
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), 0⟩
    (∃ F₀ : ℂ → ℂ, Differentiable ℂ F₀ ∧ ∀ s : ℂ, 3 ≤ s.re → F₀ s = Complex.Gamma s * E.LSeries s) ∧
    (∀ n : ℕ, 1 ≤ n → ‖(E.LFunction n : ℂ)‖ ≤ ((Nat.divisors n).card : ℝ) * Real.sqrt (n : ℝ)) ∧
    (∃ C_a : ℝ, 0 ≤ C_a ∧ ∀ n : ℕ, ‖(E.LFunction n : ℂ)‖ ≤ C_a * (n : ℝ)) := by
  intro E
  obtain ⟨_, _, F₀, _, _, hF₀_diff, hF₀_eq, _, _⟩ := cm_funcEq_j1728 A hA
  refine ⟨⟨F₀, hF₀_diff, hF₀_eq⟩, ?_⟩
  obtain ⟨d, A₀, hd_pos, hA_eq, hA0_ne, hA0_pf⟩ := exists_pow_free_int (k := 4) (by norm_num) A hA
  let mc : QuadRing.MultCharData 0 := multCharA A₀ hA0_ne
  have heq : ∀ n : ℕ, 1 ≤ n → mc.coeff n = (E.LFunction n : ℂ) := by
    refine multChar_coeff_eq_LFunction_all mc E fun p hp k hk => ?_
    have hL : E.LFunction (p ^ k) =
        ((E.baseChange ((vOfPrime hp).adicCompletion ℚ)).localPowerSeries
          ((vOfPrime hp).adicCompletionIntegers ℚ)).coeff k :=
      LFunction_prime_pow_eq_localPowerSeries E hp k
    rw [hL]
    set v := vOfPrime hp
    set K := v.adicCompletion ℚ
    set R := v.adicCompletionIntegers ℚ
    have hpv : primeOfV v = p := primeOfV_vOfPrime hp
    have hd_ne : algebraMap ℚ K (d : ℚ) ≠ 0 :=
      (map_ne_zero (algebraMap ℚ K)).mpr (Nat.cast_ne_zero.mpr hd_pos.ne')
    let C_iso : WeierstrassCurve.VariableChange K := ⟨Units.mk0 (algebraMap ℚ K (d : ℚ)) hd_ne, 0, 0, 0⟩
    have hiso : C_iso • (E.baseChange K) = (WeierstrassCurve.mk 0 0 0 (A₀ : ℚ) 0).baseChange K := by
      ext
      · simp [C_iso, E, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_a₁]
      · simp [C_iso, E, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_a₂]
      · simp [C_iso, E, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_a₃]
      · simp only [C_iso, E, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_a₄,
          WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
          WeierstrassCurve.map_a₄, map_zero, mul_zero, sub_zero, add_zero,
          zero_pow (by norm_num : 2 ≠ 0), Units.val_inv_eq_inv_val, Units.val_mk0]
        have hA_K : algebraMap ℚ K (A : ℚ) = algebraMap ℚ K (d : ℚ) ^ 4 * algebraMap ℚ K (A₀ : ℚ) := by
          rw [hA_eq]; push_cast; simp
        rw [hA_K, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 4 hd_ne), one_mul]
      · simp [C_iso, E, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_a₆]
    by_cases hbad : p ∣ 8 * A₀.natAbs
    · have hloc : (E.baseChange K).localPolynomial R = 1 :=
        curveA_additive_at_bad v A₀ hA0_ne hA0_pf (hpv ▸ hbad) _ C_iso hiso
      rw [mc.coeff_prime_pow_of_dvd hp hbad hk, WeierstrassCurve.localPowerSeries, hloc,
        invOfUnit_one_coeff hk, Int.cast_zero]
    · have : Fact p.Prime := ⟨hp⟩
      have hloc := curveA_good_localPolynomial v hpv A₀ hbad _ C_iso hiso
      have hp2 : p ≠ 2 := fun h2 => hbad (by rw [h2]; exact ⟨4 * A₀.natAbs, by ring⟩)
      have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by have := hp.eq_two_or_odd.resolve_left hp2; omega
      rcases hmod4 with hp4 | hp4
      · obtain ⟨ϖ, hϖn, hϖp, hsplit⟩ := exists_primary0_of_prime hp hp4
        rw [mc.coeff_prime_pow_split hp hϖn hsplit k]
        obtain ⟨hsum, hprod⟩ := multCharA_phi_split A₀ hA0_ne hp4 ϖ hϖn hϖp hbad
        dsimp only at hloc
        rw [WeierstrassCurve.localPowerSeries, hloc]
        symm
        exact invOfUnit_quad_eq_geom _ (p : ℤ) (mc.phi ϖ) (mc.phi ϖ.conj)
          (by simpa using hsum) (by simpa using hprod) k
      · have hinert := inert0_of_prime hp4
        rw [mc.coeff_prime_pow_inert hp hinert k, multCharA_phi_inert A₀ hA0_ne hp hp4 hbad]
        have hap0 : -(∑ x : ZMod p, chi2Int p (x ^ 3 + (A₀ : ZMod p) * x)) = 0 := by
          rw [ap_curveA_inert hp4 A₀, neg_zero]
        dsimp only at hloc
        rw [WeierstrassCurve.localPowerSeries, hloc, hap0]
        symm
        simpa using invOfUnit_quad_zero_coeff (p : ℤ) k
  have hdiv : ∀ n : ℕ, 1 ≤ n → ‖(E.LFunction n : ℂ)‖ ≤ ((Nat.divisors n).card : ℝ) * Real.sqrt (n : ℝ) := by
    intro n hn
    rw [← heq n hn]
    exact multCharData_coeff_divisor_sqrt_bound mc (multCharA_norm_one A₀ hA0_ne)
      ⟨fun _ => ⟨4 * A₀.natAbs, by dsimp [mc, multCharA]; ring⟩, fun h => by omega⟩ n hn
  obtain ⟨C_a, hCa_pos, hCa_bd⟩ := multCharData_coeff_linear_bound mc
  refine ⟨hdiv, C_a, hCa_pos.le, fun n => ?_⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [← heq n (Nat.one_le_iff_ne_zero.mpr hn0)]
    exact hCa_bd n

/-- Strengthened CM analytic continuation + divisor/linear coefficient bounds for `y² = x³ + B` (`B ≠ 0`). -/
private lemma cm_completed_and_bounds_j0 (B : ℤ) (hB : B ≠ 0) :
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, 0, (B : ℚ)⟩
    (∃ F₀ : ℂ → ℂ, Differentiable ℂ F₀ ∧ ∀ s : ℂ, 3 ≤ s.re → F₀ s = Complex.Gamma s * E.LSeries s) ∧
    (∀ n : ℕ, 1 ≤ n → ‖(E.LFunction n : ℂ)‖ ≤ ((Nat.divisors n).card : ℝ) * Real.sqrt (n : ℝ)) ∧
    (∃ C_a : ℝ, 0 ≤ C_a ∧ ∀ n : ℕ, ‖(E.LFunction n : ℂ)‖ ≤ C_a * (n : ℝ)) := by
  intro E
  obtain ⟨_, _, F₀, _, _, hF₀_diff, hF₀_eq, _, _⟩ := cm_funcEq_j0 B hB
  refine ⟨⟨F₀, hF₀_diff, hF₀_eq⟩, ?_⟩
  obtain ⟨d, B₁, hd_pos, hB_eq, hB1_ne, hB1_pf⟩ := exists_pow_free_int (k := 6) (by norm_num) B hB
  by_cases hgood2 : 16 ∣ B₁ ∧ (B₁ / 16) % 4 = 1
  · let B₀ : ℤ := B₁ / 16
    have hB1_16 : B₁ = 16 * B₀ := by obtain ⟨q, hq⟩ := hgood2.1; dsimp only [B₀]; rw [hq]; omega
    have hB0_ne : B₀ ≠ 0 := by intro h0; rw [h0, mul_zero] at hB1_16; exact hB1_ne hB1_16
    have hB0_mod4 : B₀ % 4 = 1 := hgood2.2
    let mc : QuadRing.MultCharData 1 := multCharB_good2 B₀ hB0_ne hB0_mod4
    have heq : ∀ n : ℕ, 1 ≤ n → mc.coeff n = (E.LFunction n : ℂ) := by
      refine multChar_coeff_eq_LFunction_all mc E fun p hp k hk => ?_
      have hL : E.LFunction (p ^ k) =
          ((E.baseChange ((vOfPrime hp).adicCompletion ℚ)).localPowerSeries
            ((vOfPrime hp).adicCompletionIntegers ℚ)).coeff k :=
        LFunction_prime_pow_eq_localPowerSeries E hp k
      rw [hL]
      set v := vOfPrime hp
      set K := v.adicCompletion ℚ
      set R := v.adicCompletionIntegers ℚ
      have hpv : primeOfV v = p := primeOfV_vOfPrime hp
      have hd_ne : algebraMap ℚ K (d : ℚ) ≠ 0 :=
        (map_ne_zero (algebraMap ℚ K)).mpr (Nat.cast_ne_zero.mpr hd_pos.ne')
      let C_iso : WeierstrassCurve.VariableChange K := ⟨Units.mk0 (algebraMap ℚ K (d : ℚ)) hd_ne, 0, 0, 0⟩
      have hiso : C_iso • (E.baseChange K) = (WeierstrassCurve.mk 0 0 0 0 (B₁ : ℚ)).baseChange K := by
        ext
        · simp [C_iso, E, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_a₁]
        · simp [C_iso, E, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_a₂]
        · simp [C_iso, E, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_a₃]
        · simp [C_iso, E, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_a₄]
        · simp only [C_iso, E, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_a₆,
            WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
            WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, mul_zero, add_zero,
            sub_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0),
            Units.val_inv_eq_inv_val, Units.val_mk0]
          have hB_K : algebraMap ℚ K (B : ℚ) = algebraMap ℚ K (d : ℚ) ^ 6 * algebraMap ℚ K (B₁ : ℚ) := by
            rw [hB_eq]; push_cast; simp
          rw [hB_K, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 6 hd_ne), one_mul]
      by_cases hbad : p ∣ 9 * B₀.natAbs
      · have hbad_v : primeOfV v = 3 ∨ (primeOfV v ≠ 2 ∧ primeOfV v ∣ B₁.natAbs) ∨
            (primeOfV v = 2 ∧ ¬ (16 ∣ B₁ ∧ (B₁ / 16) % 4 = 1)) := by
          rw [hpv]
          rcases hp.dvd_mul.mp hbad with h9 | hB0d
          · left; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
              (hp.dvd_of_dvd_pow (show p ∣ 3 ^ 2 from h9))
          · right; left
            refine ⟨fun h2 => ?_, by rw [hB1_16, Int.natAbs_mul]; exact dvd_mul_of_dvd_right hB0d _⟩
            rw [h2] at hB0d; have hodd : B₀.natAbs % 2 = 1 := by omega
            obtain ⟨q, hq⟩ := hB0d; omega
        have hloc := curveB_additive_at_bad v B₁ hB1_ne hB1_pf hbad_v _ C_iso hiso
        rw [mc.coeff_prime_pow_of_dvd hp hbad hk, WeierstrassCurve.localPowerSeries, hloc,
          invOfUnit_one_coeff hk, Int.cast_zero]
      · have hp3 : p ≠ 3 := fun h3 => hbad (by rw [h3]; exact ⟨3 * B₀.natAbs, by ring⟩)
        have hpB0 : ¬ (p ∣ B₀.natAbs) := fun h => hbad (dvd_mul_of_dvd_right h 9)
        by_cases hp2 : p = 2
        · have hp3_mod : p % 3 = 2 := by omega
          have hinert := inert1_of_prime hp3_mod
          rw [mc.coeff_prime_pow_inert hp hinert k,
            multCharB_good2_phi_inert B₀ hB0_ne hB0_mod4 hp hp3_mod hbad]
          have hiso16 : C_iso • (E.baseChange K) =
              (WeierstrassCurve.mk 0 0 0 0 ((16 * B₀ : ℤ) : ℚ)).baseChange K := by rw [hiso, hB1_16]
          have hloc := curveB_good_two_localPolynomial v (hpv.trans hp2) B₀ hB0_mod4 _ C_iso hiso16
          rw [WeierstrassCurve.localPowerSeries, hloc, hp2]
          symm
          simpa using invOfUnit_quad_zero_coeff (2 : ℤ) k
        · have hpB1 : ¬ (p ∣ B₁.natAbs) := by
            rw [hB1_16, Int.natAbs_mul]; intro hd
            rcases hp.dvd_mul.mp hd with h16 | h0
            · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
                (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 4 from h16)))
            · exact hpB0 h0
          have : Fact p.Prime := ⟨hp⟩
          have hloc := curveB_good_odd_localPolynomial v hpv B₁ hp2 hp3 hpB1 _ C_iso hiso
          have hmod3 : p % 3 = 1 ∨ p % 3 = 2 := by
            have : p % 3 ≠ 0 := fun h0 =>
              hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
            omega
          rcases hmod3 with hp3m | hp3m
          · obtain ⟨ϖ, hϖn, hϖp, hsplit⟩ := exists_primary1_of_prime hp hp3m
            rw [mc.coeff_prime_pow_split hp hϖn hsplit k]
            obtain ⟨hsum, hprod⟩ := multCharB_good2_phi_split B₀ hB0_ne hB0_mod4 hp3m ϖ hϖn hϖp hbad
            dsimp only at hloc
            rw [WeierstrassCurve.localPowerSeries, hloc, hB1_16]
            symm
            exact invOfUnit_quad_eq_geom _ (p : ℤ) (mc.phi ϖ) (mc.phi ϖ.conj)
              (by simpa using hsum) (by simpa using hprod) k
          · have hinert := inert1_of_prime hp3m
            rw [mc.coeff_prime_pow_inert hp hinert k,
              multCharB_good2_phi_inert B₀ hB0_ne hB0_mod4 hp hp3m hbad]
            have hap0 : -(∑ x : ZMod p, chi2Int p (x ^ 3 + (B₁ : ZMod p))) = 0 := by
              rw [ap_curveB_inert hp3m hp2 B₁, neg_zero]
            dsimp only at hloc
            rw [WeierstrassCurve.localPowerSeries, hloc, hap0]
            symm
            simpa using invOfUnit_quad_zero_coeff (p : ℤ) k
    have hdiv : ∀ n : ℕ, 1 ≤ n → ‖(E.LFunction n : ℂ)‖ ≤ ((Nat.divisors n).card : ℝ) * Real.sqrt (n : ℝ) := by
      intro n hn
      rw [← heq n hn]
      exact multCharData_coeff_divisor_sqrt_bound mc (multCharB_good2_norm_one B₀ hB0_ne hB0_mod4)
        ⟨fun h => by omega, fun _ => ⟨3 * B₀.natAbs, by dsimp [mc, multCharB_good2]; ring⟩⟩ n hn
    obtain ⟨C_a, hCa_pos, hCa_bd⟩ := multCharData_coeff_linear_bound mc
    refine ⟨hdiv, C_a, hCa_pos.le, fun n => ?_⟩
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [← heq n (Nat.one_le_iff_ne_zero.mpr hn0)]
      exact hCa_bd n
  · let mc : QuadRing.MultCharData 1 := multCharB_bad2 B₁ hB1_ne
    have heq : ∀ n : ℕ, 1 ≤ n → mc.coeff n = (E.LFunction n : ℂ) := by
      refine multChar_coeff_eq_LFunction_all mc E fun p hp k hk => ?_
      have hL : E.LFunction (p ^ k) =
          ((E.baseChange ((vOfPrime hp).adicCompletion ℚ)).localPowerSeries
            ((vOfPrime hp).adicCompletionIntegers ℚ)).coeff k :=
        LFunction_prime_pow_eq_localPowerSeries E hp k
      rw [hL]
      set v := vOfPrime hp
      set K := v.adicCompletion ℚ
      set R := v.adicCompletionIntegers ℚ
      have hpv : primeOfV v = p := primeOfV_vOfPrime hp
      have hd_ne : algebraMap ℚ K (d : ℚ) ≠ 0 :=
        (map_ne_zero (algebraMap ℚ K)).mpr (Nat.cast_ne_zero.mpr hd_pos.ne')
      let C_iso : WeierstrassCurve.VariableChange K := ⟨Units.mk0 (algebraMap ℚ K (d : ℚ)) hd_ne, 0, 0, 0⟩
      have hiso : C_iso • (E.baseChange K) = (WeierstrassCurve.mk 0 0 0 0 (B₁ : ℚ)).baseChange K := by
        ext
        · simp [C_iso, E, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_a₁]
        · simp [C_iso, E, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_a₂]
        · simp [C_iso, E, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_a₃]
        · simp [C_iso, E, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_a₄]
        · simp only [C_iso, E, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_a₆,
            WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
            WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, mul_zero, add_zero,
            sub_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0),
            Units.val_inv_eq_inv_val, Units.val_mk0]
          have hB_K : algebraMap ℚ K (B : ℚ) = algebraMap ℚ K (d : ℚ) ^ 6 * algebraMap ℚ K (B₁ : ℚ) := by
            rw [hB_eq]; push_cast; simp
          rw [hB_K, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 6 hd_ne), one_mul]
      by_cases hbad : p ∣ 36 * B₁.natAbs
      · have hbad_v : primeOfV v = 3 ∨ (primeOfV v ≠ 2 ∧ primeOfV v ∣ B₁.natAbs) ∨
            (primeOfV v = 2 ∧ ¬ (16 ∣ B₁ ∧ (B₁ / 16) % 4 = 1)) := by
          rw [hpv]
          by_cases hp2 : p = 2
          · right; right; exact ⟨hp2, hgood2⟩
          · rcases hp.dvd_mul.mp hbad with h36 | hB1d
            · left
              have h36' : p ∣ 2 ^ 2 * 3 ^ 2 := h36
              rcases hp.dvd_mul.mp h36' with h2 | h3
              · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)) hp2
              · exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3)
            · right; left; exact ⟨hp2, hB1d⟩
        have hloc := curveB_additive_at_bad v B₁ hB1_ne hB1_pf hbad_v _ C_iso hiso
        rw [mc.coeff_prime_pow_of_dvd hp hbad hk, WeierstrassCurve.localPowerSeries, hloc,
          invOfUnit_one_coeff hk, Int.cast_zero]
      · have hp2 : p ≠ 2 := fun h2 => hbad (by rw [h2]; exact ⟨18 * B₁.natAbs, by ring⟩)
        have hp3 : p ≠ 3 := fun h3 => hbad (by rw [h3]; exact ⟨12 * B₁.natAbs, by ring⟩)
        have hpB1 : ¬ (p ∣ B₁.natAbs) := fun h => hbad (dvd_mul_of_dvd_right h 36)
        have : Fact p.Prime := ⟨hp⟩
        have hloc := curveB_good_odd_localPolynomial v hpv B₁ hp2 hp3 hpB1 _ C_iso hiso
        have hmod3 : p % 3 = 1 ∨ p % 3 = 2 := by
          have : p % 3 ≠ 0 := fun h0 =>
            hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
          omega
        rcases hmod3 with hp3m | hp3m
        · obtain ⟨ϖ, hϖn, hϖp, hsplit⟩ := exists_primary1_of_prime hp hp3m
          rw [mc.coeff_prime_pow_split hp hϖn hsplit k]
          obtain ⟨hsum, hprod⟩ := multCharB_bad2_phi_split B₁ hB1_ne hp3m ϖ hϖn hϖp hbad
          dsimp only at hloc
          rw [WeierstrassCurve.localPowerSeries, hloc]
          symm
          exact invOfUnit_quad_eq_geom _ (p : ℤ) (mc.phi ϖ) (mc.phi ϖ.conj)
            (by simpa using hsum) (by simpa using hprod) k
        · have hinert := inert1_of_prime hp3m
          rw [mc.coeff_prime_pow_inert hp hinert k,
            multCharB_bad2_phi_inert B₁ hB1_ne hp hp3m hbad]
          have hap0 : -(∑ x : ZMod p, chi2Int p (x ^ 3 + (B₁ : ZMod p))) = 0 := by
            rw [ap_curveB_inert hp3m hp2 B₁, neg_zero]
          dsimp only at hloc
          rw [WeierstrassCurve.localPowerSeries, hloc, hap0]
          symm
          simpa using invOfUnit_quad_zero_coeff (p : ℤ) k
    have hdiv : ∀ n : ℕ, 1 ≤ n → ‖(E.LFunction n : ℂ)‖ ≤ ((Nat.divisors n).card : ℝ) * Real.sqrt (n : ℝ) := by
      intro n hn
      rw [← heq n hn]
      exact multCharData_coeff_divisor_sqrt_bound mc (multCharB_bad2_norm_one B₁ hB1_ne)
        ⟨fun h => by omega, fun _ => ⟨12 * B₁.natAbs, by dsimp [mc, multCharB_bad2]; ring⟩⟩ n hn
    obtain ⟨C_a, hCa_pos, hCa_bd⟩ := multCharData_coeff_linear_bound mc
    refine ⟨hdiv, C_a, hCa_pos.le, fun n => ?_⟩
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [← heq n (Nat.one_le_iff_ne_zero.mpr hn0)]
      exact hCa_bd n

/-- Short integral model with identical `LFunction` for any rational elliptic curve with `j ∈ {0, 1728}`. -/
private lemma exists_short_int_model_LFunction_of_j_zero_or_1728
    (E : WeierstrassCurve.Affine ℚ) [hE : E.IsElliptic] (hj : E.j = 0 ∨ E.j = 1728) :
    (∃ A : ℤ, A ≠ 0 ∧ E.LFunction = (WeierstrassCurve.mk 0 0 0 (A : ℚ) 0).LFunction) ∨
    (∃ B : ℤ, B ≠ 0 ∧ E.LFunction = (WeierstrassCurve.mk 0 0 0 0 (B : ℚ)).LFunction) := by
  let C₁ : VariableChange ℚ := ⟨1, -E.b₂ / 12, -E.a₁ / 2, -(E.a₃ / 2) + E.a₁ * E.b₂ / 24⟩
  set W₁ : WeierstrassCurve ℚ := C₁ • E
  have ha1 : W₁.a₁ = 0 := by simp [W₁, C₁, WeierstrassCurve.variableChange_a₁]; ring
  have ha2 : W₁.a₂ = 0 := by simp [W₁, C₁, WeierstrassCurve.variableChange_a₂, WeierstrassCurve.b₂]; ring
  have ha3 : W₁.a₃ = 0 := by simp [W₁, C₁, WeierstrassCurve.variableChange_a₃]; ring
  have hW₁_ell : W₁.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.variableChange_Δ]
    exact ((Units.isUnit _).pow 12).mul (E.isElliptic_iff.mp hE)
  have hW₁_Δ_ne : W₁.Δ ≠ 0 := isUnit_iff_ne_zero.mp (W₁.isElliptic_iff.mp hW₁_ell)
  have hW₁_j : W₁.j = 0 ∨ W₁.j = 1728 := by
    have hjeq : W₁.j = E.j := WeierstrassCurve.variableChange_j (W := E) (C := C₁)
    rwa [hjeq]
  set p := W₁.a₄
  set q := W₁.a₆
  have hc4_eq : W₁.c₄ = -48 * p := by
    simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, ha1, ha2, ha3, p]; ring
  have hΔ_eq : W₁.Δ = -16 * (4 * p ^ 3 + 27 * q ^ 2) := by
    simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, ha1, ha2, ha3, p, q]; ring
  have hj_eq : W₁.j * W₁.Δ = W₁.c₄ ^ 3 := by
    change (↑W₁.Δ'⁻¹ * W₁.c₄ ^ 3) * W₁.Δ = W₁.c₄ ^ 3
    rw [← W₁.coe_Δ', mul_comm, ← mul_assoc, Units.mul_inv, one_mul]
  have hL_eq : ∀ C : VariableChange ℚ, E.LFunction = (C • W₁).LFunction := fun C => by
    rw [LFunction_variableChange_eq C W₁, LFunction_variableChange_eq C₁ E]
  rcases hW₁_j with hj0 | hj1728
  · have hp0 : p = 0 := by
      rw [hj0, zero_mul, hc4_eq] at hj_eq
      have h2 : -48 * p = 0 := eq_zero_of_pow_eq_zero hj_eq.symm
      linarith
    have hq0 : q ≠ 0 := by
      intro h0; rw [hp0, h0] at hΔ_eq; norm_num at hΔ_eq; exact hW₁_Δ_ne hΔ_eq
    let d : ℕ := q.den
    have hd_pos : 0 < d := q.pos
    have hd_ne : ((d : ℚ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hd_pos.ne')
    let C₂ : VariableChange ℚ := ⟨Units.mk0 (d : ℚ)⁻¹ hd_ne, 0, 0, 0⟩
    let B : ℤ := q.num * (d : ℤ) ^ 5
    have hB_ne : B ≠ 0 := mul_ne_zero (Rat.num_ne_zero.mpr hq0) (pow_ne_zero 5 (Nat.cast_ne_zero.mpr hd_pos.ne'))
    have hmodel : C₂ • W₁ = WeierstrassCurve.mk 0 0 0 0 (B : ℚ) := by
      ext
      · simp [C₂, WeierstrassCurve.variableChange_a₁, ha1]
      · simp [C₂, WeierstrassCurve.variableChange_a₂, ha1, ha2]
      · simp [C₂, WeierstrassCurve.variableChange_a₃, ha1, ha3]
      · simp [C₂, WeierstrassCurve.variableChange_a₄, ha1, ha2, ha3, show W₁.a₄ = 0 from hp0]
      · simp only [C₂, WeierstrassCurve.variableChange_a₆, ha1, ha2, ha3, show W₁.a₄ = 0 from hp0,
          mul_zero, add_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0),
          zero_pow (by norm_num : 3 ≠ 0), Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv]
        have hq_rat : (W₁.a₆ : ℚ) = (q.num : ℚ) / (d : ℚ) := (Rat.num_div_den q).symm
        rw [hq_rat]
        have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
        dsimp only [B]; push_cast; field_simp [hdq]
    right
    refine ⟨B, hB_ne, ?_⟩
    rw [hL_eq C₂, hmodel]
  · have hq0 : q = 0 := by
      rw [hj1728, hc4_eq, hΔ_eq] at hj_eq
      exact eq_zero_of_pow_eq_zero (by linarith : q ^ 2 = 0)
    have hp0 : p ≠ 0 := by
      intro h0; rw [h0, hq0] at hΔ_eq; norm_num at hΔ_eq; exact hW₁_Δ_ne hΔ_eq
    let d : ℕ := p.den
    have hd_pos : 0 < d := p.pos
    have hd_ne : ((d : ℚ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hd_pos.ne')
    let C₂ : VariableChange ℚ := ⟨Units.mk0 (d : ℚ)⁻¹ hd_ne, 0, 0, 0⟩
    let A : ℤ := p.num * (d : ℤ) ^ 3
    have hA_ne : A ≠ 0 := mul_ne_zero (Rat.num_ne_zero.mpr hp0) (pow_ne_zero 3 (Nat.cast_ne_zero.mpr hd_pos.ne'))
    have hmodel : C₂ • W₁ = WeierstrassCurve.mk 0 0 0 (A : ℚ) 0 := by
      ext
      · simp [C₂, WeierstrassCurve.variableChange_a₁, ha1]
      · simp [C₂, WeierstrassCurve.variableChange_a₂, ha1, ha2]
      · simp [C₂, WeierstrassCurve.variableChange_a₃, ha1, ha3]
      · simp only [C₂, WeierstrassCurve.variableChange_a₄, ha1, ha2, ha3,
          mul_zero, add_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0),
          Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv]
        have hp_rat : (W₁.a₄ : ℚ) = (p.num : ℚ) / (d : ℚ) := (Rat.num_div_den p).symm
        rw [hp_rat]
        have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
        dsimp only [A]; push_cast; field_simp [hdq]
      · simp [C₂, WeierstrassCurve.variableChange_a₆, ha1, ha2, ha3, show W₁.a₆ = 0 from hq0]
    left
    refine ⟨A, hA_ne, ?_⟩
    rw [hL_eq C₂, hmodel]

private theorem main_c4 :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R3_H1_R1.H1 := by
  intro E hE hj
  rcases exists_short_int_model_LFunction_of_j_zero_or_1728 E hj with ⟨A, hA, hLF⟩ | ⟨B, hB, hLF⟩
  · obtain ⟨⟨F₀, hF₀_diff, hF₀_eq⟩, hdiv, C_a, hCa_nn, hlin⟩ := cm_completed_and_bounds_j1728 A hA
    have hLSer : E.LSeries = (WeierstrassCurve.mk 0 0 0 (A : ℚ) 0).LSeries := by
      unfold WeierstrassCurve.LSeries; rw [hLF]
    have hF₀_eq' : ∀ s : ℂ, 3 ≤ s.re → F₀ s = Complex.Gamma s * E.LSeries s := fun s hs => by
      rw [hLSer]; exact hF₀_eq s hs
    have hdiv' : ∀ n : ℕ, 1 ≤ n → ‖(E.LFunction n : ℂ)‖ ≤ ((Nat.divisors n).card : ℝ) * Real.sqrt (n : ℝ) :=
      fun n hn => by rw [hLF]; exact hdiv n hn
    have hlin' : ∀ n : ℕ, ‖(E.LFunction n : ℂ)‖ ≤ C_a * (n : ℝ) := fun n => by
      rw [hLF]; exact hlin n
    exact hasAnalyticContinuation_and_taylor_of_completed E F₀ hF₀_diff hF₀_eq' hdiv' C_a hCa_nn hlin'
  · obtain ⟨⟨F₀, hF₀_diff, hF₀_eq⟩, hdiv, C_a, hCa_nn, hlin⟩ := cm_completed_and_bounds_j0 B hB
    have hLSer : E.LSeries = (WeierstrassCurve.mk 0 0 0 0 (B : ℚ)).LSeries := by
      unfold WeierstrassCurve.LSeries; rw [hLF]
    have hF₀_eq' : ∀ s : ℂ, 3 ≤ s.re → F₀ s = Complex.Gamma s * E.LSeries s := fun s hs => by
      rw [hLSer]; exact hF₀_eq s hs
    have hdiv' : ∀ n : ℕ, 1 ≤ n → ‖(E.LFunction n : ℂ)‖ ≤ ((Nat.divisors n).card : ℝ) * Real.sqrt (n : ℝ) :=
      fun n hn => by rw [hLF]; exact hdiv n hn
    have hlin' : ∀ n : ℕ, ‖(E.LFunction n : ℂ)‖ ≤ C_a * (n : ℝ) := fun n => by
      rw [hLF]; exact hlin n
    exact hasAnalyticContinuation_and_taylor_of_completed E F₀ hF₀_diff hF₀_eq' hdiv' C_a hCa_nn hlin'

end TaylorContinuation
end RatBsdCmTaylorSub2

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R3_H1_R1.H1 :=
  RatBsdCmTaylorSub2.main_c4
