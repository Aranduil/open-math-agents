import OMAStatements.S_mo_181388
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

open OMA.S_mo_181388
open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_181388.main := by
  constructor
  · intro Q ρ₀ ρ hanti h₀ h₀ρ hρ₁
    have hρ : 0 < ρ := h₀.trans_le h₀ρ
    have hp : 0 < ρ ^ 2 := by positivity
    have hm : ρ ∈ Ioc (0 : ℝ) 1 := ⟨hρ, hρ₁⟩
    have hl : Q 1 - 1 ≤ ρ ^ 2 * (Q ρ - 1) := by
      simpa using hanti hm ⟨zero_lt_one, le_rfl⟩ hρ₁
    have hu : ρ ^ 2 * (Q ρ - 1) ≤ ρ₀ ^ 2 * (Q ρ₀ - 1) :=
      hanti ⟨h₀, h₀ρ.trans hρ₁⟩ hm h₀ρ
    constructor
    · have h : (Q 1 - 1) / ρ ^ 2 ≤ Q ρ - 1 :=
        (div_le_iff₀ hp).2 (by simpa only [mul_comm (Q ρ - 1)] using hl)
      linarith
    · rw [div_mul_eq_mul_div]
      have h : Q ρ - 1 ≤ (ρ₀ ^ 2 * (Q ρ₀ - 1)) / ρ ^ 2 :=
        (le_div_iff₀ hp).2 (by simpa only [mul_comm (Q ρ - 1)] using hu)
      linarith
  · intro α ρ x hα hα₂ hρ hρ₁
    let s := Real.sqrt (1 - ρ ^ 2)
    let a := ρ * x
    let d := 1 - 2 * α * (1 - ρ ^ 2)
    let b := -2 * α * a * s / d
    let c := α * a ^ 2 / d
    have hs : s ^ 2 = 1 - ρ ^ 2 :=
      Real.sq_sqrt (by nlinarith [mul_nonneg hρ.le (sub_nonneg.mpr hρ₁)])
    have hd' : d = 1 - 2 * α * s ^ 2 := by rw [hs]
    have hd : 0 < d := by
      dsimp [d]
      have h := mul_nonneg hα.le (sq_nonneg ρ)
      nlinarith
    have hpi : 0 < 2 * Real.pi := by positivity
    constructor
    · have hpoint (y : ℝ) :
          Real.exp (α * (a + s * y) ^ 2) * Real.exp (-(y ^ 2) / 2) =
            Real.exp c * Real.exp (-(d / 2) * (y + b) ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        dsimp only [b, c]
        field_simp [hd.ne'] <;> rw [hd'] <;> ring
      have hscale : Real.pi / (d / 2) = 2 * Real.pi / d := by ring
      have hexp : c = α * ρ ^ 2 * x ^ 2 / d := by dsimp [c, a]; ring
      change (1 / Real.sqrt (2 * Real.pi)) *
          (∫ y : ℝ, Real.exp (α * (a + s * y) ^ 2) * Real.exp (-(y ^ 2) / 2)) =
        (1 / Real.sqrt d) * Real.exp (α * ρ ^ 2 * x ^ 2 / d)
      simp_rw [hpoint]
      rw [integral_const_mul,
        integral_add_right_eq_self (μ := volume) (fun y : ℝ => Real.exp (-(d / 2) * y ^ 2)) b,
        integral_gaussian, hscale, Real.sqrt_div hpi.le, ← hexp]
      have hs₁ : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 hpi
      have hs₂ : 0 < Real.sqrt d := Real.sqrt_pos.2 hd
      field_simp [hs₁.ne', hs₂.ne'] <;> ring
    · intro q
      change q * (α * ρ ^ 2 / d) < 1 / 2 ↔ _
      have hnum : 0 < α * ρ ^ 2 := by positivity
      have hcoef : 0 < α * ρ ^ 2 / d := div_pos hnum hd
      rw [← lt_div_iff₀ hcoef]
      have hcut : (1 / 2 : ℝ) / (α * ρ ^ 2 / d) = 1 + (1 - 2 * α) / (2 * α * ρ ^ 2) := by
        have hρne := hρ.ne'
        have hαne := hα.ne'
        field_simp [hd.ne', hnum.ne', hρne, hαne] <;> dsimp [d] <;> ring
      rw [hcut]
