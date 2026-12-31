import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H2_R3
import Mathlib

-- Step ERH.extended_riemann_hypothesis.R2.H2.R3.H2: hypothesis H2 of reduction ERH.extended_riemann_hypothesis.R2.H2.R3
-- Credit: @joseantoniovegaruiz2
-- H2 := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
--     ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 →
--       (χ⁻¹).LFunction (1 - s) = 0

theorem OMA.solution : OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R3.H2 := by
  intro q _ χ hχ s hpos hlt hz
  have hs_ne_zero : s ≠ 0 := by
    intro h
    rw [h] at hpos
    simp at hpos
  have hs_ne_one : s ≠ 1 := by
    intro h
    rw [h] at hlt
    simp at hlt
  have hgamma : χ.gammaFactor s ≠ 0 := by
    rcases χ.even_or_odd with he | ho
    · rw [he.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos hpos
    · rw [ho.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos (by
        simp only [Complex.add_re, Complex.one_re]
        linarith)
  have hcomp : DirichletCharacter.completedLFunction χ s = 0 := by
    have h := hz
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inl hs_ne_zero)] at h
    have hmul := congrArg (fun z : ℂ => z * χ.gammaFactor s) h
    simpa [div_mul_cancel₀ _ hgamma] using hmul
  have h1s_ne_zero : 1 - s ≠ 0 := by
    intro h
    apply hs_ne_one
    linear_combination -h
  have hcomp_inv : DirichletCharacter.completedLFunction (χ⁻¹) (1 - s) = 0 := by
    have hi : (χ⁻¹).IsPrimitive := χ.conductor_inv.trans hχ
    have hFE := hi.completedLFunction_one_sub s
    rw [hFE, inv_inv, hcomp, mul_zero]
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor (χ⁻¹) (1 - s)
    (Or.inl h1s_ne_zero), hcomp_inv, zero_div]
