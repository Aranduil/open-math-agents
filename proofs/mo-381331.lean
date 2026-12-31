import OMAStatements.S_mo_381331
import Mathlib

open Real OMA.S_mo_381331 in
theorem OMA.solution : type_of% @OMA.S_mo_381331.main := by
  -- a root of sin r + r cos r on (π/2, π)
  have hcont : ContinuousOn (fun r : ℝ => sin r + r * cos r) (Set.Icc (π / 2) π) := by
    fun_prop
  obtain ⟨r, ⟨hr1, hr2⟩, hroot⟩ :=
    intermediate_value_Ioo' (by linarith [pi_pos]) hcont (show (0 : ℝ) ∈ _ by simp [Set.mem_Ioo, pi_pos])
  dsimp at hroot
  have hr : 0 < r := by linarith [pi_pos]
  let ω := sin r / (r + sin r * cos r)
  have hw : 0 < ω := div_pos (sin_pos_of_pos_of_lt_pi hr hr2) (by
    nlinarith [sq_nonneg (sin r + cos r), sin_sq_add_cos_sq r, pi_gt_three])
  refine ⟨fun t => (r*cos (ω*t),r*sin (ω*t),0),2*π/ω,by positivity,?_,?_,?_⟩
  · intro t
    have h := (hasDerivAt_id t).const_mul ω
    refine ((h.cos.const_mul r).prodMk ((h.sin.const_mul r).prodMk
      (hasDerivAt_const t (0:ℝ)))).congr_deriv ?_
    have he : (r*cos (ω*t))^2 + (r*sin (ω*t))^2 = r^2 := by
      nlinarith [sin_sq_add_cos_sq (ω*t)]
    simp only [R,id,he,sqrt_sq hr.le,hr.ne',if_false,hroot,zero_div]
    unfold ω
    ext <;> simp <;> ring
  · intro t
    have : ω * (t + 2 * π / ω) = ω * t + 2 * π := by field_simp
    simp only [this, cos_add_two_pi, sin_add_two_pi]
  · refine ⟨π / ω, ?_⟩
    have : ω * (π / ω) = π := by field_simp
    simp only [this, cos_pi, mul_zero, cos_zero, ne_eq, Prod.mk.injEq, not_and]
    intro h
    linarith
