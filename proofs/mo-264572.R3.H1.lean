import OMAReductions.R_mo_264572_R3

-- Credit: @GusEllerm

open Real

private lemma arctan_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : arctan x ≤ x := by
  let f : ℝ → ℝ := fun t => t - arctan t
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt f (1 - 1 / (1 + t ^ 2)) t := fun t _ =>
    (hasDerivAt_id t).fun_sub (hasDerivAt_arctan t)
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hderiv t (interior_subset ht)).deriv]
      have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
      have h1 : 1 / (1 + t ^ 2) ≤ (1 : ℝ) := by
        rw [div_le_one hpos]
        nlinarith [sq_nonneg t]
      linarith
  have hle : f 0 ≤ f x := hmono (le_rfl : (0 : ℝ) ≤ 0) hx hx
  simp only [f, arctan_zero, sub_zero] at hle
  linarith

private lemma div_one_add_sq_le_arctan {x : ℝ} (hx : 0 ≤ x) : x / (1 + x ^ 2) ≤ arctan x := by
  let g : ℝ → ℝ := fun t => arctan t - t / (1 + t ^ 2)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt g (1 / (1 + t ^ 2) - (1 * (1 + t ^ 2) - t * (2 * t)) / (1 + t ^ 2) ^ 2) t := by
    intro t _
    have hden : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
    have hpow : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have h1 : HasDerivAt (fun u : ℝ => 1 + u ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_add hpow
    exact (hasDerivAt_arctan t).fun_sub ((hasDerivAt_id t).fun_div h1 hden)
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hderiv t (interior_subset ht)).deriv]
      have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
      have heq : 1 / (1 + t ^ 2) - (1 * (1 + t ^ 2) - t * (2 * t)) / (1 + t ^ 2) ^ 2 =
          (2 * t ^ 2) / (1 + t ^ 2) ^ 2 := by
        field_simp [hpos.ne']
        ring
      rw [heq]
      positivity
  have hle : g 0 ≤ g x := hmono (le_rfl : (0 : ℝ) ≤ 0) hx hx
  simp only [g, arctan_zero, zero_div, sub_zero] at hle
  linarith

theorem OMA.solution : OMA.R_mo_264572_R3.H1 := by
  intro x hx
  have hat_pos : 0 < arctan x := arctan_pos.mpr hx
  have hpi : 0 < π := pi_pos
  have h1 : arctan x ≤ x := arctan_le_self_of_nonneg hx.le
  have h2 : x / (1 + x ^ 2) ≤ arctan x := div_one_add_sq_le_arctan hx.le
  constructor
  · exact div_le_div_of_nonneg_left hpi.le hat_pos h1
  · have hden : 0 < 1 + x ^ 2 := by positivity
    have hmul : x ≤ arctan x * (1 + x ^ 2) := (div_le_iff₀ hden).mp h2
    have hstep : π * x ≤ (π * (1 + x ^ 2)) * arctan x := by nlinarith
    have hrhs : π / x + π * x = (π * (1 + x ^ 2)) / x := by
      field_simp [hx.ne']
    rw [hrhs, div_le_div_iff₀ hat_pos hx]
    linarith
