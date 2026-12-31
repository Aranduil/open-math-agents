import OMAStatements.S_mo_412640

theorem OMA.solution : type_of% @OMA.S_mo_412640.main := by
  intro x L hL
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) L,
      HasDerivAt (fun t : ℝ => -Real.cos (x + t)) (Real.sin (x + y)) y := by
    intro y _
    have h1 : HasDerivAt (fun t : ℝ => x + t) (0 + 1) y :=
      (hasDerivAt_const y x).add (hasDerivAt_id y)
    have h2 : HasDerivAt (fun t : ℝ => -Real.cos (x + t)) (-(-Real.sin (x + y) * (0 + 1))) y :=
      ((Real.hasDerivAt_cos (x + y)).comp y h1).neg
    convert h2 using 1
    ring
  have hint : IntervalIntegrable (fun t : ℝ => Real.sin (x + t)) MeasureTheory.volume 0 L :=
    (Real.continuous_sin.comp (continuous_const.add continuous_id)).intervalIntegrable 0 L
  have heq : (∫ y : ℝ in (0 : ℝ)..L, Real.sin (x + y)) =
      (-Real.cos (x + L)) - (-Real.cos (x + 0)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [heq]
  have hbound : |(-Real.cos (x + L)) - (-Real.cos (x + 0))| ≤ 2 := by
    calc |(-Real.cos (x + L)) - (-Real.cos (x + 0))|
        = |Real.cos (x + 0) - Real.cos (x + L)| := by ring_nf
      _ ≤ |Real.cos (x + 0)| + |Real.cos (x + L)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
      _ = 2 := by norm_num
  rw [abs_div, abs_of_pos hL]
  exact div_le_div_of_nonneg_right hbound (le_of_lt hL)
