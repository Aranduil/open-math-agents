import OMAStatements.S_mo_135078

theorem OMA.solution : type_of% @OMA.S_mo_135078.main := by
  refine ⟨?_, ?_⟩
  · intro a ha T
    have hderiv : ∀ t : ℝ, HasDerivAt (fun x : ℝ => Complex.exp (a * (x : ℂ)) / a)
        (Complex.exp (a * (t : ℂ))) t := by
      intro t
      have h1 : HasDerivAt (fun z : ℂ => Complex.exp (a * z) / a) (Complex.exp (a * (t : ℂ))) (t : ℂ) := by
        have hmul : HasDerivAt (fun z : ℂ => a * z) a (t : ℂ) := by
          simpa using (hasDerivAt_id (t : ℂ)).const_mul a
        have hexp : HasDerivAt (fun z : ℂ => Complex.exp (a * z)) (Complex.exp (a * (t : ℂ)) * a) (t : ℂ) :=
          hmul.cexp
        simpa [mul_div_cancel_right₀ _ ha] using hexp.div_const a
      exact h1.comp_ofReal
    have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (a * (t : ℂ))) MeasureTheory.volume 0 T := by
      exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 T
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) hint]
    simp [sub_div]
  · intro T
    simp
