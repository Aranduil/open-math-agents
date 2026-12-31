import OMAReductions.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R1_H2_R2_H1_R1

-- Credit: @charlesbreeze
-- Credit: @TheBeems (parent reduction)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/406895

theorem OMA.solution : OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R1_H2_R2_H1_R1.H1 := by
  have hOrbit : Mandelbrot.multibrotSet 2 =
      {c : ℂ | ∀ j : ℕ, ‖(fun z : ℂ => z ^ 2 + c)^[j] 0‖ ≤ 2} :=
    Mandelbrot.mandelbrotSet_eq
  refine ⟨?_, fun c => by rw [hOrbit]; rfl⟩
  have hInter : Mandelbrot.multibrotSet 2 =
      ⋂ j : ℕ, {c : ℂ | ‖(fun z : ℂ => z ^ 2 + c)^[j] 0‖ ≤ 2} := by
    rw [hOrbit]
    ext c
    simp
  have hCont (j : ℕ) : Continuous (fun c : ℂ => (fun z : ℂ => z ^ 2 + c)^[j] 0) := by
    induction j with
    | zero => exact continuous_const
    | succ j ih =>
      simp_rw [Function.iterate_succ_apply']
      exact (ih.pow 2).add continuous_id
  rw [hInter]
  exact isClosed_iInter fun j => isClosed_le (hCont j).norm continuous_const
