import OMAReductions.R_oeis_a336744_R2_H2_R1

-- Credit: @pankajarm. A conic parametrizes pairs of digit vectors with the required two transitions.
-- Credit: @sashaMSU for the uniform digit bounds.
theorem OMA.solution : OMA.R_oeis_a336744_R2_H2_R1.H1 := by
  intro r t h ht he
  have hu : 2*r+t ≤ h+1 := by
    by_contra! h0
    have H : h+2 ≤ 2*r+t := h0
    zify at H ht he
    nlinarith [sq_nonneg (2*(r:ℤ)-2*t-1)]
  have hy : r+2*t ≤ h := by
    by_contra! h0
    have H : h+1 ≤ r+2*t := h0
    zify at H ht he
    nlinarith [sq_nonneg ((r:ℤ)-t), sq_nonneg ((r:ℤ)-1)]
  have hzero : r = 0 → 2*t+2 ≤ h := by
    rintro rfl
    nlinarith
  refine ⟨h+1-(2*r+t)+2*t, h-(r+2*t), h+1-(2*r+t), h-(r+2*t)+4*t,
    by omega, by omega, by omega, by omega, by omega, ?_, ?_⟩
  all_goals
    zify [hu, hy] at he ⊢
    linear_combination -he
