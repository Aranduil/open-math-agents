import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_R3_H2_R1

-- Step RiemannZetaMoments.moment_isEquiv.R3.H2.R1.H1: hypothesis H1 of reduction RiemannZetaMoments.moment_isEquiv.R3.H2.R1
-- Credit: @s618392
-- H1 := ∀ (k : ℕ), k % 2 = 0 → k % 2 ≠ 0 → ∃ c > (0 : ℝ), moment k ~[atTop] fun T ↦ c * T.log ^ (k ^ 2)

set_option maxHeartbeats 400000 in
theorem OMA.solution : OMA.R_RiemannZetaMoments_moment_isEquiv_R3_H2_R1.H1 := by
  unfold OMA.R_RiemannZetaMoments_moment_isEquiv_R3_H2_R1.H1
  first
  | decide
  | (intros; omega)
  | (intros; simp only [Nat.odd_iff, Nat.even_iff] at *; omega)
  | (intros; norm_num at *; done)
  | (intros; norm_num at * <;> omega)
  | (intros; simp_all; done)
  | (intros; simp_all <;> omega)
  | (intros; contradiction)
  | (intros; exfalso; omega)
  | (intros; norm_num [Nat.odd_iff, Nat.even_iff] at *; omega)
  | (intros; simp_all [Nat.odd_iff, Nat.even_iff] <;> omega)
  | (intros; linarith)
  | (intros; nlinarith)
  | (intros; positivity)
  | (intros; tauto)
  | (intros; subst_vars; decide)
  | trivial
  | (intros; rfl)
  | (intros; aesop; done)
