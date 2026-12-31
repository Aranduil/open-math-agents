import OMAReductions.R_RiemannZetaValues_irrational_eleven_R3
import Mathlib

theorem OMA.solution : OMA.R_RiemannZetaValues_irrational_eleven_R3.H1 := by
  intro k hk
  rw [zeta_nat_eq_tsum_of_gt_one hk, Complex.ofReal_tsum]
  simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_natCast]
