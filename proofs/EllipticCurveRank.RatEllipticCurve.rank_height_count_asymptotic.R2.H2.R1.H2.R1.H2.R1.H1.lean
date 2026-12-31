import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_rank_height_count_asymptotic_R2_H2_R1_H2_R1_H2_R1

-- Step EllipticCurveRank.RatEllipticCurve.rank_height_count_asymptotic.R2.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction reductions/EllipticCurveRank.RatEllipticCurve.rank_height_count_asymptotic.R2.H2.R1.H2.R1.H2.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve_rank_height_count_asymptotic_R2_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_EllipticCurveRank_RatEllipticCurve_rank_height_count_asymptotic_R2_H2_R1_H2_R1_H2_R1.H1
  intro z0 hh0 hh1 hh2 hh3 hh4
  exfalso
  exact hh1 hh0
