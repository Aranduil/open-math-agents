import OMAReductions.R_Kakeya_kakeya_3d_R2_H2_R2

-- Step Kakeya.kakeya_3d.R2.H2.R2.H1: hypothesis H1 of reduction Kakeya.kakeya_3d.R2.H2.R2
-- Credit: @op200
-- H1 := OAI.LS_SM.m1  (i.e. Measurable timeDensity)

/-- `timeDensity t = ENNReal.ofReal ((1 + |t|) ^ (-2))` is measurable. -/
theorem OMA.solution : OMA.R_Kakeya_kakeya_3d_R2_H2_R2.H1 := by
  change Measurable OAI.Analysis.Fourier.BochnerRiesz.timeDensity
  unfold OAI.Analysis.Fourier.BochnerRiesz.timeDensity
  fun_prop
