import OMAReductions.R_Kakeya_kakeya_set_conjecture_R2_H2_R2
/-! Apache-2.0; adapted from OpenAI openai/math (25d68c071b4859f800ddbe07a3d51f37830104d2). -/
-- Credit: @s618392
-- This hypothesis is OAI.LS_SM.m1, i.e. measurability of timeDensity,
-- which the reduction file already proves as measurable_timeDensity.
theorem OMA.solution : OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R2.H1 :=
  OAI.Analysis.Fourier.BochnerRiesz.measurable_timeDensity
