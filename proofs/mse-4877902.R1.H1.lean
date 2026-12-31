import OMAReductions.R_mse_4877902_R1

open OMA.S_mse_4877902

theorem OMA.solution : OMA.R_mse_4877902_R1.H1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, fun m hm1 hm2 => by omega⟩
  · refine ⟨by norm_num, fun m hm1 hm2 => ?_⟩
    interval_cases m <;> decide
  · refine ⟨by norm_num, fun m hm1 hm2 => ?_⟩
    interval_cases m <;> decide
  · refine ⟨by norm_num, fun m hm1 hm2 => ?_⟩
    interval_cases m <;> decide
