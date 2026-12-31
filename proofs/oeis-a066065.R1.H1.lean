import OMAReductions.R_oeis_a066065_R1

open OMA.S_oeis_a066065 in
theorem OMA.solution : OMA.R_oeis_a066065_R1.H1 := by
  intro p hp h1 h2
  interval_cases p <;> first | (norm_num at hp; done) | (refine ⟨3, ?_⟩; norm_num [concat]; done) |
    (refine ⟨7, ?_⟩; norm_num [concat])
