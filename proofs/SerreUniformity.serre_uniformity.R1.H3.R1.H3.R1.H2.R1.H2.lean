import OMAReductions.R_SerreUniformity_serre_uniformity_R1_H3_R1_H3_R1_H2_R1

-- Credit: @charlesbreeze
-- Credit: @adavidzh (parent reduction)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/405770

theorem OMA.solution : OMA.R_SerreUniformity_serre_uniformity_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro E _ hE
  exact (hE ⟨E⟩).elim
