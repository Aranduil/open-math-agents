import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R1_H1_R1

-- Credit: @Aranduil
-- Taking v = u^2 and t = u^5 satisfies the forbidden quintic equation.

theorem OMA.disproof : ¬ (OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R1_H1_R1.H2) := by
  intro h
  exact h.2 ⟨2, 4, 32, by decide, by decide, by decide, by norm_num⟩
#print axioms OMA.disproof
