import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1
-- Credit: @bensilone
-- Unitary divisor sum = product formula, via the lemmas of reduction Erdos1052.erdos_1052.R1.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 :=
  fun _ => ⟨fun h => ⟨h.2, (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod h.2.ne').symm.trans (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect h).2⟩,
  fun ⟨p, e⟩ => ⟨by have := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_sum_proper_add p.ne'; rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod p.ne', e] at this; omega, p⟩⟩
