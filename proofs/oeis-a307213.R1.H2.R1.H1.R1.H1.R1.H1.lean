import OMAReductions.R_oeis_a307213_R1_H2_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a307213_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro a b ha _ _ _ _ hgap
  have hb : b ≤ 151 := by
    by_contra h
    exact hgap 151 (by omega) (by omega) (by norm_num)
  omega
