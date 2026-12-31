import OMAReductions.R_oeis_a307213_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex

/-!
The prime immediately above the cutoff gives an upper bound for b
independently of where a lies in the interval. In fact b - a ≤ 600.
-/

theorem OMA.solution : OMA.R_oeis_a307213_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro a b lo hi _ _ _ _ gap
  have hb : b ≤ 1201 := by
    by_contra! h
    exact gap 1201 (by omega) h (by norm_num)
  omega
