import OMAReductions.R_OeisA2326_conjecture2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Vacuous proof of `H1` in the `p = 600` refinement: the hypotheses `p ≤ 600`
and `1000000 ≤ p` are mutually contradictory.
-/

theorem OMA.solution : OMA.R_OeisA2326_conjecture2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p _ _ hp1 _ hp2
  omega
