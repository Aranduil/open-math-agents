import OMAReductions.R_OeisA215926_conjecture_1_R1_H2_R1_H2_R2_H1_R1_H2_R1

/-!
Proof of `H2` for `OeisA215926.conjecture_1.R1.H2.R1.H2.R2.H1.R1.H2.R1`:
the hypotheses `600 < a` and `a ≤ 10` are contradictory.
-/

theorem OMA.solution :
    OMA.R_OeisA215926_conjecture_1_R1_H2_R1_H2_R2_H1_R1_H2_R1.H2 := by
  intro _ _ hlo _ hle _ _ _
  omega
