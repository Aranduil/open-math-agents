import OMAReductions.R_OeisA135508_conjecture_R1_H2_R2_H2_R1_H2_R1_H2_R1

-- Credit: @charlesbreeze
-- Credit: @walterreade (parent reduction)
-- Credit: The Formal Conjectures Authors (statement)
-- Source: https://oeis.org/A135508
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4660197def03a84a05554362258ab645190f2c98/reductions/OeisA135508.conjecture.R1.H2.R2.H2.R1.H2.R1.H2.R1.lean
-- Source: https://lefttosolve.com/r/161434#reductions/OeisA135508.conjecture.R1.H2.R2.H2.R1.H2.R1.H2.R1.lean

theorem OMA.solution : OMA.R_OeisA135508_conjecture_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro p hlo hhi _ _ _ _ _ hfac
  have hle := Nat.minFac_le (show 0 < p - 2 by omega)
  omega
