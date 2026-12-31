import OMAReductions.R_oeis_a307213_R1_H2_R1_H1_R1_H1_R1

-- Step oeis-a307213.R1.H2.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a307213.R1.H2.R1.H1.R1.H1.R1
-- Credit: @charlesbreeze
-- Credit: Gemini Neon (Lean proof), GPT-6 (review and verification)
-- Credit: @walterreade
-- Credit: Sudharsan Rajendiran
-- Credit: @gblacher2
-- Credit: @AmbiguousBazooka (earlier witness method in sibling H1 https://lefttosolve.com/r/180960)
-- Source: https://lefttosolve.com/r/180960
-- Source: https://lefttosolve.com/r/167464
-- Source: https://oeis.org/A307213

private lemma prime_307 : Nat.Prime 307 := by
  norm_num

theorem OMA.solution : OMA.R_oeis_a307213_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro a b ha150 ha300 _ _ _ _ hgap
  have hb : b ≤ 307 := by
    by_contra h
    exact hgap 307 (by omega) (by omega) prime_307
  omega
