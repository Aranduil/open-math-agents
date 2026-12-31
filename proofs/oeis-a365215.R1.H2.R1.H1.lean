import OMAReductions.R_oeis_a365215_R1_H2_R1

-- Step oeis-a365215.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a365215.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ i : Fin 28, 0 ≤ L.getD i.val 0 →     ones (L.getD i.val 0).toNat = 23+i.val ∧     ∀ k : Fin 68, ones k.val = 23+i.val → k.val ≤ (L.getD i.val 0).toNat

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5ffdb9997500a500129af15a29f42dc73ca4b216/reductions/oeis-a365215.R1.H2.R1.lean#L79-L83
-- Credit: @Zihanbubu
theorem OMA.solution : OMA.R_oeis_a365215_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a365215_R1_H2_R1.table
