import OMAReductions.R_OeisA261307_conjecture_R1_H1_R3_H1_R1_H2_R1

-- Step OeisA261307.conjecture.R1.H1.R3.H1.R1.H2.R1.H1: hypothesis H1 of reduction OeisA261307.conjecture.R1.H1.R3.H1.R1.H2.R1
-- Credit: @Cameron-Lyons
theorem OMA.solution : OMA.R_OeisA261307_conjecture_R1_H1_R3_H1_R1_H2_R1.H1 := by
  intro i m a b _ h
  have v : ∀ j ≤ 599, 300 ≤ j → OeisA261307.a j ≠ 0 := by decide +kernel
  exact (v (i-1) (by omega) (by omega) h).elim
