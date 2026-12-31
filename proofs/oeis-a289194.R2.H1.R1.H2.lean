import OMAReductions.R_oeis_a289194_R2_H1_R1

-- Step oeis-a289194.R2.H1.R1.H2: hypothesis H2 of reduction oeis-a289194.R2.H1.R1
-- Credit: @yidakra
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/928b3e35b4922e3677fe6f1c7f09341b3cb322e8/proofs/oeis-a289194.R2.H1.R1.H2.lean
-- The hypothesis 300 < a 0 contradicts the predicate: the sequence predicate fixes the value at index 0.

theorem OMA.solution : OMA.R_oeis_a289194_R2_H1_R1.H2 := by
  rintro a h ⟨ha, -⟩
  omega
