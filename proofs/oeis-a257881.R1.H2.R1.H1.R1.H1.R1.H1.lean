import OMAReductions.R_oeis_a257881_R1_H2_R1_H1_R1_H1_R1

-- Step oeis-a257881.R1.H2.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a257881.R1.H2.R1.H1.R1.H1.R1
-- Credit: @op200
-- H1 := ∀ d : ℤ, ∀ N : ℕ, let P := ((range N).filter fun i => 0 < y 0 d (i+1)).card
--         N ≤ 3*P ∧ ((N:ℤ)-P)*((N:ℤ)-P+1) ≤ ∑ i ∈ range N, |y 0 d (i+1)|

/-- The ascent-density theorem already proved inside the reduction as `tally`. -/
theorem OMA.solution : OMA.R_oeis_a257881_R1_H2_R1_H1_R1_H1_R1.H1 :=
  OMA.R_oeis_a257881_R1_H2_R1_H1_R1_H1_R1.tally
