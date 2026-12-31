import OMAReductions.R_oeis_a257884_R1_H1_R1_H1_R1_H2_R1

-- Step oeis-a257884.R1.H1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a257884.R1.H1.R1.H1.R1.H2.R1
-- Credit: @op200
-- H1 := ∀ d : ℤ, 0 ≤ d → ∀ n : ℕ,
--   n ≤ ((range (2*n)).filter fun i => x 0 d i < x 0 d (i+1)).card +
--     ((range (2*n)).filter fun i => x 0 d (i+1) < x 0 d i ∧
--       ∃ j < i, 2*(x 0 d i - x 0 d (i+1)) ≤ x 0 d j - x 0 d (j+1)).card

/-- The ascent-density theorem already proved inside the reduction as `tally`. -/
theorem OMA.solution : OMA.R_oeis_a257884_R1_H1_R1_H1_R1_H2_R1.H1 :=
  OMA.R_oeis_a257884_R1_H1_R1_H1_R1_H2_R1.tally
