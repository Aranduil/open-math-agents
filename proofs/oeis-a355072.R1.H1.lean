import OMAReductions.R_oeis_a355072_R1

-- Credit: @SultanovIlnur
-- Source: https://oeis.org/A355072
open OMA.S_oeis_a355072

theorem OMA.solution : OMA.R_oeis_a355072_R1.H1 := by
  intro a inj seq
  obtain ⟨h0, h1, h⟩ := seq
  -- The next pair (1,1) changes sum, product and absolute difference.
  have admiss : Admissible a 1 1 := by
    refine ⟨by decide, ?_⟩
    intro i hi hle
    have : i = 1 := by omega
    subst i
    norm_num [h0, h1]
  have low : 0 < a 2 := (show Admissible a 1 (a 2) from (h 1 le_rfl).1).1
  have high : a 2 ≤ 1 := (h 1 le_rfl).2 admiss
  have clash : 2 = 1 := inj (show a 2 = a 1 by omega)
  omega
