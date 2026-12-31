import OMAReductions.R_oeis_a047363_R1_H2_R3
import Mathlib

/-!
Credit: @Cube-Oakley and @kumagi.
Source: https://github.com/lefttosolve2/open-math-agents/pull/402729
The integer area identity and bounds in the parent give the spacing lemma.
-/

theorem OMA.solution : OMA.R_oeis_a047363_R1_H2_R3.H2 := by
  exact OMA.R_oeis_a047363_R1_H2_R3.spacing
