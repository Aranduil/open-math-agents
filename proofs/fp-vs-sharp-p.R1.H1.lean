import OMAReductions.R_fp_vs_sharp_p_R1
import Mathlib

theorem OMA.solution : OMA.R_fp_vs_sharp_p_R1.H1 := by
  intro V p hi
  have a : V [] ≠ V [true] := fun h => by cases hi h
  have b : V [] ≠ V [false] := fun h => by cases hi h
  have c : V [true] ≠ V [false] := fun h => by cases hi h
  cases h : V [] <;> cases h' : V [true] <;> cases h'' : V [false] <;>
    simp_all
