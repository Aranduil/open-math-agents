import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- For even inputs, one step suffices throughout the residue block
   starting at 131323. The residue restrictions can be dropped. -/

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n he hn _ _
  refine ⟨1, ?_⟩
  change CollatzConjecture.collatzStep n < n
  rw [CollatzConjecture.collatzStep, if_pos (Nat.even_iff.mpr he)]
  exact Nat.div_lt_self (by omega) (by decide)
