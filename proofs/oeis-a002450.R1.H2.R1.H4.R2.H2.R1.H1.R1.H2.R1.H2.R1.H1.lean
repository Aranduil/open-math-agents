import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R2_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- First isolate the single possible starting point, then exhibit
   a concrete iterate below it, independently of the bit test. -/

theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H4_R2_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _ hr
  have h : n = 743 := by omega
  subst n
  intro _
  exact ⟨39, by decide +kernel⟩
