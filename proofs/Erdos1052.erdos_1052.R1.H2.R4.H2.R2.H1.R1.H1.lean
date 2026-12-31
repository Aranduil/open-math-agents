import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R2_H1_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/59e7b76cdc7c911437eb29a9ac23798f416351a1/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.R1.H2.R2.H1.R1.H1.lean (via LTS Wiki)
-- Credit: @dogaozden
-- Shorter proof sent by @s618392, adapted from the merged proof of the same statement at Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R3.H1.R1.H1.R1.H1.

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R2_H1_R1.H1 := by
  intro n
  constructor
  · intro h
    exact ⟨h.2, OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h⟩
  · rintro ⟨hpos, hprod⟩
    refine ⟨?_, hpos⟩
    have h1 := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hpos.ne'
    have h2 := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_sum_proper_add hpos.ne'
    omega
