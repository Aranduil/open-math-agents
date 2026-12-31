import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R3_H3_R3

-- Credit: @filandra (clone of merged proof of Erdos101.erdos_101.R3.H2.R3.H2.R1.H2.R1.H3.R3.H3)
-- Shorter proof sent by @s618392, adapted from the merged proof of the same statement at Erdos101.erdos_101.R1.H1.R1.H1.R2.H2.R2.H3.R3.H3.

open MvPolynomial in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R3_H3_R3.H3 := by
  intro F
  refine Finset.sup_le fun m h => ?_
  have := mem_support_iff.1 h
  rw [coeff_pderiv] at this
  exact (by simp : m.degree ≤ (m + Finsupp.single 0 1).degree).trans (le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul this)))
