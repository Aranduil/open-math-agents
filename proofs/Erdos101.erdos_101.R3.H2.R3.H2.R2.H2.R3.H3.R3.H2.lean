import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R3_H3_R3

-- Credit: @filandra (clone of merged proof of Erdos101.erdos_101.R1.H2.R1.H1.R2.H1.R2.H3.R3.H2)
-- A monomial m of the derivative comes from the monomial m + single i 1 of F (coeff_pderiv).

open MvPolynomial

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R3_H3_R3.H2 := fun F => Finset.sup_le fun m hm => by
  rw [mem_support_iff, coeff_pderiv] at hm
  refine le_trans ?_ (le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul hm)))
  simp [Finsupp.sum_add_index']
