import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H4_R1_H3_R1
import Mathlib
-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R3.H2.R1.H4.R1.H3.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R3.H2.R1.H4.R1.H3.R1
-- Credit: @muhuuh

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H4_R1_H3_R1.H1 := by
  intro n z d h hz hzn hl
  have hd := Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p)
    (Nat.mem_primeFactors.2 ⟨hz, hzn, h.2.ne'⟩)
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h, ← Nat.div_add_mod (n.factorization z) (2 * d), hl,
    show 2 * d * (n.factorization z / (2 * d)) + d = d * (2 * (n.factorization z / (2 * d)) + 1) by ring,
    pow_mul] at hd
  exact .trans (by simpa [add_comm] using (odd_two_mul_add_one _).nat_add_dvd_pow_add_pow (z ^ d) 1) hd
