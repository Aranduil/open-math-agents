import OMAReductions.R_SpectralSetProduct_isSpectral_right_of_product_of_convexBody_R3_H2_R1_H1_R1_H1_R1
import Mathlib.Tactic.Linarith

theorem OMA.solution : OMA.R_SpectralSetProduct_isSpectral_right_of_product_of_convexBody_R3_H2_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_SpectralSetProduct_isSpectral_right_of_product_of_convexBody_R3_H2_R1_H1_R1_H1_R1.H2
  intros
  exfalso
  first | omega | linarith | (simp_all [Nat.odd_iff, Nat.even_iff] <;> omega) | simp_all | decide | norm_num
