import OMAReductions.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R2_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Tactic.Linarith

theorem OMA.solution : OMA.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R2_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R2_H1_R1_H2_R1_H1_R1_H2_R1.H2
  intros
  exfalso
  first | omega | linarith | (simp_all [Nat.odd_iff, Nat.even_iff] <;> omega) | simp_all | decide | norm_num
