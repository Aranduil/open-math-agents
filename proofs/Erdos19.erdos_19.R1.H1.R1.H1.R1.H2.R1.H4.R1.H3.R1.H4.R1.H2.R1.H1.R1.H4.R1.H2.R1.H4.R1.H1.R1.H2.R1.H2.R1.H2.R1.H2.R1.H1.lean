import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1. -/
open private checkTripleNy
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
open private OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.subT1 from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

open A0Ny23Decide

private def d0 : checkT2 2 9 3 false false = false := by decide +kernel
private def d1 : checkT2 2 9 3 false true = false := by decide +kernel
private def d2 : checkT1 2 9 10 false = false := by decide +kernel
private def d3 : checkT2 2 9 10 true false = false := by decide +kernel
private def d4 : checkT2 2 9 10 true true = false := by decide +kernel
private def d5 : checkT1 2 9 17 false = false := by decide +kernel
private def d6 : checkT2 2 9 17 true false = false := by decide +kernel
private def d7 : checkT2 2 9 17 true true = false := by decide +kernel
private def d8 : checkT1 2 12 18 false = false := by decide +kernel
private def d9 : checkT2 2 12 18 true false = false := by decide +kernel
private def d10 : checkT2 2 12 18 true true = false := by decide +kernel
private def d11 : checkT0 2 13 3 = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  have ht_0 : checkT0 2 9 3 = false := c0T rfl (c1F rfl d0 d1)
  have ht_1 : checkT0 2 9 10 = false := c0F rfl d2 (c1F rfl d3 d4)
  have ht_2 : checkT0 2 9 17 = false := c0F rfl d5 (c1F rfl d6 d7)
  have ht_3 : checkT0 2 12 18 = false := c0F rfl d8 (c1F rfl d9 d10)
  have ht_4 : checkT0 2 13 3 = false := d11
  simp only [OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1, OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.subT1, List.all_cons, List.all_nil, Bool.and_true, checkTripleNy, ht_0, ht_1, ht_2, ht_3, ht_4]
  rfl
