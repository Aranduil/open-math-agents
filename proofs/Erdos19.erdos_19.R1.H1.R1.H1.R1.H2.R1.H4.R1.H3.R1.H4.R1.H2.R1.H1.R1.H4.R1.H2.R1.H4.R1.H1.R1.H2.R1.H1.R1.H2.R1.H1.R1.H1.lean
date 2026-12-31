import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1. -/
open private checkTripleE0
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
open private OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.subT1 from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

open A0E0Decide

private def d0 : checkT0 0 0 3 = false := by decide +kernel
private def d1 : checkT0 0 1 1 = false := by decide +kernel
private def d2 : checkT0 0 1 9 = false := by decide +kernel
private def d3 : checkT2 0 4 3 false false = false := by decide +kernel
private def d4 : checkT3 0 4 3 false true false = false := by decide +kernel
private def d5 : checkT4 0 4 3 false true true false = false := by decide +kernel
private def d6 : checkT4 0 4 3 false true true true = false := by decide +kernel
private def d7 : checkT0 0 4 11 = false := by decide +kernel
private def d8 : checkT1 0 5 10 false = false := by decide +kernel
private def d9 : checkT3 0 5 10 true false false = false := by decide +kernel
private def d10 : checkT3 0 5 10 true false true = false := by decide +kernel
private def d11 : checkT1 0 8 10 false = false := by decide +kernel
private def d12 : checkT2 0 8 10 true false = false := by decide +kernel
private def d13 : checkT3 0 8 10 true true false = false := by decide +kernel
private def d14 : checkT3 0 8 10 true true true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  have ht_0 : checkT0 0 0 3 = false := d0
  have ht_1 : checkT0 0 1 1 = false := d1
  have ht_2 : checkT0 0 1 9 = false := d2
  have ht_3 : checkT0 0 4 3 = false := c0T rfl (c1F rfl d3 (c2F rfl d4 (c3F rfl d5 d6)))
  have ht_4 : checkT0 0 4 11 = false := d7
  have ht_5 : checkT0 0 5 10 = false := c0F rfl d8 (c1T rfl (c2F rfl d9 d10))
  have ht_6 : checkT0 0 8 10 = false := c0F rfl d11 (c1F rfl d12 (c2F rfl d13 d14))
  simp only [OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1, OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.subT1, List.all_cons, List.all_nil, Bool.and_true, checkTripleE0, ht_0, ht_1, ht_2, ht_3, ht_4, ht_5, ht_6]
  rfl
