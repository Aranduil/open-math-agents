import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2. -/
open private checkTripleNy
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
open private OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.subT2 from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

open A0Ny23Decide

private def d0 : checkT1 2 13 8 false = false := by decide +kernel
private def d1 : checkT4 2 13 8 true false false false = false := by decide +kernel
private def d2 : checkT4 2 13 8 true false false true = false := by decide +kernel
private def d3 : checkT0 2 13 19 = false := by decide +kernel
private def d4 : checkT0 6 5 3 = false := by decide +kernel
private def d5 : checkT0 6 8 11 = false := by decide +kernel
private def d6 : checkT1 6 8 17 false = false := by decide +kernel
private def d7 : checkT2 6 8 17 true false = false := by decide +kernel
private def d8 : checkT2 6 8 17 true true = false := by decide +kernel
private def d9 : checkT1 6 9 18 false = false := by decide +kernel
private def d10 : checkT1 6 9 18 true = false := by decide +kernel
private def d11 : checkT0 6 9 19 = false := by decide +kernel
private def d12 : checkT0 6 12 19 = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  have ht_0 : checkT0 2 13 8 = false := c0F rfl d0 (c1T rfl (c2T rfl (c3F rfl d1 d2)))
  have ht_1 : checkT0 2 13 19 = false := d3
  have ht_2 : checkT0 6 5 3 = false := d4
  have ht_3 : checkT0 6 8 11 = false := d5
  have ht_4 : checkT0 6 8 17 = false := c0F rfl d6 (c1F rfl d7 d8)
  have ht_5 : checkT0 6 9 18 = false := c0F rfl d9 d10
  have ht_6 : checkT0 6 9 19 = false := d11
  have ht_7 : checkT0 6 12 19 = false := d12
  simp only [OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2, OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.subT2, List.all_cons, List.all_nil, Bool.and_true, checkTripleNy, ht_0, ht_1, ht_2, ht_3, ht_4, ht_5, ht_6, ht_7]
  rfl
