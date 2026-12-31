import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4. -/
open private checkTripleNy
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
open private OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.subT4 from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1

open A0Ny23Decide

private def d0 : checkT2 2 8 3 false false = false := by decide +kernel
private def d1 : checkT3 2 8 3 false true false = false := by decide +kernel
private def d2 : checkT4 2 8 3 false true true false = false := by decide +kernel
private def d3 : checkT4 2 8 3 false true true true = false := by decide +kernel
private def d4 : checkT2 2 8 8 false false = false := by decide +kernel
private def d5 : checkT3 2 8 8 false true false = false := by decide +kernel
private def d6 : checkT3 2 8 8 false true true = false := by decide +kernel
private def d7 : checkT3 2 8 8 true false false = false := by decide +kernel
private def d8 : checkT3 2 8 8 true false true = false := by decide +kernel
private def d9 : checkT4 2 8 8 true true false false = false := by decide +kernel
private def d10 : checkT4 2 8 8 true true false true = false := by decide +kernel
private def d11 : checkT4 2 8 8 true true true false = false := by decide +kernel
private def d12 : checkT4 2 8 8 true true true true = false := by decide +kernel
private def d13 : checkT2 2 12 3 false false = false := by decide +kernel
private def d14 : checkT3 2 12 3 false true false = false := by decide +kernel
private def d15 : checkT4 2 12 3 false true true false = false := by decide +kernel
private def d16 : checkT4 2 12 3 false true true true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H4 := by
  have ht_0 : checkT0 2 8 3 = false := c0T rfl (c1F rfl d0 (c2F rfl d1 (c3F rfl d2 d3)))
  have ht_1 : checkT0 2 8 8 = false := c0F rfl (c1F rfl d4 (c2F rfl d5 d6)) (c1F rfl (c2F rfl d7 d8) (c2F rfl (c3F rfl d9 d10) (c3F rfl d11 d12)))
  have ht_2 : checkT0 2 12 3 = false := c0T rfl (c1F rfl d13 (c2F rfl d14 (c3F rfl d15 d16)))
  simp only [OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H4, OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.subT4, List.all_cons, List.all_nil, Bool.and_true, checkTripleNy, ht_0, ht_1, ht_2]
  rfl
