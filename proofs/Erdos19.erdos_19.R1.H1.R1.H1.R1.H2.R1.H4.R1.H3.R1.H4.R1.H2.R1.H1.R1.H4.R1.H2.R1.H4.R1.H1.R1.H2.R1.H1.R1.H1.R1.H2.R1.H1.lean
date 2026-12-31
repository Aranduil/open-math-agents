import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1. -/
open private checkTripleE0
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
open private OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.subT1 from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

open A0E0Decide

private def d0 : checkT2 2 8 16 false false = false := by decide +kernel
private def d1 : checkT3 2 8 16 false true false = false := by decide +kernel
private def d2 : checkT3 2 8 16 false true true = false := by decide +kernel
private def d3 : checkT3 2 8 16 true false false = false := by decide +kernel
private def d4 : checkT3 2 8 16 true false true = false := by decide +kernel
private def d5 : checkT3 2 8 16 true true false = false := by decide +kernel
private def d6 : checkT4 2 8 16 true true true false = false := by decide +kernel
private def d7 : checkT4 2 8 16 true true true true = false := by decide +kernel
private def d8 : checkT2 2 9 2 false false = false := by decide +kernel
private def d9 : checkT2 2 9 2 false true = false := by decide +kernel
private def d10 : checkT2 2 9 2 true false = false := by decide +kernel
private def d11 : checkT4 2 9 2 true true false false = false := by decide +kernel
private def d12 : checkT4 2 9 2 true true false true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  have ht_0 : checkT0 2 8 16 = false := c0F rfl (c1F rfl d0 (c2F rfl d1 d2)) (c1F rfl (c2F rfl d3 d4) (c2F rfl d5 (c3F rfl d6 d7)))
  have ht_1 : checkT0 2 9 2 = false := c0F rfl (c1F rfl d8 d9) (c1F rfl d10 (c2T rfl (c3F rfl d11 d12)))
  simp only [OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1, OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.subT1, List.all_cons, List.all_nil, Bool.and_true, checkTripleE0, ht_0, ht_1]
  rfl
