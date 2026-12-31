import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H4. -/
open private checkTripleNy
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
open private OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.subT4 from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

open A0Ny23Decide

private def d0 : checkT1 2 5 2 false = false := by decide +kernel
private def d1 : checkT3 2 5 2 true false false = false := by decide +kernel
private def d2 : checkT3 2 5 2 true false true = false := by decide +kernel
private def d3 : checkT0 2 8 11 = false := by decide +kernel
private def d4 : checkT1 2 8 16 false = false := by decide +kernel
private def d5 : checkT2 2 8 16 true false = false := by decide +kernel
private def d6 : checkT3 2 8 16 true true false = false := by decide +kernel
private def d7 : checkT3 2 8 16 true true true = false := by decide +kernel
private def d8 : checkT1 2 8 18 false = false := by decide +kernel
private def d9 : checkT1 2 8 18 true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
  have ht_0 : checkT0 2 5 2 = false := c0F rfl d0 (c1T rfl (c2F rfl d1 d2))
  have ht_1 : checkT0 2 8 11 = false := d3
  have ht_2 : checkT0 2 8 16 = false := c0F rfl d4 (c1F rfl d5 (c2F rfl d6 d7))
  have ht_3 : checkT0 2 8 18 = false := c0F rfl d8 d9
  simp only [OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4, OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.subT4, List.all_cons, List.all_nil, Bool.and_true, checkTripleNy, ht_0, ht_1, ht_2, ht_3]
  rfl
