import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2. -/
open private checkTripleE0
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
open private OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.subT2 from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1

open A0E0Decide

private def d0 : checkT1 6 8 18 false = false := by decide +kernel
private def d1 : checkT2 6 8 18 true false = false := by decide +kernel
private def d2 : checkT2 6 8 18 true true = false := by decide +kernel
private def d3 : checkT1 6 9 18 false = false := by decide +kernel
private def d4 : checkT1 6 9 18 true = false := by decide +kernel
private def d5 : checkT0 6 12 18 = false := by decide +kernel
private def d6 : checkT2 8 8 9 false false = false := by decide +kernel
private def d7 : checkT2 8 8 9 false true = false := by decide +kernel
private def d8 : checkT2 8 8 9 true false = false := by decide +kernel
private def d9 : checkT4 8 8 9 true true false false = false := by decide +kernel
private def d10 : checkT4 8 8 9 true true false true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
  have ht_0 : checkT0 6 8 18 = false := c0F rfl d0 (c1F rfl d1 d2)
  have ht_1 : checkT0 6 9 18 = false := c0F rfl d3 d4
  have ht_2 : checkT0 6 12 18 = false := d5
  have ht_3 : checkT0 8 8 9 = false := c0F rfl (c1F rfl d6 d7) (c1F rfl d8 (c2T rfl (c3F rfl d9 d10)))
  simp only [OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2, OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.subT2, List.all_cons, List.all_nil, Bool.and_true, checkTripleE0, ht_0, ht_1, ht_2, ht_3]
  rfl
