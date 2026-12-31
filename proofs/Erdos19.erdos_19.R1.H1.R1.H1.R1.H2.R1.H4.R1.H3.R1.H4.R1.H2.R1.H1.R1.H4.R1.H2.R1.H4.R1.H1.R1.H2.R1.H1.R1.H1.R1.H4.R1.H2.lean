import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H2. -/
open private checkTripleE0
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
open private OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.subT2 from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1

open A0E0Decide

private def d0 : checkT2 6 8 16 false false = false := by decide +kernel
private def d1 : checkT3 6 8 16 false true false = false := by decide +kernel
private def d2 : checkT3 6 8 16 false true true = false := by decide +kernel
private def d3 : checkT3 6 8 16 true false false = false := by decide +kernel
private def d4 : checkT3 6 8 16 true false true = false := by decide +kernel
private def d5 : checkT4 6 8 16 true true false false = false := by decide +kernel
private def d6 : checkT4 6 8 16 true true false true = false := by decide +kernel
private def d7 : checkT4 6 8 16 true true true false = false := by decide +kernel
private def d8 : checkT4 6 8 16 true true true true = false := by decide +kernel
private def d9 : checkT2 6 9 10 false false = false := by decide +kernel
private def d10 : checkT2 6 9 10 false true = false := by decide +kernel
private def d11 : checkT2 6 9 10 true false = false := by decide +kernel
private def d12 : checkT2 6 9 10 true true = false := by decide +kernel
private def d13 : checkT1 6 12 10 false = false := by decide +kernel
private def d14 : checkT2 6 12 10 true false = false := by decide +kernel
private def d15 : checkT2 6 12 10 true true = false := by decide +kernel
private def d16 : checkT0 6 13 19 = false := by decide +kernel
private def d17 : checkT2 8 8 16 false false = false := by decide +kernel
private def d18 : checkT3 8 8 16 false true false = false := by decide +kernel
private def d19 : checkT3 8 8 16 false true true = false := by decide +kernel
private def d20 : checkT3 8 8 16 true false false = false := by decide +kernel
private def d21 : checkT3 8 8 16 true false true = false := by decide +kernel
private def d22 : checkT4 8 8 16 true true false false = false := by decide +kernel
private def d23 : checkT4 8 8 16 true true false true = false := by decide +kernel
private def d24 : checkT4 8 8 16 true true true false = false := by decide +kernel
private def d25 : checkT4 8 8 16 true true true true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
  have ht_0 : checkT0 6 8 16 = false := c0F rfl (c1F rfl d0 (c2F rfl d1 d2)) (c1F rfl (c2F rfl d3 d4) (c2F rfl (c3F rfl d5 d6) (c3F rfl d7 d8)))
  have ht_1 : checkT0 6 9 10 = false := c0F rfl (c1F rfl d9 d10) (c1F rfl d11 d12)
  have ht_2 : checkT0 6 12 10 = false := c0F rfl d13 (c1F rfl d14 d15)
  have ht_3 : checkT0 6 13 19 = false := d16
  have ht_4 : checkT0 8 8 16 = false := c0F rfl (c1F rfl d17 (c2F rfl d18 d19)) (c1F rfl (c2F rfl d20 d21) (c2F rfl (c3F rfl d22 d23) (c3F rfl d24 d25)))
  simp only [OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2, OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.subT2, List.all_cons, List.all_nil, Bool.and_true, checkTripleE0, ht_0, ht_1, ht_2, ht_3, ht_4]
  rfl
