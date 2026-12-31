import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H1. -/
open private checkTripleE0
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
open private OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.subT1 from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1

open A0E0Decide

private def d0 : checkT1 2 13 2 false = false := by decide +kernel
private def d1 : checkT4 2 13 2 true false false false = false := by decide +kernel
private def d2 : checkT4 2 13 2 true false false true = false := by decide +kernel
private def d3 : checkT4 2 13 16 false false false false = false := by decide +kernel
private def d4 : checkT4 2 13 16 false false false true = false := by decide +kernel
private def d5 : checkT4 2 13 16 true false false false = false := by decide +kernel
private def d6 : checkT5 2 13 16 true false false true false = false := by decide +kernel
private def d7 : checkT6 2 13 16 true false false true true false = false := by decide +kernel
private def d8 : checkT6 2 13 16 true false false true true true = false := by decide +kernel
private def d9 : checkT3 6 5 3 false false false = false := by decide +kernel
private def d10 : checkT4 6 5 3 false false true false = false := by decide +kernel
private def d11 : checkT6 6 5 3 false false true true false false = false := by decide +kernel
private def d12 : checkT6 6 5 3 false false true true false true = false := by decide +kernel
private def d13 : checkT3 6 8 8 false false false = false := by decide +kernel
private def d14 : checkT3 6 8 8 false false true = false := by decide +kernel
private def d15 : checkT4 6 8 8 false true false false = false := by decide +kernel
private def d16 : checkT4 6 8 8 false true false true = false := by decide +kernel
private def d17 : checkT4 6 8 8 false true true false = false := by decide +kernel
private def d18 : checkT6 6 8 8 false true true true false false = false := by decide +kernel
private def d19 : checkT6 6 8 8 false true true true false true = false := by decide +kernel
private def d20 : checkT4 6 8 8 true false false false = false := by decide +kernel
private def d21 : checkT4 6 8 8 true false false true = false := by decide +kernel
private def d22 : checkT4 6 8 8 true false true false = false := by decide +kernel
private def d23 : checkT6 6 8 8 true false true true false false = false := by decide +kernel
private def d24 : checkT6 6 8 8 true false true true false true = false := by decide +kernel
private def d25 : checkT6 6 8 8 true true false false false false = false := by decide +kernel
private def d26 : checkT6 6 8 8 true true false false false true = false := by decide +kernel
private def d27 : checkT6 6 8 8 true true false true false false = false := by decide +kernel
private def d28 : checkT6 6 8 8 true true false true false true = false := by decide +kernel
private def d29 : checkT6 6 8 8 true true true false false false = false := by decide +kernel
private def d30 : checkT6 6 8 8 true true true false false true = false := by decide +kernel
private def d31 : checkT6 6 8 8 true true true true false false = false := by decide +kernel
private def d32 : checkT6 6 8 8 true true true true false true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
  have ht_0 : checkT0 2 13 2 = false := c0F rfl d0 (c1T rfl (c2T rfl (c3F rfl d1 d2)))
  have ht_1 : checkT0 2 13 16 = false := c0F rfl (c1T rfl (c2T rfl (c3F rfl d3 d4))) (c1T rfl (c2T rfl (c3F rfl d5 (c4F rfl d6 (c5F rfl d7 d8)))))
  have ht_2 : checkT0 6 5 3 = false := c0T rfl (c1T rfl (c2F rfl d9 (c3F rfl d10 (c4T rfl (c5F rfl d11 d12)))))
  have ht_3 : checkT0 6 8 8 = false := c0F rfl (c1F rfl (c2F rfl d13 d14) (c2F rfl (c3F rfl d15 d16) (c3F rfl d17 (c4T rfl (c5F rfl d18 d19))))) (c1F rfl (c2F rfl (c3F rfl d20 d21) (c3F rfl d22 (c4T rfl (c5F rfl d23 d24)))) (c2F rfl (c3F rfl (c4T rfl (c5F rfl d25 d26)) (c4T rfl (c5F rfl d27 d28))) (c3F rfl (c4T rfl (c5F rfl d29 d30)) (c4T rfl (c5F rfl d31 d32)))))
  simp only [OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1, OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.subT1, List.all_cons, List.all_nil, Bool.and_true, checkTripleE0, ht_0, ht_1, ht_2, ht_3]
  rfl
