import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4 (45 decide+kernel calls). -/
open private checkTripleE0
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.subT4 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1

open A0E0Decide

private theorem c0 : checkT4 8 13 16 false false false false = false := by decide +kernel
private theorem c1 : checkT5 8 13 16 false false false true false = false := by decide +kernel
private theorem c2 : checkT6 8 13 16 false false false true true false = false := by decide +kernel
private theorem c3 : checkT6 8 13 16 false false false true true true = false := by decide +kernel
private theorem c4 : checkT5 8 13 16 true false false false false = false := by decide +kernel
private theorem c5 : checkT6 8 13 16 true false false false true false = false := by decide +kernel
private theorem c6 : checkT6 8 13 16 true false false false true true = false := by decide +kernel
private theorem c7 : checkT6 8 13 16 true false false true false false = false := by decide +kernel
private theorem c8 : checkT6 8 13 16 true false false true false true = false := by decide +kernel
private theorem c9 : checkT7 8 13 16 true false false true true false false = false := by decide +kernel
private theorem c10 : checkT7 8 13 16 true false false true true false true = false := by decide +kernel
private theorem c11 : checkT7 8 13 16 true false false true true true false = false := by decide +kernel
private theorem c12 : checkT7 8 13 16 true false false true true true true = false := by decide +kernel
private theorem c13 : checkT3 8 17 18 false false false = false := by decide +kernel
private theorem c14 : checkT5 8 17 18 false false true false false = false := by decide +kernel
private theorem c15 : checkT6 8 17 18 false false true false true false = false := by decide +kernel
private theorem c16 : checkT6 8 17 18 false false true false true true = false := by decide +kernel
private theorem c17 : checkT5 8 17 18 false true false false false = false := by decide +kernel
private theorem c18 : checkT6 8 17 18 false true false false true false = false := by decide +kernel
private theorem c19 : checkT7 8 17 18 false true false false true true false = false := by decide +kernel
private theorem c20 : checkT6 8 17 18 false true true false false false = false := by decide +kernel
private theorem c21 : checkT6 8 17 18 false true true false false true = false := by decide +kernel
private theorem c22 : checkT7 8 17 18 false true true false true false false = false := by decide +kernel
private theorem c23 : checkT7 8 17 18 false true true false true true false = false := by decide +kernel
private theorem c24 : checkT5 8 17 18 true false false false false = false := by decide +kernel
private theorem c25 : checkT6 8 17 18 true false false false true false = false := by decide +kernel
private theorem c26 : checkT6 8 17 18 true false false false true true = false := by decide +kernel
private theorem c27 : checkT6 8 17 18 true false true false false false = false := by decide +kernel
private theorem c28 : checkT6 8 17 18 true false true false false true = false := by decide +kernel
private theorem c29 : checkT7 8 17 18 true false true false true false false = false := by decide +kernel
private theorem c30 : checkT7 8 17 18 true false true false true true false = false := by decide +kernel
private theorem c31 : checkT6 8 17 18 true true false false false false = false := by decide +kernel
private theorem c32 : checkT7 8 17 18 true true false false false true false = false := by decide +kernel
private theorem c33 : checkT7 8 17 18 true true false false true false false = false := by decide +kernel
private theorem c34 : checkT7 8 17 18 true true false false true true false = false := by decide +kernel
private theorem c35 : checkT6 8 17 18 true true true false false false = false := by decide +kernel
private theorem c36 : checkT7 8 17 18 true true true false false true false = false := by decide +kernel
private theorem c37 : checkT7 8 17 18 true true true false true false false = false := by decide +kernel
private theorem c38 : checkT7 8 17 18 true true true false true true false = false := by decide +kernel
private theorem c39 : checkT2 10 9 19 false false = false := by decide +kernel
private theorem c40 : checkT2 10 9 19 false true = false := by decide +kernel
private theorem c41 : checkT2 10 12 19 false false = false := by decide +kernel
private theorem c42 : checkT3 10 12 19 false true false = false := by decide +kernel
private theorem c43 : checkT5 10 12 19 false true true false false = false := by decide +kernel
private theorem c44 : checkT5 10 12 19 false true true false true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H4 := by
  have ht_0 : checkT0 8 13 16 = false := (c0F rfl (c1T rfl (c2T rfl (c3F rfl c0 (c4F rfl c1 (c5F rfl c2 c3))))) (c1T rfl (c2T rfl (c3F rfl (c4F rfl c4 (c5F rfl c5 c6)) (c4F rfl (c5F rfl c7 c8) (c5F rfl (c6F rfl c9 c10) (c6F rfl c11 c12)))))))
  have ht_1 : checkT0 8 17 18 = false := (c0F rfl (c1F rfl (c2F rfl c13 (c3T rfl (c4F rfl c14 (c5F rfl c15 c16)))) (c2F rfl (c3T rfl (c4F rfl c17 (c5F rfl c18 (c6T rfl c19)))) (c3T rfl (c4F rfl (c5F rfl c20 c21) (c5F rfl (c6T rfl c22) (c6T rfl c23)))))) (c1F rfl (c2F rfl (c3T rfl (c4F rfl c24 (c5F rfl c25 c26))) (c3T rfl (c4F rfl (c5F rfl c27 c28) (c5F rfl (c6T rfl c29) (c6T rfl c30))))) (c2F rfl (c3T rfl (c4F rfl (c5F rfl c31 (c6T rfl c32)) (c5F rfl (c6T rfl c33) (c6T rfl c34)))) (c3T rfl (c4F rfl (c5F rfl c35 (c6T rfl c36)) (c5F rfl (c6T rfl c37) (c6T rfl c38)))))))
  have ht_2 : checkT0 10 9 19 = false := (c0T rfl (c1F rfl c39 c40))
  have ht_3 : checkT0 10 12 19 = false := (c0T rfl (c1F rfl c41 (c2F rfl c42 (c3T rfl (c4F rfl c43 c44)))))
  simp only [OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H4, OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.subT4, List.all_cons, List.all_nil, Bool.and_true, checkTripleE0, ht_0, ht_1, ht_2, ht_3]
  rfl
