import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1.H2.R1.H3.R1.H4 (66 decide+kernel calls). -/
open private checkTripleE0
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.subT4 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1

open A0E0Decide

private theorem c0 : checkT4 2 8 11 false false false false = false := by decide +kernel
private theorem c1 : checkT5 2 8 11 false false false true false = false := by decide +kernel
private theorem c2 : checkT5 2 8 11 false false false true true = false := by decide +kernel
private theorem c3 : checkT5 2 8 11 false true false false false = false := by decide +kernel
private theorem c4 : checkT5 2 8 11 false true false false true = false := by decide +kernel
private theorem c5 : checkT7 2 8 11 false true false true false false false = false := by decide +kernel
private theorem c6 : checkT7 2 8 11 false true false true false false true = false := by decide +kernel
private theorem c7 : checkT7 2 8 11 false true false true true false false = false := by decide +kernel
private theorem c8 : checkT7 2 8 11 false true false true true false true = false := by decide +kernel
private theorem c9 : checkT3 2 8 19 false false false = false := by decide +kernel
private theorem c10 : checkT3 2 8 19 false false true = false := by decide +kernel
private theorem c11 : checkT5 2 8 19 false true false false false = false := by decide +kernel
private theorem c12 : checkT5 2 8 19 false true false false true = false := by decide +kernel
private theorem c13 : checkT5 2 8 19 false true true false false = false := by decide +kernel
private theorem c14 : checkT6 2 8 19 false true true false true false = false := by decide +kernel
private theorem c15 : checkT6 2 8 19 false true true false true true = false := by decide +kernel
private theorem c16 : checkT4 2 9 10 false false false false = false := by decide +kernel
private theorem c17 : checkT5 2 9 10 false false false true false = false := by decide +kernel
private theorem c18 : checkT5 2 9 10 false false false true true = false := by decide +kernel
private theorem c19 : checkT5 2 9 10 false true false false false = false := by decide +kernel
private theorem c20 : checkT5 2 9 10 false true false false true = false := by decide +kernel
private theorem c21 : checkT7 2 9 10 false true false true false false false = false := by decide +kernel
private theorem c22 : checkT7 2 9 10 false true false true false false true = false := by decide +kernel
private theorem c23 : checkT7 2 9 10 false true false true true false false = false := by decide +kernel
private theorem c24 : checkT7 2 9 10 false true false true true false true = false := by decide +kernel
private theorem c25 : checkT4 2 9 10 true false false false = false := by decide +kernel
private theorem c26 : checkT5 2 9 10 true false false true false = false := by decide +kernel
private theorem c27 : checkT7 2 9 10 true false false true true false false = false := by decide +kernel
private theorem c28 : checkT7 2 9 10 true false false true true false true = false := by decide +kernel
private theorem c29 : checkT7 2 9 10 true true false false false false false = false := by decide +kernel
private theorem c30 : checkT7 2 9 10 true true false false false false true = false := by decide +kernel
private theorem c31 : checkT7 2 9 10 true true false false true false false = false := by decide +kernel
private theorem c32 : checkT7 2 9 10 true true false false true false true = false := by decide +kernel
private theorem c33 : checkT7 2 9 10 true true false true false false false = false := by decide +kernel
private theorem c34 : checkT7 2 9 10 true true false true false false true = false := by decide +kernel
private theorem c35 : checkT7 2 9 10 true true false true true false false = false := by decide +kernel
private theorem c36 : checkT7 2 9 10 true true false true true false true = false := by decide +kernel
private theorem c37 : checkT2 2 9 19 false false = false := by decide +kernel
private theorem c38 : checkT2 2 9 19 false true = false := by decide +kernel
private theorem c39 : checkT3 2 12 10 false false false = false := by decide +kernel
private theorem c40 : checkT4 2 12 10 false false true false = false := by decide +kernel
private theorem c41 : checkT4 2 12 10 false false true true = false := by decide +kernel
private theorem c42 : checkT4 2 12 10 false true false false = false := by decide +kernel
private theorem c43 : checkT5 2 12 10 false true false true false = false := by decide +kernel
private theorem c44 : checkT5 2 12 10 false true false true true = false := by decide +kernel
private theorem c45 : checkT5 2 12 10 false true true false false = false := by decide +kernel
private theorem c46 : checkT5 2 12 10 false true true false true = false := by decide +kernel
private theorem c47 : checkT5 2 12 10 false true true true false = false := by decide +kernel
private theorem c48 : checkT7 2 12 10 false true true true true false false = false := by decide +kernel
private theorem c49 : checkT7 2 12 10 false true true true true false true = false := by decide +kernel
private theorem c50 : checkT4 2 12 10 true false false false = false := by decide +kernel
private theorem c51 : checkT4 2 12 10 true false false true = false := by decide +kernel
private theorem c52 : checkT4 2 12 10 true false true false = false := by decide +kernel
private theorem c53 : checkT5 2 12 10 true false true true false = false := by decide +kernel
private theorem c54 : checkT5 2 12 10 true false true true true = false := by decide +kernel
private theorem c55 : checkT5 2 12 10 true true false false false = false := by decide +kernel
private theorem c56 : checkT5 2 12 10 true true false false true = false := by decide +kernel
private theorem c57 : checkT5 2 12 10 true true false true false = false := by decide +kernel
private theorem c58 : checkT7 2 12 10 true true false true true false false = false := by decide +kernel
private theorem c59 : checkT7 2 12 10 true true false true true false true = false := by decide +kernel
private theorem c60 : checkT5 2 12 10 true true true false false = false := by decide +kernel
private theorem c61 : checkT7 2 12 10 true true true false true false false = false := by decide +kernel
private theorem c62 : checkT7 2 12 10 true true true false true false true = false := by decide +kernel
private theorem c63 : checkT5 2 12 10 true true true true false = false := by decide +kernel
private theorem c64 : checkT7 2 12 10 true true true true true false false = false := by decide +kernel
private theorem c65 : checkT7 2 12 10 true true true true true false true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H4 := by
  have ht_0 : checkT0 2 8 11 = false := (c0T rfl (c1F rfl (c2T rfl (c3F rfl c0 (c4F rfl c1 c2))) (c2T rfl (c3F rfl (c4F rfl c3 c4) (c4F rfl (c5T rfl (c6F rfl c5 c6)) (c5T rfl (c6F rfl c7 c8)))))))
  have ht_1 : checkT0 2 8 19 = false := (c0T rfl (c1F rfl (c2F rfl c9 c10) (c2F rfl (c3T rfl (c4F rfl c11 c12)) (c3T rfl (c4F rfl c13 (c5F rfl c14 c15))))))
  have ht_2 : checkT0 2 9 10 = false := (c0F rfl (c1F rfl (c2T rfl (c3F rfl c16 (c4F rfl c17 c18))) (c2T rfl (c3F rfl (c4F rfl c19 c20) (c4F rfl (c5T rfl (c6F rfl c21 c22)) (c5T rfl (c6F rfl c23 c24)))))) (c1F rfl (c2T rfl (c3F rfl c25 (c4F rfl c26 (c5T rfl (c6F rfl c27 c28))))) (c2T rfl (c3F rfl (c4F rfl (c5T rfl (c6F rfl c29 c30)) (c5T rfl (c6F rfl c31 c32))) (c4F rfl (c5T rfl (c6F rfl c33 c34)) (c5T rfl (c6F rfl c35 c36)))))))
  have ht_3 : checkT0 2 9 19 = false := (c0T rfl (c1F rfl c37 c38))
  have ht_4 : checkT0 2 12 10 = false := (c0F rfl (c1F rfl (c2F rfl c39 (c3F rfl c40 c41)) (c2F rfl (c3F rfl c42 (c4F rfl c43 c44)) (c3F rfl (c4F rfl c45 c46) (c4F rfl c47 (c5T rfl (c6F rfl c48 c49)))))) (c1F rfl (c2F rfl (c3F rfl c50 c51) (c3F rfl c52 (c4F rfl c53 c54))) (c2F rfl (c3F rfl (c4F rfl c55 c56) (c4F rfl c57 (c5T rfl (c6F rfl c58 c59)))) (c3F rfl (c4F rfl c60 (c5T rfl (c6F rfl c61 c62))) (c4F rfl c63 (c5T rfl (c6F rfl c64 c65)))))))
  simp only [OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H4, OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.subT4, List.all_cons, List.all_nil, Bool.and_true, checkTripleE0, ht_0, ht_1, ht_2, ht_3, ht_4]
  rfl
