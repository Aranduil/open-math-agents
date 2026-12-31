import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1. -/
open private checkTripleNy
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.subT1 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1

open A0Ny23Decide

private theorem c0 : checkT0 0 0 0 = false := by decide +kernel
private theorem c1 : checkT2 0 1 1 false false = false := by decide +kernel
private theorem c2 : checkT2 0 1 1 false true = false := by decide +kernel
private theorem c3 : checkT2 0 1 1 true false = false := by decide +kernel
private theorem c4 : checkT3 0 1 1 true true false = false := by decide +kernel
private theorem c5 : checkT3 0 1 1 true true true = false := by decide +kernel
private theorem c6 : checkT2 0 1 10 false false = false := by decide +kernel
private theorem c7 : checkT3 0 1 10 false true false = false := by decide +kernel
private theorem c8 : checkT4 0 1 10 false true true false = false := by decide +kernel
private theorem c9 : checkT5 0 1 10 false true true true false = false := by decide +kernel
private theorem c10 : checkT5 0 1 10 false true true true true = false := by decide +kernel
private theorem c11 : checkT4 0 1 10 true false false false = false := by decide +kernel
private theorem c12 : checkT4 0 1 10 true false false true = false := by decide +kernel
private theorem c13 : checkT4 0 1 10 true false true false = false := by decide +kernel
private theorem c14 : checkT5 0 1 10 true false true true false = false := by decide +kernel
private theorem c15 : checkT7 0 1 10 true false true true true false false = false := by decide +kernel
private theorem c16 : checkT7 0 1 10 true false true true true false true = false := by decide +kernel
private theorem c17 : checkT5 0 1 10 true true false false false = false := by decide +kernel
private theorem c18 : checkT5 0 1 10 true true false false true = false := by decide +kernel
private theorem c19 : checkT5 0 1 10 true true false true false = false := by decide +kernel
private theorem c20 : checkT7 0 1 10 true true false true true false false = false := by decide +kernel
private theorem c21 : checkT7 0 1 10 true true false true true false true = false := by decide +kernel
private theorem c22 : checkT5 0 1 10 true true true false false = false := by decide +kernel
private theorem c23 : checkT7 0 1 10 true true true false true false false = false := by decide +kernel
private theorem c24 : checkT7 0 1 10 true true true false true false true = false := by decide +kernel
private theorem c25 : checkT5 0 1 10 true true true true false = false := by decide +kernel
private theorem c26 : checkT7 0 1 10 true true true true true false false = false := by decide +kernel
private theorem c27 : checkT7 0 1 10 true true true true true false true = false := by decide +kernel
private theorem c28 : checkT2 0 4 2 false false = false := by decide +kernel
private theorem c29 : checkT3 0 4 2 false true false = false := by decide +kernel
private theorem c30 : checkT4 0 4 2 false true true false = false := by decide +kernel
private theorem c31 : checkT5 0 4 2 false true true true false = false := by decide +kernel
private theorem c32 : checkT5 0 4 2 false true true true true = false := by decide +kernel
private theorem c33 : checkT3 0 4 2 true false false = false := by decide +kernel
private theorem c34 : checkT4 0 4 2 true false true false = false := by decide +kernel
private theorem c35 : checkT5 0 4 2 true false true true false = false := by decide +kernel
private theorem c36 : checkT5 0 4 2 true false true true true = false := by decide +kernel
private theorem c37 : checkT4 0 4 2 true true false false = false := by decide +kernel
private theorem c38 : checkT5 0 4 2 true true false true false = false := by decide +kernel
private theorem c39 : checkT6 0 4 2 true true false true true false = false := by decide +kernel
private theorem c40 : checkT6 0 4 2 true true false true true true = false := by decide +kernel
private theorem c41 : checkT5 0 4 2 true true true false false = false := by decide +kernel
private theorem c42 : checkT5 0 4 2 true true true false true = false := by decide +kernel
private theorem c43 : checkT5 0 4 2 true true true true false = false := by decide +kernel
private theorem c44 : checkT6 0 4 2 true true true true true false = false := by decide +kernel
private theorem c45 : checkT7 0 4 2 true true true true true true false = false := by decide +kernel
private theorem c46 : checkT7 0 4 2 true true true true true true true = false := by decide +kernel
private theorem c47 : checkT1 0 8 16 false = false := by decide +kernel
private theorem c48 : checkT2 0 8 16 true false = false := by decide +kernel
private theorem c49 : checkT4 0 8 16 true true false false = false := by decide +kernel
private theorem c50 : checkT4 0 8 16 true true false true = false := by decide +kernel
private theorem c51 : checkT4 0 8 16 true true true false = false := by decide +kernel
private theorem c52 : checkT5 0 8 16 true true true true false = false := by decide +kernel
private theorem c53 : checkT6 0 8 16 true true true true true false = false := by decide +kernel
private theorem c54 : checkT6 0 8 16 true true true true true true = false := by decide +kernel
private theorem c55 : checkT2 0 8 19 false false = false := by decide +kernel
private theorem c56 : checkT3 0 8 19 false true false = false := by decide +kernel
private theorem c57 : checkT5 0 8 19 false true true false false = false := by decide +kernel
private theorem c58 : checkT6 0 8 19 false true true false true false = false := by decide +kernel
private theorem c59 : checkT6 0 8 19 false true true false true true = false := by decide +kernel
private theorem c60 : checkT2 0 9 10 false false = false := by decide +kernel
private theorem c61 : checkT4 0 9 10 false true false false = false := by decide +kernel
private theorem c62 : checkT5 0 9 10 false true false true false = false := by decide +kernel
private theorem c63 : checkT7 0 9 10 false true false true true false false = false := by decide +kernel
private theorem c64 : checkT7 0 9 10 false true false true true false true = false := by decide +kernel
private theorem c65 : checkT4 0 9 10 true false false false = false := by decide +kernel
private theorem c66 : checkT5 0 9 10 true false false true false = false := by decide +kernel
private theorem c67 : checkT7 0 9 10 true false false true true false false = false := by decide +kernel
private theorem c68 : checkT7 0 9 10 true false false true true false true = false := by decide +kernel
private theorem c69 : checkT5 0 9 10 true true false false false = false := by decide +kernel
private theorem c70 : checkT7 0 9 10 true true false false true false false = false := by decide +kernel
private theorem c71 : checkT7 0 9 10 true true false false true false true = false := by decide +kernel
private theorem c72 : checkT7 0 9 10 true true false true false false false = false := by decide +kernel
private theorem c73 : checkT7 0 9 10 true true false true false false true = false := by decide +kernel
private theorem c74 : checkT7 0 9 10 true true false true true false false = false := by decide +kernel
private theorem c75 : checkT7 0 9 10 true true false true true false true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  have ht_0 : checkT0 0 0 0 = false := c0
  have ht_1 : checkT0 0 1 1 = false := (c0F rfl (c1F rfl c1 c2) (c1F rfl c3 (c2F rfl c4 c5)))
  have ht_2 : checkT0 0 1 10 = false := (c0F rfl (c1F rfl c6 (c2F rfl c7 (c3F rfl c8 (c4F rfl c9 c10)))) (c1F rfl (c2F rfl (c3F rfl c11 c12) (c3F rfl c13 (c4F rfl c14 (c5T rfl (c6F rfl c15 c16))))) (c2F rfl (c3F rfl (c4F rfl c17 c18) (c4F rfl c19 (c5T rfl (c6F rfl c20 c21)))) (c3F rfl (c4F rfl c22 (c5T rfl (c6F rfl c23 c24))) (c4F rfl c25 (c5T rfl (c6F rfl c26 c27)))))))
  have ht_3 : checkT0 0 4 2 = false := (c0F rfl (c1F rfl c28 (c2F rfl c29 (c3F rfl c30 (c4F rfl c31 c32)))) (c1F rfl (c2F rfl c33 (c3F rfl c34 (c4F rfl c35 c36))) (c2F rfl (c3F rfl c37 (c4F rfl c38 (c5F rfl c39 c40))) (c3F rfl (c4F rfl c41 c42) (c4F rfl c43 (c5F rfl c44 (c6F rfl c45 c46)))))))
  have ht_4 : checkT0 0 8 16 = false := (c0F rfl c47 (c1F rfl c48 (c2F rfl (c3F rfl c49 c50) (c3F rfl c51 (c4F rfl c52 (c5F rfl c53 c54))))))
  have ht_5 : checkT0 0 8 19 = false := (c0T rfl (c1F rfl c55 (c2F rfl c56 (c3T rfl (c4F rfl c57 (c5F rfl c58 c59))))))
  have ht_6 : checkT0 0 9 10 = false := (c0F rfl (c1F rfl c60 (c2T rfl (c3F rfl c61 (c4F rfl c62 (c5T rfl (c6F rfl c63 c64)))))) (c1F rfl (c2T rfl (c3F rfl c65 (c4F rfl c66 (c5T rfl (c6F rfl c67 c68))))) (c2T rfl (c3F rfl (c4F rfl c69 (c5T rfl (c6F rfl c70 c71))) (c4F rfl (c5T rfl (c6F rfl c72 c73)) (c5T rfl (c6F rfl c74 c75)))))))
  simp only [OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1, OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.subT1, List.all_cons, List.all_nil, Bool.and_true, checkTripleNy, ht_0, ht_1, ht_2, ht_3, ht_4, ht_5, ht_6]
  rfl
