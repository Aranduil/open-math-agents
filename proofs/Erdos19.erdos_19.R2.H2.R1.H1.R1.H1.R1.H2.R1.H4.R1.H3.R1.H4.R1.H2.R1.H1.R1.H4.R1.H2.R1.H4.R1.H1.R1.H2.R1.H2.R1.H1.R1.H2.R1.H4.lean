import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4. -/
open private checkTripleNy
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.subT4 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

open A0Ny23Decide

private theorem c0 : checkT4 8 8 9 false false false false = false := by decide +kernel
private theorem c1 : checkT5 8 8 9 false false false true false = false := by decide +kernel
private theorem c2 : checkT6 8 8 9 false false false true true false = false := by decide +kernel
private theorem c3 : checkT6 8 8 9 false false false true true true = false := by decide +kernel
private theorem c4 : checkT5 8 8 9 false true false false false = false := by decide +kernel
private theorem c5 : checkT6 8 8 9 false true false false true false = false := by decide +kernel
private theorem c6 : checkT6 8 8 9 false true false false true true = false := by decide +kernel
private theorem c7 : checkT6 8 8 9 false true false true false false = false := by decide +kernel
private theorem c8 : checkT7 8 8 9 false true false true false true false = false := by decide +kernel
private theorem c9 : checkT7 8 8 9 false true false true false true true = false := by decide +kernel
private theorem c10 : checkT7 8 8 9 false true false true true false false = false := by decide +kernel
private theorem c11 : checkT7 8 8 9 false true false true true false true = false := by decide +kernel
private theorem c12 : checkT7 8 8 9 false true false true true true false = false := by decide +kernel
private theorem c13 : checkT7 8 8 9 false true false true true true true = false := by decide +kernel
private theorem c14 : checkT5 8 8 9 true false false false false = false := by decide +kernel
private theorem c15 : checkT6 8 8 9 true false false false true false = false := by decide +kernel
private theorem c16 : checkT6 8 8 9 true false false false true true = false := by decide +kernel
private theorem c17 : checkT6 8 8 9 true false false true false false = false := by decide +kernel
private theorem c18 : checkT7 8 8 9 true false false true false true false = false := by decide +kernel
private theorem c19 : checkT7 8 8 9 true false false true false true true = false := by decide +kernel
private theorem c20 : checkT7 8 8 9 true false false true true false false = false := by decide +kernel
private theorem c21 : checkT7 8 8 9 true false false true true false true = false := by decide +kernel
private theorem c22 : checkT7 8 8 9 true false false true true true false = false := by decide +kernel
private theorem c23 : checkT7 8 8 9 true false false true true true true = false := by decide +kernel
private theorem c24 : checkT7 8 8 9 true true false false false false false = false := by decide +kernel
private theorem c25 : checkT7 8 8 9 true true false false false false true = false := by decide +kernel
private theorem c26 : checkT7 8 8 9 true true false false false true false = false := by decide +kernel
private theorem c27 : checkT7 8 8 9 true true false false false true true = false := by decide +kernel
private theorem c28 : checkT7 8 8 9 true true false false true false false = false := by decide +kernel
private theorem c29 : checkT7 8 8 9 true true false false true false true = false := by decide +kernel
private theorem c30 : checkT7 8 8 9 true true false false true true false = false := by decide +kernel
private theorem c31 : checkT7 8 8 9 true true false false true true true = false := by decide +kernel
private theorem c32 : checkT7 8 8 9 true true false true false false false = false := by decide +kernel
private theorem c33 : checkT7 8 8 9 true true false true false false true = false := by decide +kernel
private theorem c34 : checkT7 8 8 9 true true false true false true false = false := by decide +kernel
private theorem c35 : checkT7 8 8 9 true true false true false true true = false := by decide +kernel
private theorem c36 : checkT7 8 8 9 true true false true true false false = false := by decide +kernel
private theorem c37 : checkT7 8 8 9 true true false true true false true = false := by decide +kernel
private theorem c38 : checkT7 8 8 9 true true false true true true false = false := by decide +kernel
private theorem c39 : checkT7 8 8 9 true true false true true true true = false := by decide +kernel
private theorem c40 : checkT4 8 8 11 false false false false = false := by decide +kernel
private theorem c41 : checkT5 8 8 11 false false false true false = false := by decide +kernel
private theorem c42 : checkT7 8 8 11 false false false true true false false = false := by decide +kernel
private theorem c43 : checkT7 8 8 11 false false false true true false true = false := by decide +kernel
private theorem c44 : checkT5 8 8 11 false true false false false = false := by decide +kernel
private theorem c45 : checkT7 8 8 11 false true false false true false false = false := by decide +kernel
private theorem c46 : checkT7 8 8 11 false true false false true false true = false := by decide +kernel
private theorem c47 : checkT7 8 8 11 false true false true false false false = false := by decide +kernel
private theorem c48 : checkT7 8 8 11 false true false true false false true = false := by decide +kernel
private theorem c49 : checkT7 8 8 11 false true false true true false false = false := by decide +kernel
private theorem c50 : checkT7 8 8 11 false true false true true false true = false := by decide +kernel
private theorem c51 : checkT4 8 9 10 false false false false = false := by decide +kernel
private theorem c52 : checkT5 8 9 10 false false false true false = false := by decide +kernel
private theorem c53 : checkT7 8 9 10 false false false true true false false = false := by decide +kernel
private theorem c54 : checkT7 8 9 10 false false false true true false true = false := by decide +kernel
private theorem c55 : checkT5 8 9 10 false true false false false = false := by decide +kernel
private theorem c56 : checkT7 8 9 10 false true false false true false false = false := by decide +kernel
private theorem c57 : checkT7 8 9 10 false true false false true false true = false := by decide +kernel
private theorem c58 : checkT7 8 9 10 false true false true false false false = false := by decide +kernel
private theorem c59 : checkT7 8 9 10 false true false true false false true = false := by decide +kernel
private theorem c60 : checkT7 8 9 10 false true false true true false false = false := by decide +kernel
private theorem c61 : checkT7 8 9 10 false true false true true false true = false := by decide +kernel
private theorem c62 : checkT5 8 9 10 true false false false false = false := by decide +kernel
private theorem c63 : checkT7 8 9 10 true false false false true false false = false := by decide +kernel
private theorem c64 : checkT7 8 9 10 true false false false true false true = false := by decide +kernel
private theorem c65 : checkT7 8 9 10 true false false true false false false = false := by decide +kernel
private theorem c66 : checkT7 8 9 10 true false false true false false true = false := by decide +kernel
private theorem c67 : checkT7 8 9 10 true false false true true false false = false := by decide +kernel
private theorem c68 : checkT7 8 9 10 true false false true true false true = false := by decide +kernel
private theorem c69 : checkT7 8 9 10 true true false false false false false = false := by decide +kernel
private theorem c70 : checkT7 8 9 10 true true false false false false true = false := by decide +kernel
private theorem c71 : checkT7 8 9 10 true true false false true false false = false := by decide +kernel
private theorem c72 : checkT7 8 9 10 true true false false true false true = false := by decide +kernel
private theorem c73 : checkT7 8 9 10 true true false true false false false = false := by decide +kernel
private theorem c74 : checkT7 8 9 10 true true false true false false true = false := by decide +kernel
private theorem c75 : checkT7 8 9 10 true true false true true false false = false := by decide +kernel
private theorem c76 : checkT7 8 9 10 true true false true true false true = false := by decide +kernel
private theorem c77 : checkT4 8 12 11 false false false false = false := by decide +kernel
private theorem c78 : checkT5 8 12 11 false false false true false = false := by decide +kernel
private theorem c79 : checkT7 8 12 11 false false false true true false false = false := by decide +kernel
private theorem c80 : checkT7 8 12 11 false false false true true false true = false := by decide +kernel
private theorem c81 : checkT5 8 12 11 false true false false false = false := by decide +kernel
private theorem c82 : checkT7 8 12 11 false true false false true false false = false := by decide +kernel
private theorem c83 : checkT7 8 12 11 false true false false true false true = false := by decide +kernel
private theorem c84 : checkT7 8 12 11 false true false true false false false = false := by decide +kernel
private theorem c85 : checkT7 8 12 11 false true false true false false true = false := by decide +kernel
private theorem c86 : checkT7 8 12 11 false true false true true false false = false := by decide +kernel
private theorem c87 : checkT7 8 12 11 false true false true true false true = false := by decide +kernel
private theorem c88 : checkT2 10 12 19 false false = false := by decide +kernel
private theorem c89 : checkT3 10 12 19 false true false = false := by decide +kernel
private theorem c90 : checkT5 10 12 19 false true true false false = false := by decide +kernel
private theorem c91 : checkT5 10 12 19 false true true false true = false := by decide +kernel
private theorem c92 : checkT1 10 13 18 false = false := by decide +kernel
private theorem c93 : checkT4 10 13 18 true false false false = false := by decide +kernel
private theorem c94 : checkT4 10 13 18 true false false true = false := by decide +kernel
private theorem c95 : checkT0 10 13 19 = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4 := by
  have ht_0 : checkT0 8 8 9 = false := (c0F rfl (c1F rfl (c2T rfl (c3F rfl c0 (c4F rfl c1 (c5F rfl c2 c3)))) (c2T rfl (c3F rfl (c4F rfl c4 (c5F rfl c5 c6)) (c4F rfl (c5F rfl c7 (c6F rfl c8 c9)) (c5F rfl (c6F rfl c10 c11) (c6F rfl c12 c13)))))) (c1F rfl (c2T rfl (c3F rfl (c4F rfl c14 (c5F rfl c15 c16)) (c4F rfl (c5F rfl c17 (c6F rfl c18 c19)) (c5F rfl (c6F rfl c20 c21) (c6F rfl c22 c23))))) (c2T rfl (c3F rfl (c4F rfl (c5F rfl (c6F rfl c24 c25) (c6F rfl c26 c27)) (c5F rfl (c6F rfl c28 c29) (c6F rfl c30 c31))) (c4F rfl (c5F rfl (c6F rfl c32 c33) (c6F rfl c34 c35)) (c5F rfl (c6F rfl c36 c37) (c6F rfl c38 c39)))))))
  have ht_1 : checkT0 8 8 11 = false := (c0T rfl (c1F rfl (c2T rfl (c3F rfl c40 (c4F rfl c41 (c5T rfl (c6F rfl c42 c43))))) (c2T rfl (c3F rfl (c4F rfl c44 (c5T rfl (c6F rfl c45 c46))) (c4F rfl (c5T rfl (c6F rfl c47 c48)) (c5T rfl (c6F rfl c49 c50)))))))
  have ht_2 : checkT0 8 9 10 = false := (c0F rfl (c1F rfl (c2T rfl (c3F rfl c51 (c4F rfl c52 (c5T rfl (c6F rfl c53 c54))))) (c2T rfl (c3F rfl (c4F rfl c55 (c5T rfl (c6F rfl c56 c57))) (c4F rfl (c5T rfl (c6F rfl c58 c59)) (c5T rfl (c6F rfl c60 c61)))))) (c1F rfl (c2T rfl (c3F rfl (c4F rfl c62 (c5T rfl (c6F rfl c63 c64))) (c4F rfl (c5T rfl (c6F rfl c65 c66)) (c5T rfl (c6F rfl c67 c68))))) (c2T rfl (c3F rfl (c4F rfl (c5T rfl (c6F rfl c69 c70)) (c5T rfl (c6F rfl c71 c72))) (c4F rfl (c5T rfl (c6F rfl c73 c74)) (c5T rfl (c6F rfl c75 c76)))))))
  have ht_3 : checkT0 8 12 11 = false := (c0T rfl (c1F rfl (c2T rfl (c3F rfl c77 (c4F rfl c78 (c5T rfl (c6F rfl c79 c80))))) (c2T rfl (c3F rfl (c4F rfl c81 (c5T rfl (c6F rfl c82 c83))) (c4F rfl (c5T rfl (c6F rfl c84 c85)) (c5T rfl (c6F rfl c86 c87)))))))
  have ht_4 : checkT0 10 12 19 = false := (c0T rfl (c1F rfl c88 (c2F rfl c89 (c3T rfl (c4F rfl c90 c91)))))
  have ht_5 : checkT0 10 13 18 = false := (c0F rfl c92 (c1T rfl (c2T rfl (c3F rfl c93 c94))))
  have ht_6 : checkT0 10 13 19 = false := c95
  simp only [OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4, OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.subT4, List.all_cons, List.all_nil, Bool.and_true, checkTripleNy, ht_0, ht_1, ht_2, ht_3, ht_4, ht_5, ht_6]
  rfl
