import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4. -/
open private checkTripleNy
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.subT4 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

open A0Ny23Decide

private theorem c0 : checkT4 8 12 10 false false false false = false := by decide +kernel
private theorem c1 : checkT4 8 12 10 false false false true = false := by decide +kernel
private theorem c2 : checkT4 8 12 10 false false true false = false := by decide +kernel
private theorem c3 : checkT5 8 12 10 false false true true false = false := by decide +kernel
private theorem c4 : checkT7 8 12 10 false false true true true false false = false := by decide +kernel
private theorem c5 : checkT7 8 12 10 false false true true true false true = false := by decide +kernel
private theorem c6 : checkT5 8 12 10 false true false false false = false := by decide +kernel
private theorem c7 : checkT5 8 12 10 false true false false true = false := by decide +kernel
private theorem c8 : checkT5 8 12 10 false true false true false = false := by decide +kernel
private theorem c9 : checkT7 8 12 10 false true false true true false false = false := by decide +kernel
private theorem c10 : checkT7 8 12 10 false true false true true false true = false := by decide +kernel
private theorem c11 : checkT5 8 12 10 false true true false false = false := by decide +kernel
private theorem c12 : checkT7 8 12 10 false true true false true false false = false := by decide +kernel
private theorem c13 : checkT7 8 12 10 false true true false true false true = false := by decide +kernel
private theorem c14 : checkT5 8 12 10 false true true true false = false := by decide +kernel
private theorem c15 : checkT7 8 12 10 false true true true true false false = false := by decide +kernel
private theorem c16 : checkT7 8 12 10 false true true true true false true = false := by decide +kernel
private theorem c17 : checkT5 8 12 10 true false false false false = false := by decide +kernel
private theorem c18 : checkT5 8 12 10 true false false false true = false := by decide +kernel
private theorem c19 : checkT5 8 12 10 true false false true false = false := by decide +kernel
private theorem c20 : checkT7 8 12 10 true false false true true false false = false := by decide +kernel
private theorem c21 : checkT7 8 12 10 true false false true true false true = false := by decide +kernel
private theorem c22 : checkT5 8 12 10 true false true false false = false := by decide +kernel
private theorem c23 : checkT7 8 12 10 true false true false true false false = false := by decide +kernel
private theorem c24 : checkT7 8 12 10 true false true false true false true = false := by decide +kernel
private theorem c25 : checkT7 8 12 10 true false true true false false false = false := by decide +kernel
private theorem c26 : checkT7 8 12 10 true false true true false false true = false := by decide +kernel
private theorem c27 : checkT7 8 12 10 true false true true true false false = false := by decide +kernel
private theorem c28 : checkT7 8 12 10 true false true true true false true = false := by decide +kernel
private theorem c29 : checkT7 8 12 10 true true false false false false false = false := by decide +kernel
private theorem c30 : checkT7 8 12 10 true true false false false false true = false := by decide +kernel
private theorem c31 : checkT7 8 12 10 true true false false true false false = false := by decide +kernel
private theorem c32 : checkT7 8 12 10 true true false false true false true = false := by decide +kernel
private theorem c33 : checkT7 8 12 10 true true false true false false false = false := by decide +kernel
private theorem c34 : checkT7 8 12 10 true true false true false false true = false := by decide +kernel
private theorem c35 : checkT7 8 12 10 true true false true true false false = false := by decide +kernel
private theorem c36 : checkT7 8 12 10 true true false true true false true = false := by decide +kernel
private theorem c37 : checkT7 8 12 10 true true true false false false false = false := by decide +kernel
private theorem c38 : checkT7 8 12 10 true true true false false false true = false := by decide +kernel
private theorem c39 : checkT7 8 12 10 true true true false true false false = false := by decide +kernel
private theorem c40 : checkT7 8 12 10 true true true false true false true = false := by decide +kernel
private theorem c41 : checkT7 8 12 10 true true true true false false false = false := by decide +kernel
private theorem c42 : checkT7 8 12 10 true true true true false false true = false := by decide +kernel
private theorem c43 : checkT7 8 12 10 true true true true true false false = false := by decide +kernel
private theorem c44 : checkT7 8 12 10 true true true true true false true = false := by decide +kernel
private theorem c45 : checkT3 8 12 19 false false false = false := by decide +kernel
private theorem c46 : checkT3 8 12 19 false false true = false := by decide +kernel
private theorem c47 : checkT5 8 12 19 false true false false false = false := by decide +kernel
private theorem c48 : checkT6 8 12 19 false true false false true false = false := by decide +kernel
private theorem c49 : checkT6 8 12 19 false true false false true true = false := by decide +kernel
private theorem c50 : checkT5 8 12 19 false true true false false = false := by decide +kernel
private theorem c51 : checkT6 8 12 19 false true true false true false = false := by decide +kernel
private theorem c52 : checkT7 8 12 19 false true true false true true false = false := by decide +kernel
private theorem c53 : checkT4 8 13 18 false false false false = false := by decide +kernel
private theorem c54 : checkT4 8 13 18 false false false true = false := by decide +kernel
private theorem c55 : checkT5 8 13 18 true false false false false = false := by decide +kernel
private theorem c56 : checkT6 8 13 18 true false false false true false = false := by decide +kernel
private theorem c57 : checkT6 8 13 18 true false false false true true = false := by decide +kernel
private theorem c58 : checkT5 8 13 18 true false false true false = false := by decide +kernel
private theorem c59 : checkT7 8 13 18 true false false true true false false = false := by decide +kernel
private theorem c60 : checkT7 8 13 18 true false false true true true false = false := by decide +kernel
private theorem c61 : checkT3 8 17 18 false false false = false := by decide +kernel
private theorem c62 : checkT5 8 17 18 false false true false false = false := by decide +kernel
private theorem c63 : checkT6 8 17 18 false false true false true false = false := by decide +kernel
private theorem c64 : checkT6 8 17 18 false false true false true true = false := by decide +kernel
private theorem c65 : checkT5 8 17 18 false true false false false = false := by decide +kernel
private theorem c66 : checkT6 8 17 18 false true false false true false = false := by decide +kernel
private theorem c67 : checkT7 8 17 18 false true false false true true false = false := by decide +kernel
private theorem c68 : checkT6 8 17 18 false true true false false false = false := by decide +kernel
private theorem c69 : checkT6 8 17 18 false true true false false true = false := by decide +kernel
private theorem c70 : checkT7 8 17 18 false true true false true false false = false := by decide +kernel
private theorem c71 : checkT7 8 17 18 false true true false true true false = false := by decide +kernel
private theorem c72 : checkT5 8 17 18 true false false false false = false := by decide +kernel
private theorem c73 : checkT6 8 17 18 true false false false true false = false := by decide +kernel
private theorem c74 : checkT6 8 17 18 true false false false true true = false := by decide +kernel
private theorem c75 : checkT6 8 17 18 true false true false false false = false := by decide +kernel
private theorem c76 : checkT6 8 17 18 true false true false false true = false := by decide +kernel
private theorem c77 : checkT7 8 17 18 true false true false true false false = false := by decide +kernel
private theorem c78 : checkT7 8 17 18 true false true false true true false = false := by decide +kernel
private theorem c79 : checkT6 8 17 18 true true false false false false = false := by decide +kernel
private theorem c80 : checkT7 8 17 18 true true false false false true false = false := by decide +kernel
private theorem c81 : checkT7 8 17 18 true true false false true false false = false := by decide +kernel
private theorem c82 : checkT7 8 17 18 true true false false true true false = false := by decide +kernel
private theorem c83 : checkT6 8 17 18 true true true false false false = false := by decide +kernel
private theorem c84 : checkT7 8 17 18 true true true false false true false = false := by decide +kernel
private theorem c85 : checkT7 8 17 18 true true true false true false false = false := by decide +kernel
private theorem c86 : checkT7 8 17 18 true true true false true true false = false := by decide +kernel
private theorem c87 : checkT5 10 9 17 false false false false false = false := by decide +kernel
private theorem c88 : checkT7 10 9 17 false false false false true false false = false := by decide +kernel
private theorem c89 : checkT7 10 9 17 false false false false true false true = false := by decide +kernel
private theorem c90 : checkT5 10 9 17 false true false false false = false := by decide +kernel
private theorem c91 : checkT7 10 9 17 false true false false true false false = false := by decide +kernel
private theorem c92 : checkT7 10 9 17 false true false false true false true = false := by decide +kernel
private theorem c93 : checkT5 10 9 17 true false false false false = false := by decide +kernel
private theorem c94 : checkT7 10 9 17 true false false false true false false = false := by decide +kernel
private theorem c95 : checkT7 10 9 17 true false false false true false true = false := by decide +kernel
private theorem c96 : checkT7 10 9 17 true true false false false false false = false := by decide +kernel
private theorem c97 : checkT7 10 9 17 true true false false false false true = false := by decide +kernel
private theorem c98 : checkT7 10 9 17 true true false false true false false = false := by decide +kernel
private theorem c99 : checkT7 10 9 17 true true false false true false true = false := by decide +kernel
private theorem c100 : checkT1 10 13 17 false = false := by decide +kernel
private theorem c101 : checkT5 10 13 17 true false false false false = false := by decide +kernel
private theorem c102 : checkT7 10 13 17 true false false false true false false = false := by decide +kernel
private theorem c103 : checkT7 10 13 17 true false false false true false true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4 := by
  have ht_0 : checkT0 8 12 10 = false := (c0F rfl (c1F rfl (c2F rfl (c3F rfl c0 c1) (c3F rfl c2 (c4F rfl c3 (c5T rfl (c6F rfl c4 c5))))) (c2F rfl (c3F rfl (c4F rfl c6 c7) (c4F rfl c8 (c5T rfl (c6F rfl c9 c10)))) (c3F rfl (c4F rfl c11 (c5T rfl (c6F rfl c12 c13))) (c4F rfl c14 (c5T rfl (c6F rfl c15 c16)))))) (c1F rfl (c2F rfl (c3F rfl (c4F rfl c17 c18) (c4F rfl c19 (c5T rfl (c6F rfl c20 c21)))) (c3F rfl (c4F rfl c22 (c5T rfl (c6F rfl c23 c24))) (c4F rfl (c5T rfl (c6F rfl c25 c26)) (c5T rfl (c6F rfl c27 c28))))) (c2F rfl (c3F rfl (c4F rfl (c5T rfl (c6F rfl c29 c30)) (c5T rfl (c6F rfl c31 c32))) (c4F rfl (c5T rfl (c6F rfl c33 c34)) (c5T rfl (c6F rfl c35 c36)))) (c3F rfl (c4F rfl (c5T rfl (c6F rfl c37 c38)) (c5T rfl (c6F rfl c39 c40))) (c4F rfl (c5T rfl (c6F rfl c41 c42)) (c5T rfl (c6F rfl c43 c44)))))))
  have ht_1 : checkT0 8 12 19 = false := (c0T rfl (c1F rfl (c2F rfl c45 c46) (c2F rfl (c3T rfl (c4F rfl c47 (c5F rfl c48 c49))) (c3T rfl (c4F rfl c50 (c5F rfl c51 (c6T rfl c52)))))))
  have ht_2 : checkT0 8 13 18 = false := (c0F rfl (c1T rfl (c2T rfl (c3F rfl c53 c54))) (c1T rfl (c2T rfl (c3F rfl (c4F rfl c55 (c5F rfl c56 c57)) (c4F rfl c58 (c5F rfl (c6T rfl c59) (c6T rfl c60)))))))
  have ht_3 : checkT0 8 17 18 = false := (c0F rfl (c1F rfl (c2F rfl c61 (c3T rfl (c4F rfl c62 (c5F rfl c63 c64)))) (c2F rfl (c3T rfl (c4F rfl c65 (c5F rfl c66 (c6T rfl c67)))) (c3T rfl (c4F rfl (c5F rfl c68 c69) (c5F rfl (c6T rfl c70) (c6T rfl c71)))))) (c1F rfl (c2F rfl (c3T rfl (c4F rfl c72 (c5F rfl c73 c74))) (c3T rfl (c4F rfl (c5F rfl c75 c76) (c5F rfl (c6T rfl c77) (c6T rfl c78))))) (c2F rfl (c3T rfl (c4F rfl (c5F rfl c79 (c6T rfl c80)) (c5F rfl (c6T rfl c81) (c6T rfl c82)))) (c3T rfl (c4F rfl (c5F rfl c83 (c6T rfl c84)) (c5F rfl (c6T rfl c85) (c6T rfl c86)))))))
  have ht_4 : checkT0 10 9 17 = false := (c0F rfl (c1F rfl (c2T rfl (c3T rfl (c4F rfl c87 (c5T rfl (c6F rfl c88 c89))))) (c2T rfl (c3T rfl (c4F rfl c90 (c5T rfl (c6F rfl c91 c92)))))) (c1F rfl (c2T rfl (c3T rfl (c4F rfl c93 (c5T rfl (c6F rfl c94 c95))))) (c2T rfl (c3T rfl (c4F rfl (c5T rfl (c6F rfl c96 c97)) (c5T rfl (c6F rfl c98 c99)))))))
  have ht_5 : checkT0 10 13 17 = false := (c0F rfl c100 (c1T rfl (c2T rfl (c3T rfl (c4F rfl c101 (c5T rfl (c6F rfl c102 c103)))))))
  simp only [OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4, OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.subT4, List.all_cons, List.all_nil, Bool.and_true, checkTripleNy, ht_0, ht_1, ht_2, ht_3, ht_4, ht_5]
  rfl
