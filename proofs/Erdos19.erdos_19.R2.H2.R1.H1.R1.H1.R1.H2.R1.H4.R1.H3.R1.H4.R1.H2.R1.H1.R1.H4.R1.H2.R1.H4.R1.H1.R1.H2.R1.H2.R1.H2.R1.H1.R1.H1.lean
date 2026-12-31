import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1. -/
open private checkTripleNy
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.subT1 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

open A0Ny23Decide

private theorem c0 : checkT1 0 0 8 false = false := by decide +kernel
private theorem c1 : checkT2 0 0 8 true false = false := by decide +kernel
private theorem c2 : checkT2 0 0 8 true true = false := by decide +kernel
private theorem c3 : checkT2 0 0 11 false false = false := by decide +kernel
private theorem c4 : checkT2 0 0 11 false true = false := by decide +kernel
private theorem c5 : checkT2 0 1 8 false false = false := by decide +kernel
private theorem c6 : checkT3 0 1 8 false true false = false := by decide +kernel
private theorem c7 : checkT3 0 1 8 false true true = false := by decide +kernel
private theorem c8 : checkT3 0 1 8 true false false = false := by decide +kernel
private theorem c9 : checkT3 0 1 8 true false true = false := by decide +kernel
private theorem c10 : checkT4 0 1 8 true true false false = false := by decide +kernel
private theorem c11 : checkT5 0 1 8 true true false true false = false := by decide +kernel
private theorem c12 : checkT6 0 1 8 true true false true true false = false := by decide +kernel
private theorem c13 : checkT6 0 1 8 true true false true true true = false := by decide +kernel
private theorem c14 : checkT4 0 1 8 true true true false = false := by decide +kernel
private theorem c15 : checkT5 0 1 8 true true true true false = false := by decide +kernel
private theorem c16 : checkT6 0 1 8 true true true true true false = false := by decide +kernel
private theorem c17 : checkT7 0 1 8 true true true true true true false = false := by decide +kernel
private theorem c18 : checkT7 0 1 8 true true true true true true true = false := by decide +kernel
private theorem c19 : checkT2 0 8 10 false false = false := by decide +kernel
private theorem c20 : checkT3 0 8 10 false true false = false := by decide +kernel
private theorem c21 : checkT4 0 8 10 false true true false = false := by decide +kernel
private theorem c22 : checkT5 0 8 10 false true true true false = false := by decide +kernel
private theorem c23 : checkT5 0 8 10 false true true true true = false := by decide +kernel
private theorem c24 : checkT3 0 8 10 true false false = false := by decide +kernel
private theorem c25 : checkT4 0 8 10 true false true false = false := by decide +kernel
private theorem c26 : checkT5 0 8 10 true false true true false = false := by decide +kernel
private theorem c27 : checkT7 0 8 10 true false true true true false false = false := by decide +kernel
private theorem c28 : checkT7 0 8 10 true false true true true false true = false := by decide +kernel
private theorem c29 : checkT5 0 8 10 true true false false false = false := by decide +kernel
private theorem c30 : checkT5 0 8 10 true true false false true = false := by decide +kernel
private theorem c31 : checkT5 0 8 10 true true false true false = false := by decide +kernel
private theorem c32 : checkT7 0 8 10 true true false true true false false = false := by decide +kernel
private theorem c33 : checkT7 0 8 10 true true false true true false true = false := by decide +kernel
private theorem c34 : checkT5 0 8 10 true true true false false = false := by decide +kernel
private theorem c35 : checkT7 0 8 10 true true true false true false false = false := by decide +kernel
private theorem c36 : checkT7 0 8 10 true true true false true false true = false := by decide +kernel
private theorem c37 : checkT5 0 8 10 true true true true false = false := by decide +kernel
private theorem c38 : checkT7 0 8 10 true true true true true false false = false := by decide +kernel
private theorem c39 : checkT7 0 8 10 true true true true true false true = false := by decide +kernel
private theorem c40 : checkT2 0 8 11 false false = false := by decide +kernel
private theorem c41 : checkT4 0 8 11 false true false false = false := by decide +kernel
private theorem c42 : checkT5 0 8 11 false true false true false = false := by decide +kernel
private theorem c43 : checkT7 0 8 11 false true false true true false false = false := by decide +kernel
private theorem c44 : checkT7 0 8 11 false true false true true false true = false := by decide +kernel
private theorem c45 : checkT2 0 12 19 false false = false := by decide +kernel
private theorem c46 : checkT3 0 12 19 false true false = false := by decide +kernel
private theorem c47 : checkT5 0 12 19 false true true false false = false := by decide +kernel
private theorem c48 : checkT6 0 12 19 false true true false true false = false := by decide +kernel
private theorem c49 : checkT6 0 12 19 false true true false true true = false := by decide +kernel
private theorem c50 : checkT3 2 1 8 false false false = false := by decide +kernel
private theorem c51 : checkT4 2 1 8 false false true false = false := by decide +kernel
private theorem c52 : checkT5 2 1 8 false false true true false = false := by decide +kernel
private theorem c53 : checkT6 2 1 8 false false true true true false = false := by decide +kernel
private theorem c54 : checkT6 2 1 8 false false true true true true = false := by decide +kernel
private theorem c55 : checkT4 2 1 8 false true false false = false := by decide +kernel
private theorem c56 : checkT5 2 1 8 false true false true false = false := by decide +kernel
private theorem c57 : checkT6 2 1 8 false true false true true false = false := by decide +kernel
private theorem c58 : checkT7 2 1 8 false true false true true true false = false := by decide +kernel
private theorem c59 : checkT7 2 1 8 false true false true true true true = false := by decide +kernel
private theorem c60 : checkT5 2 1 8 false true true false false = false := by decide +kernel
private theorem c61 : checkT6 2 1 8 false true true false true false = false := by decide +kernel
private theorem c62 : checkT6 2 1 8 false true true false true true = false := by decide +kernel
private theorem c63 : checkT5 2 1 8 false true true true false = false := by decide +kernel
private theorem c64 : checkT6 2 1 8 false true true true true false = false := by decide +kernel
private theorem c65 : checkT7 2 1 8 false true true true true true false = false := by decide +kernel
private theorem c66 : checkT7 2 1 8 false true true true true true true = false := by decide +kernel
private theorem c67 : checkT4 2 1 8 true false false false = false := by decide +kernel
private theorem c68 : checkT5 2 1 8 true false false true false = false := by decide +kernel
private theorem c69 : checkT6 2 1 8 true false false true true false = false := by decide +kernel
private theorem c70 : checkT7 2 1 8 true false false true true true false = false := by decide +kernel
private theorem c71 : checkT7 2 1 8 true false false true true true true = false := by decide +kernel
private theorem c72 : checkT5 2 1 8 true false true false false = false := by decide +kernel
private theorem c73 : checkT6 2 1 8 true false true false true false = false := by decide +kernel
private theorem c74 : checkT6 2 1 8 true false true false true true = false := by decide +kernel
private theorem c75 : checkT5 2 1 8 true false true true false = false := by decide +kernel
private theorem c76 : checkT7 2 1 8 true false true true true false false = false := by decide +kernel
private theorem c77 : checkT7 2 1 8 true false true true true false true = false := by decide +kernel
private theorem c78 : checkT7 2 1 8 true false true true true true false = false := by decide +kernel
private theorem c79 : checkT7 2 1 8 true false true true true true true = false := by decide +kernel
private theorem c80 : checkT5 2 1 8 true true false false false = false := by decide +kernel
private theorem c81 : checkT6 2 1 8 true true false false true false = false := by decide +kernel
private theorem c82 : checkT7 2 1 8 true true false false true true false = false := by decide +kernel
private theorem c83 : checkT7 2 1 8 true true false false true true true = false := by decide +kernel
private theorem c84 : checkT6 2 1 8 true true false true false false = false := by decide +kernel
private theorem c85 : checkT7 2 1 8 true true false true false true false = false := by decide +kernel
private theorem c86 : checkT7 2 1 8 true true false true false true true = false := by decide +kernel
private theorem c87 : checkT7 2 1 8 true true false true true false false = false := by decide +kernel
private theorem c88 : checkT7 2 1 8 true true false true true false true = false := by decide +kernel
private theorem c89 : checkT7 2 1 8 true true false true true true false = false := by decide +kernel
private theorem c90 : checkT7 2 1 8 true true false true true true true = false := by decide +kernel
private theorem c91 : checkT6 2 1 8 true true true false false false = false := by decide +kernel
private theorem c92 : checkT6 2 1 8 true true true false false true = false := by decide +kernel
private theorem c93 : checkT7 2 1 8 true true true false true false false = false := by decide +kernel
private theorem c94 : checkT7 2 1 8 true true true false true false true = false := by decide +kernel
private theorem c95 : checkT7 2 1 8 true true true false true true false = false := by decide +kernel
private theorem c96 : checkT7 2 1 8 true true true false true true true = false := by decide +kernel
private theorem c97 : checkT6 2 1 8 true true true true false false = false := by decide +kernel
private theorem c98 : checkT7 2 1 8 true true true true false true false = false := by decide +kernel
private theorem c99 : checkT7 2 1 8 true true true true false true true = false := by decide +kernel
private theorem c100 : checkT7 2 1 8 true true true true true false false = false := by decide +kernel
private theorem c101 : checkT7 2 1 8 true true true true true false true = false := by decide +kernel
private theorem c102 : checkT7 2 1 8 true true true true true true false = false := by decide +kernel
private theorem c103 : checkT7 2 1 8 true true true true true true true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  have ht_0 : checkT0 0 0 8 = false := (c0F rfl c0 (c1F rfl c1 c2))
  have ht_1 : checkT0 0 0 11 = false := (c0T rfl (c1F rfl c3 c4))
  have ht_2 : checkT0 0 1 8 = false := (c0F rfl (c1F rfl c5 (c2F rfl c6 c7)) (c1F rfl (c2F rfl c8 c9) (c2F rfl (c3F rfl c10 (c4F rfl c11 (c5F rfl c12 c13))) (c3F rfl c14 (c4F rfl c15 (c5F rfl c16 (c6F rfl c17 c18)))))))
  have ht_3 : checkT0 0 8 10 = false := (c0F rfl (c1F rfl c19 (c2F rfl c20 (c3F rfl c21 (c4F rfl c22 c23)))) (c1F rfl (c2F rfl c24 (c3F rfl c25 (c4F rfl c26 (c5T rfl (c6F rfl c27 c28))))) (c2F rfl (c3F rfl (c4F rfl c29 c30) (c4F rfl c31 (c5T rfl (c6F rfl c32 c33)))) (c3F rfl (c4F rfl c34 (c5T rfl (c6F rfl c35 c36))) (c4F rfl c37 (c5T rfl (c6F rfl c38 c39)))))))
  have ht_4 : checkT0 0 8 11 = false := (c0T rfl (c1F rfl c40 (c2T rfl (c3F rfl c41 (c4F rfl c42 (c5T rfl (c6F rfl c43 c44)))))))
  have ht_5 : checkT0 0 12 19 = false := (c0T rfl (c1F rfl c45 (c2F rfl c46 (c3T rfl (c4F rfl c47 (c5F rfl c48 c49))))))
  have ht_6 : checkT0 2 1 8 = false := (c0F rfl (c1F rfl (c2F rfl c50 (c3F rfl c51 (c4F rfl c52 (c5F rfl c53 c54)))) (c2F rfl (c3F rfl c55 (c4F rfl c56 (c5F rfl c57 (c6F rfl c58 c59)))) (c3F rfl (c4F rfl c60 (c5F rfl c61 c62)) (c4F rfl c63 (c5F rfl c64 (c6F rfl c65 c66)))))) (c1F rfl (c2F rfl (c3F rfl c67 (c4F rfl c68 (c5F rfl c69 (c6F rfl c70 c71)))) (c3F rfl (c4F rfl c72 (c5F rfl c73 c74)) (c4F rfl c75 (c5F rfl (c6F rfl c76 c77) (c6F rfl c78 c79))))) (c2F rfl (c3F rfl (c4F rfl c80 (c5F rfl c81 (c6F rfl c82 c83))) (c4F rfl (c5F rfl c84 (c6F rfl c85 c86)) (c5F rfl (c6F rfl c87 c88) (c6F rfl c89 c90)))) (c3F rfl (c4F rfl (c5F rfl c91 c92) (c5F rfl (c6F rfl c93 c94) (c6F rfl c95 c96))) (c4F rfl (c5F rfl c97 (c6F rfl c98 c99)) (c5F rfl (c6F rfl c100 c101) (c6F rfl c102 c103)))))))
  simp only [OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1, OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.subT1, List.all_cons, List.all_nil, Bool.and_true, checkTripleNy, ht_0, ht_1, ht_2, ht_3, ht_4, ht_5, ht_6]
  rfl
