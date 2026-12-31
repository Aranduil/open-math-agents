import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3 (103 decide+kernel calls). -/
open private checkTripleE0
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.subT3 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

open A0E0Decide

private theorem c0 : checkT4 6 8 9 false false false false = false := by decide +kernel
private theorem c1 : checkT6 6 8 9 false false false true false false = false := by decide +kernel
private theorem c2 : checkT7 6 8 9 false false false true false true false = false := by decide +kernel
private theorem c3 : checkT7 6 8 9 false false false true false true true = false := by decide +kernel
private theorem c4 : checkT6 6 8 9 false true false false false false = false := by decide +kernel
private theorem c5 : checkT7 6 8 9 false true false false false true false = false := by decide +kernel
private theorem c6 : checkT7 6 8 9 false true false false false true true = false := by decide +kernel
private theorem c7 : checkT7 6 8 9 false true false true false false false = false := by decide +kernel
private theorem c8 : checkT7 6 8 9 false true false true false false true = false := by decide +kernel
private theorem c9 : checkT7 6 8 9 false true false true false true false = false := by decide +kernel
private theorem c10 : checkT7 6 8 9 false true false true false true true = false := by decide +kernel
private theorem c11 : checkT6 6 8 9 true false false false false false = false := by decide +kernel
private theorem c12 : checkT7 6 8 9 true false false false false true false = false := by decide +kernel
private theorem c13 : checkT7 6 8 9 true false false false false true true = false := by decide +kernel
private theorem c14 : checkT7 6 8 9 true false false true false false false = false := by decide +kernel
private theorem c15 : checkT7 6 8 9 true false false true false false true = false := by decide +kernel
private theorem c16 : checkT7 6 8 9 true false false true false true false = false := by decide +kernel
private theorem c17 : checkT7 6 8 9 true false false true false true true = false := by decide +kernel
private theorem c18 : checkT7 6 8 9 true true false false false false false = false := by decide +kernel
private theorem c19 : checkT7 6 8 9 true true false false false false true = false := by decide +kernel
private theorem c20 : checkT7 6 8 9 true true false false false true false = false := by decide +kernel
private theorem c21 : checkT7 6 8 9 true true false false false true true = false := by decide +kernel
private theorem c22 : checkT7 6 8 9 true true false true false false false = false := by decide +kernel
private theorem c23 : checkT7 6 8 9 true true false true false false true = false := by decide +kernel
private theorem c24 : checkT7 6 8 9 true true false true false true false = false := by decide +kernel
private theorem c25 : checkT7 6 8 9 true true false true false true true = false := by decide +kernel
private theorem c26 : checkT3 6 8 17 false false false = false := by decide +kernel
private theorem c27 : checkT6 6 8 17 false false true false false false = false := by decide +kernel
private theorem c28 : checkT6 6 8 17 false false true false false true = false := by decide +kernel
private theorem c29 : checkT6 6 8 17 false true false false false false = false := by decide +kernel
private theorem c30 : checkT7 6 8 17 false true false false false true false = false := by decide +kernel
private theorem c31 : checkT7 6 8 17 false true false false false true true = false := by decide +kernel
private theorem c32 : checkT7 6 8 17 false true true false false false false = false := by decide +kernel
private theorem c33 : checkT7 6 8 17 false true true false false false true = false := by decide +kernel
private theorem c34 : checkT7 6 8 17 false true true false false true false = false := by decide +kernel
private theorem c35 : checkT7 6 8 17 false true true false false true true = false := by decide +kernel
private theorem c36 : checkT6 6 8 17 true false false false false false = false := by decide +kernel
private theorem c37 : checkT7 6 8 17 true false false false false true false = false := by decide +kernel
private theorem c38 : checkT7 6 8 17 true false false false false true true = false := by decide +kernel
private theorem c39 : checkT7 6 8 17 true false true false false false false = false := by decide +kernel
private theorem c40 : checkT7 6 8 17 true false true false false false true = false := by decide +kernel
private theorem c41 : checkT7 6 8 17 true false true false false true false = false := by decide +kernel
private theorem c42 : checkT7 6 8 17 true false true false false true true = false := by decide +kernel
private theorem c43 : checkT7 6 8 17 true true false false false false false = false := by decide +kernel
private theorem c44 : checkT7 6 8 17 true true false false false false true = false := by decide +kernel
private theorem c45 : checkT7 6 8 17 true true false false false true false = false := by decide +kernel
private theorem c46 : checkT7 6 8 17 true true false false false true true = false := by decide +kernel
private theorem c47 : checkT7 6 8 17 true true true false false false false = false := by decide +kernel
private theorem c48 : checkT7 6 8 17 true true true false false false true = false := by decide +kernel
private theorem c49 : checkT7 6 8 17 true true true false false true false = false := by decide +kernel
private theorem c50 : checkT7 6 8 17 true true true false false true true = false := by decide +kernel
private theorem c51 : checkT6 6 9 17 false false false false false false = false := by decide +kernel
private theorem c52 : checkT7 6 9 17 false false false false false true false = false := by decide +kernel
private theorem c53 : checkT7 6 9 17 false false false false false true true = false := by decide +kernel
private theorem c54 : checkT6 6 9 17 false true false false false false = false := by decide +kernel
private theorem c55 : checkT7 6 9 17 false true false false false true false = false := by decide +kernel
private theorem c56 : checkT7 6 9 17 false true false false false true true = false := by decide +kernel
private theorem c57 : checkT7 6 9 17 true false false false false false false = false := by decide +kernel
private theorem c58 : checkT7 6 9 17 true false false false false false true = false := by decide +kernel
private theorem c59 : checkT7 6 9 17 true false false false false true false = false := by decide +kernel
private theorem c60 : checkT7 6 9 17 true false false false false true true = false := by decide +kernel
private theorem c61 : checkT7 6 9 17 true true false false false false false = false := by decide +kernel
private theorem c62 : checkT7 6 9 17 true true false false false false true = false := by decide +kernel
private theorem c63 : checkT7 6 9 17 true true false false false true false = false := by decide +kernel
private theorem c64 : checkT7 6 9 17 true true false false false true true = false := by decide +kernel
private theorem c65 : checkT2 6 12 11 false false = false := by decide +kernel
private theorem c66 : checkT2 6 12 11 false true = false := by decide +kernel
private theorem c67 : checkT3 8 8 8 false false false = false := by decide +kernel
private theorem c68 : checkT3 8 8 8 false false true = false := by decide +kernel
private theorem c69 : checkT4 8 8 8 false true false false = false := by decide +kernel
private theorem c70 : checkT5 8 8 8 false true false true false = false := by decide +kernel
private theorem c71 : checkT6 8 8 8 false true false true true false = false := by decide +kernel
private theorem c72 : checkT6 8 8 8 false true false true true true = false := by decide +kernel
private theorem c73 : checkT4 8 8 8 false true true false = false := by decide +kernel
private theorem c74 : checkT5 8 8 8 false true true true false = false := by decide +kernel
private theorem c75 : checkT6 8 8 8 false true true true true false = false := by decide +kernel
private theorem c76 : checkT6 8 8 8 false true true true true true = false := by decide +kernel
private theorem c77 : checkT4 8 8 8 true false false false = false := by decide +kernel
private theorem c78 : checkT5 8 8 8 true false false true false = false := by decide +kernel
private theorem c79 : checkT6 8 8 8 true false false true true false = false := by decide +kernel
private theorem c80 : checkT6 8 8 8 true false false true true true = false := by decide +kernel
private theorem c81 : checkT4 8 8 8 true false true false = false := by decide +kernel
private theorem c82 : checkT5 8 8 8 true false true true false = false := by decide +kernel
private theorem c83 : checkT6 8 8 8 true false true true true false = false := by decide +kernel
private theorem c84 : checkT6 8 8 8 true false true true true true = false := by decide +kernel
private theorem c85 : checkT5 8 8 8 true true false false false = false := by decide +kernel
private theorem c86 : checkT6 8 8 8 true true false false true false = false := by decide +kernel
private theorem c87 : checkT6 8 8 8 true true false false true true = false := by decide +kernel
private theorem c88 : checkT6 8 8 8 true true false true false false = false := by decide +kernel
private theorem c89 : checkT6 8 8 8 true true false true false true = false := by decide +kernel
private theorem c90 : checkT7 8 8 8 true true false true true false false = false := by decide +kernel
private theorem c91 : checkT7 8 8 8 true true false true true false true = false := by decide +kernel
private theorem c92 : checkT7 8 8 8 true true false true true true false = false := by decide +kernel
private theorem c93 : checkT7 8 8 8 true true false true true true true = false := by decide +kernel
private theorem c94 : checkT5 8 8 8 true true true false false = false := by decide +kernel
private theorem c95 : checkT6 8 8 8 true true true false true false = false := by decide +kernel
private theorem c96 : checkT6 8 8 8 true true true false true true = false := by decide +kernel
private theorem c97 : checkT6 8 8 8 true true true true false false = false := by decide +kernel
private theorem c98 : checkT6 8 8 8 true true true true false true = false := by decide +kernel
private theorem c99 : checkT7 8 8 8 true true true true true false false = false := by decide +kernel
private theorem c100 : checkT7 8 8 8 true true true true true false true = false := by decide +kernel
private theorem c101 : checkT7 8 8 8 true true true true true true false = false := by decide +kernel
private theorem c102 : checkT7 8 8 8 true true true true true true true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  have ht_0 : checkT0 6 8 9 = false := (c0F rfl (c1F rfl (c2T rfl (c3F rfl c0 (c4T rfl (c5F rfl c1 (c6F rfl c2 c3))))) (c2T rfl (c3F rfl (c4T rfl (c5F rfl c4 (c6F rfl c5 c6))) (c4T rfl (c5F rfl (c6F rfl c7 c8) (c6F rfl c9 c10)))))) (c1F rfl (c2T rfl (c3F rfl (c4T rfl (c5F rfl c11 (c6F rfl c12 c13))) (c4T rfl (c5F rfl (c6F rfl c14 c15) (c6F rfl c16 c17))))) (c2T rfl (c3F rfl (c4T rfl (c5F rfl (c6F rfl c18 c19) (c6F rfl c20 c21))) (c4T rfl (c5F rfl (c6F rfl c22 c23) (c6F rfl c24 c25)))))))
  have ht_1 : checkT0 6 8 17 = false := (c0F rfl (c1F rfl (c2F rfl c26 (c3T rfl (c4T rfl (c5F rfl c27 c28)))) (c2F rfl (c3T rfl (c4T rfl (c5F rfl c29 (c6F rfl c30 c31)))) (c3T rfl (c4T rfl (c5F rfl (c6F rfl c32 c33) (c6F rfl c34 c35)))))) (c1F rfl (c2F rfl (c3T rfl (c4T rfl (c5F rfl c36 (c6F rfl c37 c38)))) (c3T rfl (c4T rfl (c5F rfl (c6F rfl c39 c40) (c6F rfl c41 c42))))) (c2F rfl (c3T rfl (c4T rfl (c5F rfl (c6F rfl c43 c44) (c6F rfl c45 c46)))) (c3T rfl (c4T rfl (c5F rfl (c6F rfl c47 c48) (c6F rfl c49 c50)))))))
  have ht_2 : checkT0 6 9 17 = false := (c0F rfl (c1F rfl (c2T rfl (c3T rfl (c4T rfl (c5F rfl c51 (c6F rfl c52 c53))))) (c2T rfl (c3T rfl (c4T rfl (c5F rfl c54 (c6F rfl c55 c56)))))) (c1F rfl (c2T rfl (c3T rfl (c4T rfl (c5F rfl (c6F rfl c57 c58) (c6F rfl c59 c60))))) (c2T rfl (c3T rfl (c4T rfl (c5F rfl (c6F rfl c61 c62) (c6F rfl c63 c64)))))))
  have ht_3 : checkT0 6 12 11 = false := (c0T rfl (c1F rfl c65 c66))
  have ht_4 : checkT0 8 8 8 = false := (c0F rfl (c1F rfl (c2F rfl c67 c68) (c2F rfl (c3F rfl c69 (c4F rfl c70 (c5F rfl c71 c72))) (c3F rfl c73 (c4F rfl c74 (c5F rfl c75 c76))))) (c1F rfl (c2F rfl (c3F rfl c77 (c4F rfl c78 (c5F rfl c79 c80))) (c3F rfl c81 (c4F rfl c82 (c5F rfl c83 c84)))) (c2F rfl (c3F rfl (c4F rfl c85 (c5F rfl c86 c87)) (c4F rfl (c5F rfl c88 c89) (c5F rfl (c6F rfl c90 c91) (c6F rfl c92 c93)))) (c3F rfl (c4F rfl c94 (c5F rfl c95 c96)) (c4F rfl (c5F rfl c97 c98) (c5F rfl (c6F rfl c99 c100) (c6F rfl c101 c102)))))))
  simp only [OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3, OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.subT3, List.all_cons, List.all_nil, Bool.and_true, checkTripleE0, ht_0, ht_1, ht_2, ht_3, ht_4]
  rfl
