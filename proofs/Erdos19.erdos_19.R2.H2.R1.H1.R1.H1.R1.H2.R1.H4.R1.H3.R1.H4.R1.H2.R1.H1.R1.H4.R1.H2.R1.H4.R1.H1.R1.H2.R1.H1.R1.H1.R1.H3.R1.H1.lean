import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1 (111 decide+kernel calls). -/
open private checkTripleE0
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.subT1 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1

open A0E0Decide

private theorem c0 : checkT1 0 0 1 false = false := by decide +kernel
private theorem c1 : checkT2 0 0 1 true false = false := by decide +kernel
private theorem c2 : checkT3 0 0 1 true true false = false := by decide +kernel
private theorem c3 : checkT3 0 0 1 true true true = false := by decide +kernel
private theorem c4 : checkT2 0 0 11 false false = false := by decide +kernel
private theorem c5 : checkT2 0 0 11 false true = false := by decide +kernel
private theorem c6 : checkT2 0 1 8 false false = false := by decide +kernel
private theorem c7 : checkT3 0 1 8 false true false = false := by decide +kernel
private theorem c8 : checkT3 0 1 8 false true true = false := by decide +kernel
private theorem c9 : checkT3 0 1 8 true false false = false := by decide +kernel
private theorem c10 : checkT3 0 1 8 true false true = false := by decide +kernel
private theorem c11 : checkT4 0 1 8 true true false false = false := by decide +kernel
private theorem c12 : checkT5 0 1 8 true true false true false = false := by decide +kernel
private theorem c13 : checkT6 0 1 8 true true false true true false = false := by decide +kernel
private theorem c14 : checkT6 0 1 8 true true false true true true = false := by decide +kernel
private theorem c15 : checkT4 0 1 8 true true true false = false := by decide +kernel
private theorem c16 : checkT5 0 1 8 true true true true false = false := by decide +kernel
private theorem c17 : checkT6 0 1 8 true true true true true false = false := by decide +kernel
private theorem c18 : checkT7 0 1 8 true true true true true true false = false := by decide +kernel
private theorem c19 : checkT7 0 1 8 true true true true true true true = false := by decide +kernel
private theorem c20 : checkT2 0 4 2 false false = false := by decide +kernel
private theorem c21 : checkT3 0 4 2 false true false = false := by decide +kernel
private theorem c22 : checkT4 0 4 2 false true true false = false := by decide +kernel
private theorem c23 : checkT5 0 4 2 false true true true false = false := by decide +kernel
private theorem c24 : checkT5 0 4 2 false true true true true = false := by decide +kernel
private theorem c25 : checkT3 0 4 2 true false false = false := by decide +kernel
private theorem c26 : checkT4 0 4 2 true false true false = false := by decide +kernel
private theorem c27 : checkT5 0 4 2 true false true true false = false := by decide +kernel
private theorem c28 : checkT5 0 4 2 true false true true true = false := by decide +kernel
private theorem c29 : checkT4 0 4 2 true true false false = false := by decide +kernel
private theorem c30 : checkT5 0 4 2 true true false true false = false := by decide +kernel
private theorem c31 : checkT6 0 4 2 true true false true true false = false := by decide +kernel
private theorem c32 : checkT6 0 4 2 true true false true true true = false := by decide +kernel
private theorem c33 : checkT5 0 4 2 true true true false false = false := by decide +kernel
private theorem c34 : checkT5 0 4 2 true true true false true = false := by decide +kernel
private theorem c35 : checkT5 0 4 2 true true true true false = false := by decide +kernel
private theorem c36 : checkT6 0 4 2 true true true true true false = false := by decide +kernel
private theorem c37 : checkT7 0 4 2 true true true true true true false = false := by decide +kernel
private theorem c38 : checkT7 0 4 2 true true true true true true true = false := by decide +kernel
private theorem c39 : checkT2 0 4 10 false false = false := by decide +kernel
private theorem c40 : checkT3 0 4 10 false true false = false := by decide +kernel
private theorem c41 : checkT4 0 4 10 false true true false = false := by decide +kernel
private theorem c42 : checkT5 0 4 10 false true true true false = false := by decide +kernel
private theorem c43 : checkT5 0 4 10 false true true true true = false := by decide +kernel
private theorem c44 : checkT4 0 4 10 true false false false = false := by decide +kernel
private theorem c45 : checkT4 0 4 10 true false false true = false := by decide +kernel
private theorem c46 : checkT4 0 4 10 true false true false = false := by decide +kernel
private theorem c47 : checkT5 0 4 10 true false true true false = false := by decide +kernel
private theorem c48 : checkT7 0 4 10 true false true true true false false = false := by decide +kernel
private theorem c49 : checkT7 0 4 10 true false true true true false true = false := by decide +kernel
private theorem c50 : checkT5 0 4 10 true true false false false = false := by decide +kernel
private theorem c51 : checkT5 0 4 10 true true false false true = false := by decide +kernel
private theorem c52 : checkT5 0 4 10 true true false true false = false := by decide +kernel
private theorem c53 : checkT7 0 4 10 true true false true true false false = false := by decide +kernel
private theorem c54 : checkT7 0 4 10 true true false true true false true = false := by decide +kernel
private theorem c55 : checkT5 0 4 10 true true true false false = false := by decide +kernel
private theorem c56 : checkT7 0 4 10 true true true false true false false = false := by decide +kernel
private theorem c57 : checkT7 0 4 10 true true true false true false true = false := by decide +kernel
private theorem c58 : checkT5 0 4 10 true true true true false = false := by decide +kernel
private theorem c59 : checkT7 0 4 10 true true true true true false false = false := by decide +kernel
private theorem c60 : checkT7 0 4 10 true true true true true false true = false := by decide +kernel
private theorem c61 : checkT4 0 5 9 false false false false = false := by decide +kernel
private theorem c62 : checkT5 0 5 9 false false false true false = false := by decide +kernel
private theorem c63 : checkT6 0 5 9 false false false true true false = false := by decide +kernel
private theorem c64 : checkT6 0 5 9 false false false true true true = false := by decide +kernel
private theorem c65 : checkT5 0 5 9 true false false false false = false := by decide +kernel
private theorem c66 : checkT5 0 5 9 true false false false true = false := by decide +kernel
private theorem c67 : checkT5 0 5 9 true false false true false = false := by decide +kernel
private theorem c68 : checkT6 0 5 9 true false false true true false = false := by decide +kernel
private theorem c69 : checkT6 0 5 9 true false false true true true = false := by decide +kernel
private theorem c70 : checkT2 0 8 9 false false = false := by decide +kernel
private theorem c71 : checkT4 0 8 9 false true false false = false := by decide +kernel
private theorem c72 : checkT5 0 8 9 false true false true false = false := by decide +kernel
private theorem c73 : checkT6 0 8 9 false true false true true false = false := by decide +kernel
private theorem c74 : checkT7 0 8 9 false true false true true true false = false := by decide +kernel
private theorem c75 : checkT7 0 8 9 false true false true true true true = false := by decide +kernel
private theorem c76 : checkT4 0 8 9 true false false false = false := by decide +kernel
private theorem c77 : checkT5 0 8 9 true false false true false = false := by decide +kernel
private theorem c78 : checkT6 0 8 9 true false false true true false = false := by decide +kernel
private theorem c79 : checkT7 0 8 9 true false false true true true false = false := by decide +kernel
private theorem c80 : checkT7 0 8 9 true false false true true true true = false := by decide +kernel
private theorem c81 : checkT5 0 8 9 true true false false false = false := by decide +kernel
private theorem c82 : checkT6 0 8 9 true true false false true false = false := by decide +kernel
private theorem c83 : checkT7 0 8 9 true true false false true true false = false := by decide +kernel
private theorem c84 : checkT7 0 8 9 true true false false true true true = false := by decide +kernel
private theorem c85 : checkT6 0 8 9 true true false true false false = false := by decide +kernel
private theorem c86 : checkT7 0 8 9 true true false true false true false = false := by decide +kernel
private theorem c87 : checkT7 0 8 9 true true false true false true true = false := by decide +kernel
private theorem c88 : checkT7 0 8 9 true true false true true false false = false := by decide +kernel
private theorem c89 : checkT7 0 8 9 true true false true true false true = false := by decide +kernel
private theorem c90 : checkT7 0 8 9 true true false true true true false = false := by decide +kernel
private theorem c91 : checkT7 0 8 9 true true false true true true true = false := by decide +kernel
private theorem c92 : checkT2 0 8 17 false false = false := by decide +kernel
private theorem c93 : checkT3 0 8 17 false true false = false := by decide +kernel
private theorem c94 : checkT5 0 8 17 false true true false false = false := by decide +kernel
private theorem c95 : checkT6 0 8 17 false true true false true false = false := by decide +kernel
private theorem c96 : checkT6 0 8 17 false true true false true true = false := by decide +kernel
private theorem c97 : checkT3 0 8 17 true false false = false := by decide +kernel
private theorem c98 : checkT5 0 8 17 true false true false false = false := by decide +kernel
private theorem c99 : checkT6 0 8 17 true false true false true false = false := by decide +kernel
private theorem c100 : checkT6 0 8 17 true false true false true true = false := by decide +kernel
private theorem c101 : checkT5 0 8 17 true true false false false = false := by decide +kernel
private theorem c102 : checkT6 0 8 17 true true false false true false = false := by decide +kernel
private theorem c103 : checkT7 0 8 17 true true false false true true false = false := by decide +kernel
private theorem c104 : checkT7 0 8 17 true true false false true true true = false := by decide +kernel
private theorem c105 : checkT6 0 8 17 true true true false false false = false := by decide +kernel
private theorem c106 : checkT6 0 8 17 true true true false false true = false := by decide +kernel
private theorem c107 : checkT7 0 8 17 true true true false true false false = false := by decide +kernel
private theorem c108 : checkT7 0 8 17 true true true false true false true = false := by decide +kernel
private theorem c109 : checkT7 0 8 17 true true true false true true false = false := by decide +kernel
private theorem c110 : checkT7 0 8 17 true true true false true true true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  have ht_0 : checkT0 0 0 1 = false := (c0F rfl c0 (c1F rfl c1 (c2F rfl c2 c3)))
  have ht_1 : checkT0 0 0 11 = false := (c0T rfl (c1F rfl c4 c5))
  have ht_2 : checkT0 0 1 8 = false := (c0F rfl (c1F rfl c6 (c2F rfl c7 c8)) (c1F rfl (c2F rfl c9 c10) (c2F rfl (c3F rfl c11 (c4F rfl c12 (c5F rfl c13 c14))) (c3F rfl c15 (c4F rfl c16 (c5F rfl c17 (c6F rfl c18 c19)))))))
  have ht_3 : checkT0 0 4 2 = false := (c0F rfl (c1F rfl c20 (c2F rfl c21 (c3F rfl c22 (c4F rfl c23 c24)))) (c1F rfl (c2F rfl c25 (c3F rfl c26 (c4F rfl c27 c28))) (c2F rfl (c3F rfl c29 (c4F rfl c30 (c5F rfl c31 c32))) (c3F rfl (c4F rfl c33 c34) (c4F rfl c35 (c5F rfl c36 (c6F rfl c37 c38)))))))
  have ht_4 : checkT0 0 4 10 = false := (c0F rfl (c1F rfl c39 (c2F rfl c40 (c3F rfl c41 (c4F rfl c42 c43)))) (c1F rfl (c2F rfl (c3F rfl c44 c45) (c3F rfl c46 (c4F rfl c47 (c5T rfl (c6F rfl c48 c49))))) (c2F rfl (c3F rfl (c4F rfl c50 c51) (c4F rfl c52 (c5T rfl (c6F rfl c53 c54)))) (c3F rfl (c4F rfl c55 (c5T rfl (c6F rfl c56 c57))) (c4F rfl c58 (c5T rfl (c6F rfl c59 c60)))))))
  have ht_5 : checkT0 0 5 9 = false := (c0F rfl (c1T rfl (c2T rfl (c3F rfl c61 (c4F rfl c62 (c5F rfl c63 c64))))) (c1T rfl (c2T rfl (c3F rfl (c4F rfl c65 c66) (c4F rfl c67 (c5F rfl c68 c69))))))
  have ht_6 : checkT0 0 8 9 = false := (c0F rfl (c1F rfl c70 (c2T rfl (c3F rfl c71 (c4F rfl c72 (c5F rfl c73 (c6F rfl c74 c75)))))) (c1F rfl (c2T rfl (c3F rfl c76 (c4F rfl c77 (c5F rfl c78 (c6F rfl c79 c80))))) (c2T rfl (c3F rfl (c4F rfl c81 (c5F rfl c82 (c6F rfl c83 c84))) (c4F rfl (c5F rfl c85 (c6F rfl c86 c87)) (c5F rfl (c6F rfl c88 c89) (c6F rfl c90 c91)))))))
  have ht_7 : checkT0 0 8 17 = false := (c0F rfl (c1F rfl c92 (c2F rfl c93 (c3T rfl (c4F rfl c94 (c5F rfl c95 c96))))) (c1F rfl (c2F rfl c97 (c3T rfl (c4F rfl c98 (c5F rfl c99 c100)))) (c2F rfl (c3T rfl (c4F rfl c101 (c5F rfl c102 (c6F rfl c103 c104)))) (c3T rfl (c4F rfl (c5F rfl c105 c106) (c5F rfl (c6F rfl c107 c108) (c6F rfl c109 c110)))))))
  simp only [OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1, OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.subT1, List.all_cons, List.all_nil, Bool.and_true, checkTripleE0, ht_0, ht_1, ht_2, ht_3, ht_4, ht_5, ht_6, ht_7]
  rfl
