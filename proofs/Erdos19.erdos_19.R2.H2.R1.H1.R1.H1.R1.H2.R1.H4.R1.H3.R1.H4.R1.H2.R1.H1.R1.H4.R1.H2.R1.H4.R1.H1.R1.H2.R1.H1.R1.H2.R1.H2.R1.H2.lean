import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2 (112 decide+kernel calls). -/
open private checkTripleE0
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.subT2 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

open A0E0Decide

private theorem c0 : checkT4 2 12 9 false false false false = false := by decide +kernel
private theorem c1 : checkT5 2 12 9 false false false true false = false := by decide +kernel
private theorem c2 : checkT6 2 12 9 false false false true true false = false := by decide +kernel
private theorem c3 : checkT7 2 12 9 false false false true true true false = false := by decide +kernel
private theorem c4 : checkT7 2 12 9 false false false true true true true = false := by decide +kernel
private theorem c5 : checkT5 2 12 9 false true false false false = false := by decide +kernel
private theorem c6 : checkT6 2 12 9 false true false false true false = false := by decide +kernel
private theorem c7 : checkT7 2 12 9 false true false false true true false = false := by decide +kernel
private theorem c8 : checkT7 2 12 9 false true false false true true true = false := by decide +kernel
private theorem c9 : checkT6 2 12 9 false true false true false false = false := by decide +kernel
private theorem c10 : checkT7 2 12 9 false true false true false true false = false := by decide +kernel
private theorem c11 : checkT7 2 12 9 false true false true false true true = false := by decide +kernel
private theorem c12 : checkT7 2 12 9 false true false true true false false = false := by decide +kernel
private theorem c13 : checkT7 2 12 9 false true false true true false true = false := by decide +kernel
private theorem c14 : checkT7 2 12 9 false true false true true true false = false := by decide +kernel
private theorem c15 : checkT7 2 12 9 false true false true true true true = false := by decide +kernel
private theorem c16 : checkT5 2 12 9 true false false false false = false := by decide +kernel
private theorem c17 : checkT6 2 12 9 true false false false true false = false := by decide +kernel
private theorem c18 : checkT7 2 12 9 true false false false true true false = false := by decide +kernel
private theorem c19 : checkT7 2 12 9 true false false false true true true = false := by decide +kernel
private theorem c20 : checkT6 2 12 9 true false false true false false = false := by decide +kernel
private theorem c21 : checkT7 2 12 9 true false false true false true false = false := by decide +kernel
private theorem c22 : checkT7 2 12 9 true false false true false true true = false := by decide +kernel
private theorem c23 : checkT7 2 12 9 true false false true true false false = false := by decide +kernel
private theorem c24 : checkT7 2 12 9 true false false true true false true = false := by decide +kernel
private theorem c25 : checkT7 2 12 9 true false false true true true false = false := by decide +kernel
private theorem c26 : checkT7 2 12 9 true false false true true true true = false := by decide +kernel
private theorem c27 : checkT7 2 12 9 true true false false false false false = false := by decide +kernel
private theorem c28 : checkT7 2 12 9 true true false false false false true = false := by decide +kernel
private theorem c29 : checkT7 2 12 9 true true false false false true false = false := by decide +kernel
private theorem c30 : checkT7 2 12 9 true true false false false true true = false := by decide +kernel
private theorem c31 : checkT7 2 12 9 true true false false true false false = false := by decide +kernel
private theorem c32 : checkT7 2 12 9 true true false false true false true = false := by decide +kernel
private theorem c33 : checkT7 2 12 9 true true false false true true false = false := by decide +kernel
private theorem c34 : checkT7 2 12 9 true true false false true true true = false := by decide +kernel
private theorem c35 : checkT7 2 12 9 true true false true false false false = false := by decide +kernel
private theorem c36 : checkT7 2 12 9 true true false true false false true = false := by decide +kernel
private theorem c37 : checkT7 2 12 9 true true false true false true false = false := by decide +kernel
private theorem c38 : checkT7 2 12 9 true true false true false true true = false := by decide +kernel
private theorem c39 : checkT7 2 12 9 true true false true true false false = false := by decide +kernel
private theorem c40 : checkT7 2 12 9 true true false true true false true = false := by decide +kernel
private theorem c41 : checkT7 2 12 9 true true false true true true false = false := by decide +kernel
private theorem c42 : checkT7 2 12 9 true true false true true true true = false := by decide +kernel
private theorem c43 : checkT3 2 12 17 false false false = false := by decide +kernel
private theorem c44 : checkT5 2 12 17 false false true false false = false := by decide +kernel
private theorem c45 : checkT6 2 12 17 false false true false true false = false := by decide +kernel
private theorem c46 : checkT6 2 12 17 false false true false true true = false := by decide +kernel
private theorem c47 : checkT5 2 12 17 false true false false false = false := by decide +kernel
private theorem c48 : checkT6 2 12 17 false true false false true false = false := by decide +kernel
private theorem c49 : checkT7 2 12 17 false true false false true true false = false := by decide +kernel
private theorem c50 : checkT7 2 12 17 false true false false true true true = false := by decide +kernel
private theorem c51 : checkT6 2 12 17 false true true false false false = false := by decide +kernel
private theorem c52 : checkT7 2 12 17 false true true false false true false = false := by decide +kernel
private theorem c53 : checkT7 2 12 17 false true true false false true true = false := by decide +kernel
private theorem c54 : checkT7 2 12 17 false true true false true false false = false := by decide +kernel
private theorem c55 : checkT7 2 12 17 false true true false true false true = false := by decide +kernel
private theorem c56 : checkT7 2 12 17 false true true false true true false = false := by decide +kernel
private theorem c57 : checkT7 2 12 17 false true true false true true true = false := by decide +kernel
private theorem c58 : checkT5 2 12 17 true false false false false = false := by decide +kernel
private theorem c59 : checkT6 2 12 17 true false false false true false = false := by decide +kernel
private theorem c60 : checkT6 2 12 17 true false false false true true = false := by decide +kernel
private theorem c61 : checkT6 2 12 17 true false true false false false = false := by decide +kernel
private theorem c62 : checkT6 2 12 17 true false true false false true = false := by decide +kernel
private theorem c63 : checkT7 2 12 17 true false true false true false false = false := by decide +kernel
private theorem c64 : checkT7 2 12 17 true false true false true false true = false := by decide +kernel
private theorem c65 : checkT7 2 12 17 true false true false true true false = false := by decide +kernel
private theorem c66 : checkT7 2 12 17 true false true false true true true = false := by decide +kernel
private theorem c67 : checkT7 2 12 17 true true false false false false false = false := by decide +kernel
private theorem c68 : checkT7 2 12 17 true true false false false false true = false := by decide +kernel
private theorem c69 : checkT7 2 12 17 true true false false false true false = false := by decide +kernel
private theorem c70 : checkT7 2 12 17 true true false false false true true = false := by decide +kernel
private theorem c71 : checkT7 2 12 17 true true false false true false false = false := by decide +kernel
private theorem c72 : checkT7 2 12 17 true true false false true false true = false := by decide +kernel
private theorem c73 : checkT7 2 12 17 true true false false true true false = false := by decide +kernel
private theorem c74 : checkT7 2 12 17 true true false false true true true = false := by decide +kernel
private theorem c75 : checkT7 2 12 17 true true true false false false false = false := by decide +kernel
private theorem c76 : checkT7 2 12 17 true true true false false false true = false := by decide +kernel
private theorem c77 : checkT7 2 12 17 true true true false false true false = false := by decide +kernel
private theorem c78 : checkT7 2 12 17 true true true false false true true = false := by decide +kernel
private theorem c79 : checkT7 2 12 17 true true true false true false false = false := by decide +kernel
private theorem c80 : checkT7 2 12 17 true true true false true false true = false := by decide +kernel
private theorem c81 : checkT7 2 12 17 true true true false true true false = false := by decide +kernel
private theorem c82 : checkT7 2 12 17 true true true false true true true = false := by decide +kernel
private theorem c83 : checkT4 2 13 3 false false false false = false := by decide +kernel
private theorem c84 : checkT5 2 13 3 false false false true false = false := by decide +kernel
private theorem c85 : checkT5 2 13 3 false false false true true = false := by decide +kernel
private theorem c86 : checkT5 2 13 17 false false false false false = false := by decide +kernel
private theorem c87 : checkT5 2 13 17 false false false false true = false := by decide +kernel
private theorem c88 : checkT5 2 13 17 true false false false false = false := by decide +kernel
private theorem c89 : checkT6 2 13 17 true false false false true false = false := by decide +kernel
private theorem c90 : checkT6 2 13 17 true false false false true true = false := by decide +kernel
private theorem c91 : checkT4 6 5 8 false false false false = false := by decide +kernel
private theorem c92 : checkT6 6 5 8 false false false true false false = false := by decide +kernel
private theorem c93 : checkT6 6 5 8 false false false true false true = false := by decide +kernel
private theorem c94 : checkT4 6 5 8 false false true false = false := by decide +kernel
private theorem c95 : checkT6 6 5 8 false false true true false false = false := by decide +kernel
private theorem c96 : checkT7 6 5 8 false false true true false true false = false := by decide +kernel
private theorem c97 : checkT7 6 5 8 false false true true false true true = false := by decide +kernel
private theorem c98 : checkT6 6 5 8 true false false false false false = false := by decide +kernel
private theorem c99 : checkT6 6 5 8 true false false false false true = false := by decide +kernel
private theorem c100 : checkT7 6 5 8 true false false true false false false = false := by decide +kernel
private theorem c101 : checkT7 6 5 8 true false false true false false true = false := by decide +kernel
private theorem c102 : checkT7 6 5 8 true false false true false true false = false := by decide +kernel
private theorem c103 : checkT7 6 5 8 true false false true false true true = false := by decide +kernel
private theorem c104 : checkT7 6 5 8 true false true false false false false = false := by decide +kernel
private theorem c105 : checkT7 6 5 8 true false true false false false true = false := by decide +kernel
private theorem c106 : checkT7 6 5 8 true false true false false true false = false := by decide +kernel
private theorem c107 : checkT7 6 5 8 true false true false false true true = false := by decide +kernel
private theorem c108 : checkT7 6 5 8 true false true true false false false = false := by decide +kernel
private theorem c109 : checkT7 6 5 8 true false true true false false true = false := by decide +kernel
private theorem c110 : checkT7 6 5 8 true false true true false true false = false := by decide +kernel
private theorem c111 : checkT7 6 5 8 true false true true false true true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  have ht_0 : checkT0 2 12 9 = false := (c0F rfl (c1F rfl (c2T rfl (c3F rfl c0 (c4F rfl c1 (c5F rfl c2 (c6F rfl c3 c4))))) (c2T rfl (c3F rfl (c4F rfl c5 (c5F rfl c6 (c6F rfl c7 c8))) (c4F rfl (c5F rfl c9 (c6F rfl c10 c11)) (c5F rfl (c6F rfl c12 c13) (c6F rfl c14 c15)))))) (c1F rfl (c2T rfl (c3F rfl (c4F rfl c16 (c5F rfl c17 (c6F rfl c18 c19))) (c4F rfl (c5F rfl c20 (c6F rfl c21 c22)) (c5F rfl (c6F rfl c23 c24) (c6F rfl c25 c26))))) (c2T rfl (c3F rfl (c4F rfl (c5F rfl (c6F rfl c27 c28) (c6F rfl c29 c30)) (c5F rfl (c6F rfl c31 c32) (c6F rfl c33 c34))) (c4F rfl (c5F rfl (c6F rfl c35 c36) (c6F rfl c37 c38)) (c5F rfl (c6F rfl c39 c40) (c6F rfl c41 c42)))))))
  have ht_1 : checkT0 2 12 17 = false := (c0F rfl (c1F rfl (c2F rfl c43 (c3T rfl (c4F rfl c44 (c5F rfl c45 c46)))) (c2F rfl (c3T rfl (c4F rfl c47 (c5F rfl c48 (c6F rfl c49 c50)))) (c3T rfl (c4F rfl (c5F rfl c51 (c6F rfl c52 c53)) (c5F rfl (c6F rfl c54 c55) (c6F rfl c56 c57)))))) (c1F rfl (c2F rfl (c3T rfl (c4F rfl c58 (c5F rfl c59 c60))) (c3T rfl (c4F rfl (c5F rfl c61 c62) (c5F rfl (c6F rfl c63 c64) (c6F rfl c65 c66))))) (c2F rfl (c3T rfl (c4F rfl (c5F rfl (c6F rfl c67 c68) (c6F rfl c69 c70)) (c5F rfl (c6F rfl c71 c72) (c6F rfl c73 c74)))) (c3T rfl (c4F rfl (c5F rfl (c6F rfl c75 c76) (c6F rfl c77 c78)) (c5F rfl (c6F rfl c79 c80) (c6F rfl c81 c82)))))))
  have ht_2 : checkT0 2 13 3 = false := (c0T rfl (c1T rfl (c2T rfl (c3F rfl c83 (c4F rfl c84 c85)))))
  have ht_3 : checkT0 2 13 17 = false := (c0F rfl (c1T rfl (c2T rfl (c3T rfl (c4F rfl c86 c87)))) (c1T rfl (c2T rfl (c3T rfl (c4F rfl c88 (c5F rfl c89 c90))))))
  have ht_4 : checkT0 6 5 8 = false := (c0F rfl (c1T rfl (c2F rfl (c3F rfl c91 (c4T rfl (c5F rfl c92 c93))) (c3F rfl c94 (c4T rfl (c5F rfl c95 (c6F rfl c96 c97)))))) (c1T rfl (c2F rfl (c3F rfl (c4T rfl (c5F rfl c98 c99)) (c4T rfl (c5F rfl (c6F rfl c100 c101) (c6F rfl c102 c103)))) (c3F rfl (c4T rfl (c5F rfl (c6F rfl c104 c105) (c6F rfl c106 c107))) (c4T rfl (c5F rfl (c6F rfl c108 c109) (c6F rfl c110 c111)))))))
  simp only [OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2, OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.subT2, List.all_cons, List.all_nil, Bool.and_true, checkTripleE0, ht_0, ht_1, ht_2, ht_3, ht_4]
  rfl
