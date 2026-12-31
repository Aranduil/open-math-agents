import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2 (109 decide+kernel calls). -/
open private checkTripleE0
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.subT2 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1

open A0E0Decide

private theorem c0 : checkT2 0 9 17 false false = false := by decide +kernel
private theorem c1 : checkT2 0 9 17 false true = false := by decide +kernel
private theorem c2 : checkT2 0 9 17 true false = false := by decide +kernel
private theorem c3 : checkT5 0 9 17 true true false false false = false := by decide +kernel
private theorem c4 : checkT6 0 9 17 true true false false true false = false := by decide +kernel
private theorem c5 : checkT6 0 9 17 true true false false true true = false := by decide +kernel
private theorem c6 : checkT2 0 12 11 false false = false := by decide +kernel
private theorem c7 : checkT4 0 12 11 false true false false = false := by decide +kernel
private theorem c8 : checkT5 0 12 11 false true false true false = false := by decide +kernel
private theorem c9 : checkT7 0 12 11 false true false true true false false = false := by decide +kernel
private theorem c10 : checkT7 0 12 11 false true false true true false true = false := by decide +kernel
private theorem c11 : checkT3 2 1 1 false false false = false := by decide +kernel
private theorem c12 : checkT4 2 1 1 false false true false = false := by decide +kernel
private theorem c13 : checkT5 2 1 1 false false true true false = false := by decide +kernel
private theorem c14 : checkT5 2 1 1 false false true true true = false := by decide +kernel
private theorem c15 : checkT4 2 1 1 false true false false = false := by decide +kernel
private theorem c16 : checkT4 2 1 1 false true false true = false := by decide +kernel
private theorem c17 : checkT4 2 1 1 false true true false = false := by decide +kernel
private theorem c18 : checkT5 2 1 1 false true true true false = false := by decide +kernel
private theorem c19 : checkT6 2 1 1 false true true true true false = false := by decide +kernel
private theorem c20 : checkT6 2 1 1 false true true true true true = false := by decide +kernel
private theorem c21 : checkT4 2 1 1 true false false false = false := by decide +kernel
private theorem c22 : checkT4 2 1 1 true false false true = false := by decide +kernel
private theorem c23 : checkT4 2 1 1 true false true false = false := by decide +kernel
private theorem c24 : checkT5 2 1 1 true false true true false = false := by decide +kernel
private theorem c25 : checkT6 2 1 1 true false true true true false = false := by decide +kernel
private theorem c26 : checkT6 2 1 1 true false true true true true = false := by decide +kernel
private theorem c27 : checkT4 2 1 1 true true false false = false := by decide +kernel
private theorem c28 : checkT5 2 1 1 true true false true false = false := by decide +kernel
private theorem c29 : checkT6 2 1 1 true true false true true false = false := by decide +kernel
private theorem c30 : checkT6 2 1 1 true true false true true true = false := by decide +kernel
private theorem c31 : checkT5 2 1 1 true true true false false = false := by decide +kernel
private theorem c32 : checkT6 2 1 1 true true true false true false = false := by decide +kernel
private theorem c33 : checkT6 2 1 1 true true true false true true = false := by decide +kernel
private theorem c34 : checkT5 2 1 1 true true true true false = false := by decide +kernel
private theorem c35 : checkT6 2 1 1 true true true true true false = false := by decide +kernel
private theorem c36 : checkT7 2 1 1 true true true true true true false = false := by decide +kernel
private theorem c37 : checkT7 2 1 1 true true true true true true true = false := by decide +kernel
private theorem c38 : checkT4 2 1 11 false false false false = false := by decide +kernel
private theorem c39 : checkT4 2 1 11 false false false true = false := by decide +kernel
private theorem c40 : checkT4 2 1 11 false true false false = false := by decide +kernel
private theorem c41 : checkT5 2 1 11 false true false true false = false := by decide +kernel
private theorem c42 : checkT5 2 1 11 false true false true true = false := by decide +kernel
private theorem c43 : checkT5 2 4 9 false false false false false = false := by decide +kernel
private theorem c44 : checkT5 2 4 9 false false false false true = false := by decide +kernel
private theorem c45 : checkT5 2 4 9 false false false true false = false := by decide +kernel
private theorem c46 : checkT6 2 4 9 false false false true true false = false := by decide +kernel
private theorem c47 : checkT7 2 4 9 false false false true true true false = false := by decide +kernel
private theorem c48 : checkT7 2 4 9 false false false true true true true = false := by decide +kernel
private theorem c49 : checkT5 2 4 9 false true false false false = false := by decide +kernel
private theorem c50 : checkT6 2 4 9 false true false false true false = false := by decide +kernel
private theorem c51 : checkT7 2 4 9 false true false false true true false = false := by decide +kernel
private theorem c52 : checkT7 2 4 9 false true false false true true true = false := by decide +kernel
private theorem c53 : checkT6 2 4 9 false true false true false false = false := by decide +kernel
private theorem c54 : checkT7 2 4 9 false true false true false true false = false := by decide +kernel
private theorem c55 : checkT7 2 4 9 false true false true false true true = false := by decide +kernel
private theorem c56 : checkT7 2 4 9 false true false true true false false = false := by decide +kernel
private theorem c57 : checkT7 2 4 9 false true false true true false true = false := by decide +kernel
private theorem c58 : checkT7 2 4 9 false true false true true true false = false := by decide +kernel
private theorem c59 : checkT7 2 4 9 false true false true true true true = false := by decide +kernel
private theorem c60 : checkT5 2 4 9 true false false false false = false := by decide +kernel
private theorem c61 : checkT6 2 4 9 true false false false true false = false := by decide +kernel
private theorem c62 : checkT7 2 4 9 true false false false true true false = false := by decide +kernel
private theorem c63 : checkT7 2 4 9 true false false false true true true = false := by decide +kernel
private theorem c64 : checkT6 2 4 9 true false false true false false = false := by decide +kernel
private theorem c65 : checkT7 2 4 9 true false false true false true false = false := by decide +kernel
private theorem c66 : checkT7 2 4 9 true false false true false true true = false := by decide +kernel
private theorem c67 : checkT7 2 4 9 true false false true true false false = false := by decide +kernel
private theorem c68 : checkT7 2 4 9 true false false true true false true = false := by decide +kernel
private theorem c69 : checkT7 2 4 9 true false false true true true false = false := by decide +kernel
private theorem c70 : checkT7 2 4 9 true false false true true true true = false := by decide +kernel
private theorem c71 : checkT7 2 4 9 true true false false false false false = false := by decide +kernel
private theorem c72 : checkT7 2 4 9 true true false false false false true = false := by decide +kernel
private theorem c73 : checkT7 2 4 9 true true false false false true false = false := by decide +kernel
private theorem c74 : checkT7 2 4 9 true true false false false true true = false := by decide +kernel
private theorem c75 : checkT7 2 4 9 true true false false true false false = false := by decide +kernel
private theorem c76 : checkT7 2 4 9 true true false false true false true = false := by decide +kernel
private theorem c77 : checkT7 2 4 9 true true false false true true false = false := by decide +kernel
private theorem c78 : checkT7 2 4 9 true true false false true true true = false := by decide +kernel
private theorem c79 : checkT7 2 4 9 true true false true false false false = false := by decide +kernel
private theorem c80 : checkT7 2 4 9 true true false true false false true = false := by decide +kernel
private theorem c81 : checkT7 2 4 9 true true false true false true false = false := by decide +kernel
private theorem c82 : checkT7 2 4 9 true true false true false true true = false := by decide +kernel
private theorem c83 : checkT7 2 4 9 true true false true true false false = false := by decide +kernel
private theorem c84 : checkT7 2 4 9 true true false true true false true = false := by decide +kernel
private theorem c85 : checkT7 2 4 9 true true false true true true false = false := by decide +kernel
private theorem c86 : checkT7 2 4 9 true true false true true true true = false := by decide +kernel
private theorem c87 : checkT5 2 5 3 false false false false false = false := by decide +kernel
private theorem c88 : checkT5 2 5 3 false false false false true = false := by decide +kernel
private theorem c89 : checkT6 2 5 3 false false false true false false = false := by decide +kernel
private theorem c90 : checkT6 2 5 3 false false false true false true = false := by decide +kernel
private theorem c91 : checkT6 2 5 3 false false false true true false = false := by decide +kernel
private theorem c92 : checkT7 2 5 3 false false false true true true false = false := by decide +kernel
private theorem c93 : checkT7 2 5 3 false false false true true true true = false := by decide +kernel
private theorem c94 : checkT6 2 5 3 false false true false false false = false := by decide +kernel
private theorem c95 : checkT6 2 5 3 false false true false false true = false := by decide +kernel
private theorem c96 : checkT6 2 5 3 false false true false true false = false := by decide +kernel
private theorem c97 : checkT7 2 5 3 false false true false true true false = false := by decide +kernel
private theorem c98 : checkT7 2 5 3 false false true false true true true = false := by decide +kernel
private theorem c99 : checkT6 2 5 3 false false true true false false = false := by decide +kernel
private theorem c100 : checkT7 2 5 3 false false true true false true false = false := by decide +kernel
private theorem c101 : checkT7 2 5 3 false false true true false true true = false := by decide +kernel
private theorem c102 : checkT7 2 5 3 false false true true true false false = false := by decide +kernel
private theorem c103 : checkT7 2 5 3 false false true true true false true = false := by decide +kernel
private theorem c104 : checkT7 2 5 3 false false true true true true false = false := by decide +kernel
private theorem c105 : checkT7 2 5 3 false false true true true true true = false := by decide +kernel
private theorem c106 : checkT4 2 5 11 false false false false = false := by decide +kernel
private theorem c107 : checkT5 2 5 11 false false false true false = false := by decide +kernel
private theorem c108 : checkT5 2 5 11 false false false true true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  have ht_0 : checkT0 0 9 17 = false := (c0F rfl (c1F rfl c0 c1) (c1F rfl c2 (c2T rfl (c3T rfl (c4F rfl c3 (c5F rfl c4 c5))))))
  have ht_1 : checkT0 0 12 11 = false := (c0T rfl (c1F rfl c6 (c2T rfl (c3F rfl c7 (c4F rfl c8 (c5T rfl (c6F rfl c9 c10)))))))
  have ht_2 : checkT0 2 1 1 = false := (c0F rfl (c1F rfl (c2F rfl c11 (c3F rfl c12 (c4F rfl c13 c14))) (c2F rfl (c3F rfl c15 c16) (c3F rfl c17 (c4F rfl c18 (c5F rfl c19 c20))))) (c1F rfl (c2F rfl (c3F rfl c21 c22) (c3F rfl c23 (c4F rfl c24 (c5F rfl c25 c26)))) (c2F rfl (c3F rfl c27 (c4F rfl c28 (c5F rfl c29 c30))) (c3F rfl (c4F rfl c31 (c5F rfl c32 c33)) (c4F rfl c34 (c5F rfl c35 (c6F rfl c36 c37)))))))
  have ht_3 : checkT0 2 1 11 = false := (c0T rfl (c1F rfl (c2T rfl (c3F rfl c38 c39)) (c2T rfl (c3F rfl c40 (c4F rfl c41 c42)))))
  have ht_4 : checkT0 2 4 9 = false := (c0F rfl (c1F rfl (c2T rfl (c3F rfl (c4F rfl c43 c44) (c4F rfl c45 (c5F rfl c46 (c6F rfl c47 c48))))) (c2T rfl (c3F rfl (c4F rfl c49 (c5F rfl c50 (c6F rfl c51 c52))) (c4F rfl (c5F rfl c53 (c6F rfl c54 c55)) (c5F rfl (c6F rfl c56 c57) (c6F rfl c58 c59)))))) (c1F rfl (c2T rfl (c3F rfl (c4F rfl c60 (c5F rfl c61 (c6F rfl c62 c63))) (c4F rfl (c5F rfl c64 (c6F rfl c65 c66)) (c5F rfl (c6F rfl c67 c68) (c6F rfl c69 c70))))) (c2T rfl (c3F rfl (c4F rfl (c5F rfl (c6F rfl c71 c72) (c6F rfl c73 c74)) (c5F rfl (c6F rfl c75 c76) (c6F rfl c77 c78))) (c4F rfl (c5F rfl (c6F rfl c79 c80) (c6F rfl c81 c82)) (c5F rfl (c6F rfl c83 c84) (c6F rfl c85 c86)))))))
  have ht_5 : checkT0 2 5 3 = false := (c0T rfl (c1T rfl (c2F rfl (c3F rfl (c4F rfl c87 c88) (c4F rfl (c5F rfl c89 c90) (c5F rfl c91 (c6F rfl c92 c93)))) (c3F rfl (c4F rfl (c5F rfl c94 c95) (c5F rfl c96 (c6F rfl c97 c98))) (c4F rfl (c5F rfl c99 (c6F rfl c100 c101)) (c5F rfl (c6F rfl c102 c103) (c6F rfl c104 c105)))))))
  have ht_6 : checkT0 2 5 11 = false := (c0T rfl (c1T rfl (c2T rfl (c3F rfl c106 (c4F rfl c107 c108)))))
  simp only [OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2, OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.subT2, List.all_cons, List.all_nil, Bool.and_true, checkTripleE0, ht_0, ht_1, ht_2, ht_3, ht_4, ht_5, ht_6]
  rfl
