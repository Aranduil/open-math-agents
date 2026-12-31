import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1 (89 decide+kernel calls). -/
open private checkTripleE0
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.subT1 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1

open A0E0Decide

private theorem c0 : checkT1 0 0 8 false = false := by decide +kernel
private theorem c1 : checkT2 0 0 8 true false = false := by decide +kernel
private theorem c2 : checkT2 0 0 8 true true = false := by decide +kernel
private theorem c3 : checkT2 0 1 2 false false = false := by decide +kernel
private theorem c4 : checkT3 0 1 2 false true false = false := by decide +kernel
private theorem c5 : checkT4 0 1 2 false true true false = false := by decide +kernel
private theorem c6 : checkT5 0 1 2 false true true true false = false := by decide +kernel
private theorem c7 : checkT5 0 1 2 false true true true true = false := by decide +kernel
private theorem c8 : checkT3 0 1 2 true false false = false := by decide +kernel
private theorem c9 : checkT4 0 1 2 true false true false = false := by decide +kernel
private theorem c10 : checkT5 0 1 2 true false true true false = false := by decide +kernel
private theorem c11 : checkT5 0 1 2 true false true true true = false := by decide +kernel
private theorem c12 : checkT4 0 1 2 true true false false = false := by decide +kernel
private theorem c13 : checkT5 0 1 2 true true false true false = false := by decide +kernel
private theorem c14 : checkT6 0 1 2 true true false true true false = false := by decide +kernel
private theorem c15 : checkT6 0 1 2 true true false true true true = false := by decide +kernel
private theorem c16 : checkT5 0 1 2 true true true false false = false := by decide +kernel
private theorem c17 : checkT5 0 1 2 true true true false true = false := by decide +kernel
private theorem c18 : checkT5 0 1 2 true true true true false = false := by decide +kernel
private theorem c19 : checkT6 0 1 2 true true true true true false = false := by decide +kernel
private theorem c20 : checkT7 0 1 2 true true true true true true false = false := by decide +kernel
private theorem c21 : checkT7 0 1 2 true true true true true true true = false := by decide +kernel
private theorem c22 : checkT2 0 1 10 false false = false := by decide +kernel
private theorem c23 : checkT3 0 1 10 false true false = false := by decide +kernel
private theorem c24 : checkT4 0 1 10 false true true false = false := by decide +kernel
private theorem c25 : checkT5 0 1 10 false true true true false = false := by decide +kernel
private theorem c26 : checkT5 0 1 10 false true true true true = false := by decide +kernel
private theorem c27 : checkT4 0 1 10 true false false false = false := by decide +kernel
private theorem c28 : checkT4 0 1 10 true false false true = false := by decide +kernel
private theorem c29 : checkT4 0 1 10 true false true false = false := by decide +kernel
private theorem c30 : checkT5 0 1 10 true false true true false = false := by decide +kernel
private theorem c31 : checkT7 0 1 10 true false true true true false false = false := by decide +kernel
private theorem c32 : checkT7 0 1 10 true false true true true false true = false := by decide +kernel
private theorem c33 : checkT5 0 1 10 true true false false false = false := by decide +kernel
private theorem c34 : checkT5 0 1 10 true true false false true = false := by decide +kernel
private theorem c35 : checkT5 0 1 10 true true false true false = false := by decide +kernel
private theorem c36 : checkT7 0 1 10 true true false true true false false = false := by decide +kernel
private theorem c37 : checkT7 0 1 10 true true false true true false true = false := by decide +kernel
private theorem c38 : checkT5 0 1 10 true true true false false = false := by decide +kernel
private theorem c39 : checkT7 0 1 10 true true true false true false false = false := by decide +kernel
private theorem c40 : checkT7 0 1 10 true true true false true false true = false := by decide +kernel
private theorem c41 : checkT5 0 1 10 true true true true false = false := by decide +kernel
private theorem c42 : checkT7 0 1 10 true true true true true false false = false := by decide +kernel
private theorem c43 : checkT7 0 1 10 true true true true true false true = false := by decide +kernel
private theorem c44 : checkT2 0 4 8 false false = false := by decide +kernel
private theorem c45 : checkT3 0 4 8 false true false = false := by decide +kernel
private theorem c46 : checkT3 0 4 8 false true true = false := by decide +kernel
private theorem c47 : checkT3 0 4 8 true false false = false := by decide +kernel
private theorem c48 : checkT3 0 4 8 true false true = false := by decide +kernel
private theorem c49 : checkT4 0 4 8 true true false false = false := by decide +kernel
private theorem c50 : checkT5 0 4 8 true true false true false = false := by decide +kernel
private theorem c51 : checkT6 0 4 8 true true false true true false = false := by decide +kernel
private theorem c52 : checkT6 0 4 8 true true false true true true = false := by decide +kernel
private theorem c53 : checkT4 0 4 8 true true true false = false := by decide +kernel
private theorem c54 : checkT5 0 4 8 true true true true false = false := by decide +kernel
private theorem c55 : checkT6 0 4 8 true true true true true false = false := by decide +kernel
private theorem c56 : checkT7 0 4 8 true true true true true true false = false := by decide +kernel
private theorem c57 : checkT7 0 4 8 true true true true true true true = false := by decide +kernel
private theorem c58 : checkT4 0 5 3 false false false false = false := by decide +kernel
private theorem c59 : checkT5 0 5 3 false false false true false = false := by decide +kernel
private theorem c60 : checkT6 0 5 3 false false false true true false = false := by decide +kernel
private theorem c61 : checkT6 0 5 3 false false false true true true = false := by decide +kernel
private theorem c62 : checkT5 0 5 3 false false true false false = false := by decide +kernel
private theorem c63 : checkT6 0 5 3 false false true false true false = false := by decide +kernel
private theorem c64 : checkT6 0 5 3 false false true false true true = false := by decide +kernel
private theorem c65 : checkT6 0 5 3 false false true true false false = false := by decide +kernel
private theorem c66 : checkT6 0 5 3 false false true true false true = false := by decide +kernel
private theorem c67 : checkT6 0 5 3 false false true true true false = false := by decide +kernel
private theorem c68 : checkT7 0 5 3 false false true true true true false = false := by decide +kernel
private theorem c69 : checkT7 0 5 3 false false true true true true true = false := by decide +kernel
private theorem c70 : checkT4 0 5 11 false false false false = false := by decide +kernel
private theorem c71 : checkT5 0 5 11 false false false true false = false := by decide +kernel
private theorem c72 : checkT5 0 5 11 false false false true true = false := by decide +kernel
private theorem c73 : checkT2 0 8 11 false false = false := by decide +kernel
private theorem c74 : checkT4 0 8 11 false true false false = false := by decide +kernel
private theorem c75 : checkT5 0 8 11 false true false true false = false := by decide +kernel
private theorem c76 : checkT7 0 8 11 false true false true true false false = false := by decide +kernel
private theorem c77 : checkT7 0 8 11 false true false true true false true = false := by decide +kernel
private theorem c78 : checkT2 0 8 19 false false = false := by decide +kernel
private theorem c79 : checkT3 0 8 19 false true false = false := by decide +kernel
private theorem c80 : checkT5 0 8 19 false true true false false = false := by decide +kernel
private theorem c81 : checkT6 0 8 19 false true true false true false = false := by decide +kernel
private theorem c82 : checkT6 0 8 19 false true true false true true = false := by decide +kernel
private theorem c83 : checkT0 0 9 19 = false := by decide +kernel
private theorem c84 : checkT2 0 12 19 false false = false := by decide +kernel
private theorem c85 : checkT3 0 12 19 false true false = false := by decide +kernel
private theorem c86 : checkT5 0 12 19 false true true false false = false := by decide +kernel
private theorem c87 : checkT6 0 12 19 false true true false true false = false := by decide +kernel
private theorem c88 : checkT6 0 12 19 false true true false true true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  have ht_0 : checkT0 0 0 8 = false := (c0F rfl c0 (c1F rfl c1 c2))
  have ht_1 : checkT0 0 1 2 = false := (c0F rfl (c1F rfl c3 (c2F rfl c4 (c3F rfl c5 (c4F rfl c6 c7)))) (c1F rfl (c2F rfl c8 (c3F rfl c9 (c4F rfl c10 c11))) (c2F rfl (c3F rfl c12 (c4F rfl c13 (c5F rfl c14 c15))) (c3F rfl (c4F rfl c16 c17) (c4F rfl c18 (c5F rfl c19 (c6F rfl c20 c21)))))))
  have ht_2 : checkT0 0 1 10 = false := (c0F rfl (c1F rfl c22 (c2F rfl c23 (c3F rfl c24 (c4F rfl c25 c26)))) (c1F rfl (c2F rfl (c3F rfl c27 c28) (c3F rfl c29 (c4F rfl c30 (c5T rfl (c6F rfl c31 c32))))) (c2F rfl (c3F rfl (c4F rfl c33 c34) (c4F rfl c35 (c5T rfl (c6F rfl c36 c37)))) (c3F rfl (c4F rfl c38 (c5T rfl (c6F rfl c39 c40))) (c4F rfl c41 (c5T rfl (c6F rfl c42 c43)))))))
  have ht_3 : checkT0 0 4 8 = false := (c0F rfl (c1F rfl c44 (c2F rfl c45 c46)) (c1F rfl (c2F rfl c47 c48) (c2F rfl (c3F rfl c49 (c4F rfl c50 (c5F rfl c51 c52))) (c3F rfl c53 (c4F rfl c54 (c5F rfl c55 (c6F rfl c56 c57)))))))
  have ht_4 : checkT0 0 5 3 = false := (c0T rfl (c1T rfl (c2F rfl (c3F rfl c58 (c4F rfl c59 (c5F rfl c60 c61))) (c3F rfl (c4F rfl c62 (c5F rfl c63 c64)) (c4F rfl (c5F rfl c65 c66) (c5F rfl c67 (c6F rfl c68 c69)))))))
  have ht_5 : checkT0 0 5 11 = false := (c0T rfl (c1T rfl (c2T rfl (c3F rfl c70 (c4F rfl c71 c72)))))
  have ht_6 : checkT0 0 8 11 = false := (c0T rfl (c1F rfl c73 (c2T rfl (c3F rfl c74 (c4F rfl c75 (c5T rfl (c6F rfl c76 c77)))))))
  have ht_7 : checkT0 0 8 19 = false := (c0T rfl (c1F rfl c78 (c2F rfl c79 (c3T rfl (c4F rfl c80 (c5F rfl c81 c82))))))
  have ht_8 : checkT0 0 9 19 = false := c83
  have ht_9 : checkT0 0 12 19 = false := (c0T rfl (c1F rfl c84 (c2F rfl c85 (c3T rfl (c4F rfl c86 (c5F rfl c87 c88))))))
  simp only [OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1, OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.subT1, List.all_cons, List.all_nil, Bool.and_true, checkTripleE0, ht_0, ht_1, ht_2, ht_3, ht_4, ht_5, ht_6, ht_7, ht_8, ht_9]
  rfl
