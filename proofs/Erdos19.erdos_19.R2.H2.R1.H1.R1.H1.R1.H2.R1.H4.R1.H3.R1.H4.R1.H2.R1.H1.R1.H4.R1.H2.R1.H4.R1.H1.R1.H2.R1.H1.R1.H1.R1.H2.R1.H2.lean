import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2 (91 decide+kernel calls). -/
open private checkTripleE0
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.subT2 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

open A0E0Decide

private theorem c0 : checkT4 2 9 16 false false false false = false := by decide +kernel
private theorem c1 : checkT5 2 9 16 false false false true false = false := by decide +kernel
private theorem c2 : checkT6 2 9 16 false false false true true false = false := by decide +kernel
private theorem c3 : checkT6 2 9 16 false false false true true true = false := by decide +kernel
private theorem c4 : checkT5 2 9 16 false true false false false = false := by decide +kernel
private theorem c5 : checkT6 2 9 16 false true false false true false = false := by decide +kernel
private theorem c6 : checkT7 2 9 16 false true false false true true false = false := by decide +kernel
private theorem c7 : checkT7 2 9 16 false true false false true true true = false := by decide +kernel
private theorem c8 : checkT6 2 9 16 false true false true false false = false := by decide +kernel
private theorem c9 : checkT7 2 9 16 false true false true false true false = false := by decide +kernel
private theorem c10 : checkT7 2 9 16 false true false true false true true = false := by decide +kernel
private theorem c11 : checkT7 2 9 16 false true false true true false false = false := by decide +kernel
private theorem c12 : checkT7 2 9 16 false true false true true false true = false := by decide +kernel
private theorem c13 : checkT7 2 9 16 false true false true true true false = false := by decide +kernel
private theorem c14 : checkT7 2 9 16 false true false true true true true = false := by decide +kernel
private theorem c15 : checkT5 2 9 16 true false false false false = false := by decide +kernel
private theorem c16 : checkT6 2 9 16 true false false false true false = false := by decide +kernel
private theorem c17 : checkT7 2 9 16 true false false false true true false = false := by decide +kernel
private theorem c18 : checkT7 2 9 16 true false false false true true true = false := by decide +kernel
private theorem c19 : checkT6 2 9 16 true false false true false false = false := by decide +kernel
private theorem c20 : checkT7 2 9 16 true false false true false true false = false := by decide +kernel
private theorem c21 : checkT7 2 9 16 true false false true false true true = false := by decide +kernel
private theorem c22 : checkT7 2 9 16 true false false true true false false = false := by decide +kernel
private theorem c23 : checkT7 2 9 16 true false false true true false true = false := by decide +kernel
private theorem c24 : checkT7 2 9 16 true false false true true true false = false := by decide +kernel
private theorem c25 : checkT7 2 9 16 true false false true true true true = false := by decide +kernel
private theorem c26 : checkT7 2 9 16 true true false false false false false = false := by decide +kernel
private theorem c27 : checkT7 2 9 16 true true false false false false true = false := by decide +kernel
private theorem c28 : checkT7 2 9 16 true true false false false true false = false := by decide +kernel
private theorem c29 : checkT7 2 9 16 true true false false false true true = false := by decide +kernel
private theorem c30 : checkT7 2 9 16 true true false false true false false = false := by decide +kernel
private theorem c31 : checkT7 2 9 16 true true false false true false true = false := by decide +kernel
private theorem c32 : checkT7 2 9 16 true true false false true true false = false := by decide +kernel
private theorem c33 : checkT7 2 9 16 true true false false true true true = false := by decide +kernel
private theorem c34 : checkT7 2 9 16 true true false true false false false = false := by decide +kernel
private theorem c35 : checkT7 2 9 16 true true false true false false true = false := by decide +kernel
private theorem c36 : checkT7 2 9 16 true true false true false true false = false := by decide +kernel
private theorem c37 : checkT7 2 9 16 true true false true false true true = false := by decide +kernel
private theorem c38 : checkT7 2 9 16 true true false true true false false = false := by decide +kernel
private theorem c39 : checkT7 2 9 16 true true false true true false true = false := by decide +kernel
private theorem c40 : checkT7 2 9 16 true true false true true true false = false := by decide +kernel
private theorem c41 : checkT7 2 9 16 true true false true true true true = false := by decide +kernel
private theorem c42 : checkT4 2 12 3 false false false false = false := by decide +kernel
private theorem c43 : checkT5 2 12 3 false false false true false = false := by decide +kernel
private theorem c44 : checkT5 2 12 3 false false false true true = false := by decide +kernel
private theorem c45 : checkT4 2 12 3 false false true false = false := by decide +kernel
private theorem c46 : checkT5 2 12 3 false false true true false = false := by decide +kernel
private theorem c47 : checkT6 2 12 3 false false true true true false = false := by decide +kernel
private theorem c48 : checkT6 2 12 3 false false true true true true = false := by decide +kernel
private theorem c49 : checkT5 2 12 3 false true false false false = false := by decide +kernel
private theorem c50 : checkT5 2 12 3 false true false false true = false := by decide +kernel
private theorem c51 : checkT6 2 12 3 false true false true false false = false := by decide +kernel
private theorem c52 : checkT7 2 12 3 false true false true false true false = false := by decide +kernel
private theorem c53 : checkT7 2 12 3 false true false true false true true = false := by decide +kernel
private theorem c54 : checkT6 2 12 3 false true false true true false = false := by decide +kernel
private theorem c55 : checkT7 2 12 3 false true false true true true false = false := by decide +kernel
private theorem c56 : checkT7 2 12 3 false true false true true true true = false := by decide +kernel
private theorem c57 : checkT6 2 12 3 false true true false false false = false := by decide +kernel
private theorem c58 : checkT6 2 12 3 false true true false false true = false := by decide +kernel
private theorem c59 : checkT6 2 12 3 false true true false true false = false := by decide +kernel
private theorem c60 : checkT7 2 12 3 false true true false true true false = false := by decide +kernel
private theorem c61 : checkT7 2 12 3 false true true false true true true = false := by decide +kernel
private theorem c62 : checkT6 2 12 3 false true true true false false = false := by decide +kernel
private theorem c63 : checkT7 2 12 3 false true true true false true false = false := by decide +kernel
private theorem c64 : checkT7 2 12 3 false true true true false true true = false := by decide +kernel
private theorem c65 : checkT7 2 12 3 false true true true true false false = false := by decide +kernel
private theorem c66 : checkT7 2 12 3 false true true true true false true = false := by decide +kernel
private theorem c67 : checkT7 2 12 3 false true true true true true false = false := by decide +kernel
private theorem c68 : checkT7 2 12 3 false true true true true true true = false := by decide +kernel
private theorem c69 : checkT2 2 12 11 false false = false := by decide +kernel
private theorem c70 : checkT4 2 12 11 false true false false = false := by decide +kernel
private theorem c71 : checkT5 2 12 11 false true false true false = false := by decide +kernel
private theorem c72 : checkT7 2 12 11 false true false true true false false = false := by decide +kernel
private theorem c73 : checkT7 2 12 11 false true false true true false true = false := by decide +kernel
private theorem c74 : checkT2 2 12 19 false false = false := by decide +kernel
private theorem c75 : checkT3 2 12 19 false true false = false := by decide +kernel
private theorem c76 : checkT5 2 12 19 false true true false false = false := by decide +kernel
private theorem c77 : checkT6 2 12 19 false true true false true false = false := by decide +kernel
private theorem c78 : checkT6 2 12 19 false true true false true true = false := by decide +kernel
private theorem c79 : checkT1 2 13 10 false = false := by decide +kernel
private theorem c80 : checkT4 2 13 10 true false false false = false := by decide +kernel
private theorem c81 : checkT5 2 13 10 true false false true false = false := by decide +kernel
private theorem c82 : checkT7 2 13 10 true false false true true false false = false := by decide +kernel
private theorem c83 : checkT7 2 13 10 true false false true true false true = false := by decide +kernel
private theorem c84 : checkT0 2 13 19 = false := by decide +kernel
private theorem c85 : checkT4 6 5 11 false false false false = false := by decide +kernel
private theorem c86 : checkT4 6 5 11 false false false true = false := by decide +kernel
private theorem c87 : checkT2 6 8 11 false false = false := by decide +kernel
private theorem c88 : checkT4 6 8 11 false true false false = false := by decide +kernel
private theorem c89 : checkT7 6 8 11 false true false true false false false = false := by decide +kernel
private theorem c90 : checkT7 6 8 11 false true false true false false true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  have ht_0 : checkT0 2 9 16 = false := (c0F rfl (c1F rfl (c2T rfl (c3F rfl c0 (c4F rfl c1 (c5F rfl c2 c3)))) (c2T rfl (c3F rfl (c4F rfl c4 (c5F rfl c5 (c6F rfl c6 c7))) (c4F rfl (c5F rfl c8 (c6F rfl c9 c10)) (c5F rfl (c6F rfl c11 c12) (c6F rfl c13 c14)))))) (c1F rfl (c2T rfl (c3F rfl (c4F rfl c15 (c5F rfl c16 (c6F rfl c17 c18))) (c4F rfl (c5F rfl c19 (c6F rfl c20 c21)) (c5F rfl (c6F rfl c22 c23) (c6F rfl c24 c25))))) (c2T rfl (c3F rfl (c4F rfl (c5F rfl (c6F rfl c26 c27) (c6F rfl c28 c29)) (c5F rfl (c6F rfl c30 c31) (c6F rfl c32 c33))) (c4F rfl (c5F rfl (c6F rfl c34 c35) (c6F rfl c36 c37)) (c5F rfl (c6F rfl c38 c39) (c6F rfl c40 c41)))))))
  have ht_1 : checkT0 2 12 3 = false := (c0T rfl (c1F rfl (c2F rfl (c3F rfl c42 (c4F rfl c43 c44)) (c3F rfl c45 (c4F rfl c46 (c5F rfl c47 c48)))) (c2F rfl (c3F rfl (c4F rfl c49 c50) (c4F rfl (c5F rfl c51 (c6F rfl c52 c53)) (c5F rfl c54 (c6F rfl c55 c56)))) (c3F rfl (c4F rfl (c5F rfl c57 c58) (c5F rfl c59 (c6F rfl c60 c61))) (c4F rfl (c5F rfl c62 (c6F rfl c63 c64)) (c5F rfl (c6F rfl c65 c66) (c6F rfl c67 c68)))))))
  have ht_2 : checkT0 2 12 11 = false := (c0T rfl (c1F rfl c69 (c2T rfl (c3F rfl c70 (c4F rfl c71 (c5T rfl (c6F rfl c72 c73)))))))
  have ht_3 : checkT0 2 12 19 = false := (c0T rfl (c1F rfl c74 (c2F rfl c75 (c3T rfl (c4F rfl c76 (c5F rfl c77 c78))))))
  have ht_4 : checkT0 2 13 10 = false := (c0F rfl c79 (c1T rfl (c2T rfl (c3F rfl c80 (c4F rfl c81 (c5T rfl (c6F rfl c82 c83)))))))
  have ht_5 : checkT0 2 13 19 = false := c84
  have ht_6 : checkT0 6 5 11 = false := (c0T rfl (c1T rfl (c2T rfl (c3F rfl c85 c86))))
  have ht_7 : checkT0 6 8 11 = false := (c0T rfl (c1F rfl c87 (c2T rfl (c3F rfl c88 (c4T rfl (c5T rfl (c6F rfl c89 c90)))))))
  simp only [OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2, OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.subT2, List.all_cons, List.all_nil, Bool.and_true, checkTripleE0, ht_0, ht_1, ht_2, ht_3, ht_4, ht_5, ht_6, ht_7]
  rfl
