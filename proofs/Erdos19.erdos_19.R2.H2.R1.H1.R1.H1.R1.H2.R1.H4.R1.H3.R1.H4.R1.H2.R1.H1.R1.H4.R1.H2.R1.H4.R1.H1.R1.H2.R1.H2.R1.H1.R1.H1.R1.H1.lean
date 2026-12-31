import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1. -/
open private checkTripleNy
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.subT1 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

open A0Ny23Decide

private theorem c0 : checkT1 0 0 1 false = false := by decide +kernel
private theorem c1 : checkT2 0 0 1 true false = false := by decide +kernel
private theorem c2 : checkT3 0 0 1 true true false = false := by decide +kernel
private theorem c3 : checkT3 0 0 1 true true true = false := by decide +kernel
private theorem c4 : checkT2 0 0 3 false false = false := by decide +kernel
private theorem c5 : checkT3 0 0 3 false true false = false := by decide +kernel
private theorem c6 : checkT4 0 0 3 false true true false = false := by decide +kernel
private theorem c7 : checkT5 0 0 3 false true true true false = false := by decide +kernel
private theorem c8 : checkT5 0 0 3 false true true true true = false := by decide +kernel
private theorem c9 : checkT2 0 1 2 false false = false := by decide +kernel
private theorem c10 : checkT3 0 1 2 false true false = false := by decide +kernel
private theorem c11 : checkT4 0 1 2 false true true false = false := by decide +kernel
private theorem c12 : checkT5 0 1 2 false true true true false = false := by decide +kernel
private theorem c13 : checkT5 0 1 2 false true true true true = false := by decide +kernel
private theorem c14 : checkT3 0 1 2 true false false = false := by decide +kernel
private theorem c15 : checkT4 0 1 2 true false true false = false := by decide +kernel
private theorem c16 : checkT5 0 1 2 true false true true false = false := by decide +kernel
private theorem c17 : checkT5 0 1 2 true false true true true = false := by decide +kernel
private theorem c18 : checkT4 0 1 2 true true false false = false := by decide +kernel
private theorem c19 : checkT5 0 1 2 true true false true false = false := by decide +kernel
private theorem c20 : checkT6 0 1 2 true true false true true false = false := by decide +kernel
private theorem c21 : checkT6 0 1 2 true true false true true true = false := by decide +kernel
private theorem c22 : checkT5 0 1 2 true true true false false = false := by decide +kernel
private theorem c23 : checkT5 0 1 2 true true true false true = false := by decide +kernel
private theorem c24 : checkT5 0 1 2 true true true true false = false := by decide +kernel
private theorem c25 : checkT6 0 1 2 true true true true true false = false := by decide +kernel
private theorem c26 : checkT7 0 1 2 true true true true true true false = false := by decide +kernel
private theorem c27 : checkT7 0 1 2 true true true true true true true = false := by decide +kernel
private theorem c28 : checkT3 0 1 3 false false false = false := by decide +kernel
private theorem c29 : checkT4 0 1 3 false false true false = false := by decide +kernel
private theorem c30 : checkT5 0 1 3 false false true true false = false := by decide +kernel
private theorem c31 : checkT5 0 1 3 false false true true true = false := by decide +kernel
private theorem c32 : checkT4 0 1 3 false true false false = false := by decide +kernel
private theorem c33 : checkT4 0 1 3 false true false true = false := by decide +kernel
private theorem c34 : checkT4 0 1 3 false true true false = false := by decide +kernel
private theorem c35 : checkT5 0 1 3 false true true true false = false := by decide +kernel
private theorem c36 : checkT6 0 1 3 false true true true true false = false := by decide +kernel
private theorem c37 : checkT6 0 1 3 false true true true true true = false := by decide +kernel
private theorem c38 : checkT2 0 1 9 false false = false := by decide +kernel
private theorem c39 : checkT4 0 1 9 false true false false = false := by decide +kernel
private theorem c40 : checkT4 0 1 9 false true false true = false := by decide +kernel
private theorem c41 : checkT4 0 1 9 true false false false = false := by decide +kernel
private theorem c42 : checkT4 0 1 9 true false false true = false := by decide +kernel
private theorem c43 : checkT4 0 1 9 true true false false = false := by decide +kernel
private theorem c44 : checkT5 0 1 9 true true false true false = false := by decide +kernel
private theorem c45 : checkT5 0 1 9 true true false true true = false := by decide +kernel
private theorem c46 : checkT2 0 1 11 false false = false := by decide +kernel
private theorem c47 : checkT4 0 1 11 false true false false = false := by decide +kernel
private theorem c48 : checkT4 0 1 11 false true false true = false := by decide +kernel
private theorem c49 : checkT3 0 4 3 false false false = false := by decide +kernel
private theorem c50 : checkT4 0 4 3 false false true false = false := by decide +kernel
private theorem c51 : checkT5 0 4 3 false false true true false = false := by decide +kernel
private theorem c52 : checkT6 0 4 3 false false true true true false = false := by decide +kernel
private theorem c53 : checkT7 0 4 3 false false true true true true false = false := by decide +kernel
private theorem c54 : checkT7 0 4 3 false false true true true true true = false := by decide +kernel
private theorem c55 : checkT4 0 4 3 false true false false = false := by decide +kernel
private theorem c56 : checkT5 0 4 3 false true false true false = false := by decide +kernel
private theorem c57 : checkT6 0 4 3 false true false true true false = false := by decide +kernel
private theorem c58 : checkT7 0 4 3 false true false true true true false = false := by decide +kernel
private theorem c59 : checkT7 0 4 3 false true false true true true true = false := by decide +kernel
private theorem c60 : checkT5 0 4 3 false true true false false = false := by decide +kernel
private theorem c61 : checkT6 0 4 3 false true true false true false = false := by decide +kernel
private theorem c62 : checkT7 0 4 3 false true true false true true false = false := by decide +kernel
private theorem c63 : checkT7 0 4 3 false true true false true true true = false := by decide +kernel
private theorem c64 : checkT6 0 4 3 false true true true false false = false := by decide +kernel
private theorem c65 : checkT7 0 4 3 false true true true false true false = false := by decide +kernel
private theorem c66 : checkT7 0 4 3 false true true true false true true = false := by decide +kernel
private theorem c67 : checkT7 0 4 3 false true true true true false false = false := by decide +kernel
private theorem c68 : checkT7 0 4 3 false true true true true false true = false := by decide +kernel
private theorem c69 : checkT7 0 4 3 false true true true true true false = false := by decide +kernel
private theorem c70 : checkT7 0 4 3 false true true true true true true = false := by decide +kernel
private theorem c71 : checkT4 0 5 3 false false false false = false := by decide +kernel
private theorem c72 : checkT5 0 5 3 false false false true false = false := by decide +kernel
private theorem c73 : checkT6 0 5 3 false false false true true false = false := by decide +kernel
private theorem c74 : checkT6 0 5 3 false false false true true true = false := by decide +kernel
private theorem c75 : checkT5 0 5 3 false false true false false = false := by decide +kernel
private theorem c76 : checkT6 0 5 3 false false true false true false = false := by decide +kernel
private theorem c77 : checkT6 0 5 3 false false true false true true = false := by decide +kernel
private theorem c78 : checkT6 0 5 3 false false true true false false = false := by decide +kernel
private theorem c79 : checkT6 0 5 3 false false true true false true = false := by decide +kernel
private theorem c80 : checkT6 0 5 3 false false true true true false = false := by decide +kernel
private theorem c81 : checkT7 0 5 3 false false true true true true false = false := by decide +kernel
private theorem c82 : checkT7 0 5 3 false false true true true true true = false := by decide +kernel
private theorem c83 : checkT4 0 5 9 false false false false = false := by decide +kernel
private theorem c84 : checkT5 0 5 9 false false false true false = false := by decide +kernel
private theorem c85 : checkT6 0 5 9 false false false true true false = false := by decide +kernel
private theorem c86 : checkT6 0 5 9 false false false true true true = false := by decide +kernel
private theorem c87 : checkT5 0 5 9 true false false false false = false := by decide +kernel
private theorem c88 : checkT5 0 5 9 true false false false true = false := by decide +kernel
private theorem c89 : checkT5 0 5 9 true false false true false = false := by decide +kernel
private theorem c90 : checkT6 0 5 9 true false false true true false = false := by decide +kernel
private theorem c91 : checkT6 0 5 9 true false false true true true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  have ht_0 : checkT0 0 0 1 = false := (c0F rfl c0 (c1F rfl c1 (c2F rfl c2 c3)))
  have ht_1 : checkT0 0 0 3 = false := (c0T rfl (c1F rfl c4 (c2F rfl c5 (c3F rfl c6 (c4F rfl c7 c8)))))
  have ht_2 : checkT0 0 1 2 = false := (c0F rfl (c1F rfl c9 (c2F rfl c10 (c3F rfl c11 (c4F rfl c12 c13)))) (c1F rfl (c2F rfl c14 (c3F rfl c15 (c4F rfl c16 c17))) (c2F rfl (c3F rfl c18 (c4F rfl c19 (c5F rfl c20 c21))) (c3F rfl (c4F rfl c22 c23) (c4F rfl c24 (c5F rfl c25 (c6F rfl c26 c27)))))))
  have ht_3 : checkT0 0 1 3 = false := (c0T rfl (c1F rfl (c2F rfl c28 (c3F rfl c29 (c4F rfl c30 c31))) (c2F rfl (c3F rfl c32 c33) (c3F rfl c34 (c4F rfl c35 (c5F rfl c36 c37))))))
  have ht_4 : checkT0 0 1 9 = false := (c0F rfl (c1F rfl c38 (c2T rfl (c3F rfl c39 c40))) (c1F rfl (c2T rfl (c3F rfl c41 c42)) (c2T rfl (c3F rfl c43 (c4F rfl c44 c45)))))
  have ht_5 : checkT0 0 1 11 = false := (c0T rfl (c1F rfl c46 (c2T rfl (c3F rfl c47 c48))))
  have ht_6 : checkT0 0 4 3 = false := (c0T rfl (c1F rfl (c2F rfl c49 (c3F rfl c50 (c4F rfl c51 (c5F rfl c52 (c6F rfl c53 c54))))) (c2F rfl (c3F rfl c55 (c4F rfl c56 (c5F rfl c57 (c6F rfl c58 c59)))) (c3F rfl (c4F rfl c60 (c5F rfl c61 (c6F rfl c62 c63))) (c4F rfl (c5F rfl c64 (c6F rfl c65 c66)) (c5F rfl (c6F rfl c67 c68) (c6F rfl c69 c70)))))))
  have ht_7 : checkT0 0 5 3 = false := (c0T rfl (c1T rfl (c2F rfl (c3F rfl c71 (c4F rfl c72 (c5F rfl c73 c74))) (c3F rfl (c4F rfl c75 (c5F rfl c76 c77)) (c4F rfl (c5F rfl c78 c79) (c5F rfl c80 (c6F rfl c81 c82)))))))
  have ht_8 : checkT0 0 5 9 = false := (c0F rfl (c1T rfl (c2T rfl (c3F rfl c83 (c4F rfl c84 (c5F rfl c85 c86))))) (c1T rfl (c2T rfl (c3F rfl (c4F rfl c87 c88) (c4F rfl c89 (c5F rfl c90 c91))))))
  simp only [OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1, OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.subT1, List.all_cons, List.all_nil, Bool.and_true, checkTripleNy, ht_0, ht_1, ht_2, ht_3, ht_4, ht_5, ht_6, ht_7, ht_8]
  rfl
