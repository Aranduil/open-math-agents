import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1. -/
open private checkTripleNy
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.subT1 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1

open A0Ny23Decide

private theorem c0 : checkT1 0 0 9 false = false := by decide +kernel
private theorem c1 : checkT2 0 0 9 true false = false := by decide +kernel
private theorem c2 : checkT4 0 0 9 true true false false = false := by decide +kernel
private theorem c3 : checkT5 0 0 9 true true false true false = false := by decide +kernel
private theorem c4 : checkT6 0 0 9 true true false true true false = false := by decide +kernel
private theorem c5 : checkT6 0 0 9 true true false true true true = false := by decide +kernel
private theorem c6 : checkT2 0 4 8 false false = false := by decide +kernel
private theorem c7 : checkT3 0 4 8 false true false = false := by decide +kernel
private theorem c8 : checkT3 0 4 8 false true true = false := by decide +kernel
private theorem c9 : checkT3 0 4 8 true false false = false := by decide +kernel
private theorem c10 : checkT3 0 4 8 true false true = false := by decide +kernel
private theorem c11 : checkT4 0 4 8 true true false false = false := by decide +kernel
private theorem c12 : checkT5 0 4 8 true true false true false = false := by decide +kernel
private theorem c13 : checkT6 0 4 8 true true false true true false = false := by decide +kernel
private theorem c14 : checkT6 0 4 8 true true false true true true = false := by decide +kernel
private theorem c15 : checkT4 0 4 8 true true true false = false := by decide +kernel
private theorem c16 : checkT5 0 4 8 true true true true false = false := by decide +kernel
private theorem c17 : checkT6 0 4 8 true true true true true false = false := by decide +kernel
private theorem c18 : checkT7 0 4 8 true true true true true true false = false := by decide +kernel
private theorem c19 : checkT7 0 4 8 true true true true true true true = false := by decide +kernel
private theorem c20 : checkT2 0 4 9 false false = false := by decide +kernel
private theorem c21 : checkT4 0 4 9 false true false false = false := by decide +kernel
private theorem c22 : checkT5 0 4 9 false true false true false = false := by decide +kernel
private theorem c23 : checkT6 0 4 9 false true false true true false = false := by decide +kernel
private theorem c24 : checkT7 0 4 9 false true false true true true false = false := by decide +kernel
private theorem c25 : checkT7 0 4 9 false true false true true true true = false := by decide +kernel
private theorem c26 : checkT4 0 4 9 true false false false = false := by decide +kernel
private theorem c27 : checkT5 0 4 9 true false false true false = false := by decide +kernel
private theorem c28 : checkT6 0 4 9 true false false true true false = false := by decide +kernel
private theorem c29 : checkT7 0 4 9 true false false true true true false = false := by decide +kernel
private theorem c30 : checkT7 0 4 9 true false false true true true true = false := by decide +kernel
private theorem c31 : checkT5 0 4 9 true true false false false = false := by decide +kernel
private theorem c32 : checkT6 0 4 9 true true false false true false = false := by decide +kernel
private theorem c33 : checkT7 0 4 9 true true false false true true false = false := by decide +kernel
private theorem c34 : checkT7 0 4 9 true true false false true true true = false := by decide +kernel
private theorem c35 : checkT6 0 4 9 true true false true false false = false := by decide +kernel
private theorem c36 : checkT7 0 4 9 true true false true false true false = false := by decide +kernel
private theorem c37 : checkT7 0 4 9 true true false true false true true = false := by decide +kernel
private theorem c38 : checkT7 0 4 9 true true false true true false false = false := by decide +kernel
private theorem c39 : checkT7 0 4 9 true true false true true false true = false := by decide +kernel
private theorem c40 : checkT7 0 4 9 true true false true true true false = false := by decide +kernel
private theorem c41 : checkT7 0 4 9 true true false true true true true = false := by decide +kernel
private theorem c42 : checkT2 0 4 10 false false = false := by decide +kernel
private theorem c43 : checkT3 0 4 10 false true false = false := by decide +kernel
private theorem c44 : checkT4 0 4 10 false true true false = false := by decide +kernel
private theorem c45 : checkT5 0 4 10 false true true true false = false := by decide +kernel
private theorem c46 : checkT5 0 4 10 false true true true true = false := by decide +kernel
private theorem c47 : checkT4 0 4 10 true false false false = false := by decide +kernel
private theorem c48 : checkT4 0 4 10 true false false true = false := by decide +kernel
private theorem c49 : checkT4 0 4 10 true false true false = false := by decide +kernel
private theorem c50 : checkT5 0 4 10 true false true true false = false := by decide +kernel
private theorem c51 : checkT7 0 4 10 true false true true true false false = false := by decide +kernel
private theorem c52 : checkT7 0 4 10 true false true true true false true = false := by decide +kernel
private theorem c53 : checkT5 0 4 10 true true false false false = false := by decide +kernel
private theorem c54 : checkT5 0 4 10 true true false false true = false := by decide +kernel
private theorem c55 : checkT5 0 4 10 true true false true false = false := by decide +kernel
private theorem c56 : checkT7 0 4 10 true true false true true false false = false := by decide +kernel
private theorem c57 : checkT7 0 4 10 true true false true true false true = false := by decide +kernel
private theorem c58 : checkT5 0 4 10 true true true false false = false := by decide +kernel
private theorem c59 : checkT7 0 4 10 true true true false true false false = false := by decide +kernel
private theorem c60 : checkT7 0 4 10 true true true false true false true = false := by decide +kernel
private theorem c61 : checkT5 0 4 10 true true true true false = false := by decide +kernel
private theorem c62 : checkT7 0 4 10 true true true true true false false = false := by decide +kernel
private theorem c63 : checkT7 0 4 10 true true true true true false true = false := by decide +kernel
private theorem c64 : checkT2 0 4 11 false false = false := by decide +kernel
private theorem c65 : checkT4 0 4 11 false true false false = false := by decide +kernel
private theorem c66 : checkT5 0 4 11 false true false true false = false := by decide +kernel
private theorem c67 : checkT7 0 4 11 false true false true true false false = false := by decide +kernel
private theorem c68 : checkT7 0 4 11 false true false true true false true = false := by decide +kernel
private theorem c69 : checkT3 0 5 8 false false false = false := by decide +kernel
private theorem c70 : checkT4 0 5 8 false false true false = false := by decide +kernel
private theorem c71 : checkT5 0 5 8 false false true true false = false := by decide +kernel
private theorem c72 : checkT6 0 5 8 false false true true true false = false := by decide +kernel
private theorem c73 : checkT6 0 5 8 false false true true true true = false := by decide +kernel
private theorem c74 : checkT4 0 5 8 true false false false = false := by decide +kernel
private theorem c75 : checkT5 0 5 8 true false false true false = false := by decide +kernel
private theorem c76 : checkT6 0 5 8 true false false true true false = false := by decide +kernel
private theorem c77 : checkT7 0 5 8 true false false true true true false = false := by decide +kernel
private theorem c78 : checkT7 0 5 8 true false false true true true true = false := by decide +kernel
private theorem c79 : checkT5 0 5 8 true false true false false = false := by decide +kernel
private theorem c80 : checkT6 0 5 8 true false true false true false = false := by decide +kernel
private theorem c81 : checkT6 0 5 8 true false true false true true = false := by decide +kernel
private theorem c82 : checkT5 0 5 8 true false true true false = false := by decide +kernel
private theorem c83 : checkT7 0 5 8 true false true true true false false = false := by decide +kernel
private theorem c84 : checkT7 0 5 8 true false true true true false true = false := by decide +kernel
private theorem c85 : checkT7 0 5 8 true false true true true true false = false := by decide +kernel
private theorem c86 : checkT7 0 5 8 true false true true true true true = false := by decide +kernel
private theorem c87 : checkT4 0 5 11 false false false false = false := by decide +kernel
private theorem c88 : checkT5 0 5 11 false false false true false = false := by decide +kernel
private theorem c89 : checkT5 0 5 11 false false false true true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  have ht_0 : checkT0 0 0 9 = false := (c0F rfl c0 (c1F rfl c1 (c2T rfl (c3F rfl c2 (c4F rfl c3 (c5F rfl c4 c5))))))
  have ht_1 : checkT0 0 4 8 = false := (c0F rfl (c1F rfl c6 (c2F rfl c7 c8)) (c1F rfl (c2F rfl c9 c10) (c2F rfl (c3F rfl c11 (c4F rfl c12 (c5F rfl c13 c14))) (c3F rfl c15 (c4F rfl c16 (c5F rfl c17 (c6F rfl c18 c19)))))))
  have ht_2 : checkT0 0 4 9 = false := (c0F rfl (c1F rfl c20 (c2T rfl (c3F rfl c21 (c4F rfl c22 (c5F rfl c23 (c6F rfl c24 c25)))))) (c1F rfl (c2T rfl (c3F rfl c26 (c4F rfl c27 (c5F rfl c28 (c6F rfl c29 c30))))) (c2T rfl (c3F rfl (c4F rfl c31 (c5F rfl c32 (c6F rfl c33 c34))) (c4F rfl (c5F rfl c35 (c6F rfl c36 c37)) (c5F rfl (c6F rfl c38 c39) (c6F rfl c40 c41)))))))
  have ht_3 : checkT0 0 4 10 = false := (c0F rfl (c1F rfl c42 (c2F rfl c43 (c3F rfl c44 (c4F rfl c45 c46)))) (c1F rfl (c2F rfl (c3F rfl c47 c48) (c3F rfl c49 (c4F rfl c50 (c5T rfl (c6F rfl c51 c52))))) (c2F rfl (c3F rfl (c4F rfl c53 c54) (c4F rfl c55 (c5T rfl (c6F rfl c56 c57)))) (c3F rfl (c4F rfl c58 (c5T rfl (c6F rfl c59 c60))) (c4F rfl c61 (c5T rfl (c6F rfl c62 c63)))))))
  have ht_4 : checkT0 0 4 11 = false := (c0T rfl (c1F rfl c64 (c2T rfl (c3F rfl c65 (c4F rfl c66 (c5T rfl (c6F rfl c67 c68)))))))
  have ht_5 : checkT0 0 5 8 = false := (c0F rfl (c1T rfl (c2F rfl c69 (c3F rfl c70 (c4F rfl c71 (c5F rfl c72 c73))))) (c1T rfl (c2F rfl (c3F rfl c74 (c4F rfl c75 (c5F rfl c76 (c6F rfl c77 c78)))) (c3F rfl (c4F rfl c79 (c5F rfl c80 c81)) (c4F rfl c82 (c5F rfl (c6F rfl c83 c84) (c6F rfl c85 c86)))))))
  have ht_6 : checkT0 0 5 11 = false := (c0T rfl (c1T rfl (c2T rfl (c3F rfl c87 (c4F rfl c88 c89)))))
  simp only [OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1, OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.subT1, List.all_cons, List.all_nil, Bool.and_true, checkTripleNy, ht_0, ht_1, ht_2, ht_3, ht_4, ht_5, ht_6]
  rfl
