import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.R1.H4. -/
open private checkTripleNy
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.subT4 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1

open A0Ny23Decide

private theorem c0 : checkT3 8 12 18 false false false = false := by decide +kernel
private theorem c1 : checkT4 8 12 18 false false true false = false := by decide +kernel
private theorem c2 : checkT5 8 12 18 false false true true false = false := by decide +kernel
private theorem c3 : checkT6 8 12 18 false false true true true false = false := by decide +kernel
private theorem c4 : checkT6 8 12 18 false false true true true true = false := by decide +kernel
private theorem c5 : checkT4 8 12 18 false true false false = false := by decide +kernel
private theorem c6 : checkT5 8 12 18 false true false true false = false := by decide +kernel
private theorem c7 : checkT6 8 12 18 false true false true true false = false := by decide +kernel
private theorem c8 : checkT7 8 12 18 false true false true true true false = false := by decide +kernel
private theorem c9 : checkT5 8 12 18 false true true false false = false := by decide +kernel
private theorem c10 : checkT6 8 12 18 false true true false true false = false := by decide +kernel
private theorem c11 : checkT7 8 12 18 false true true false true true false = false := by decide +kernel
private theorem c12 : checkT5 8 12 18 false true true true false = false := by decide +kernel
private theorem c13 : checkT6 8 12 18 false true true true true false = false := by decide +kernel
private theorem c14 : checkT7 8 12 18 false true true true true true false = false := by decide +kernel
private theorem c15 : checkT4 8 12 18 true false false false = false := by decide +kernel
private theorem c16 : checkT5 8 12 18 true false false true false = false := by decide +kernel
private theorem c17 : checkT6 8 12 18 true false false true true false = false := by decide +kernel
private theorem c18 : checkT6 8 12 18 true false false true true true = false := by decide +kernel
private theorem c19 : checkT5 8 12 18 true false true false false = false := by decide +kernel
private theorem c20 : checkT6 8 12 18 true false true false true false = false := by decide +kernel
private theorem c21 : checkT6 8 12 18 true false true false true true = false := by decide +kernel
private theorem c22 : checkT5 8 12 18 true false true true false = false := by decide +kernel
private theorem c23 : checkT6 8 12 18 true false true true true false = false := by decide +kernel
private theorem c24 : checkT7 8 12 18 true false true true true true false = false := by decide +kernel
private theorem c25 : checkT5 8 12 18 true true false false false = false := by decide +kernel
private theorem c26 : checkT6 8 12 18 true true false false true false = false := by decide +kernel
private theorem c27 : checkT7 8 12 18 true true false false true true false = false := by decide +kernel
private theorem c28 : checkT6 8 12 18 true true false true false false = false := by decide +kernel
private theorem c29 : checkT6 8 12 18 true true false true false true = false := by decide +kernel
private theorem c30 : checkT7 8 12 18 true true false true true false false = false := by decide +kernel
private theorem c31 : checkT7 8 12 18 true true false true true true false = false := by decide +kernel
private theorem c32 : checkT6 8 12 18 true true true false false false = false := by decide +kernel
private theorem c33 : checkT6 8 12 18 true true true false false true = false := by decide +kernel
private theorem c34 : checkT7 8 12 18 true true true false true false false = false := by decide +kernel
private theorem c35 : checkT7 8 12 18 true true true false true true false = false := by decide +kernel
private theorem c36 : checkT6 8 12 18 true true true true false false = false := by decide +kernel
private theorem c37 : checkT7 8 12 18 true true true true false true false = false := by decide +kernel
private theorem c38 : checkT7 8 12 18 true true true true true false false = false := by decide +kernel
private theorem c39 : checkT7 8 12 18 true true true true true true false = false := by decide +kernel
private theorem c40 : checkT4 8 13 16 false false false false = false := by decide +kernel
private theorem c41 : checkT5 8 13 16 false false false true false = false := by decide +kernel
private theorem c42 : checkT6 8 13 16 false false false true true false = false := by decide +kernel
private theorem c43 : checkT6 8 13 16 false false false true true true = false := by decide +kernel
private theorem c44 : checkT5 8 13 16 true false false false false = false := by decide +kernel
private theorem c45 : checkT6 8 13 16 true false false false true false = false := by decide +kernel
private theorem c46 : checkT6 8 13 16 true false false false true true = false := by decide +kernel
private theorem c47 : checkT6 8 13 16 true false false true false false = false := by decide +kernel
private theorem c48 : checkT6 8 13 16 true false false true false true = false := by decide +kernel
private theorem c49 : checkT7 8 13 16 true false false true true false false = false := by decide +kernel
private theorem c50 : checkT7 8 13 16 true false false true true false true = false := by decide +kernel
private theorem c51 : checkT7 8 13 16 true false false true true true false = false := by decide +kernel
private theorem c52 : checkT7 8 13 16 true false false true true true true = false := by decide +kernel
private theorem c53 : checkT3 8 20 19 false false false = false := by decide +kernel
private theorem c54 : checkT3 8 20 19 false false true = false := by decide +kernel
private theorem c55 : checkT5 8 20 19 false true false false false = false := by decide +kernel
private theorem c56 : checkT6 8 20 19 false true false false true false = false := by decide +kernel
private theorem c57 : checkT6 8 20 19 false true false false true true = false := by decide +kernel
private theorem c58 : checkT5 8 20 19 false true true false false = false := by decide +kernel
private theorem c59 : checkT6 8 20 19 false true true false true false = false := by decide +kernel
private theorem c60 : checkT7 8 20 19 false true true false true true false = false := by decide +kernel
private theorem c61 : checkT2 10 9 19 false false = false := by decide +kernel
private theorem c62 : checkT2 10 9 19 false true = false := by decide +kernel
private theorem c63 : checkT3 10 12 17 false false false = false := by decide +kernel
private theorem c64 : checkT5 10 12 17 false false true false false = false := by decide +kernel
private theorem c65 : checkT7 10 12 17 false false true false true false false = false := by decide +kernel
private theorem c66 : checkT7 10 12 17 false false true false true false true = false := by decide +kernel
private theorem c67 : checkT5 10 12 17 false true false false false = false := by decide +kernel
private theorem c68 : checkT7 10 12 17 false true false false true false false = false := by decide +kernel
private theorem c69 : checkT7 10 12 17 false true false false true false true = false := by decide +kernel
private theorem c70 : checkT7 10 12 17 false true true false false false false = false := by decide +kernel
private theorem c71 : checkT7 10 12 17 false true true false false false true = false := by decide +kernel
private theorem c72 : checkT7 10 12 17 false true true false true false false = false := by decide +kernel
private theorem c73 : checkT7 10 12 17 false true true false true false true = false := by decide +kernel
private theorem c74 : checkT5 10 12 17 true false false false false = false := by decide +kernel
private theorem c75 : checkT7 10 12 17 true false false false true false false = false := by decide +kernel
private theorem c76 : checkT7 10 12 17 true false false false true false true = false := by decide +kernel
private theorem c77 : checkT7 10 12 17 true false true false false false false = false := by decide +kernel
private theorem c78 : checkT7 10 12 17 true false true false false false true = false := by decide +kernel
private theorem c79 : checkT7 10 12 17 true false true false true false false = false := by decide +kernel
private theorem c80 : checkT7 10 12 17 true false true false true false true = false := by decide +kernel
private theorem c81 : checkT7 10 12 17 true true false false false false false = false := by decide +kernel
private theorem c82 : checkT7 10 12 17 true true false false false false true = false := by decide +kernel
private theorem c83 : checkT7 10 12 17 true true false false true false false = false := by decide +kernel
private theorem c84 : checkT7 10 12 17 true true false false true false true = false := by decide +kernel
private theorem c85 : checkT7 10 12 17 true true true false false false false = false := by decide +kernel
private theorem c86 : checkT7 10 12 17 true true true false false false true = false := by decide +kernel
private theorem c87 : checkT7 10 12 17 true true true false true false false = false := by decide +kernel
private theorem c88 : checkT7 10 12 17 true true true false true false true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H4 := by
  have ht_0 : checkT0 8 12 18 = false := (c0F rfl (c1F rfl (c2F rfl c0 (c3F rfl c1 (c4F rfl c2 (c5F rfl c3 c4)))) (c2F rfl (c3F rfl c5 (c4F rfl c6 (c5F rfl c7 (c6T rfl c8)))) (c3F rfl (c4F rfl c9 (c5F rfl c10 (c6T rfl c11))) (c4F rfl c12 (c5F rfl c13 (c6T rfl c14)))))) (c1F rfl (c2F rfl (c3F rfl c15 (c4F rfl c16 (c5F rfl c17 c18))) (c3F rfl (c4F rfl c19 (c5F rfl c20 c21)) (c4F rfl c22 (c5F rfl c23 (c6T rfl c24))))) (c2F rfl (c3F rfl (c4F rfl c25 (c5F rfl c26 (c6T rfl c27))) (c4F rfl (c5F rfl c28 c29) (c5F rfl (c6T rfl c30) (c6T rfl c31)))) (c3F rfl (c4F rfl (c5F rfl c32 c33) (c5F rfl (c6T rfl c34) (c6T rfl c35))) (c4F rfl (c5F rfl c36 (c6T rfl c37)) (c5F rfl (c6T rfl c38) (c6T rfl c39)))))))
  have ht_1 : checkT0 8 13 16 = false := (c0F rfl (c1T rfl (c2T rfl (c3F rfl c40 (c4F rfl c41 (c5F rfl c42 c43))))) (c1T rfl (c2T rfl (c3F rfl (c4F rfl c44 (c5F rfl c45 c46)) (c4F rfl (c5F rfl c47 c48) (c5F rfl (c6F rfl c49 c50) (c6F rfl c51 c52)))))))
  have ht_2 : checkT0 8 20 19 = false := (c0T rfl (c1F rfl (c2F rfl c53 c54) (c2F rfl (c3T rfl (c4F rfl c55 (c5F rfl c56 c57))) (c3T rfl (c4F rfl c58 (c5F rfl c59 (c6T rfl c60)))))))
  have ht_3 : checkT0 10 9 19 = false := (c0T rfl (c1F rfl c61 c62))
  have ht_4 : checkT0 10 12 17 = false := (c0F rfl (c1F rfl (c2F rfl c63 (c3T rfl (c4F rfl c64 (c5T rfl (c6F rfl c65 c66))))) (c2F rfl (c3T rfl (c4F rfl c67 (c5T rfl (c6F rfl c68 c69)))) (c3T rfl (c4F rfl (c5T rfl (c6F rfl c70 c71)) (c5T rfl (c6F rfl c72 c73)))))) (c1F rfl (c2F rfl (c3T rfl (c4F rfl c74 (c5T rfl (c6F rfl c75 c76)))) (c3T rfl (c4F rfl (c5T rfl (c6F rfl c77 c78)) (c5T rfl (c6F rfl c79 c80))))) (c2F rfl (c3T rfl (c4F rfl (c5T rfl (c6F rfl c81 c82)) (c5T rfl (c6F rfl c83 c84)))) (c3T rfl (c4F rfl (c5T rfl (c6F rfl c85 c86)) (c5T rfl (c6F rfl c87 c88)))))))
  simp only [OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H4, OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.subT4, List.all_cons, List.all_nil, Bool.and_true, checkTripleNy, ht_0, ht_1, ht_2, ht_3, ht_4]
  rfl
