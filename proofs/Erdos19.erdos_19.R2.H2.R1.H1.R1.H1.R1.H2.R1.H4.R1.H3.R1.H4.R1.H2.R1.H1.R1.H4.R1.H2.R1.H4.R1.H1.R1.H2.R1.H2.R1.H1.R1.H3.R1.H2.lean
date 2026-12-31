import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2. -/
open private checkTripleNy
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.subT2 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1

open A0Ny23Decide

private theorem c0 : checkT2 0 8 17 false false = false := by decide +kernel
private theorem c1 : checkT3 0 8 17 false true false = false := by decide +kernel
private theorem c2 : checkT5 0 8 17 false true true false false = false := by decide +kernel
private theorem c3 : checkT6 0 8 17 false true true false true false = false := by decide +kernel
private theorem c4 : checkT6 0 8 17 false true true false true true = false := by decide +kernel
private theorem c5 : checkT3 0 8 17 true false false = false := by decide +kernel
private theorem c6 : checkT5 0 8 17 true false true false false = false := by decide +kernel
private theorem c7 : checkT6 0 8 17 true false true false true false = false := by decide +kernel
private theorem c8 : checkT6 0 8 17 true false true false true true = false := by decide +kernel
private theorem c9 : checkT5 0 8 17 true true false false false = false := by decide +kernel
private theorem c10 : checkT6 0 8 17 true true false false true false = false := by decide +kernel
private theorem c11 : checkT7 0 8 17 true true false false true true false = false := by decide +kernel
private theorem c12 : checkT7 0 8 17 true true false false true true true = false := by decide +kernel
private theorem c13 : checkT6 0 8 17 true true true false false false = false := by decide +kernel
private theorem c14 : checkT6 0 8 17 true true true false false true = false := by decide +kernel
private theorem c15 : checkT7 0 8 17 true true true false true false false = false := by decide +kernel
private theorem c16 : checkT7 0 8 17 true true true false true false true = false := by decide +kernel
private theorem c17 : checkT7 0 8 17 true true true false true true false = false := by decide +kernel
private theorem c18 : checkT7 0 8 17 true true true false true true true = false := by decide +kernel
private theorem c19 : checkT2 0 8 18 false false = false := by decide +kernel
private theorem c20 : checkT3 0 8 18 false true false = false := by decide +kernel
private theorem c21 : checkT4 0 8 18 false true true false = false := by decide +kernel
private theorem c22 : checkT4 0 8 18 false true true true = false := by decide +kernel
private theorem c23 : checkT3 0 8 18 true false false = false := by decide +kernel
private theorem c24 : checkT4 0 8 18 true false true false = false := by decide +kernel
private theorem c25 : checkT4 0 8 18 true false true true = false := by decide +kernel
private theorem c26 : checkT4 0 8 18 true true false false = false := by decide +kernel
private theorem c27 : checkT5 0 8 18 true true false true false = false := by decide +kernel
private theorem c28 : checkT6 0 8 18 true true false true true false = false := by decide +kernel
private theorem c29 : checkT6 0 8 18 true true false true true true = false := by decide +kernel
private theorem c30 : checkT5 0 8 18 true true true false false = false := by decide +kernel
private theorem c31 : checkT6 0 8 18 true true true false true false = false := by decide +kernel
private theorem c32 : checkT6 0 8 18 true true true false true true = false := by decide +kernel
private theorem c33 : checkT5 0 8 18 true true true true false = false := by decide +kernel
private theorem c34 : checkT6 0 8 18 true true true true true false = false := by decide +kernel
private theorem c35 : checkT6 0 8 18 true true true true true true = false := by decide +kernel
private theorem c36 : checkT2 0 9 18 false false = false := by decide +kernel
private theorem c37 : checkT4 0 9 18 false true false false = false := by decide +kernel
private theorem c38 : checkT5 0 9 18 false true false true false = false := by decide +kernel
private theorem c39 : checkT6 0 9 18 false true false true true false = false := by decide +kernel
private theorem c40 : checkT6 0 9 18 false true false true true true = false := by decide +kernel
private theorem c41 : checkT4 0 9 18 true false false false = false := by decide +kernel
private theorem c42 : checkT5 0 9 18 true false false true false = false := by decide +kernel
private theorem c43 : checkT6 0 9 18 true false false true true false = false := by decide +kernel
private theorem c44 : checkT6 0 9 18 true false false true true true = false := by decide +kernel
private theorem c45 : checkT5 0 9 18 true true false false false = false := by decide +kernel
private theorem c46 : checkT6 0 9 18 true true false false true false = false := by decide +kernel
private theorem c47 : checkT7 0 9 18 true true false false true true false = false := by decide +kernel
private theorem c48 : checkT6 0 9 18 true true false true false false = false := by decide +kernel
private theorem c49 : checkT6 0 9 18 true true false true false true = false := by decide +kernel
private theorem c50 : checkT7 0 9 18 true true false true true false false = false := by decide +kernel
private theorem c51 : checkT7 0 9 18 true true false true true true false = false := by decide +kernel
private theorem c52 : checkT2 0 12 10 false false = false := by decide +kernel
private theorem c53 : checkT4 0 12 10 false true false false = false := by decide +kernel
private theorem c54 : checkT4 0 12 10 false true false true = false := by decide +kernel
private theorem c55 : checkT4 0 12 10 false true true false = false := by decide +kernel
private theorem c56 : checkT5 0 12 10 false true true true false = false := by decide +kernel
private theorem c57 : checkT5 0 12 10 false true true true true = false := by decide +kernel
private theorem c58 : checkT4 0 12 10 true false false false = false := by decide +kernel
private theorem c59 : checkT4 0 12 10 true false false true = false := by decide +kernel
private theorem c60 : checkT4 0 12 10 true false true false = false := by decide +kernel
private theorem c61 : checkT5 0 12 10 true false true true false = false := by decide +kernel
private theorem c62 : checkT7 0 12 10 true false true true true false false = false := by decide +kernel
private theorem c63 : checkT7 0 12 10 true false true true true false true = false := by decide +kernel
private theorem c64 : checkT5 0 12 10 true true false false false = false := by decide +kernel
private theorem c65 : checkT5 0 12 10 true true false false true = false := by decide +kernel
private theorem c66 : checkT5 0 12 10 true true false true false = false := by decide +kernel
private theorem c67 : checkT7 0 12 10 true true false true true false false = false := by decide +kernel
private theorem c68 : checkT7 0 12 10 true true false true true false true = false := by decide +kernel
private theorem c69 : checkT5 0 12 10 true true true false false = false := by decide +kernel
private theorem c70 : checkT7 0 12 10 true true true false true false false = false := by decide +kernel
private theorem c71 : checkT7 0 12 10 true true true false true false true = false := by decide +kernel
private theorem c72 : checkT5 0 12 10 true true true true false = false := by decide +kernel
private theorem c73 : checkT7 0 12 10 true true true true true false false = false := by decide +kernel
private theorem c74 : checkT7 0 12 10 true true true true true false true = false := by decide +kernel
private theorem c75 : checkT4 2 1 3 false false false false = false := by decide +kernel
private theorem c76 : checkT5 2 1 3 false false false true false = false := by decide +kernel
private theorem c77 : checkT5 2 1 3 false false false true true = false := by decide +kernel
private theorem c78 : checkT5 2 1 3 false false true false false = false := by decide +kernel
private theorem c79 : checkT5 2 1 3 false false true false true = false := by decide +kernel
private theorem c80 : checkT6 2 1 3 false false true true false false = false := by decide +kernel
private theorem c81 : checkT6 2 1 3 false false true true false true = false := by decide +kernel
private theorem c82 : checkT6 2 1 3 false false true true true false = false := by decide +kernel
private theorem c83 : checkT7 2 1 3 false false true true true true false = false := by decide +kernel
private theorem c84 : checkT7 2 1 3 false false true true true true true = false := by decide +kernel
private theorem c85 : checkT4 2 1 3 false true false false = false := by decide +kernel
private theorem c86 : checkT5 2 1 3 false true false true false = false := by decide +kernel
private theorem c87 : checkT6 2 1 3 false true false true true false = false := by decide +kernel
private theorem c88 : checkT6 2 1 3 false true false true true true = false := by decide +kernel
private theorem c89 : checkT5 2 1 3 false true true false false = false := by decide +kernel
private theorem c90 : checkT6 2 1 3 false true true false true false = false := by decide +kernel
private theorem c91 : checkT6 2 1 3 false true true false true true = false := by decide +kernel
private theorem c92 : checkT6 2 1 3 false true true true false false = false := by decide +kernel
private theorem c93 : checkT7 2 1 3 false true true true false true false = false := by decide +kernel
private theorem c94 : checkT7 2 1 3 false true true true false true true = false := by decide +kernel
private theorem c95 : checkT6 2 1 3 false true true true true false = false := by decide +kernel
private theorem c96 : checkT7 2 1 3 false true true true true true false = false := by decide +kernel
private theorem c97 : checkT7 2 1 3 false true true true true true true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  have ht_0 : checkT0 0 8 17 = false := (c0F rfl (c1F rfl c0 (c2F rfl c1 (c3T rfl (c4F rfl c2 (c5F rfl c3 c4))))) (c1F rfl (c2F rfl c5 (c3T rfl (c4F rfl c6 (c5F rfl c7 c8)))) (c2F rfl (c3T rfl (c4F rfl c9 (c5F rfl c10 (c6F rfl c11 c12)))) (c3T rfl (c4F rfl (c5F rfl c13 c14) (c5F rfl (c6F rfl c15 c16) (c6F rfl c17 c18)))))))
  have ht_1 : checkT0 0 8 18 = false := (c0F rfl (c1F rfl c19 (c2F rfl c20 (c3F rfl c21 c22))) (c1F rfl (c2F rfl c23 (c3F rfl c24 c25)) (c2F rfl (c3F rfl c26 (c4F rfl c27 (c5F rfl c28 c29))) (c3F rfl (c4F rfl c30 (c5F rfl c31 c32)) (c4F rfl c33 (c5F rfl c34 c35))))))
  have ht_2 : checkT0 0 9 18 = false := (c0F rfl (c1F rfl c36 (c2T rfl (c3F rfl c37 (c4F rfl c38 (c5F rfl c39 c40))))) (c1F rfl (c2T rfl (c3F rfl c41 (c4F rfl c42 (c5F rfl c43 c44)))) (c2T rfl (c3F rfl (c4F rfl c45 (c5F rfl c46 (c6T rfl c47))) (c4F rfl (c5F rfl c48 c49) (c5F rfl (c6T rfl c50) (c6T rfl c51)))))))
  have ht_3 : checkT0 0 12 10 = false := (c0F rfl (c1F rfl c52 (c2F rfl (c3F rfl c53 c54) (c3F rfl c55 (c4F rfl c56 c57)))) (c1F rfl (c2F rfl (c3F rfl c58 c59) (c3F rfl c60 (c4F rfl c61 (c5T rfl (c6F rfl c62 c63))))) (c2F rfl (c3F rfl (c4F rfl c64 c65) (c4F rfl c66 (c5T rfl (c6F rfl c67 c68)))) (c3F rfl (c4F rfl c69 (c5T rfl (c6F rfl c70 c71))) (c4F rfl c72 (c5T rfl (c6F rfl c73 c74)))))))
  have ht_4 : checkT0 2 1 3 = false := (c0T rfl (c1F rfl (c2F rfl (c3F rfl c75 (c4F rfl c76 c77)) (c3F rfl (c4F rfl c78 c79) (c4F rfl (c5F rfl c80 c81) (c5F rfl c82 (c6F rfl c83 c84))))) (c2F rfl (c3F rfl c85 (c4F rfl c86 (c5F rfl c87 c88))) (c3F rfl (c4F rfl c89 (c5F rfl c90 c91)) (c4F rfl (c5F rfl c92 (c6F rfl c93 c94)) (c5F rfl c95 (c6F rfl c96 c97)))))))
  simp only [OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2, OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.subT2, List.all_cons, List.all_nil, Bool.and_true, checkTripleNy, ht_0, ht_1, ht_2, ht_3, ht_4]
  rfl
