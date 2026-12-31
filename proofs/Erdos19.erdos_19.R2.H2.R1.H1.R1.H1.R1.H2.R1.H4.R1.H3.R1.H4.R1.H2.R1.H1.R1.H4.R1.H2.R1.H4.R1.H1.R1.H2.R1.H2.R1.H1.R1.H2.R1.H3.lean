import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3. -/
open private checkTripleNy
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.subT3 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

open A0Ny23Decide

private theorem c0 : checkT6 6 5 9 false false false false false false = false := by decide +kernel
private theorem c1 : checkT6 6 5 9 false false false false false true = false := by decide +kernel
private theorem c2 : checkT6 6 5 9 false false false true false false = false := by decide +kernel
private theorem c3 : checkT7 6 5 9 false false false true false true false = false := by decide +kernel
private theorem c4 : checkT7 6 5 9 false false false true false true true = false := by decide +kernel
private theorem c5 : checkT7 6 5 9 true false false false false false false = false := by decide +kernel
private theorem c6 : checkT7 6 5 9 true false false false false false true = false := by decide +kernel
private theorem c7 : checkT7 6 5 9 true false false false false true false = false := by decide +kernel
private theorem c8 : checkT7 6 5 9 true false false false false true true = false := by decide +kernel
private theorem c9 : checkT7 6 5 9 true false false true false false false = false := by decide +kernel
private theorem c10 : checkT7 6 5 9 true false false true false false true = false := by decide +kernel
private theorem c11 : checkT7 6 5 9 true false false true false true false = false := by decide +kernel
private theorem c12 : checkT7 6 5 9 true false false true false true true = false := by decide +kernel
private theorem c13 : checkT3 6 8 16 false false false = false := by decide +kernel
private theorem c14 : checkT4 6 8 16 false false true false = false := by decide +kernel
private theorem c15 : checkT4 6 8 16 false false true true = false := by decide +kernel
private theorem c16 : checkT4 6 8 16 false true false false = false := by decide +kernel
private theorem c17 : checkT6 6 8 16 false true false true false false = false := by decide +kernel
private theorem c18 : checkT7 6 8 16 false true false true false true false = false := by decide +kernel
private theorem c19 : checkT7 6 8 16 false true false true false true true = false := by decide +kernel
private theorem c20 : checkT6 6 8 16 false true true false false false = false := by decide +kernel
private theorem c21 : checkT7 6 8 16 false true true false false true false = false := by decide +kernel
private theorem c22 : checkT7 6 8 16 false true true false false true true = false := by decide +kernel
private theorem c23 : checkT6 6 8 16 false true true true false false = false := by decide +kernel
private theorem c24 : checkT7 6 8 16 false true true true false true false = false := by decide +kernel
private theorem c25 : checkT7 6 8 16 false true true true false true true = false := by decide +kernel
private theorem c26 : checkT4 6 8 16 true false false false = false := by decide +kernel
private theorem c27 : checkT6 6 8 16 true false false true false false = false := by decide +kernel
private theorem c28 : checkT7 6 8 16 true false false true false true false = false := by decide +kernel
private theorem c29 : checkT7 6 8 16 true false false true false true true = false := by decide +kernel
private theorem c30 : checkT6 6 8 16 true false true false false false = false := by decide +kernel
private theorem c31 : checkT7 6 8 16 true false true false false true false = false := by decide +kernel
private theorem c32 : checkT7 6 8 16 true false true false false true true = false := by decide +kernel
private theorem c33 : checkT6 6 8 16 true false true true false false = false := by decide +kernel
private theorem c34 : checkT7 6 8 16 true false true true false true false = false := by decide +kernel
private theorem c35 : checkT7 6 8 16 true false true true false true true = false := by decide +kernel
private theorem c36 : checkT7 6 8 16 true true false false false false false = false := by decide +kernel
private theorem c37 : checkT7 6 8 16 true true false false false false true = false := by decide +kernel
private theorem c38 : checkT7 6 8 16 true true false false false true false = false := by decide +kernel
private theorem c39 : checkT7 6 8 16 true true false false false true true = false := by decide +kernel
private theorem c40 : checkT7 6 8 16 true true false true false false false = false := by decide +kernel
private theorem c41 : checkT7 6 8 16 true true false true false false true = false := by decide +kernel
private theorem c42 : checkT7 6 8 16 true true false true false true false = false := by decide +kernel
private theorem c43 : checkT7 6 8 16 true true false true false true true = false := by decide +kernel
private theorem c44 : checkT7 6 8 16 true true true false false false false = false := by decide +kernel
private theorem c45 : checkT7 6 8 16 true true true false false false true = false := by decide +kernel
private theorem c46 : checkT7 6 8 16 true true true false false true false = false := by decide +kernel
private theorem c47 : checkT7 6 8 16 true true true false false true true = false := by decide +kernel
private theorem c48 : checkT7 6 8 16 true true true true false false false = false := by decide +kernel
private theorem c49 : checkT7 6 8 16 true true true true false false true = false := by decide +kernel
private theorem c50 : checkT7 6 8 16 true true true true false true false = false := by decide +kernel
private theorem c51 : checkT7 6 8 16 true true true true false true true = false := by decide +kernel
private theorem c52 : checkT6 6 9 17 false false false false false false = false := by decide +kernel
private theorem c53 : checkT7 6 9 17 false false false false false true false = false := by decide +kernel
private theorem c54 : checkT7 6 9 17 false false false false false true true = false := by decide +kernel
private theorem c55 : checkT6 6 9 17 false true false false false false = false := by decide +kernel
private theorem c56 : checkT7 6 9 17 false true false false false true false = false := by decide +kernel
private theorem c57 : checkT7 6 9 17 false true false false false true true = false := by decide +kernel
private theorem c58 : checkT7 6 9 17 true false false false false false false = false := by decide +kernel
private theorem c59 : checkT7 6 9 17 true false false false false false true = false := by decide +kernel
private theorem c60 : checkT7 6 9 17 true false false false false true false = false := by decide +kernel
private theorem c61 : checkT7 6 9 17 true false false false false true true = false := by decide +kernel
private theorem c62 : checkT7 6 9 17 true true false false false false false = false := by decide +kernel
private theorem c63 : checkT7 6 9 17 true true false false false false true = false := by decide +kernel
private theorem c64 : checkT7 6 9 17 true true false false false true false = false := by decide +kernel
private theorem c65 : checkT7 6 9 17 true true false false false true true = false := by decide +kernel
private theorem c66 : checkT3 8 8 8 false false false = false := by decide +kernel
private theorem c67 : checkT3 8 8 8 false false true = false := by decide +kernel
private theorem c68 : checkT4 8 8 8 false true false false = false := by decide +kernel
private theorem c69 : checkT5 8 8 8 false true false true false = false := by decide +kernel
private theorem c70 : checkT6 8 8 8 false true false true true false = false := by decide +kernel
private theorem c71 : checkT6 8 8 8 false true false true true true = false := by decide +kernel
private theorem c72 : checkT4 8 8 8 false true true false = false := by decide +kernel
private theorem c73 : checkT5 8 8 8 false true true true false = false := by decide +kernel
private theorem c74 : checkT6 8 8 8 false true true true true false = false := by decide +kernel
private theorem c75 : checkT6 8 8 8 false true true true true true = false := by decide +kernel
private theorem c76 : checkT4 8 8 8 true false false false = false := by decide +kernel
private theorem c77 : checkT5 8 8 8 true false false true false = false := by decide +kernel
private theorem c78 : checkT6 8 8 8 true false false true true false = false := by decide +kernel
private theorem c79 : checkT6 8 8 8 true false false true true true = false := by decide +kernel
private theorem c80 : checkT4 8 8 8 true false true false = false := by decide +kernel
private theorem c81 : checkT5 8 8 8 true false true true false = false := by decide +kernel
private theorem c82 : checkT6 8 8 8 true false true true true false = false := by decide +kernel
private theorem c83 : checkT6 8 8 8 true false true true true true = false := by decide +kernel
private theorem c84 : checkT5 8 8 8 true true false false false = false := by decide +kernel
private theorem c85 : checkT6 8 8 8 true true false false true false = false := by decide +kernel
private theorem c86 : checkT6 8 8 8 true true false false true true = false := by decide +kernel
private theorem c87 : checkT6 8 8 8 true true false true false false = false := by decide +kernel
private theorem c88 : checkT6 8 8 8 true true false true false true = false := by decide +kernel
private theorem c89 : checkT7 8 8 8 true true false true true false false = false := by decide +kernel
private theorem c90 : checkT7 8 8 8 true true false true true false true = false := by decide +kernel
private theorem c91 : checkT7 8 8 8 true true false true true true false = false := by decide +kernel
private theorem c92 : checkT7 8 8 8 true true false true true true true = false := by decide +kernel
private theorem c93 : checkT5 8 8 8 true true true false false = false := by decide +kernel
private theorem c94 : checkT6 8 8 8 true true true false true false = false := by decide +kernel
private theorem c95 : checkT6 8 8 8 true true true false true true = false := by decide +kernel
private theorem c96 : checkT6 8 8 8 true true true true false false = false := by decide +kernel
private theorem c97 : checkT6 8 8 8 true true true true false true = false := by decide +kernel
private theorem c98 : checkT7 8 8 8 true true true true true false false = false := by decide +kernel
private theorem c99 : checkT7 8 8 8 true true true true true false true = false := by decide +kernel
private theorem c100 : checkT7 8 8 8 true true true true true true false = false := by decide +kernel
private theorem c101 : checkT7 8 8 8 true true true true true true true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
  have ht_0 : checkT0 6 5 9 = false := (c0F rfl (c1T rfl (c2T rfl (c3F rfl (c4T rfl (c5F rfl c0 c1)) (c4T rfl (c5F rfl c2 (c6F rfl c3 c4)))))) (c1T rfl (c2T rfl (c3F rfl (c4T rfl (c5F rfl (c6F rfl c5 c6) (c6F rfl c7 c8))) (c4T rfl (c5F rfl (c6F rfl c9 c10) (c6F rfl c11 c12)))))))
  have ht_1 : checkT0 6 8 16 = false := (c0F rfl (c1F rfl (c2F rfl c13 (c3F rfl c14 c15)) (c2F rfl (c3F rfl c16 (c4T rfl (c5F rfl c17 (c6F rfl c18 c19)))) (c3F rfl (c4T rfl (c5F rfl c20 (c6F rfl c21 c22))) (c4T rfl (c5F rfl c23 (c6F rfl c24 c25)))))) (c1F rfl (c2F rfl (c3F rfl c26 (c4T rfl (c5F rfl c27 (c6F rfl c28 c29)))) (c3F rfl (c4T rfl (c5F rfl c30 (c6F rfl c31 c32))) (c4T rfl (c5F rfl c33 (c6F rfl c34 c35))))) (c2F rfl (c3F rfl (c4T rfl (c5F rfl (c6F rfl c36 c37) (c6F rfl c38 c39))) (c4T rfl (c5F rfl (c6F rfl c40 c41) (c6F rfl c42 c43)))) (c3F rfl (c4T rfl (c5F rfl (c6F rfl c44 c45) (c6F rfl c46 c47))) (c4T rfl (c5F rfl (c6F rfl c48 c49) (c6F rfl c50 c51)))))))
  have ht_2 : checkT0 6 9 17 = false := (c0F rfl (c1F rfl (c2T rfl (c3T rfl (c4T rfl (c5F rfl c52 (c6F rfl c53 c54))))) (c2T rfl (c3T rfl (c4T rfl (c5F rfl c55 (c6F rfl c56 c57)))))) (c1F rfl (c2T rfl (c3T rfl (c4T rfl (c5F rfl (c6F rfl c58 c59) (c6F rfl c60 c61))))) (c2T rfl (c3T rfl (c4T rfl (c5F rfl (c6F rfl c62 c63) (c6F rfl c64 c65)))))))
  have ht_3 : checkT0 8 8 8 = false := (c0F rfl (c1F rfl (c2F rfl c66 c67) (c2F rfl (c3F rfl c68 (c4F rfl c69 (c5F rfl c70 c71))) (c3F rfl c72 (c4F rfl c73 (c5F rfl c74 c75))))) (c1F rfl (c2F rfl (c3F rfl c76 (c4F rfl c77 (c5F rfl c78 c79))) (c3F rfl c80 (c4F rfl c81 (c5F rfl c82 c83)))) (c2F rfl (c3F rfl (c4F rfl c84 (c5F rfl c85 c86)) (c4F rfl (c5F rfl c87 c88) (c5F rfl (c6F rfl c89 c90) (c6F rfl c91 c92)))) (c3F rfl (c4F rfl c93 (c5F rfl c94 c95)) (c4F rfl (c5F rfl c96 c97) (c5F rfl (c6F rfl c98 c99) (c6F rfl c100 c101)))))))
  simp only [OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3, OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.subT3, List.all_cons, List.all_nil, Bool.and_true, checkTripleNy, ht_0, ht_1, ht_2, ht_3]
  rfl
