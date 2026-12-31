import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.R1.H3. -/
open private checkTripleNy
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.subT3 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1

open A0Ny23Decide

private theorem c0 : checkT3 6 12 18 false false false = false := by decide +kernel
private theorem c1 : checkT3 6 12 18 false false true = false := by decide +kernel
private theorem c2 : checkT3 6 12 18 false true false = false := by decide +kernel
private theorem c3 : checkT3 6 12 18 false true true = false := by decide +kernel
private theorem c4 : checkT3 6 12 18 true false false = false := by decide +kernel
private theorem c5 : checkT3 6 12 18 true false true = false := by decide +kernel
private theorem c6 : checkT4 6 12 18 true true false false = false := by decide +kernel
private theorem c7 : checkT4 6 12 18 true true false true = false := by decide +kernel
private theorem c8 : checkT4 6 12 18 true true true false = false := by decide +kernel
private theorem c9 : checkT4 6 12 18 true true true true = false := by decide +kernel
private theorem c10 : checkT4 8 9 18 false false false false = false := by decide +kernel
private theorem c11 : checkT5 8 9 18 false false false true false = false := by decide +kernel
private theorem c12 : checkT6 8 9 18 false false false true true false = false := by decide +kernel
private theorem c13 : checkT6 8 9 18 false false false true true true = false := by decide +kernel
private theorem c14 : checkT5 8 9 18 false true false false false = false := by decide +kernel
private theorem c15 : checkT6 8 9 18 false true false false true false = false := by decide +kernel
private theorem c16 : checkT7 8 9 18 false true false false true true false = false := by decide +kernel
private theorem c17 : checkT6 8 9 18 false true false true false false = false := by decide +kernel
private theorem c18 : checkT6 8 9 18 false true false true false true = false := by decide +kernel
private theorem c19 : checkT7 8 9 18 false true false true true false false = false := by decide +kernel
private theorem c20 : checkT7 8 9 18 false true false true true true false = false := by decide +kernel
private theorem c21 : checkT5 8 9 18 true false false false false = false := by decide +kernel
private theorem c22 : checkT6 8 9 18 true false false false true false = false := by decide +kernel
private theorem c23 : checkT6 8 9 18 true false false false true true = false := by decide +kernel
private theorem c24 : checkT6 8 9 18 true false false true false false = false := by decide +kernel
private theorem c25 : checkT7 8 9 18 true false false true false true false = false := by decide +kernel
private theorem c26 : checkT7 8 9 18 true false false true true false false = false := by decide +kernel
private theorem c27 : checkT7 8 9 18 true false false true true true false = false := by decide +kernel
private theorem c28 : checkT6 8 9 18 true true false false false false = false := by decide +kernel
private theorem c29 : checkT7 8 9 18 true true false false false true false = false := by decide +kernel
private theorem c30 : checkT7 8 9 18 true true false false true false false = false := by decide +kernel
private theorem c31 : checkT7 8 9 18 true true false false true true false = false := by decide +kernel
private theorem c32 : checkT6 8 9 18 true true false true false false = false := by decide +kernel
private theorem c33 : checkT7 8 9 18 true true false true false true false = false := by decide +kernel
private theorem c34 : checkT7 8 9 18 true true false true true false false = false := by decide +kernel
private theorem c35 : checkT7 8 9 18 true true false true true true false = false := by decide +kernel
private theorem c36 : checkT2 8 9 19 false false = false := by decide +kernel
private theorem c37 : checkT5 8 9 19 false true false false false = false := by decide +kernel
private theorem c38 : checkT6 8 9 19 false true false false true false = false := by decide +kernel
private theorem c39 : checkT6 8 9 19 false true false false true true = false := by decide +kernel
private theorem c40 : checkT3 8 12 16 false false false = false := by decide +kernel
private theorem c41 : checkT4 8 12 16 false false true false = false := by decide +kernel
private theorem c42 : checkT5 8 12 16 false false true true false = false := by decide +kernel
private theorem c43 : checkT6 8 12 16 false false true true true false = false := by decide +kernel
private theorem c44 : checkT6 8 12 16 false false true true true true = false := by decide +kernel
private theorem c45 : checkT4 8 12 16 false true false false = false := by decide +kernel
private theorem c46 : checkT5 8 12 16 false true false true false = false := by decide +kernel
private theorem c47 : checkT6 8 12 16 false true false true true false = false := by decide +kernel
private theorem c48 : checkT7 8 12 16 false true false true true true false = false := by decide +kernel
private theorem c49 : checkT7 8 12 16 false true false true true true true = false := by decide +kernel
private theorem c50 : checkT5 8 12 16 false true true false false = false := by decide +kernel
private theorem c51 : checkT6 8 12 16 false true true false true false = false := by decide +kernel
private theorem c52 : checkT7 8 12 16 false true true false true true false = false := by decide +kernel
private theorem c53 : checkT7 8 12 16 false true true false true true true = false := by decide +kernel
private theorem c54 : checkT5 8 12 16 false true true true false = false := by decide +kernel
private theorem c55 : checkT6 8 12 16 false true true true true false = false := by decide +kernel
private theorem c56 : checkT7 8 12 16 false true true true true true false = false := by decide +kernel
private theorem c57 : checkT7 8 12 16 false true true true true true true = false := by decide +kernel
private theorem c58 : checkT4 8 12 16 true false false false = false := by decide +kernel
private theorem c59 : checkT5 8 12 16 true false false true false = false := by decide +kernel
private theorem c60 : checkT6 8 12 16 true false false true true false = false := by decide +kernel
private theorem c61 : checkT6 8 12 16 true false false true true true = false := by decide +kernel
private theorem c62 : checkT5 8 12 16 true false true false false = false := by decide +kernel
private theorem c63 : checkT6 8 12 16 true false true false true false = false := by decide +kernel
private theorem c64 : checkT6 8 12 16 true false true false true true = false := by decide +kernel
private theorem c65 : checkT5 8 12 16 true false true true false = false := by decide +kernel
private theorem c66 : checkT6 8 12 16 true false true true true false = false := by decide +kernel
private theorem c67 : checkT7 8 12 16 true false true true true true false = false := by decide +kernel
private theorem c68 : checkT7 8 12 16 true false true true true true true = false := by decide +kernel
private theorem c69 : checkT6 8 12 16 true true false false false false = false := by decide +kernel
private theorem c70 : checkT6 8 12 16 true true false false false true = false := by decide +kernel
private theorem c71 : checkT7 8 12 16 true true false false true false false = false := by decide +kernel
private theorem c72 : checkT7 8 12 16 true true false false true false true = false := by decide +kernel
private theorem c73 : checkT7 8 12 16 true true false false true true false = false := by decide +kernel
private theorem c74 : checkT7 8 12 16 true true false false true true true = false := by decide +kernel
private theorem c75 : checkT6 8 12 16 true true false true false false = false := by decide +kernel
private theorem c76 : checkT6 8 12 16 true true false true false true = false := by decide +kernel
private theorem c77 : checkT7 8 12 16 true true false true true false false = false := by decide +kernel
private theorem c78 : checkT7 8 12 16 true true false true true false true = false := by decide +kernel
private theorem c79 : checkT7 8 12 16 true true false true true true false = false := by decide +kernel
private theorem c80 : checkT7 8 12 16 true true false true true true true = false := by decide +kernel
private theorem c81 : checkT6 8 12 16 true true true false false false = false := by decide +kernel
private theorem c82 : checkT6 8 12 16 true true true false false true = false := by decide +kernel
private theorem c83 : checkT7 8 12 16 true true true false true false false = false := by decide +kernel
private theorem c84 : checkT7 8 12 16 true true true false true false true = false := by decide +kernel
private theorem c85 : checkT7 8 12 16 true true true false true true false = false := by decide +kernel
private theorem c86 : checkT7 8 12 16 true true true false true true true = false := by decide +kernel
private theorem c87 : checkT6 8 12 16 true true true true false false = false := by decide +kernel
private theorem c88 : checkT7 8 12 16 true true true true false true false = false := by decide +kernel
private theorem c89 : checkT7 8 12 16 true true true true false true true = false := by decide +kernel
private theorem c90 : checkT7 8 12 16 true true true true true false false = false := by decide +kernel
private theorem c91 : checkT7 8 12 16 true true true true true false true = false := by decide +kernel
private theorem c92 : checkT7 8 12 16 true true true true true true false = false := by decide +kernel
private theorem c93 : checkT7 8 12 16 true true true true true true true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
  have ht_0 : checkT0 6 12 18 = false := (c0F rfl (c1F rfl (c2F rfl c0 c1) (c2F rfl c2 c3)) (c1F rfl (c2F rfl c4 c5) (c2F rfl (c3F rfl c6 c7) (c3F rfl c8 c9))))
  have ht_1 : checkT0 8 9 18 = false := (c0F rfl (c1F rfl (c2T rfl (c3F rfl c10 (c4F rfl c11 (c5F rfl c12 c13)))) (c2T rfl (c3F rfl (c4F rfl c14 (c5F rfl c15 (c6T rfl c16))) (c4F rfl (c5F rfl c17 c18) (c5F rfl (c6T rfl c19) (c6T rfl c20)))))) (c1F rfl (c2T rfl (c3F rfl (c4F rfl c21 (c5F rfl c22 c23)) (c4F rfl (c5F rfl c24 (c6T rfl c25)) (c5F rfl (c6T rfl c26) (c6T rfl c27))))) (c2T rfl (c3F rfl (c4F rfl (c5F rfl c28 (c6T rfl c29)) (c5F rfl (c6T rfl c30) (c6T rfl c31))) (c4F rfl (c5F rfl c32 (c6T rfl c33)) (c5F rfl (c6T rfl c34) (c6T rfl c35)))))))
  have ht_2 : checkT0 8 9 19 = false := (c0T rfl (c1F rfl c36 (c2T rfl (c3T rfl (c4F rfl c37 (c5F rfl c38 c39))))))
  have ht_3 : checkT0 8 12 16 = false := (c0F rfl (c1F rfl (c2F rfl c40 (c3F rfl c41 (c4F rfl c42 (c5F rfl c43 c44)))) (c2F rfl (c3F rfl c45 (c4F rfl c46 (c5F rfl c47 (c6F rfl c48 c49)))) (c3F rfl (c4F rfl c50 (c5F rfl c51 (c6F rfl c52 c53))) (c4F rfl c54 (c5F rfl c55 (c6F rfl c56 c57)))))) (c1F rfl (c2F rfl (c3F rfl c58 (c4F rfl c59 (c5F rfl c60 c61))) (c3F rfl (c4F rfl c62 (c5F rfl c63 c64)) (c4F rfl c65 (c5F rfl c66 (c6F rfl c67 c68))))) (c2F rfl (c3F rfl (c4F rfl (c5F rfl c69 c70) (c5F rfl (c6F rfl c71 c72) (c6F rfl c73 c74))) (c4F rfl (c5F rfl c75 c76) (c5F rfl (c6F rfl c77 c78) (c6F rfl c79 c80)))) (c3F rfl (c4F rfl (c5F rfl c81 c82) (c5F rfl (c6F rfl c83 c84) (c6F rfl c85 c86))) (c4F rfl (c5F rfl c87 (c6F rfl c88 c89)) (c5F rfl (c6F rfl c90 c91) (c6F rfl c92 c93)))))))
  simp only [OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3, OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.subT3, List.all_cons, List.all_nil, Bool.and_true, checkTripleNy, ht_0, ht_1, ht_2, ht_3]
  rfl
