import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2. -/
open private checkTripleNy
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.subT2 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

open A0Ny23Decide

private theorem c0 : checkT3 0 5 10 false false false = false := by decide +kernel
private theorem c1 : checkT4 0 5 10 false false true false = false := by decide +kernel
private theorem c2 : checkT5 0 5 10 false false true true false = false := by decide +kernel
private theorem c3 : checkT7 0 5 10 false false true true true false false = false := by decide +kernel
private theorem c4 : checkT7 0 5 10 false false true true true false true = false := by decide +kernel
private theorem c5 : checkT4 0 5 10 true false false false = false := by decide +kernel
private theorem c6 : checkT5 0 5 10 true false false true false = false := by decide +kernel
private theorem c7 : checkT7 0 5 10 true false false true true false false = false := by decide +kernel
private theorem c8 : checkT7 0 5 10 true false false true true false true = false := by decide +kernel
private theorem c9 : checkT5 0 5 10 true false true false false = false := by decide +kernel
private theorem c10 : checkT7 0 5 10 true false true false true false false = false := by decide +kernel
private theorem c11 : checkT7 0 5 10 true false true false true false true = false := by decide +kernel
private theorem c12 : checkT7 0 5 10 true false true true false false false = false := by decide +kernel
private theorem c13 : checkT7 0 5 10 true false true true false false true = false := by decide +kernel
private theorem c14 : checkT7 0 5 10 true false true true true false false = false := by decide +kernel
private theorem c15 : checkT7 0 5 10 true false true true true false true = false := by decide +kernel
private theorem c16 : checkT2 0 8 8 false false = false := by decide +kernel
private theorem c17 : checkT3 0 8 8 false true false = false := by decide +kernel
private theorem c18 : checkT3 0 8 8 false true true = false := by decide +kernel
private theorem c19 : checkT3 0 8 8 true false false = false := by decide +kernel
private theorem c20 : checkT3 0 8 8 true false true = false := by decide +kernel
private theorem c21 : checkT4 0 8 8 true true false false = false := by decide +kernel
private theorem c22 : checkT5 0 8 8 true true false true false = false := by decide +kernel
private theorem c23 : checkT6 0 8 8 true true false true true false = false := by decide +kernel
private theorem c24 : checkT6 0 8 8 true true false true true true = false := by decide +kernel
private theorem c25 : checkT4 0 8 8 true true true false = false := by decide +kernel
private theorem c26 : checkT5 0 8 8 true true true true false = false := by decide +kernel
private theorem c27 : checkT6 0 8 8 true true true true true false = false := by decide +kernel
private theorem c28 : checkT6 0 8 8 true true true true true true = false := by decide +kernel
private theorem c29 : checkT2 0 8 9 false false = false := by decide +kernel
private theorem c30 : checkT4 0 8 9 false true false false = false := by decide +kernel
private theorem c31 : checkT5 0 8 9 false true false true false = false := by decide +kernel
private theorem c32 : checkT6 0 8 9 false true false true true false = false := by decide +kernel
private theorem c33 : checkT7 0 8 9 false true false true true true false = false := by decide +kernel
private theorem c34 : checkT7 0 8 9 false true false true true true true = false := by decide +kernel
private theorem c35 : checkT4 0 8 9 true false false false = false := by decide +kernel
private theorem c36 : checkT5 0 8 9 true false false true false = false := by decide +kernel
private theorem c37 : checkT6 0 8 9 true false false true true false = false := by decide +kernel
private theorem c38 : checkT7 0 8 9 true false false true true true false = false := by decide +kernel
private theorem c39 : checkT7 0 8 9 true false false true true true true = false := by decide +kernel
private theorem c40 : checkT5 0 8 9 true true false false false = false := by decide +kernel
private theorem c41 : checkT6 0 8 9 true true false false true false = false := by decide +kernel
private theorem c42 : checkT7 0 8 9 true true false false true true false = false := by decide +kernel
private theorem c43 : checkT7 0 8 9 true true false false true true true = false := by decide +kernel
private theorem c44 : checkT6 0 8 9 true true false true false false = false := by decide +kernel
private theorem c45 : checkT7 0 8 9 true true false true false true false = false := by decide +kernel
private theorem c46 : checkT7 0 8 9 true true false true false true true = false := by decide +kernel
private theorem c47 : checkT7 0 8 9 true true false true true false false = false := by decide +kernel
private theorem c48 : checkT7 0 8 9 true true false true true false true = false := by decide +kernel
private theorem c49 : checkT7 0 8 9 true true false true true true false = false := by decide +kernel
private theorem c50 : checkT7 0 8 9 true true false true true true true = false := by decide +kernel
private theorem c51 : checkT2 0 9 17 false false = false := by decide +kernel
private theorem c52 : checkT2 0 9 17 false true = false := by decide +kernel
private theorem c53 : checkT2 0 9 17 true false = false := by decide +kernel
private theorem c54 : checkT5 0 9 17 true true false false false = false := by decide +kernel
private theorem c55 : checkT6 0 9 17 true true false false true false = false := by decide +kernel
private theorem c56 : checkT6 0 9 17 true true false false true true = false := by decide +kernel
private theorem c57 : checkT2 0 12 18 false false = false := by decide +kernel
private theorem c58 : checkT3 0 12 18 false true false = false := by decide +kernel
private theorem c59 : checkT4 0 12 18 false true true false = false := by decide +kernel
private theorem c60 : checkT4 0 12 18 false true true true = false := by decide +kernel
private theorem c61 : checkT3 0 12 18 true false false = false := by decide +kernel
private theorem c62 : checkT4 0 12 18 true false true false = false := by decide +kernel
private theorem c63 : checkT4 0 12 18 true false true true = false := by decide +kernel
private theorem c64 : checkT5 0 12 18 true true false false false = false := by decide +kernel
private theorem c65 : checkT5 0 12 18 true true false false true = false := by decide +kernel
private theorem c66 : checkT5 0 12 18 true true false true false = false := by decide +kernel
private theorem c67 : checkT6 0 12 18 true true false true true false = false := by decide +kernel
private theorem c68 : checkT6 0 12 18 true true false true true true = false := by decide +kernel
private theorem c69 : checkT5 0 12 18 true true true false false = false := by decide +kernel
private theorem c70 : checkT6 0 12 18 true true true false true false = false := by decide +kernel
private theorem c71 : checkT6 0 12 18 true true true false true true = false := by decide +kernel
private theorem c72 : checkT5 0 12 18 true true true true false = false := by decide +kernel
private theorem c73 : checkT6 0 12 18 true true true true true false = false := by decide +kernel
private theorem c74 : checkT6 0 12 18 true true true true true true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  have ht_0 : checkT0 0 5 10 = false := (c0F rfl (c1T rfl (c2F rfl c0 (c3F rfl c1 (c4F rfl c2 (c5T rfl (c6F rfl c3 c4)))))) (c1T rfl (c2F rfl (c3F rfl c5 (c4F rfl c6 (c5T rfl (c6F rfl c7 c8)))) (c3F rfl (c4F rfl c9 (c5T rfl (c6F rfl c10 c11))) (c4F rfl (c5T rfl (c6F rfl c12 c13)) (c5T rfl (c6F rfl c14 c15)))))))
  have ht_1 : checkT0 0 8 8 = false := (c0F rfl (c1F rfl c16 (c2F rfl c17 c18)) (c1F rfl (c2F rfl c19 c20) (c2F rfl (c3F rfl c21 (c4F rfl c22 (c5F rfl c23 c24))) (c3F rfl c25 (c4F rfl c26 (c5F rfl c27 c28))))))
  have ht_2 : checkT0 0 8 9 = false := (c0F rfl (c1F rfl c29 (c2T rfl (c3F rfl c30 (c4F rfl c31 (c5F rfl c32 (c6F rfl c33 c34)))))) (c1F rfl (c2T rfl (c3F rfl c35 (c4F rfl c36 (c5F rfl c37 (c6F rfl c38 c39))))) (c2T rfl (c3F rfl (c4F rfl c40 (c5F rfl c41 (c6F rfl c42 c43))) (c4F rfl (c5F rfl c44 (c6F rfl c45 c46)) (c5F rfl (c6F rfl c47 c48) (c6F rfl c49 c50)))))))
  have ht_3 : checkT0 0 9 17 = false := (c0F rfl (c1F rfl c51 c52) (c1F rfl c53 (c2T rfl (c3T rfl (c4F rfl c54 (c5F rfl c55 c56))))))
  have ht_4 : checkT0 0 12 18 = false := (c0F rfl (c1F rfl c57 (c2F rfl c58 (c3F rfl c59 c60))) (c1F rfl (c2F rfl c61 (c3F rfl c62 c63)) (c2F rfl (c3F rfl (c4F rfl c64 c65) (c4F rfl c66 (c5F rfl c67 c68))) (c3F rfl (c4F rfl c69 (c5F rfl c70 c71)) (c4F rfl c72 (c5F rfl c73 c74))))))
  simp only [OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2, OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.subT2, List.all_cons, List.all_nil, Bool.and_true, checkTripleNy, ht_0, ht_1, ht_2, ht_3, ht_4]
  rfl
