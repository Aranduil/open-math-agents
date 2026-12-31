import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H2.R1.H2.R1.H4.R1.H2. -/
open private checkTripleNy
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.subT2 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1

open A0Ny23Decide

private theorem c0 : checkT3 6 8 18 false false false = false := by decide +kernel
private theorem c1 : checkT3 6 8 18 false false true = false := by decide +kernel
private theorem c2 : checkT4 6 8 18 false true false false = false := by decide +kernel
private theorem c3 : checkT6 6 8 18 false true false true false false = false := by decide +kernel
private theorem c4 : checkT6 6 8 18 false true false true false true = false := by decide +kernel
private theorem c5 : checkT4 6 8 18 false true true false = false := by decide +kernel
private theorem c6 : checkT6 6 8 18 false true true true false false = false := by decide +kernel
private theorem c7 : checkT6 6 8 18 false true true true false true = false := by decide +kernel
private theorem c8 : checkT4 6 8 18 true false false false = false := by decide +kernel
private theorem c9 : checkT4 6 8 18 true false false true = false := by decide +kernel
private theorem c10 : checkT4 6 8 18 true false true false = false := by decide +kernel
private theorem c11 : checkT4 6 8 18 true false true true = false := by decide +kernel
private theorem c12 : checkT6 6 8 18 true true false false false false = false := by decide +kernel
private theorem c13 : checkT6 6 8 18 true true false false false true = false := by decide +kernel
private theorem c14 : checkT6 6 8 18 true true false true false false = false := by decide +kernel
private theorem c15 : checkT6 6 8 18 true true false true false true = false := by decide +kernel
private theorem c16 : checkT6 6 8 18 true true true false false false = false := by decide +kernel
private theorem c17 : checkT6 6 8 18 true true true false false true = false := by decide +kernel
private theorem c18 : checkT6 6 8 18 true true true true false false = false := by decide +kernel
private theorem c19 : checkT6 6 8 18 true true true true false true = false := by decide +kernel
private theorem c20 : checkT2 6 8 19 false false = false := by decide +kernel
private theorem c21 : checkT3 6 8 19 false true false = false := by decide +kernel
private theorem c22 : checkT6 6 8 19 false true true false false false = false := by decide +kernel
private theorem c23 : checkT6 6 8 19 false true true false false true = false := by decide +kernel
private theorem c24 : checkT4 6 9 10 false false false false = false := by decide +kernel
private theorem c25 : checkT7 6 9 10 false false false true false false false = false := by decide +kernel
private theorem c26 : checkT7 6 9 10 false false false true false false true = false := by decide +kernel
private theorem c27 : checkT7 6 9 10 false true false false false false false = false := by decide +kernel
private theorem c28 : checkT7 6 9 10 false true false false false false true = false := by decide +kernel
private theorem c29 : checkT7 6 9 10 false true false true false false false = false := by decide +kernel
private theorem c30 : checkT7 6 9 10 false true false true false false true = false := by decide +kernel
private theorem c31 : checkT4 6 9 10 true false false false = false := by decide +kernel
private theorem c32 : checkT7 6 9 10 true false false true false false false = false := by decide +kernel
private theorem c33 : checkT7 6 9 10 true false false true false false true = false := by decide +kernel
private theorem c34 : checkT7 6 9 10 true true false false false false false = false := by decide +kernel
private theorem c35 : checkT7 6 9 10 true true false false false false true = false := by decide +kernel
private theorem c36 : checkT7 6 9 10 true true false true false false false = false := by decide +kernel
private theorem c37 : checkT7 6 9 10 true true false true false false true = false := by decide +kernel
private theorem c38 : checkT2 6 12 11 false false = false := by decide +kernel
private theorem c39 : checkT2 6 12 11 false true = false := by decide +kernel
private theorem c40 : checkT0 6 13 19 = false := by decide +kernel
private theorem c41 : checkT3 8 8 17 false false false = false := by decide +kernel
private theorem c42 : checkT3 8 8 17 false false true = false := by decide +kernel
private theorem c43 : checkT5 8 8 17 false true false false false = false := by decide +kernel
private theorem c44 : checkT6 8 8 17 false true false false true false = false := by decide +kernel
private theorem c45 : checkT7 8 8 17 false true false false true true false = false := by decide +kernel
private theorem c46 : checkT7 8 8 17 false true false false true true true = false := by decide +kernel
private theorem c47 : checkT6 8 8 17 false true true false false false = false := by decide +kernel
private theorem c48 : checkT6 8 8 17 false true true false false true = false := by decide +kernel
private theorem c49 : checkT7 8 8 17 false true true false true false false = false := by decide +kernel
private theorem c50 : checkT7 8 8 17 false true true false true false true = false := by decide +kernel
private theorem c51 : checkT7 8 8 17 false true true false true true false = false := by decide +kernel
private theorem c52 : checkT7 8 8 17 false true true false true true true = false := by decide +kernel
private theorem c53 : checkT5 8 8 17 true false false false false = false := by decide +kernel
private theorem c54 : checkT6 8 8 17 true false false false true false = false := by decide +kernel
private theorem c55 : checkT7 8 8 17 true false false false true true false = false := by decide +kernel
private theorem c56 : checkT7 8 8 17 true false false false true true true = false := by decide +kernel
private theorem c57 : checkT6 8 8 17 true false true false false false = false := by decide +kernel
private theorem c58 : checkT6 8 8 17 true false true false false true = false := by decide +kernel
private theorem c59 : checkT7 8 8 17 true false true false true false false = false := by decide +kernel
private theorem c60 : checkT7 8 8 17 true false true false true false true = false := by decide +kernel
private theorem c61 : checkT7 8 8 17 true false true false true true false = false := by decide +kernel
private theorem c62 : checkT7 8 8 17 true false true false true true true = false := by decide +kernel
private theorem c63 : checkT7 8 8 17 true true false false false false false = false := by decide +kernel
private theorem c64 : checkT7 8 8 17 true true false false false false true = false := by decide +kernel
private theorem c65 : checkT7 8 8 17 true true false false false true false = false := by decide +kernel
private theorem c66 : checkT7 8 8 17 true true false false false true true = false := by decide +kernel
private theorem c67 : checkT7 8 8 17 true true false false true false false = false := by decide +kernel
private theorem c68 : checkT7 8 8 17 true true false false true false true = false := by decide +kernel
private theorem c69 : checkT7 8 8 17 true true false false true true false = false := by decide +kernel
private theorem c70 : checkT7 8 8 17 true true false false true true true = false := by decide +kernel
private theorem c71 : checkT7 8 8 17 true true true false false false false = false := by decide +kernel
private theorem c72 : checkT7 8 8 17 true true true false false false true = false := by decide +kernel
private theorem c73 : checkT7 8 8 17 true true true false false true false = false := by decide +kernel
private theorem c74 : checkT7 8 8 17 true true true false false true true = false := by decide +kernel
private theorem c75 : checkT7 8 8 17 true true true false true false false = false := by decide +kernel
private theorem c76 : checkT7 8 8 17 true true true false true false true = false := by decide +kernel
private theorem c77 : checkT7 8 8 17 true true true false true true false = false := by decide +kernel
private theorem c78 : checkT7 8 8 17 true true true false true true true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
  have ht_0 : checkT0 6 8 18 = false := (c0F rfl (c1F rfl (c2F rfl c0 c1) (c2F rfl (c3F rfl c2 (c4T rfl (c5F rfl c3 c4))) (c3F rfl c5 (c4T rfl (c5F rfl c6 c7))))) (c1F rfl (c2F rfl (c3F rfl c8 c9) (c3F rfl c10 c11)) (c2F rfl (c3F rfl (c4T rfl (c5F rfl c12 c13)) (c4T rfl (c5F rfl c14 c15))) (c3F rfl (c4T rfl (c5F rfl c16 c17)) (c4T rfl (c5F rfl c18 c19))))))
  have ht_1 : checkT0 6 8 19 = false := (c0T rfl (c1F rfl c20 (c2F rfl c21 (c3T rfl (c4T rfl (c5F rfl c22 c23))))))
  have ht_2 : checkT0 6 9 10 = false := (c0F rfl (c1F rfl (c2T rfl (c3F rfl c24 (c4T rfl (c5T rfl (c6F rfl c25 c26))))) (c2T rfl (c3F rfl (c4T rfl (c5T rfl (c6F rfl c27 c28))) (c4T rfl (c5T rfl (c6F rfl c29 c30)))))) (c1F rfl (c2T rfl (c3F rfl c31 (c4T rfl (c5T rfl (c6F rfl c32 c33))))) (c2T rfl (c3F rfl (c4T rfl (c5T rfl (c6F rfl c34 c35))) (c4T rfl (c5T rfl (c6F rfl c36 c37)))))))
  have ht_3 : checkT0 6 12 11 = false := (c0T rfl (c1F rfl c38 c39))
  have ht_4 : checkT0 6 13 19 = false := c40
  have ht_5 : checkT0 8 8 17 = false := (c0F rfl (c1F rfl (c2F rfl c41 c42) (c2F rfl (c3T rfl (c4F rfl c43 (c5F rfl c44 (c6F rfl c45 c46)))) (c3T rfl (c4F rfl (c5F rfl c47 c48) (c5F rfl (c6F rfl c49 c50) (c6F rfl c51 c52)))))) (c1F rfl (c2F rfl (c3T rfl (c4F rfl c53 (c5F rfl c54 (c6F rfl c55 c56)))) (c3T rfl (c4F rfl (c5F rfl c57 c58) (c5F rfl (c6F rfl c59 c60) (c6F rfl c61 c62))))) (c2F rfl (c3T rfl (c4F rfl (c5F rfl (c6F rfl c63 c64) (c6F rfl c65 c66)) (c5F rfl (c6F rfl c67 c68) (c6F rfl c69 c70)))) (c3T rfl (c4F rfl (c5F rfl (c6F rfl c71 c72) (c6F rfl c73 c74)) (c5F rfl (c6F rfl c75 c76) (c6F rfl c77 c78)))))))
  simp only [OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2, OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.subT2, List.all_cons, List.all_nil, Bool.and_true, checkTripleNy, ht_0, ht_1, ht_2, ht_3, ht_4, ht_5]
  rfl
