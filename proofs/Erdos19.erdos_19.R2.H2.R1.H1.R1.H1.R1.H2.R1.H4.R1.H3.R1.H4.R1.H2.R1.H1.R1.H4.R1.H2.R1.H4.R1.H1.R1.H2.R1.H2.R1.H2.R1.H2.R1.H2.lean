import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2. -/
open private checkTripleNy
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.subT2 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

open A0Ny23Decide

private theorem c0 : checkT4 2 13 8 false false false false = false := by decide +kernel
private theorem c1 : checkT5 2 13 8 false false false true false = false := by decide +kernel
private theorem c2 : checkT6 2 13 8 false false false true true false = false := by decide +kernel
private theorem c3 : checkT7 2 13 8 false false false true true true false = false := by decide +kernel
private theorem c4 : checkT7 2 13 8 false false false true true true true = false := by decide +kernel
private theorem c5 : checkT5 2 13 8 true false false false false = false := by decide +kernel
private theorem c6 : checkT6 2 13 8 true false false false true false = false := by decide +kernel
private theorem c7 : checkT7 2 13 8 true false false false true true false = false := by decide +kernel
private theorem c8 : checkT7 2 13 8 true false false false true true true = false := by decide +kernel
private theorem c9 : checkT6 2 13 8 true false false true false false = false := by decide +kernel
private theorem c10 : checkT7 2 13 8 true false false true false true false = false := by decide +kernel
private theorem c11 : checkT7 2 13 8 true false false true false true true = false := by decide +kernel
private theorem c12 : checkT7 2 13 8 true false false true true false false = false := by decide +kernel
private theorem c13 : checkT7 2 13 8 true false false true true false true = false := by decide +kernel
private theorem c14 : checkT7 2 13 8 true false false true true true false = false := by decide +kernel
private theorem c15 : checkT7 2 13 8 true false false true true true true = false := by decide +kernel
private theorem c16 : checkT0 2 13 19 = false := by decide +kernel
private theorem c17 : checkT4 6 5 3 false false false false = false := by decide +kernel
private theorem c18 : checkT6 6 5 3 false false false true false false = false := by decide +kernel
private theorem c19 : checkT6 6 5 3 false false false true false true = false := by decide +kernel
private theorem c20 : checkT6 6 5 3 false false true false false false = false := by decide +kernel
private theorem c21 : checkT6 6 5 3 false false true false false true = false := by decide +kernel
private theorem c22 : checkT7 6 5 3 false false true true false false false = false := by decide +kernel
private theorem c23 : checkT7 6 5 3 false false true true false false true = false := by decide +kernel
private theorem c24 : checkT7 6 5 3 false false true true false true false = false := by decide +kernel
private theorem c25 : checkT7 6 5 3 false false true true false true true = false := by decide +kernel
private theorem c26 : checkT2 6 8 11 false false = false := by decide +kernel
private theorem c27 : checkT4 6 8 11 false true false false = false := by decide +kernel
private theorem c28 : checkT7 6 8 11 false true false true false false false = false := by decide +kernel
private theorem c29 : checkT7 6 8 11 false true false true false false true = false := by decide +kernel
private theorem c30 : checkT3 6 8 17 false false false = false := by decide +kernel
private theorem c31 : checkT6 6 8 17 false false true false false false = false := by decide +kernel
private theorem c32 : checkT6 6 8 17 false false true false false true = false := by decide +kernel
private theorem c33 : checkT6 6 8 17 false true false false false false = false := by decide +kernel
private theorem c34 : checkT7 6 8 17 false true false false false true false = false := by decide +kernel
private theorem c35 : checkT7 6 8 17 false true false false false true true = false := by decide +kernel
private theorem c36 : checkT7 6 8 17 false true true false false false false = false := by decide +kernel
private theorem c37 : checkT7 6 8 17 false true true false false false true = false := by decide +kernel
private theorem c38 : checkT7 6 8 17 false true true false false true false = false := by decide +kernel
private theorem c39 : checkT7 6 8 17 false true true false false true true = false := by decide +kernel
private theorem c40 : checkT6 6 8 17 true false false false false false = false := by decide +kernel
private theorem c41 : checkT7 6 8 17 true false false false false true false = false := by decide +kernel
private theorem c42 : checkT7 6 8 17 true false false false false true true = false := by decide +kernel
private theorem c43 : checkT7 6 8 17 true false true false false false false = false := by decide +kernel
private theorem c44 : checkT7 6 8 17 true false true false false false true = false := by decide +kernel
private theorem c45 : checkT7 6 8 17 true false true false false true false = false := by decide +kernel
private theorem c46 : checkT7 6 8 17 true false true false false true true = false := by decide +kernel
private theorem c47 : checkT7 6 8 17 true true false false false false false = false := by decide +kernel
private theorem c48 : checkT7 6 8 17 true true false false false false true = false := by decide +kernel
private theorem c49 : checkT7 6 8 17 true true false false false true false = false := by decide +kernel
private theorem c50 : checkT7 6 8 17 true true false false false true true = false := by decide +kernel
private theorem c51 : checkT7 6 8 17 true true true false false false false = false := by decide +kernel
private theorem c52 : checkT7 6 8 17 true true true false false false true = false := by decide +kernel
private theorem c53 : checkT7 6 8 17 true true true false false true false = false := by decide +kernel
private theorem c54 : checkT7 6 8 17 true true true false false true true = false := by decide +kernel
private theorem c55 : checkT4 6 9 18 false false false false = false := by decide +kernel
private theorem c56 : checkT4 6 9 18 false false false true = false := by decide +kernel
private theorem c57 : checkT6 6 9 18 false true false false false false = false := by decide +kernel
private theorem c58 : checkT6 6 9 18 false true false false false true = false := by decide +kernel
private theorem c59 : checkT7 6 9 18 false true false true false false false = false := by decide +kernel
private theorem c60 : checkT7 6 9 18 false true false true false true false = false := by decide +kernel
private theorem c61 : checkT6 6 9 18 true false false false false false = false := by decide +kernel
private theorem c62 : checkT6 6 9 18 true false false false false true = false := by decide +kernel
private theorem c63 : checkT6 6 9 18 true false false true false false = false := by decide +kernel
private theorem c64 : checkT7 6 9 18 true false false true false true false = false := by decide +kernel
private theorem c65 : checkT7 6 9 18 true true false false false false false = false := by decide +kernel
private theorem c66 : checkT7 6 9 18 true true false false false true false = false := by decide +kernel
private theorem c67 : checkT7 6 9 18 true true false true false false false = false := by decide +kernel
private theorem c68 : checkT7 6 9 18 true true false true false true false = false := by decide +kernel
private theorem c69 : checkT2 6 9 19 false false = false := by decide +kernel
private theorem c70 : checkT2 6 9 19 false true = false := by decide +kernel
private theorem c71 : checkT2 6 12 19 false false = false := by decide +kernel
private theorem c72 : checkT3 6 12 19 false true false = false := by decide +kernel
private theorem c73 : checkT3 6 12 19 false true true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  have ht_0 : checkT0 2 13 8 = false := (c0F rfl (c1T rfl (c2T rfl (c3F rfl c0 (c4F rfl c1 (c5F rfl c2 (c6F rfl c3 c4)))))) (c1T rfl (c2T rfl (c3F rfl (c4F rfl c5 (c5F rfl c6 (c6F rfl c7 c8))) (c4F rfl (c5F rfl c9 (c6F rfl c10 c11)) (c5F rfl (c6F rfl c12 c13) (c6F rfl c14 c15)))))))
  have ht_1 : checkT0 2 13 19 = false := c16
  have ht_2 : checkT0 6 5 3 = false := (c0T rfl (c1T rfl (c2F rfl (c3F rfl c17 (c4T rfl (c5F rfl c18 c19))) (c3F rfl (c4T rfl (c5F rfl c20 c21)) (c4T rfl (c5F rfl (c6F rfl c22 c23) (c6F rfl c24 c25)))))))
  have ht_3 : checkT0 6 8 11 = false := (c0T rfl (c1F rfl c26 (c2T rfl (c3F rfl c27 (c4T rfl (c5T rfl (c6F rfl c28 c29)))))))
  have ht_4 : checkT0 6 8 17 = false := (c0F rfl (c1F rfl (c2F rfl c30 (c3T rfl (c4T rfl (c5F rfl c31 c32)))) (c2F rfl (c3T rfl (c4T rfl (c5F rfl c33 (c6F rfl c34 c35)))) (c3T rfl (c4T rfl (c5F rfl (c6F rfl c36 c37) (c6F rfl c38 c39)))))) (c1F rfl (c2F rfl (c3T rfl (c4T rfl (c5F rfl c40 (c6F rfl c41 c42)))) (c3T rfl (c4T rfl (c5F rfl (c6F rfl c43 c44) (c6F rfl c45 c46))))) (c2F rfl (c3T rfl (c4T rfl (c5F rfl (c6F rfl c47 c48) (c6F rfl c49 c50)))) (c3T rfl (c4T rfl (c5F rfl (c6F rfl c51 c52) (c6F rfl c53 c54)))))))
  have ht_5 : checkT0 6 9 18 = false := (c0F rfl (c1F rfl (c2T rfl (c3F rfl c55 c56)) (c2T rfl (c3F rfl (c4T rfl (c5F rfl c57 c58)) (c4T rfl (c5F rfl (c6T rfl c59) (c6T rfl c60)))))) (c1F rfl (c2T rfl (c3F rfl (c4T rfl (c5F rfl c61 c62)) (c4T rfl (c5F rfl c63 (c6T rfl c64))))) (c2T rfl (c3F rfl (c4T rfl (c5F rfl (c6T rfl c65) (c6T rfl c66))) (c4T rfl (c5F rfl (c6T rfl c67) (c6T rfl c68)))))))
  have ht_6 : checkT0 6 9 19 = false := (c0T rfl (c1F rfl c69 c70))
  have ht_7 : checkT0 6 12 19 = false := (c0T rfl (c1F rfl c71 (c2F rfl c72 c73)))
  simp only [OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2, OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.subT2, List.all_cons, List.all_nil, Bool.and_true, checkTripleNy, ht_0, ht_1, ht_2, ht_3, ht_4, ht_5, ht_6, ht_7]
  rfl
