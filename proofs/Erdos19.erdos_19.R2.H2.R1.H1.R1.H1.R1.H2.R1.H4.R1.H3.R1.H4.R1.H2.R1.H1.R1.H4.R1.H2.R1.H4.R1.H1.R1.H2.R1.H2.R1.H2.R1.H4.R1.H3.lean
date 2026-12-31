import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3. -/
open private checkTripleNy
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.subT3 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1

open A0Ny23Decide

private theorem c0 : checkT3 8 8 19 false false false = false := by decide +kernel
private theorem c1 : checkT5 8 8 19 false false true false false = false := by decide +kernel
private theorem c2 : checkT5 8 8 19 false false true false true = false := by decide +kernel
private theorem c3 : checkT5 8 8 19 false true false false false = false := by decide +kernel
private theorem c4 : checkT6 8 8 19 false true false false true false = false := by decide +kernel
private theorem c5 : checkT7 8 8 19 false true false false true true false = false := by decide +kernel
private theorem c6 : checkT5 8 8 19 false true true false false = false := by decide +kernel
private theorem c7 : checkT7 8 8 19 false true true false true false false = false := by decide +kernel
private theorem c8 : checkT7 8 8 19 false true true false true true false = false := by decide +kernel
private theorem c9 : checkT5 8 9 17 false false false false false = false := by decide +kernel
private theorem c10 : checkT6 8 9 17 false false false false true false = false := by decide +kernel
private theorem c11 : checkT6 8 9 17 false false false false true true = false := by decide +kernel
private theorem c12 : checkT5 8 9 17 false true false false false = false := by decide +kernel
private theorem c13 : checkT6 8 9 17 false true false false true false = false := by decide +kernel
private theorem c14 : checkT7 8 9 17 false true false false true true false = false := by decide +kernel
private theorem c15 : checkT7 8 9 17 false true false false true true true = false := by decide +kernel
private theorem c16 : checkT5 8 9 17 true false false false false = false := by decide +kernel
private theorem c17 : checkT6 8 9 17 true false false false true false = false := by decide +kernel
private theorem c18 : checkT6 8 9 17 true false false false true true = false := by decide +kernel
private theorem c19 : checkT6 8 9 17 true true false false false false = false := by decide +kernel
private theorem c20 : checkT6 8 9 17 true true false false false true = false := by decide +kernel
private theorem c21 : checkT7 8 9 17 true true false false true false false = false := by decide +kernel
private theorem c22 : checkT7 8 9 17 true true false false true false true = false := by decide +kernel
private theorem c23 : checkT7 8 9 17 true true false false true true false = false := by decide +kernel
private theorem c24 : checkT7 8 9 17 true true false false true true true = false := by decide +kernel
private theorem c25 : checkT3 8 12 17 false false false = false := by decide +kernel
private theorem c26 : checkT5 8 12 17 false false true false false = false := by decide +kernel
private theorem c27 : checkT6 8 12 17 false false true false true false = false := by decide +kernel
private theorem c28 : checkT6 8 12 17 false false true false true true = false := by decide +kernel
private theorem c29 : checkT5 8 12 17 false true false false false = false := by decide +kernel
private theorem c30 : checkT6 8 12 17 false true false false true false = false := by decide +kernel
private theorem c31 : checkT7 8 12 17 false true false false true true false = false := by decide +kernel
private theorem c32 : checkT7 8 12 17 false true false false true true true = false := by decide +kernel
private theorem c33 : checkT6 8 12 17 false true true false false false = false := by decide +kernel
private theorem c34 : checkT7 8 12 17 false true true false false true false = false := by decide +kernel
private theorem c35 : checkT7 8 12 17 false true true false false true true = false := by decide +kernel
private theorem c36 : checkT7 8 12 17 false true true false true false false = false := by decide +kernel
private theorem c37 : checkT7 8 12 17 false true true false true false true = false := by decide +kernel
private theorem c38 : checkT7 8 12 17 false true true false true true false = false := by decide +kernel
private theorem c39 : checkT7 8 12 17 false true true false true true true = false := by decide +kernel
private theorem c40 : checkT5 8 12 17 true false false false false = false := by decide +kernel
private theorem c41 : checkT6 8 12 17 true false false false true false = false := by decide +kernel
private theorem c42 : checkT6 8 12 17 true false false false true true = false := by decide +kernel
private theorem c43 : checkT6 8 12 17 true false true false false false = false := by decide +kernel
private theorem c44 : checkT6 8 12 17 true false true false false true = false := by decide +kernel
private theorem c45 : checkT7 8 12 17 true false true false true false false = false := by decide +kernel
private theorem c46 : checkT7 8 12 17 true false true false true false true = false := by decide +kernel
private theorem c47 : checkT7 8 12 17 true false true false true true false = false := by decide +kernel
private theorem c48 : checkT7 8 12 17 true false true false true true true = false := by decide +kernel
private theorem c49 : checkT6 8 12 17 true true false false false false = false := by decide +kernel
private theorem c50 : checkT7 8 12 17 true true false false false true false = false := by decide +kernel
private theorem c51 : checkT7 8 12 17 true true false false false true true = false := by decide +kernel
private theorem c52 : checkT7 8 12 17 true true false false true false false = false := by decide +kernel
private theorem c53 : checkT7 8 12 17 true true false false true false true = false := by decide +kernel
private theorem c54 : checkT7 8 12 17 true true false false true true false = false := by decide +kernel
private theorem c55 : checkT7 8 12 17 true true false false true true true = false := by decide +kernel
private theorem c56 : checkT7 8 12 17 true true true false false false false = false := by decide +kernel
private theorem c57 : checkT7 8 12 17 true true true false false false true = false := by decide +kernel
private theorem c58 : checkT7 8 12 17 true true true false false true false = false := by decide +kernel
private theorem c59 : checkT7 8 12 17 true true true false false true true = false := by decide +kernel
private theorem c60 : checkT7 8 12 17 true true true false true false false = false := by decide +kernel
private theorem c61 : checkT7 8 12 17 true true true false true false true = false := by decide +kernel
private theorem c62 : checkT7 8 12 17 true true true false true true false = false := by decide +kernel
private theorem c63 : checkT7 8 12 17 true true true false true true true = false := by decide +kernel
private theorem c64 : checkT1 8 13 17 false = false := by decide +kernel
private theorem c65 : checkT5 8 13 17 true false false false false = false := by decide +kernel
private theorem c66 : checkT6 8 13 17 true false false false true false = false := by decide +kernel
private theorem c67 : checkT6 8 13 17 true false false false true true = false := by decide +kernel
private theorem c68 : checkT0 8 13 19 = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3 := by
  have ht_0 : checkT0 8 8 19 = false := (c0T rfl (c1F rfl (c2F rfl c0 (c3T rfl (c4F rfl c1 c2))) (c2F rfl (c3T rfl (c4F rfl c3 (c5F rfl c4 (c6T rfl c5)))) (c3T rfl (c4F rfl c6 (c5F rfl (c6T rfl c7) (c6T rfl c8)))))))
  have ht_1 : checkT0 8 9 17 = false := (c0F rfl (c1F rfl (c2T rfl (c3T rfl (c4F rfl c9 (c5F rfl c10 c11)))) (c2T rfl (c3T rfl (c4F rfl c12 (c5F rfl c13 (c6F rfl c14 c15)))))) (c1F rfl (c2T rfl (c3T rfl (c4F rfl c16 (c5F rfl c17 c18)))) (c2T rfl (c3T rfl (c4F rfl (c5F rfl c19 c20) (c5F rfl (c6F rfl c21 c22) (c6F rfl c23 c24)))))))
  have ht_2 : checkT0 8 12 17 = false := (c0F rfl (c1F rfl (c2F rfl c25 (c3T rfl (c4F rfl c26 (c5F rfl c27 c28)))) (c2F rfl (c3T rfl (c4F rfl c29 (c5F rfl c30 (c6F rfl c31 c32)))) (c3T rfl (c4F rfl (c5F rfl c33 (c6F rfl c34 c35)) (c5F rfl (c6F rfl c36 c37) (c6F rfl c38 c39)))))) (c1F rfl (c2F rfl (c3T rfl (c4F rfl c40 (c5F rfl c41 c42))) (c3T rfl (c4F rfl (c5F rfl c43 c44) (c5F rfl (c6F rfl c45 c46) (c6F rfl c47 c48))))) (c2F rfl (c3T rfl (c4F rfl (c5F rfl c49 (c6F rfl c50 c51)) (c5F rfl (c6F rfl c52 c53) (c6F rfl c54 c55)))) (c3T rfl (c4F rfl (c5F rfl (c6F rfl c56 c57) (c6F rfl c58 c59)) (c5F rfl (c6F rfl c60 c61) (c6F rfl c62 c63)))))))
  have ht_3 : checkT0 8 13 17 = false := (c0F rfl c64 (c1T rfl (c2T rfl (c3T rfl (c4F rfl c65 (c5F rfl c66 c67))))))
  have ht_4 : checkT0 8 13 19 = false := c68
  simp only [OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3, OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.subT3, List.all_cons, List.all_nil, Bool.and_true, checkTripleNy, ht_0, ht_1, ht_2, ht_3, ht_4]
  rfl
