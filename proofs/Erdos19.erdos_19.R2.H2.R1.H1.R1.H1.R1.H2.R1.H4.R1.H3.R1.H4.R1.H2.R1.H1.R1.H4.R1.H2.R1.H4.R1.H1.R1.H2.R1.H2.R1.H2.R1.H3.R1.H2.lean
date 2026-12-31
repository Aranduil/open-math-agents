import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2. -/
open private checkTripleNy
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.subT2 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1

open A0Ny23Decide

private theorem c0 : checkT0 0 9 19 = false := by decide +kernel
private theorem c1 : checkT2 0 12 11 false false = false := by decide +kernel
private theorem c2 : checkT4 0 12 11 false true false false = false := by decide +kernel
private theorem c3 : checkT5 0 12 11 false true false true false = false := by decide +kernel
private theorem c4 : checkT7 0 12 11 false true false true true false false = false := by decide +kernel
private theorem c5 : checkT7 0 12 11 false true false true true false true = false := by decide +kernel
private theorem c6 : checkT0 0 13 19 = false := by decide +kernel
private theorem c7 : checkT3 2 1 1 false false false = false := by decide +kernel
private theorem c8 : checkT4 2 1 1 false false true false = false := by decide +kernel
private theorem c9 : checkT5 2 1 1 false false true true false = false := by decide +kernel
private theorem c10 : checkT5 2 1 1 false false true true true = false := by decide +kernel
private theorem c11 : checkT4 2 1 1 false true false false = false := by decide +kernel
private theorem c12 : checkT4 2 1 1 false true false true = false := by decide +kernel
private theorem c13 : checkT4 2 1 1 false true true false = false := by decide +kernel
private theorem c14 : checkT5 2 1 1 false true true true false = false := by decide +kernel
private theorem c15 : checkT6 2 1 1 false true true true true false = false := by decide +kernel
private theorem c16 : checkT6 2 1 1 false true true true true true = false := by decide +kernel
private theorem c17 : checkT4 2 1 1 true false false false = false := by decide +kernel
private theorem c18 : checkT4 2 1 1 true false false true = false := by decide +kernel
private theorem c19 : checkT4 2 1 1 true false true false = false := by decide +kernel
private theorem c20 : checkT5 2 1 1 true false true true false = false := by decide +kernel
private theorem c21 : checkT6 2 1 1 true false true true true false = false := by decide +kernel
private theorem c22 : checkT6 2 1 1 true false true true true true = false := by decide +kernel
private theorem c23 : checkT4 2 1 1 true true false false = false := by decide +kernel
private theorem c24 : checkT5 2 1 1 true true false true false = false := by decide +kernel
private theorem c25 : checkT6 2 1 1 true true false true true false = false := by decide +kernel
private theorem c26 : checkT6 2 1 1 true true false true true true = false := by decide +kernel
private theorem c27 : checkT5 2 1 1 true true true false false = false := by decide +kernel
private theorem c28 : checkT6 2 1 1 true true true false true false = false := by decide +kernel
private theorem c29 : checkT6 2 1 1 true true true false true true = false := by decide +kernel
private theorem c30 : checkT5 2 1 1 true true true true false = false := by decide +kernel
private theorem c31 : checkT6 2 1 1 true true true true true false = false := by decide +kernel
private theorem c32 : checkT7 2 1 1 true true true true true true false = false := by decide +kernel
private theorem c33 : checkT7 2 1 1 true true true true true true true = false := by decide +kernel
private theorem c34 : checkT3 2 4 10 false false false = false := by decide +kernel
private theorem c35 : checkT4 2 4 10 false false true false = false := by decide +kernel
private theorem c36 : checkT5 2 4 10 false false true true false = false := by decide +kernel
private theorem c37 : checkT5 2 4 10 false false true true true = false := by decide +kernel
private theorem c38 : checkT4 2 4 10 false true false false = false := by decide +kernel
private theorem c39 : checkT5 2 4 10 false true false true false = false := by decide +kernel
private theorem c40 : checkT7 2 4 10 false true false true true false false = false := by decide +kernel
private theorem c41 : checkT7 2 4 10 false true false true true false true = false := by decide +kernel
private theorem c42 : checkT5 2 4 10 false true true false false = false := by decide +kernel
private theorem c43 : checkT5 2 4 10 false true true false true = false := by decide +kernel
private theorem c44 : checkT7 2 4 10 false true true true false false false = false := by decide +kernel
private theorem c45 : checkT7 2 4 10 false true true true false false true = false := by decide +kernel
private theorem c46 : checkT7 2 4 10 false true true true true false false = false := by decide +kernel
private theorem c47 : checkT7 2 4 10 false true true true true false true = false := by decide +kernel
private theorem c48 : checkT4 2 4 10 true false false false = false := by decide +kernel
private theorem c49 : checkT5 2 4 10 true false false true false = false := by decide +kernel
private theorem c50 : checkT5 2 4 10 true false false true true = false := by decide +kernel
private theorem c51 : checkT4 2 4 10 true false true false = false := by decide +kernel
private theorem c52 : checkT5 2 4 10 true false true true false = false := by decide +kernel
private theorem c53 : checkT7 2 4 10 true false true true true false false = false := by decide +kernel
private theorem c54 : checkT7 2 4 10 true false true true true false true = false := by decide +kernel
private theorem c55 : checkT5 2 4 10 true true false false false = false := by decide +kernel
private theorem c56 : checkT5 2 4 10 true true false false true = false := by decide +kernel
private theorem c57 : checkT7 2 4 10 true true false true false false false = false := by decide +kernel
private theorem c58 : checkT7 2 4 10 true true false true false false true = false := by decide +kernel
private theorem c59 : checkT7 2 4 10 true true false true true false false = false := by decide +kernel
private theorem c60 : checkT7 2 4 10 true true false true true false true = false := by decide +kernel
private theorem c61 : checkT5 2 4 10 true true true false false = false := by decide +kernel
private theorem c62 : checkT7 2 4 10 true true true false true false false = false := by decide +kernel
private theorem c63 : checkT7 2 4 10 true true true false true false true = false := by decide +kernel
private theorem c64 : checkT7 2 4 10 true true true true false false false = false := by decide +kernel
private theorem c65 : checkT7 2 4 10 true true true true false false true = false := by decide +kernel
private theorem c66 : checkT7 2 4 10 true true true true true false false = false := by decide +kernel
private theorem c67 : checkT7 2 4 10 true true true true true false true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  have ht_0 : checkT0 0 9 19 = false := c0
  have ht_1 : checkT0 0 12 11 = false := (c0T rfl (c1F rfl c1 (c2T rfl (c3F rfl c2 (c4F rfl c3 (c5T rfl (c6F rfl c4 c5)))))))
  have ht_2 : checkT0 0 13 19 = false := c6
  have ht_3 : checkT0 2 1 1 = false := (c0F rfl (c1F rfl (c2F rfl c7 (c3F rfl c8 (c4F rfl c9 c10))) (c2F rfl (c3F rfl c11 c12) (c3F rfl c13 (c4F rfl c14 (c5F rfl c15 c16))))) (c1F rfl (c2F rfl (c3F rfl c17 c18) (c3F rfl c19 (c4F rfl c20 (c5F rfl c21 c22)))) (c2F rfl (c3F rfl c23 (c4F rfl c24 (c5F rfl c25 c26))) (c3F rfl (c4F rfl c27 (c5F rfl c28 c29)) (c4F rfl c30 (c5F rfl c31 (c6F rfl c32 c33)))))))
  have ht_4 : checkT0 2 4 10 = false := (c0F rfl (c1F rfl (c2F rfl c34 (c3F rfl c35 (c4F rfl c36 c37))) (c2F rfl (c3F rfl c38 (c4F rfl c39 (c5T rfl (c6F rfl c40 c41)))) (c3F rfl (c4F rfl c42 c43) (c4F rfl (c5T rfl (c6F rfl c44 c45)) (c5T rfl (c6F rfl c46 c47)))))) (c1F rfl (c2F rfl (c3F rfl c48 (c4F rfl c49 c50)) (c3F rfl c51 (c4F rfl c52 (c5T rfl (c6F rfl c53 c54))))) (c2F rfl (c3F rfl (c4F rfl c55 c56) (c4F rfl (c5T rfl (c6F rfl c57 c58)) (c5T rfl (c6F rfl c59 c60)))) (c3F rfl (c4F rfl c61 (c5T rfl (c6F rfl c62 c63))) (c4F rfl (c5T rfl (c6F rfl c64 c65)) (c5T rfl (c6F rfl c66 c67)))))))
  simp only [OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2, OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.subT2, List.all_cons, List.all_nil, Bool.and_true, checkTripleNy, ht_0, ht_1, ht_2, ht_3, ht_4]
  rfl
