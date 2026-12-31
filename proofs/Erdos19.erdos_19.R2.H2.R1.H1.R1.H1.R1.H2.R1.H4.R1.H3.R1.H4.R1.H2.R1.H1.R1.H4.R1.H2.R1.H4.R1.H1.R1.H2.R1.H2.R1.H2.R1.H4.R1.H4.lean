import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H2.R1.H2.R1.H4.R1.H4. -/
open private checkTripleNy
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.subT4 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1

open A0Ny23Decide

private theorem c0 : checkT3 8 20 18 false false false = false := by decide +kernel
private theorem c1 : checkT4 8 20 18 false false true false = false := by decide +kernel
private theorem c2 : checkT5 8 20 18 false false true true false = false := by decide +kernel
private theorem c3 : checkT5 8 20 18 false false true true true = false := by decide +kernel
private theorem c4 : checkT4 8 20 18 false true false false = false := by decide +kernel
private theorem c5 : checkT5 8 20 18 false true false true false = false := by decide +kernel
private theorem c6 : checkT6 8 20 18 false true false true true false = false := by decide +kernel
private theorem c7 : checkT6 8 20 18 false true false true true true = false := by decide +kernel
private theorem c8 : checkT5 8 20 18 false true true false false = false := by decide +kernel
private theorem c9 : checkT6 8 20 18 false true true false true false = false := by decide +kernel
private theorem c10 : checkT6 8 20 18 false true true false true true = false := by decide +kernel
private theorem c11 : checkT5 8 20 18 false true true true false = false := by decide +kernel
private theorem c12 : checkT6 8 20 18 false true true true true false = false := by decide +kernel
private theorem c13 : checkT7 8 20 18 false true true true true true false = false := by decide +kernel
private theorem c14 : checkT4 8 20 18 true false false false = false := by decide +kernel
private theorem c15 : checkT5 8 20 18 true false false true false = false := by decide +kernel
private theorem c16 : checkT6 8 20 18 true false false true true false = false := by decide +kernel
private theorem c17 : checkT6 8 20 18 true false false true true true = false := by decide +kernel
private theorem c18 : checkT5 8 20 18 true false true false false = false := by decide +kernel
private theorem c19 : checkT6 8 20 18 true false true false true false = false := by decide +kernel
private theorem c20 : checkT6 8 20 18 true false true false true true = false := by decide +kernel
private theorem c21 : checkT5 8 20 18 true false true true false = false := by decide +kernel
private theorem c22 : checkT6 8 20 18 true false true true true false = false := by decide +kernel
private theorem c23 : checkT6 8 20 18 true false true true true true = false := by decide +kernel
private theorem c24 : checkT5 8 20 18 true true false false false = false := by decide +kernel
private theorem c25 : checkT6 8 20 18 true true false false true false = false := by decide +kernel
private theorem c26 : checkT7 8 20 18 true true false false true true false = false := by decide +kernel
private theorem c27 : checkT6 8 20 18 true true false true false false = false := by decide +kernel
private theorem c28 : checkT6 8 20 18 true true false true false true = false := by decide +kernel
private theorem c29 : checkT7 8 20 18 true true false true true false false = false := by decide +kernel
private theorem c30 : checkT7 8 20 18 true true false true true true false = false := by decide +kernel
private theorem c31 : checkT6 8 20 18 true true true false false false = false := by decide +kernel
private theorem c32 : checkT6 8 20 18 true true true false false true = false := by decide +kernel
private theorem c33 : checkT7 8 20 18 true true true false true false false = false := by decide +kernel
private theorem c34 : checkT7 8 20 18 true true true false true true false = false := by decide +kernel
private theorem c35 : checkT6 8 20 18 true true true true false false = false := by decide +kernel
private theorem c36 : checkT6 8 20 18 true true true true false true = false := by decide +kernel
private theorem c37 : checkT7 8 20 18 true true true true true false false = false := by decide +kernel
private theorem c38 : checkT7 8 20 18 true true true true true true false = false := by decide +kernel
private theorem c39 : checkT4 10 12 9 false false false false = false := by decide +kernel
private theorem c40 : checkT5 10 12 9 false false false true false = false := by decide +kernel
private theorem c41 : checkT7 10 12 9 false false false true true false false = false := by decide +kernel
private theorem c42 : checkT7 10 12 9 false false false true true false true = false := by decide +kernel
private theorem c43 : checkT5 10 12 9 false true false false false = false := by decide +kernel
private theorem c44 : checkT7 10 12 9 false true false false true false false = false := by decide +kernel
private theorem c45 : checkT7 10 12 9 false true false false true false true = false := by decide +kernel
private theorem c46 : checkT7 10 12 9 false true false true false false false = false := by decide +kernel
private theorem c47 : checkT7 10 12 9 false true false true false false true = false := by decide +kernel
private theorem c48 : checkT7 10 12 9 false true false true true false false = false := by decide +kernel
private theorem c49 : checkT7 10 12 9 false true false true true false true = false := by decide +kernel
private theorem c50 : checkT5 10 12 9 true false false false false = false := by decide +kernel
private theorem c51 : checkT7 10 12 9 true false false false true false false = false := by decide +kernel
private theorem c52 : checkT7 10 12 9 true false false false true false true = false := by decide +kernel
private theorem c53 : checkT7 10 12 9 true false false true false false false = false := by decide +kernel
private theorem c54 : checkT7 10 12 9 true false false true false false true = false := by decide +kernel
private theorem c55 : checkT7 10 12 9 true false false true true false false = false := by decide +kernel
private theorem c56 : checkT7 10 12 9 true false false true true false true = false := by decide +kernel
private theorem c57 : checkT7 10 12 9 true true false false false false false = false := by decide +kernel
private theorem c58 : checkT7 10 12 9 true true false false false false true = false := by decide +kernel
private theorem c59 : checkT7 10 12 9 true true false false true false false = false := by decide +kernel
private theorem c60 : checkT7 10 12 9 true true false false true false true = false := by decide +kernel
private theorem c61 : checkT7 10 12 9 true true false true false false false = false := by decide +kernel
private theorem c62 : checkT7 10 12 9 true true false true false false true = false := by decide +kernel
private theorem c63 : checkT7 10 12 9 true true false true true false false = false := by decide +kernel
private theorem c64 : checkT7 10 12 9 true true false true true false true = false := by decide +kernel
private theorem c65 : checkT3 10 12 18 false false false = false := by decide +kernel
private theorem c66 : checkT3 10 12 18 false false true = false := by decide +kernel
private theorem c67 : checkT4 10 12 18 false true false false = false := by decide +kernel
private theorem c68 : checkT4 10 12 18 false true false true = false := by decide +kernel
private theorem c69 : checkT4 10 12 18 false true true false = false := by decide +kernel
private theorem c70 : checkT4 10 12 18 false true true true = false := by decide +kernel
private theorem c71 : checkT3 10 12 18 true false false = false := by decide +kernel
private theorem c72 : checkT4 10 12 18 true false true false = false := by decide +kernel
private theorem c73 : checkT4 10 12 18 true false true true = false := by decide +kernel
private theorem c74 : checkT4 10 12 18 true true false false = false := by decide +kernel
private theorem c75 : checkT4 10 12 18 true true false true = false := by decide +kernel
private theorem c76 : checkT5 10 12 18 true true true false false = false := by decide +kernel
private theorem c77 : checkT5 10 12 18 true true true false true = false := by decide +kernel
private theorem c78 : checkT5 10 12 18 true true true true false = false := by decide +kernel
private theorem c79 : checkT5 10 12 18 true true true true true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H4 := by
  have ht_0 : checkT0 8 20 18 = false := (c0F rfl (c1F rfl (c2F rfl c0 (c3F rfl c1 (c4F rfl c2 c3))) (c2F rfl (c3F rfl c4 (c4F rfl c5 (c5F rfl c6 c7))) (c3F rfl (c4F rfl c8 (c5F rfl c9 c10)) (c4F rfl c11 (c5F rfl c12 (c6T rfl c13)))))) (c1F rfl (c2F rfl (c3F rfl c14 (c4F rfl c15 (c5F rfl c16 c17))) (c3F rfl (c4F rfl c18 (c5F rfl c19 c20)) (c4F rfl c21 (c5F rfl c22 c23)))) (c2F rfl (c3F rfl (c4F rfl c24 (c5F rfl c25 (c6T rfl c26))) (c4F rfl (c5F rfl c27 c28) (c5F rfl (c6T rfl c29) (c6T rfl c30)))) (c3F rfl (c4F rfl (c5F rfl c31 c32) (c5F rfl (c6T rfl c33) (c6T rfl c34))) (c4F rfl (c5F rfl c35 c36) (c5F rfl (c6T rfl c37) (c6T rfl c38)))))))
  have ht_1 : checkT0 10 12 9 = false := (c0F rfl (c1F rfl (c2T rfl (c3F rfl c39 (c4F rfl c40 (c5T rfl (c6F rfl c41 c42))))) (c2T rfl (c3F rfl (c4F rfl c43 (c5T rfl (c6F rfl c44 c45))) (c4F rfl (c5T rfl (c6F rfl c46 c47)) (c5T rfl (c6F rfl c48 c49)))))) (c1F rfl (c2T rfl (c3F rfl (c4F rfl c50 (c5T rfl (c6F rfl c51 c52))) (c4F rfl (c5T rfl (c6F rfl c53 c54)) (c5T rfl (c6F rfl c55 c56))))) (c2T rfl (c3F rfl (c4F rfl (c5T rfl (c6F rfl c57 c58)) (c5T rfl (c6F rfl c59 c60))) (c4F rfl (c5T rfl (c6F rfl c61 c62)) (c5T rfl (c6F rfl c63 c64)))))))
  have ht_2 : checkT0 10 12 18 = false := (c0F rfl (c1F rfl (c2F rfl c65 c66) (c2F rfl (c3F rfl c67 c68) (c3F rfl c69 c70))) (c1F rfl (c2F rfl c71 (c3F rfl c72 c73)) (c2F rfl (c3F rfl c74 c75) (c3F rfl (c4F rfl c76 c77) (c4F rfl c78 c79)))))
  simp only [OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H4, OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.subT4, List.all_cons, List.all_nil, Bool.and_true, checkTripleNy, ht_0, ht_1, ht_2]
  rfl
