import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3. -/
open private checkTripleNy
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.subT3 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1

open A0Ny23Decide

private theorem c0 : checkT5 2 5 9 false false false false false = false := by decide +kernel
private theorem c1 : checkT6 2 5 9 false false false false true false = false := by decide +kernel
private theorem c2 : checkT7 2 5 9 false false false false true true false = false := by decide +kernel
private theorem c3 : checkT7 2 5 9 false false false false true true true = false := by decide +kernel
private theorem c4 : checkT6 2 5 9 false false false true false false = false := by decide +kernel
private theorem c5 : checkT6 2 5 9 false false false true false true = false := by decide +kernel
private theorem c6 : checkT7 2 5 9 false false false true true false false = false := by decide +kernel
private theorem c7 : checkT7 2 5 9 false false false true true false true = false := by decide +kernel
private theorem c8 : checkT7 2 5 9 false false false true true true false = false := by decide +kernel
private theorem c9 : checkT7 2 5 9 false false false true true true true = false := by decide +kernel
private theorem c10 : checkT6 2 5 9 true false false false false false = false := by decide +kernel
private theorem c11 : checkT6 2 5 9 true false false false false true = false := by decide +kernel
private theorem c12 : checkT7 2 5 9 true false false false true false false = false := by decide +kernel
private theorem c13 : checkT7 2 5 9 true false false false true false true = false := by decide +kernel
private theorem c14 : checkT7 2 5 9 true false false false true true false = false := by decide +kernel
private theorem c15 : checkT7 2 5 9 true false false false true true true = false := by decide +kernel
private theorem c16 : checkT6 2 5 9 true false false true false false = false := by decide +kernel
private theorem c17 : checkT7 2 5 9 true false false true false true false = false := by decide +kernel
private theorem c18 : checkT7 2 5 9 true false false true false true true = false := by decide +kernel
private theorem c19 : checkT7 2 5 9 true false false true true false false = false := by decide +kernel
private theorem c20 : checkT7 2 5 9 true false false true true false true = false := by decide +kernel
private theorem c21 : checkT7 2 5 9 true false false true true true false = false := by decide +kernel
private theorem c22 : checkT7 2 5 9 true false false true true true true = false := by decide +kernel
private theorem c23 : checkT3 2 8 10 false false false = false := by decide +kernel
private theorem c24 : checkT4 2 8 10 false false true false = false := by decide +kernel
private theorem c25 : checkT5 2 8 10 false false true true false = false := by decide +kernel
private theorem c26 : checkT5 2 8 10 false false true true true = false := by decide +kernel
private theorem c27 : checkT4 2 8 10 false true false false = false := by decide +kernel
private theorem c28 : checkT5 2 8 10 false true false true false = false := by decide +kernel
private theorem c29 : checkT5 2 8 10 false true false true true = false := by decide +kernel
private theorem c30 : checkT5 2 8 10 false true true false false = false := by decide +kernel
private theorem c31 : checkT5 2 8 10 false true true false true = false := by decide +kernel
private theorem c32 : checkT5 2 8 10 false true true true false = false := by decide +kernel
private theorem c33 : checkT7 2 8 10 false true true true true false false = false := by decide +kernel
private theorem c34 : checkT7 2 8 10 false true true true true false true = false := by decide +kernel
private theorem c35 : checkT4 2 8 10 true false false false = false := by decide +kernel
private theorem c36 : checkT5 2 8 10 true false false true false = false := by decide +kernel
private theorem c37 : checkT5 2 8 10 true false false true true = false := by decide +kernel
private theorem c38 : checkT4 2 8 10 true false true false = false := by decide +kernel
private theorem c39 : checkT5 2 8 10 true false true true false = false := by decide +kernel
private theorem c40 : checkT7 2 8 10 true false true true true false false = false := by decide +kernel
private theorem c41 : checkT7 2 8 10 true false true true true false true = false := by decide +kernel
private theorem c42 : checkT5 2 8 10 true true false false false = false := by decide +kernel
private theorem c43 : checkT5 2 8 10 true true false false true = false := by decide +kernel
private theorem c44 : checkT5 2 8 10 true true false true false = false := by decide +kernel
private theorem c45 : checkT7 2 8 10 true true false true true false false = false := by decide +kernel
private theorem c46 : checkT7 2 8 10 true true false true true false true = false := by decide +kernel
private theorem c47 : checkT5 2 8 10 true true true false false = false := by decide +kernel
private theorem c48 : checkT7 2 8 10 true true true false true false false = false := by decide +kernel
private theorem c49 : checkT7 2 8 10 true true true false true false true = false := by decide +kernel
private theorem c50 : checkT7 2 8 10 true true true true false false false = false := by decide +kernel
private theorem c51 : checkT7 2 8 10 true true true true false false true = false := by decide +kernel
private theorem c52 : checkT7 2 8 10 true true true true true false false = false := by decide +kernel
private theorem c53 : checkT7 2 8 10 true true true true true false true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
  have ht_0 : checkT0 2 5 9 = false := (c0F rfl (c1T rfl (c2T rfl (c3F rfl (c4F rfl c0 (c5F rfl c1 (c6F rfl c2 c3))) (c4F rfl (c5F rfl c4 c5) (c5F rfl (c6F rfl c6 c7) (c6F rfl c8 c9)))))) (c1T rfl (c2T rfl (c3F rfl (c4F rfl (c5F rfl c10 c11) (c5F rfl (c6F rfl c12 c13) (c6F rfl c14 c15))) (c4F rfl (c5F rfl c16 (c6F rfl c17 c18)) (c5F rfl (c6F rfl c19 c20) (c6F rfl c21 c22)))))))
  have ht_1 : checkT0 2 8 10 = false := (c0F rfl (c1F rfl (c2F rfl c23 (c3F rfl c24 (c4F rfl c25 c26))) (c2F rfl (c3F rfl c27 (c4F rfl c28 c29)) (c3F rfl (c4F rfl c30 c31) (c4F rfl c32 (c5T rfl (c6F rfl c33 c34)))))) (c1F rfl (c2F rfl (c3F rfl c35 (c4F rfl c36 c37)) (c3F rfl c38 (c4F rfl c39 (c5T rfl (c6F rfl c40 c41))))) (c2F rfl (c3F rfl (c4F rfl c42 c43) (c4F rfl c44 (c5T rfl (c6F rfl c45 c46)))) (c3F rfl (c4F rfl c47 (c5T rfl (c6F rfl c48 c49))) (c4F rfl (c5T rfl (c6F rfl c50 c51)) (c5T rfl (c6F rfl c52 c53)))))))
  simp only [OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3, OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.subT3, List.all_cons, List.all_nil, Bool.and_true, checkTripleNy, ht_0, ht_1]
  rfl
