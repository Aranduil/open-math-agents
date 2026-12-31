import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H4. -/
open private checkTripleNy
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.subT4 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

open A0Ny23Decide

private theorem c0 : checkT4 2 8 9 false false false false = false := by decide +kernel
private theorem c1 : checkT5 2 8 9 false false false true false = false := by decide +kernel
private theorem c2 : checkT6 2 8 9 false false false true true false = false := by decide +kernel
private theorem c3 : checkT7 2 8 9 false false false true true true false = false := by decide +kernel
private theorem c4 : checkT7 2 8 9 false false false true true true true = false := by decide +kernel
private theorem c5 : checkT5 2 8 9 false true false false false = false := by decide +kernel
private theorem c6 : checkT6 2 8 9 false true false false true false = false := by decide +kernel
private theorem c7 : checkT7 2 8 9 false true false false true true false = false := by decide +kernel
private theorem c8 : checkT7 2 8 9 false true false false true true true = false := by decide +kernel
private theorem c9 : checkT6 2 8 9 false true false true false false = false := by decide +kernel
private theorem c10 : checkT7 2 8 9 false true false true false true false = false := by decide +kernel
private theorem c11 : checkT7 2 8 9 false true false true false true true = false := by decide +kernel
private theorem c12 : checkT7 2 8 9 false true false true true false false = false := by decide +kernel
private theorem c13 : checkT7 2 8 9 false true false true true false true = false := by decide +kernel
private theorem c14 : checkT7 2 8 9 false true false true true true false = false := by decide +kernel
private theorem c15 : checkT7 2 8 9 false true false true true true true = false := by decide +kernel
private theorem c16 : checkT5 2 8 9 true false false false false = false := by decide +kernel
private theorem c17 : checkT6 2 8 9 true false false false true false = false := by decide +kernel
private theorem c18 : checkT7 2 8 9 true false false false true true false = false := by decide +kernel
private theorem c19 : checkT7 2 8 9 true false false false true true true = false := by decide +kernel
private theorem c20 : checkT6 2 8 9 true false false true false false = false := by decide +kernel
private theorem c21 : checkT7 2 8 9 true false false true false true false = false := by decide +kernel
private theorem c22 : checkT7 2 8 9 true false false true false true true = false := by decide +kernel
private theorem c23 : checkT7 2 8 9 true false false true true false false = false := by decide +kernel
private theorem c24 : checkT7 2 8 9 true false false true true false true = false := by decide +kernel
private theorem c25 : checkT7 2 8 9 true false false true true true false = false := by decide +kernel
private theorem c26 : checkT7 2 8 9 true false false true true true true = false := by decide +kernel
private theorem c27 : checkT7 2 8 9 true true false false false false false = false := by decide +kernel
private theorem c28 : checkT7 2 8 9 true true false false false false true = false := by decide +kernel
private theorem c29 : checkT7 2 8 9 true true false false false true false = false := by decide +kernel
private theorem c30 : checkT7 2 8 9 true true false false false true true = false := by decide +kernel
private theorem c31 : checkT7 2 8 9 true true false false true false false = false := by decide +kernel
private theorem c32 : checkT7 2 8 9 true true false false true false true = false := by decide +kernel
private theorem c33 : checkT7 2 8 9 true true false false true true false = false := by decide +kernel
private theorem c34 : checkT7 2 8 9 true true false false true true true = false := by decide +kernel
private theorem c35 : checkT7 2 8 9 true true false true false false false = false := by decide +kernel
private theorem c36 : checkT7 2 8 9 true true false true false false true = false := by decide +kernel
private theorem c37 : checkT7 2 8 9 true true false true false true false = false := by decide +kernel
private theorem c38 : checkT7 2 8 9 true true false true false true true = false := by decide +kernel
private theorem c39 : checkT7 2 8 9 true true false true true false false = false := by decide +kernel
private theorem c40 : checkT7 2 8 9 true true false true true false true = false := by decide +kernel
private theorem c41 : checkT7 2 8 9 true true false true true true false = false := by decide +kernel
private theorem c42 : checkT7 2 8 9 true true false true true true true = false := by decide +kernel
private theorem c43 : checkT4 2 9 2 false false false false = false := by decide +kernel
private theorem c44 : checkT5 2 9 2 false false false true false = false := by decide +kernel
private theorem c45 : checkT5 2 9 2 false false false true true = false := by decide +kernel
private theorem c46 : checkT5 2 9 2 false true false false false = false := by decide +kernel
private theorem c47 : checkT5 2 9 2 false true false false true = false := by decide +kernel
private theorem c48 : checkT6 2 9 2 false true false true false false = false := by decide +kernel
private theorem c49 : checkT6 2 9 2 false true false true false true = false := by decide +kernel
private theorem c50 : checkT7 2 9 2 false true false true true false false = false := by decide +kernel
private theorem c51 : checkT7 2 9 2 false true false true true false true = false := by decide +kernel
private theorem c52 : checkT7 2 9 2 false true false true true true false = false := by decide +kernel
private theorem c53 : checkT7 2 9 2 false true false true true true true = false := by decide +kernel
private theorem c54 : checkT4 2 9 2 true false false false = false := by decide +kernel
private theorem c55 : checkT6 2 9 2 true false false true false false = false := by decide +kernel
private theorem c56 : checkT6 2 9 2 true false false true false true = false := by decide +kernel
private theorem c57 : checkT6 2 9 2 true false false true true false = false := by decide +kernel
private theorem c58 : checkT6 2 9 2 true false false true true true = false := by decide +kernel
private theorem c59 : checkT6 2 9 2 true true false false false false = false := by decide +kernel
private theorem c60 : checkT6 2 9 2 true true false false false true = false := by decide +kernel
private theorem c61 : checkT6 2 9 2 true true false false true false = false := by decide +kernel
private theorem c62 : checkT7 2 9 2 true true false false true true false = false := by decide +kernel
private theorem c63 : checkT7 2 9 2 true true false false true true true = false := by decide +kernel
private theorem c64 : checkT7 2 9 2 true true false true false false false = false := by decide +kernel
private theorem c65 : checkT7 2 9 2 true true false true false false true = false := by decide +kernel
private theorem c66 : checkT7 2 9 2 true true false true false true false = false := by decide +kernel
private theorem c67 : checkT7 2 9 2 true true false true false true true = false := by decide +kernel
private theorem c68 : checkT7 2 9 2 true true false true true false false = false := by decide +kernel
private theorem c69 : checkT7 2 9 2 true true false true true false true = false := by decide +kernel
private theorem c70 : checkT7 2 9 2 true true false true true true false = false := by decide +kernel
private theorem c71 : checkT7 2 9 2 true true false true true true true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
  have ht_0 : checkT0 2 8 9 = false := (c0F rfl (c1F rfl (c2T rfl (c3F rfl c0 (c4F rfl c1 (c5F rfl c2 (c6F rfl c3 c4))))) (c2T rfl (c3F rfl (c4F rfl c5 (c5F rfl c6 (c6F rfl c7 c8))) (c4F rfl (c5F rfl c9 (c6F rfl c10 c11)) (c5F rfl (c6F rfl c12 c13) (c6F rfl c14 c15)))))) (c1F rfl (c2T rfl (c3F rfl (c4F rfl c16 (c5F rfl c17 (c6F rfl c18 c19))) (c4F rfl (c5F rfl c20 (c6F rfl c21 c22)) (c5F rfl (c6F rfl c23 c24) (c6F rfl c25 c26))))) (c2T rfl (c3F rfl (c4F rfl (c5F rfl (c6F rfl c27 c28) (c6F rfl c29 c30)) (c5F rfl (c6F rfl c31 c32) (c6F rfl c33 c34))) (c4F rfl (c5F rfl (c6F rfl c35 c36) (c6F rfl c37 c38)) (c5F rfl (c6F rfl c39 c40) (c6F rfl c41 c42)))))))
  have ht_1 : checkT0 2 9 2 = false := (c0F rfl (c1F rfl (c2T rfl (c3F rfl c43 (c4F rfl c44 c45))) (c2T rfl (c3F rfl (c4F rfl c46 c47) (c4F rfl (c5F rfl c48 c49) (c5F rfl (c6F rfl c50 c51) (c6F rfl c52 c53)))))) (c1F rfl (c2T rfl (c3F rfl c54 (c4F rfl (c5F rfl c55 c56) (c5F rfl c57 c58)))) (c2T rfl (c3F rfl (c4F rfl (c5F rfl c59 c60) (c5F rfl c61 (c6F rfl c62 c63))) (c4F rfl (c5F rfl (c6F rfl c64 c65) (c6F rfl c66 c67)) (c5F rfl (c6F rfl c68 c69) (c6F rfl c70 c71)))))))
  simp only [OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4, OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.subT4, List.all_cons, List.all_nil, Bool.and_true, checkTripleNy, ht_0, ht_1]
  rfl
