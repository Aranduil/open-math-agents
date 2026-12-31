import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3. -/
open private checkTripleNy
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.subT3 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1

open A0Ny23Decide

private theorem c0 : checkT4 2 4 11 false false false false = false := by decide +kernel
private theorem c1 : checkT5 2 4 11 false false false true false = false := by decide +kernel
private theorem c2 : checkT5 2 4 11 false false false true true = false := by decide +kernel
private theorem c3 : checkT5 2 4 11 false true false false false = false := by decide +kernel
private theorem c4 : checkT5 2 4 11 false true false false true = false := by decide +kernel
private theorem c5 : checkT7 2 4 11 false true false true false false false = false := by decide +kernel
private theorem c6 : checkT7 2 4 11 false true false true false false true = false := by decide +kernel
private theorem c7 : checkT7 2 4 11 false true false true true false false = false := by decide +kernel
private theorem c8 : checkT7 2 4 11 false true false true true false true = false := by decide +kernel
private theorem c9 : checkT5 2 5 3 false false false false false = false := by decide +kernel
private theorem c10 : checkT5 2 5 3 false false false false true = false := by decide +kernel
private theorem c11 : checkT6 2 5 3 false false false true false false = false := by decide +kernel
private theorem c12 : checkT6 2 5 3 false false false true false true = false := by decide +kernel
private theorem c13 : checkT6 2 5 3 false false false true true false = false := by decide +kernel
private theorem c14 : checkT7 2 5 3 false false false true true true false = false := by decide +kernel
private theorem c15 : checkT7 2 5 3 false false false true true true true = false := by decide +kernel
private theorem c16 : checkT6 2 5 3 false false true false false false = false := by decide +kernel
private theorem c17 : checkT6 2 5 3 false false true false false true = false := by decide +kernel
private theorem c18 : checkT6 2 5 3 false false true false true false = false := by decide +kernel
private theorem c19 : checkT7 2 5 3 false false true false true true false = false := by decide +kernel
private theorem c20 : checkT7 2 5 3 false false true false true true true = false := by decide +kernel
private theorem c21 : checkT6 2 5 3 false false true true false false = false := by decide +kernel
private theorem c22 : checkT7 2 5 3 false false true true false true false = false := by decide +kernel
private theorem c23 : checkT7 2 5 3 false false true true false true true = false := by decide +kernel
private theorem c24 : checkT7 2 5 3 false false true true true false false = false := by decide +kernel
private theorem c25 : checkT7 2 5 3 false false true true true false true = false := by decide +kernel
private theorem c26 : checkT7 2 5 3 false false true true true true false = false := by decide +kernel
private theorem c27 : checkT7 2 5 3 false false true true true true true = false := by decide +kernel
private theorem c28 : checkT5 2 5 8 false false false false false = false := by decide +kernel
private theorem c29 : checkT5 2 5 8 false false false false true = false := by decide +kernel
private theorem c30 : checkT5 2 5 8 false false false true false = false := by decide +kernel
private theorem c31 : checkT6 2 5 8 false false false true true false = false := by decide +kernel
private theorem c32 : checkT7 2 5 8 false false false true true true false = false := by decide +kernel
private theorem c33 : checkT7 2 5 8 false false false true true true true = false := by decide +kernel
private theorem c34 : checkT5 2 5 8 false false true false false = false := by decide +kernel
private theorem c35 : checkT6 2 5 8 false false true false true false = false := by decide +kernel
private theorem c36 : checkT6 2 5 8 false false true false true true = false := by decide +kernel
private theorem c37 : checkT6 2 5 8 false false true true false false = false := by decide +kernel
private theorem c38 : checkT7 2 5 8 false false true true false true false = false := by decide +kernel
private theorem c39 : checkT7 2 5 8 false false true true false true true = false := by decide +kernel
private theorem c40 : checkT7 2 5 8 false false true true true false false = false := by decide +kernel
private theorem c41 : checkT7 2 5 8 false false true true true false true = false := by decide +kernel
private theorem c42 : checkT7 2 5 8 false false true true true true false = false := by decide +kernel
private theorem c43 : checkT7 2 5 8 false false true true true true true = false := by decide +kernel
private theorem c44 : checkT5 2 5 8 true false false false false = false := by decide +kernel
private theorem c45 : checkT6 2 5 8 true false false false true false = false := by decide +kernel
private theorem c46 : checkT7 2 5 8 true false false false true true false = false := by decide +kernel
private theorem c47 : checkT7 2 5 8 true false false false true true true = false := by decide +kernel
private theorem c48 : checkT6 2 5 8 true false false true false false = false := by decide +kernel
private theorem c49 : checkT7 2 5 8 true false false true false true false = false := by decide +kernel
private theorem c50 : checkT7 2 5 8 true false false true false true true = false := by decide +kernel
private theorem c51 : checkT7 2 5 8 true false false true true false false = false := by decide +kernel
private theorem c52 : checkT7 2 5 8 true false false true true false true = false := by decide +kernel
private theorem c53 : checkT7 2 5 8 true false false true true true false = false := by decide +kernel
private theorem c54 : checkT7 2 5 8 true false false true true true true = false := by decide +kernel
private theorem c55 : checkT6 2 5 8 true false true false false false = false := by decide +kernel
private theorem c56 : checkT7 2 5 8 true false true false false true false = false := by decide +kernel
private theorem c57 : checkT7 2 5 8 true false true false false true true = false := by decide +kernel
private theorem c58 : checkT7 2 5 8 true false true false true false false = false := by decide +kernel
private theorem c59 : checkT7 2 5 8 true false true false true false true = false := by decide +kernel
private theorem c60 : checkT7 2 5 8 true false true false true true false = false := by decide +kernel
private theorem c61 : checkT7 2 5 8 true false true false true true true = false := by decide +kernel
private theorem c62 : checkT7 2 5 8 true false true true false false false = false := by decide +kernel
private theorem c63 : checkT7 2 5 8 true false true true false false true = false := by decide +kernel
private theorem c64 : checkT7 2 5 8 true false true true false true false = false := by decide +kernel
private theorem c65 : checkT7 2 5 8 true false true true false true true = false := by decide +kernel
private theorem c66 : checkT7 2 5 8 true false true true true false false = false := by decide +kernel
private theorem c67 : checkT7 2 5 8 true false true true true false true = false := by decide +kernel
private theorem c68 : checkT7 2 5 8 true false true true true true false = false := by decide +kernel
private theorem c69 : checkT7 2 5 8 true false true true true true true = false := by decide +kernel
private theorem c70 : checkT3 2 8 2 false false false = false := by decide +kernel
private theorem c71 : checkT3 2 8 2 false false true = false := by decide +kernel
private theorem c72 : checkT4 2 8 2 false true false false = false := by decide +kernel
private theorem c73 : checkT4 2 8 2 false true false true = false := by decide +kernel
private theorem c74 : checkT4 2 8 2 false true true false = false := by decide +kernel
private theorem c75 : checkT5 2 8 2 false true true true false = false := by decide +kernel
private theorem c76 : checkT5 2 8 2 false true true true true = false := by decide +kernel
private theorem c77 : checkT3 2 8 2 true false false = false := by decide +kernel
private theorem c78 : checkT4 2 8 2 true false true false = false := by decide +kernel
private theorem c79 : checkT5 2 8 2 true false true true false = false := by decide +kernel
private theorem c80 : checkT5 2 8 2 true false true true true = false := by decide +kernel
private theorem c81 : checkT4 2 8 2 true true false false = false := by decide +kernel
private theorem c82 : checkT5 2 8 2 true true false true false = false := by decide +kernel
private theorem c83 : checkT5 2 8 2 true true false true true = false := by decide +kernel
private theorem c84 : checkT5 2 8 2 true true true false false = false := by decide +kernel
private theorem c85 : checkT5 2 8 2 true true true false true = false := by decide +kernel
private theorem c86 : checkT5 2 8 2 true true true true false = false := by decide +kernel
private theorem c87 : checkT6 2 8 2 true true true true true false = false := by decide +kernel
private theorem c88 : checkT6 2 8 2 true true true true true true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
  have ht_0 : checkT0 2 4 11 = false := (c0T rfl (c1F rfl (c2T rfl (c3F rfl c0 (c4F rfl c1 c2))) (c2T rfl (c3F rfl (c4F rfl c3 c4) (c4F rfl (c5T rfl (c6F rfl c5 c6)) (c5T rfl (c6F rfl c7 c8)))))))
  have ht_1 : checkT0 2 5 3 = false := (c0T rfl (c1T rfl (c2F rfl (c3F rfl (c4F rfl c9 c10) (c4F rfl (c5F rfl c11 c12) (c5F rfl c13 (c6F rfl c14 c15)))) (c3F rfl (c4F rfl (c5F rfl c16 c17) (c5F rfl c18 (c6F rfl c19 c20))) (c4F rfl (c5F rfl c21 (c6F rfl c22 c23)) (c5F rfl (c6F rfl c24 c25) (c6F rfl c26 c27)))))))
  have ht_2 : checkT0 2 5 8 = false := (c0F rfl (c1T rfl (c2F rfl (c3F rfl (c4F rfl c28 c29) (c4F rfl c30 (c5F rfl c31 (c6F rfl c32 c33)))) (c3F rfl (c4F rfl c34 (c5F rfl c35 c36)) (c4F rfl (c5F rfl c37 (c6F rfl c38 c39)) (c5F rfl (c6F rfl c40 c41) (c6F rfl c42 c43)))))) (c1T rfl (c2F rfl (c3F rfl (c4F rfl c44 (c5F rfl c45 (c6F rfl c46 c47))) (c4F rfl (c5F rfl c48 (c6F rfl c49 c50)) (c5F rfl (c6F rfl c51 c52) (c6F rfl c53 c54)))) (c3F rfl (c4F rfl (c5F rfl c55 (c6F rfl c56 c57)) (c5F rfl (c6F rfl c58 c59) (c6F rfl c60 c61))) (c4F rfl (c5F rfl (c6F rfl c62 c63) (c6F rfl c64 c65)) (c5F rfl (c6F rfl c66 c67) (c6F rfl c68 c69)))))))
  have ht_3 : checkT0 2 8 2 = false := (c0F rfl (c1F rfl (c2F rfl c70 c71) (c2F rfl (c3F rfl c72 c73) (c3F rfl c74 (c4F rfl c75 c76)))) (c1F rfl (c2F rfl c77 (c3F rfl c78 (c4F rfl c79 c80))) (c2F rfl (c3F rfl c81 (c4F rfl c82 c83)) (c3F rfl (c4F rfl c84 c85) (c4F rfl c86 (c5F rfl c87 c88))))))
  simp only [OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3, OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.subT3, List.all_cons, List.all_nil, Bool.and_true, checkTripleNy, ht_0, ht_1, ht_2, ht_3]
  rfl
