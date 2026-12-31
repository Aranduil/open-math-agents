import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3. -/
open private checkTripleNy
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.subT3 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

open A0Ny23Decide

private theorem c0 : checkT5 2 4 9 false false false false false = false := by decide +kernel
private theorem c1 : checkT5 2 4 9 false false false false true = false := by decide +kernel
private theorem c2 : checkT5 2 4 9 false false false true false = false := by decide +kernel
private theorem c3 : checkT6 2 4 9 false false false true true false = false := by decide +kernel
private theorem c4 : checkT7 2 4 9 false false false true true true false = false := by decide +kernel
private theorem c5 : checkT7 2 4 9 false false false true true true true = false := by decide +kernel
private theorem c6 : checkT5 2 4 9 false true false false false = false := by decide +kernel
private theorem c7 : checkT6 2 4 9 false true false false true false = false := by decide +kernel
private theorem c8 : checkT7 2 4 9 false true false false true true false = false := by decide +kernel
private theorem c9 : checkT7 2 4 9 false true false false true true true = false := by decide +kernel
private theorem c10 : checkT6 2 4 9 false true false true false false = false := by decide +kernel
private theorem c11 : checkT7 2 4 9 false true false true false true false = false := by decide +kernel
private theorem c12 : checkT7 2 4 9 false true false true false true true = false := by decide +kernel
private theorem c13 : checkT7 2 4 9 false true false true true false false = false := by decide +kernel
private theorem c14 : checkT7 2 4 9 false true false true true false true = false := by decide +kernel
private theorem c15 : checkT7 2 4 9 false true false true true true false = false := by decide +kernel
private theorem c16 : checkT7 2 4 9 false true false true true true true = false := by decide +kernel
private theorem c17 : checkT5 2 4 9 true false false false false = false := by decide +kernel
private theorem c18 : checkT6 2 4 9 true false false false true false = false := by decide +kernel
private theorem c19 : checkT7 2 4 9 true false false false true true false = false := by decide +kernel
private theorem c20 : checkT7 2 4 9 true false false false true true true = false := by decide +kernel
private theorem c21 : checkT6 2 4 9 true false false true false false = false := by decide +kernel
private theorem c22 : checkT7 2 4 9 true false false true false true false = false := by decide +kernel
private theorem c23 : checkT7 2 4 9 true false false true false true true = false := by decide +kernel
private theorem c24 : checkT7 2 4 9 true false false true true false false = false := by decide +kernel
private theorem c25 : checkT7 2 4 9 true false false true true false true = false := by decide +kernel
private theorem c26 : checkT7 2 4 9 true false false true true true false = false := by decide +kernel
private theorem c27 : checkT7 2 4 9 true false false true true true true = false := by decide +kernel
private theorem c28 : checkT7 2 4 9 true true false false false false false = false := by decide +kernel
private theorem c29 : checkT7 2 4 9 true true false false false false true = false := by decide +kernel
private theorem c30 : checkT7 2 4 9 true true false false false true false = false := by decide +kernel
private theorem c31 : checkT7 2 4 9 true true false false false true true = false := by decide +kernel
private theorem c32 : checkT7 2 4 9 true true false false true false false = false := by decide +kernel
private theorem c33 : checkT7 2 4 9 true true false false true false true = false := by decide +kernel
private theorem c34 : checkT7 2 4 9 true true false false true true false = false := by decide +kernel
private theorem c35 : checkT7 2 4 9 true true false false true true true = false := by decide +kernel
private theorem c36 : checkT7 2 4 9 true true false true false false false = false := by decide +kernel
private theorem c37 : checkT7 2 4 9 true true false true false false true = false := by decide +kernel
private theorem c38 : checkT7 2 4 9 true true false true false true false = false := by decide +kernel
private theorem c39 : checkT7 2 4 9 true true false true false true true = false := by decide +kernel
private theorem c40 : checkT7 2 4 9 true true false true true false false = false := by decide +kernel
private theorem c41 : checkT7 2 4 9 true true false true true false true = false := by decide +kernel
private theorem c42 : checkT7 2 4 9 true true false true true true false = false := by decide +kernel
private theorem c43 : checkT7 2 4 9 true true false true true true true = false := by decide +kernel
private theorem c44 : checkT4 2 5 10 false false false false = false := by decide +kernel
private theorem c45 : checkT5 2 5 10 false false false true false = false := by decide +kernel
private theorem c46 : checkT5 2 5 10 false false false true true = false := by decide +kernel
private theorem c47 : checkT5 2 5 10 false false true false false = false := by decide +kernel
private theorem c48 : checkT5 2 5 10 false false true false true = false := by decide +kernel
private theorem c49 : checkT7 2 5 10 false false true true false false false = false := by decide +kernel
private theorem c50 : checkT7 2 5 10 false false true true false false true = false := by decide +kernel
private theorem c51 : checkT7 2 5 10 false false true true true false false = false := by decide +kernel
private theorem c52 : checkT7 2 5 10 false false true true true false true = false := by decide +kernel
private theorem c53 : checkT5 2 5 10 true false false false false = false := by decide +kernel
private theorem c54 : checkT5 2 5 10 true false false false true = false := by decide +kernel
private theorem c55 : checkT7 2 5 10 true false false true false false false = false := by decide +kernel
private theorem c56 : checkT7 2 5 10 true false false true false false true = false := by decide +kernel
private theorem c57 : checkT7 2 5 10 true false false true true false false = false := by decide +kernel
private theorem c58 : checkT7 2 5 10 true false false true true false true = false := by decide +kernel
private theorem c59 : checkT5 2 5 10 true false true false false = false := by decide +kernel
private theorem c60 : checkT7 2 5 10 true false true false true false false = false := by decide +kernel
private theorem c61 : checkT7 2 5 10 true false true false true false true = false := by decide +kernel
private theorem c62 : checkT7 2 5 10 true false true true false false false = false := by decide +kernel
private theorem c63 : checkT7 2 5 10 true false true true false false true = false := by decide +kernel
private theorem c64 : checkT7 2 5 10 true false true true true false false = false := by decide +kernel
private theorem c65 : checkT7 2 5 10 true false true true true false true = false := by decide +kernel
private theorem c66 : checkT4 2 5 11 false false false false = false := by decide +kernel
private theorem c67 : checkT5 2 5 11 false false false true false = false := by decide +kernel
private theorem c68 : checkT5 2 5 11 false false false true true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  have ht_0 : checkT0 2 4 9 = false := (c0F rfl (c1F rfl (c2T rfl (c3F rfl (c4F rfl c0 c1) (c4F rfl c2 (c5F rfl c3 (c6F rfl c4 c5))))) (c2T rfl (c3F rfl (c4F rfl c6 (c5F rfl c7 (c6F rfl c8 c9))) (c4F rfl (c5F rfl c10 (c6F rfl c11 c12)) (c5F rfl (c6F rfl c13 c14) (c6F rfl c15 c16)))))) (c1F rfl (c2T rfl (c3F rfl (c4F rfl c17 (c5F rfl c18 (c6F rfl c19 c20))) (c4F rfl (c5F rfl c21 (c6F rfl c22 c23)) (c5F rfl (c6F rfl c24 c25) (c6F rfl c26 c27))))) (c2T rfl (c3F rfl (c4F rfl (c5F rfl (c6F rfl c28 c29) (c6F rfl c30 c31)) (c5F rfl (c6F rfl c32 c33) (c6F rfl c34 c35))) (c4F rfl (c5F rfl (c6F rfl c36 c37) (c6F rfl c38 c39)) (c5F rfl (c6F rfl c40 c41) (c6F rfl c42 c43)))))))
  have ht_1 : checkT0 2 5 10 = false := (c0F rfl (c1T rfl (c2F rfl (c3F rfl c44 (c4F rfl c45 c46)) (c3F rfl (c4F rfl c47 c48) (c4F rfl (c5T rfl (c6F rfl c49 c50)) (c5T rfl (c6F rfl c51 c52)))))) (c1T rfl (c2F rfl (c3F rfl (c4F rfl c53 c54) (c4F rfl (c5T rfl (c6F rfl c55 c56)) (c5T rfl (c6F rfl c57 c58)))) (c3F rfl (c4F rfl c59 (c5T rfl (c6F rfl c60 c61))) (c4F rfl (c5T rfl (c6F rfl c62 c63)) (c5T rfl (c6F rfl c64 c65)))))))
  have ht_2 : checkT0 2 5 11 = false := (c0T rfl (c1T rfl (c2T rfl (c3F rfl c66 (c4F rfl c67 c68)))))
  simp only [OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3, OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.subT3, List.all_cons, List.all_nil, Bool.and_true, checkTripleNy, ht_0, ht_1, ht_2]
  rfl
