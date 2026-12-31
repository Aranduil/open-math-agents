import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3. -/
open private checkTripleNy
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.subT3 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

open A0Ny23Decide

private theorem c0 : checkT3 8 8 16 false false false = false := by decide +kernel
private theorem c1 : checkT3 8 8 16 false false true = false := by decide +kernel
private theorem c2 : checkT4 8 8 16 false true false false = false := by decide +kernel
private theorem c3 : checkT5 8 8 16 false true false true false = false := by decide +kernel
private theorem c4 : checkT6 8 8 16 false true false true true false = false := by decide +kernel
private theorem c5 : checkT6 8 8 16 false true false true true true = false := by decide +kernel
private theorem c6 : checkT5 8 8 16 false true true false false = false := by decide +kernel
private theorem c7 : checkT5 8 8 16 false true true false true = false := by decide +kernel
private theorem c8 : checkT5 8 8 16 false true true true false = false := by decide +kernel
private theorem c9 : checkT6 8 8 16 false true true true true false = false := by decide +kernel
private theorem c10 : checkT6 8 8 16 false true true true true true = false := by decide +kernel
private theorem c11 : checkT4 8 8 16 true false false false = false := by decide +kernel
private theorem c12 : checkT5 8 8 16 true false false true false = false := by decide +kernel
private theorem c13 : checkT6 8 8 16 true false false true true false = false := by decide +kernel
private theorem c14 : checkT6 8 8 16 true false false true true true = false := by decide +kernel
private theorem c15 : checkT5 8 8 16 true false true false false = false := by decide +kernel
private theorem c16 : checkT5 8 8 16 true false true false true = false := by decide +kernel
private theorem c17 : checkT5 8 8 16 true false true true false = false := by decide +kernel
private theorem c18 : checkT6 8 8 16 true false true true true false = false := by decide +kernel
private theorem c19 : checkT6 8 8 16 true false true true true true = false := by decide +kernel
private theorem c20 : checkT5 8 8 16 true true false false false = false := by decide +kernel
private theorem c21 : checkT6 8 8 16 true true false false true false = false := by decide +kernel
private theorem c22 : checkT7 8 8 16 true true false false true true false = false := by decide +kernel
private theorem c23 : checkT7 8 8 16 true true false false true true true = false := by decide +kernel
private theorem c24 : checkT6 8 8 16 true true false true false false = false := by decide +kernel
private theorem c25 : checkT6 8 8 16 true true false true false true = false := by decide +kernel
private theorem c26 : checkT7 8 8 16 true true false true true false false = false := by decide +kernel
private theorem c27 : checkT7 8 8 16 true true false true true false true = false := by decide +kernel
private theorem c28 : checkT7 8 8 16 true true false true true true false = false := by decide +kernel
private theorem c29 : checkT7 8 8 16 true true false true true true true = false := by decide +kernel
private theorem c30 : checkT5 8 8 16 true true true false false = false := by decide +kernel
private theorem c31 : checkT7 8 8 16 true true true false true false false = false := by decide +kernel
private theorem c32 : checkT7 8 8 16 true true true false true false true = false := by decide +kernel
private theorem c33 : checkT7 8 8 16 true true true false true true false = false := by decide +kernel
private theorem c34 : checkT7 8 8 16 true true true false true true true = false := by decide +kernel
private theorem c35 : checkT6 8 8 16 true true true true false false = false := by decide +kernel
private theorem c36 : checkT6 8 8 16 true true true true false true = false := by decide +kernel
private theorem c37 : checkT7 8 8 16 true true true true true false false = false := by decide +kernel
private theorem c38 : checkT7 8 8 16 true true true true true false true = false := by decide +kernel
private theorem c39 : checkT7 8 8 16 true true true true true true false = false := by decide +kernel
private theorem c40 : checkT7 8 8 16 true true true true true true true = false := by decide +kernel
private theorem c41 : checkT4 8 9 16 false false false false = false := by decide +kernel
private theorem c42 : checkT5 8 9 16 false false false true false = false := by decide +kernel
private theorem c43 : checkT6 8 9 16 false false false true true false = false := by decide +kernel
private theorem c44 : checkT6 8 9 16 false false false true true true = false := by decide +kernel
private theorem c45 : checkT5 8 9 16 false true false false false = false := by decide +kernel
private theorem c46 : checkT6 8 9 16 false true false false true false = false := by decide +kernel
private theorem c47 : checkT7 8 9 16 false true false false true true false = false := by decide +kernel
private theorem c48 : checkT7 8 9 16 false true false false true true true = false := by decide +kernel
private theorem c49 : checkT6 8 9 16 false true false true false false = false := by decide +kernel
private theorem c50 : checkT7 8 9 16 false true false true false true false = false := by decide +kernel
private theorem c51 : checkT7 8 9 16 false true false true false true true = false := by decide +kernel
private theorem c52 : checkT7 8 9 16 false true false true true false false = false := by decide +kernel
private theorem c53 : checkT7 8 9 16 false true false true true false true = false := by decide +kernel
private theorem c54 : checkT7 8 9 16 false true false true true true false = false := by decide +kernel
private theorem c55 : checkT7 8 9 16 false true false true true true true = false := by decide +kernel
private theorem c56 : checkT5 8 9 16 true false false false false = false := by decide +kernel
private theorem c57 : checkT6 8 9 16 true false false false true false = false := by decide +kernel
private theorem c58 : checkT7 8 9 16 true false false false true true false = false := by decide +kernel
private theorem c59 : checkT7 8 9 16 true false false false true true true = false := by decide +kernel
private theorem c60 : checkT6 8 9 16 true false false true false false = false := by decide +kernel
private theorem c61 : checkT7 8 9 16 true false false true false true false = false := by decide +kernel
private theorem c62 : checkT7 8 9 16 true false false true false true true = false := by decide +kernel
private theorem c63 : checkT7 8 9 16 true false false true true false false = false := by decide +kernel
private theorem c64 : checkT7 8 9 16 true false false true true false true = false := by decide +kernel
private theorem c65 : checkT7 8 9 16 true false false true true true false = false := by decide +kernel
private theorem c66 : checkT7 8 9 16 true false false true true true true = false := by decide +kernel
private theorem c67 : checkT7 8 9 16 true true false false false false false = false := by decide +kernel
private theorem c68 : checkT7 8 9 16 true true false false false false true = false := by decide +kernel
private theorem c69 : checkT7 8 9 16 true true false false false true false = false := by decide +kernel
private theorem c70 : checkT7 8 9 16 true true false false false true true = false := by decide +kernel
private theorem c71 : checkT7 8 9 16 true true false false true false false = false := by decide +kernel
private theorem c72 : checkT7 8 9 16 true true false false true false true = false := by decide +kernel
private theorem c73 : checkT7 8 9 16 true true false false true true false = false := by decide +kernel
private theorem c74 : checkT7 8 9 16 true true false false true true true = false := by decide +kernel
private theorem c75 : checkT7 8 9 16 true true false true false false false = false := by decide +kernel
private theorem c76 : checkT7 8 9 16 true true false true false false true = false := by decide +kernel
private theorem c77 : checkT7 8 9 16 true true false true false true false = false := by decide +kernel
private theorem c78 : checkT7 8 9 16 true true false true false true true = false := by decide +kernel
private theorem c79 : checkT7 8 9 16 true true false true true false false = false := by decide +kernel
private theorem c80 : checkT7 8 9 16 true true false true true false true = false := by decide +kernel
private theorem c81 : checkT7 8 9 16 true true false true true true false = false := by decide +kernel
private theorem c82 : checkT7 8 9 16 true true false true true true true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  have ht_0 : checkT0 8 8 16 = false := (c0F rfl (c1F rfl (c2F rfl c0 c1) (c2F rfl (c3F rfl c2 (c4F rfl c3 (c5F rfl c4 c5))) (c3F rfl (c4F rfl c6 c7) (c4F rfl c8 (c5F rfl c9 c10))))) (c1F rfl (c2F rfl (c3F rfl c11 (c4F rfl c12 (c5F rfl c13 c14))) (c3F rfl (c4F rfl c15 c16) (c4F rfl c17 (c5F rfl c18 c19)))) (c2F rfl (c3F rfl (c4F rfl c20 (c5F rfl c21 (c6F rfl c22 c23))) (c4F rfl (c5F rfl c24 c25) (c5F rfl (c6F rfl c26 c27) (c6F rfl c28 c29)))) (c3F rfl (c4F rfl c30 (c5F rfl (c6F rfl c31 c32) (c6F rfl c33 c34))) (c4F rfl (c5F rfl c35 c36) (c5F rfl (c6F rfl c37 c38) (c6F rfl c39 c40)))))))
  have ht_1 : checkT0 8 9 16 = false := (c0F rfl (c1F rfl (c2T rfl (c3F rfl c41 (c4F rfl c42 (c5F rfl c43 c44)))) (c2T rfl (c3F rfl (c4F rfl c45 (c5F rfl c46 (c6F rfl c47 c48))) (c4F rfl (c5F rfl c49 (c6F rfl c50 c51)) (c5F rfl (c6F rfl c52 c53) (c6F rfl c54 c55)))))) (c1F rfl (c2T rfl (c3F rfl (c4F rfl c56 (c5F rfl c57 (c6F rfl c58 c59))) (c4F rfl (c5F rfl c60 (c6F rfl c61 c62)) (c5F rfl (c6F rfl c63 c64) (c6F rfl c65 c66))))) (c2T rfl (c3F rfl (c4F rfl (c5F rfl (c6F rfl c67 c68) (c6F rfl c69 c70)) (c5F rfl (c6F rfl c71 c72) (c6F rfl c73 c74))) (c4F rfl (c5F rfl (c6F rfl c75 c76) (c6F rfl c77 c78)) (c5F rfl (c6F rfl c79 c80) (c6F rfl c81 c82)))))))
  simp only [OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3, OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.subT3, List.all_cons, List.all_nil, Bool.and_true, checkTripleNy, ht_0, ht_1]
  rfl
