import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2. -/
open private checkTripleNy
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.subT2 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

open A0Ny23Decide

private theorem c0 : checkT5 2 1 9 false false false false false = false := by decide +kernel
private theorem c1 : checkT5 2 1 9 false false false false true = false := by decide +kernel
private theorem c2 : checkT5 2 1 9 false false false true false = false := by decide +kernel
private theorem c3 : checkT6 2 1 9 false false false true true false = false := by decide +kernel
private theorem c4 : checkT6 2 1 9 false false false true true true = false := by decide +kernel
private theorem c5 : checkT5 2 1 9 false true false false false = false := by decide +kernel
private theorem c6 : checkT6 2 1 9 false true false false true false = false := by decide +kernel
private theorem c7 : checkT6 2 1 9 false true false false true true = false := by decide +kernel
private theorem c8 : checkT6 2 1 9 false true false true false false = false := by decide +kernel
private theorem c9 : checkT6 2 1 9 false true false true false true = false := by decide +kernel
private theorem c10 : checkT6 2 1 9 false true false true true false = false := by decide +kernel
private theorem c11 : checkT7 2 1 9 false true false true true true false = false := by decide +kernel
private theorem c12 : checkT7 2 1 9 false true false true true true true = false := by decide +kernel
private theorem c13 : checkT5 2 1 9 true false false false false = false := by decide +kernel
private theorem c14 : checkT6 2 1 9 true false false false true false = false := by decide +kernel
private theorem c15 : checkT6 2 1 9 true false false false true true = false := by decide +kernel
private theorem c16 : checkT6 2 1 9 true false false true false false = false := by decide +kernel
private theorem c17 : checkT6 2 1 9 true false false true false true = false := by decide +kernel
private theorem c18 : checkT6 2 1 9 true false false true true false = false := by decide +kernel
private theorem c19 : checkT7 2 1 9 true false false true true true false = false := by decide +kernel
private theorem c20 : checkT7 2 1 9 true false false true true true true = false := by decide +kernel
private theorem c21 : checkT5 2 1 9 true true false false false = false := by decide +kernel
private theorem c22 : checkT6 2 1 9 true true false false true false = false := by decide +kernel
private theorem c23 : checkT7 2 1 9 true true false false true true false = false := by decide +kernel
private theorem c24 : checkT7 2 1 9 true true false false true true true = false := by decide +kernel
private theorem c25 : checkT6 2 1 9 true true false true false false = false := by decide +kernel
private theorem c26 : checkT7 2 1 9 true true false true false true false = false := by decide +kernel
private theorem c27 : checkT7 2 1 9 true true false true false true true = false := by decide +kernel
private theorem c28 : checkT7 2 1 9 true true false true true false false = false := by decide +kernel
private theorem c29 : checkT7 2 1 9 true true false true true false true = false := by decide +kernel
private theorem c30 : checkT7 2 1 9 true true false true true true false = false := by decide +kernel
private theorem c31 : checkT7 2 1 9 true true false true true true true = false := by decide +kernel
private theorem c32 : checkT4 2 1 11 false false false false = false := by decide +kernel
private theorem c33 : checkT4 2 1 11 false false false true = false := by decide +kernel
private theorem c34 : checkT4 2 1 11 false true false false = false := by decide +kernel
private theorem c35 : checkT5 2 1 11 false true false true false = false := by decide +kernel
private theorem c36 : checkT5 2 1 11 false true false true true = false := by decide +kernel
private theorem c37 : checkT3 2 4 8 false false false = false := by decide +kernel
private theorem c38 : checkT4 2 4 8 false false true false = false := by decide +kernel
private theorem c39 : checkT5 2 4 8 false false true true false = false := by decide +kernel
private theorem c40 : checkT6 2 4 8 false false true true true false = false := by decide +kernel
private theorem c41 : checkT6 2 4 8 false false true true true true = false := by decide +kernel
private theorem c42 : checkT4 2 4 8 false true false false = false := by decide +kernel
private theorem c43 : checkT5 2 4 8 false true false true false = false := by decide +kernel
private theorem c44 : checkT6 2 4 8 false true false true true false = false := by decide +kernel
private theorem c45 : checkT7 2 4 8 false true false true true true false = false := by decide +kernel
private theorem c46 : checkT7 2 4 8 false true false true true true true = false := by decide +kernel
private theorem c47 : checkT5 2 4 8 false true true false false = false := by decide +kernel
private theorem c48 : checkT6 2 4 8 false true true false true false = false := by decide +kernel
private theorem c49 : checkT6 2 4 8 false true true false true true = false := by decide +kernel
private theorem c50 : checkT5 2 4 8 false true true true false = false := by decide +kernel
private theorem c51 : checkT6 2 4 8 false true true true true false = false := by decide +kernel
private theorem c52 : checkT7 2 4 8 false true true true true true false = false := by decide +kernel
private theorem c53 : checkT7 2 4 8 false true true true true true true = false := by decide +kernel
private theorem c54 : checkT4 2 4 8 true false false false = false := by decide +kernel
private theorem c55 : checkT5 2 4 8 true false false true false = false := by decide +kernel
private theorem c56 : checkT6 2 4 8 true false false true true false = false := by decide +kernel
private theorem c57 : checkT7 2 4 8 true false false true true true false = false := by decide +kernel
private theorem c58 : checkT7 2 4 8 true false false true true true true = false := by decide +kernel
private theorem c59 : checkT5 2 4 8 true false true false false = false := by decide +kernel
private theorem c60 : checkT6 2 4 8 true false true false true false = false := by decide +kernel
private theorem c61 : checkT6 2 4 8 true false true false true true = false := by decide +kernel
private theorem c62 : checkT5 2 4 8 true false true true false = false := by decide +kernel
private theorem c63 : checkT7 2 4 8 true false true true true false false = false := by decide +kernel
private theorem c64 : checkT7 2 4 8 true false true true true false true = false := by decide +kernel
private theorem c65 : checkT7 2 4 8 true false true true true true false = false := by decide +kernel
private theorem c66 : checkT7 2 4 8 true false true true true true true = false := by decide +kernel
private theorem c67 : checkT5 2 4 8 true true false false false = false := by decide +kernel
private theorem c68 : checkT6 2 4 8 true true false false true false = false := by decide +kernel
private theorem c69 : checkT7 2 4 8 true true false false true true false = false := by decide +kernel
private theorem c70 : checkT7 2 4 8 true true false false true true true = false := by decide +kernel
private theorem c71 : checkT6 2 4 8 true true false true false false = false := by decide +kernel
private theorem c72 : checkT7 2 4 8 true true false true false true false = false := by decide +kernel
private theorem c73 : checkT7 2 4 8 true true false true false true true = false := by decide +kernel
private theorem c74 : checkT7 2 4 8 true true false true true false false = false := by decide +kernel
private theorem c75 : checkT7 2 4 8 true true false true true false true = false := by decide +kernel
private theorem c76 : checkT7 2 4 8 true true false true true true false = false := by decide +kernel
private theorem c77 : checkT7 2 4 8 true true false true true true true = false := by decide +kernel
private theorem c78 : checkT6 2 4 8 true true true false false false = false := by decide +kernel
private theorem c79 : checkT6 2 4 8 true true true false false true = false := by decide +kernel
private theorem c80 : checkT7 2 4 8 true true true false true false false = false := by decide +kernel
private theorem c81 : checkT7 2 4 8 true true true false true false true = false := by decide +kernel
private theorem c82 : checkT7 2 4 8 true true true false true true false = false := by decide +kernel
private theorem c83 : checkT7 2 4 8 true true true false true true true = false := by decide +kernel
private theorem c84 : checkT6 2 4 8 true true true true false false = false := by decide +kernel
private theorem c85 : checkT7 2 4 8 true true true true false true false = false := by decide +kernel
private theorem c86 : checkT7 2 4 8 true true true true false true true = false := by decide +kernel
private theorem c87 : checkT7 2 4 8 true true true true true false false = false := by decide +kernel
private theorem c88 : checkT7 2 4 8 true true true true true false true = false := by decide +kernel
private theorem c89 : checkT7 2 4 8 true true true true true true false = false := by decide +kernel
private theorem c90 : checkT7 2 4 8 true true true true true true true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  have ht_0 : checkT0 2 1 9 = false := (c0F rfl (c1F rfl (c2T rfl (c3F rfl (c4F rfl c0 c1) (c4F rfl c2 (c5F rfl c3 c4)))) (c2T rfl (c3F rfl (c4F rfl c5 (c5F rfl c6 c7)) (c4F rfl (c5F rfl c8 c9) (c5F rfl c10 (c6F rfl c11 c12)))))) (c1F rfl (c2T rfl (c3F rfl (c4F rfl c13 (c5F rfl c14 c15)) (c4F rfl (c5F rfl c16 c17) (c5F rfl c18 (c6F rfl c19 c20))))) (c2T rfl (c3F rfl (c4F rfl c21 (c5F rfl c22 (c6F rfl c23 c24))) (c4F rfl (c5F rfl c25 (c6F rfl c26 c27)) (c5F rfl (c6F rfl c28 c29) (c6F rfl c30 c31)))))))
  have ht_1 : checkT0 2 1 11 = false := (c0T rfl (c1F rfl (c2T rfl (c3F rfl c32 c33)) (c2T rfl (c3F rfl c34 (c4F rfl c35 c36)))))
  have ht_2 : checkT0 2 4 8 = false := (c0F rfl (c1F rfl (c2F rfl c37 (c3F rfl c38 (c4F rfl c39 (c5F rfl c40 c41)))) (c2F rfl (c3F rfl c42 (c4F rfl c43 (c5F rfl c44 (c6F rfl c45 c46)))) (c3F rfl (c4F rfl c47 (c5F rfl c48 c49)) (c4F rfl c50 (c5F rfl c51 (c6F rfl c52 c53)))))) (c1F rfl (c2F rfl (c3F rfl c54 (c4F rfl c55 (c5F rfl c56 (c6F rfl c57 c58)))) (c3F rfl (c4F rfl c59 (c5F rfl c60 c61)) (c4F rfl c62 (c5F rfl (c6F rfl c63 c64) (c6F rfl c65 c66))))) (c2F rfl (c3F rfl (c4F rfl c67 (c5F rfl c68 (c6F rfl c69 c70))) (c4F rfl (c5F rfl c71 (c6F rfl c72 c73)) (c5F rfl (c6F rfl c74 c75) (c6F rfl c76 c77)))) (c3F rfl (c4F rfl (c5F rfl c78 c79) (c5F rfl (c6F rfl c80 c81) (c6F rfl c82 c83))) (c4F rfl (c5F rfl c84 (c6F rfl c85 c86)) (c5F rfl (c6F rfl c87 c88) (c6F rfl c89 c90)))))))
  simp only [OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2, OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.subT2, List.all_cons, List.all_nil, Bool.and_true, checkTripleNy, ht_0, ht_1, ht_2]
  rfl
