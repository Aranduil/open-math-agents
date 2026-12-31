import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3. -/
open private checkTripleNy
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.subT3 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

open A0Ny23Decide

private theorem c0 : checkT3 2 4 1 false false false = false := by decide +kernel
private theorem c1 : checkT4 2 4 1 false false true false = false := by decide +kernel
private theorem c2 : checkT5 2 4 1 false false true true false = false := by decide +kernel
private theorem c3 : checkT6 2 4 1 false false true true true false = false := by decide +kernel
private theorem c4 : checkT7 2 4 1 false false true true true true false = false := by decide +kernel
private theorem c5 : checkT7 2 4 1 false false true true true true true = false := by decide +kernel
private theorem c6 : checkT4 2 4 1 false true false false = false := by decide +kernel
private theorem c7 : checkT5 2 4 1 false true false true false = false := by decide +kernel
private theorem c8 : checkT6 2 4 1 false true false true true false = false := by decide +kernel
private theorem c9 : checkT7 2 4 1 false true false true true true false = false := by decide +kernel
private theorem c10 : checkT7 2 4 1 false true false true true true true = false := by decide +kernel
private theorem c11 : checkT5 2 4 1 false true true false false = false := by decide +kernel
private theorem c12 : checkT6 2 4 1 false true true false true false = false := by decide +kernel
private theorem c13 : checkT7 2 4 1 false true true false true true false = false := by decide +kernel
private theorem c14 : checkT7 2 4 1 false true true false true true true = false := by decide +kernel
private theorem c15 : checkT6 2 4 1 false true true true false false = false := by decide +kernel
private theorem c16 : checkT7 2 4 1 false true true true false true false = false := by decide +kernel
private theorem c17 : checkT7 2 4 1 false true true true false true true = false := by decide +kernel
private theorem c18 : checkT7 2 4 1 false true true true true false false = false := by decide +kernel
private theorem c19 : checkT7 2 4 1 false true true true true false true = false := by decide +kernel
private theorem c20 : checkT7 2 4 1 false true true true true true false = false := by decide +kernel
private theorem c21 : checkT7 2 4 1 false true true true true true true = false := by decide +kernel
private theorem c22 : checkT4 2 4 1 true false false false = false := by decide +kernel
private theorem c23 : checkT5 2 4 1 true false false true false = false := by decide +kernel
private theorem c24 : checkT6 2 4 1 true false false true true false = false := by decide +kernel
private theorem c25 : checkT7 2 4 1 true false false true true true false = false := by decide +kernel
private theorem c26 : checkT7 2 4 1 true false false true true true true = false := by decide +kernel
private theorem c27 : checkT5 2 4 1 true false true false false = false := by decide +kernel
private theorem c28 : checkT6 2 4 1 true false true false true false = false := by decide +kernel
private theorem c29 : checkT7 2 4 1 true false true false true true false = false := by decide +kernel
private theorem c30 : checkT7 2 4 1 true false true false true true true = false := by decide +kernel
private theorem c31 : checkT6 2 4 1 true false true true false false = false := by decide +kernel
private theorem c32 : checkT7 2 4 1 true false true true false true false = false := by decide +kernel
private theorem c33 : checkT7 2 4 1 true false true true false true true = false := by decide +kernel
private theorem c34 : checkT7 2 4 1 true false true true true false false = false := by decide +kernel
private theorem c35 : checkT7 2 4 1 true false true true true false true = false := by decide +kernel
private theorem c36 : checkT7 2 4 1 true false true true true true false = false := by decide +kernel
private theorem c37 : checkT7 2 4 1 true false true true true true true = false := by decide +kernel
private theorem c38 : checkT5 2 4 1 true true false false false = false := by decide +kernel
private theorem c39 : checkT6 2 4 1 true true false false true false = false := by decide +kernel
private theorem c40 : checkT7 2 4 1 true true false false true true false = false := by decide +kernel
private theorem c41 : checkT7 2 4 1 true true false false true true true = false := by decide +kernel
private theorem c42 : checkT6 2 4 1 true true false true false false = false := by decide +kernel
private theorem c43 : checkT7 2 4 1 true true false true false true false = false := by decide +kernel
private theorem c44 : checkT7 2 4 1 true true false true false true true = false := by decide +kernel
private theorem c45 : checkT7 2 4 1 true true false true true false false = false := by decide +kernel
private theorem c46 : checkT7 2 4 1 true true false true true false true = false := by decide +kernel
private theorem c47 : checkT7 2 4 1 true true false true true true false = false := by decide +kernel
private theorem c48 : checkT7 2 4 1 true true false true true true true = false := by decide +kernel
private theorem c49 : checkT6 2 4 1 true true true false false false = false := by decide +kernel
private theorem c50 : checkT7 2 4 1 true true true false false true false = false := by decide +kernel
private theorem c51 : checkT7 2 4 1 true true true false false true true = false := by decide +kernel
private theorem c52 : checkT7 2 4 1 true true true false true false false = false := by decide +kernel
private theorem c53 : checkT7 2 4 1 true true true false true false true = false := by decide +kernel
private theorem c54 : checkT7 2 4 1 true true true false true true false = false := by decide +kernel
private theorem c55 : checkT7 2 4 1 true true true false true true true = false := by decide +kernel
private theorem c56 : checkT7 2 4 1 true true true true false false false = false := by decide +kernel
private theorem c57 : checkT7 2 4 1 true true true true false false true = false := by decide +kernel
private theorem c58 : checkT7 2 4 1 true true true true false true false = false := by decide +kernel
private theorem c59 : checkT7 2 4 1 true true true true false true true = false := by decide +kernel
private theorem c60 : checkT7 2 4 1 true true true true true false false = false := by decide +kernel
private theorem c61 : checkT7 2 4 1 true true true true true false true = false := by decide +kernel
private theorem c62 : checkT7 2 4 1 true true true true true true false = false := by decide +kernel
private theorem c63 : checkT7 2 4 1 true true true true true true true = false := by decide +kernel
private theorem c64 : checkT4 2 4 3 false false false false = false := by decide +kernel
private theorem c65 : checkT5 2 4 3 false false false true false = false := by decide +kernel
private theorem c66 : checkT5 2 4 3 false false false true true = false := by decide +kernel
private theorem c67 : checkT5 2 4 3 false false true false false = false := by decide +kernel
private theorem c68 : checkT5 2 4 3 false false true false true = false := by decide +kernel
private theorem c69 : checkT6 2 4 3 false false true true false false = false := by decide +kernel
private theorem c70 : checkT7 2 4 3 false false true true false true false = false := by decide +kernel
private theorem c71 : checkT7 2 4 3 false false true true false true true = false := by decide +kernel
private theorem c72 : checkT7 2 4 3 false false true true true false false = false := by decide +kernel
private theorem c73 : checkT7 2 4 3 false false true true true false true = false := by decide +kernel
private theorem c74 : checkT7 2 4 3 false false true true true true false = false := by decide +kernel
private theorem c75 : checkT7 2 4 3 false false true true true true true = false := by decide +kernel
private theorem c76 : checkT5 2 4 3 false true false false false = false := by decide +kernel
private theorem c77 : checkT5 2 4 3 false true false false true = false := by decide +kernel
private theorem c78 : checkT6 2 4 3 false true false true false false = false := by decide +kernel
private theorem c79 : checkT7 2 4 3 false true false true false true false = false := by decide +kernel
private theorem c80 : checkT7 2 4 3 false true false true false true true = false := by decide +kernel
private theorem c81 : checkT7 2 4 3 false true false true true false false = false := by decide +kernel
private theorem c82 : checkT7 2 4 3 false true false true true false true = false := by decide +kernel
private theorem c83 : checkT7 2 4 3 false true false true true true false = false := by decide +kernel
private theorem c84 : checkT7 2 4 3 false true false true true true true = false := by decide +kernel
private theorem c85 : checkT6 2 4 3 false true true false false false = false := by decide +kernel
private theorem c86 : checkT7 2 4 3 false true true false false true false = false := by decide +kernel
private theorem c87 : checkT7 2 4 3 false true true false false true true = false := by decide +kernel
private theorem c88 : checkT7 2 4 3 false true true false true false false = false := by decide +kernel
private theorem c89 : checkT7 2 4 3 false true true false true false true = false := by decide +kernel
private theorem c90 : checkT7 2 4 3 false true true false true true false = false := by decide +kernel
private theorem c91 : checkT7 2 4 3 false true true false true true true = false := by decide +kernel
private theorem c92 : checkT7 2 4 3 false true true true false false false = false := by decide +kernel
private theorem c93 : checkT7 2 4 3 false true true true false false true = false := by decide +kernel
private theorem c94 : checkT7 2 4 3 false true true true false true false = false := by decide +kernel
private theorem c95 : checkT7 2 4 3 false true true true false true true = false := by decide +kernel
private theorem c96 : checkT7 2 4 3 false true true true true false false = false := by decide +kernel
private theorem c97 : checkT7 2 4 3 false true true true true false true = false := by decide +kernel
private theorem c98 : checkT7 2 4 3 false true true true true true false = false := by decide +kernel
private theorem c99 : checkT7 2 4 3 false true true true true true true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
  have ht_0 : checkT0 2 4 1 = false := (c0F rfl (c1F rfl (c2F rfl c0 (c3F rfl c1 (c4F rfl c2 (c5F rfl c3 (c6F rfl c4 c5))))) (c2F rfl (c3F rfl c6 (c4F rfl c7 (c5F rfl c8 (c6F rfl c9 c10)))) (c3F rfl (c4F rfl c11 (c5F rfl c12 (c6F rfl c13 c14))) (c4F rfl (c5F rfl c15 (c6F rfl c16 c17)) (c5F rfl (c6F rfl c18 c19) (c6F rfl c20 c21)))))) (c1F rfl (c2F rfl (c3F rfl c22 (c4F rfl c23 (c5F rfl c24 (c6F rfl c25 c26)))) (c3F rfl (c4F rfl c27 (c5F rfl c28 (c6F rfl c29 c30))) (c4F rfl (c5F rfl c31 (c6F rfl c32 c33)) (c5F rfl (c6F rfl c34 c35) (c6F rfl c36 c37))))) (c2F rfl (c3F rfl (c4F rfl c38 (c5F rfl c39 (c6F rfl c40 c41))) (c4F rfl (c5F rfl c42 (c6F rfl c43 c44)) (c5F rfl (c6F rfl c45 c46) (c6F rfl c47 c48)))) (c3F rfl (c4F rfl (c5F rfl c49 (c6F rfl c50 c51)) (c5F rfl (c6F rfl c52 c53) (c6F rfl c54 c55))) (c4F rfl (c5F rfl (c6F rfl c56 c57) (c6F rfl c58 c59)) (c5F rfl (c6F rfl c60 c61) (c6F rfl c62 c63)))))))
  have ht_1 : checkT0 2 4 3 = false := (c0T rfl (c1F rfl (c2F rfl (c3F rfl c64 (c4F rfl c65 c66)) (c3F rfl (c4F rfl c67 c68) (c4F rfl (c5F rfl c69 (c6F rfl c70 c71)) (c5F rfl (c6F rfl c72 c73) (c6F rfl c74 c75))))) (c2F rfl (c3F rfl (c4F rfl c76 c77) (c4F rfl (c5F rfl c78 (c6F rfl c79 c80)) (c5F rfl (c6F rfl c81 c82) (c6F rfl c83 c84)))) (c3F rfl (c4F rfl (c5F rfl c85 (c6F rfl c86 c87)) (c5F rfl (c6F rfl c88 c89) (c6F rfl c90 c91))) (c4F rfl (c5F rfl (c6F rfl c92 c93) (c6F rfl c94 c95)) (c5F rfl (c6F rfl c96 c97) (c6F rfl c98 c99)))))))
  simp only [OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3, OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.subT3, List.all_cons, List.all_nil, Bool.and_true, checkTripleNy, ht_0, ht_1]
  rfl
