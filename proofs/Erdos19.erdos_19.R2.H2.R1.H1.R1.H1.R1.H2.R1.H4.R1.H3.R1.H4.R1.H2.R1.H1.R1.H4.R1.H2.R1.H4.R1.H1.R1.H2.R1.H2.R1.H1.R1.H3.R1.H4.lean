import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4. -/
open private checkTripleNy
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.subT4 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1

open A0Ny23Decide

private theorem c0 : checkT4 2 8 3 false false false false = false := by decide +kernel
private theorem c1 : checkT5 2 8 3 false false false true false = false := by decide +kernel
private theorem c2 : checkT5 2 8 3 false false false true true = false := by decide +kernel
private theorem c3 : checkT4 2 8 3 false false true false = false := by decide +kernel
private theorem c4 : checkT6 2 8 3 false false true true false false = false := by decide +kernel
private theorem c5 : checkT6 2 8 3 false false true true false true = false := by decide +kernel
private theorem c6 : checkT6 2 8 3 false false true true true false = false := by decide +kernel
private theorem c7 : checkT7 2 8 3 false false true true true true false = false := by decide +kernel
private theorem c8 : checkT7 2 8 3 false false true true true true true = false := by decide +kernel
private theorem c9 : checkT5 2 8 3 false true false false false = false := by decide +kernel
private theorem c10 : checkT5 2 8 3 false true false false true = false := by decide +kernel
private theorem c11 : checkT6 2 8 3 false true false true false false = false := by decide +kernel
private theorem c12 : checkT6 2 8 3 false true false true false true = false := by decide +kernel
private theorem c13 : checkT7 2 8 3 false true false true true false false = false := by decide +kernel
private theorem c14 : checkT7 2 8 3 false true false true true false true = false := by decide +kernel
private theorem c15 : checkT7 2 8 3 false true false true true true false = false := by decide +kernel
private theorem c16 : checkT7 2 8 3 false true false true true true true = false := by decide +kernel
private theorem c17 : checkT6 2 8 3 false true true false false false = false := by decide +kernel
private theorem c18 : checkT6 2 8 3 false true true false false true = false := by decide +kernel
private theorem c19 : checkT6 2 8 3 false true true false true false = false := by decide +kernel
private theorem c20 : checkT7 2 8 3 false true true false true true false = false := by decide +kernel
private theorem c21 : checkT7 2 8 3 false true true false true true true = false := by decide +kernel
private theorem c22 : checkT7 2 8 3 false true true true false false false = false := by decide +kernel
private theorem c23 : checkT7 2 8 3 false true true true false false true = false := by decide +kernel
private theorem c24 : checkT7 2 8 3 false true true true false true false = false := by decide +kernel
private theorem c25 : checkT7 2 8 3 false true true true false true true = false := by decide +kernel
private theorem c26 : checkT7 2 8 3 false true true true true false false = false := by decide +kernel
private theorem c27 : checkT7 2 8 3 false true true true true false true = false := by decide +kernel
private theorem c28 : checkT7 2 8 3 false true true true true true false = false := by decide +kernel
private theorem c29 : checkT7 2 8 3 false true true true true true true = false := by decide +kernel
private theorem c30 : checkT3 2 8 8 false false false = false := by decide +kernel
private theorem c31 : checkT4 2 8 8 false false true false = false := by decide +kernel
private theorem c32 : checkT4 2 8 8 false false true true = false := by decide +kernel
private theorem c33 : checkT4 2 8 8 false true false false = false := by decide +kernel
private theorem c34 : checkT5 2 8 8 false true false true false = false := by decide +kernel
private theorem c35 : checkT6 2 8 8 false true false true true false = false := by decide +kernel
private theorem c36 : checkT7 2 8 8 false true false true true true false = false := by decide +kernel
private theorem c37 : checkT7 2 8 8 false true false true true true true = false := by decide +kernel
private theorem c38 : checkT5 2 8 8 false true true false false = false := by decide +kernel
private theorem c39 : checkT5 2 8 8 false true true false true = false := by decide +kernel
private theorem c40 : checkT5 2 8 8 false true true true false = false := by decide +kernel
private theorem c41 : checkT6 2 8 8 false true true true true false = false := by decide +kernel
private theorem c42 : checkT7 2 8 8 false true true true true true false = false := by decide +kernel
private theorem c43 : checkT7 2 8 8 false true true true true true true = false := by decide +kernel
private theorem c44 : checkT4 2 8 8 true false false false = false := by decide +kernel
private theorem c45 : checkT5 2 8 8 true false false true false = false := by decide +kernel
private theorem c46 : checkT6 2 8 8 true false false true true false = false := by decide +kernel
private theorem c47 : checkT7 2 8 8 true false false true true true false = false := by decide +kernel
private theorem c48 : checkT7 2 8 8 true false false true true true true = false := by decide +kernel
private theorem c49 : checkT5 2 8 8 true false true false false = false := by decide +kernel
private theorem c50 : checkT5 2 8 8 true false true false true = false := by decide +kernel
private theorem c51 : checkT5 2 8 8 true false true true false = false := by decide +kernel
private theorem c52 : checkT7 2 8 8 true false true true true false false = false := by decide +kernel
private theorem c53 : checkT7 2 8 8 true false true true true false true = false := by decide +kernel
private theorem c54 : checkT6 2 8 8 true false true true true true = false := by decide +kernel
private theorem c55 : checkT5 2 8 8 true true false false false = false := by decide +kernel
private theorem c56 : checkT6 2 8 8 true true false false true false = false := by decide +kernel
private theorem c57 : checkT7 2 8 8 true true false false true true false = false := by decide +kernel
private theorem c58 : checkT7 2 8 8 true true false false true true true = false := by decide +kernel
private theorem c59 : checkT6 2 8 8 true true false true false false = false := by decide +kernel
private theorem c60 : checkT7 2 8 8 true true false true false true false = false := by decide +kernel
private theorem c61 : checkT7 2 8 8 true true false true false true true = false := by decide +kernel
private theorem c62 : checkT7 2 8 8 true true false true true false false = false := by decide +kernel
private theorem c63 : checkT7 2 8 8 true true false true true false true = false := by decide +kernel
private theorem c64 : checkT7 2 8 8 true true false true true true false = false := by decide +kernel
private theorem c65 : checkT7 2 8 8 true true false true true true true = false := by decide +kernel
private theorem c66 : checkT5 2 8 8 true true true false false = false := by decide +kernel
private theorem c67 : checkT7 2 8 8 true true true false true false false = false := by decide +kernel
private theorem c68 : checkT7 2 8 8 true true true false true false true = false := by decide +kernel
private theorem c69 : checkT7 2 8 8 true true true false true true false = false := by decide +kernel
private theorem c70 : checkT7 2 8 8 true true true false true true true = false := by decide +kernel
private theorem c71 : checkT6 2 8 8 true true true true false false = false := by decide +kernel
private theorem c72 : checkT6 2 8 8 true true true true false true = false := by decide +kernel
private theorem c73 : checkT7 2 8 8 true true true true true false false = false := by decide +kernel
private theorem c74 : checkT7 2 8 8 true true true true true false true = false := by decide +kernel
private theorem c75 : checkT7 2 8 8 true true true true true true false = false := by decide +kernel
private theorem c76 : checkT7 2 8 8 true true true true true true true = false := by decide +kernel
private theorem c77 : checkT4 2 12 3 false false false false = false := by decide +kernel
private theorem c78 : checkT5 2 12 3 false false false true false = false := by decide +kernel
private theorem c79 : checkT5 2 12 3 false false false true true = false := by decide +kernel
private theorem c80 : checkT4 2 12 3 false false true false = false := by decide +kernel
private theorem c81 : checkT5 2 12 3 false false true true false = false := by decide +kernel
private theorem c82 : checkT6 2 12 3 false false true true true false = false := by decide +kernel
private theorem c83 : checkT6 2 12 3 false false true true true true = false := by decide +kernel
private theorem c84 : checkT5 2 12 3 false true false false false = false := by decide +kernel
private theorem c85 : checkT5 2 12 3 false true false false true = false := by decide +kernel
private theorem c86 : checkT6 2 12 3 false true false true false false = false := by decide +kernel
private theorem c87 : checkT7 2 12 3 false true false true false true false = false := by decide +kernel
private theorem c88 : checkT7 2 12 3 false true false true false true true = false := by decide +kernel
private theorem c89 : checkT6 2 12 3 false true false true true false = false := by decide +kernel
private theorem c90 : checkT7 2 12 3 false true false true true true false = false := by decide +kernel
private theorem c91 : checkT7 2 12 3 false true false true true true true = false := by decide +kernel
private theorem c92 : checkT6 2 12 3 false true true false false false = false := by decide +kernel
private theorem c93 : checkT6 2 12 3 false true true false false true = false := by decide +kernel
private theorem c94 : checkT6 2 12 3 false true true false true false = false := by decide +kernel
private theorem c95 : checkT7 2 12 3 false true true false true true false = false := by decide +kernel
private theorem c96 : checkT7 2 12 3 false true true false true true true = false := by decide +kernel
private theorem c97 : checkT6 2 12 3 false true true true false false = false := by decide +kernel
private theorem c98 : checkT7 2 12 3 false true true true false true false = false := by decide +kernel
private theorem c99 : checkT7 2 12 3 false true true true false true true = false := by decide +kernel
private theorem c100 : checkT7 2 12 3 false true true true true false false = false := by decide +kernel
private theorem c101 : checkT7 2 12 3 false true true true true false true = false := by decide +kernel
private theorem c102 : checkT7 2 12 3 false true true true true true false = false := by decide +kernel
private theorem c103 : checkT7 2 12 3 false true true true true true true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H4 := by
  have ht_0 : checkT0 2 8 3 = false := (c0T rfl (c1F rfl (c2F rfl (c3F rfl c0 (c4F rfl c1 c2)) (c3F rfl c3 (c4F rfl (c5F rfl c4 c5) (c5F rfl c6 (c6F rfl c7 c8))))) (c2F rfl (c3F rfl (c4F rfl c9 c10) (c4F rfl (c5F rfl c11 c12) (c5F rfl (c6F rfl c13 c14) (c6F rfl c15 c16)))) (c3F rfl (c4F rfl (c5F rfl c17 c18) (c5F rfl c19 (c6F rfl c20 c21))) (c4F rfl (c5F rfl (c6F rfl c22 c23) (c6F rfl c24 c25)) (c5F rfl (c6F rfl c26 c27) (c6F rfl c28 c29)))))))
  have ht_1 : checkT0 2 8 8 = false := (c0F rfl (c1F rfl (c2F rfl c30 (c3F rfl c31 c32)) (c2F rfl (c3F rfl c33 (c4F rfl c34 (c5F rfl c35 (c6F rfl c36 c37)))) (c3F rfl (c4F rfl c38 c39) (c4F rfl c40 (c5F rfl c41 (c6F rfl c42 c43)))))) (c1F rfl (c2F rfl (c3F rfl c44 (c4F rfl c45 (c5F rfl c46 (c6F rfl c47 c48)))) (c3F rfl (c4F rfl c49 c50) (c4F rfl c51 (c5F rfl (c6F rfl c52 c53) c54)))) (c2F rfl (c3F rfl (c4F rfl c55 (c5F rfl c56 (c6F rfl c57 c58))) (c4F rfl (c5F rfl c59 (c6F rfl c60 c61)) (c5F rfl (c6F rfl c62 c63) (c6F rfl c64 c65)))) (c3F rfl (c4F rfl c66 (c5F rfl (c6F rfl c67 c68) (c6F rfl c69 c70))) (c4F rfl (c5F rfl c71 c72) (c5F rfl (c6F rfl c73 c74) (c6F rfl c75 c76)))))))
  have ht_2 : checkT0 2 12 3 = false := (c0T rfl (c1F rfl (c2F rfl (c3F rfl c77 (c4F rfl c78 c79)) (c3F rfl c80 (c4F rfl c81 (c5F rfl c82 c83)))) (c2F rfl (c3F rfl (c4F rfl c84 c85) (c4F rfl (c5F rfl c86 (c6F rfl c87 c88)) (c5F rfl c89 (c6F rfl c90 c91)))) (c3F rfl (c4F rfl (c5F rfl c92 c93) (c5F rfl c94 (c6F rfl c95 c96))) (c4F rfl (c5F rfl c97 (c6F rfl c98 c99)) (c5F rfl (c6F rfl c100 c101) (c6F rfl c102 c103)))))))
  simp only [OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H4, OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.subT4, List.all_cons, List.all_nil, Bool.and_true, checkTripleNy, ht_0, ht_1, ht_2]
  rfl
