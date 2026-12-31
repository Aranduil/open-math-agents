import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H4. -/
open private checkTripleNy
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.subT4 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

open A0Ny23Decide

private theorem c0 : checkT4 2 5 2 false false false false = false := by decide +kernel
private theorem c1 : checkT5 2 5 2 false false false true false = false := by decide +kernel
private theorem c2 : checkT5 2 5 2 false false false true true = false := by decide +kernel
private theorem c3 : checkT5 2 5 2 false false true false false = false := by decide +kernel
private theorem c4 : checkT5 2 5 2 false false true false true = false := by decide +kernel
private theorem c5 : checkT6 2 5 2 false false true true false false = false := by decide +kernel
private theorem c6 : checkT7 2 5 2 false false true true false true false = false := by decide +kernel
private theorem c7 : checkT7 2 5 2 false false true true false true true = false := by decide +kernel
private theorem c8 : checkT7 2 5 2 false false true true true false false = false := by decide +kernel
private theorem c9 : checkT7 2 5 2 false false true true true false true = false := by decide +kernel
private theorem c10 : checkT7 2 5 2 false false true true true true false = false := by decide +kernel
private theorem c11 : checkT7 2 5 2 false false true true true true true = false := by decide +kernel
private theorem c12 : checkT4 2 5 2 true false false false = false := by decide +kernel
private theorem c13 : checkT6 2 5 2 true false false true false false = false := by decide +kernel
private theorem c14 : checkT6 2 5 2 true false false true false true = false := by decide +kernel
private theorem c15 : checkT6 2 5 2 true false false true true false = false := by decide +kernel
private theorem c16 : checkT7 2 5 2 true false false true true true false = false := by decide +kernel
private theorem c17 : checkT7 2 5 2 true false false true true true true = false := by decide +kernel
private theorem c18 : checkT6 2 5 2 true false true false false false = false := by decide +kernel
private theorem c19 : checkT6 2 5 2 true false true false false true = false := by decide +kernel
private theorem c20 : checkT6 2 5 2 true false true false true false = false := by decide +kernel
private theorem c21 : checkT7 2 5 2 true false true false true true false = false := by decide +kernel
private theorem c22 : checkT7 2 5 2 true false true false true true true = false := by decide +kernel
private theorem c23 : checkT6 2 5 2 true false true true false false = false := by decide +kernel
private theorem c24 : checkT7 2 5 2 true false true true false true false = false := by decide +kernel
private theorem c25 : checkT7 2 5 2 true false true true false true true = false := by decide +kernel
private theorem c26 : checkT7 2 5 2 true false true true true false false = false := by decide +kernel
private theorem c27 : checkT7 2 5 2 true false true true true false true = false := by decide +kernel
private theorem c28 : checkT7 2 5 2 true false true true true true false = false := by decide +kernel
private theorem c29 : checkT7 2 5 2 true false true true true true true = false := by decide +kernel
private theorem c30 : checkT4 2 8 11 false false false false = false := by decide +kernel
private theorem c31 : checkT5 2 8 11 false false false true false = false := by decide +kernel
private theorem c32 : checkT5 2 8 11 false false false true true = false := by decide +kernel
private theorem c33 : checkT5 2 8 11 false true false false false = false := by decide +kernel
private theorem c34 : checkT5 2 8 11 false true false false true = false := by decide +kernel
private theorem c35 : checkT7 2 8 11 false true false true false false false = false := by decide +kernel
private theorem c36 : checkT7 2 8 11 false true false true false false true = false := by decide +kernel
private theorem c37 : checkT7 2 8 11 false true false true true false false = false := by decide +kernel
private theorem c38 : checkT7 2 8 11 false true false true true false true = false := by decide +kernel
private theorem c39 : checkT3 2 8 16 false false false = false := by decide +kernel
private theorem c40 : checkT4 2 8 16 false false true false = false := by decide +kernel
private theorem c41 : checkT4 2 8 16 false false true true = false := by decide +kernel
private theorem c42 : checkT4 2 8 16 false true false false = false := by decide +kernel
private theorem c43 : checkT5 2 8 16 false true false true false = false := by decide +kernel
private theorem c44 : checkT6 2 8 16 false true false true true false = false := by decide +kernel
private theorem c45 : checkT6 2 8 16 false true false true true true = false := by decide +kernel
private theorem c46 : checkT5 2 8 16 false true true false false = false := by decide +kernel
private theorem c47 : checkT6 2 8 16 false true true false true false = false := by decide +kernel
private theorem c48 : checkT6 2 8 16 false true true false true true = false := by decide +kernel
private theorem c49 : checkT5 2 8 16 false true true true false = false := by decide +kernel
private theorem c50 : checkT6 2 8 16 false true true true true false = false := by decide +kernel
private theorem c51 : checkT7 2 8 16 false true true true true true false = false := by decide +kernel
private theorem c52 : checkT7 2 8 16 false true true true true true true = false := by decide +kernel
private theorem c53 : checkT4 2 8 16 true false false false = false := by decide +kernel
private theorem c54 : checkT5 2 8 16 true false false true false = false := by decide +kernel
private theorem c55 : checkT6 2 8 16 true false false true true false = false := by decide +kernel
private theorem c56 : checkT6 2 8 16 true false false true true true = false := by decide +kernel
private theorem c57 : checkT5 2 8 16 true false true false false = false := by decide +kernel
private theorem c58 : checkT6 2 8 16 true false true false true false = false := by decide +kernel
private theorem c59 : checkT6 2 8 16 true false true false true true = false := by decide +kernel
private theorem c60 : checkT5 2 8 16 true false true true false = false := by decide +kernel
private theorem c61 : checkT6 2 8 16 true false true true true false = false := by decide +kernel
private theorem c62 : checkT7 2 8 16 true false true true true true false = false := by decide +kernel
private theorem c63 : checkT7 2 8 16 true false true true true true true = false := by decide +kernel
private theorem c64 : checkT5 2 8 16 true true false false false = false := by decide +kernel
private theorem c65 : checkT6 2 8 16 true true false false true false = false := by decide +kernel
private theorem c66 : checkT7 2 8 16 true true false false true true false = false := by decide +kernel
private theorem c67 : checkT7 2 8 16 true true false false true true true = false := by decide +kernel
private theorem c68 : checkT6 2 8 16 true true false true false false = false := by decide +kernel
private theorem c69 : checkT6 2 8 16 true true false true false true = false := by decide +kernel
private theorem c70 : checkT7 2 8 16 true true false true true false false = false := by decide +kernel
private theorem c71 : checkT7 2 8 16 true true false true true false true = false := by decide +kernel
private theorem c72 : checkT7 2 8 16 true true false true true true false = false := by decide +kernel
private theorem c73 : checkT7 2 8 16 true true false true true true true = false := by decide +kernel
private theorem c74 : checkT6 2 8 16 true true true false false false = false := by decide +kernel
private theorem c75 : checkT6 2 8 16 true true true false false true = false := by decide +kernel
private theorem c76 : checkT7 2 8 16 true true true false true false false = false := by decide +kernel
private theorem c77 : checkT7 2 8 16 true true true false true false true = false := by decide +kernel
private theorem c78 : checkT7 2 8 16 true true true false true true false = false := by decide +kernel
private theorem c79 : checkT7 2 8 16 true true true false true true true = false := by decide +kernel
private theorem c80 : checkT6 2 8 16 true true true true false false = false := by decide +kernel
private theorem c81 : checkT7 2 8 16 true true true true false true false = false := by decide +kernel
private theorem c82 : checkT7 2 8 16 true true true true false true true = false := by decide +kernel
private theorem c83 : checkT7 2 8 16 true true true true true false false = false := by decide +kernel
private theorem c84 : checkT7 2 8 16 true true true true true false true = false := by decide +kernel
private theorem c85 : checkT7 2 8 16 true true true true true true false = false := by decide +kernel
private theorem c86 : checkT7 2 8 16 true true true true true true true = false := by decide +kernel
private theorem c87 : checkT3 2 8 18 false false false = false := by decide +kernel
private theorem c88 : checkT4 2 8 18 false false true false = false := by decide +kernel
private theorem c89 : checkT4 2 8 18 false false true true = false := by decide +kernel
private theorem c90 : checkT4 2 8 18 false true false false = false := by decide +kernel
private theorem c91 : checkT5 2 8 18 false true false true false = false := by decide +kernel
private theorem c92 : checkT5 2 8 18 false true false true true = false := by decide +kernel
private theorem c93 : checkT5 2 8 18 false true true false false = false := by decide +kernel
private theorem c94 : checkT5 2 8 18 false true true false true = false := by decide +kernel
private theorem c95 : checkT5 2 8 18 false true true true false = false := by decide +kernel
private theorem c96 : checkT5 2 8 18 false true true true true = false := by decide +kernel
private theorem c97 : checkT4 2 8 18 true false false false = false := by decide +kernel
private theorem c98 : checkT4 2 8 18 true false false true = false := by decide +kernel
private theorem c99 : checkT4 2 8 18 true false true false = false := by decide +kernel
private theorem c100 : checkT5 2 8 18 true false true true false = false := by decide +kernel
private theorem c101 : checkT5 2 8 18 true false true true true = false := by decide +kernel
private theorem c102 : checkT5 2 8 18 true true false false false = false := by decide +kernel
private theorem c103 : checkT5 2 8 18 true true false false true = false := by decide +kernel
private theorem c104 : checkT5 2 8 18 true true false true false = false := by decide +kernel
private theorem c105 : checkT6 2 8 18 true true false true true false = false := by decide +kernel
private theorem c106 : checkT6 2 8 18 true true false true true true = false := by decide +kernel
private theorem c107 : checkT5 2 8 18 true true true false false = false := by decide +kernel
private theorem c108 : checkT5 2 8 18 true true true false true = false := by decide +kernel
private theorem c109 : checkT5 2 8 18 true true true true false = false := by decide +kernel
private theorem c110 : checkT6 2 8 18 true true true true true false = false := by decide +kernel
private theorem c111 : checkT6 2 8 18 true true true true true true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
  have ht_0 : checkT0 2 5 2 = false := (c0F rfl (c1T rfl (c2F rfl (c3F rfl c0 (c4F rfl c1 c2)) (c3F rfl (c4F rfl c3 c4) (c4F rfl (c5F rfl c5 (c6F rfl c6 c7)) (c5F rfl (c6F rfl c8 c9) (c6F rfl c10 c11)))))) (c1T rfl (c2F rfl (c3F rfl c12 (c4F rfl (c5F rfl c13 c14) (c5F rfl c15 (c6F rfl c16 c17)))) (c3F rfl (c4F rfl (c5F rfl c18 c19) (c5F rfl c20 (c6F rfl c21 c22))) (c4F rfl (c5F rfl c23 (c6F rfl c24 c25)) (c5F rfl (c6F rfl c26 c27) (c6F rfl c28 c29)))))))
  have ht_1 : checkT0 2 8 11 = false := (c0T rfl (c1F rfl (c2T rfl (c3F rfl c30 (c4F rfl c31 c32))) (c2T rfl (c3F rfl (c4F rfl c33 c34) (c4F rfl (c5T rfl (c6F rfl c35 c36)) (c5T rfl (c6F rfl c37 c38)))))))
  have ht_2 : checkT0 2 8 16 = false := (c0F rfl (c1F rfl (c2F rfl c39 (c3F rfl c40 c41)) (c2F rfl (c3F rfl c42 (c4F rfl c43 (c5F rfl c44 c45))) (c3F rfl (c4F rfl c46 (c5F rfl c47 c48)) (c4F rfl c49 (c5F rfl c50 (c6F rfl c51 c52)))))) (c1F rfl (c2F rfl (c3F rfl c53 (c4F rfl c54 (c5F rfl c55 c56))) (c3F rfl (c4F rfl c57 (c5F rfl c58 c59)) (c4F rfl c60 (c5F rfl c61 (c6F rfl c62 c63))))) (c2F rfl (c3F rfl (c4F rfl c64 (c5F rfl c65 (c6F rfl c66 c67))) (c4F rfl (c5F rfl c68 c69) (c5F rfl (c6F rfl c70 c71) (c6F rfl c72 c73)))) (c3F rfl (c4F rfl (c5F rfl c74 c75) (c5F rfl (c6F rfl c76 c77) (c6F rfl c78 c79))) (c4F rfl (c5F rfl c80 (c6F rfl c81 c82)) (c5F rfl (c6F rfl c83 c84) (c6F rfl c85 c86)))))))
  have ht_3 : checkT0 2 8 18 = false := (c0F rfl (c1F rfl (c2F rfl c87 (c3F rfl c88 c89)) (c2F rfl (c3F rfl c90 (c4F rfl c91 c92)) (c3F rfl (c4F rfl c93 c94) (c4F rfl c95 c96)))) (c1F rfl (c2F rfl (c3F rfl c97 c98) (c3F rfl c99 (c4F rfl c100 c101))) (c2F rfl (c3F rfl (c4F rfl c102 c103) (c4F rfl c104 (c5F rfl c105 c106))) (c3F rfl (c4F rfl c107 c108) (c4F rfl c109 (c5F rfl c110 c111))))))
  simp only [OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4, OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.subT4, List.all_cons, List.all_nil, Bool.and_true, checkTripleNy, ht_0, ht_1, ht_2, ht_3]
  rfl
