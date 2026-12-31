import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4 (124 decide+kernel calls). -/
open private checkTripleE0
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.subT4 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1

open A0E0Decide

private theorem c0 : checkT4 2 12 8 false false false false = false := by decide +kernel
private theorem c1 : checkT4 2 12 8 false false false true = false := by decide +kernel
private theorem c2 : checkT4 2 12 8 false false true false = false := by decide +kernel
private theorem c3 : checkT5 2 12 8 false false true true false = false := by decide +kernel
private theorem c4 : checkT6 2 12 8 false false true true true false = false := by decide +kernel
private theorem c5 : checkT7 2 12 8 false false true true true true false = false := by decide +kernel
private theorem c6 : checkT7 2 12 8 false false true true true true true = false := by decide +kernel
private theorem c7 : checkT4 2 12 8 false true false false = false := by decide +kernel
private theorem c8 : checkT5 2 12 8 false true false true false = false := by decide +kernel
private theorem c9 : checkT6 2 12 8 false true false true true false = false := by decide +kernel
private theorem c10 : checkT7 2 12 8 false true false true true true false = false := by decide +kernel
private theorem c11 : checkT7 2 12 8 false true false true true true true = false := by decide +kernel
private theorem c12 : checkT5 2 12 8 false true true false false = false := by decide +kernel
private theorem c13 : checkT6 2 12 8 false true true false true false = false := by decide +kernel
private theorem c14 : checkT7 2 12 8 false true true false true true false = false := by decide +kernel
private theorem c15 : checkT7 2 12 8 false true true false true true true = false := by decide +kernel
private theorem c16 : checkT6 2 12 8 false true true true false false = false := by decide +kernel
private theorem c17 : checkT6 2 12 8 false true true true false true = false := by decide +kernel
private theorem c18 : checkT7 2 12 8 false true true true true false false = false := by decide +kernel
private theorem c19 : checkT7 2 12 8 false true true true true false true = false := by decide +kernel
private theorem c20 : checkT7 2 12 8 false true true true true true false = false := by decide +kernel
private theorem c21 : checkT7 2 12 8 false true true true true true true = false := by decide +kernel
private theorem c22 : checkT4 2 12 8 true false false false = false := by decide +kernel
private theorem c23 : checkT5 2 12 8 true false false true false = false := by decide +kernel
private theorem c24 : checkT6 2 12 8 true false false true true false = false := by decide +kernel
private theorem c25 : checkT7 2 12 8 true false false true true true false = false := by decide +kernel
private theorem c26 : checkT7 2 12 8 true false false true true true true = false := by decide +kernel
private theorem c27 : checkT5 2 12 8 true false true false false = false := by decide +kernel
private theorem c28 : checkT6 2 12 8 true false true false true false = false := by decide +kernel
private theorem c29 : checkT7 2 12 8 true false true false true true false = false := by decide +kernel
private theorem c30 : checkT7 2 12 8 true false true false true true true = false := by decide +kernel
private theorem c31 : checkT6 2 12 8 true false true true false false = false := by decide +kernel
private theorem c32 : checkT6 2 12 8 true false true true false true = false := by decide +kernel
private theorem c33 : checkT7 2 12 8 true false true true true false false = false := by decide +kernel
private theorem c34 : checkT7 2 12 8 true false true true true false true = false := by decide +kernel
private theorem c35 : checkT7 2 12 8 true false true true true true false = false := by decide +kernel
private theorem c36 : checkT7 2 12 8 true false true true true true true = false := by decide +kernel
private theorem c37 : checkT6 2 12 8 true true false false false false = false := by decide +kernel
private theorem c38 : checkT6 2 12 8 true true false false false true = false := by decide +kernel
private theorem c39 : checkT7 2 12 8 true true false false true false false = false := by decide +kernel
private theorem c40 : checkT7 2 12 8 true true false false true false true = false := by decide +kernel
private theorem c41 : checkT7 2 12 8 true true false false true true false = false := by decide +kernel
private theorem c42 : checkT7 2 12 8 true true false false true true true = false := by decide +kernel
private theorem c43 : checkT6 2 12 8 true true false true false false = false := by decide +kernel
private theorem c44 : checkT7 2 12 8 true true false true false true false = false := by decide +kernel
private theorem c45 : checkT7 2 12 8 true true false true false true true = false := by decide +kernel
private theorem c46 : checkT7 2 12 8 true true false true true false false = false := by decide +kernel
private theorem c47 : checkT7 2 12 8 true true false true true false true = false := by decide +kernel
private theorem c48 : checkT7 2 12 8 true true false true true true false = false := by decide +kernel
private theorem c49 : checkT7 2 12 8 true true false true true true true = false := by decide +kernel
private theorem c50 : checkT6 2 12 8 true true true false false false = false := by decide +kernel
private theorem c51 : checkT7 2 12 8 true true true false false true false = false := by decide +kernel
private theorem c52 : checkT7 2 12 8 true true true false false true true = false := by decide +kernel
private theorem c53 : checkT7 2 12 8 true true true false true false false = false := by decide +kernel
private theorem c54 : checkT7 2 12 8 true true true false true false true = false := by decide +kernel
private theorem c55 : checkT7 2 12 8 true true true false true true false = false := by decide +kernel
private theorem c56 : checkT7 2 12 8 true true true false true true true = false := by decide +kernel
private theorem c57 : checkT7 2 12 8 true true true true false false false = false := by decide +kernel
private theorem c58 : checkT7 2 12 8 true true true true false false true = false := by decide +kernel
private theorem c59 : checkT7 2 12 8 true true true true false true false = false := by decide +kernel
private theorem c60 : checkT7 2 12 8 true true true true false true true = false := by decide +kernel
private theorem c61 : checkT7 2 12 8 true true true true true false false = false := by decide +kernel
private theorem c62 : checkT7 2 12 8 true true true true true false true = false := by decide +kernel
private theorem c63 : checkT7 2 12 8 true true true true true true false = false := by decide +kernel
private theorem c64 : checkT7 2 12 8 true true true true true true true = false := by decide +kernel
private theorem c65 : checkT3 2 12 16 false false false = false := by decide +kernel
private theorem c66 : checkT4 2 12 16 false false true false = false := by decide +kernel
private theorem c67 : checkT5 2 12 16 false false true true false = false := by decide +kernel
private theorem c68 : checkT6 2 12 16 false false true true true false = false := by decide +kernel
private theorem c69 : checkT6 2 12 16 false false true true true true = false := by decide +kernel
private theorem c70 : checkT4 2 12 16 false true false false = false := by decide +kernel
private theorem c71 : checkT5 2 12 16 false true false true false = false := by decide +kernel
private theorem c72 : checkT6 2 12 16 false true false true true false = false := by decide +kernel
private theorem c73 : checkT7 2 12 16 false true false true true true false = false := by decide +kernel
private theorem c74 : checkT7 2 12 16 false true false true true true true = false := by decide +kernel
private theorem c75 : checkT5 2 12 16 false true true false false = false := by decide +kernel
private theorem c76 : checkT6 2 12 16 false true true false true false = false := by decide +kernel
private theorem c77 : checkT7 2 12 16 false true true false true true false = false := by decide +kernel
private theorem c78 : checkT7 2 12 16 false true true false true true true = false := by decide +kernel
private theorem c79 : checkT5 2 12 16 false true true true false = false := by decide +kernel
private theorem c80 : checkT7 2 12 16 false true true true true false false = false := by decide +kernel
private theorem c81 : checkT7 2 12 16 false true true true true false true = false := by decide +kernel
private theorem c82 : checkT7 2 12 16 false true true true true true false = false := by decide +kernel
private theorem c83 : checkT7 2 12 16 false true true true true true true = false := by decide +kernel
private theorem c84 : checkT4 2 12 16 true false false false = false := by decide +kernel
private theorem c85 : checkT5 2 12 16 true false false true false = false := by decide +kernel
private theorem c86 : checkT6 2 12 16 true false false true true false = false := by decide +kernel
private theorem c87 : checkT6 2 12 16 true false false true true true = false := by decide +kernel
private theorem c88 : checkT5 2 12 16 true false true false false = false := by decide +kernel
private theorem c89 : checkT6 2 12 16 true false true false true false = false := by decide +kernel
private theorem c90 : checkT7 2 12 16 true false true false true true false = false := by decide +kernel
private theorem c91 : checkT7 2 12 16 true false true false true true true = false := by decide +kernel
private theorem c92 : checkT5 2 12 16 true false true true false = false := by decide +kernel
private theorem c93 : checkT7 2 12 16 true false true true true false false = false := by decide +kernel
private theorem c94 : checkT7 2 12 16 true false true true true false true = false := by decide +kernel
private theorem c95 : checkT7 2 12 16 true false true true true true false = false := by decide +kernel
private theorem c96 : checkT7 2 12 16 true false true true true true true = false := by decide +kernel
private theorem c97 : checkT6 2 12 16 true true false false false false = false := by decide +kernel
private theorem c98 : checkT6 2 12 16 true true false false false true = false := by decide +kernel
private theorem c99 : checkT7 2 12 16 true true false false true false false = false := by decide +kernel
private theorem c100 : checkT7 2 12 16 true true false false true false true = false := by decide +kernel
private theorem c101 : checkT7 2 12 16 true true false false true true false = false := by decide +kernel
private theorem c102 : checkT7 2 12 16 true true false false true true true = false := by decide +kernel
private theorem c103 : checkT6 2 12 16 true true false true false false = false := by decide +kernel
private theorem c104 : checkT7 2 12 16 true true false true false true false = false := by decide +kernel
private theorem c105 : checkT7 2 12 16 true true false true false true true = false := by decide +kernel
private theorem c106 : checkT7 2 12 16 true true false true true false false = false := by decide +kernel
private theorem c107 : checkT7 2 12 16 true true false true true false true = false := by decide +kernel
private theorem c108 : checkT7 2 12 16 true true false true true true false = false := by decide +kernel
private theorem c109 : checkT7 2 12 16 true true false true true true true = false := by decide +kernel
private theorem c110 : checkT6 2 12 16 true true true false false false = false := by decide +kernel
private theorem c111 : checkT7 2 12 16 true true true false false true false = false := by decide +kernel
private theorem c112 : checkT7 2 12 16 true true true false false true true = false := by decide +kernel
private theorem c113 : checkT7 2 12 16 true true true false true false false = false := by decide +kernel
private theorem c114 : checkT7 2 12 16 true true true false true false true = false := by decide +kernel
private theorem c115 : checkT7 2 12 16 true true true false true true false = false := by decide +kernel
private theorem c116 : checkT7 2 12 16 true true true false true true true = false := by decide +kernel
private theorem c117 : checkT6 2 12 16 true true true true false false = false := by decide +kernel
private theorem c118 : checkT7 2 12 16 true true true true false true false = false := by decide +kernel
private theorem c119 : checkT7 2 12 16 true true true true false true true = false := by decide +kernel
private theorem c120 : checkT7 2 12 16 true true true true true false false = false := by decide +kernel
private theorem c121 : checkT7 2 12 16 true true true true true false true = false := by decide +kernel
private theorem c122 : checkT7 2 12 16 true true true true true true false = false := by decide +kernel
private theorem c123 : checkT7 2 12 16 true true true true true true true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4 := by
  have ht_0 : checkT0 2 12 8 = false := (c0F rfl (c1F rfl (c2F rfl (c3F rfl c0 c1) (c3F rfl c2 (c4F rfl c3 (c5F rfl c4 (c6F rfl c5 c6))))) (c2F rfl (c3F rfl c7 (c4F rfl c8 (c5F rfl c9 (c6F rfl c10 c11)))) (c3F rfl (c4F rfl c12 (c5F rfl c13 (c6F rfl c14 c15))) (c4F rfl (c5F rfl c16 c17) (c5F rfl (c6F rfl c18 c19) (c6F rfl c20 c21)))))) (c1F rfl (c2F rfl (c3F rfl c22 (c4F rfl c23 (c5F rfl c24 (c6F rfl c25 c26)))) (c3F rfl (c4F rfl c27 (c5F rfl c28 (c6F rfl c29 c30))) (c4F rfl (c5F rfl c31 c32) (c5F rfl (c6F rfl c33 c34) (c6F rfl c35 c36))))) (c2F rfl (c3F rfl (c4F rfl (c5F rfl c37 c38) (c5F rfl (c6F rfl c39 c40) (c6F rfl c41 c42))) (c4F rfl (c5F rfl c43 (c6F rfl c44 c45)) (c5F rfl (c6F rfl c46 c47) (c6F rfl c48 c49)))) (c3F rfl (c4F rfl (c5F rfl c50 (c6F rfl c51 c52)) (c5F rfl (c6F rfl c53 c54) (c6F rfl c55 c56))) (c4F rfl (c5F rfl (c6F rfl c57 c58) (c6F rfl c59 c60)) (c5F rfl (c6F rfl c61 c62) (c6F rfl c63 c64)))))))
  have ht_1 : checkT0 2 12 16 = false := (c0F rfl (c1F rfl (c2F rfl c65 (c3F rfl c66 (c4F rfl c67 (c5F rfl c68 c69)))) (c2F rfl (c3F rfl c70 (c4F rfl c71 (c5F rfl c72 (c6F rfl c73 c74)))) (c3F rfl (c4F rfl c75 (c5F rfl c76 (c6F rfl c77 c78))) (c4F rfl c79 (c5F rfl (c6F rfl c80 c81) (c6F rfl c82 c83)))))) (c1F rfl (c2F rfl (c3F rfl c84 (c4F rfl c85 (c5F rfl c86 c87))) (c3F rfl (c4F rfl c88 (c5F rfl c89 (c6F rfl c90 c91))) (c4F rfl c92 (c5F rfl (c6F rfl c93 c94) (c6F rfl c95 c96))))) (c2F rfl (c3F rfl (c4F rfl (c5F rfl c97 c98) (c5F rfl (c6F rfl c99 c100) (c6F rfl c101 c102))) (c4F rfl (c5F rfl c103 (c6F rfl c104 c105)) (c5F rfl (c6F rfl c106 c107) (c6F rfl c108 c109)))) (c3F rfl (c4F rfl (c5F rfl c110 (c6F rfl c111 c112)) (c5F rfl (c6F rfl c113 c114) (c6F rfl c115 c116))) (c4F rfl (c5F rfl c117 (c6F rfl c118 c119)) (c5F rfl (c6F rfl c120 c121) (c6F rfl c122 c123)))))))
  simp only [OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4, OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.subT4, List.all_cons, List.all_nil, Bool.and_true, checkTripleE0, ht_0, ht_1]
  rfl
