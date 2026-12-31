import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H2 (107 decide+kernel calls). -/
open private checkTripleE0
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.subT2 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1

open A0E0Decide

private theorem c0 : checkT3 6 8 16 false false false = false := by decide +kernel
private theorem c1 : checkT4 6 8 16 false false true false = false := by decide +kernel
private theorem c2 : checkT4 6 8 16 false false true true = false := by decide +kernel
private theorem c3 : checkT4 6 8 16 false true false false = false := by decide +kernel
private theorem c4 : checkT6 6 8 16 false true false true false false = false := by decide +kernel
private theorem c5 : checkT7 6 8 16 false true false true false true false = false := by decide +kernel
private theorem c6 : checkT7 6 8 16 false true false true false true true = false := by decide +kernel
private theorem c7 : checkT6 6 8 16 false true true false false false = false := by decide +kernel
private theorem c8 : checkT7 6 8 16 false true true false false true false = false := by decide +kernel
private theorem c9 : checkT7 6 8 16 false true true false false true true = false := by decide +kernel
private theorem c10 : checkT6 6 8 16 false true true true false false = false := by decide +kernel
private theorem c11 : checkT7 6 8 16 false true true true false true false = false := by decide +kernel
private theorem c12 : checkT7 6 8 16 false true true true false true true = false := by decide +kernel
private theorem c13 : checkT4 6 8 16 true false false false = false := by decide +kernel
private theorem c14 : checkT6 6 8 16 true false false true false false = false := by decide +kernel
private theorem c15 : checkT7 6 8 16 true false false true false true false = false := by decide +kernel
private theorem c16 : checkT7 6 8 16 true false false true false true true = false := by decide +kernel
private theorem c17 : checkT6 6 8 16 true false true false false false = false := by decide +kernel
private theorem c18 : checkT7 6 8 16 true false true false false true false = false := by decide +kernel
private theorem c19 : checkT7 6 8 16 true false true false false true true = false := by decide +kernel
private theorem c20 : checkT6 6 8 16 true false true true false false = false := by decide +kernel
private theorem c21 : checkT7 6 8 16 true false true true false true false = false := by decide +kernel
private theorem c22 : checkT7 6 8 16 true false true true false true true = false := by decide +kernel
private theorem c23 : checkT7 6 8 16 true true false false false false false = false := by decide +kernel
private theorem c24 : checkT7 6 8 16 true true false false false false true = false := by decide +kernel
private theorem c25 : checkT7 6 8 16 true true false false false true false = false := by decide +kernel
private theorem c26 : checkT7 6 8 16 true true false false false true true = false := by decide +kernel
private theorem c27 : checkT7 6 8 16 true true false true false false false = false := by decide +kernel
private theorem c28 : checkT7 6 8 16 true true false true false false true = false := by decide +kernel
private theorem c29 : checkT7 6 8 16 true true false true false true false = false := by decide +kernel
private theorem c30 : checkT7 6 8 16 true true false true false true true = false := by decide +kernel
private theorem c31 : checkT7 6 8 16 true true true false false false false = false := by decide +kernel
private theorem c32 : checkT7 6 8 16 true true true false false false true = false := by decide +kernel
private theorem c33 : checkT7 6 8 16 true true true false false true false = false := by decide +kernel
private theorem c34 : checkT7 6 8 16 true true true false false true true = false := by decide +kernel
private theorem c35 : checkT7 6 8 16 true true true true false false false = false := by decide +kernel
private theorem c36 : checkT7 6 8 16 true true true true false false true = false := by decide +kernel
private theorem c37 : checkT7 6 8 16 true true true true false true false = false := by decide +kernel
private theorem c38 : checkT7 6 8 16 true true true true false true true = false := by decide +kernel
private theorem c39 : checkT4 6 9 10 false false false false = false := by decide +kernel
private theorem c40 : checkT7 6 9 10 false false false true false false false = false := by decide +kernel
private theorem c41 : checkT7 6 9 10 false false false true false false true = false := by decide +kernel
private theorem c42 : checkT7 6 9 10 false true false false false false false = false := by decide +kernel
private theorem c43 : checkT7 6 9 10 false true false false false false true = false := by decide +kernel
private theorem c44 : checkT7 6 9 10 false true false true false false false = false := by decide +kernel
private theorem c45 : checkT7 6 9 10 false true false true false false true = false := by decide +kernel
private theorem c46 : checkT4 6 9 10 true false false false = false := by decide +kernel
private theorem c47 : checkT7 6 9 10 true false false true false false false = false := by decide +kernel
private theorem c48 : checkT7 6 9 10 true false false true false false true = false := by decide +kernel
private theorem c49 : checkT7 6 9 10 true true false false false false false = false := by decide +kernel
private theorem c50 : checkT7 6 9 10 true true false false false false true = false := by decide +kernel
private theorem c51 : checkT7 6 9 10 true true false true false false false = false := by decide +kernel
private theorem c52 : checkT7 6 9 10 true true false true false false true = false := by decide +kernel
private theorem c53 : checkT3 6 12 10 false false false = false := by decide +kernel
private theorem c54 : checkT3 6 12 10 false false true = false := by decide +kernel
private theorem c55 : checkT3 6 12 10 false true false = false := by decide +kernel
private theorem c56 : checkT4 6 12 10 false true true false = false := by decide +kernel
private theorem c57 : checkT4 6 12 10 false true true true = false := by decide +kernel
private theorem c58 : checkT3 6 12 10 true false false = false := by decide +kernel
private theorem c59 : checkT4 6 12 10 true false true false = false := by decide +kernel
private theorem c60 : checkT4 6 12 10 true false true true = false := by decide +kernel
private theorem c61 : checkT4 6 12 10 true true false false = false := by decide +kernel
private theorem c62 : checkT4 6 12 10 true true false true = false := by decide +kernel
private theorem c63 : checkT4 6 12 10 true true true false = false := by decide +kernel
private theorem c64 : checkT4 6 12 10 true true true true = false := by decide +kernel
private theorem c65 : checkT0 6 13 19 = false := by decide +kernel
private theorem c66 : checkT3 8 8 16 false false false = false := by decide +kernel
private theorem c67 : checkT3 8 8 16 false false true = false := by decide +kernel
private theorem c68 : checkT4 8 8 16 false true false false = false := by decide +kernel
private theorem c69 : checkT5 8 8 16 false true false true false = false := by decide +kernel
private theorem c70 : checkT6 8 8 16 false true false true true false = false := by decide +kernel
private theorem c71 : checkT6 8 8 16 false true false true true true = false := by decide +kernel
private theorem c72 : checkT5 8 8 16 false true true false false = false := by decide +kernel
private theorem c73 : checkT5 8 8 16 false true true false true = false := by decide +kernel
private theorem c74 : checkT5 8 8 16 false true true true false = false := by decide +kernel
private theorem c75 : checkT6 8 8 16 false true true true true false = false := by decide +kernel
private theorem c76 : checkT6 8 8 16 false true true true true true = false := by decide +kernel
private theorem c77 : checkT4 8 8 16 true false false false = false := by decide +kernel
private theorem c78 : checkT5 8 8 16 true false false true false = false := by decide +kernel
private theorem c79 : checkT6 8 8 16 true false false true true false = false := by decide +kernel
private theorem c80 : checkT6 8 8 16 true false false true true true = false := by decide +kernel
private theorem c81 : checkT5 8 8 16 true false true false false = false := by decide +kernel
private theorem c82 : checkT5 8 8 16 true false true false true = false := by decide +kernel
private theorem c83 : checkT5 8 8 16 true false true true false = false := by decide +kernel
private theorem c84 : checkT6 8 8 16 true false true true true false = false := by decide +kernel
private theorem c85 : checkT6 8 8 16 true false true true true true = false := by decide +kernel
private theorem c86 : checkT5 8 8 16 true true false false false = false := by decide +kernel
private theorem c87 : checkT6 8 8 16 true true false false true false = false := by decide +kernel
private theorem c88 : checkT7 8 8 16 true true false false true true false = false := by decide +kernel
private theorem c89 : checkT7 8 8 16 true true false false true true true = false := by decide +kernel
private theorem c90 : checkT6 8 8 16 true true false true false false = false := by decide +kernel
private theorem c91 : checkT6 8 8 16 true true false true false true = false := by decide +kernel
private theorem c92 : checkT7 8 8 16 true true false true true false false = false := by decide +kernel
private theorem c93 : checkT7 8 8 16 true true false true true false true = false := by decide +kernel
private theorem c94 : checkT7 8 8 16 true true false true true true false = false := by decide +kernel
private theorem c95 : checkT7 8 8 16 true true false true true true true = false := by decide +kernel
private theorem c96 : checkT5 8 8 16 true true true false false = false := by decide +kernel
private theorem c97 : checkT7 8 8 16 true true true false true false false = false := by decide +kernel
private theorem c98 : checkT7 8 8 16 true true true false true false true = false := by decide +kernel
private theorem c99 : checkT7 8 8 16 true true true false true true false = false := by decide +kernel
private theorem c100 : checkT7 8 8 16 true true true false true true true = false := by decide +kernel
private theorem c101 : checkT6 8 8 16 true true true true false false = false := by decide +kernel
private theorem c102 : checkT6 8 8 16 true true true true false true = false := by decide +kernel
private theorem c103 : checkT7 8 8 16 true true true true true false false = false := by decide +kernel
private theorem c104 : checkT7 8 8 16 true true true true true false true = false := by decide +kernel
private theorem c105 : checkT7 8 8 16 true true true true true true false = false := by decide +kernel
private theorem c106 : checkT7 8 8 16 true true true true true true true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
  have ht_0 : checkT0 6 8 16 = false := (c0F rfl (c1F rfl (c2F rfl c0 (c3F rfl c1 c2)) (c2F rfl (c3F rfl c3 (c4T rfl (c5F rfl c4 (c6F rfl c5 c6)))) (c3F rfl (c4T rfl (c5F rfl c7 (c6F rfl c8 c9))) (c4T rfl (c5F rfl c10 (c6F rfl c11 c12)))))) (c1F rfl (c2F rfl (c3F rfl c13 (c4T rfl (c5F rfl c14 (c6F rfl c15 c16)))) (c3F rfl (c4T rfl (c5F rfl c17 (c6F rfl c18 c19))) (c4T rfl (c5F rfl c20 (c6F rfl c21 c22))))) (c2F rfl (c3F rfl (c4T rfl (c5F rfl (c6F rfl c23 c24) (c6F rfl c25 c26))) (c4T rfl (c5F rfl (c6F rfl c27 c28) (c6F rfl c29 c30)))) (c3F rfl (c4T rfl (c5F rfl (c6F rfl c31 c32) (c6F rfl c33 c34))) (c4T rfl (c5F rfl (c6F rfl c35 c36) (c6F rfl c37 c38)))))))
  have ht_1 : checkT0 6 9 10 = false := (c0F rfl (c1F rfl (c2T rfl (c3F rfl c39 (c4T rfl (c5T rfl (c6F rfl c40 c41))))) (c2T rfl (c3F rfl (c4T rfl (c5T rfl (c6F rfl c42 c43))) (c4T rfl (c5T rfl (c6F rfl c44 c45)))))) (c1F rfl (c2T rfl (c3F rfl c46 (c4T rfl (c5T rfl (c6F rfl c47 c48))))) (c2T rfl (c3F rfl (c4T rfl (c5T rfl (c6F rfl c49 c50))) (c4T rfl (c5T rfl (c6F rfl c51 c52)))))))
  have ht_2 : checkT0 6 12 10 = false := (c0F rfl (c1F rfl (c2F rfl c53 c54) (c2F rfl c55 (c3F rfl c56 c57))) (c1F rfl (c2F rfl c58 (c3F rfl c59 c60)) (c2F rfl (c3F rfl c61 c62) (c3F rfl c63 c64))))
  have ht_3 : checkT0 6 13 19 = false := c65
  have ht_4 : checkT0 8 8 16 = false := (c0F rfl (c1F rfl (c2F rfl c66 c67) (c2F rfl (c3F rfl c68 (c4F rfl c69 (c5F rfl c70 c71))) (c3F rfl (c4F rfl c72 c73) (c4F rfl c74 (c5F rfl c75 c76))))) (c1F rfl (c2F rfl (c3F rfl c77 (c4F rfl c78 (c5F rfl c79 c80))) (c3F rfl (c4F rfl c81 c82) (c4F rfl c83 (c5F rfl c84 c85)))) (c2F rfl (c3F rfl (c4F rfl c86 (c5F rfl c87 (c6F rfl c88 c89))) (c4F rfl (c5F rfl c90 c91) (c5F rfl (c6F rfl c92 c93) (c6F rfl c94 c95)))) (c3F rfl (c4F rfl c96 (c5F rfl (c6F rfl c97 c98) (c6F rfl c99 c100))) (c4F rfl (c5F rfl c101 c102) (c5F rfl (c6F rfl c103 c104) (c6F rfl c105 c106)))))))
  simp only [OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2, OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.subT2, List.all_cons, List.all_nil, Bool.and_true, checkTripleE0, ht_0, ht_1, ht_2, ht_3, ht_4]
  rfl
