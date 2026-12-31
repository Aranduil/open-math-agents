import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3 (89 decide+kernel calls). -/
open private checkTripleE0
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.subT3 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

open A0E0Decide

private theorem c0 : checkT2 6 8 19 false false = false := by decide +kernel
private theorem c1 : checkT3 6 8 19 false true false = false := by decide +kernel
private theorem c2 : checkT6 6 8 19 false true true false false false = false := by decide +kernel
private theorem c3 : checkT6 6 8 19 false true true false false true = false := by decide +kernel
private theorem c4 : checkT2 6 9 19 false false = false := by decide +kernel
private theorem c5 : checkT2 6 9 19 false true = false := by decide +kernel
private theorem c6 : checkT2 6 12 19 false false = false := by decide +kernel
private theorem c7 : checkT3 6 12 19 false true false = false := by decide +kernel
private theorem c8 : checkT3 6 12 19 false true true = false := by decide +kernel
private theorem c9 : checkT4 8 8 11 false false false false = false := by decide +kernel
private theorem c10 : checkT5 8 8 11 false false false true false = false := by decide +kernel
private theorem c11 : checkT7 8 8 11 false false false true true false false = false := by decide +kernel
private theorem c12 : checkT7 8 8 11 false false false true true false true = false := by decide +kernel
private theorem c13 : checkT5 8 8 11 false true false false false = false := by decide +kernel
private theorem c14 : checkT7 8 8 11 false true false false true false false = false := by decide +kernel
private theorem c15 : checkT7 8 8 11 false true false false true false true = false := by decide +kernel
private theorem c16 : checkT7 8 8 11 false true false true false false false = false := by decide +kernel
private theorem c17 : checkT7 8 8 11 false true false true false false true = false := by decide +kernel
private theorem c18 : checkT7 8 8 11 false true false true true false false = false := by decide +kernel
private theorem c19 : checkT7 8 8 11 false true false true true false true = false := by decide +kernel
private theorem c20 : checkT4 8 9 10 false false false false = false := by decide +kernel
private theorem c21 : checkT5 8 9 10 false false false true false = false := by decide +kernel
private theorem c22 : checkT7 8 9 10 false false false true true false false = false := by decide +kernel
private theorem c23 : checkT7 8 9 10 false false false true true false true = false := by decide +kernel
private theorem c24 : checkT5 8 9 10 false true false false false = false := by decide +kernel
private theorem c25 : checkT7 8 9 10 false true false false true false false = false := by decide +kernel
private theorem c26 : checkT7 8 9 10 false true false false true false true = false := by decide +kernel
private theorem c27 : checkT7 8 9 10 false true false true false false false = false := by decide +kernel
private theorem c28 : checkT7 8 9 10 false true false true false false true = false := by decide +kernel
private theorem c29 : checkT7 8 9 10 false true false true true false false = false := by decide +kernel
private theorem c30 : checkT7 8 9 10 false true false true true false true = false := by decide +kernel
private theorem c31 : checkT5 8 9 10 true false false false false = false := by decide +kernel
private theorem c32 : checkT7 8 9 10 true false false false true false false = false := by decide +kernel
private theorem c33 : checkT7 8 9 10 true false false false true false true = false := by decide +kernel
private theorem c34 : checkT7 8 9 10 true false false true false false false = false := by decide +kernel
private theorem c35 : checkT7 8 9 10 true false false true false false true = false := by decide +kernel
private theorem c36 : checkT7 8 9 10 true false false true true false false = false := by decide +kernel
private theorem c37 : checkT7 8 9 10 true false false true true false true = false := by decide +kernel
private theorem c38 : checkT7 8 9 10 true true false false false false false = false := by decide +kernel
private theorem c39 : checkT7 8 9 10 true true false false false false true = false := by decide +kernel
private theorem c40 : checkT7 8 9 10 true true false false true false false = false := by decide +kernel
private theorem c41 : checkT7 8 9 10 true true false false true false true = false := by decide +kernel
private theorem c42 : checkT7 8 9 10 true true false true false false false = false := by decide +kernel
private theorem c43 : checkT7 8 9 10 true true false true false false true = false := by decide +kernel
private theorem c44 : checkT7 8 9 10 true true false true true false false = false := by decide +kernel
private theorem c45 : checkT7 8 9 10 true true false true true false true = false := by decide +kernel
private theorem c46 : checkT2 8 9 19 false false = false := by decide +kernel
private theorem c47 : checkT5 8 9 19 false true false false false = false := by decide +kernel
private theorem c48 : checkT6 8 9 19 false true false false true false = false := by decide +kernel
private theorem c49 : checkT6 8 9 19 false true false false true true = false := by decide +kernel
private theorem c50 : checkT3 8 12 17 false false false = false := by decide +kernel
private theorem c51 : checkT5 8 12 17 false false true false false = false := by decide +kernel
private theorem c52 : checkT6 8 12 17 false false true false true false = false := by decide +kernel
private theorem c53 : checkT6 8 12 17 false false true false true true = false := by decide +kernel
private theorem c54 : checkT5 8 12 17 false true false false false = false := by decide +kernel
private theorem c55 : checkT6 8 12 17 false true false false true false = false := by decide +kernel
private theorem c56 : checkT7 8 12 17 false true false false true true false = false := by decide +kernel
private theorem c57 : checkT7 8 12 17 false true false false true true true = false := by decide +kernel
private theorem c58 : checkT6 8 12 17 false true true false false false = false := by decide +kernel
private theorem c59 : checkT7 8 12 17 false true true false false true false = false := by decide +kernel
private theorem c60 : checkT7 8 12 17 false true true false false true true = false := by decide +kernel
private theorem c61 : checkT7 8 12 17 false true true false true false false = false := by decide +kernel
private theorem c62 : checkT7 8 12 17 false true true false true false true = false := by decide +kernel
private theorem c63 : checkT7 8 12 17 false true true false true true false = false := by decide +kernel
private theorem c64 : checkT7 8 12 17 false true true false true true true = false := by decide +kernel
private theorem c65 : checkT5 8 12 17 true false false false false = false := by decide +kernel
private theorem c66 : checkT6 8 12 17 true false false false true false = false := by decide +kernel
private theorem c67 : checkT6 8 12 17 true false false false true true = false := by decide +kernel
private theorem c68 : checkT6 8 12 17 true false true false false false = false := by decide +kernel
private theorem c69 : checkT6 8 12 17 true false true false false true = false := by decide +kernel
private theorem c70 : checkT7 8 12 17 true false true false true false false = false := by decide +kernel
private theorem c71 : checkT7 8 12 17 true false true false true false true = false := by decide +kernel
private theorem c72 : checkT7 8 12 17 true false true false true true false = false := by decide +kernel
private theorem c73 : checkT7 8 12 17 true false true false true true true = false := by decide +kernel
private theorem c74 : checkT6 8 12 17 true true false false false false = false := by decide +kernel
private theorem c75 : checkT7 8 12 17 true true false false false true false = false := by decide +kernel
private theorem c76 : checkT7 8 12 17 true true false false false true true = false := by decide +kernel
private theorem c77 : checkT7 8 12 17 true true false false true false false = false := by decide +kernel
private theorem c78 : checkT7 8 12 17 true true false false true false true = false := by decide +kernel
private theorem c79 : checkT7 8 12 17 true true false false true true false = false := by decide +kernel
private theorem c80 : checkT7 8 12 17 true true false false true true true = false := by decide +kernel
private theorem c81 : checkT7 8 12 17 true true true false false false false = false := by decide +kernel
private theorem c82 : checkT7 8 12 17 true true true false false false true = false := by decide +kernel
private theorem c83 : checkT7 8 12 17 true true true false false true false = false := by decide +kernel
private theorem c84 : checkT7 8 12 17 true true true false false true true = false := by decide +kernel
private theorem c85 : checkT7 8 12 17 true true true false true false false = false := by decide +kernel
private theorem c86 : checkT7 8 12 17 true true true false true false true = false := by decide +kernel
private theorem c87 : checkT7 8 12 17 true true true false true true false = false := by decide +kernel
private theorem c88 : checkT7 8 12 17 true true true false true true true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
  have ht_0 : checkT0 6 8 19 = false := (c0T rfl (c1F rfl c0 (c2F rfl c1 (c3T rfl (c4T rfl (c5F rfl c2 c3))))))
  have ht_1 : checkT0 6 9 19 = false := (c0T rfl (c1F rfl c4 c5))
  have ht_2 : checkT0 6 12 19 = false := (c0T rfl (c1F rfl c6 (c2F rfl c7 c8)))
  have ht_3 : checkT0 8 8 11 = false := (c0T rfl (c1F rfl (c2T rfl (c3F rfl c9 (c4F rfl c10 (c5T rfl (c6F rfl c11 c12))))) (c2T rfl (c3F rfl (c4F rfl c13 (c5T rfl (c6F rfl c14 c15))) (c4F rfl (c5T rfl (c6F rfl c16 c17)) (c5T rfl (c6F rfl c18 c19)))))))
  have ht_4 : checkT0 8 9 10 = false := (c0F rfl (c1F rfl (c2T rfl (c3F rfl c20 (c4F rfl c21 (c5T rfl (c6F rfl c22 c23))))) (c2T rfl (c3F rfl (c4F rfl c24 (c5T rfl (c6F rfl c25 c26))) (c4F rfl (c5T rfl (c6F rfl c27 c28)) (c5T rfl (c6F rfl c29 c30)))))) (c1F rfl (c2T rfl (c3F rfl (c4F rfl c31 (c5T rfl (c6F rfl c32 c33))) (c4F rfl (c5T rfl (c6F rfl c34 c35)) (c5T rfl (c6F rfl c36 c37))))) (c2T rfl (c3F rfl (c4F rfl (c5T rfl (c6F rfl c38 c39)) (c5T rfl (c6F rfl c40 c41))) (c4F rfl (c5T rfl (c6F rfl c42 c43)) (c5T rfl (c6F rfl c44 c45)))))))
  have ht_5 : checkT0 8 9 19 = false := (c0T rfl (c1F rfl c46 (c2T rfl (c3T rfl (c4F rfl c47 (c5F rfl c48 c49))))))
  have ht_6 : checkT0 8 12 17 = false := (c0F rfl (c1F rfl (c2F rfl c50 (c3T rfl (c4F rfl c51 (c5F rfl c52 c53)))) (c2F rfl (c3T rfl (c4F rfl c54 (c5F rfl c55 (c6F rfl c56 c57)))) (c3T rfl (c4F rfl (c5F rfl c58 (c6F rfl c59 c60)) (c5F rfl (c6F rfl c61 c62) (c6F rfl c63 c64)))))) (c1F rfl (c2F rfl (c3T rfl (c4F rfl c65 (c5F rfl c66 c67))) (c3T rfl (c4F rfl (c5F rfl c68 c69) (c5F rfl (c6F rfl c70 c71) (c6F rfl c72 c73))))) (c2F rfl (c3T rfl (c4F rfl (c5F rfl c74 (c6F rfl c75 c76)) (c5F rfl (c6F rfl c77 c78) (c6F rfl c79 c80)))) (c3T rfl (c4F rfl (c5F rfl (c6F rfl c81 c82) (c6F rfl c83 c84)) (c5F rfl (c6F rfl c85 c86) (c6F rfl c87 c88)))))))
  simp only [OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3, OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.subT3, List.all_cons, List.all_nil, Bool.and_true, checkTripleE0, ht_0, ht_1, ht_2, ht_3, ht_4, ht_5, ht_6]
  rfl
