import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1.H2.R1.H4.R1.H3 (89 decide+kernel calls). -/
open private checkTripleE0
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.subT3 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1

open A0E0Decide

private theorem c0 : checkT3 8 8 19 false false false = false := by decide +kernel
private theorem c1 : checkT5 8 8 19 false false true false false = false := by decide +kernel
private theorem c2 : checkT5 8 8 19 false false true false true = false := by decide +kernel
private theorem c3 : checkT5 8 8 19 false true false false false = false := by decide +kernel
private theorem c4 : checkT6 8 8 19 false true false false true false = false := by decide +kernel
private theorem c5 : checkT7 8 8 19 false true false false true true false = false := by decide +kernel
private theorem c6 : checkT5 8 8 19 false true true false false = false := by decide +kernel
private theorem c7 : checkT7 8 8 19 false true true false true false false = false := by decide +kernel
private theorem c8 : checkT7 8 8 19 false true true false true true false = false := by decide +kernel
private theorem c9 : checkT4 8 9 18 false false false false = false := by decide +kernel
private theorem c10 : checkT5 8 9 18 false false false true false = false := by decide +kernel
private theorem c11 : checkT6 8 9 18 false false false true true false = false := by decide +kernel
private theorem c12 : checkT6 8 9 18 false false false true true true = false := by decide +kernel
private theorem c13 : checkT5 8 9 18 false true false false false = false := by decide +kernel
private theorem c14 : checkT6 8 9 18 false true false false true false = false := by decide +kernel
private theorem c15 : checkT7 8 9 18 false true false false true true false = false := by decide +kernel
private theorem c16 : checkT6 8 9 18 false true false true false false = false := by decide +kernel
private theorem c17 : checkT6 8 9 18 false true false true false true = false := by decide +kernel
private theorem c18 : checkT7 8 9 18 false true false true true false false = false := by decide +kernel
private theorem c19 : checkT7 8 9 18 false true false true true true false = false := by decide +kernel
private theorem c20 : checkT5 8 9 18 true false false false false = false := by decide +kernel
private theorem c21 : checkT6 8 9 18 true false false false true false = false := by decide +kernel
private theorem c22 : checkT6 8 9 18 true false false false true true = false := by decide +kernel
private theorem c23 : checkT6 8 9 18 true false false true false false = false := by decide +kernel
private theorem c24 : checkT7 8 9 18 true false false true false true false = false := by decide +kernel
private theorem c25 : checkT7 8 9 18 true false false true true false false = false := by decide +kernel
private theorem c26 : checkT7 8 9 18 true false false true true true false = false := by decide +kernel
private theorem c27 : checkT6 8 9 18 true true false false false false = false := by decide +kernel
private theorem c28 : checkT7 8 9 18 true true false false false true false = false := by decide +kernel
private theorem c29 : checkT7 8 9 18 true true false false true false false = false := by decide +kernel
private theorem c30 : checkT7 8 9 18 true true false false true true false = false := by decide +kernel
private theorem c31 : checkT6 8 9 18 true true false true false false = false := by decide +kernel
private theorem c32 : checkT7 8 9 18 true true false true false true false = false := by decide +kernel
private theorem c33 : checkT7 8 9 18 true true false true true false false = false := by decide +kernel
private theorem c34 : checkT7 8 9 18 true true false true true true false = false := by decide +kernel
private theorem c35 : checkT3 8 12 16 false false false = false := by decide +kernel
private theorem c36 : checkT4 8 12 16 false false true false = false := by decide +kernel
private theorem c37 : checkT5 8 12 16 false false true true false = false := by decide +kernel
private theorem c38 : checkT6 8 12 16 false false true true true false = false := by decide +kernel
private theorem c39 : checkT6 8 12 16 false false true true true true = false := by decide +kernel
private theorem c40 : checkT4 8 12 16 false true false false = false := by decide +kernel
private theorem c41 : checkT5 8 12 16 false true false true false = false := by decide +kernel
private theorem c42 : checkT6 8 12 16 false true false true true false = false := by decide +kernel
private theorem c43 : checkT7 8 12 16 false true false true true true false = false := by decide +kernel
private theorem c44 : checkT7 8 12 16 false true false true true true true = false := by decide +kernel
private theorem c45 : checkT5 8 12 16 false true true false false = false := by decide +kernel
private theorem c46 : checkT6 8 12 16 false true true false true false = false := by decide +kernel
private theorem c47 : checkT7 8 12 16 false true true false true true false = false := by decide +kernel
private theorem c48 : checkT7 8 12 16 false true true false true true true = false := by decide +kernel
private theorem c49 : checkT5 8 12 16 false true true true false = false := by decide +kernel
private theorem c50 : checkT6 8 12 16 false true true true true false = false := by decide +kernel
private theorem c51 : checkT7 8 12 16 false true true true true true false = false := by decide +kernel
private theorem c52 : checkT7 8 12 16 false true true true true true true = false := by decide +kernel
private theorem c53 : checkT4 8 12 16 true false false false = false := by decide +kernel
private theorem c54 : checkT5 8 12 16 true false false true false = false := by decide +kernel
private theorem c55 : checkT6 8 12 16 true false false true true false = false := by decide +kernel
private theorem c56 : checkT6 8 12 16 true false false true true true = false := by decide +kernel
private theorem c57 : checkT5 8 12 16 true false true false false = false := by decide +kernel
private theorem c58 : checkT6 8 12 16 true false true false true false = false := by decide +kernel
private theorem c59 : checkT6 8 12 16 true false true false true true = false := by decide +kernel
private theorem c60 : checkT5 8 12 16 true false true true false = false := by decide +kernel
private theorem c61 : checkT6 8 12 16 true false true true true false = false := by decide +kernel
private theorem c62 : checkT7 8 12 16 true false true true true true false = false := by decide +kernel
private theorem c63 : checkT7 8 12 16 true false true true true true true = false := by decide +kernel
private theorem c64 : checkT6 8 12 16 true true false false false false = false := by decide +kernel
private theorem c65 : checkT6 8 12 16 true true false false false true = false := by decide +kernel
private theorem c66 : checkT7 8 12 16 true true false false true false false = false := by decide +kernel
private theorem c67 : checkT7 8 12 16 true true false false true false true = false := by decide +kernel
private theorem c68 : checkT7 8 12 16 true true false false true true false = false := by decide +kernel
private theorem c69 : checkT7 8 12 16 true true false false true true true = false := by decide +kernel
private theorem c70 : checkT6 8 12 16 true true false true false false = false := by decide +kernel
private theorem c71 : checkT6 8 12 16 true true false true false true = false := by decide +kernel
private theorem c72 : checkT7 8 12 16 true true false true true false false = false := by decide +kernel
private theorem c73 : checkT7 8 12 16 true true false true true false true = false := by decide +kernel
private theorem c74 : checkT7 8 12 16 true true false true true true false = false := by decide +kernel
private theorem c75 : checkT7 8 12 16 true true false true true true true = false := by decide +kernel
private theorem c76 : checkT6 8 12 16 true true true false false false = false := by decide +kernel
private theorem c77 : checkT6 8 12 16 true true true false false true = false := by decide +kernel
private theorem c78 : checkT7 8 12 16 true true true false true false false = false := by decide +kernel
private theorem c79 : checkT7 8 12 16 true true true false true false true = false := by decide +kernel
private theorem c80 : checkT7 8 12 16 true true true false true true false = false := by decide +kernel
private theorem c81 : checkT7 8 12 16 true true true false true true true = false := by decide +kernel
private theorem c82 : checkT6 8 12 16 true true true true false false = false := by decide +kernel
private theorem c83 : checkT7 8 12 16 true true true true false true false = false := by decide +kernel
private theorem c84 : checkT7 8 12 16 true true true true false true true = false := by decide +kernel
private theorem c85 : checkT7 8 12 16 true true true true true false false = false := by decide +kernel
private theorem c86 : checkT7 8 12 16 true true true true true false true = false := by decide +kernel
private theorem c87 : checkT7 8 12 16 true true true true true true false = false := by decide +kernel
private theorem c88 : checkT7 8 12 16 true true true true true true true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
  have ht_0 : checkT0 8 8 19 = false := (c0T rfl (c1F rfl (c2F rfl c0 (c3T rfl (c4F rfl c1 c2))) (c2F rfl (c3T rfl (c4F rfl c3 (c5F rfl c4 (c6T rfl c5)))) (c3T rfl (c4F rfl c6 (c5F rfl (c6T rfl c7) (c6T rfl c8)))))))
  have ht_1 : checkT0 8 9 18 = false := (c0F rfl (c1F rfl (c2T rfl (c3F rfl c9 (c4F rfl c10 (c5F rfl c11 c12)))) (c2T rfl (c3F rfl (c4F rfl c13 (c5F rfl c14 (c6T rfl c15))) (c4F rfl (c5F rfl c16 c17) (c5F rfl (c6T rfl c18) (c6T rfl c19)))))) (c1F rfl (c2T rfl (c3F rfl (c4F rfl c20 (c5F rfl c21 c22)) (c4F rfl (c5F rfl c23 (c6T rfl c24)) (c5F rfl (c6T rfl c25) (c6T rfl c26))))) (c2T rfl (c3F rfl (c4F rfl (c5F rfl c27 (c6T rfl c28)) (c5F rfl (c6T rfl c29) (c6T rfl c30))) (c4F rfl (c5F rfl c31 (c6T rfl c32)) (c5F rfl (c6T rfl c33) (c6T rfl c34)))))))
  have ht_2 : checkT0 8 12 16 = false := (c0F rfl (c1F rfl (c2F rfl c35 (c3F rfl c36 (c4F rfl c37 (c5F rfl c38 c39)))) (c2F rfl (c3F rfl c40 (c4F rfl c41 (c5F rfl c42 (c6F rfl c43 c44)))) (c3F rfl (c4F rfl c45 (c5F rfl c46 (c6F rfl c47 c48))) (c4F rfl c49 (c5F rfl c50 (c6F rfl c51 c52)))))) (c1F rfl (c2F rfl (c3F rfl c53 (c4F rfl c54 (c5F rfl c55 c56))) (c3F rfl (c4F rfl c57 (c5F rfl c58 c59)) (c4F rfl c60 (c5F rfl c61 (c6F rfl c62 c63))))) (c2F rfl (c3F rfl (c4F rfl (c5F rfl c64 c65) (c5F rfl (c6F rfl c66 c67) (c6F rfl c68 c69))) (c4F rfl (c5F rfl c70 c71) (c5F rfl (c6F rfl c72 c73) (c6F rfl c74 c75)))) (c3F rfl (c4F rfl (c5F rfl c76 c77) (c5F rfl (c6F rfl c78 c79) (c6F rfl c80 c81))) (c4F rfl (c5F rfl c82 (c6F rfl c83 c84)) (c5F rfl (c6F rfl c85 c86) (c6F rfl c87 c88)))))))
  simp only [OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3, OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.subT3, List.all_cons, List.all_nil, Bool.and_true, checkTripleE0, ht_0, ht_1, ht_2]
  rfl
