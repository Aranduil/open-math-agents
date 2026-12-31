import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1 (77 decide+kernel calls). -/
open private checkTripleE0
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.subT1 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

open A0E0Decide

private theorem c0 : checkT3 2 8 16 false false false = false := by decide +kernel
private theorem c1 : checkT4 2 8 16 false false true false = false := by decide +kernel
private theorem c2 : checkT4 2 8 16 false false true true = false := by decide +kernel
private theorem c3 : checkT4 2 8 16 false true false false = false := by decide +kernel
private theorem c4 : checkT5 2 8 16 false true false true false = false := by decide +kernel
private theorem c5 : checkT6 2 8 16 false true false true true false = false := by decide +kernel
private theorem c6 : checkT6 2 8 16 false true false true true true = false := by decide +kernel
private theorem c7 : checkT5 2 8 16 false true true false false = false := by decide +kernel
private theorem c8 : checkT6 2 8 16 false true true false true false = false := by decide +kernel
private theorem c9 : checkT6 2 8 16 false true true false true true = false := by decide +kernel
private theorem c10 : checkT5 2 8 16 false true true true false = false := by decide +kernel
private theorem c11 : checkT6 2 8 16 false true true true true false = false := by decide +kernel
private theorem c12 : checkT7 2 8 16 false true true true true true false = false := by decide +kernel
private theorem c13 : checkT7 2 8 16 false true true true true true true = false := by decide +kernel
private theorem c14 : checkT4 2 8 16 true false false false = false := by decide +kernel
private theorem c15 : checkT5 2 8 16 true false false true false = false := by decide +kernel
private theorem c16 : checkT6 2 8 16 true false false true true false = false := by decide +kernel
private theorem c17 : checkT6 2 8 16 true false false true true true = false := by decide +kernel
private theorem c18 : checkT5 2 8 16 true false true false false = false := by decide +kernel
private theorem c19 : checkT6 2 8 16 true false true false true false = false := by decide +kernel
private theorem c20 : checkT6 2 8 16 true false true false true true = false := by decide +kernel
private theorem c21 : checkT5 2 8 16 true false true true false = false := by decide +kernel
private theorem c22 : checkT6 2 8 16 true false true true true false = false := by decide +kernel
private theorem c23 : checkT7 2 8 16 true false true true true true false = false := by decide +kernel
private theorem c24 : checkT7 2 8 16 true false true true true true true = false := by decide +kernel
private theorem c25 : checkT5 2 8 16 true true false false false = false := by decide +kernel
private theorem c26 : checkT6 2 8 16 true true false false true false = false := by decide +kernel
private theorem c27 : checkT7 2 8 16 true true false false true true false = false := by decide +kernel
private theorem c28 : checkT7 2 8 16 true true false false true true true = false := by decide +kernel
private theorem c29 : checkT6 2 8 16 true true false true false false = false := by decide +kernel
private theorem c30 : checkT6 2 8 16 true true false true false true = false := by decide +kernel
private theorem c31 : checkT7 2 8 16 true true false true true false false = false := by decide +kernel
private theorem c32 : checkT7 2 8 16 true true false true true false true = false := by decide +kernel
private theorem c33 : checkT7 2 8 16 true true false true true true false = false := by decide +kernel
private theorem c34 : checkT7 2 8 16 true true false true true true true = false := by decide +kernel
private theorem c35 : checkT6 2 8 16 true true true false false false = false := by decide +kernel
private theorem c36 : checkT6 2 8 16 true true true false false true = false := by decide +kernel
private theorem c37 : checkT7 2 8 16 true true true false true false false = false := by decide +kernel
private theorem c38 : checkT7 2 8 16 true true true false true false true = false := by decide +kernel
private theorem c39 : checkT7 2 8 16 true true true false true true false = false := by decide +kernel
private theorem c40 : checkT7 2 8 16 true true true false true true true = false := by decide +kernel
private theorem c41 : checkT6 2 8 16 true true true true false false = false := by decide +kernel
private theorem c42 : checkT7 2 8 16 true true true true false true false = false := by decide +kernel
private theorem c43 : checkT7 2 8 16 true true true true false true true = false := by decide +kernel
private theorem c44 : checkT7 2 8 16 true true true true true false false = false := by decide +kernel
private theorem c45 : checkT7 2 8 16 true true true true true false true = false := by decide +kernel
private theorem c46 : checkT7 2 8 16 true true true true true true false = false := by decide +kernel
private theorem c47 : checkT7 2 8 16 true true true true true true true = false := by decide +kernel
private theorem c48 : checkT4 2 9 2 false false false false = false := by decide +kernel
private theorem c49 : checkT5 2 9 2 false false false true false = false := by decide +kernel
private theorem c50 : checkT5 2 9 2 false false false true true = false := by decide +kernel
private theorem c51 : checkT5 2 9 2 false true false false false = false := by decide +kernel
private theorem c52 : checkT5 2 9 2 false true false false true = false := by decide +kernel
private theorem c53 : checkT6 2 9 2 false true false true false false = false := by decide +kernel
private theorem c54 : checkT6 2 9 2 false true false true false true = false := by decide +kernel
private theorem c55 : checkT7 2 9 2 false true false true true false false = false := by decide +kernel
private theorem c56 : checkT7 2 9 2 false true false true true false true = false := by decide +kernel
private theorem c57 : checkT7 2 9 2 false true false true true true false = false := by decide +kernel
private theorem c58 : checkT7 2 9 2 false true false true true true true = false := by decide +kernel
private theorem c59 : checkT4 2 9 2 true false false false = false := by decide +kernel
private theorem c60 : checkT6 2 9 2 true false false true false false = false := by decide +kernel
private theorem c61 : checkT6 2 9 2 true false false true false true = false := by decide +kernel
private theorem c62 : checkT6 2 9 2 true false false true true false = false := by decide +kernel
private theorem c63 : checkT6 2 9 2 true false false true true true = false := by decide +kernel
private theorem c64 : checkT6 2 9 2 true true false false false false = false := by decide +kernel
private theorem c65 : checkT6 2 9 2 true true false false false true = false := by decide +kernel
private theorem c66 : checkT6 2 9 2 true true false false true false = false := by decide +kernel
private theorem c67 : checkT7 2 9 2 true true false false true true false = false := by decide +kernel
private theorem c68 : checkT7 2 9 2 true true false false true true true = false := by decide +kernel
private theorem c69 : checkT7 2 9 2 true true false true false false false = false := by decide +kernel
private theorem c70 : checkT7 2 9 2 true true false true false false true = false := by decide +kernel
private theorem c71 : checkT7 2 9 2 true true false true false true false = false := by decide +kernel
private theorem c72 : checkT7 2 9 2 true true false true false true true = false := by decide +kernel
private theorem c73 : checkT7 2 9 2 true true false true true false false = false := by decide +kernel
private theorem c74 : checkT7 2 9 2 true true false true true false true = false := by decide +kernel
private theorem c75 : checkT7 2 9 2 true true false true true true false = false := by decide +kernel
private theorem c76 : checkT7 2 9 2 true true false true true true true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  have ht_0 : checkT0 2 8 16 = false := (c0F rfl (c1F rfl (c2F rfl c0 (c3F rfl c1 c2)) (c2F rfl (c3F rfl c3 (c4F rfl c4 (c5F rfl c5 c6))) (c3F rfl (c4F rfl c7 (c5F rfl c8 c9)) (c4F rfl c10 (c5F rfl c11 (c6F rfl c12 c13)))))) (c1F rfl (c2F rfl (c3F rfl c14 (c4F rfl c15 (c5F rfl c16 c17))) (c3F rfl (c4F rfl c18 (c5F rfl c19 c20)) (c4F rfl c21 (c5F rfl c22 (c6F rfl c23 c24))))) (c2F rfl (c3F rfl (c4F rfl c25 (c5F rfl c26 (c6F rfl c27 c28))) (c4F rfl (c5F rfl c29 c30) (c5F rfl (c6F rfl c31 c32) (c6F rfl c33 c34)))) (c3F rfl (c4F rfl (c5F rfl c35 c36) (c5F rfl (c6F rfl c37 c38) (c6F rfl c39 c40))) (c4F rfl (c5F rfl c41 (c6F rfl c42 c43)) (c5F rfl (c6F rfl c44 c45) (c6F rfl c46 c47)))))))
  have ht_1 : checkT0 2 9 2 = false := (c0F rfl (c1F rfl (c2T rfl (c3F rfl c48 (c4F rfl c49 c50))) (c2T rfl (c3F rfl (c4F rfl c51 c52) (c4F rfl (c5F rfl c53 c54) (c5F rfl (c6F rfl c55 c56) (c6F rfl c57 c58)))))) (c1F rfl (c2T rfl (c3F rfl c59 (c4F rfl (c5F rfl c60 c61) (c5F rfl c62 c63)))) (c2T rfl (c3F rfl (c4F rfl (c5F rfl c64 c65) (c5F rfl c66 (c6F rfl c67 c68))) (c4F rfl (c5F rfl (c6F rfl c69 c70) (c6F rfl c71 c72)) (c5F rfl (c6F rfl c73 c74) (c6F rfl c75 c76)))))))
  simp only [OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1, OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.subT1, List.all_cons, List.all_nil, Bool.and_true, checkTripleE0, ht_0, ht_1]
  rfl
