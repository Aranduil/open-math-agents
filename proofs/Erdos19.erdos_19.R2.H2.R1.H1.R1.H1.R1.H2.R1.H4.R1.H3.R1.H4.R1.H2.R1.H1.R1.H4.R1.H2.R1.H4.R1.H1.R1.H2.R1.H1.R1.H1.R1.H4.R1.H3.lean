import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3 (87 decide+kernel calls). -/
open private checkTripleE0
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.subT3 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1

open A0E0Decide

private theorem c0 : checkT4 8 9 16 false false false false = false := by decide +kernel
private theorem c1 : checkT5 8 9 16 false false false true false = false := by decide +kernel
private theorem c2 : checkT6 8 9 16 false false false true true false = false := by decide +kernel
private theorem c3 : checkT6 8 9 16 false false false true true true = false := by decide +kernel
private theorem c4 : checkT5 8 9 16 false true false false false = false := by decide +kernel
private theorem c5 : checkT6 8 9 16 false true false false true false = false := by decide +kernel
private theorem c6 : checkT7 8 9 16 false true false false true true false = false := by decide +kernel
private theorem c7 : checkT7 8 9 16 false true false false true true true = false := by decide +kernel
private theorem c8 : checkT6 8 9 16 false true false true false false = false := by decide +kernel
private theorem c9 : checkT7 8 9 16 false true false true false true false = false := by decide +kernel
private theorem c10 : checkT7 8 9 16 false true false true false true true = false := by decide +kernel
private theorem c11 : checkT7 8 9 16 false true false true true false false = false := by decide +kernel
private theorem c12 : checkT7 8 9 16 false true false true true false true = false := by decide +kernel
private theorem c13 : checkT7 8 9 16 false true false true true true false = false := by decide +kernel
private theorem c14 : checkT7 8 9 16 false true false true true true true = false := by decide +kernel
private theorem c15 : checkT5 8 9 16 true false false false false = false := by decide +kernel
private theorem c16 : checkT6 8 9 16 true false false false true false = false := by decide +kernel
private theorem c17 : checkT7 8 9 16 true false false false true true false = false := by decide +kernel
private theorem c18 : checkT7 8 9 16 true false false false true true true = false := by decide +kernel
private theorem c19 : checkT6 8 9 16 true false false true false false = false := by decide +kernel
private theorem c20 : checkT7 8 9 16 true false false true false true false = false := by decide +kernel
private theorem c21 : checkT7 8 9 16 true false false true false true true = false := by decide +kernel
private theorem c22 : checkT7 8 9 16 true false false true true false false = false := by decide +kernel
private theorem c23 : checkT7 8 9 16 true false false true true false true = false := by decide +kernel
private theorem c24 : checkT7 8 9 16 true false false true true true false = false := by decide +kernel
private theorem c25 : checkT7 8 9 16 true false false true true true true = false := by decide +kernel
private theorem c26 : checkT7 8 9 16 true true false false false false false = false := by decide +kernel
private theorem c27 : checkT7 8 9 16 true true false false false false true = false := by decide +kernel
private theorem c28 : checkT7 8 9 16 true true false false false true false = false := by decide +kernel
private theorem c29 : checkT7 8 9 16 true true false false false true true = false := by decide +kernel
private theorem c30 : checkT7 8 9 16 true true false false true false false = false := by decide +kernel
private theorem c31 : checkT7 8 9 16 true true false false true false true = false := by decide +kernel
private theorem c32 : checkT7 8 9 16 true true false false true true false = false := by decide +kernel
private theorem c33 : checkT7 8 9 16 true true false false true true true = false := by decide +kernel
private theorem c34 : checkT7 8 9 16 true true false true false false false = false := by decide +kernel
private theorem c35 : checkT7 8 9 16 true true false true false false true = false := by decide +kernel
private theorem c36 : checkT7 8 9 16 true true false true false true false = false := by decide +kernel
private theorem c37 : checkT7 8 9 16 true true false true false true true = false := by decide +kernel
private theorem c38 : checkT7 8 9 16 true true false true true false false = false := by decide +kernel
private theorem c39 : checkT7 8 9 16 true true false true true false true = false := by decide +kernel
private theorem c40 : checkT7 8 9 16 true true false true true true false = false := by decide +kernel
private theorem c41 : checkT7 8 9 16 true true false true true true true = false := by decide +kernel
private theorem c42 : checkT4 8 12 10 false false false false = false := by decide +kernel
private theorem c43 : checkT4 8 12 10 false false false true = false := by decide +kernel
private theorem c44 : checkT4 8 12 10 false false true false = false := by decide +kernel
private theorem c45 : checkT5 8 12 10 false false true true false = false := by decide +kernel
private theorem c46 : checkT7 8 12 10 false false true true true false false = false := by decide +kernel
private theorem c47 : checkT7 8 12 10 false false true true true false true = false := by decide +kernel
private theorem c48 : checkT5 8 12 10 false true false false false = false := by decide +kernel
private theorem c49 : checkT5 8 12 10 false true false false true = false := by decide +kernel
private theorem c50 : checkT5 8 12 10 false true false true false = false := by decide +kernel
private theorem c51 : checkT7 8 12 10 false true false true true false false = false := by decide +kernel
private theorem c52 : checkT7 8 12 10 false true false true true false true = false := by decide +kernel
private theorem c53 : checkT5 8 12 10 false true true false false = false := by decide +kernel
private theorem c54 : checkT7 8 12 10 false true true false true false false = false := by decide +kernel
private theorem c55 : checkT7 8 12 10 false true true false true false true = false := by decide +kernel
private theorem c56 : checkT5 8 12 10 false true true true false = false := by decide +kernel
private theorem c57 : checkT7 8 12 10 false true true true true false false = false := by decide +kernel
private theorem c58 : checkT7 8 12 10 false true true true true false true = false := by decide +kernel
private theorem c59 : checkT5 8 12 10 true false false false false = false := by decide +kernel
private theorem c60 : checkT5 8 12 10 true false false false true = false := by decide +kernel
private theorem c61 : checkT5 8 12 10 true false false true false = false := by decide +kernel
private theorem c62 : checkT7 8 12 10 true false false true true false false = false := by decide +kernel
private theorem c63 : checkT7 8 12 10 true false false true true false true = false := by decide +kernel
private theorem c64 : checkT5 8 12 10 true false true false false = false := by decide +kernel
private theorem c65 : checkT7 8 12 10 true false true false true false false = false := by decide +kernel
private theorem c66 : checkT7 8 12 10 true false true false true false true = false := by decide +kernel
private theorem c67 : checkT7 8 12 10 true false true true false false false = false := by decide +kernel
private theorem c68 : checkT7 8 12 10 true false true true false false true = false := by decide +kernel
private theorem c69 : checkT7 8 12 10 true false true true true false false = false := by decide +kernel
private theorem c70 : checkT7 8 12 10 true false true true true false true = false := by decide +kernel
private theorem c71 : checkT7 8 12 10 true true false false false false false = false := by decide +kernel
private theorem c72 : checkT7 8 12 10 true true false false false false true = false := by decide +kernel
private theorem c73 : checkT7 8 12 10 true true false false true false false = false := by decide +kernel
private theorem c74 : checkT7 8 12 10 true true false false true false true = false := by decide +kernel
private theorem c75 : checkT7 8 12 10 true true false true false false false = false := by decide +kernel
private theorem c76 : checkT7 8 12 10 true true false true false false true = false := by decide +kernel
private theorem c77 : checkT7 8 12 10 true true false true true false false = false := by decide +kernel
private theorem c78 : checkT7 8 12 10 true true false true true false true = false := by decide +kernel
private theorem c79 : checkT7 8 12 10 true true true false false false false = false := by decide +kernel
private theorem c80 : checkT7 8 12 10 true true true false false false true = false := by decide +kernel
private theorem c81 : checkT7 8 12 10 true true true false true false false = false := by decide +kernel
private theorem c82 : checkT7 8 12 10 true true true false true false true = false := by decide +kernel
private theorem c83 : checkT7 8 12 10 true true true true false false false = false := by decide +kernel
private theorem c84 : checkT7 8 12 10 true true true true false false true = false := by decide +kernel
private theorem c85 : checkT7 8 12 10 true true true true true false false = false := by decide +kernel
private theorem c86 : checkT7 8 12 10 true true true true true false true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
  have ht_0 : checkT0 8 9 16 = false := (c0F rfl (c1F rfl (c2T rfl (c3F rfl c0 (c4F rfl c1 (c5F rfl c2 c3)))) (c2T rfl (c3F rfl (c4F rfl c4 (c5F rfl c5 (c6F rfl c6 c7))) (c4F rfl (c5F rfl c8 (c6F rfl c9 c10)) (c5F rfl (c6F rfl c11 c12) (c6F rfl c13 c14)))))) (c1F rfl (c2T rfl (c3F rfl (c4F rfl c15 (c5F rfl c16 (c6F rfl c17 c18))) (c4F rfl (c5F rfl c19 (c6F rfl c20 c21)) (c5F rfl (c6F rfl c22 c23) (c6F rfl c24 c25))))) (c2T rfl (c3F rfl (c4F rfl (c5F rfl (c6F rfl c26 c27) (c6F rfl c28 c29)) (c5F rfl (c6F rfl c30 c31) (c6F rfl c32 c33))) (c4F rfl (c5F rfl (c6F rfl c34 c35) (c6F rfl c36 c37)) (c5F rfl (c6F rfl c38 c39) (c6F rfl c40 c41)))))))
  have ht_1 : checkT0 8 12 10 = false := (c0F rfl (c1F rfl (c2F rfl (c3F rfl c42 c43) (c3F rfl c44 (c4F rfl c45 (c5T rfl (c6F rfl c46 c47))))) (c2F rfl (c3F rfl (c4F rfl c48 c49) (c4F rfl c50 (c5T rfl (c6F rfl c51 c52)))) (c3F rfl (c4F rfl c53 (c5T rfl (c6F rfl c54 c55))) (c4F rfl c56 (c5T rfl (c6F rfl c57 c58)))))) (c1F rfl (c2F rfl (c3F rfl (c4F rfl c59 c60) (c4F rfl c61 (c5T rfl (c6F rfl c62 c63)))) (c3F rfl (c4F rfl c64 (c5T rfl (c6F rfl c65 c66))) (c4F rfl (c5T rfl (c6F rfl c67 c68)) (c5T rfl (c6F rfl c69 c70))))) (c2F rfl (c3F rfl (c4F rfl (c5T rfl (c6F rfl c71 c72)) (c5T rfl (c6F rfl c73 c74))) (c4F rfl (c5T rfl (c6F rfl c75 c76)) (c5T rfl (c6F rfl c77 c78)))) (c3F rfl (c4F rfl (c5T rfl (c6F rfl c79 c80)) (c5T rfl (c6F rfl c81 c82))) (c4F rfl (c5T rfl (c6F rfl c83 c84)) (c5T rfl (c6F rfl c85 c86)))))))
  simp only [OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3, OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.subT3, List.all_cons, List.all_nil, Bool.and_true, checkTripleE0, ht_0, ht_1]
  rfl
