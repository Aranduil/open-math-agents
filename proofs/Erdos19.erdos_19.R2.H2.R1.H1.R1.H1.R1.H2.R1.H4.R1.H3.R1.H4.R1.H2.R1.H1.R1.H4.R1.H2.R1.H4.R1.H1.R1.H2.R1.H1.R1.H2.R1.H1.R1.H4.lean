import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H4 (92 decide+kernel calls). -/
open private checkTripleE0
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.subT4 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

open A0E0Decide

private theorem c0 : checkT5 2 5 8 false false false false false = false := by decide +kernel
private theorem c1 : checkT5 2 5 8 false false false false true = false := by decide +kernel
private theorem c2 : checkT5 2 5 8 false false false true false = false := by decide +kernel
private theorem c3 : checkT6 2 5 8 false false false true true false = false := by decide +kernel
private theorem c4 : checkT7 2 5 8 false false false true true true false = false := by decide +kernel
private theorem c5 : checkT7 2 5 8 false false false true true true true = false := by decide +kernel
private theorem c6 : checkT5 2 5 8 false false true false false = false := by decide +kernel
private theorem c7 : checkT6 2 5 8 false false true false true false = false := by decide +kernel
private theorem c8 : checkT6 2 5 8 false false true false true true = false := by decide +kernel
private theorem c9 : checkT6 2 5 8 false false true true false false = false := by decide +kernel
private theorem c10 : checkT7 2 5 8 false false true true false true false = false := by decide +kernel
private theorem c11 : checkT7 2 5 8 false false true true false true true = false := by decide +kernel
private theorem c12 : checkT7 2 5 8 false false true true true false false = false := by decide +kernel
private theorem c13 : checkT7 2 5 8 false false true true true false true = false := by decide +kernel
private theorem c14 : checkT7 2 5 8 false false true true true true false = false := by decide +kernel
private theorem c15 : checkT7 2 5 8 false false true true true true true = false := by decide +kernel
private theorem c16 : checkT5 2 5 8 true false false false false = false := by decide +kernel
private theorem c17 : checkT6 2 5 8 true false false false true false = false := by decide +kernel
private theorem c18 : checkT7 2 5 8 true false false false true true false = false := by decide +kernel
private theorem c19 : checkT7 2 5 8 true false false false true true true = false := by decide +kernel
private theorem c20 : checkT6 2 5 8 true false false true false false = false := by decide +kernel
private theorem c21 : checkT7 2 5 8 true false false true false true false = false := by decide +kernel
private theorem c22 : checkT7 2 5 8 true false false true false true true = false := by decide +kernel
private theorem c23 : checkT7 2 5 8 true false false true true false false = false := by decide +kernel
private theorem c24 : checkT7 2 5 8 true false false true true false true = false := by decide +kernel
private theorem c25 : checkT7 2 5 8 true false false true true true false = false := by decide +kernel
private theorem c26 : checkT7 2 5 8 true false false true true true true = false := by decide +kernel
private theorem c27 : checkT6 2 5 8 true false true false false false = false := by decide +kernel
private theorem c28 : checkT7 2 5 8 true false true false false true false = false := by decide +kernel
private theorem c29 : checkT7 2 5 8 true false true false false true true = false := by decide +kernel
private theorem c30 : checkT7 2 5 8 true false true false true false false = false := by decide +kernel
private theorem c31 : checkT7 2 5 8 true false true false true false true = false := by decide +kernel
private theorem c32 : checkT7 2 5 8 true false true false true true false = false := by decide +kernel
private theorem c33 : checkT7 2 5 8 true false true false true true true = false := by decide +kernel
private theorem c34 : checkT7 2 5 8 true false true true false false false = false := by decide +kernel
private theorem c35 : checkT7 2 5 8 true false true true false false true = false := by decide +kernel
private theorem c36 : checkT7 2 5 8 true false true true false true false = false := by decide +kernel
private theorem c37 : checkT7 2 5 8 true false true true false true true = false := by decide +kernel
private theorem c38 : checkT7 2 5 8 true false true true true false false = false := by decide +kernel
private theorem c39 : checkT7 2 5 8 true false true true true false true = false := by decide +kernel
private theorem c40 : checkT7 2 5 8 true false true true true true false = false := by decide +kernel
private theorem c41 : checkT7 2 5 8 true false true true true true true = false := by decide +kernel
private theorem c42 : checkT3 2 8 2 false false false = false := by decide +kernel
private theorem c43 : checkT3 2 8 2 false false true = false := by decide +kernel
private theorem c44 : checkT4 2 8 2 false true false false = false := by decide +kernel
private theorem c45 : checkT4 2 8 2 false true false true = false := by decide +kernel
private theorem c46 : checkT4 2 8 2 false true true false = false := by decide +kernel
private theorem c47 : checkT5 2 8 2 false true true true false = false := by decide +kernel
private theorem c48 : checkT5 2 8 2 false true true true true = false := by decide +kernel
private theorem c49 : checkT3 2 8 2 true false false = false := by decide +kernel
private theorem c50 : checkT4 2 8 2 true false true false = false := by decide +kernel
private theorem c51 : checkT5 2 8 2 true false true true false = false := by decide +kernel
private theorem c52 : checkT5 2 8 2 true false true true true = false := by decide +kernel
private theorem c53 : checkT4 2 8 2 true true false false = false := by decide +kernel
private theorem c54 : checkT5 2 8 2 true true false true false = false := by decide +kernel
private theorem c55 : checkT5 2 8 2 true true false true true = false := by decide +kernel
private theorem c56 : checkT5 2 8 2 true true true false false = false := by decide +kernel
private theorem c57 : checkT5 2 8 2 true true true false true = false := by decide +kernel
private theorem c58 : checkT5 2 8 2 true true true true false = false := by decide +kernel
private theorem c59 : checkT6 2 8 2 true true true true true false = false := by decide +kernel
private theorem c60 : checkT6 2 8 2 true true true true true true = false := by decide +kernel
private theorem c61 : checkT3 2 8 10 false false false = false := by decide +kernel
private theorem c62 : checkT4 2 8 10 false false true false = false := by decide +kernel
private theorem c63 : checkT5 2 8 10 false false true true false = false := by decide +kernel
private theorem c64 : checkT5 2 8 10 false false true true true = false := by decide +kernel
private theorem c65 : checkT4 2 8 10 false true false false = false := by decide +kernel
private theorem c66 : checkT5 2 8 10 false true false true false = false := by decide +kernel
private theorem c67 : checkT5 2 8 10 false true false true true = false := by decide +kernel
private theorem c68 : checkT5 2 8 10 false true true false false = false := by decide +kernel
private theorem c69 : checkT5 2 8 10 false true true false true = false := by decide +kernel
private theorem c70 : checkT5 2 8 10 false true true true false = false := by decide +kernel
private theorem c71 : checkT7 2 8 10 false true true true true false false = false := by decide +kernel
private theorem c72 : checkT7 2 8 10 false true true true true false true = false := by decide +kernel
private theorem c73 : checkT4 2 8 10 true false false false = false := by decide +kernel
private theorem c74 : checkT5 2 8 10 true false false true false = false := by decide +kernel
private theorem c75 : checkT5 2 8 10 true false false true true = false := by decide +kernel
private theorem c76 : checkT4 2 8 10 true false true false = false := by decide +kernel
private theorem c77 : checkT5 2 8 10 true false true true false = false := by decide +kernel
private theorem c78 : checkT7 2 8 10 true false true true true false false = false := by decide +kernel
private theorem c79 : checkT7 2 8 10 true false true true true false true = false := by decide +kernel
private theorem c80 : checkT5 2 8 10 true true false false false = false := by decide +kernel
private theorem c81 : checkT5 2 8 10 true true false false true = false := by decide +kernel
private theorem c82 : checkT5 2 8 10 true true false true false = false := by decide +kernel
private theorem c83 : checkT7 2 8 10 true true false true true false false = false := by decide +kernel
private theorem c84 : checkT7 2 8 10 true true false true true false true = false := by decide +kernel
private theorem c85 : checkT5 2 8 10 true true true false false = false := by decide +kernel
private theorem c86 : checkT7 2 8 10 true true true false true false false = false := by decide +kernel
private theorem c87 : checkT7 2 8 10 true true true false true false true = false := by decide +kernel
private theorem c88 : checkT7 2 8 10 true true true true false false false = false := by decide +kernel
private theorem c89 : checkT7 2 8 10 true true true true false false true = false := by decide +kernel
private theorem c90 : checkT7 2 8 10 true true true true true false false = false := by decide +kernel
private theorem c91 : checkT7 2 8 10 true true true true true false true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
  have ht_0 : checkT0 2 5 8 = false := (c0F rfl (c1T rfl (c2F rfl (c3F rfl (c4F rfl c0 c1) (c4F rfl c2 (c5F rfl c3 (c6F rfl c4 c5)))) (c3F rfl (c4F rfl c6 (c5F rfl c7 c8)) (c4F rfl (c5F rfl c9 (c6F rfl c10 c11)) (c5F rfl (c6F rfl c12 c13) (c6F rfl c14 c15)))))) (c1T rfl (c2F rfl (c3F rfl (c4F rfl c16 (c5F rfl c17 (c6F rfl c18 c19))) (c4F rfl (c5F rfl c20 (c6F rfl c21 c22)) (c5F rfl (c6F rfl c23 c24) (c6F rfl c25 c26)))) (c3F rfl (c4F rfl (c5F rfl c27 (c6F rfl c28 c29)) (c5F rfl (c6F rfl c30 c31) (c6F rfl c32 c33))) (c4F rfl (c5F rfl (c6F rfl c34 c35) (c6F rfl c36 c37)) (c5F rfl (c6F rfl c38 c39) (c6F rfl c40 c41)))))))
  have ht_1 : checkT0 2 8 2 = false := (c0F rfl (c1F rfl (c2F rfl c42 c43) (c2F rfl (c3F rfl c44 c45) (c3F rfl c46 (c4F rfl c47 c48)))) (c1F rfl (c2F rfl c49 (c3F rfl c50 (c4F rfl c51 c52))) (c2F rfl (c3F rfl c53 (c4F rfl c54 c55)) (c3F rfl (c4F rfl c56 c57) (c4F rfl c58 (c5F rfl c59 c60))))))
  have ht_2 : checkT0 2 8 10 = false := (c0F rfl (c1F rfl (c2F rfl c61 (c3F rfl c62 (c4F rfl c63 c64))) (c2F rfl (c3F rfl c65 (c4F rfl c66 c67)) (c3F rfl (c4F rfl c68 c69) (c4F rfl c70 (c5T rfl (c6F rfl c71 c72)))))) (c1F rfl (c2F rfl (c3F rfl c73 (c4F rfl c74 c75)) (c3F rfl c76 (c4F rfl c77 (c5T rfl (c6F rfl c78 c79))))) (c2F rfl (c3F rfl (c4F rfl c80 c81) (c4F rfl c82 (c5T rfl (c6F rfl c83 c84)))) (c3F rfl (c4F rfl c85 (c5T rfl (c6F rfl c86 c87))) (c4F rfl (c5T rfl (c6F rfl c88 c89)) (c5T rfl (c6F rfl c90 c91)))))))
  simp only [OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4, OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.subT4, List.all_cons, List.all_nil, Bool.and_true, checkTripleE0, ht_0, ht_1, ht_2]
  rfl
