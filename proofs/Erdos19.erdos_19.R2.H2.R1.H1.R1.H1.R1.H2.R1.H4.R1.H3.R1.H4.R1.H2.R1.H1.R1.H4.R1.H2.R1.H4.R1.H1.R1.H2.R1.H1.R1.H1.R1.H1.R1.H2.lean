import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2 (80 decide+kernel calls). -/
open private checkTripleE0
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.subT2 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

open A0E0Decide

private theorem c0 : checkT1 0 8 16 false = false := by decide +kernel
private theorem c1 : checkT2 0 8 16 true false = false := by decide +kernel
private theorem c2 : checkT4 0 8 16 true true false false = false := by decide +kernel
private theorem c3 : checkT4 0 8 16 true true false true = false := by decide +kernel
private theorem c4 : checkT4 0 8 16 true true true false = false := by decide +kernel
private theorem c5 : checkT5 0 8 16 true true true true false = false := by decide +kernel
private theorem c6 : checkT6 0 8 16 true true true true true false = false := by decide +kernel
private theorem c7 : checkT6 0 8 16 true true true true true true = false := by decide +kernel
private theorem c8 : checkT2 0 9 10 false false = false := by decide +kernel
private theorem c9 : checkT4 0 9 10 false true false false = false := by decide +kernel
private theorem c10 : checkT5 0 9 10 false true false true false = false := by decide +kernel
private theorem c11 : checkT7 0 9 10 false true false true true false false = false := by decide +kernel
private theorem c12 : checkT7 0 9 10 false true false true true false true = false := by decide +kernel
private theorem c13 : checkT4 0 9 10 true false false false = false := by decide +kernel
private theorem c14 : checkT5 0 9 10 true false false true false = false := by decide +kernel
private theorem c15 : checkT7 0 9 10 true false false true true false false = false := by decide +kernel
private theorem c16 : checkT7 0 9 10 true false false true true false true = false := by decide +kernel
private theorem c17 : checkT5 0 9 10 true true false false false = false := by decide +kernel
private theorem c18 : checkT7 0 9 10 true true false false true false false = false := by decide +kernel
private theorem c19 : checkT7 0 9 10 true true false false true false true = false := by decide +kernel
private theorem c20 : checkT7 0 9 10 true true false true false false false = false := by decide +kernel
private theorem c21 : checkT7 0 9 10 true true false true false false true = false := by decide +kernel
private theorem c22 : checkT7 0 9 10 true true false true true false false = false := by decide +kernel
private theorem c23 : checkT7 0 9 10 true true false true true false true = false := by decide +kernel
private theorem c24 : checkT2 0 12 10 false false = false := by decide +kernel
private theorem c25 : checkT4 0 12 10 false true false false = false := by decide +kernel
private theorem c26 : checkT4 0 12 10 false true false true = false := by decide +kernel
private theorem c27 : checkT4 0 12 10 false true true false = false := by decide +kernel
private theorem c28 : checkT5 0 12 10 false true true true false = false := by decide +kernel
private theorem c29 : checkT5 0 12 10 false true true true true = false := by decide +kernel
private theorem c30 : checkT4 0 12 10 true false false false = false := by decide +kernel
private theorem c31 : checkT4 0 12 10 true false false true = false := by decide +kernel
private theorem c32 : checkT4 0 12 10 true false true false = false := by decide +kernel
private theorem c33 : checkT5 0 12 10 true false true true false = false := by decide +kernel
private theorem c34 : checkT7 0 12 10 true false true true true false false = false := by decide +kernel
private theorem c35 : checkT7 0 12 10 true false true true true false true = false := by decide +kernel
private theorem c36 : checkT5 0 12 10 true true false false false = false := by decide +kernel
private theorem c37 : checkT5 0 12 10 true true false false true = false := by decide +kernel
private theorem c38 : checkT5 0 12 10 true true false true false = false := by decide +kernel
private theorem c39 : checkT7 0 12 10 true true false true true false false = false := by decide +kernel
private theorem c40 : checkT7 0 12 10 true true false true true false true = false := by decide +kernel
private theorem c41 : checkT5 0 12 10 true true true false false = false := by decide +kernel
private theorem c42 : checkT7 0 12 10 true true true false true false false = false := by decide +kernel
private theorem c43 : checkT7 0 12 10 true true true false true false true = false := by decide +kernel
private theorem c44 : checkT5 0 12 10 true true true true false = false := by decide +kernel
private theorem c45 : checkT7 0 12 10 true true true true true false false = false := by decide +kernel
private theorem c46 : checkT7 0 12 10 true true true true true false true = false := by decide +kernel
private theorem c47 : checkT0 0 13 19 = false := by decide +kernel
private theorem c48 : checkT5 2 1 9 false false false false false = false := by decide +kernel
private theorem c49 : checkT5 2 1 9 false false false false true = false := by decide +kernel
private theorem c50 : checkT5 2 1 9 false false false true false = false := by decide +kernel
private theorem c51 : checkT6 2 1 9 false false false true true false = false := by decide +kernel
private theorem c52 : checkT6 2 1 9 false false false true true true = false := by decide +kernel
private theorem c53 : checkT5 2 1 9 false true false false false = false := by decide +kernel
private theorem c54 : checkT6 2 1 9 false true false false true false = false := by decide +kernel
private theorem c55 : checkT6 2 1 9 false true false false true true = false := by decide +kernel
private theorem c56 : checkT6 2 1 9 false true false true false false = false := by decide +kernel
private theorem c57 : checkT6 2 1 9 false true false true false true = false := by decide +kernel
private theorem c58 : checkT6 2 1 9 false true false true true false = false := by decide +kernel
private theorem c59 : checkT7 2 1 9 false true false true true true false = false := by decide +kernel
private theorem c60 : checkT7 2 1 9 false true false true true true true = false := by decide +kernel
private theorem c61 : checkT5 2 1 9 true false false false false = false := by decide +kernel
private theorem c62 : checkT6 2 1 9 true false false false true false = false := by decide +kernel
private theorem c63 : checkT6 2 1 9 true false false false true true = false := by decide +kernel
private theorem c64 : checkT6 2 1 9 true false false true false false = false := by decide +kernel
private theorem c65 : checkT6 2 1 9 true false false true false true = false := by decide +kernel
private theorem c66 : checkT6 2 1 9 true false false true true false = false := by decide +kernel
private theorem c67 : checkT7 2 1 9 true false false true true true false = false := by decide +kernel
private theorem c68 : checkT7 2 1 9 true false false true true true true = false := by decide +kernel
private theorem c69 : checkT5 2 1 9 true true false false false = false := by decide +kernel
private theorem c70 : checkT6 2 1 9 true true false false true false = false := by decide +kernel
private theorem c71 : checkT7 2 1 9 true true false false true true false = false := by decide +kernel
private theorem c72 : checkT7 2 1 9 true true false false true true true = false := by decide +kernel
private theorem c73 : checkT6 2 1 9 true true false true false false = false := by decide +kernel
private theorem c74 : checkT7 2 1 9 true true false true false true false = false := by decide +kernel
private theorem c75 : checkT7 2 1 9 true true false true false true true = false := by decide +kernel
private theorem c76 : checkT7 2 1 9 true true false true true false false = false := by decide +kernel
private theorem c77 : checkT7 2 1 9 true true false true true false true = false := by decide +kernel
private theorem c78 : checkT7 2 1 9 true true false true true true false = false := by decide +kernel
private theorem c79 : checkT7 2 1 9 true true false true true true true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  have ht_0 : checkT0 0 8 16 = false := (c0F rfl c0 (c1F rfl c1 (c2F rfl (c3F rfl c2 c3) (c3F rfl c4 (c4F rfl c5 (c5F rfl c6 c7))))))
  have ht_1 : checkT0 0 9 10 = false := (c0F rfl (c1F rfl c8 (c2T rfl (c3F rfl c9 (c4F rfl c10 (c5T rfl (c6F rfl c11 c12)))))) (c1F rfl (c2T rfl (c3F rfl c13 (c4F rfl c14 (c5T rfl (c6F rfl c15 c16))))) (c2T rfl (c3F rfl (c4F rfl c17 (c5T rfl (c6F rfl c18 c19))) (c4F rfl (c5T rfl (c6F rfl c20 c21)) (c5T rfl (c6F rfl c22 c23)))))))
  have ht_2 : checkT0 0 12 10 = false := (c0F rfl (c1F rfl c24 (c2F rfl (c3F rfl c25 c26) (c3F rfl c27 (c4F rfl c28 c29)))) (c1F rfl (c2F rfl (c3F rfl c30 c31) (c3F rfl c32 (c4F rfl c33 (c5T rfl (c6F rfl c34 c35))))) (c2F rfl (c3F rfl (c4F rfl c36 c37) (c4F rfl c38 (c5T rfl (c6F rfl c39 c40)))) (c3F rfl (c4F rfl c41 (c5T rfl (c6F rfl c42 c43))) (c4F rfl c44 (c5T rfl (c6F rfl c45 c46)))))))
  have ht_3 : checkT0 0 13 19 = false := c47
  have ht_4 : checkT0 2 1 9 = false := (c0F rfl (c1F rfl (c2T rfl (c3F rfl (c4F rfl c48 c49) (c4F rfl c50 (c5F rfl c51 c52)))) (c2T rfl (c3F rfl (c4F rfl c53 (c5F rfl c54 c55)) (c4F rfl (c5F rfl c56 c57) (c5F rfl c58 (c6F rfl c59 c60)))))) (c1F rfl (c2T rfl (c3F rfl (c4F rfl c61 (c5F rfl c62 c63)) (c4F rfl (c5F rfl c64 c65) (c5F rfl c66 (c6F rfl c67 c68))))) (c2T rfl (c3F rfl (c4F rfl c69 (c5F rfl c70 (c6F rfl c71 c72))) (c4F rfl (c5F rfl c73 (c6F rfl c74 c75)) (c5F rfl (c6F rfl c76 c77) (c6F rfl c78 c79)))))))
  simp only [OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2, OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.subT2, List.all_cons, List.all_nil, Bool.and_true, checkTripleE0, ht_0, ht_1, ht_2, ht_3, ht_4]
  rfl
