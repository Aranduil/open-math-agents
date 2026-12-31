import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1 (82 decide+kernel calls). -/
open private checkTripleE0
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.subT1 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

open A0E0Decide

private theorem c0 : checkT2 0 0 3 false false = false := by decide +kernel
private theorem c1 : checkT3 0 0 3 false true false = false := by decide +kernel
private theorem c2 : checkT4 0 0 3 false true true false = false := by decide +kernel
private theorem c3 : checkT5 0 0 3 false true true true false = false := by decide +kernel
private theorem c4 : checkT5 0 0 3 false true true true true = false := by decide +kernel
private theorem c5 : checkT2 0 1 1 false false = false := by decide +kernel
private theorem c6 : checkT2 0 1 1 false true = false := by decide +kernel
private theorem c7 : checkT2 0 1 1 true false = false := by decide +kernel
private theorem c8 : checkT3 0 1 1 true true false = false := by decide +kernel
private theorem c9 : checkT3 0 1 1 true true true = false := by decide +kernel
private theorem c10 : checkT2 0 1 9 false false = false := by decide +kernel
private theorem c11 : checkT4 0 1 9 false true false false = false := by decide +kernel
private theorem c12 : checkT4 0 1 9 false true false true = false := by decide +kernel
private theorem c13 : checkT4 0 1 9 true false false false = false := by decide +kernel
private theorem c14 : checkT4 0 1 9 true false false true = false := by decide +kernel
private theorem c15 : checkT4 0 1 9 true true false false = false := by decide +kernel
private theorem c16 : checkT5 0 1 9 true true false true false = false := by decide +kernel
private theorem c17 : checkT5 0 1 9 true true false true true = false := by decide +kernel
private theorem c18 : checkT3 0 4 3 false false false = false := by decide +kernel
private theorem c19 : checkT4 0 4 3 false false true false = false := by decide +kernel
private theorem c20 : checkT5 0 4 3 false false true true false = false := by decide +kernel
private theorem c21 : checkT6 0 4 3 false false true true true false = false := by decide +kernel
private theorem c22 : checkT7 0 4 3 false false true true true true false = false := by decide +kernel
private theorem c23 : checkT7 0 4 3 false false true true true true true = false := by decide +kernel
private theorem c24 : checkT4 0 4 3 false true false false = false := by decide +kernel
private theorem c25 : checkT5 0 4 3 false true false true false = false := by decide +kernel
private theorem c26 : checkT6 0 4 3 false true false true true false = false := by decide +kernel
private theorem c27 : checkT7 0 4 3 false true false true true true false = false := by decide +kernel
private theorem c28 : checkT7 0 4 3 false true false true true true true = false := by decide +kernel
private theorem c29 : checkT5 0 4 3 false true true false false = false := by decide +kernel
private theorem c30 : checkT6 0 4 3 false true true false true false = false := by decide +kernel
private theorem c31 : checkT7 0 4 3 false true true false true true false = false := by decide +kernel
private theorem c32 : checkT7 0 4 3 false true true false true true true = false := by decide +kernel
private theorem c33 : checkT6 0 4 3 false true true true false false = false := by decide +kernel
private theorem c34 : checkT7 0 4 3 false true true true false true false = false := by decide +kernel
private theorem c35 : checkT7 0 4 3 false true true true false true true = false := by decide +kernel
private theorem c36 : checkT7 0 4 3 false true true true true false false = false := by decide +kernel
private theorem c37 : checkT7 0 4 3 false true true true true false true = false := by decide +kernel
private theorem c38 : checkT7 0 4 3 false true true true true true false = false := by decide +kernel
private theorem c39 : checkT7 0 4 3 false true true true true true true = false := by decide +kernel
private theorem c40 : checkT2 0 4 11 false false = false := by decide +kernel
private theorem c41 : checkT4 0 4 11 false true false false = false := by decide +kernel
private theorem c42 : checkT5 0 4 11 false true false true false = false := by decide +kernel
private theorem c43 : checkT7 0 4 11 false true false true true false false = false := by decide +kernel
private theorem c44 : checkT7 0 4 11 false true false true true false true = false := by decide +kernel
private theorem c45 : checkT3 0 5 10 false false false = false := by decide +kernel
private theorem c46 : checkT4 0 5 10 false false true false = false := by decide +kernel
private theorem c47 : checkT5 0 5 10 false false true true false = false := by decide +kernel
private theorem c48 : checkT7 0 5 10 false false true true true false false = false := by decide +kernel
private theorem c49 : checkT7 0 5 10 false false true true true false true = false := by decide +kernel
private theorem c50 : checkT4 0 5 10 true false false false = false := by decide +kernel
private theorem c51 : checkT5 0 5 10 true false false true false = false := by decide +kernel
private theorem c52 : checkT7 0 5 10 true false false true true false false = false := by decide +kernel
private theorem c53 : checkT7 0 5 10 true false false true true false true = false := by decide +kernel
private theorem c54 : checkT5 0 5 10 true false true false false = false := by decide +kernel
private theorem c55 : checkT7 0 5 10 true false true false true false false = false := by decide +kernel
private theorem c56 : checkT7 0 5 10 true false true false true false true = false := by decide +kernel
private theorem c57 : checkT7 0 5 10 true false true true false false false = false := by decide +kernel
private theorem c58 : checkT7 0 5 10 true false true true false false true = false := by decide +kernel
private theorem c59 : checkT7 0 5 10 true false true true true false false = false := by decide +kernel
private theorem c60 : checkT7 0 5 10 true false true true true false true = false := by decide +kernel
private theorem c61 : checkT2 0 8 10 false false = false := by decide +kernel
private theorem c62 : checkT3 0 8 10 false true false = false := by decide +kernel
private theorem c63 : checkT4 0 8 10 false true true false = false := by decide +kernel
private theorem c64 : checkT5 0 8 10 false true true true false = false := by decide +kernel
private theorem c65 : checkT5 0 8 10 false true true true true = false := by decide +kernel
private theorem c66 : checkT3 0 8 10 true false false = false := by decide +kernel
private theorem c67 : checkT4 0 8 10 true false true false = false := by decide +kernel
private theorem c68 : checkT5 0 8 10 true false true true false = false := by decide +kernel
private theorem c69 : checkT7 0 8 10 true false true true true false false = false := by decide +kernel
private theorem c70 : checkT7 0 8 10 true false true true true false true = false := by decide +kernel
private theorem c71 : checkT5 0 8 10 true true false false false = false := by decide +kernel
private theorem c72 : checkT5 0 8 10 true true false false true = false := by decide +kernel
private theorem c73 : checkT5 0 8 10 true true false true false = false := by decide +kernel
private theorem c74 : checkT7 0 8 10 true true false true true false false = false := by decide +kernel
private theorem c75 : checkT7 0 8 10 true true false true true false true = false := by decide +kernel
private theorem c76 : checkT5 0 8 10 true true true false false = false := by decide +kernel
private theorem c77 : checkT7 0 8 10 true true true false true false false = false := by decide +kernel
private theorem c78 : checkT7 0 8 10 true true true false true false true = false := by decide +kernel
private theorem c79 : checkT5 0 8 10 true true true true false = false := by decide +kernel
private theorem c80 : checkT7 0 8 10 true true true true true false false = false := by decide +kernel
private theorem c81 : checkT7 0 8 10 true true true true true false true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  have ht_0 : checkT0 0 0 3 = false := (c0T rfl (c1F rfl c0 (c2F rfl c1 (c3F rfl c2 (c4F rfl c3 c4)))))
  have ht_1 : checkT0 0 1 1 = false := (c0F rfl (c1F rfl c5 c6) (c1F rfl c7 (c2F rfl c8 c9)))
  have ht_2 : checkT0 0 1 9 = false := (c0F rfl (c1F rfl c10 (c2T rfl (c3F rfl c11 c12))) (c1F rfl (c2T rfl (c3F rfl c13 c14)) (c2T rfl (c3F rfl c15 (c4F rfl c16 c17)))))
  have ht_3 : checkT0 0 4 3 = false := (c0T rfl (c1F rfl (c2F rfl c18 (c3F rfl c19 (c4F rfl c20 (c5F rfl c21 (c6F rfl c22 c23))))) (c2F rfl (c3F rfl c24 (c4F rfl c25 (c5F rfl c26 (c6F rfl c27 c28)))) (c3F rfl (c4F rfl c29 (c5F rfl c30 (c6F rfl c31 c32))) (c4F rfl (c5F rfl c33 (c6F rfl c34 c35)) (c5F rfl (c6F rfl c36 c37) (c6F rfl c38 c39)))))))
  have ht_4 : checkT0 0 4 11 = false := (c0T rfl (c1F rfl c40 (c2T rfl (c3F rfl c41 (c4F rfl c42 (c5T rfl (c6F rfl c43 c44)))))))
  have ht_5 : checkT0 0 5 10 = false := (c0F rfl (c1T rfl (c2F rfl c45 (c3F rfl c46 (c4F rfl c47 (c5T rfl (c6F rfl c48 c49)))))) (c1T rfl (c2F rfl (c3F rfl c50 (c4F rfl c51 (c5T rfl (c6F rfl c52 c53)))) (c3F rfl (c4F rfl c54 (c5T rfl (c6F rfl c55 c56))) (c4F rfl (c5T rfl (c6F rfl c57 c58)) (c5T rfl (c6F rfl c59 c60)))))))
  have ht_6 : checkT0 0 8 10 = false := (c0F rfl (c1F rfl c61 (c2F rfl c62 (c3F rfl c63 (c4F rfl c64 c65)))) (c1F rfl (c2F rfl c66 (c3F rfl c67 (c4F rfl c68 (c5T rfl (c6F rfl c69 c70))))) (c2F rfl (c3F rfl (c4F rfl c71 c72) (c4F rfl c73 (c5T rfl (c6F rfl c74 c75)))) (c3F rfl (c4F rfl c76 (c5T rfl (c6F rfl c77 c78))) (c4F rfl c79 (c5T rfl (c6F rfl c80 c81)))))))
  simp only [OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1, OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.subT1, List.all_cons, List.all_nil, Bool.and_true, checkTripleE0, ht_0, ht_1, ht_2, ht_3, ht_4, ht_5, ht_6]
  rfl
