import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2 (74 decide+kernel calls). -/
open private checkTripleE0
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.subT2 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

open A0E0Decide

private theorem c0 : checkT2 0 8 18 false false = false := by decide +kernel
private theorem c1 : checkT3 0 8 18 false true false = false := by decide +kernel
private theorem c2 : checkT4 0 8 18 false true true false = false := by decide +kernel
private theorem c3 : checkT4 0 8 18 false true true true = false := by decide +kernel
private theorem c4 : checkT3 0 8 18 true false false = false := by decide +kernel
private theorem c5 : checkT4 0 8 18 true false true false = false := by decide +kernel
private theorem c6 : checkT4 0 8 18 true false true true = false := by decide +kernel
private theorem c7 : checkT4 0 8 18 true true false false = false := by decide +kernel
private theorem c8 : checkT5 0 8 18 true true false true false = false := by decide +kernel
private theorem c9 : checkT6 0 8 18 true true false true true false = false := by decide +kernel
private theorem c10 : checkT6 0 8 18 true true false true true true = false := by decide +kernel
private theorem c11 : checkT5 0 8 18 true true true false false = false := by decide +kernel
private theorem c12 : checkT6 0 8 18 true true true false true false = false := by decide +kernel
private theorem c13 : checkT6 0 8 18 true true true false true true = false := by decide +kernel
private theorem c14 : checkT5 0 8 18 true true true true false = false := by decide +kernel
private theorem c15 : checkT6 0 8 18 true true true true true false = false := by decide +kernel
private theorem c16 : checkT6 0 8 18 true true true true true true = false := by decide +kernel
private theorem c17 : checkT2 0 9 18 false false = false := by decide +kernel
private theorem c18 : checkT4 0 9 18 false true false false = false := by decide +kernel
private theorem c19 : checkT5 0 9 18 false true false true false = false := by decide +kernel
private theorem c20 : checkT6 0 9 18 false true false true true false = false := by decide +kernel
private theorem c21 : checkT6 0 9 18 false true false true true true = false := by decide +kernel
private theorem c22 : checkT4 0 9 18 true false false false = false := by decide +kernel
private theorem c23 : checkT5 0 9 18 true false false true false = false := by decide +kernel
private theorem c24 : checkT6 0 9 18 true false false true true false = false := by decide +kernel
private theorem c25 : checkT6 0 9 18 true false false true true true = false := by decide +kernel
private theorem c26 : checkT5 0 9 18 true true false false false = false := by decide +kernel
private theorem c27 : checkT6 0 9 18 true true false false true false = false := by decide +kernel
private theorem c28 : checkT7 0 9 18 true true false false true true false = false := by decide +kernel
private theorem c29 : checkT6 0 9 18 true true false true false false = false := by decide +kernel
private theorem c30 : checkT6 0 9 18 true true false true false true = false := by decide +kernel
private theorem c31 : checkT7 0 9 18 true true false true true false false = false := by decide +kernel
private theorem c32 : checkT7 0 9 18 true true false true true true false = false := by decide +kernel
private theorem c33 : checkT2 0 12 18 false false = false := by decide +kernel
private theorem c34 : checkT3 0 12 18 false true false = false := by decide +kernel
private theorem c35 : checkT4 0 12 18 false true true false = false := by decide +kernel
private theorem c36 : checkT4 0 12 18 false true true true = false := by decide +kernel
private theorem c37 : checkT3 0 12 18 true false false = false := by decide +kernel
private theorem c38 : checkT4 0 12 18 true false true false = false := by decide +kernel
private theorem c39 : checkT4 0 12 18 true false true true = false := by decide +kernel
private theorem c40 : checkT5 0 12 18 true true false false false = false := by decide +kernel
private theorem c41 : checkT5 0 12 18 true true false false true = false := by decide +kernel
private theorem c42 : checkT5 0 12 18 true true false true false = false := by decide +kernel
private theorem c43 : checkT6 0 12 18 true true false true true false = false := by decide +kernel
private theorem c44 : checkT6 0 12 18 true true false true true true = false := by decide +kernel
private theorem c45 : checkT5 0 12 18 true true true false false = false := by decide +kernel
private theorem c46 : checkT6 0 12 18 true true true false true false = false := by decide +kernel
private theorem c47 : checkT6 0 12 18 true true true false true true = false := by decide +kernel
private theorem c48 : checkT5 0 12 18 true true true true false = false := by decide +kernel
private theorem c49 : checkT6 0 12 18 true true true true true false = false := by decide +kernel
private theorem c50 : checkT6 0 12 18 true true true true true true = false := by decide +kernel
private theorem c51 : checkT4 2 1 3 false false false false = false := by decide +kernel
private theorem c52 : checkT5 2 1 3 false false false true false = false := by decide +kernel
private theorem c53 : checkT5 2 1 3 false false false true true = false := by decide +kernel
private theorem c54 : checkT5 2 1 3 false false true false false = false := by decide +kernel
private theorem c55 : checkT5 2 1 3 false false true false true = false := by decide +kernel
private theorem c56 : checkT6 2 1 3 false false true true false false = false := by decide +kernel
private theorem c57 : checkT6 2 1 3 false false true true false true = false := by decide +kernel
private theorem c58 : checkT6 2 1 3 false false true true true false = false := by decide +kernel
private theorem c59 : checkT7 2 1 3 false false true true true true false = false := by decide +kernel
private theorem c60 : checkT7 2 1 3 false false true true true true true = false := by decide +kernel
private theorem c61 : checkT4 2 1 3 false true false false = false := by decide +kernel
private theorem c62 : checkT5 2 1 3 false true false true false = false := by decide +kernel
private theorem c63 : checkT6 2 1 3 false true false true true false = false := by decide +kernel
private theorem c64 : checkT6 2 1 3 false true false true true true = false := by decide +kernel
private theorem c65 : checkT5 2 1 3 false true true false false = false := by decide +kernel
private theorem c66 : checkT6 2 1 3 false true true false true false = false := by decide +kernel
private theorem c67 : checkT6 2 1 3 false true true false true true = false := by decide +kernel
private theorem c68 : checkT6 2 1 3 false true true true false false = false := by decide +kernel
private theorem c69 : checkT7 2 1 3 false true true true false true false = false := by decide +kernel
private theorem c70 : checkT7 2 1 3 false true true true false true true = false := by decide +kernel
private theorem c71 : checkT6 2 1 3 false true true true true false = false := by decide +kernel
private theorem c72 : checkT7 2 1 3 false true true true true true false = false := by decide +kernel
private theorem c73 : checkT7 2 1 3 false true true true true true true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  have ht_0 : checkT0 0 8 18 = false := (c0F rfl (c1F rfl c0 (c2F rfl c1 (c3F rfl c2 c3))) (c1F rfl (c2F rfl c4 (c3F rfl c5 c6)) (c2F rfl (c3F rfl c7 (c4F rfl c8 (c5F rfl c9 c10))) (c3F rfl (c4F rfl c11 (c5F rfl c12 c13)) (c4F rfl c14 (c5F rfl c15 c16))))))
  have ht_1 : checkT0 0 9 18 = false := (c0F rfl (c1F rfl c17 (c2T rfl (c3F rfl c18 (c4F rfl c19 (c5F rfl c20 c21))))) (c1F rfl (c2T rfl (c3F rfl c22 (c4F rfl c23 (c5F rfl c24 c25)))) (c2T rfl (c3F rfl (c4F rfl c26 (c5F rfl c27 (c6T rfl c28))) (c4F rfl (c5F rfl c29 c30) (c5F rfl (c6T rfl c31) (c6T rfl c32)))))))
  have ht_2 : checkT0 0 12 18 = false := (c0F rfl (c1F rfl c33 (c2F rfl c34 (c3F rfl c35 c36))) (c1F rfl (c2F rfl c37 (c3F rfl c38 c39)) (c2F rfl (c3F rfl (c4F rfl c40 c41) (c4F rfl c42 (c5F rfl c43 c44))) (c3F rfl (c4F rfl c45 (c5F rfl c46 c47)) (c4F rfl c48 (c5F rfl c49 c50))))))
  have ht_3 : checkT0 2 1 3 = false := (c0T rfl (c1F rfl (c2F rfl (c3F rfl c51 (c4F rfl c52 c53)) (c3F rfl (c4F rfl c54 c55) (c4F rfl (c5F rfl c56 c57) (c5F rfl c58 (c6F rfl c59 c60))))) (c2F rfl (c3F rfl c61 (c4F rfl c62 (c5F rfl c63 c64))) (c3F rfl (c4F rfl c65 (c5F rfl c66 c67)) (c4F rfl (c5F rfl c68 (c6F rfl c69 c70)) (c5F rfl c71 (c6F rfl c72 c73)))))))
  simp only [OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2, OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.subT2, List.all_cons, List.all_nil, Bool.and_true, checkTripleE0, ht_0, ht_1, ht_2, ht_3]
  rfl
