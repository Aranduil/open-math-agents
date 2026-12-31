import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1.H2.R1.H3.R1.H3 (62 decide+kernel calls). -/
open private checkTripleE0
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.subT3 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1

open A0E0Decide

private theorem c0 : checkT4 2 4 11 false false false false = false := by decide +kernel
private theorem c1 : checkT5 2 4 11 false false false true false = false := by decide +kernel
private theorem c2 : checkT5 2 4 11 false false false true true = false := by decide +kernel
private theorem c3 : checkT5 2 4 11 false true false false false = false := by decide +kernel
private theorem c4 : checkT5 2 4 11 false true false false true = false := by decide +kernel
private theorem c5 : checkT7 2 4 11 false true false true false false false = false := by decide +kernel
private theorem c6 : checkT7 2 4 11 false true false true false false true = false := by decide +kernel
private theorem c7 : checkT7 2 4 11 false true false true true false false = false := by decide +kernel
private theorem c8 : checkT7 2 4 11 false true false true true false true = false := by decide +kernel
private theorem c9 : checkT5 2 5 9 false false false false false = false := by decide +kernel
private theorem c10 : checkT6 2 5 9 false false false false true false = false := by decide +kernel
private theorem c11 : checkT7 2 5 9 false false false false true true false = false := by decide +kernel
private theorem c12 : checkT7 2 5 9 false false false false true true true = false := by decide +kernel
private theorem c13 : checkT6 2 5 9 false false false true false false = false := by decide +kernel
private theorem c14 : checkT6 2 5 9 false false false true false true = false := by decide +kernel
private theorem c15 : checkT7 2 5 9 false false false true true false false = false := by decide +kernel
private theorem c16 : checkT7 2 5 9 false false false true true false true = false := by decide +kernel
private theorem c17 : checkT7 2 5 9 false false false true true true false = false := by decide +kernel
private theorem c18 : checkT7 2 5 9 false false false true true true true = false := by decide +kernel
private theorem c19 : checkT6 2 5 9 true false false false false false = false := by decide +kernel
private theorem c20 : checkT6 2 5 9 true false false false false true = false := by decide +kernel
private theorem c21 : checkT7 2 5 9 true false false false true false false = false := by decide +kernel
private theorem c22 : checkT7 2 5 9 true false false false true false true = false := by decide +kernel
private theorem c23 : checkT7 2 5 9 true false false false true true false = false := by decide +kernel
private theorem c24 : checkT7 2 5 9 true false false false true true true = false := by decide +kernel
private theorem c25 : checkT6 2 5 9 true false false true false false = false := by decide +kernel
private theorem c26 : checkT7 2 5 9 true false false true false true false = false := by decide +kernel
private theorem c27 : checkT7 2 5 9 true false false true false true true = false := by decide +kernel
private theorem c28 : checkT7 2 5 9 true false false true true false false = false := by decide +kernel
private theorem c29 : checkT7 2 5 9 true false false true true false true = false := by decide +kernel
private theorem c30 : checkT7 2 5 9 true false false true true true false = false := by decide +kernel
private theorem c31 : checkT7 2 5 9 true false false true true true true = false := by decide +kernel
private theorem c32 : checkT4 2 8 3 false false false false = false := by decide +kernel
private theorem c33 : checkT5 2 8 3 false false false true false = false := by decide +kernel
private theorem c34 : checkT5 2 8 3 false false false true true = false := by decide +kernel
private theorem c35 : checkT4 2 8 3 false false true false = false := by decide +kernel
private theorem c36 : checkT6 2 8 3 false false true true false false = false := by decide +kernel
private theorem c37 : checkT6 2 8 3 false false true true false true = false := by decide +kernel
private theorem c38 : checkT6 2 8 3 false false true true true false = false := by decide +kernel
private theorem c39 : checkT7 2 8 3 false false true true true true false = false := by decide +kernel
private theorem c40 : checkT7 2 8 3 false false true true true true true = false := by decide +kernel
private theorem c41 : checkT5 2 8 3 false true false false false = false := by decide +kernel
private theorem c42 : checkT5 2 8 3 false true false false true = false := by decide +kernel
private theorem c43 : checkT6 2 8 3 false true false true false false = false := by decide +kernel
private theorem c44 : checkT6 2 8 3 false true false true false true = false := by decide +kernel
private theorem c45 : checkT7 2 8 3 false true false true true false false = false := by decide +kernel
private theorem c46 : checkT7 2 8 3 false true false true true false true = false := by decide +kernel
private theorem c47 : checkT7 2 8 3 false true false true true true false = false := by decide +kernel
private theorem c48 : checkT7 2 8 3 false true false true true true true = false := by decide +kernel
private theorem c49 : checkT6 2 8 3 false true true false false false = false := by decide +kernel
private theorem c50 : checkT6 2 8 3 false true true false false true = false := by decide +kernel
private theorem c51 : checkT6 2 8 3 false true true false true false = false := by decide +kernel
private theorem c52 : checkT7 2 8 3 false true true false true true false = false := by decide +kernel
private theorem c53 : checkT7 2 8 3 false true true false true true true = false := by decide +kernel
private theorem c54 : checkT7 2 8 3 false true true true false false false = false := by decide +kernel
private theorem c55 : checkT7 2 8 3 false true true true false false true = false := by decide +kernel
private theorem c56 : checkT7 2 8 3 false true true true false true false = false := by decide +kernel
private theorem c57 : checkT7 2 8 3 false true true true false true true = false := by decide +kernel
private theorem c58 : checkT7 2 8 3 false true true true true false false = false := by decide +kernel
private theorem c59 : checkT7 2 8 3 false true true true true false true = false := by decide +kernel
private theorem c60 : checkT7 2 8 3 false true true true true true false = false := by decide +kernel
private theorem c61 : checkT7 2 8 3 false true true true true true true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
  have ht_0 : checkT0 2 4 11 = false := (c0T rfl (c1F rfl (c2T rfl (c3F rfl c0 (c4F rfl c1 c2))) (c2T rfl (c3F rfl (c4F rfl c3 c4) (c4F rfl (c5T rfl (c6F rfl c5 c6)) (c5T rfl (c6F rfl c7 c8)))))))
  have ht_1 : checkT0 2 5 9 = false := (c0F rfl (c1T rfl (c2T rfl (c3F rfl (c4F rfl c9 (c5F rfl c10 (c6F rfl c11 c12))) (c4F rfl (c5F rfl c13 c14) (c5F rfl (c6F rfl c15 c16) (c6F rfl c17 c18)))))) (c1T rfl (c2T rfl (c3F rfl (c4F rfl (c5F rfl c19 c20) (c5F rfl (c6F rfl c21 c22) (c6F rfl c23 c24))) (c4F rfl (c5F rfl c25 (c6F rfl c26 c27)) (c5F rfl (c6F rfl c28 c29) (c6F rfl c30 c31)))))))
  have ht_2 : checkT0 2 8 3 = false := (c0T rfl (c1F rfl (c2F rfl (c3F rfl c32 (c4F rfl c33 c34)) (c3F rfl c35 (c4F rfl (c5F rfl c36 c37) (c5F rfl c38 (c6F rfl c39 c40))))) (c2F rfl (c3F rfl (c4F rfl c41 c42) (c4F rfl (c5F rfl c43 c44) (c5F rfl (c6F rfl c45 c46) (c6F rfl c47 c48)))) (c3F rfl (c4F rfl (c5F rfl c49 c50) (c5F rfl c51 (c6F rfl c52 c53))) (c4F rfl (c5F rfl (c6F rfl c54 c55) (c6F rfl c56 c57)) (c5F rfl (c6F rfl c58 c59) (c6F rfl c60 c61)))))))
  simp only [OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3, OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.subT3, List.all_cons, List.all_nil, Bool.and_true, checkTripleE0, ht_0, ht_1, ht_2]
  rfl
