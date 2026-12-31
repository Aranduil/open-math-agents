import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H4 (69 decide+kernel calls). -/
open private checkTripleE0
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.subT4 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

open A0E0Decide

private theorem c0 : checkT4 2 5 10 false false false false = false := by decide +kernel
private theorem c1 : checkT5 2 5 10 false false false true false = false := by decide +kernel
private theorem c2 : checkT5 2 5 10 false false false true true = false := by decide +kernel
private theorem c3 : checkT5 2 5 10 false false true false false = false := by decide +kernel
private theorem c4 : checkT5 2 5 10 false false true false true = false := by decide +kernel
private theorem c5 : checkT7 2 5 10 false false true true false false false = false := by decide +kernel
private theorem c6 : checkT7 2 5 10 false false true true false false true = false := by decide +kernel
private theorem c7 : checkT7 2 5 10 false false true true true false false = false := by decide +kernel
private theorem c8 : checkT7 2 5 10 false false true true true false true = false := by decide +kernel
private theorem c9 : checkT5 2 5 10 true false false false false = false := by decide +kernel
private theorem c10 : checkT5 2 5 10 true false false false true = false := by decide +kernel
private theorem c11 : checkT7 2 5 10 true false false true false false false = false := by decide +kernel
private theorem c12 : checkT7 2 5 10 true false false true false false true = false := by decide +kernel
private theorem c13 : checkT7 2 5 10 true false false true true false false = false := by decide +kernel
private theorem c14 : checkT7 2 5 10 true false false true true false true = false := by decide +kernel
private theorem c15 : checkT5 2 5 10 true false true false false = false := by decide +kernel
private theorem c16 : checkT7 2 5 10 true false true false true false false = false := by decide +kernel
private theorem c17 : checkT7 2 5 10 true false true false true false true = false := by decide +kernel
private theorem c18 : checkT7 2 5 10 true false true true false false false = false := by decide +kernel
private theorem c19 : checkT7 2 5 10 true false true true false false true = false := by decide +kernel
private theorem c20 : checkT7 2 5 10 true false true true true false false = false := by decide +kernel
private theorem c21 : checkT7 2 5 10 true false true true true false true = false := by decide +kernel
private theorem c22 : checkT3 2 8 8 false false false = false := by decide +kernel
private theorem c23 : checkT4 2 8 8 false false true false = false := by decide +kernel
private theorem c24 : checkT4 2 8 8 false false true true = false := by decide +kernel
private theorem c25 : checkT4 2 8 8 false true false false = false := by decide +kernel
private theorem c26 : checkT5 2 8 8 false true false true false = false := by decide +kernel
private theorem c27 : checkT6 2 8 8 false true false true true false = false := by decide +kernel
private theorem c28 : checkT7 2 8 8 false true false true true true false = false := by decide +kernel
private theorem c29 : checkT7 2 8 8 false true false true true true true = false := by decide +kernel
private theorem c30 : checkT5 2 8 8 false true true false false = false := by decide +kernel
private theorem c31 : checkT5 2 8 8 false true true false true = false := by decide +kernel
private theorem c32 : checkT5 2 8 8 false true true true false = false := by decide +kernel
private theorem c33 : checkT6 2 8 8 false true true true true false = false := by decide +kernel
private theorem c34 : checkT7 2 8 8 false true true true true true false = false := by decide +kernel
private theorem c35 : checkT7 2 8 8 false true true true true true true = false := by decide +kernel
private theorem c36 : checkT4 2 8 8 true false false false = false := by decide +kernel
private theorem c37 : checkT5 2 8 8 true false false true false = false := by decide +kernel
private theorem c38 : checkT6 2 8 8 true false false true true false = false := by decide +kernel
private theorem c39 : checkT7 2 8 8 true false false true true true false = false := by decide +kernel
private theorem c40 : checkT7 2 8 8 true false false true true true true = false := by decide +kernel
private theorem c41 : checkT5 2 8 8 true false true false false = false := by decide +kernel
private theorem c42 : checkT5 2 8 8 true false true false true = false := by decide +kernel
private theorem c43 : checkT5 2 8 8 true false true true false = false := by decide +kernel
private theorem c44 : checkT7 2 8 8 true false true true true false false = false := by decide +kernel
private theorem c45 : checkT7 2 8 8 true false true true true false true = false := by decide +kernel
private theorem c46 : checkT6 2 8 8 true false true true true true = false := by decide +kernel
private theorem c47 : checkT5 2 8 8 true true false false false = false := by decide +kernel
private theorem c48 : checkT6 2 8 8 true true false false true false = false := by decide +kernel
private theorem c49 : checkT7 2 8 8 true true false false true true false = false := by decide +kernel
private theorem c50 : checkT7 2 8 8 true true false false true true true = false := by decide +kernel
private theorem c51 : checkT6 2 8 8 true true false true false false = false := by decide +kernel
private theorem c52 : checkT7 2 8 8 true true false true false true false = false := by decide +kernel
private theorem c53 : checkT7 2 8 8 true true false true false true true = false := by decide +kernel
private theorem c54 : checkT7 2 8 8 true true false true true false false = false := by decide +kernel
private theorem c55 : checkT7 2 8 8 true true false true true false true = false := by decide +kernel
private theorem c56 : checkT7 2 8 8 true true false true true true false = false := by decide +kernel
private theorem c57 : checkT7 2 8 8 true true false true true true true = false := by decide +kernel
private theorem c58 : checkT5 2 8 8 true true true false false = false := by decide +kernel
private theorem c59 : checkT7 2 8 8 true true true false true false false = false := by decide +kernel
private theorem c60 : checkT7 2 8 8 true true true false true false true = false := by decide +kernel
private theorem c61 : checkT7 2 8 8 true true true false true true false = false := by decide +kernel
private theorem c62 : checkT7 2 8 8 true true true false true true true = false := by decide +kernel
private theorem c63 : checkT6 2 8 8 true true true true false false = false := by decide +kernel
private theorem c64 : checkT6 2 8 8 true true true true false true = false := by decide +kernel
private theorem c65 : checkT7 2 8 8 true true true true true false false = false := by decide +kernel
private theorem c66 : checkT7 2 8 8 true true true true true false true = false := by decide +kernel
private theorem c67 : checkT7 2 8 8 true true true true true true false = false := by decide +kernel
private theorem c68 : checkT7 2 8 8 true true true true true true true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
  have ht_0 : checkT0 2 5 10 = false := (c0F rfl (c1T rfl (c2F rfl (c3F rfl c0 (c4F rfl c1 c2)) (c3F rfl (c4F rfl c3 c4) (c4F rfl (c5T rfl (c6F rfl c5 c6)) (c5T rfl (c6F rfl c7 c8)))))) (c1T rfl (c2F rfl (c3F rfl (c4F rfl c9 c10) (c4F rfl (c5T rfl (c6F rfl c11 c12)) (c5T rfl (c6F rfl c13 c14)))) (c3F rfl (c4F rfl c15 (c5T rfl (c6F rfl c16 c17))) (c4F rfl (c5T rfl (c6F rfl c18 c19)) (c5T rfl (c6F rfl c20 c21)))))))
  have ht_1 : checkT0 2 8 8 = false := (c0F rfl (c1F rfl (c2F rfl c22 (c3F rfl c23 c24)) (c2F rfl (c3F rfl c25 (c4F rfl c26 (c5F rfl c27 (c6F rfl c28 c29)))) (c3F rfl (c4F rfl c30 c31) (c4F rfl c32 (c5F rfl c33 (c6F rfl c34 c35)))))) (c1F rfl (c2F rfl (c3F rfl c36 (c4F rfl c37 (c5F rfl c38 (c6F rfl c39 c40)))) (c3F rfl (c4F rfl c41 c42) (c4F rfl c43 (c5F rfl (c6F rfl c44 c45) c46)))) (c2F rfl (c3F rfl (c4F rfl c47 (c5F rfl c48 (c6F rfl c49 c50))) (c4F rfl (c5F rfl c51 (c6F rfl c52 c53)) (c5F rfl (c6F rfl c54 c55) (c6F rfl c56 c57)))) (c3F rfl (c4F rfl c58 (c5F rfl (c6F rfl c59 c60) (c6F rfl c61 c62))) (c4F rfl (c5F rfl c63 c64) (c5F rfl (c6F rfl c65 c66) (c6F rfl c67 c68)))))))
  simp only [OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4, OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.subT4, List.all_cons, List.all_nil, Bool.and_true, checkTripleE0, ht_0, ht_1]
  rfl
