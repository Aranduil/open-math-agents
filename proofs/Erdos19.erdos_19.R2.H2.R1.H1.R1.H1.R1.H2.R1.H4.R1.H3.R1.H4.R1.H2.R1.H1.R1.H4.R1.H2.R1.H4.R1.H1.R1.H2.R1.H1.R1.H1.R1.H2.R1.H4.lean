import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H4 (73 decide+kernel calls). -/
open private checkTripleE0
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.subT4 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

open A0E0Decide

private theorem c0 : checkT1 8 13 17 false = false := by decide +kernel
private theorem c1 : checkT5 8 13 17 true false false false false = false := by decide +kernel
private theorem c2 : checkT6 8 13 17 true false false false true false = false := by decide +kernel
private theorem c3 : checkT6 8 13 17 true false false false true true = false := by decide +kernel
private theorem c4 : checkT3 8 20 18 false false false = false := by decide +kernel
private theorem c5 : checkT4 8 20 18 false false true false = false := by decide +kernel
private theorem c6 : checkT5 8 20 18 false false true true false = false := by decide +kernel
private theorem c7 : checkT5 8 20 18 false false true true true = false := by decide +kernel
private theorem c8 : checkT4 8 20 18 false true false false = false := by decide +kernel
private theorem c9 : checkT5 8 20 18 false true false true false = false := by decide +kernel
private theorem c10 : checkT6 8 20 18 false true false true true false = false := by decide +kernel
private theorem c11 : checkT6 8 20 18 false true false true true true = false := by decide +kernel
private theorem c12 : checkT5 8 20 18 false true true false false = false := by decide +kernel
private theorem c13 : checkT6 8 20 18 false true true false true false = false := by decide +kernel
private theorem c14 : checkT6 8 20 18 false true true false true true = false := by decide +kernel
private theorem c15 : checkT5 8 20 18 false true true true false = false := by decide +kernel
private theorem c16 : checkT6 8 20 18 false true true true true false = false := by decide +kernel
private theorem c17 : checkT7 8 20 18 false true true true true true false = false := by decide +kernel
private theorem c18 : checkT4 8 20 18 true false false false = false := by decide +kernel
private theorem c19 : checkT5 8 20 18 true false false true false = false := by decide +kernel
private theorem c20 : checkT6 8 20 18 true false false true true false = false := by decide +kernel
private theorem c21 : checkT6 8 20 18 true false false true true true = false := by decide +kernel
private theorem c22 : checkT5 8 20 18 true false true false false = false := by decide +kernel
private theorem c23 : checkT6 8 20 18 true false true false true false = false := by decide +kernel
private theorem c24 : checkT6 8 20 18 true false true false true true = false := by decide +kernel
private theorem c25 : checkT5 8 20 18 true false true true false = false := by decide +kernel
private theorem c26 : checkT6 8 20 18 true false true true true false = false := by decide +kernel
private theorem c27 : checkT6 8 20 18 true false true true true true = false := by decide +kernel
private theorem c28 : checkT5 8 20 18 true true false false false = false := by decide +kernel
private theorem c29 : checkT6 8 20 18 true true false false true false = false := by decide +kernel
private theorem c30 : checkT7 8 20 18 true true false false true true false = false := by decide +kernel
private theorem c31 : checkT6 8 20 18 true true false true false false = false := by decide +kernel
private theorem c32 : checkT6 8 20 18 true true false true false true = false := by decide +kernel
private theorem c33 : checkT7 8 20 18 true true false true true false false = false := by decide +kernel
private theorem c34 : checkT7 8 20 18 true true false true true true false = false := by decide +kernel
private theorem c35 : checkT6 8 20 18 true true true false false false = false := by decide +kernel
private theorem c36 : checkT6 8 20 18 true true true false false true = false := by decide +kernel
private theorem c37 : checkT7 8 20 18 true true true false true false false = false := by decide +kernel
private theorem c38 : checkT7 8 20 18 true true true false true true false = false := by decide +kernel
private theorem c39 : checkT6 8 20 18 true true true true false false = false := by decide +kernel
private theorem c40 : checkT6 8 20 18 true true true true false true = false := by decide +kernel
private theorem c41 : checkT7 8 20 18 true true true true true false false = false := by decide +kernel
private theorem c42 : checkT7 8 20 18 true true true true true true false = false := by decide +kernel
private theorem c43 : checkT4 10 12 9 false false false false = false := by decide +kernel
private theorem c44 : checkT5 10 12 9 false false false true false = false := by decide +kernel
private theorem c45 : checkT7 10 12 9 false false false true true false false = false := by decide +kernel
private theorem c46 : checkT7 10 12 9 false false false true true false true = false := by decide +kernel
private theorem c47 : checkT5 10 12 9 false true false false false = false := by decide +kernel
private theorem c48 : checkT7 10 12 9 false true false false true false false = false := by decide +kernel
private theorem c49 : checkT7 10 12 9 false true false false true false true = false := by decide +kernel
private theorem c50 : checkT7 10 12 9 false true false true false false false = false := by decide +kernel
private theorem c51 : checkT7 10 12 9 false true false true false false true = false := by decide +kernel
private theorem c52 : checkT7 10 12 9 false true false true true false false = false := by decide +kernel
private theorem c53 : checkT7 10 12 9 false true false true true false true = false := by decide +kernel
private theorem c54 : checkT5 10 12 9 true false false false false = false := by decide +kernel
private theorem c55 : checkT7 10 12 9 true false false false true false false = false := by decide +kernel
private theorem c56 : checkT7 10 12 9 true false false false true false true = false := by decide +kernel
private theorem c57 : checkT7 10 12 9 true false false true false false false = false := by decide +kernel
private theorem c58 : checkT7 10 12 9 true false false true false false true = false := by decide +kernel
private theorem c59 : checkT7 10 12 9 true false false true true false false = false := by decide +kernel
private theorem c60 : checkT7 10 12 9 true false false true true false true = false := by decide +kernel
private theorem c61 : checkT7 10 12 9 true true false false false false false = false := by decide +kernel
private theorem c62 : checkT7 10 12 9 true true false false false false true = false := by decide +kernel
private theorem c63 : checkT7 10 12 9 true true false false true false false = false := by decide +kernel
private theorem c64 : checkT7 10 12 9 true true false false true false true = false := by decide +kernel
private theorem c65 : checkT7 10 12 9 true true false true false false false = false := by decide +kernel
private theorem c66 : checkT7 10 12 9 true true false true false false true = false := by decide +kernel
private theorem c67 : checkT7 10 12 9 true true false true true false false = false := by decide +kernel
private theorem c68 : checkT7 10 12 9 true true false true true false true = false := by decide +kernel
private theorem c69 : checkT1 10 13 17 false = false := by decide +kernel
private theorem c70 : checkT5 10 13 17 true false false false false = false := by decide +kernel
private theorem c71 : checkT7 10 13 17 true false false false true false false = false := by decide +kernel
private theorem c72 : checkT7 10 13 17 true false false false true false true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H4 := by
  have ht_0 : checkT0 8 13 17 = false := (c0F rfl c0 (c1T rfl (c2T rfl (c3T rfl (c4F rfl c1 (c5F rfl c2 c3))))))
  have ht_1 : checkT0 8 20 18 = false := (c0F rfl (c1F rfl (c2F rfl c4 (c3F rfl c5 (c4F rfl c6 c7))) (c2F rfl (c3F rfl c8 (c4F rfl c9 (c5F rfl c10 c11))) (c3F rfl (c4F rfl c12 (c5F rfl c13 c14)) (c4F rfl c15 (c5F rfl c16 (c6T rfl c17)))))) (c1F rfl (c2F rfl (c3F rfl c18 (c4F rfl c19 (c5F rfl c20 c21))) (c3F rfl (c4F rfl c22 (c5F rfl c23 c24)) (c4F rfl c25 (c5F rfl c26 c27)))) (c2F rfl (c3F rfl (c4F rfl c28 (c5F rfl c29 (c6T rfl c30))) (c4F rfl (c5F rfl c31 c32) (c5F rfl (c6T rfl c33) (c6T rfl c34)))) (c3F rfl (c4F rfl (c5F rfl c35 c36) (c5F rfl (c6T rfl c37) (c6T rfl c38))) (c4F rfl (c5F rfl c39 c40) (c5F rfl (c6T rfl c41) (c6T rfl c42)))))))
  have ht_2 : checkT0 10 12 9 = false := (c0F rfl (c1F rfl (c2T rfl (c3F rfl c43 (c4F rfl c44 (c5T rfl (c6F rfl c45 c46))))) (c2T rfl (c3F rfl (c4F rfl c47 (c5T rfl (c6F rfl c48 c49))) (c4F rfl (c5T rfl (c6F rfl c50 c51)) (c5T rfl (c6F rfl c52 c53)))))) (c1F rfl (c2T rfl (c3F rfl (c4F rfl c54 (c5T rfl (c6F rfl c55 c56))) (c4F rfl (c5T rfl (c6F rfl c57 c58)) (c5T rfl (c6F rfl c59 c60))))) (c2T rfl (c3F rfl (c4F rfl (c5T rfl (c6F rfl c61 c62)) (c5T rfl (c6F rfl c63 c64))) (c4F rfl (c5T rfl (c6F rfl c65 c66)) (c5T rfl (c6F rfl c67 c68)))))))
  have ht_3 : checkT0 10 13 17 = false := (c0F rfl c69 (c1T rfl (c2T rfl (c3T rfl (c4F rfl c70 (c5T rfl (c6F rfl c71 c72)))))))
  simp only [OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H4, OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.subT4, List.all_cons, List.all_nil, Bool.and_true, checkTripleE0, ht_0, ht_1, ht_2, ht_3]
  rfl
