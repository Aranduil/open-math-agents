import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1. -/
open private checkTripleNy
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.subT1 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

open A0Ny23Decide

private theorem c0 : checkT5 2 9 3 false false false false false = false := by decide +kernel
private theorem c1 : checkT5 2 9 3 false false false false true = false := by decide +kernel
private theorem c2 : checkT5 2 9 3 false false false true false = false := by decide +kernel
private theorem c3 : checkT6 2 9 3 false false false true true false = false := by decide +kernel
private theorem c4 : checkT6 2 9 3 false false false true true true = false := by decide +kernel
private theorem c5 : checkT5 2 9 3 false true false false false = false := by decide +kernel
private theorem c6 : checkT5 2 9 3 false true false false true = false := by decide +kernel
private theorem c7 : checkT6 2 9 3 false true false true false false = false := by decide +kernel
private theorem c8 : checkT6 2 9 3 false true false true false true = false := by decide +kernel
private theorem c9 : checkT6 2 9 3 false true false true true false = false := by decide +kernel
private theorem c10 : checkT7 2 9 3 false true false true true true false = false := by decide +kernel
private theorem c11 : checkT7 2 9 3 false true false true true true true = false := by decide +kernel
private theorem c12 : checkT4 2 9 10 false false false false = false := by decide +kernel
private theorem c13 : checkT5 2 9 10 false false false true false = false := by decide +kernel
private theorem c14 : checkT5 2 9 10 false false false true true = false := by decide +kernel
private theorem c15 : checkT5 2 9 10 false true false false false = false := by decide +kernel
private theorem c16 : checkT5 2 9 10 false true false false true = false := by decide +kernel
private theorem c17 : checkT7 2 9 10 false true false true false false false = false := by decide +kernel
private theorem c18 : checkT7 2 9 10 false true false true false false true = false := by decide +kernel
private theorem c19 : checkT7 2 9 10 false true false true true false false = false := by decide +kernel
private theorem c20 : checkT7 2 9 10 false true false true true false true = false := by decide +kernel
private theorem c21 : checkT4 2 9 10 true false false false = false := by decide +kernel
private theorem c22 : checkT5 2 9 10 true false false true false = false := by decide +kernel
private theorem c23 : checkT7 2 9 10 true false false true true false false = false := by decide +kernel
private theorem c24 : checkT7 2 9 10 true false false true true false true = false := by decide +kernel
private theorem c25 : checkT7 2 9 10 true true false false false false false = false := by decide +kernel
private theorem c26 : checkT7 2 9 10 true true false false false false true = false := by decide +kernel
private theorem c27 : checkT7 2 9 10 true true false false true false false = false := by decide +kernel
private theorem c28 : checkT7 2 9 10 true true false false true false true = false := by decide +kernel
private theorem c29 : checkT7 2 9 10 true true false true false false false = false := by decide +kernel
private theorem c30 : checkT7 2 9 10 true true false true false false true = false := by decide +kernel
private theorem c31 : checkT7 2 9 10 true true false true true false false = false := by decide +kernel
private theorem c32 : checkT7 2 9 10 true true false true true false true = false := by decide +kernel
private theorem c33 : checkT5 2 9 17 false false false false false = false := by decide +kernel
private theorem c34 : checkT6 2 9 17 false false false false true false = false := by decide +kernel
private theorem c35 : checkT6 2 9 17 false false false false true true = false := by decide +kernel
private theorem c36 : checkT5 2 9 17 false true false false false = false := by decide +kernel
private theorem c37 : checkT6 2 9 17 false true false false true false = false := by decide +kernel
private theorem c38 : checkT7 2 9 17 false true false false true true false = false := by decide +kernel
private theorem c39 : checkT7 2 9 17 false true false false true true true = false := by decide +kernel
private theorem c40 : checkT6 2 9 17 true false false false false false = false := by decide +kernel
private theorem c41 : checkT6 2 9 17 true false false false false true = false := by decide +kernel
private theorem c42 : checkT7 2 9 17 true false false false true false false = false := by decide +kernel
private theorem c43 : checkT7 2 9 17 true false false false true false true = false := by decide +kernel
private theorem c44 : checkT7 2 9 17 true false false false true true false = false := by decide +kernel
private theorem c45 : checkT7 2 9 17 true false false false true true true = false := by decide +kernel
private theorem c46 : checkT6 2 9 17 true true false false false false = false := by decide +kernel
private theorem c47 : checkT7 2 9 17 true true false false false true false = false := by decide +kernel
private theorem c48 : checkT7 2 9 17 true true false false false true true = false := by decide +kernel
private theorem c49 : checkT7 2 9 17 true true false false true false false = false := by decide +kernel
private theorem c50 : checkT7 2 9 17 true true false false true false true = false := by decide +kernel
private theorem c51 : checkT7 2 9 17 true true false false true true false = false := by decide +kernel
private theorem c52 : checkT7 2 9 17 true true false false true true true = false := by decide +kernel
private theorem c53 : checkT3 2 12 18 false false false = false := by decide +kernel
private theorem c54 : checkT3 2 12 18 false false true = false := by decide +kernel
private theorem c55 : checkT4 2 12 18 false true false false = false := by decide +kernel
private theorem c56 : checkT5 2 12 18 false true false true false = false := by decide +kernel
private theorem c57 : checkT5 2 12 18 false true false true true = false := by decide +kernel
private theorem c58 : checkT5 2 12 18 false true true false false = false := by decide +kernel
private theorem c59 : checkT5 2 12 18 false true true false true = false := by decide +kernel
private theorem c60 : checkT5 2 12 18 false true true true false = false := by decide +kernel
private theorem c61 : checkT5 2 12 18 false true true true true = false := by decide +kernel
private theorem c62 : checkT4 2 12 18 true false false false = false := by decide +kernel
private theorem c63 : checkT4 2 12 18 true false false true = false := by decide +kernel
private theorem c64 : checkT4 2 12 18 true false true false = false := by decide +kernel
private theorem c65 : checkT4 2 12 18 true false true true = false := by decide +kernel
private theorem c66 : checkT5 2 12 18 true true false false false = false := by decide +kernel
private theorem c67 : checkT5 2 12 18 true true false false true = false := by decide +kernel
private theorem c68 : checkT5 2 12 18 true true false true false = false := by decide +kernel
private theorem c69 : checkT6 2 12 18 true true false true true false = false := by decide +kernel
private theorem c70 : checkT6 2 12 18 true true false true true true = false := by decide +kernel
private theorem c71 : checkT5 2 12 18 true true true false false = false := by decide +kernel
private theorem c72 : checkT5 2 12 18 true true true false true = false := by decide +kernel
private theorem c73 : checkT5 2 12 18 true true true true false = false := by decide +kernel
private theorem c74 : checkT5 2 12 18 true true true true true = false := by decide +kernel
private theorem c75 : checkT4 2 13 3 false false false false = false := by decide +kernel
private theorem c76 : checkT5 2 13 3 false false false true false = false := by decide +kernel
private theorem c77 : checkT5 2 13 3 false false false true true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  have ht_0 : checkT0 2 9 3 = false := (c0T rfl (c1F rfl (c2T rfl (c3F rfl (c4F rfl c0 c1) (c4F rfl c2 (c5F rfl c3 c4)))) (c2T rfl (c3F rfl (c4F rfl c5 c6) (c4F rfl (c5F rfl c7 c8) (c5F rfl c9 (c6F rfl c10 c11)))))))
  have ht_1 : checkT0 2 9 10 = false := (c0F rfl (c1F rfl (c2T rfl (c3F rfl c12 (c4F rfl c13 c14))) (c2T rfl (c3F rfl (c4F rfl c15 c16) (c4F rfl (c5T rfl (c6F rfl c17 c18)) (c5T rfl (c6F rfl c19 c20)))))) (c1F rfl (c2T rfl (c3F rfl c21 (c4F rfl c22 (c5T rfl (c6F rfl c23 c24))))) (c2T rfl (c3F rfl (c4F rfl (c5T rfl (c6F rfl c25 c26)) (c5T rfl (c6F rfl c27 c28))) (c4F rfl (c5T rfl (c6F rfl c29 c30)) (c5T rfl (c6F rfl c31 c32)))))))
  have ht_2 : checkT0 2 9 17 = false := (c0F rfl (c1F rfl (c2T rfl (c3T rfl (c4F rfl c33 (c5F rfl c34 c35)))) (c2T rfl (c3T rfl (c4F rfl c36 (c5F rfl c37 (c6F rfl c38 c39)))))) (c1F rfl (c2T rfl (c3T rfl (c4F rfl (c5F rfl c40 c41) (c5F rfl (c6F rfl c42 c43) (c6F rfl c44 c45))))) (c2T rfl (c3T rfl (c4F rfl (c5F rfl c46 (c6F rfl c47 c48)) (c5F rfl (c6F rfl c49 c50) (c6F rfl c51 c52)))))))
  have ht_3 : checkT0 2 12 18 = false := (c0F rfl (c1F rfl (c2F rfl c53 c54) (c2F rfl (c3F rfl c55 (c4F rfl c56 c57)) (c3F rfl (c4F rfl c58 c59) (c4F rfl c60 c61)))) (c1F rfl (c2F rfl (c3F rfl c62 c63) (c3F rfl c64 c65)) (c2F rfl (c3F rfl (c4F rfl c66 c67) (c4F rfl c68 (c5F rfl c69 c70))) (c3F rfl (c4F rfl c71 c72) (c4F rfl c73 c74)))))
  have ht_4 : checkT0 2 13 3 = false := (c0T rfl (c1T rfl (c2T rfl (c3F rfl c75 (c4F rfl c76 c77)))))
  simp only [OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1, OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.subT1, List.all_cons, List.all_nil, Bool.and_true, checkTripleNy, ht_0, ht_1, ht_2, ht_3, ht_4]
  rfl
