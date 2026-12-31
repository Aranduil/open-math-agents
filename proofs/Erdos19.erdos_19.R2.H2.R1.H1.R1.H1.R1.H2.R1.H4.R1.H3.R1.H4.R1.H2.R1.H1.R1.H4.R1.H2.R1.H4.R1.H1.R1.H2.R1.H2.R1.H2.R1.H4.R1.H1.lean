import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H2.R1.H2.R1.H4.R1.H1. -/
open private checkTripleNy
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.subT1 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1

open A0Ny23Decide

private theorem c0 : checkT3 6 8 8 false false false = false := by decide +kernel
private theorem c1 : checkT4 6 8 8 false false true false = false := by decide +kernel
private theorem c2 : checkT6 6 8 8 false false true true false false = false := by decide +kernel
private theorem c3 : checkT6 6 8 8 false false true true false true = false := by decide +kernel
private theorem c4 : checkT4 6 8 8 false true false false = false := by decide +kernel
private theorem c5 : checkT6 6 8 8 false true false true false false = false := by decide +kernel
private theorem c6 : checkT7 6 8 8 false true false true false true false = false := by decide +kernel
private theorem c7 : checkT7 6 8 8 false true false true false true true = false := by decide +kernel
private theorem c8 : checkT6 6 8 8 false true true false false false = false := by decide +kernel
private theorem c9 : checkT6 6 8 8 false true true false false true = false := by decide +kernel
private theorem c10 : checkT7 6 8 8 false true true true false false false = false := by decide +kernel
private theorem c11 : checkT7 6 8 8 false true true true false false true = false := by decide +kernel
private theorem c12 : checkT7 6 8 8 false true true true false true false = false := by decide +kernel
private theorem c13 : checkT7 6 8 8 false true true true false true true = false := by decide +kernel
private theorem c14 : checkT4 6 8 8 true false false false = false := by decide +kernel
private theorem c15 : checkT6 6 8 8 true false false true false false = false := by decide +kernel
private theorem c16 : checkT7 6 8 8 true false false true false true false = false := by decide +kernel
private theorem c17 : checkT7 6 8 8 true false false true false true true = false := by decide +kernel
private theorem c18 : checkT6 6 8 8 true false true false false false = false := by decide +kernel
private theorem c19 : checkT6 6 8 8 true false true false false true = false := by decide +kernel
private theorem c20 : checkT7 6 8 8 true false true true false false false = false := by decide +kernel
private theorem c21 : checkT7 6 8 8 true false true true false false true = false := by decide +kernel
private theorem c22 : checkT7 6 8 8 true false true true false true false = false := by decide +kernel
private theorem c23 : checkT7 6 8 8 true false true true false true true = false := by decide +kernel
private theorem c24 : checkT7 6 8 8 true true false false false false false = false := by decide +kernel
private theorem c25 : checkT7 6 8 8 true true false false false false true = false := by decide +kernel
private theorem c26 : checkT7 6 8 8 true true false false false true false = false := by decide +kernel
private theorem c27 : checkT7 6 8 8 true true false false false true true = false := by decide +kernel
private theorem c28 : checkT7 6 8 8 true true false true false false false = false := by decide +kernel
private theorem c29 : checkT7 6 8 8 true true false true false false true = false := by decide +kernel
private theorem c30 : checkT7 6 8 8 true true false true false true false = false := by decide +kernel
private theorem c31 : checkT7 6 8 8 true true false true false true true = false := by decide +kernel
private theorem c32 : checkT7 6 8 8 true true true false false false false = false := by decide +kernel
private theorem c33 : checkT7 6 8 8 true true true false false false true = false := by decide +kernel
private theorem c34 : checkT7 6 8 8 true true true false false true false = false := by decide +kernel
private theorem c35 : checkT7 6 8 8 true true true false false true true = false := by decide +kernel
private theorem c36 : checkT7 6 8 8 true true true true false false false = false := by decide +kernel
private theorem c37 : checkT7 6 8 8 true true true true false false true = false := by decide +kernel
private theorem c38 : checkT7 6 8 8 true true true true false true false = false := by decide +kernel
private theorem c39 : checkT7 6 8 8 true true true true false true true = false := by decide +kernel
private theorem c40 : checkT4 6 8 9 false false false false = false := by decide +kernel
private theorem c41 : checkT6 6 8 9 false false false true false false = false := by decide +kernel
private theorem c42 : checkT7 6 8 9 false false false true false true false = false := by decide +kernel
private theorem c43 : checkT7 6 8 9 false false false true false true true = false := by decide +kernel
private theorem c44 : checkT6 6 8 9 false true false false false false = false := by decide +kernel
private theorem c45 : checkT7 6 8 9 false true false false false true false = false := by decide +kernel
private theorem c46 : checkT7 6 8 9 false true false false false true true = false := by decide +kernel
private theorem c47 : checkT7 6 8 9 false true false true false false false = false := by decide +kernel
private theorem c48 : checkT7 6 8 9 false true false true false false true = false := by decide +kernel
private theorem c49 : checkT7 6 8 9 false true false true false true false = false := by decide +kernel
private theorem c50 : checkT7 6 8 9 false true false true false true true = false := by decide +kernel
private theorem c51 : checkT6 6 8 9 true false false false false false = false := by decide +kernel
private theorem c52 : checkT7 6 8 9 true false false false false true false = false := by decide +kernel
private theorem c53 : checkT7 6 8 9 true false false false false true true = false := by decide +kernel
private theorem c54 : checkT7 6 8 9 true false false true false false false = false := by decide +kernel
private theorem c55 : checkT7 6 8 9 true false false true false false true = false := by decide +kernel
private theorem c56 : checkT7 6 8 9 true false false true false true false = false := by decide +kernel
private theorem c57 : checkT7 6 8 9 true false false true false true true = false := by decide +kernel
private theorem c58 : checkT7 6 8 9 true true false false false false false = false := by decide +kernel
private theorem c59 : checkT7 6 8 9 true true false false false false true = false := by decide +kernel
private theorem c60 : checkT7 6 8 9 true true false false false true false = false := by decide +kernel
private theorem c61 : checkT7 6 8 9 true true false false false true true = false := by decide +kernel
private theorem c62 : checkT7 6 8 9 true true false true false false false = false := by decide +kernel
private theorem c63 : checkT7 6 8 9 true true false true false false true = false := by decide +kernel
private theorem c64 : checkT7 6 8 9 true true false true false true false = false := by decide +kernel
private theorem c65 : checkT7 6 8 9 true true false true false true true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
  have ht_0 : checkT0 6 8 8 = false := (c0F rfl (c1F rfl (c2F rfl c0 (c3F rfl c1 (c4T rfl (c5F rfl c2 c3)))) (c2F rfl (c3F rfl c4 (c4T rfl (c5F rfl c5 (c6F rfl c6 c7)))) (c3F rfl (c4T rfl (c5F rfl c8 c9)) (c4T rfl (c5F rfl (c6F rfl c10 c11) (c6F rfl c12 c13)))))) (c1F rfl (c2F rfl (c3F rfl c14 (c4T rfl (c5F rfl c15 (c6F rfl c16 c17)))) (c3F rfl (c4T rfl (c5F rfl c18 c19)) (c4T rfl (c5F rfl (c6F rfl c20 c21) (c6F rfl c22 c23))))) (c2F rfl (c3F rfl (c4T rfl (c5F rfl (c6F rfl c24 c25) (c6F rfl c26 c27))) (c4T rfl (c5F rfl (c6F rfl c28 c29) (c6F rfl c30 c31)))) (c3F rfl (c4T rfl (c5F rfl (c6F rfl c32 c33) (c6F rfl c34 c35))) (c4T rfl (c5F rfl (c6F rfl c36 c37) (c6F rfl c38 c39)))))))
  have ht_1 : checkT0 6 8 9 = false := (c0F rfl (c1F rfl (c2T rfl (c3F rfl c40 (c4T rfl (c5F rfl c41 (c6F rfl c42 c43))))) (c2T rfl (c3F rfl (c4T rfl (c5F rfl c44 (c6F rfl c45 c46))) (c4T rfl (c5F rfl (c6F rfl c47 c48) (c6F rfl c49 c50)))))) (c1F rfl (c2T rfl (c3F rfl (c4T rfl (c5F rfl c51 (c6F rfl c52 c53))) (c4T rfl (c5F rfl (c6F rfl c54 c55) (c6F rfl c56 c57))))) (c2T rfl (c3F rfl (c4T rfl (c5F rfl (c6F rfl c58 c59) (c6F rfl c60 c61))) (c4T rfl (c5F rfl (c6F rfl c62 c63) (c6F rfl c64 c65)))))))
  simp only [OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1, OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.subT1, List.all_cons, List.all_nil, Bool.and_true, checkTripleNy, ht_0, ht_1]
  rfl
