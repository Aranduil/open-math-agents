import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1 (79 decide+kernel calls). -/
open private checkTripleE0
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.subT1 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1

open A0E0Decide

private theorem c0 : checkT3 2 12 18 false false false = false := by decide +kernel
private theorem c1 : checkT3 2 12 18 false false true = false := by decide +kernel
private theorem c2 : checkT4 2 12 18 false true false false = false := by decide +kernel
private theorem c3 : checkT5 2 12 18 false true false true false = false := by decide +kernel
private theorem c4 : checkT5 2 12 18 false true false true true = false := by decide +kernel
private theorem c5 : checkT5 2 12 18 false true true false false = false := by decide +kernel
private theorem c6 : checkT5 2 12 18 false true true false true = false := by decide +kernel
private theorem c7 : checkT5 2 12 18 false true true true false = false := by decide +kernel
private theorem c8 : checkT5 2 12 18 false true true true true = false := by decide +kernel
private theorem c9 : checkT4 2 12 18 true false false false = false := by decide +kernel
private theorem c10 : checkT4 2 12 18 true false false true = false := by decide +kernel
private theorem c11 : checkT4 2 12 18 true false true false = false := by decide +kernel
private theorem c12 : checkT4 2 12 18 true false true true = false := by decide +kernel
private theorem c13 : checkT5 2 12 18 true true false false false = false := by decide +kernel
private theorem c14 : checkT5 2 12 18 true true false false true = false := by decide +kernel
private theorem c15 : checkT5 2 12 18 true true false true false = false := by decide +kernel
private theorem c16 : checkT6 2 12 18 true true false true true false = false := by decide +kernel
private theorem c17 : checkT6 2 12 18 true true false true true true = false := by decide +kernel
private theorem c18 : checkT5 2 12 18 true true true false false = false := by decide +kernel
private theorem c19 : checkT5 2 12 18 true true true false true = false := by decide +kernel
private theorem c20 : checkT5 2 12 18 true true true true false = false := by decide +kernel
private theorem c21 : checkT5 2 12 18 true true true true true = false := by decide +kernel
private theorem c22 : checkT4 2 13 8 false false false false = false := by decide +kernel
private theorem c23 : checkT5 2 13 8 false false false true false = false := by decide +kernel
private theorem c24 : checkT6 2 13 8 false false false true true false = false := by decide +kernel
private theorem c25 : checkT7 2 13 8 false false false true true true false = false := by decide +kernel
private theorem c26 : checkT7 2 13 8 false false false true true true true = false := by decide +kernel
private theorem c27 : checkT5 2 13 8 true false false false false = false := by decide +kernel
private theorem c28 : checkT6 2 13 8 true false false false true false = false := by decide +kernel
private theorem c29 : checkT7 2 13 8 true false false false true true false = false := by decide +kernel
private theorem c30 : checkT7 2 13 8 true false false false true true true = false := by decide +kernel
private theorem c31 : checkT6 2 13 8 true false false true false false = false := by decide +kernel
private theorem c32 : checkT7 2 13 8 true false false true false true false = false := by decide +kernel
private theorem c33 : checkT7 2 13 8 true false false true false true true = false := by decide +kernel
private theorem c34 : checkT7 2 13 8 true false false true true false false = false := by decide +kernel
private theorem c35 : checkT7 2 13 8 true false false true true false true = false := by decide +kernel
private theorem c36 : checkT7 2 13 8 true false false true true true false = false := by decide +kernel
private theorem c37 : checkT7 2 13 8 true false false true true true true = false := by decide +kernel
private theorem c38 : checkT1 2 13 18 false = false := by decide +kernel
private theorem c39 : checkT4 2 13 18 true false false false = false := by decide +kernel
private theorem c40 : checkT5 2 13 18 true false false true false = false := by decide +kernel
private theorem c41 : checkT6 2 13 18 true false false true true false = false := by decide +kernel
private theorem c42 : checkT6 2 13 18 true false false true true true = false := by decide +kernel
private theorem c43 : checkT6 6 5 9 false false false false false false = false := by decide +kernel
private theorem c44 : checkT6 6 5 9 false false false false false true = false := by decide +kernel
private theorem c45 : checkT6 6 5 9 false false false true false false = false := by decide +kernel
private theorem c46 : checkT7 6 5 9 false false false true false true false = false := by decide +kernel
private theorem c47 : checkT7 6 5 9 false false false true false true true = false := by decide +kernel
private theorem c48 : checkT7 6 5 9 true false false false false false false = false := by decide +kernel
private theorem c49 : checkT7 6 5 9 true false false false false false true = false := by decide +kernel
private theorem c50 : checkT7 6 5 9 true false false false false true false = false := by decide +kernel
private theorem c51 : checkT7 6 5 9 true false false false false true true = false := by decide +kernel
private theorem c52 : checkT7 6 5 9 true false false true false false false = false := by decide +kernel
private theorem c53 : checkT7 6 5 9 true false false true false false true = false := by decide +kernel
private theorem c54 : checkT7 6 5 9 true false false true false true false = false := by decide +kernel
private theorem c55 : checkT7 6 5 9 true false false true false true true = false := by decide +kernel
private theorem c56 : checkT3 6 8 10 false false false = false := by decide +kernel
private theorem c57 : checkT4 6 8 10 false false true false = false := by decide +kernel
private theorem c58 : checkT4 6 8 10 false false true true = false := by decide +kernel
private theorem c59 : checkT4 6 8 10 false true false false = false := by decide +kernel
private theorem c60 : checkT7 6 8 10 false true false true false false false = false := by decide +kernel
private theorem c61 : checkT7 6 8 10 false true false true false false true = false := by decide +kernel
private theorem c62 : checkT7 6 8 10 false true true false false false false = false := by decide +kernel
private theorem c63 : checkT7 6 8 10 false true true false false false true = false := by decide +kernel
private theorem c64 : checkT7 6 8 10 false true true true false false false = false := by decide +kernel
private theorem c65 : checkT7 6 8 10 false true true true false false true = false := by decide +kernel
private theorem c66 : checkT4 6 8 10 true false false false = false := by decide +kernel
private theorem c67 : checkT4 6 8 10 true false false true = false := by decide +kernel
private theorem c68 : checkT4 6 8 10 true false true false = false := by decide +kernel
private theorem c69 : checkT7 6 8 10 true false true true false false false = false := by decide +kernel
private theorem c70 : checkT7 6 8 10 true false true true false false true = false := by decide +kernel
private theorem c71 : checkT7 6 8 10 true true false false false false false = false := by decide +kernel
private theorem c72 : checkT7 6 8 10 true true false false false false true = false := by decide +kernel
private theorem c73 : checkT7 6 8 10 true true false true false false false = false := by decide +kernel
private theorem c74 : checkT7 6 8 10 true true false true false false true = false := by decide +kernel
private theorem c75 : checkT7 6 8 10 true true true false false false false = false := by decide +kernel
private theorem c76 : checkT7 6 8 10 true true true false false false true = false := by decide +kernel
private theorem c77 : checkT7 6 8 10 true true true true false false false = false := by decide +kernel
private theorem c78 : checkT7 6 8 10 true true true true false false true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
  have ht_0 : checkT0 2 12 18 = false := (c0F rfl (c1F rfl (c2F rfl c0 c1) (c2F rfl (c3F rfl c2 (c4F rfl c3 c4)) (c3F rfl (c4F rfl c5 c6) (c4F rfl c7 c8)))) (c1F rfl (c2F rfl (c3F rfl c9 c10) (c3F rfl c11 c12)) (c2F rfl (c3F rfl (c4F rfl c13 c14) (c4F rfl c15 (c5F rfl c16 c17))) (c3F rfl (c4F rfl c18 c19) (c4F rfl c20 c21)))))
  have ht_1 : checkT0 2 13 8 = false := (c0F rfl (c1T rfl (c2T rfl (c3F rfl c22 (c4F rfl c23 (c5F rfl c24 (c6F rfl c25 c26)))))) (c1T rfl (c2T rfl (c3F rfl (c4F rfl c27 (c5F rfl c28 (c6F rfl c29 c30))) (c4F rfl (c5F rfl c31 (c6F rfl c32 c33)) (c5F rfl (c6F rfl c34 c35) (c6F rfl c36 c37)))))))
  have ht_2 : checkT0 2 13 18 = false := (c0F rfl c38 (c1T rfl (c2T rfl (c3F rfl c39 (c4F rfl c40 (c5F rfl c41 c42))))))
  have ht_3 : checkT0 6 5 9 = false := (c0F rfl (c1T rfl (c2T rfl (c3F rfl (c4T rfl (c5F rfl c43 c44)) (c4T rfl (c5F rfl c45 (c6F rfl c46 c47)))))) (c1T rfl (c2T rfl (c3F rfl (c4T rfl (c5F rfl (c6F rfl c48 c49) (c6F rfl c50 c51))) (c4T rfl (c5F rfl (c6F rfl c52 c53) (c6F rfl c54 c55)))))))
  have ht_4 : checkT0 6 8 10 = false := (c0F rfl (c1F rfl (c2F rfl c56 (c3F rfl c57 c58)) (c2F rfl (c3F rfl c59 (c4T rfl (c5T rfl (c6F rfl c60 c61)))) (c3F rfl (c4T rfl (c5T rfl (c6F rfl c62 c63))) (c4T rfl (c5T rfl (c6F rfl c64 c65)))))) (c1F rfl (c2F rfl (c3F rfl c66 c67) (c3F rfl c68 (c4T rfl (c5T rfl (c6F rfl c69 c70))))) (c2F rfl (c3F rfl (c4T rfl (c5T rfl (c6F rfl c71 c72))) (c4T rfl (c5T rfl (c6F rfl c73 c74)))) (c3F rfl (c4T rfl (c5T rfl (c6F rfl c75 c76))) (c4T rfl (c5T rfl (c6F rfl c77 c78)))))))
  simp only [OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1, OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.subT1, List.all_cons, List.all_nil, Bool.and_true, checkTripleE0, ht_0, ht_1, ht_2, ht_3, ht_4]
  rfl
