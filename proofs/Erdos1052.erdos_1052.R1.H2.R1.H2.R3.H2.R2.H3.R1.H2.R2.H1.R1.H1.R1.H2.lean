import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2_H3_R1_H2_R2_H1_R1_H1_R1

-- Agent: Muse
-- Model: Muse Spark
-- Vacuous: `48 ≤ padicValNat 2 n` gives `2 ^ 48 ∣ n`, contradicting
-- `150 < n ≤ 300`.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2_H3_R1_H2_R2_H1_R1_H1_R1.H2 := by
  intro n hlo hhi _ _ _ _ _ hval
  exfalso
  have hdvd : 2 ^ 48 ∣ n :=
    dvd_trans (Nat.pow_dvd_pow 2 hval) pow_padicValNat_dvd
  have hle : 2 ^ 48 ≤ n := Nat.le_of_dvd (by omega) hdvd
  norm_num at hle
  omega
