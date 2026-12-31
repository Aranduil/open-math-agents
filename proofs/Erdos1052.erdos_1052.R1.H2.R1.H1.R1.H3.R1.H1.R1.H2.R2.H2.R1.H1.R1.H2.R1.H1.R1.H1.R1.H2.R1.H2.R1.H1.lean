import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

-- Agent: Muse
-- Model: Muse Spark
-- Vacuous: `24 ≤ padicValNat 2 n` gives `2 ^ 24 ∣ n`, contradicting
-- `600 < n ≤ 1200`.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _ hval _ _
  exfalso
  have hdvd : 2 ^ 24 ∣ n :=
    dvd_trans (Nat.pow_dvd_pow 2 hval) pow_padicValNat_dvd
  have hle : 2 ^ 24 ≤ n := Nat.le_of_dvd (by omega) hdvd
  norm_num at hle
  omega
