import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H2_R2_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H2_R2_H1_R1.H1 := by
  intro p hp
  refine ⟨0, ?_⟩
  intro n _ _ S hS hS128 _ _ _ _ _ _ _ _ _ _ hsmall _ _ _ _ _ _ _ _ _ _ _ _ _ hpS _ _ _ h2p1 _ _
  have hp_spec := (hS p).mp hpS
  have hp_dvd : p ∣ n := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hp_spec.2.2
  have hp128 : 128 ≤ p := (hS128 p hpS).1
  have hlt : p < 2100 := Nat.lt_of_le_of_lt hp (by decide : 300 < 2100)
  have hmem := hsmall p hp_spec.1 hp_dvd hlt
  clear * - hp hp128 h2p1 hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try omega
  rcases h2p1.eq_one_or_self_of_dvd 5 ⟨89, rfl⟩ with h | h <;> omega
