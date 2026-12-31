import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R1_H2_R2.H1 := by
  refine ⟨fun q e h => ?_, fun a ha => by simpa using ha.nat_add_dvd_pow_add_pow 1 2⟩
  have h' : q ^ e % 3 = 2 := by omega
  rw [Nat.pow_mod] at h'
  have := Nat.mod_lt q three_pos
  interval_cases hr : q % 3
  · rcases e.eq_zero_or_pos with rfl | he
    · simp at h'
    · simp [he.ne'] at h'
  · simp at h'
  · refine ⟨rfl, Nat.not_even_iff_odd.1 fun ⟨k, hk⟩ => ?_⟩
    rw [hk, ← two_mul, pow_mul, Nat.pow_mod] at h'
    simp at h'
