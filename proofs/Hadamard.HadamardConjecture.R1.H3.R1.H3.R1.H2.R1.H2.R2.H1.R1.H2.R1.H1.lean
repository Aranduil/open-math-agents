import OMAReductions.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H2_R1_H2_R2_H1_R1_H2_R1

theorem OMA.solution :
    OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H2_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro k hk hodd _ _ h4k h2k _ hpp hmod4 har _ _ _ _ hnp
  rcases hpp with ⟨p, m, hp, hm, rfl⟩
  replace hp : p.Prime := Nat.prime_iff.mpr hp
  have hm2 : 2 ≤ m := by
    by_contra h
    have hm1 : m = 1 := by omega
    subst hm1
    exact hnp (by simpa using hp)
  have hp2 : p ≠ 2 := by
    rintro rfl
    rcases hodd with ⟨t, ht⟩
    have : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
    omega
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hp17 : p ≤ 17 := by
    have hsq : p ^ 2 ≤ 300 := (Nat.pow_le_pow_right hp.pos hm2).trans hk
    nlinarith
  have hm5 : m ≤ 5 := by
    by_contra h
    have : 3 ^ 6 ≤ p ^ m := (Nat.pow_le_pow_right (by norm_num) (by omega)).trans
      (Nat.pow_le_pow_left hp3 m)
    omega
  exfalso
  have hp_cases : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 := by
    interval_cases p <;> first | omega | (norm_num at hp)
  rcases hp_cases with rfl | rfl | rfl | rfl | rfl | rfl
  · interval_cases m
    · exact h2k ⟨17, 1, Nat.prime_iff.mp (by norm_num), by norm_num, by norm_num⟩
    · norm_num at hmod4
    · exact har ⟨0, 79, ⟨79, 1, Nat.prime_iff.mp (by norm_num), by norm_num, by norm_num⟩,
        Or.inl (by norm_num), by norm_num⟩
    · norm_num at hmod4
  · interval_cases m
    · exact h2k ⟨7, 2, Nat.prime_iff.mp (by norm_num), by norm_num, by norm_num⟩
    · exact h4k ⟨499, 1, Nat.prime_iff.mp (by norm_num), by norm_num, by norm_num⟩
    · norm_num at hk
    · norm_num at hk
  · interval_cases m
    · exact h2k ⟨97, 1, Nat.prime_iff.mp (by norm_num), by norm_num, by norm_num⟩
    · norm_num at hk
    · norm_num at hk
    · norm_num at hk
  · interval_cases m
    · exact h2k ⟨241, 1, Nat.prime_iff.mp (by norm_num), by norm_num, by norm_num⟩
    · norm_num at hk
    · norm_num at hk
    · norm_num at hk
  · interval_cases m
    · exact h2k ⟨337, 1, Nat.prime_iff.mp (by norm_num), by norm_num, by norm_num⟩
    · norm_num at hk
    · norm_num at hk
    · norm_num at hk
  · interval_cases m
    · exact h2k ⟨577, 1, Nat.prime_iff.mp (by norm_num), by norm_num, by norm_num⟩
    · norm_num at hk
    · norm_num at hk
    · norm_num at hk
