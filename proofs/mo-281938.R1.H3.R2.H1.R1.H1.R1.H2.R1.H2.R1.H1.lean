import OMAReductions.R_mo_281938_R1_H3_R2_H1_R1_H1_R1_H2_R1_H2_R1

-- Credit: @vavo

theorem OMA.solution : OMA.R_mo_281938_R1_H3_R2_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro q a lo hi _ _ _ lower upper _ _ _
  have ha : 10 ≤ a := by
    by_contra! h
    have : 2^a ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show a ≤ 9 by omega)
    omega
  have hb : a ≤ 14 := by
    by_contra! h
    have h₁ : 2147483648 ≤ 2^(2*a+1) :=
      Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 31 ≤ 2*a+1 by omega)
    have h₂ : q^3 ≤ 1728000000 := Nat.pow_le_pow_left hi 3
    omega
  interval_cases a
  · exact ⟨1, 8, by decide, Or.inl ⟨by decide, by rw [pow_one]; omega⟩⟩
  · exact ⟨1, 8, by decide, Or.inl ⟨by decide, by rw [pow_one]; omega⟩⟩
  · exact ⟨1, 9, by decide, Or.inl ⟨by decide, by rw [pow_one]; omega⟩⟩
  · by_cases h : q ≤ 654
    · exact ⟨235, 2198, by decide, Or.inr ⟨by decide +kernel,
        lt_of_le_of_lt (Nat.pow_le_pow_left h 235) (by decide +kernel)⟩⟩
    · exact ⟨31, 290, by decide, Or.inl ⟨by decide +kernel,
        lt_of_lt_of_le (by decide +kernel) (Nat.pow_le_pow_left (show 655 ≤ q by omega) 31)⟩⟩
  · by_cases h : q ≤ 1057
    · exact ⟨43, 432, by decide, Or.inr ⟨by decide +kernel,
        lt_of_le_of_lt (Nat.pow_le_pow_left h 43) (by decide +kernel)⟩⟩
    · exact ⟨64, 643, by decide, Or.inl ⟨by decide +kernel,
        lt_of_lt_of_le (by decide +kernel) (Nat.pow_le_pow_left (show 1058 ≤ q by omega) 64)⟩⟩
