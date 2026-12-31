import OMAReductions.R_oeis_a081978_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Proof oeis-a081978.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1:
-- Vacuous: 322 < j ≤ 644 and j - 1 = 2^k force k = 9 and j = 513 = 3 * 171,
-- contradicting j.Prime.
-- Agent: Antigravity
-- Model: Gemini

theorem OMA.solution :
    OMA.R_oeis_a081978_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro j hlo hhi hp ⟨k, hk⟩
  have hk_ge : 9 ≤ k := by
    by_contra hlt
    have : 2 ^ k ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at this; omega
  have hk_le : k ≤ 9 := by
    by_contra hgt
    have : 2 ^ 10 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at this; omega
  have hk9 : k = 9 := by omega
  subst hk9
  have hj : j = 513 := by omega
  subst hj
  norm_num at hp
