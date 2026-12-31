import OMAReductions.R_OeisA76495_conjecture_R2_H3_R1_H1_R1_H2_R1_H2_R1

-- Vacuous: the hypotheses ask for m <= 300 with 7 ^ 4 dividing m, since 4 <= m.factorization 7.
-- But 7 ^ 4 = 2401 > 300.

set_option maxHeartbeats 400000 in
theorem OMA.solution : OMA.R_OeisA76495_conjecture_R2_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro m hm hodd _ _ _ hfac _
  exfalso
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hodd)
  have h1 : (7 : ℕ) ^ 4 ∣ 7 ^ m.factorization 7 := pow_dvd_pow 7 hfac
  have h2 : (7 : ℕ) ^ m.factorization 7 ∣ m := Nat.ordProj_dvd m 7
  have h3 : (7 : ℕ) ^ 4 ≤ m := Nat.le_of_dvd hm0 (h1.trans h2)
  have : (2401 : ℕ) ≤ 300 := by
    calc (2401 : ℕ) = 7 ^ 4 := by norm_num
      _ ≤ m := h3
      _ ≤ 300 := hm
  norm_num at this
