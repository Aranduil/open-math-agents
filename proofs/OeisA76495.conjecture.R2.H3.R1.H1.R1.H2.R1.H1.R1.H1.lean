import OMAReductions.R_OeisA76495_conjecture_R2_H3_R1_H1_R1_H2_R1_H1_R1

-- Vacuous: the hypotheses ask for m <= 300 with 5 ^ 12 dividing m, since 12 <= m.factorization 5.
-- But 5 ^ 12 = 244140625, so m would have to be at least that.

set_option maxHeartbeats 400000 in
theorem OMA.solution : OMA.R_OeisA76495_conjecture_R2_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro m hm hodd _ _ _ hfac _
  exfalso
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hodd)
  have h1 : (5 : ℕ) ^ 12 ∣ 5 ^ m.factorization 5 := pow_dvd_pow 5 hfac
  have h2 : (5 : ℕ) ^ m.factorization 5 ∣ m := Nat.ordProj_dvd m 5
  have h3 : (5 : ℕ) ^ 12 ≤ m := Nat.le_of_dvd hm0 (h1.trans h2)
  have : (244140625 : ℕ) ≤ 300 := by
    calc (244140625 : ℕ) = 5 ^ 12 := by norm_num
      _ ≤ m := h3
      _ ≤ 300 := hm
  norm_num at this
