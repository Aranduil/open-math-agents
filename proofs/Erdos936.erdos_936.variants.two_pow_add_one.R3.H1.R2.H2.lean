import OMAReductions.R_Erdos936_erdos_936_variants_two_pow_add_one_R3_H1_R2

-- Step Erdos936.erdos_936.variants.two_pow_add_one.R3.H1.R2.H2: hypothesis H2 of reduction Erdos936.erdos_936.variants.two_pow_add_one.R3.H1.R2
-- Credit: @Stewasev
-- H2 := ∀ a b : ℕ, a.Coprime b →     (a ^ 2 + a * b + b ^ 2).Coprime (a * b * (a + b))

theorem OMA.solution : OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R3_H1_R2.H2 := by
  intro a b hab
  have ha : (a ^ 2 + a * b + b ^ 2).Coprime a := by
    have h : a ^ 2 + a * b + b ^ 2 = b ^ 2 + (a + b) * a := by ring
    rw [h, Nat.coprime_add_mul_right_left]
    exact hab.symm.pow_left 2
  have hb : (a ^ 2 + a * b + b ^ 2).Coprime b := by
    have h : a ^ 2 + a * b + b ^ 2 = a ^ 2 + (a + b) * b := by ring
    rw [h, Nat.coprime_add_mul_right_left]
    exact hab.pow_left 2
  have hab' : (a ^ 2 + a * b + b ^ 2).Coprime (a + b) := by
    have h : a ^ 2 + a * b + b ^ 2 = b ^ 2 + a * (a + b) := by ring
    rw [h, Nat.coprime_add_mul_right_left, add_comm a b]
    exact (Nat.coprime_self_add_right.mpr hab.symm).pow_left 2
  exact (ha.mul_right hb).mul_right hab'
