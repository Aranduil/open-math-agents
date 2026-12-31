-- Credit: @GusEllerm

import OMAReductions.R_mo_264572_R3_H2_R1

open Real Filter

theorem OMA.solution : OMA.R_mo_264572_R3_H2_R1.H1 := by
  intro h
  have h1 := h (3 / 2) (by norm_num)
  filter_upwards [h1, eventually_ge_atTop 2] with n hn hge
  set q : ℝ := (10 : ℝ) ^ n
  have hqpos : 0 < q := by positivity
  have hqge : (100 : ℝ) ≤ q := by
    have : (10 : ℝ) ^ 2 ≤ (10 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hge
    linarith
  have hcast : (((10 ^ n : ℕ) : ℝ)) = q := by push_cast; rfl
  set p : ℤ := ⌊π * q⌋ + 1
  have hp_gt : π * q < (p : ℝ) := by
    push_cast [p]
    exact Int.lt_floor_add_one (π * q)
  have hspec := hn p
  rw [hcast] at hspec
  have habs : |π - (p : ℝ) / q| = ((p : ℝ) - π * q) / q := by
    have hneg : π - (p : ℝ) / q < 0 := by
      rw [sub_lt_zero, lt_div_iff₀ hqpos]
      exact hp_gt
    rw [abs_of_neg hneg]
    field_simp [hqpos.ne']
    ring
  rw [habs, lt_div_iff₀ hqpos] at hspec
  have hpi_sq : π ^ 2 < q := by
    have hpi4 : π < 4 := Real.pi_lt_four
    have hpi0 : 0 < π := Real.pi_pos
    nlinarith
  have hrpow : π * (1 / q) < q ^ (-(3 / 2 : ℝ)) * q := by
    have h1 : q ^ (-(3 / 2 : ℝ)) * q = q ^ (-(1 / 2 : ℝ)) := by
      conv_lhs => rhs; rw [← Real.rpow_one q]
      rw [← Real.rpow_add hqpos]
      norm_num
    rw [h1]
    have h2 : q ^ (-(1 / 2 : ℝ)) = (q ^ ((1 / 2 : ℝ)))⁻¹ := Real.rpow_neg hqpos.le _
    rw [h2, mul_one_div, div_lt_iff₀ hqpos]
    have h3 : q ^ ((1 / 2 : ℝ)) * q ^ ((1 / 2 : ℝ)) = q := by
      rw [← Real.rpow_add hqpos]
      norm_num
    have hsq_pos : 0 < q ^ ((1 / 2 : ℝ)) := Real.rpow_pos_of_pos hqpos _
    have h4 : (q ^ ((1 / 2 : ℝ)))⁻¹ * q = q ^ ((1 / 2 : ℝ)) := by
      field_simp [hsq_pos.ne']
      rw [sq]
      exact h3.symm
    rw [h4]
    have hpi_pos : 0 ≤ π := Real.pi_pos.le
    nlinarith [sq_nonneg (q ^ ((1 / 2 : ℝ)) - π)]
  have hp_eq : (p : ℝ) = (⌊π * q⌋ : ℝ) + 1 := by push_cast [p]; rfl
  linarith
