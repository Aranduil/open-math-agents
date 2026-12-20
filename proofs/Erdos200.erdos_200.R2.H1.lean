import OMAReductions.R_Erdos200_erdos_200_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos200_erdos_200_R2.H1 := by
  intro h
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hl2 := Real.log_pos one_lt_two
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (c * Real.log 2))
  obtain ⟨N, hN⟩ := h m (Nat.cast_pos.1 ((by positivity : (0 : ℝ) < 1 / (c * Real.log 2)).trans hm))
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  rw [div_lt_iff₀ (by positivity)] at hm
  have h3 := Real.log_le_log (by positivity)
    (show (2 : ℝ) ^ (m * Erdos200.longestPrimeArithmeticProgressions n) ≤ n by exact_mod_cast hN n hn)
  rw [Real.log_pow] at h3
  push_cast at h3
  rw [Real.norm_natCast, Real.norm_of_nonneg (Real.log_natCast_nonneg n)]
  linarith [mul_le_mul_of_nonneg_left h3 hc.le,
    mul_nonneg (sub_nonneg.2 hm.le) (Nat.cast_nonneg (α := ℝ) (Erdos200.longestPrimeArithmeticProgressions n))]
