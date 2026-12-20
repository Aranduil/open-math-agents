import OMAReductions.R_Erdos853_erdos_853_parts_ii_R2
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos853_erdos_853_parts_ii_R2.H1 := by
  intro h
  rw [Filter.tendsto_atTop]
  intro b
  obtain ⟨N, hN⟩ := h ⌈b⌉₊
  filter_upwards [Filter.eventually_ge_atTop (N + 2)] with n hn
  have hl := Real.log_pos (show (1 : ℝ) < n by exact_mod_cast (by omega : 1 < n))
  have h1 := Real.log_le_log (pow_pos (by exact_mod_cast (by omega : 0 < n)) _)
    (show (n : ℝ) ^ ⌈b⌉₊ ≤ 2 ^ Erdos853.r n by exact_mod_cast hN n (by omega))
  rw [Real.log_pow, Real.log_pow] at h1
  rw [le_div_iff₀ hl]
  linarith [mul_le_mul_of_nonneg_right (Nat.le_ceil b) hl.le, mul_le_mul_of_nonneg_left
    (show Real.log 2 ≤ 1 by linarith [Real.log_two_lt_d9]) (Nat.cast_nonneg (α := ℝ) (Erdos853.r n))]
