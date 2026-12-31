import OMAReductions.R_oeis_a027697_R1_H1_R1_H1_R1

/-! Chebyshev's elementary bounds at fourth powers. -/
-- Credit: @artnoage
-- Source: https://oeis.org/A027697

open Chebyshev Real

theorem OMA.solution : OMA.R_oeis_a027697_R1_H1_R1_H1_R1.H1 := by
  intro n hn
  have large : (1000:ℝ) ≤ n := by exact_mod_cast hn
  have pos : (0:ℝ) < n := by linarith
  have one : (1:ℝ) ≤ n := by linarith
  have low := psi_ge (n^4)
  push_cast at low ⊢
  have high := psi_sub_theta_le (x := (n:ℝ)^4) (one_le_pow₀ one)
  have root : √((n:ℝ)^4) = (n:ℝ)^2 := by
    rw [show (n:ℝ)^4 = ((n:ℝ)^2)^2 by ring, sqrt_sq (by positivity)]
  rw [root,log_pow] at high
  have small : log ((n:ℝ)^4 + 1) ≤ 4 * n := by
    calc
      _ ≤ log (((n:ℝ)+1)^4) := log_le_log (by positivity) (by
        nlinarith [sq_nonneg (n:ℝ),show 0 ≤ (n:ℝ)^3 by positivity])
      _ ≤ 4 * n := by
        rw [log_pow]
        norm_num
        linarith [log_le_sub_one_of_pos (show 0 < (n:ℝ)+1 by positivity)]
  have lc : log (n:ℝ) ≤ n := by linarith [log_le_sub_one_of_pos pos]
  have lt := mul_le_mul_of_nonneg_left lc (sq_nonneg (n:ℝ))
  have cubic := le_self_pow₀ one (by decide : (3:ℕ) ≠ 0)
  have quart := mul_le_mul_of_nonneg_right large (show 0 ≤ (n:ℝ)^3 by positivity)
  have l2 := mul_le_mul_of_nonneg_left log_two_gt_d9.le (show 0 ≤ (n:ℝ)^4 by positivity)
  norm_num at high
  linarith only [low,high,small,lt,cubic,quart,l2]
