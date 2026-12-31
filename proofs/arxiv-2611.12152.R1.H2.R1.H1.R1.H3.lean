import OMAReductions.R_arxiv_2611_12152_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).
-- Extract the coefficient at m and use (2m+2)!/(2m)! = (2m+1)(2m+2).

open Polynomial

namespace PairedZeroBound

theorem euler_coeff (P : ℝ[X]) (m : ℕ) :
    (X * derivative P).coeff m = m * P.coeff m := by
  cases m with
  | zero => simp
  | succ n => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]

theorem norm_step {m : ℕ} {x y : ℝ}
    (h : x ≤ 2 * (2*(m : ℝ)+1) * (m+1) * y) :
    ((2*m).factorial : ℝ) * x ≤ ((2*(m+1)).factorial : ℝ) * y := by
  rw [show 2*(m+1) = 2*m+1+1 by omega,Nat.factorial_succ,Nat.factorial_succ]
  push_cast
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (2*m).factorial)).trans_eq (by ring)

end PairedZeroBound

theorem OMA.solution : OMA.R_arxiv_2611_12152_R1_H2_R1_H1_R1.H3 := by
  intro m P v hp hc h hlog
  rw [coeff_sub,mul_assoc,coeff_C_mul,add_mul,coeff_add,coeff_C_mul,
    PairedZeroBound.euler_coeff,coeff_derivative,coeff_C_mul] at h
  apply PairedZeroBound.norm_step
  apply le_of_mul_le_mul_left _ (show 0 < P.eval v * (2*(m : ℝ)+1) by positivity)
  have h' := mul_le_mul_of_nonneg_right hlog hc
  dsimp only [v] at *
  linear_combination 2*h + h'
