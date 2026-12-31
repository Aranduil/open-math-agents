import OMAReductions.R_arxiv_2611_12152_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
Credit: @mjkang-estrella (Codex, gpt-6.3-astra).
Lower bounds for the two logarithms at the first eligible conductor.
All decimal constants used in the comparisons are rational numbers.
-/
namespace ConductorCut

lemma low : (73/20:ℝ) < Real.log (98*(1+1/4)/Real.pi) := by
  rw [Real.lt_log_iff_exp_lt (by positivity)]
  have h := Real.exp_bound_div_one_sub_of_interval
    (by norm_num : (0:ℝ) ≤ 13/640) (by norm_num)
  have he : Real.exp 1 ≤ (2719/1000:ℝ) := by linarith [Real.exp_one_lt_d9]
  rw [show (73/20:ℝ) = (↑(3:ℕ):ℝ)*1 + (↑(32:ℕ):ℝ)*(13/640) by norm_num,
      Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul]
  refine lt_of_le_of_lt (mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le he 3)
    (pow_le_pow_left₀ (Real.exp_pos _).le h 32) (by positivity) (by positivity)) ?_
  rw [lt_div_iff₀ Real.pi_pos]
  refine lt_trans (mul_lt_mul_of_pos_left Real.pi_lt_d2 (by positivity)) ?_
  norm_num

lemma high : (41/10:ℝ) < Real.log (98*(2+1/4)/Real.pi) := by
  rw [Real.lt_log_iff_exp_lt (by positivity)]
  have h := Real.exp_bound_div_one_sub_of_interval
    (by norm_num : (0:ℝ) ≤ 1/10) (by norm_num)
  have he : Real.exp 1 ≤ (2719/1000:ℝ) := by linarith [Real.exp_one_lt_d9]
  rw [show (41/10:ℝ) = (↑(4:ℕ):ℝ)*1 + 1/10 by norm_num,
      Real.exp_add,Real.exp_nat_mul]
  refine lt_of_le_of_lt (mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le he 4)
    h (by positivity) (by positivity)) ?_
  rw [lt_div_iff₀ Real.pi_pos]
  refine lt_trans (mul_lt_mul_of_pos_left Real.pi_lt_d2 (by positivity)) ?_
  norm_num

end ConductorCut

theorem OMA.solution : OMA.R_arxiv_2611_12152_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro N m hn hm
  have hN : 98 ≤ (N:ℝ) := by exact_mod_cast (show 98 ≤ N by omega)
  by_cases e : m = 1
  · subst m
    have hl := ConductorCut.low.trans_le (Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hN
        (by norm_num : 0 ≤ (1+1/4:ℝ))) Real.pi_pos.le))
    norm_num at hl ⊢
    linarith
  · have hm' : (2:ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
    have hl := ConductorCut.high.trans_le (Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_right (mul_le_mul hN (add_le_add_left hm' (1/4:ℝ))
        (by positivity) (by positivity)) Real.pi_pos.le))
    have h1 : (4*(m:ℝ)+1)/(2*(m:ℝ)+1) < 2 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have h2 : (4:ℝ) ≤ 4^(m-1) := by
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4)
        (show 1 ≤ m-1 by omega)
    have h3 := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 157/1000)
      (by norm_num) h2
    linarith
