import OMAStatements.S_mse_2066932
import Mathlib

open OMA.S_mse_2066932

theorem OMA.solution : type_of% @OMA.S_mse_2066932.main := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := by rw [Real.sq_sqrt]; norm_num
  have h2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := by rw [Real.sq_sqrt]; norm_num
  have h7 : Real.sqrt 7 ^ 2 = 7 := by rw [Real.sq_sqrt]; norm_num
  have h11 : Real.sqrt (Real.sqrt 11) ^ 4 = 11 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]
  dsimp only
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · have h3p : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by nlinarith [h2]
    have h4p : Real.sqrt 2 ^ 4 = 4 := by nlinarith [h2]
    have h5p : Real.sqrt 2 ^ 5 = 4 * Real.sqrt 2 := by
      rw [show (5 : ℕ) = 3 + 2 by norm_num, pow_add, h3p, h2]; ring
    have hu : 9 * (1 - 2 * Real.sqrt 2) ^ 2 / (1 + Real.sqrt 2) ^ 4 =
        2241 - 1584 * Real.sqrt 2 := by
      field_simp
      ring_nf
      nlinarith [h2, h3p, h4p, h5p]
    rw [hu]
    nlinarith [h2]
  · have hv : 3 / (4 * Real.sqrt 2) * (1 + Real.sqrt 2) =
        3 * (2 + Real.sqrt 2) / 8 := by
      field_simp
      ring_nf
      nlinarith [h2]
    rw [hv]
    nlinarith [h2]
  · rw [div_pow, mul_pow, h3]; norm_num
  · rw [div_pow, mul_pow, h7]; norm_num
  · rw [div_pow, mul_pow, h11]; norm_num
