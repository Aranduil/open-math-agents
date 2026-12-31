import OMAStatements.S_arxiv_2501_00344
import Mathlib
open OMA.S_arxiv_2501_00344
 theorem OMA.solution : type_of% @OMA.S_arxiv_2501_00344.main := by
  intro τ hτ
  have hn : 0 < nu τ := by
    unfold nu
    apply one_div_pos.mpr
    apply Real.rpow_pos_of_pos
    exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  constructor
  · unfold profile
    simp only [mul_zero, zero_add]
    rw [← Real.rpow_mul hn.le]
    norm_num
  · intro x hx
    have hu : 0 < (3 / 2 : ℝ) * x + nu τ ^ (3 / 2 : ℝ) := by positivity
    have hd := (((hasDerivAt_id x).const_mul (3 / 2 : ℝ)).add_const
      (nu τ ^ (3 / 2 : ℝ))).rpow_const (p := (2 / 3 : ℝ)) (Or.inl (ne_of_gt hu))
    have hd' := hd.sub_const (nu τ)
    apply hd'.congr_deriv
    unfold profile
    rw [show nu τ + (((3 / 2 : ℝ) * x + nu τ ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) - nu τ) =
      ((3 / 2 : ℝ) * x + nu τ ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) by ring]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hu.le]
    norm_num
    rw [one_div, ← Real.rpow_neg hu.le]
