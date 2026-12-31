import OMAStatements.S_mo_263432
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_263432.main := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro x y h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (y - 1/2), sq_nonneg (x - 1/2)]
  · intro x₁ y₁ x₂ y₂ a1 b1 c1 d1 a2 b2 c2 d2
    nlinarith [mul_nonneg a1 a2, mul_nonneg c1 c2, mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 b2),
      mul_nonneg (sub_nonneg.2 d1) (sub_nonneg.2 d2)]
