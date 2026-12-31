import OMAStatements.S_mo_331213
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_331213.main := by
  intro p₁ p₂ u₁ φ φ₁ hφ hp₂
  nlinarith [mul_nonneg (mul_nonneg hφ hp₂) (sq_nonneg u₁)]
