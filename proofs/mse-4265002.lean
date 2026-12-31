import OMAStatements.S_mse_4265002
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4265002.main := by
  intro n q s t i k hi h₁ h₂ h₃
  refine ⟨?_, ?_⟩
  · linear_combination (-(q - 1)) * h₁ + q * h₂ + i * h₃
  · have h2i : (2 * i) ≠ 0 := mul_ne_zero two_ne_zero hi
    rw [eq_div_iff h2i]
    linear_combination (-i) * h₁ + (-2) * h₂
