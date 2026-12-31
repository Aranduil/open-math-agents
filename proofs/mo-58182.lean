import OMAStatements.S_mo_58182
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_58182.main := by
  intro c N M hc
  have h : ∀ k : ℕ, Complex.exp ((k : ℂ) * c) = Complex.exp c ^ k := fun k => Complex.exp_nat_mul c k
  simp_rw [h]
  exact geom_sum_Ico hc (by omega)
