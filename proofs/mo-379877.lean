import OMAStatements.S_mo_379877
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_379877.main := by
  intro p q hp hq
  refine ⟨-(p : ℤ), q, Or.inr ⟨p, hp, Or.inr rfl⟩, Or.inr ⟨q, hq, Or.inl rfl⟩,
    by exact_mod_cast hq.ne_zero, ?_⟩
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne_zero
  push_cast
  field_simp
  ring
