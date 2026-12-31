import OMAStatements.S_mo_231675
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_231675.main := by
  intro d t hd
  refine ⟨fun x => ?_, by simp⟩
  have : (0:ℝ) < d := by exact_mod_cast hd
  rw [div_le_iff₀ this, mul_comm]
  exact_mod_cast Iff.rfl
