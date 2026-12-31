import OMAStatements.S_mo_172405
import Mathlib

open Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_172405.main := by
  intro G _ A a ha
  refine Set.mem_mul.mpr ⟨a * a⁻¹, Set.mem_mul.mpr ⟨a, ha, a⁻¹, Set.inv_mem_inv.mpr ha, rfl⟩,
    a, ha, by group⟩
