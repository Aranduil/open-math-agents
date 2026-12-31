import OMAStatements.S_mo_380192
import Mathlib

open OMA.S_mo_380192

theorem OMA.solution : type_of% @OMA.S_mo_380192.main := by
  intro a k j hjk
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hjk
  refine ⟨a ^ j * (c : ℤ), ?_⟩
  have hj : (j.factorial : ℚ) ≠ 0 := by positivity
  rw [hc]
  push_cast
  field_simp <;> ring
