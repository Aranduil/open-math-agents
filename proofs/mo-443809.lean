import OMAStatements.S_mo_443809
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443809.main) := by
  intro h
  obtain ⟨c, hc⟩ := h 2 !![1, 0; 0, -1]
    ((Matrix.isUnit_iff_isUnit_det _).mpr (by simp [Matrix.det_fin_two]))
  have h1 := hc (1 - c) (by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det]
    simp [Matrix.det_fin_two, Algebra.algebraMap_eq_smul_one])
  have h2 := hc (1 + c) (by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det]
    simp [Matrix.det_fin_two, Algebra.algebraMap_eq_smul_one])
  have h3 := norm_add_le (1 - c) (1 + c)
  have e : (1 - c) + (1 + c) = 2 := by ring
  have e2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [e, e2] at h3
  linarith
