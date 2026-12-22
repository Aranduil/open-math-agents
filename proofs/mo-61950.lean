import OMAStatements.S_mo_61950
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_61950.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · infer_instance
  · infer_instance
  · intro h
    rcases h Complex.I with ⟨r, hr⟩
    have h01 : (0 : ℝ) = 1 := by
      simpa using congrArg Complex.im hr
    exact zero_ne_one h01
  · refine ⟨fun f => ?_⟩
    have hsq : f Complex.I * f Complex.I = -1 := by
      calc
        f Complex.I * f Complex.I = f (Complex.I * Complex.I) :=
          (map_mul f Complex.I Complex.I).symm
        _ = f (-1) := congrArg f Complex.I_mul_I
        _ = -1 := by simp
    nlinarith [mul_self_nonneg (f Complex.I)]
  · exact ⟨AlgHom.id ℝ ℂ⟩
