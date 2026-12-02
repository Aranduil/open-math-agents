import OMAStatements.S_mo_231678

-- Credit: @Aranduil
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_231678.main := by
  classical
  intro M N _ _ _ _ _ _ A _ hrow
  refine ⟨fun _ => 0, fun _ => ?_, ?_⟩
  · exact Matrix.isHermitian_zero
  intro μ _
  simp only [smul_zero, sub_zero]
  change 1 ≤ spectralRadius ℂ (A.map Complex.ofReal * blockDiagonal (1 : N → Matrix M M ℂ))
  rw [blockDiagonal_one, Matrix.mul_one]
  have hspec : (1 : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) := by
    rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := (1 : M × N → ℂ))
    refine ⟨?_, one_ne_zero⟩
    rw [Module.End.mem_eigenspace_iff]
    ext i
    simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct] using
      congrArg Complex.ofReal (hrow i)
  apply le_iSup₂_of_le (1 : ℂ) hspec
  simp
