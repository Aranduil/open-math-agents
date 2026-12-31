import OMAStatements.S_mo_472989

theorem OMA.solution : type_of% @OMA.S_mo_472989.main := by
  intro n a c B hB A
  refine ⟨hB.eigenvalues, fun i => Sum.elim 0 (⇑(hB.eigenvectorBasis i)), ?_, ?_⟩
  · intro i
    simp only [A, Matrix.fromBlocks_mulVec]
    have h := hB.mulVec_eigenvectorBasis i
    ext (x | x)
    · simp
    · simp [h]
  · intro i j
    have h := (orthonormal_iff_ite.mp hB.eigenvectorBasis.orthonormal) i j
    simp [dotProduct, Fintype.sum_sum_type]
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using h
