import OMAStatements.S_mo_336842

/-! Use a one by one sign matrix and collapse all indices by subsingleton elimination.
Based on the earlier proof in the Left to Solve repository. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_336842.main) := by
  intro h
  have I : OMA.S_mo_336842.IsIrreducible (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    fun i j => ⟨1, one_pos, by simp [Subsingleton.elim i j]⟩
  obtain ⟨σ, e⟩ := h 1 1 1 (-1) (by simp) (by simp) I I (by simp) (by simp)
  specialize e 0 0
  split at e <;> norm_num at e
