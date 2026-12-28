import OMAStatements.S_mo_454227

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_454227.main) := by
  intro h
  obtain ⟨x, w, hm⟩ := h 3 (by norm_num)
  have hm : ∀ k : ℕ, k ≤ 3 → ∑ i : Fin 2, w i * x i ^ k = if Even k then (2 : ℚ) / (k + 1) else 0 := hm
  have h0 := hm 0
  have h1 := hm 1
  have h2 := hm 2
  have h3 := hm 3
  norm_num [Fin.sum_univ_two] at h0 h1 h2 h3
  exact (by decide +kernel : ¬ IsSquare (3 : ℚ)) ⟨3 * x 0, by linear_combination -((9/2) * (h2 - (x 0 + x 1) * h1 + x 0 * x 1 * h0) + 27/2 * x 0 * (h3 - (x 0 + x 1) * h2 + x 0 * x 1 * h1))⟩
