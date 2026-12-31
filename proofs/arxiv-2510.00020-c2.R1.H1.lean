import OMAReductions.R_arxiv_2510_00020_c2_R1

theorem OMA.solution : OMA.R_arxiv_2510_00020_c2_R1.H1 := by
  intro a _ _ _
  let p : Polynomial ℚ := Polynomial.X ^ 2 + (1 - Polynomial.X) ^ 2 + Polynomial.C (a ^ 2)
  have hpeq : p = Polynomial.C 2 * Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X +
      Polynomial.C (1 + a ^ 2) := by
    simp only [p, map_add, map_one, map_ofNat]
    ring
  have hdeg : p.natDegree = 2 := by
    rw [hpeq]
    compute_degree!
  have hnotunit : ¬ IsUnit p := by
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hnotunit, fun f g hfg => ?_⟩
  have hne : p ≠ 0 := by
    intro hz
    rw [hz, Polynomial.natDegree_zero] at hdeg
    omega
  have hf0 : f ≠ 0 := fun hz => hne (by dsimp only [p]; rw [hfg, hz, zero_mul])
  have hg0 : g ≠ 0 := fun hz => hne (by dsimp only [p]; rw [hfg, hz, mul_zero])
  have hds : f.natDegree + g.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul hf0 hg0, ← hfg, hdeg]
  by_cases hfd : f.natDegree = 0
  · left
    exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by
      rw [Polynomial.degree_eq_natDegree hf0, hfd]; rfl)
  · by_cases hgd : g.natDegree = 0
    · right
      exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by
        rw [Polynomial.degree_eq_natDegree hg0, hgd]; rfl)
    · exfalso
      have hfd1 : f.natDegree = 1 := by omega
      obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one
        (by rw [Polynomial.degree_eq_natDegree hf0, hfd1]; rfl)
      have hp_root : Polynomial.eval r p = 0 := by
        dsimp only [p]
        rw [hfg, Polynomial.eval_mul, show Polynomial.eval r f = 0 from hr, zero_mul]
      simp only [p, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C] at hp_root
      nlinarith [sq_nonneg (2 * r - 1), sq_nonneg a]
