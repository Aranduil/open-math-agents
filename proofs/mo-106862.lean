import OMAStatements.S_mo_106862

open MeasureTheory OMA.S_mo_106862

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_106862.main) := by
  intro h
  let P : List (List (ℤ × ℕ × ℕ)) :=
    [[(1, 1, 0), (-2, 0, 0)], [(-1, 1, 0), (3, 0, 0)],
     [(1, 0, 1), (-2, 0, 0)], [(-1, 0, 1), (3, 0, 0)]]
  have hS : semialgSet P = Set.Icc (2 : ℝ) 3 ×ˢ Set.Icc (2 : ℝ) 3 := by
    ext z
    rw [Set.mem_prod]
    norm_num [semialgSet, P, evalPoly2, Set.mem_Icc, and_assoc]
  have hv : volume (semialgSet P) = 1 := by
    rw [hS, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    norm_num
  have hc : truncatedGridCover (semialgSet P) 1 = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro z hz
    simp only [truncatedGridCover, Set.mem_iUnion, Finset.mem_Ico] at hz
    obtain ⟨i, hi, j, _, ⟨w, hw, hg⟩, _⟩ := hz
    rw [hS] at hw
    have hx : 2 ≤ w.1 := hw.1.1
    norm_num at hi
    have hi' : (i : ℝ) < 1 := by exact_mod_cast hi.2
    have hu : w.1 ≤ ((i + 1 : ℤ) : ℝ) / (↑(1 : ℕ) : ℝ) := hg.1.2
    norm_num at hu
    linarith
  have hle := h P (by rw [hv]; exact ENNReal.one_lt_top) 1 le_rfl
  rw [hv, hc, measure_empty] at hle
  exact one_pos.not_ge hle
