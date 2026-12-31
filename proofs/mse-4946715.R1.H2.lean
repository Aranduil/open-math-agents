import OMAReductions.R_mse_4946715_R1

open OMA.S_mse_4946715

theorem OMA.solution : OMA.R_mse_4946715_R1.H2 := by
  intro n
  constructor
  · intro hunb
    refine Set.infinite_of_not_bddAbove ?_
    intro ⟨M, hM⟩
    obtain ⟨j, hj⟩ := hunb M
    exact not_lt_of_ge (hM ⟨j, rfl⟩) hj
  · intro hinf M
    by_contra hle
    push Not at hle
    have hsub : (Set.range fun j : ℕ => f^[j] n) ⊆ Set.Iic M := by
      rintro _ ⟨j, rfl⟩
      exact hle j
    exact hinf ((Set.finite_Iic M).subset hsub)
