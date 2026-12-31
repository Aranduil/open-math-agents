import OMAReductions.R_BingBorsuk_bing_borsuk_conjecture_R1_H1_R1_H2_R1

-- Step BingBorsuk.bing_borsuk_conjecture.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction BingBorsuk.bing_borsuk_conjecture.R1.H1.R1.H2.R1
-- Credit: @huurou
-- H2 := ∀ n : ℕ, 300 < n → (n = 1 ∨ n = 2) →     ∀ (Y : Type) [TopologicalSpace Y] [ConnectedSpace Y] [MetrizableSpace Y]       [HomogeneousSpace Y] [LocallyCompactSpace Y],       LocallyContractibleSpace Y → HasLebesgueCoveringDimensionEq Y n →       Nonempty (ChartedSpace (Fin n → ℝ) Y)

theorem OMA.solution : OMA.R_BingBorsuk_bing_borsuk_conjecture_R1_H1_R1_H2_R1.H2 := by
  intro n hgt h12
  rcases h12 with rfl | rfl <;> omega
