import OMAReductions.R_oeis_a085495_R3_H1_R2_H1_R1

-- Step oeis-a085495.R3.H1.R2.H1.R1.H2: hypothesis H2 of reduction oeis-a085495.R3.H1.R2.H1.R1
-- Credit: @huurou
-- H2 := ∀ n : ℕ, 300 < n → (n = 2 ∨ n = 4 ∨ n = 6) →     ∀ G : Subgroup (GL (Fin n) ℚ), Finite G →     (∀ x : G, GeneralLinearGroup.det x.val = 1) →     (∀ K : Subgroup (GL (Fin n) ℚ), Finite K → ¬ G < K) →     (∀ W : Submodule ℚ (Fin n → ℚ),       (∀ g : G, W.map g.val.val.mulVecLin ≤ W) → W = ⊥ ∨ W = ⊤) →     False

theorem OMA.solution : OMA.R_oeis_a085495_R3_H1_R2_H1_R1.H2 := by
  intro n hlarge hcases
  exact False.elim (by omega)
