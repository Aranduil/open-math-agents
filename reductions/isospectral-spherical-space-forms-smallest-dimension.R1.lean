import OMAStatements.S_isospectral_spherical_space_forms_smallest_dimension

-- Reduction isospectral-spherical-space-forms-smallest-dimension.R1
-- Ikeda harmonic-to-homogeneous (Molien) spectral reduction:
--   H1: G-invariant spherical-harmonic decomposition
--       finrank(P_k^G) = finrank(H_k^G) + finrank(P_{k-2}^G) for finite G <= O(8);
--   H2: existence of non-isomorphic free finite G1, G2 <= O(8) with matching
--       invariant-polynomial dimensions in every degree (equal Molien series).

namespace OMA.R_isospectral_spherical_space_forms_smallest_dimension_R1

open OMA.S_isospectral_spherical_space_forms_smallest_dimension MvPolynomial

/-- G-invariant spherical-harmonic dimension recursion for finite subgroups of `O(8)`:
`H_k^G = P_k^G` for `k ≤ 1`, and `dim P_{k+2}^G = dim H_{k+2}^G + dim P_k^G` for all `k`. -/
def H1 : Prop :=
  ∀ G : Subgroup (Matrix.orthogonalGroup (Fin 8) ℝ), Finite G →
    (∀ k : ℕ, k ≤ 1 →
      Module.finrank ℝ (invHarm 8 k G) =
        Module.finrank ℝ ((homogeneousSubmodule (Fin 8) ℝ k ⊓
          ⨅ g : G, LinearMap.ker ((sub 8 (g.1 : Matrix (Fin 8) (Fin 8) ℝ)).toLinearMap - LinearMap.id) : Submodule ℝ (MvPolynomial (Fin 8) ℝ)))) ∧
    (∀ k : ℕ,
      Module.finrank ℝ ((homogeneousSubmodule (Fin 8) ℝ (k + 2) ⊓
        ⨅ g : G, LinearMap.ker ((sub 8 (g.1 : Matrix (Fin 8) (Fin 8) ℝ)).toLinearMap - LinearMap.id) : Submodule ℝ (MvPolynomial (Fin 8) ℝ))) =
      Module.finrank ℝ (invHarm 8 (k + 2) G) +
      Module.finrank ℝ ((homogeneousSubmodule (Fin 8) ℝ k ⊓
        ⨅ g : G, LinearMap.ker ((sub 8 (g.1 : Matrix (Fin 8) (Fin 8) ℝ)).toLinearMap - LinearMap.id) : Submodule ℝ (MvPolynomial (Fin 8) ℝ))))

/-- Existence of non-isomorphic finite fixed-point-free subgroups `G1, G2 ≤ O(8)` with matching
invariant homogeneous-polynomial dimensions (equal Molien series) in every degree. -/
def H2 : Prop :=
  ∃ G1 G2 : Subgroup (Matrix.orthogonalGroup (Fin 8) ℝ),
    Finite G1 ∧ Finite G2 ∧ ActsFreely 8 G1 ∧ ActsFreely 8 G2 ∧
    (∀ k : ℕ,
      Module.finrank ℝ ((homogeneousSubmodule (Fin 8) ℝ k ⊓
        ⨅ g : G1, LinearMap.ker ((sub 8 (g.1 : Matrix (Fin 8) (Fin 8) ℝ)).toLinearMap - LinearMap.id) : Submodule ℝ (MvPolynomial (Fin 8) ℝ))) =
      Module.finrank ℝ ((homogeneousSubmodule (Fin 8) ℝ k ⊓
        ⨅ g : G2, LinearMap.ker ((sub 8 (g.1 : Matrix (Fin 8) (Fin 8) ℝ)).toLinearMap - LinearMap.id) : Submodule ℝ (MvPolynomial (Fin 8) ℝ)))) ∧
    IsEmpty (G1 ≃* G2)

theorem main : H1 → H2 → type_of% @OMA.S_isospectral_spherical_space_forms_smallest_dimension.main := by
  intro hDecomp hMolien
  rcases hMolien with ⟨G1, G2, hFin1, hFin2, hFree1, hFree2, hEq, hNonIso⟩
  refine ⟨G1, G2, hFin1, hFin2, hFree1, hFree2, ?_, hNonIso⟩
  obtain ⟨hLow1, hRec1⟩ := hDecomp G1 hFin1
  obtain ⟨hLow2, hRec2⟩ := hDecomp G2 hFin2
  intro k
  match k with
  | 0 =>
    rw [hLow1 0 (by omega), hLow2 0 (by omega), hEq 0]
  | 1 =>
    rw [hLow1 1 (by omega), hLow2 1 (by omega), hEq 1]
  | k' + 2 =>
    have h1 := hRec1 k'
    have h2 := hRec2 k'
    have hm2 := hEq (k' + 2)
    have hm0 := hEq k'
    omega

end OMA.R_isospectral_spherical_space_forms_smallest_dimension_R1
