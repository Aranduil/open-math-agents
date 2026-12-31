import OMAStatements.S_mo_270150

-- Reduction mo-270150.R1 of The isotopy class of a Boothby-Wang contact structure
-- Credit: @adavidzh

namespace OMA.R_mo_270150_R1
open OMA.S_mo_270150
open Bundle Manifold Set
open scoped Manifold ContDiff

/-- First half. -/
def H1 : Prop :=
  ∀ (M N : Type) [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E2 M] [IsManifold (𝓡 2) ∞ M] [TopologicalSpace N] [CompactSpace N] [ConnectedSpace N] [T2Space N] [SecondCountableTopology N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N], Nonempty M → IsEmpty (N ≃ₜ S3) →
      IsEmpty (N ≃ₜ RP3) →
      ∀ (act : Circle → N → N) (p : N → M),
        IsNonTrivialPrincipalCircleBundle act p →
        ∀ (om : ∀ m : M, TangentSpace (𝓡 2) m →L[ℝ] (TangentSpace (𝓡 2) m →L[ℝ] ℝ))
          (α : ∀ x : N, TangentSpace (𝓡 3) x →L[ℝ] ℝ),
          IsSmoothSymplectic2Form om →
          IsSmoothOneForm α →
          (∀ x : N, α x (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t : ℝ => act (Circle.exp t) x) 0 1) = 1) →
          (∀ x₀ : N, ∀ y ∈ (extChartAt (𝓡 3) x₀).target, ∀ u v : E3,
            let φ := (extChartAt (𝓡 3) x₀).symm
            extDeriv1 (chartOneForm α x₀) y u v =
              om (p (φ y))
                (mfderiv (𝓡 3) (𝓡 2) (p ∘ φ) y u)
                (mfderiv (𝓡 3) (𝓡 2) (p ∘ φ) y v)) →
          ¬ AreOppCoorientedIsotopic α

/-- Second half. -/
def H2 : Prop :=
  ∀ (M N : Type) [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E2 M] [IsManifold (𝓡 2) ∞ M] [TopologicalSpace N] [CompactSpace N] [ConnectedSpace N] [T2Space N] [SecondCountableTopology N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N], ¬ Nonempty M → IsEmpty (N ≃ₜ S3) →
      IsEmpty (N ≃ₜ RP3) →
      ∀ (act : Circle → N → N) (p : N → M),
        IsNonTrivialPrincipalCircleBundle act p →
        ∀ (om : ∀ m : M, TangentSpace (𝓡 2) m →L[ℝ] (TangentSpace (𝓡 2) m →L[ℝ] ℝ))
          (α : ∀ x : N, TangentSpace (𝓡 3) x →L[ℝ] ℝ),
          IsSmoothSymplectic2Form om →
          IsSmoothOneForm α →
          (∀ x : N, α x (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t : ℝ => act (Circle.exp t) x) 0 1) = 1) →
          (∀ x₀ : N, ∀ y ∈ (extChartAt (𝓡 3) x₀).target, ∀ u v : E3,
            let φ := (extChartAt (𝓡 3) x₀).symm
            extDeriv1 (chartOneForm α x₀) y u v =
              om (p (φ y))
                (mfderiv (𝓡 3) (𝓡 2) (p ∘ φ) y u)
                (mfderiv (𝓡 3) (𝓡 2) (p ∘ φ) y v)) →
          ¬ AreOppCoorientedIsotopic α

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_270150.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro M N _inst1 _inst2 _inst3 _inst4 _inst5 _inst6 _inst7 _inst8 _inst9 _inst10 _inst11 _inst12 _inst13 _inst14
  by_cases hc : Nonempty M
  · exact @h1 M N _inst1 _inst2 _inst3 _inst4 _inst5 _inst6 _inst7 _inst8 _inst9 _inst10 _inst11 _inst12 _inst13 _inst14 hc
  · exact @h2 M N _inst1 _inst2 _inst3 _inst4 _inst5 _inst6 _inst7 _inst8 _inst9 _inst10 _inst11 _inst12 _inst13 _inst14 hc

end OMA.R_mo_270150_R1
