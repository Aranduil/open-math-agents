import OMAStatements.S_mo_184965

-- Reduction mo-184965.R1 of Is there any progress on Problem 13 (from Schoen and Yau)?
-- Credit: @adavidzh

namespace OMA.R_mo_184965_R1
open OMA.S_mo_184965
open Bundle Manifold Set
open scoped BigOperators Manifold ContDiff ENNReal

/-- First half. -/
def H1 : Prop :=
  ∀ (n₁ n₂ : ℕ), n₁ % 2 = 0 → 3 ≤ n₁ → 1 ≤ n₂ →
      ∀ (M₁ : Type) [TopologicalSpace M₁] [CompactSpace M₁] [ConnectedSpace M₁]
        [T2Space M₁] [SecondCountableTopology M₁]
        [ChartedSpace (E n₁) M₁] [IsManifold (𝓡 n₁) ∞ M₁]
        (M₂ : Type) [TopologicalSpace M₂] [CompactSpace M₂] [ConnectedSpace M₂]
        [T2Space M₂] [SecondCountableTopology M₂]
        [ChartedSpace (E n₂) M₂] [IsManifold (𝓡 n₂) ∞ M₂]
        (g₁ : ContMDiffRiemannianMetric (𝓡 n₁) ∞ (E n₁) (fun x : M₁ => TangentSpace (𝓡 n₁) x))
        (g₂ : ContMDiffRiemannianMetric (𝓡 n₂) ∞ (E n₂) (fun x : M₂ => TangentSpace (𝓡 n₂) x)),
        letI : RiemannianBundle (fun x : M₁ => TangentSpace (𝓡 n₁) x) := ⟨g₁.toRiemannianMetric⟩
        letI : RiemannianBundle (fun x : M₂ => TangentSpace (𝓡 n₂) x) := ⟨g₂.toRiemannianMetric⟩
        let d₁ : M₁ → M₁ → ℝ := fun x y => (riemannianEDist (𝓡 n₁) x y).toReal
        let d₂ : M₂ → M₂ → ℝ := fun x y => (riemannianEDist (𝓡 n₂) x y).toReal
        IsNegEinstein g₁ →
        IsNegEinstein g₂ →
        HasNegSectionalCurvature d₁ →
        HasNegSectionalCurvature d₂ →
        (∃ (x₁ : M₁) (x₂ : M₂),
          Nonempty (FundamentalGroup M₁ x₁ ≃* FundamentalGroup M₂ x₂)) →
        ∃ (c : ℝ) (f : M₁ ≃ M₂), 0 < c ∧
          ∀ x y : M₁,
            riemannianEDist (𝓡 n₂) (f x) (f y) =
              ENNReal.ofReal c * riemannianEDist (𝓡 n₁) x y

/-- Second half. -/
def H2 : Prop :=
  ∀ (n₁ n₂ : ℕ), n₁ % 2 ≠ 0 → 3 ≤ n₁ → 1 ≤ n₂ →
      ∀ (M₁ : Type) [TopologicalSpace M₁] [CompactSpace M₁] [ConnectedSpace M₁]
        [T2Space M₁] [SecondCountableTopology M₁]
        [ChartedSpace (E n₁) M₁] [IsManifold (𝓡 n₁) ∞ M₁]
        (M₂ : Type) [TopologicalSpace M₂] [CompactSpace M₂] [ConnectedSpace M₂]
        [T2Space M₂] [SecondCountableTopology M₂]
        [ChartedSpace (E n₂) M₂] [IsManifold (𝓡 n₂) ∞ M₂]
        (g₁ : ContMDiffRiemannianMetric (𝓡 n₁) ∞ (E n₁) (fun x : M₁ => TangentSpace (𝓡 n₁) x))
        (g₂ : ContMDiffRiemannianMetric (𝓡 n₂) ∞ (E n₂) (fun x : M₂ => TangentSpace (𝓡 n₂) x)),
        letI : RiemannianBundle (fun x : M₁ => TangentSpace (𝓡 n₁) x) := ⟨g₁.toRiemannianMetric⟩
        letI : RiemannianBundle (fun x : M₂ => TangentSpace (𝓡 n₂) x) := ⟨g₂.toRiemannianMetric⟩
        let d₁ : M₁ → M₁ → ℝ := fun x y => (riemannianEDist (𝓡 n₁) x y).toReal
        let d₂ : M₂ → M₂ → ℝ := fun x y => (riemannianEDist (𝓡 n₂) x y).toReal
        IsNegEinstein g₁ →
        IsNegEinstein g₂ →
        HasNegSectionalCurvature d₁ →
        HasNegSectionalCurvature d₂ →
        (∃ (x₁ : M₁) (x₂ : M₂),
          Nonempty (FundamentalGroup M₁ x₁ ≃* FundamentalGroup M₂ x₂)) →
        ∃ (c : ℝ) (f : M₁ ≃ M₂), 0 < c ∧
          ∀ x y : M₁,
            riemannianEDist (𝓡 n₂) (f x) (f y) =
              ENNReal.ofReal c * riemannianEDist (𝓡 n₁) x y

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_184965.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n₁ n₂
  by_cases hc : n₁ % 2 = 0
  · exact @h1 n₁ n₂ hc
  · exact @h2 n₁ n₂ hc

end OMA.R_mo_184965_R1
