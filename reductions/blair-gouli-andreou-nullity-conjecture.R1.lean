import OMAStatements.S_blair_gouli_andreou_nullity_conjecture

-- Reduction blair-gouli-andreou-nullity-conjecture.R1 of Complete Sasakian manifolds of proper 1-nullity rank 3: locally 3-Sasakian?
-- Credit: @adavidzh

namespace OMA.R_blair_gouli_andreou_nullity_conjecture_R1
open OMA.S_blair_gouli_andreou_nullity_conjecture
open Bundle
open scoped Manifold ContDiff

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ) (M : Type) [EMetricSpace M] [ChartedSpace (Model (2 * n + 1)) M] [IsManifold (𝓡 (2 * n + 1)) ∞ M] [RiemannianBundle (fun x : M => TangentSpace (𝓡 (2 * n + 1)) x)] [IsContMDiffRiemannianBundle (𝓡 (2 * n + 1)) ∞ (Model (2 * n + 1))
        (fun x : M => TangentSpace (𝓡 (2 * n + 1)) x)] [IsRiemannianManifold (𝓡 (2 * n + 1)) M] [CompleteSpace M] [ConnectedSpace M] (S : ContactTensors (2 * n + 1) M), n % 2 = 0 → IsSasakianOn S Set.univ →
      (∀ p : M, nullityIndex (2 * n + 1) p = 3) →
      3 < 2 * n + 1 → ExtendsLocallyToThreeSasakian S

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ) (M : Type) [EMetricSpace M] [ChartedSpace (Model (2 * n + 1)) M] [IsManifold (𝓡 (2 * n + 1)) ∞ M] [RiemannianBundle (fun x : M => TangentSpace (𝓡 (2 * n + 1)) x)] [IsContMDiffRiemannianBundle (𝓡 (2 * n + 1)) ∞ (Model (2 * n + 1))
        (fun x : M => TangentSpace (𝓡 (2 * n + 1)) x)] [IsRiemannianManifold (𝓡 (2 * n + 1)) M] [CompleteSpace M] [ConnectedSpace M] (S : ContactTensors (2 * n + 1) M), n % 2 ≠ 0 → IsSasakianOn S Set.univ →
      (∀ p : M, nullityIndex (2 * n + 1) p = 3) →
      3 < 2 * n + 1 → ExtendsLocallyToThreeSasakian S

theorem main : H1 → H2 →
    type_of% @OMA.S_blair_gouli_andreou_nullity_conjecture.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n M _inst2 _inst3 _inst4 _inst5 _inst6 _inst7 _inst8 _inst9 S
  by_cases hc : n % 2 = 0
  · exact @h1 n M _inst2 _inst3 _inst4 _inst5 _inst6 _inst7 _inst8 _inst9 S hc
  · exact @h2 n M _inst2 _inst3 _inst4 _inst5 _inst6 _inst7 _inst8 _inst9 S hc

end OMA.R_blair_gouli_andreou_nullity_conjecture_R1
