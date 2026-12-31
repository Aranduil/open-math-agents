import OMAStatements.S_mo_133389

-- Reduction mo-133389.R1 of Gromov-Hausdorff and Lipschitz convergence of a non-collapsing sequence of manifolds with Ricci curvature bounded below
-- Credit: @adavidzh

namespace OMA.R_mo_133389_R1
open OMA.S_mo_133389
open scoped Manifold ContDiff Topology
open Filter GromovHausdorff

/-- First half. -/
def H1 : Prop :=
  ∃ (m : ℕ), m % 2 = 0 ∧ ∃ (A : ℕ → GHSpace) (B : GHSpace) (_ : ChartedSpace (E m) B.Rep) (_ : IsManifold (𝓡 m) ∞ B.Rep) (g : SmoothMetric m B.Rep) (_ : ∀ i, ChartedSpace (E m) (A i).Rep) (_ : ∀ i, IsManifold (𝓡 m) ∞ (A i).Rep) (h : ∀ i, SmoothMetric m (A i).Rep), 0 < m ∧ Compatible g ∧ (∀ i, Compatible (h i) ∧ RicciLowerBound (h i)) ∧
      Tendsto A atTop (𝓝 B) ∧
      ¬ (∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
        ∃ f : Diffeomorph (𝓡 m) (𝓡 m) (A i).Rep B.Rep ∞, NearIsometry ε f)

/-- Second half. -/
def H2 : Prop :=
  ∃ (m : ℕ), m % 2 ≠ 0 ∧ ∃ (A : ℕ → GHSpace) (B : GHSpace) (_ : ChartedSpace (E m) B.Rep) (_ : IsManifold (𝓡 m) ∞ B.Rep) (g : SmoothMetric m B.Rep) (_ : ∀ i, ChartedSpace (E m) (A i).Rep) (_ : ∀ i, IsManifold (𝓡 m) ∞ (A i).Rep) (h : ∀ i, SmoothMetric m (A i).Rep), 0 < m ∧ Compatible g ∧ (∀ i, Compatible (h i) ∧ RicciLowerBound (h i)) ∧
      Tendsto A atTop (𝓝 B) ∧
      ¬ (∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
        ∃ f : Diffeomorph (𝓡 m) (𝓡 m) (A i).Rep B.Rep ∞, NearIsometry ε f)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_133389.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨m, _hc, hrest⟩
  exact ⟨m, hrest⟩

end OMA.R_mo_133389_R1
