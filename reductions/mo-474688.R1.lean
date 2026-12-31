import OMAStatements.S_mo_474688

-- Reduction mo-474688.R1 of When can we extend a diffeomorphism from a surface to its neighborhood as identity?
-- Credit: @adavidzh

namespace OMA.R_mo_474688_R1
open OMA.S_mo_474688
open scoped ContDiff Manifold
open CategoryTheory

/-- First half. -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [SimplyConnectedSpace M] [ChartedSpace (E 4) M] [IsManifold 𝓘(ℝ, E 4) ∞ M] (S : Type) [TopologicalSpace S] [T2Space S] [CompactSpace S] [ChartedSpace (E 2) S] [IsManifold 𝓘(ℝ, E 2) ∞ S], Nonempty M → PositiveCharts S →
      ∀ e : S → M, Topology.IsEmbedding e → ContMDiff 𝓘(ℝ, E 2) 𝓘(ℝ, E 4) ∞ e →
        (∀ x, Function.Injective (mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, E 4) e x)) →
        ∀ f : SelfDiffeo M, TrivialOnCohomology ⟨f, f.toHomeomorph.continuous⟩ →
          (∀ x, f (e x) = e x) →
          ∃ F : ℝ → SelfDiffeo M, F 0 = f ∧
            ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E 4)) 𝓘(ℝ, E 4) ∞
              (fun y : ℝ × M => F y.1 y.2) ∧
            ∃ U : Set M, IsOpen U ∧ Set.range e ⊆ U ∧ Set.EqOn (F 1) id U

/-- Second half. -/
def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [SimplyConnectedSpace M] [ChartedSpace (E 4) M] [IsManifold 𝓘(ℝ, E 4) ∞ M] (S : Type) [TopologicalSpace S] [T2Space S] [CompactSpace S] [ChartedSpace (E 2) S] [IsManifold 𝓘(ℝ, E 2) ∞ S], ¬ Nonempty M → PositiveCharts S →
      ∀ e : S → M, Topology.IsEmbedding e → ContMDiff 𝓘(ℝ, E 2) 𝓘(ℝ, E 4) ∞ e →
        (∀ x, Function.Injective (mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, E 4) e x)) →
        ∀ f : SelfDiffeo M, TrivialOnCohomology ⟨f, f.toHomeomorph.continuous⟩ →
          (∀ x, f (e x) = e x) →
          ∃ F : ℝ → SelfDiffeo M, F 0 = f ∧
            ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E 4)) 𝓘(ℝ, E 4) ∞
              (fun y : ℝ × M => F y.1 y.2) ∧
            ∃ U : Set M, IsOpen U ∧ Set.range e ⊆ U ∧ Set.EqOn (F 1) id U

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_474688.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro M _inst1 _inst2 _inst3 _inst4 _inst5 _inst6 S _inst8 _inst9 _inst10 _inst11 _inst12
  by_cases hc : Nonempty M
  · exact @h1 M _inst1 _inst2 _inst3 _inst4 _inst5 _inst6 S _inst8 _inst9 _inst10 _inst11 _inst12 hc
  · exact @h2 M _inst1 _inst2 _inst3 _inst4 _inst5 _inst6 S _inst8 _inst9 _inst10 _inst11 _inst12 hc

end OMA.R_mo_474688_R1
