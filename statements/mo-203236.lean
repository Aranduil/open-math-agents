import Mathlib
/-! # A manifold coequalizer not preserved by diffeology
https://mathoverflow.net/questions/203236

Take the inclusion of the punctured real line and the constant map at 1.
`Pt` is the zero-dimensional vector space. The two-point test target on the
diffeological side has every parametrization as a plot. -/
namespace OMA.S_mo_203236
open scoped ContDiff Manifold
abbrev U := ↥(⟨{0}ᶜ, isClosed_singleton.isOpen_compl⟩ : TopologicalSpace.Opens ℝ)
abbrev Pt := EuclideanSpace ℝ (Fin 0)
def allPlots : DiffeologicalSpace Bool where
  plots _ := Set.univ
  constant_plots _ := Set.mem_univ _
  plot_reparam _ _ := Set.mem_univ _
  locality _ := Set.mem_univ _
theorem main :
 (ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun u : U => (u : ℝ)) ∧
  ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun _ : U => (1 : ℝ)) ∧
  ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Pt) ∞ (fun _ : ℝ => (0 : Pt))) ∧
 (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
    (f : ℝ → Y), ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ f →
   (∀ u : U, f u = f 1) → ∃! g : Pt → Y, ContMDiff 𝓘(ℝ, Pt) 𝓘(ℝ, E) ∞ g ∧ ∀ x, f x = g 0) ∧
 (∃ f : ℝ → Bool, @Diffeology.DSmooth ℝ Bool inferInstance allPlots f ∧
   (∀ u : U, f u = f 1) ∧ ¬ ∃ g : Pt → Bool, ∀ x, f x = g 0) := by sorry
end OMA.S_mo_203236
