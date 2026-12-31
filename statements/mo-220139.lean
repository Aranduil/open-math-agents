import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Equivariant isometric embeddings for noncompact groups

Source: https://mathoverflow.net/questions/220139
Question by Jean Van Schaftingen (MathOverflow, CC BY-SA).
Credit: @Stevesgt40

We state the general existence question for a noncompact group of isometries.
The manifold is smooth, finite dimensional, second countable and without boundary.
Its intrinsic extended distance allows different connected components.
On isometries the pointwise topology agrees with uniform convergence on compact
sets by equicontinuity. Compactness below concerns the subgroup itself.

As in the Riemannian embedding problem, the differential preserves lengths of
tangent vectors. The ambient chord distance need not equal geodesic distance.
A representation into the bounded operators is a unital group action by bounded
linear maps. The operator for the inverse group element gives the inverse map.
The target may be any real Hilbert space, including infinite-dimensional ones.
-/

namespace OMA.S_mo_220139

open Bundle Manifold
open scoped ContDiff

/-- Pointwise convergence, using the product topology on the space of maps. -/
def compactAction {M : Type} [EMetricSpace M] (G : Subgroup (M ≃ᵢ M)) : Prop :=
  IsCompact (Set.range fun g : G => fun x : M => g.val x)

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (M : Type) [EMetricSpace M] [SecondCountableTopology M] [ChartedSpace E M]
      [IsManifold 𝓘(ℝ, E) ∞ M]
      [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
      [IsRiemannianManifold 𝓘(ℝ, E) M]
      (G : Subgroup (M ≃ᵢ M)), ¬ compactAction G →
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (ι : M → H) (ρ : G →* (H →L[ℝ] H)),
      IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, H) ∞ ι ∧
      (∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x),
        ‖(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, H) ι x v : H)‖ = ‖v‖) ∧
      ∀ (g : G) (x : M), ι (g.val x) = ρ g (ι x) := by
  sorry

end OMA.S_mo_220139
