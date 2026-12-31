import Mathlib

/-!
# Fredholm transversality

Source: https://mathoverflow.net/questions/357116
Author: Ali Taghavi

Let `M`, `N` be Hilbert manifolds and `P ⊆ N` a smooth submanifold. A smooth map `f : M → N` is
*Fredholm transversal* to `P` if for every `x ∈ M` with `f x ∈ P`, the pair
`(Df_x(T_x M), T_{f x} P)` is a *Fredholm pair*, i.e., a pair `(V, W)` of closed linear subspaces
such that `V ∩ W` is finite-dimensional and `V + W` is a closed subspace of finite codimension.

For a Hilbert space `H`, the author asks in particular whether the unit sphere `P` of `H` admits a
surjective smooth map `f : H → H` that is Fredholm transversal to `P`. We formalize this question
for an arbitrary real Hilbert space `H` (including all infinite-dimensional separable and
non-separable real Hilbert spaces) and its unit sphere `P = Metric.sphere (0 : H) 1`.
-/

namespace OMA.S_mo_357116

open scoped ContDiff

universe u

/-- A pair `(V, W)` of linear subspaces of a real Hilbert space `H` is a *Fredholm pair* if `V`
and `W` are closed, `V ∩ W` is finite-dimensional, and `V + W` is closed of finite codimension in
`H`. -/
def IsFredholmPair {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V W : Submodule ℝ H) : Prop :=
  IsClosed (V : Set H) ∧
    IsClosed (W : Set H) ∧
    FiniteDimensional ℝ ↥(V ⊓ W) ∧
    IsClosed ((V ⊔ W : Submodule ℝ H) : Set H) ∧
    FiniteDimensional ℝ (H ⧸ (V ⊔ W))

/-- The set of tangent vectors to a subset `P ⊆ H` at `y : H`, realized as velocities `γ'(0)` of
smooth (`C^∞`) curves `γ : ℝ → H` with `γ(0) = y` lying locally in `P`. -/
def smoothTangentSet {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : Set H) (y : H) : Set H :=
  {w : H | ∃ γ : ℝ → H, ContDiff ℝ ∞ γ ∧ γ 0 = y ∧ deriv γ 0 = w ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| < ε → γ t ∈ P}

/-- A map `f : H → H` is *Fredholm transversal* to `P ⊆ H` if for every `x : H` with `f x ∈ P`,
the range of the Fréchet derivative `Df_x` and the tangent space `T_{f x} P` form a Fredholm
pair. -/
def IsFredholmTransverse {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → H) (P : Set H) : Prop :=
  ∀ x : H, f x ∈ P →
    ∃ W : Submodule ℝ H, (W : Set H) = smoothTangentSet P (f x) ∧
      IsFredholmPair (LinearMap.range (fderiv ℝ f x : H →ₗ[ℝ] H)) W

/-- For every real Hilbert space `H`, the unit sphere `P = Metric.sphere (0 : H) 1` of `H` admits a
surjective smooth (`C^∞`) map `f : H → H` that is Fredholm transversal to `P`. -/
theorem main :
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H],
      ∃ f : H → H,
        ContDiff ℝ ∞ f ∧
        Function.Surjective f ∧
        IsFredholmTransverse f (Metric.sphere (0 : H) 1) := by
  sorry

end OMA.S_mo_357116
