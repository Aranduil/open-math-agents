import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Topology.Covering.Basic

/-!
# Do complete non-rigid gradient Schouten solitons exist?

Source: https://mathoverflow.net/questions/513659

Let `(M^n, g)`, `n ≥ 4`, be a complete connected smooth Riemannian manifold. A gradient Schouten
soliton is a pair `(g, f)` with `f ∈ C^∞(M)` and a constant `lam ∈ ℝ` satisfying
`Ric + ∇² f = (R / (2 (n - 1)) + lam) g`, where `Ric` is the Ricci tensor, `R` is the scalar
curvature, and `∇² f` is the Riemannian Hessian of `f` (with `lam > 0`, `lam = 0`, and `lam < 0`
corresponding to shrinking, steady, and expanding solitons). A gradient Schouten soliton is rigid
if its Riemannian universal cover splits isometrically as `ℝ^{n-k} × N^k` (`0 ≤ k ≤ n`) with `N^k`
Einstein of scalar curvature `R_N = 2 (n - 1) k lam / (2 (n - 1) - k)` and lifted potential
`f(x, q) = (alpha / 2) |x|^2 + ⟪v, x⟫ + c`, `alpha = 2 (n - 1) lam / (2 (n - 1) - k)`.

This file asks whether there exists a complete connected non-rigid gradient Schouten soliton of
dimension `n ≥ 4`.
-/

namespace OMA.S_mo_513659

open Bundle VectorField
open scoped Manifold ContDiff

/-- The Euclidean model space `ℝ^n`. -/
abbrev Model (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- Tangent vector fields on a manifold `M` modelled on `ℝ^n`. -/
abbrev VField (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Model n) M] : Type :=
  (x : M) → TangentSpace 𝓘(ℝ, Model n) x

/-- Affine connections (covariant derivatives) on the tangent bundle of `M`. -/
abbrev Connection (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold 𝓘(ℝ, Model n) ∞ M] : Type :=
  CovariantDerivative 𝓘(ℝ, Model n) (Model n) (fun x : M => TangentSpace 𝓘(ℝ, Model n) x)

section Geometry

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold 𝓘(ℝ, Model n) ∞ M]

/-- Smoothness (`C^∞`) of a tangent vector field as a section of the tangent bundle. -/
def IsSmoothField (X : VField n M) : Prop :=
  ContMDiff 𝓘(ℝ, Model n) (𝓘(ℝ, Model n)).tangent ∞
    (fun x => (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, Model n) M))

/-- Directional derivative `X(f)(x) ∈ ℝ` of a scalar function `f : M → ℝ`. -/
noncomputable def dirDeriv (f : M → ℝ) (X : VField n M) (x : M) : ℝ :=
  mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) f x (X x)

/-- The Levi-Civita conditions on an affine connection `cov`: metric compatibility
`X ⟪Y, Z⟫ = ⟪∇_X Y, Z⟫ + ⟪Y, ∇_X Z⟫` and torsion-freeness `∇_X Y - ∇_Y X = [X, Y]` for all
smooth vector fields `X, Y, Z`. -/
def IsLeviCivita [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Model n) x)]
    (cov : Connection n M) : Prop :=
  (∀ (x : M) (X Y Z : VField n M), IsSmoothField X → IsSmoothField Y → IsSmoothField Z →
    dirDeriv (fun y => inner ℝ (Y y) (Z y)) X x =
      inner ℝ (cov Y x (X x)) (Z x) + inner ℝ (Y x) (cov Z x (X x))) ∧
  (∀ (x : M) (X Y : VField n M), IsSmoothField X → IsSmoothField Y →
    cov Y x (X x) - cov X x (Y x) = mlieBracket 𝓘(ℝ, Model n) X Y x)

/-- The Riemann curvature `R(X, Y) Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_{[X, Y]} Z` at `x`. -/
noncomputable def curvature (cov : Connection n M) (X Y Z : VField n M) (x : M) :
    TangentSpace 𝓘(ℝ, Model n) x :=
  cov (fun y => cov Z y (Y y)) x (X x) - cov (fun y => cov Z y (X y)) x (Y x) -
    cov Z x (mlieBracket 𝓘(ℝ, Model n) X Y x)

/-- The Ricci tensor `Ric(X, Y)_x = ∑ i, ⟪R(e_i, X) Y, e_i⟫_x` evaluated using smooth vector
fields `e : Fin n → VField n M` forming an orthonormal basis of `T_x M`. -/
noncomputable def ricciAt [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Model n) x)]
    (cov : Connection n M) (e : Fin n → VField n M) (X Y : VField n M) (x : M) : ℝ :=
  ∑ i : Fin n, inner ℝ (curvature cov (e i) X Y x) (e i x)

/-- The scalar curvature `R(x) = ∑ i, Ric(e_i, e_i)_x` evaluated using smooth vector fields
`e : Fin n → VField n M` forming an orthonormal basis of `T_x M`. -/
noncomputable def scalarCurvatureAt [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Model n) x)]
    (cov : Connection n M) (e : Fin n → VField n M) (x : M) : ℝ :=
  ∑ i : Fin n, ricciAt cov e (e i) (e i) x

/-- The Riemannian Hessian `(∇² f)(X, Y)_x = X(Y f)(x) - (∇_X Y)(f)(x)` of `f : M → ℝ`. -/
noncomputable def hessianAt (cov : Connection n M) (f : M → ℝ) (X Y : VField n M) (x : M) : ℝ :=
  dirDeriv (dirDeriv f Y) X x - dirDeriv f (fun y => cov Y y (X y)) x

end Geometry

/-- `(M^n, g, f, lam)` is a gradient Schouten soliton if `f` is `C^∞` and, for the smooth
Levi-Civita connection of `g`, `Ric + ∇² f = (R / (2 (n - 1)) + lam) g` holds everywhere. -/
def IsGradientSchoutenSoliton (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Model n) x)]
    (f : M → ℝ) (lam : ℝ) : Prop :=
  ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ f ∧
    ∃ cov : Connection n M,
      cov.ContMDiffCovariantDerivative ∞ ∧
      IsLeviCivita cov ∧
      ∀ (x : M) (e : Fin n → VField n M),
        (∀ i, IsSmoothField (e i)) → Orthonormal ℝ (fun i => e i x) →
        ∀ (X Y : VField n M), IsSmoothField X → IsSmoothField Y →
          ricciAt cov e X Y x + hessianAt cov f X Y x =
            (scalarCurvatureAt cov e x / (2 * ((n : ℝ) - 1)) + lam) * inner ℝ (X x) (Y x)

/-- `(N^k, g_N)` with Levi-Civita connection `covN` is Einstein with constant `mu` if
`Ric_{g_N} = mu g_N` holds everywhere. -/
def IsEinstein (k : ℕ) (N : Type) [TopologicalSpace N]
    [ChartedSpace (Model k) N] [IsManifold 𝓘(ℝ, Model k) ∞ N]
    [RiemannianBundle (fun q : N => TangentSpace 𝓘(ℝ, Model k) q)]
    (covN : Connection k N) (mu : ℝ) : Prop :=
  ∀ (q : N) (e : Fin k → VField k N),
    (∀ i, IsSmoothField (e i)) → Orthonormal ℝ (fun i => e i q) →
    ∀ (X Y : VField k N), IsSmoothField X → IsSmoothField Y →
      ricciAt covN e X Y q = mu * inner ℝ (X q) (Y q)

/-- A gradient Schouten soliton `(M^n, g, f, lam)` is rigid if it admits a simply connected
Riemannian covering isometric to the Riemannian product `ℝ^{n-k} × N^k` (`0 ≤ k ≤ n`) with `N^k`
complete Einstein of constant `alpha = 2 (n - 1) lam / (2 (n - 1) - k)` (so scalar curvature
`R_N = 2 (n - 1) k lam / (2 (n - 1) - k)`) and quadratic-affine lifted potential
`f(p(x, q)) = (alpha / 2) ‖x‖^2 + ⟪v, x⟫ + c`. -/
def IsRigidGradientSchoutenSoliton (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Model n) x)]
    (f : M → ℝ) (lam : ℝ) : Prop :=
  ∃ (k : ℕ) (_ : k ≤ n)
    (N : Type) (_ : MetricSpace N) (_ : CompleteSpace N) (_ : SimplyConnectedSpace N)
    (_ : ChartedSpace (Model k) N) (_ : IsManifold 𝓘(ℝ, Model k) ∞ N)
    (_ : RiemannianBundle (fun q : N => TangentSpace 𝓘(ℝ, Model k) q))
    (_ : IsContMDiffRiemannianBundle 𝓘(ℝ, Model k) ∞ (Model k)
      (fun q : N => TangentSpace 𝓘(ℝ, Model k) q))
    (_ : IsRiemannianManifold 𝓘(ℝ, Model k) N)
    (covN : Connection k N),
    covN.ContMDiffCovariantDerivative ∞ ∧
    IsLeviCivita covN ∧
    let alpha : ℝ := 2 * ((n : ℝ) - 1) * lam / (2 * ((n : ℝ) - 1) - (k : ℝ))
    IsEinstein k N covN alpha ∧
    ∃ (p : Model (n - k) × N → M) (v : Model (n - k)) (c : ℝ),
      IsCoveringMap p ∧
      ContMDiff (𝓘(ℝ, Model (n - k)).prod 𝓘(ℝ, Model k)) 𝓘(ℝ, Model n) ∞ p ∧
      (∀ (x : Model (n - k)) (q : N)
          (u₁ u₂ : Model (n - k)) (w₁ w₂ : TangentSpace 𝓘(ℝ, Model k) q),
        inner ℝ
          (mfderiv 𝓘(ℝ, Model (n - k)) 𝓘(ℝ, Model n) (fun x' => p (x', q)) x u₁ +
            mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model n) (fun q' => p (x, q')) q w₁)
          (mfderiv 𝓘(ℝ, Model (n - k)) 𝓘(ℝ, Model n) (fun x' => p (x', q)) x u₂ +
            mfderiv 𝓘(ℝ, Model k) 𝓘(ℝ, Model n) (fun q' => p (x, q')) q w₂) =
          inner ℝ u₁ u₂ + inner ℝ w₁ w₂) ∧
      (∀ (x : Model (n - k)) (q : N),
        f (p (x, q)) = (alpha / 2) * ‖x‖ ^ 2 + inner ℝ v x + c)

/-- There exists a complete connected non-rigid gradient Schouten soliton of dimension `n ≥ 4`. -/
theorem main :
    ∃ (n : ℕ) (M : Type) (_ : MetricSpace M) (_ : CompleteSpace M)
      (_ : ConnectedSpace M) (_ : SecondCountableTopology M)
      (_ : ChartedSpace (Model n) M) (_ : IsManifold 𝓘(ℝ, Model n) ∞ M)
      (_ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Model n) x))
      (_ : IsContMDiffRiemannianBundle 𝓘(ℝ, Model n) ∞ (Model n)
        (fun x : M => TangentSpace 𝓘(ℝ, Model n) x))
      (_ : IsRiemannianManifold 𝓘(ℝ, Model n) M)
      (f : M → ℝ) (lam : ℝ),
      4 ≤ n ∧
      IsGradientSchoutenSoliton n M f lam ∧
      ¬ IsRigidGradientSchoutenSoliton n M f lam := by
  sorry

end OMA.S_mo_513659
