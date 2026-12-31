import Mathlib

/-!
# Is this spacetime Wick rotatable?

Source: https://mathoverflow.net/questions/492636

Formalizes the question of whether Minguzzi's (Example 4.28) 4-dimensional Lorentzian spacetime
with metric
  `g = α ⊗ β - dx₂² - dx₃²`,
  `α = -sin(f(t)) dθ + cos(f(t)) dt`,
  `β =  cos(f(t)) dθ + sin(f(t)) dt`,
for a smooth profile `f : ℝ → ℝ` satisfying `f(t) ∈ (0, π / 2]` for `t > 0` and
`f(t) ∈ [-π / 2, 0)` for `t < 0`, admits an everywhere-local (in particular global) smooth Wick
rotation to a positive-definite Riemannian metric in the sense of Helleland and Hervik
(*J. Geom. Phys.* 123 (2018), 343–361, Definitions 2.3 and 3.1–3.3, as specified in the author's
linked companion question https://mathoverflow.net/questions/462704).

Because the metric coefficients depend only on `t = x 0` and are invariant under translations in
`(θ, x₂, x₃)`, the cylinder `ℝ × S¹ × ℝ²` is locally isometric to `(ℝ⁴, minguzziMetric f)`, so
pointwise local smooth Wick rotatability is identical on both spaces.
-/

open scoped BigOperators

namespace OMA.S_mo_492636

/-- Coordinate index `(t, θ, x₂, x₃)` on 4-dimensional spacetime. -/
abbrev Coord : Type := Fin 4

/-- Real 4-vectors (coordinates and tangent vectors). -/
abbrev RVec : Type := Coord → ℝ

/-- Complex 4-vectors (coordinates and tangent vectors of a holomorphic chart). -/
abbrev CVec : Type := Coord → ℂ

/-- The 1-form `α = -sin(f(t)) dθ + cos(f(t)) dt`. -/
noncomputable def alphaForm (f : ℝ → ℝ) (t : ℝ) (v : RVec) : ℝ :=
  -Real.sin (f t) * v 1 + Real.cos (f t) * v 0

/-- The 1-form `β = cos(f(t)) dθ + sin(f(t)) dt`. -/
noncomputable def betaForm (f : ℝ → ℝ) (t : ℝ) (v : RVec) : ℝ :=
  Real.cos (f t) * v 1 + Real.sin (f t) * v 0

/-- Symmetrized Minguzzi Lorentzian metric `g = α ⊙ β - dx₂² - dx₃²`, whose quadratic form is
`g(v, v) = α(v) β(v) - v₂² - v₃²`. -/
noncomputable def minguzziMetric (f : ℝ → ℝ) (x v w : RVec) : ℝ :=
  (alphaForm f (x 0) v * betaForm f (x 0) w + alphaForm f (x 0) w * betaForm f (x 0) v) / 2 -
    v 2 * w 2 - v 3 * w 3

/-- Smooth profile `f : ℝ → ℝ` with `f(t) ∈ (0, π / 2]` for `t > 0` and
`f(t) ∈ [-π / 2, 0)` for `t < 0`. -/
def IsAdmissibleProfile (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) f ∧
    (∀ t : ℝ, 0 < t → 0 < f t ∧ f t ≤ Real.pi / 2) ∧
    (∀ t : ℝ, t < 0 → -(Real.pi / 2) ≤ f t ∧ f t < 0)

/-- Complex bilinear evaluation of a `4 × 4` complex metric matrix. -/
def complexBilin (A : Matrix Coord Coord ℂ) (u w : CVec) : ℂ :=
  ∑ i : Coord, ∑ j : Coord, A i j * u i * w j

/-- Matrix of the complexified differential `(dφ) ⊗_ℝ ℂ : ℂ⁴ → ℂ⁴` of a real-differentiable map
`φ : ℝ⁴ → ℂ⁴`. Invertibility of this matrix is equivalent to `dφ(ℝ⁴)` being a totally real
4-dimensional subspace of `ℂ⁴`. -/
noncomputable def complexifyDeriv (L : RVec →L[ℝ] CVec) : Matrix Coord Coord ℂ :=
  Matrix.of (fun i a => L (Pi.single a 1) i)

/-- A holomorphic Riemannian metric on an open chart `W ⊆ ℂ⁴`: symmetric, everywhere
nondegenerate, and holomorphic in each component. -/
def IsHolomorphicMetric (W : Set CVec) (gC : CVec → Matrix Coord Coord ℂ) : Prop :=
  IsOpen W ∧
    (∀ z ∈ W, (gC z).IsSymm) ∧
    (∀ z ∈ W, IsUnit (gC z).det) ∧
    (∀ i j : Coord, DifferentiableOn ℂ (fun z => gC z i j) W)

/-- A smooth embedded real slice `φ : U → W` of a holomorphic Riemannian chart `(W, gC)`
(Helleland–Hervik Definitions 2.3 and 3.1): injective smooth map into `W` from an open set
`U ⊆ ℝ⁴` whose tangent image at every point is a totally real 4-plane on which `gC` restricts
to a real-valued bilinear form (nondegeneracy of the induced real metric then follows
automatically from nondegeneracy of `gC`). -/
def IsSmoothRealSlice (W : Set CVec) (gC : CVec → Matrix Coord Coord ℂ)
    (U : Set RVec) (φ : RVec → CVec) : Prop :=
  IsOpen U ∧
    ContDiffOn ℝ (⊤ : ℕ∞) φ U ∧
    Set.MapsTo φ U W ∧
    Set.InjOn φ U ∧
    (∀ x ∈ U, IsUnit (complexifyDeriv (fderiv ℝ φ x)).det) ∧
    (∀ x ∈ U, ∀ u w : RVec,
      (complexBilin (gC (φ x)) (fderiv ℝ φ x u) (fderiv ℝ φ x w)).im = 0)

/-- The induced real metric on the slice `(U, φ)` is positive definite. -/
def IsPosDefSlice (gC : CVec → Matrix Coord Coord ℂ) (U : Set RVec) (φ : RVec → CVec) : Prop :=
  ∀ x ∈ U, ∀ u : RVec, u ≠ 0 →
    0 < (complexBilin (gC (φ x)) (fderiv ℝ φ x u) (fderiv ℝ φ x u)).re

/-- Smooth local Wick rotatability of `(ℝ⁴, minguzziMetric f)` to a positive-definite Riemannian
metric at `p` (Helleland–Hervik Definitions 3.2–3.3): some open neighbourhood `UL` of `p` embeds
isometrically as a smooth real slice `φL` of a holomorphic Riemannian 4-manifold chart `(W, gC)`
intersecting a positive-definite smooth real slice `φE : UE → W` at `φL p = φE q`. -/
def IsPosDefWickRotatableAt (f : ℝ → ℝ) (p : RVec) : Prop :=
  ∃ (W : Set CVec) (gC : CVec → Matrix Coord Coord ℂ)
    (UL UE : Set RVec) (φL φE : RVec → CVec) (q : RVec),
      IsHolomorphicMetric W gC ∧
      IsSmoothRealSlice W gC UL φL ∧
      IsSmoothRealSlice W gC UE φE ∧
      p ∈ UL ∧ q ∈ UE ∧ φL p = φE q ∧
      (∀ x ∈ UL, ∀ u w : RVec,
        (complexBilin (gC (φL x)) (fderiv ℝ φL x u) (fderiv ℝ φL x w)).re =
          minguzziMetric f x u w) ∧
      IsPosDefSlice gC UE φE

/-- Does there exist a smooth admissible profile `f` for which Minguzzi's spacetime is smoothly
Wick-rotatable at every point to a positive-definite Riemannian metric? -/
theorem main :
    ∃ f : ℝ → ℝ, IsAdmissibleProfile f ∧
      ∀ p : RVec, IsPosDefWickRotatableAt f p := by
  sorry

end OMA.S_mo_492636
