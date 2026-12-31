import Mathlib

/-!
# Extremal length of graphs in surfaces

Formalization of MathOverflow 206298 ("Extremal length of graphs in surfaces",
posed by Dylan Thurston): for the closed unit disk divided into four boundary
arcs by four distinct points in cyclic order, we formalize the family of
piecewise-$C^1$ H-graphs with one leaf in each arc, their conformal extremal
length, the mean-length densities, and the $L^2$ extremal density realizing
the extremal length as the unique strong $L^2$-limit of finite Euclidean
mean-length projections with an explicit finite approximation error bound,
together with the explicit $60^\circ$-$120^\circ$ rhombus realization in the
symmetric case.

Source: https://mathoverflow.net/questions/206298
-/

namespace OMA.S_mo_206298

open MeasureTheory

/-- The closed unit disk in `ℂ`. -/
def closedUnitDisk : Set ℂ := Metric.closedBall (0 : ℂ) 1

/-- Four strictly increasing boundary angles on the unit circle. -/
def ValidAngles (θ : Fin 4 → ℝ) : Prop :=
  θ 0 < θ 1 ∧ θ 1 < θ 2 ∧ θ 2 < θ 3 ∧ θ 3 < θ 0 + 2 * Real.pi

/-- The `k`-th closed boundary arc on the unit circle determined by `θ`. -/
def boundaryArc (θ : Fin 4 → ℝ) (k : Fin 4) : Set ℂ :=
  let a := θ k
  let b := if h : k.val < 3 then θ ⟨k.val + 1, by omega⟩ else θ 0 + 2 * Real.pi
  {z : ℂ | ∃ t ∈ Set.Icc a b, z = Complex.exp (↑t * Complex.I)}

/-- A continuous piecewise-$C^1$ curve `[0, 1] → Ω` with explicit partition and
continuous segment derivatives. -/
structure PiecewiseC1 (Ω : Set ℂ) where
  toFun : ℝ → ℂ
  mapsTo : ∀ t ∈ Set.Icc (0 : ℝ) 1, toFun t ∈ Ω
  continuousOn : ContinuousOn toFun (Set.Icc 0 1)
  nSeg : ℕ
  nSeg_pos : 0 < nSeg
  nodes : Fin (nSeg + 1) → ℝ
  nodes_zero : nodes 0 = 0
  nodes_last : nodes ⟨nSeg, Nat.lt_succ_self _⟩ = 1
  nodes_strictMono : StrictMono nodes
  segDeriv : Fin nSeg → ℝ → ℂ
  hasDerivWithin : ∀ (i : Fin nSeg) (t : ℝ),
    t ∈ Set.Icc (nodes i.castSucc) (nodes i.succ) →
    HasDerivWithinAt toFun (segDeriv i t) (Set.Icc (nodes i.castSucc) (nodes i.succ)) t
  derivContinuous : ∀ i : Fin nSeg,
    ContinuousOn (segDeriv i) (Set.Icc (nodes i.castSucc) (nodes i.succ))

/-- The `ρ`-arclength of a piecewise-$C^1$ curve. -/
noncomputable def curveLength {Ω : Set ℂ} (ρ : ℂ → ENNReal) (γ : PiecewiseC1 Ω) : ENNReal :=
  ∑ i : Fin γ.nSeg,
    ∫⁻ t in Set.Ioo (γ.nodes i.castSucc) (γ.nodes i.succ),
      ρ (γ.toFun t) * ENNReal.ofReal ‖γ.segDeriv i t‖

/-- A piecewise-$C^1$ H-graph in `Ω` with one leaf in each of the four boundary arcs `A 0, ..., A 3`.
Vertices `u, v` are joined by `e0`; `u` connects to `A 0, A 1` via `e1, e2`; `v` connects to
`A 2, A 3` via `e3, e4`. -/
structure HGraph (Ω : Set ℂ) (A : Fin 4 → Set ℂ) where
  u : ℂ
  v : ℂ
  e0 : PiecewiseC1 Ω
  e1 : PiecewiseC1 Ω
  e2 : PiecewiseC1 Ω
  e3 : PiecewiseC1 Ω
  e4 : PiecewiseC1 Ω
  e1_start : e1.toFun 0 ∈ A 0
  e1_end : e1.toFun 1 = u
  e2_start : e2.toFun 0 ∈ A 1
  e2_end : e2.toFun 1 = u
  e0_start : e0.toFun 0 = u
  e0_end : e0.toFun 1 = v
  e3_start : e3.toFun 0 = v
  e3_end : e3.toFun 1 ∈ A 2
  e4_start : e4.toFun 0 = v
  e4_end : e4.toFun 1 ∈ A 3

/-- The total `ρ`-length of an H-graph (all five edges weighted by 1). -/
noncomputable def hGraphLength {Ω : Set ℂ} {A : Fin 4 → Set ℂ}
    (ρ : ℂ → ENNReal) (Γ : HGraph Ω A) : ENNReal :=
  curveLength ρ Γ.e0 + curveLength ρ Γ.e1 + curveLength ρ Γ.e2 +
    curveLength ρ Γ.e3 + curveLength ρ Γ.e4

/-- The infimal `ρ`-length over all H-graphs in `Ω` with leaves in `A`. -/
noncomputable def familyLength (Ω : Set ℂ) (A : Fin 4 → Set ℂ) (ρ : ℂ → ENNReal) : ENNReal :=
  ⨅ Γ : HGraph Ω A, hGraphLength ρ Γ

/-- The area `∫_Ω ρ² dA` of a conformal metric `ρ |dz|` on `Ω`. -/
noncomputable def metricArea (Ω : Set ℂ) (ρ : ℂ → ENNReal) : ENNReal :=
  ∫⁻ z in Ω, (ρ z) ^ 2

/-- The conformal extremal length `sup_{ρ} (ℓ_ρ(H)² / A_ρ(Ω))` over measurable finite-area metrics. -/
noncomputable def extremalLength (Ω : Set ℂ) (A : Fin 4 → Set ℂ) : ENNReal :=
  ⨆ (ρ : ℂ → ENNReal) (_ : Measurable ρ) (_ : 0 < metricArea Ω ρ) (_ : metricArea Ω ρ < ⊤),
    (familyLength Ω A ρ) ^ 2 / metricArea Ω ρ

/-- A nonnegative `L²(Ω)` density `g` is a mean-length density for `HGraph Ω A` if pairing any
measurable metric `ρ` against `g` dominates the family length `ℓ_ρ(H)`. -/
def IsMeanLengthDensity (Ω : Set ℂ) (A : Fin 4 → Set ℂ)
    (g : Lp ℝ 2 (volume.restrict Ω)) : Prop :=
  0 ≤ᵐ[volume.restrict Ω] g ∧
  ∀ ρ : ℂ → ENNReal, Measurable ρ →
    familyLength Ω A ρ ≤ ∫⁻ z in Ω, ρ z * ENNReal.ofReal (g z)

/-- The closed convex set of nonnegative `L²(Ω)` densities having mean length at least `1`
against every mean-length density. -/
def admissibleL2 (Ω : Set ℂ) (A : Fin 4 → Set ℂ) : Set (Lp ℝ 2 (volume.restrict Ω)) :=
  {f | 0 ≤ᵐ[volume.restrict Ω] f ∧
    ∀ g, IsMeanLengthDensity Ω A g → (1 : ℝ) ≤ @inner ℝ _ _ f g}

/-- The closed convex constraint set determined by a finite family `F` of mean-length densities. -/
def finiteConstraint (Ω : Set ℂ) (F : Finset (Lp ℝ 2 (volume.restrict Ω))) :
    Set (Lp ℝ 2 (volume.restrict Ω)) :=
  {f | 0 ≤ᵐ[volume.restrict Ω] f ∧ ∀ g ∈ F, (1 : ℝ) ≤ @inner ℝ _ _ f g}

/-- `ρ` is the minimum-norm element (Euclidean `L²` projection of `0`) of `K`. -/
def IsMinNorm {Ω : Set ℂ} (K : Set (Lp ℝ 2 (volume.restrict Ω)))
    (ρ : Lp ℝ 2 (volume.restrict Ω)) : Prop :=
  ρ ∈ K ∧ ∀ f ∈ K, ‖ρ‖ ≤ ‖f‖

/-- The closed `60°`-`120°`-`60°`-`120°` unit-side rhombus with vertices
`(±√3/2, 0)` (angle `60°`) and `(0, ±1/2)` (angle `120°`). -/
def rhombus : Set ℂ :=
  {z : ℂ | |z.re| / Real.sqrt 3 + |z.im| ≤ 1 / 2}

/-- The four closed sides of the `60°`-`120°` rhombus in cyclic order. -/
def rhombusSide (k : Fin 4) : Set ℂ :=
  match k with
  | ⟨0, _⟩ => {z ∈ rhombus | z.re ≤ 0 ∧ z.im ≤ 0 ∧ -z.re / Real.sqrt 3 - z.im = 1 / 2}
  | ⟨1, _⟩ => {z ∈ rhombus | z.re ≤ 0 ∧ 0 ≤ z.im ∧ -z.re / Real.sqrt 3 + z.im = 1 / 2}
  | ⟨2, _⟩ => {z ∈ rhombus | 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.re / Real.sqrt 3 + z.im = 1 / 2}
  | ⟨3, _⟩ => {z ∈ rhombus | 0 ≤ z.re ∧ z.im ≤ 0 ∧ z.re / Real.sqrt 3 - z.im = 1 / 2}

theorem main :
    (∀ θ : Fin 4 → ℝ, ValidAngles θ →
      let Ω := closedUnitDisk
      let A := boundaryArc θ
      let K := admissibleL2 Ω A
      ∃! ρStar : Lp ℝ 2 (volume.restrict Ω),
        IsMinNorm K ρStar ∧
        0 < ‖ρStar‖ ^ 2 ∧
        extremalLength Ω A = ENNReal.ofReal ((‖ρStar‖ ^ 2)⁻¹) ∧
        (∀ f ∈ K, ‖ρStar‖ ^ 2 ≤ @inner ℝ _ _ ρStar f) ∧
        (∀ (F : Finset (Lp ℝ 2 (volume.restrict Ω))),
          (∀ g ∈ F, IsMeanLengthDensity Ω A g) →
          ∃! ρF : Lp ℝ 2 (volume.restrict Ω),
            IsMinNorm (finiteConstraint Ω F) ρF ∧
            ‖ρStar - ρF‖ ^ 2 ≤ ‖ρStar‖ ^ 2 - ‖ρF‖ ^ 2) ∧
        (∃ (F : ℕ → Finset (Lp ℝ 2 (volume.restrict Ω)))
           (ρ : ℕ → Lp ℝ 2 (volume.restrict Ω)),
          (∀ n, ∀ g ∈ F n, IsMeanLengthDensity Ω A g) ∧
          (∀ n, IsMinNorm (finiteConstraint Ω (F n)) (ρ n)) ∧
          Filter.Tendsto ρ Filter.atTop (nhds ρStar))) ∧
    (extremalLength rhombus rhombusSide = ENNReal.ofReal (2 * Real.sqrt 3) ∧
      (familyLength rhombus rhombusSide (fun _ => 1)) ^ 2 / metricArea rhombus (fun _ => 1) =
        extremalLength rhombus rhombusSide) := by
  sorry

end OMA.S_mo_206298
