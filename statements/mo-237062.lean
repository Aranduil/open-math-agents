import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.MetricSpace.Lipschitz

namespace OMA.S_mo_237062

/-- Classical `i`-th partial derivative of `φ : ℝⁿ → ℂ` at `x`. -/
noncomputable def partialDeriv {n : ℕ} (i : Fin n)
    (φ : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) : ℂ :=
  deriv (fun s : ℝ => φ (Function.update x i s)) (x i)

/-- Magnetic covariant derivative `(∇^b_i φ)(x) = ∂_i φ(x) + i b_i(x) φ(x)`. -/
noncomputable def magneticDeriv {n : ℕ} (b : (Fin n → ℝ) → (Fin n → ℝ))
    (i : Fin n) (φ : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) : ℂ :=
  partialDeriv i φ x + Complex.I * (b x i : ℂ) * φ x

/-- A real `n × n` matrix field `A` on `ℝⁿ` is bounded, symmetric, and uniformly strictly
positive definite. -/
def IsUniformlyElliptic {n : ℕ} (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ x : Fin n → ℝ, (A x).IsSymm) ∧
  ∃ lam Lam : ℝ, 0 < lam ∧ lam ≤ Lam ∧
    (∀ (x ξ : Fin n → ℝ),
      lam * (∑ i : Fin n, ξ i ^ 2) ≤ ∑ i : Fin n, ∑ j : Fin n, A x i j * ξ i * ξ j) ∧
    (∀ (x : Fin n → ℝ) (i j : Fin n), |A x i j| ≤ Lam)

/-- The Lorentz weak-`Lᵖ` bound `sup_{t > 0} t · |{x ∈ ℝⁿ : |g(x)| > t}|^{1/p} ≤ M`. -/
def HasWeakLpBound {n : ℕ} (p M : ℝ) (g : (Fin n → ℝ) → ℝ) : Prop :=
  MeasureTheory.AEStronglyMeasurable g MeasureTheory.volume ∧
  ∀ t : ℝ, 0 < t →
    MeasureTheory.volume {x : Fin n → ℝ | t < |g x|} < ⊤ ∧
    t * (MeasureTheory.volume {x : Fin n → ℝ | t < |g x|}).toReal ^ (1 / p) ≤ M

/-- Membership of `g : ℝⁿ → ℝ` in the Lorentz space `L^{p, ∞}(ℝⁿ)`. -/
def MemWeakLp {n : ℕ} (p : ℝ) (g : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ HasWeakLpBound p M g

/-- Membership of `u : ℝⁿ → ℂ` in `L²_loc(ℝⁿ)`. -/
def MemL2Loc {n : ℕ} (u : (Fin n → ℝ) → ℂ) : Prop :=
  ∀ K : Set (Fin n → ℝ), IsCompact K →
    MeasureTheory.MemLp u 2 (MeasureTheory.volume.restrict K)

/-- `w` is the distributional `i`-th partial derivative of `u` on `ℝⁿ`. -/
def HasWeakPartialDeriv {n : ℕ} (i : Fin n) (u w : (Fin n → ℝ) → ℂ) : Prop :=
  ∀ φ : (Fin n → ℝ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    (∫ x : Fin n → ℝ, u x * partialDeriv i φ x) = -(∫ x : Fin n → ℝ, w x * φ x)

/-- Membership of `v : ℝⁿ → ℂ` in `H¹_loc(ℝⁿ)` with weak gradient `dv`. -/
def MemH1LocWith {n : ℕ} (v : (Fin n → ℝ) → ℂ)
    (dv : Fin n → (Fin n → ℝ) → ℂ) : Prop :=
  MemL2Loc v ∧ (∀ i : Fin n, MemL2Loc (dv i)) ∧
  ∀ i : Fin n, HasWeakPartialDeriv i v (dv i)

/-- Membership of `v : ℝⁿ → ℂ` in `H²_loc(ℝⁿ)`. -/
def MemH2Loc {n : ℕ} (v : (Fin n → ℝ) → ℂ) : Prop :=
  ∃ (dv : Fin n → (Fin n → ℝ) → ℂ) (d2v : Fin n → Fin n → (Fin n → ℝ) → ℂ),
    MemH1LocWith v dv ∧
    (∀ i j : Fin n, MemL2Loc (d2v i j)) ∧
    ∀ i j : Fin n, HasWeakPartialDeriv i (dv j) (d2v i j)

/-- `v ∈ H¹_loc(ℝⁿ)` (with weak gradient `dv`) is a divergence-form weak solution of the
magnetic elliptic equation `-∇^b · (A(x) ∇^b v) + c(x) v = f` on `ℝⁿ`. -/
def IsWeakMagneticSolution {n : ℕ}
    (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (b : (Fin n → ℝ) → (Fin n → ℝ))
    (c : (Fin n → ℝ) → ℝ)
    (f v : (Fin n → ℝ) → ℂ)
    (dv : Fin n → (Fin n → ℝ) → ℂ) : Prop :=
  MemH1LocWith v dv ∧
  ∀ φ : (Fin n → ℝ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    (∫ x : Fin n → ℝ,
      (∑ i : Fin n, ∑ j : Fin n,
        (A x i j : ℂ) * (dv j x + Complex.I * (b x j : ℂ) * v x) *
          starRingEnd ℂ (magneticDeriv b i φ x)) +
      (c x : ℂ) * v x * starRingEnd ℂ (φ x)) =
    ∫ x : Fin n → ℝ, f x * starRingEnd ℂ (φ x)

/-- Interior `H²_loc` regularity question for divergence-form magnetic elliptic equations
`-∇^b · (A(x) ∇^b v) + c v = f` on `ℝⁿ` (`n ≥ 3`): with bounded uniformly strictly positive
symmetric locally Lipschitz `A`, magnetic potential `b ∈ L^{n, ∞}(ℝⁿ; ℝⁿ)` (with no assumption
on derivatives of `b`), and real scalar potential `c ∈ L^{n/2, ∞}(ℝⁿ)` with sufficiently small
negative part `c₋` in `L^{n/2, ∞}(ℝⁿ)`, does `f ∈ L²_loc(ℝⁿ)` imply `v ∈ H²_loc(ℝⁿ)`? -/
theorem main :
    ∀ n : ℕ, 3 ≤ n →
      ∃ ε : ℝ, 0 < ε ∧
        ∀ (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
          (b : (Fin n → ℝ) → (Fin n → ℝ))
          (c : (Fin n → ℝ) → ℝ)
          (f v : (Fin n → ℝ) → ℂ)
          (dv : Fin n → (Fin n → ℝ) → ℂ),
          IsUniformlyElliptic A →
          (∀ i j : Fin n, LocallyLipschitz (fun x => A x i j)) →
          (∀ i : Fin n, MeasureTheory.AEStronglyMeasurable (fun x => b x i)
            MeasureTheory.volume) →
          MemWeakLp (n : ℝ) (fun x => Real.sqrt (∑ i : Fin n, (b x i) ^ 2)) →
          MemWeakLp ((n : ℝ) / 2) c →
          HasWeakLpBound ((n : ℝ) / 2) ε (fun x => max (-c x) 0) →
          MemL2Loc f →
          IsWeakMagneticSolution A b c f v dv →
          MemH2Loc v := by
  sorry

end OMA.S_mo_237062
