import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Vanishing outside middle degree for a bounded global Kähler potential

Source: https://mathoverflow.net/questions/304034 (question and author's clarification)
Question by user94640, MathOverflow, CC BY-SA.
Credit: @Stevesgt40

We use reduced L² cohomology. On a complete Kähler manifold its (p,q) part
is represented by square-integrable harmonic forms of that type, equivalently
smooth forms of that type killed by d and its formal adjoint. See the L² Hodge
decomposition and Kähler identities, e.g. Demailly, Complex Analytic and
Differential Geometry, Chapter VIII, and his Hodge theory notes, Part II, p. 64. We express the adjoint equation weakly
against compactly supported smooth test forms in each chart.

All formulas use real coordinates on complex charts. For ω = i∂∂bar f the
metric g(u,v) = ω(u,Jv) is half the sum of the Hessian on (u,v) and on
(Ju,Jv). The single global function f is bounded. No gradient bound is imposed.
-/

namespace OMA.S_mo_304034

open MeasureTheory Manifold
open scoped ContDiff
noncomputable section

abbrev Model (n : ℕ) := Fin n → ℂ
abbrev Axis (n : ℕ) := Fin n × Bool
abbrev Form (n k : ℕ) := Model n → Model n [⋀^Fin k]→L[ℝ] ℂ

variable {n k : ℕ}

def axis (a : Axis n) : Model n :=
  fun i => if i = a.1 then (if a.2 then Complex.I else 1) else 0

def metric (h : Model n → ℝ) (x u v : Model n) : ℝ :=
  let D := fderiv ℝ (fderiv ℝ h) x
  (D u v + D (Complex.I • u) (Complex.I • v)) / 2

def gram (h : Model n → ℝ) (x : Model n) : Matrix (Axis n) (Axis n) ℝ :=
  fun i j => metric h x (axis i) (axis j)

/-- Inverse metric in each slot, with the Riemannian volume density.
Summing over ordered indices scales the usual pairing by k!, harmless for
both orthogonality and finiteness, including k = 0. -/
def pairing (h : Model n → ℝ) (a b : Form n k) (x : Model n) : ℂ :=
  let g := gram h x
  (Real.sqrt g.det : ℂ) *
    ∑ i : Fin k → Axis n, ∑ j : Fin k → Axis n,
      (∏ r : Fin k, (g⁻¹ (i r) (j r) : ℂ)) *
        a x (axis ∘ i) * star (b x (axis ∘ j))

/-- In degree zero the formal adjoint vanishes automatically. -/
def coclosed (h : Model n → ℝ) (U : Set (Model n)) :
    (k : ℕ) → Form n k → Prop
  | 0, _ => True
  | m + 1, a => ∀ b : Form n m, ContDiff ℝ ∞ b → HasCompactSupport b →
      tsupport b ⊆ U → (∫ x in U, pairing h a (extDeriv b) x) = 0

variable {X : Type} [MetricSpace X] [ChartedSpace (Model n) X]

abbrev Chart (n : ℕ) (X : Type) [MetricSpace X] [ChartedSpace (Model n) X] :=
  {e : OpenPartialHomeomorph X (Model n) // e ∈ atlas (Model n) X}

/-- Completeness is expressed using a compatible complete auxiliary metric
on X locally dominated by twice the frozen metric norm in each chart.
Indeed the intrinsic distance (truncated at one between or within components)
has this property by integrating along short line segments. Conversely, by
subdividing a smooth path, the auxiliary distance is at most twice its
Riemannian length. Intrinsic Cauchy sequences therefore converge in the common
manifold topology. The comparison is local, with no uniform chart radius. -/
def potential (n : ℕ) {Y : Type} [MetricSpace Y] [ChartedSpace (Model n) Y]
    (f : Y → ℝ) : Prop :=
  (∃ B : ℝ, ∀ y, |f y| ≤ B) ∧
  ∀ c : Chart n Y, let h := f ∘ c.val.symm
    ContDiffOn ℝ ∞ h c.val.target ∧
    ∀ x ∈ c.val.target,
      (∀ v : Model n, v ≠ 0 → 0 < metric h x v v) ∧
      ∃ r : ℝ, 0 < r ∧ ∀ y ∈ c.val.target, dist x y < r →
        dist (c.val.symm x) (c.val.symm y) ≤
          2 * Real.sqrt (metric h x (y - x) (y - x))

/-- Uniformly bound the masses of finite disjoint compact chart pieces.
By inner regularity and a countable chart cover this is exactly finite total
mass, without a choice of partition of unity or repeated counting on overlaps. -/
def squareIntegrable (f : X → ℝ) (a : Chart n X → Form n k) : Prop :=
  ∃ B : ℝ, ∀ (m : ℕ) (c : Fin m → Chart n X) (K : Fin m → Set (Model n)),
    (∀ i, IsCompact (K i) ∧ K i ⊆ (c i).val.target) →
    (∀ i j, i ≠ j → Disjoint ((c i).val.symm '' K i) ((c j).val.symm '' K j)) →
    (∑ i : Fin m, ∫ x in K i,
      (pairing (f ∘ (c i).val.symm) (a (c i)) (a (c i)) x).re) ≤ B

/-- Pullback compatibility makes the chart representatives a global form.
In total degree p+q the circle character z^p conjugate(z)^q singles out
precisely the (p,q) summand of complex-valued real alternating forms. -/
def harmonic (p q : ℕ) (f : X → ℝ) (a : Chart n X → Form n (p+q)) : Prop :=
  squareIntegrable f a ∧
  ∀ c : Chart n X,
    ContDiffOn ℝ ∞ (a c) c.val.target ∧
    coclosed (f ∘ c.val.symm) c.val.target (p+q) (a c) ∧
    ∀ x ∈ c.val.target,
      extDeriv (a c) x = 0 ∧
      (∀ (z : ℂ), ‖z‖ = 1 → ∀ v : Fin (p+q) → Model n,
        a c x (fun i => z • v i) = z^p * (star z)^q * a c x v) ∧
      ∀ d : Chart n X, c.val.symm x ∈ d.val.source →
        let T := d.val ∘ c.val.symm
        ∀ v : Fin (p+q) → Model n,
          a c x v = a d (T x) (fun i => fderiv ℝ T x (v i))

theorem main :
    ∀ (n : ℕ) (Y : Type) [MetricSpace Y] [CompleteSpace Y]
      [SecondCountableTopology Y] [ChartedSpace (Model n) Y]
      [IsManifold 𝓘(ℂ, Model n) ∞ Y] (f : Y → ℝ), potential n f →
    ∀ p q : ℕ, p + q ≠ n → ∀ a : Chart n Y → Form n (p+q),
      harmonic p q f a → ∀ (c : Chart n Y) (x : Model n), x ∈ c.val.target → a c x = 0 := by
  sorry

end
end OMA.S_mo_304034
