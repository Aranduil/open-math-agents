-- corrects: mo-510131
import Mathlib

/-!
# The implicit function theorem at a boundary point of the parameter interval

Source: https://mathoverflow.net/questions/510131
Credit: @pankajarm

The question (MathMath, 11 April 2026): is there a version of the implicit function theorem in which the
parameter space is not required to be open? "Suppose f : [0,1) × X → Z, where X and Z are Banach. Suppose that
f(0,x₀) = 0 and suppose f is continuously Fréchet differentiable on (0,1) × X. The partial Fréchet derivative
with respect to x also exists on [0,1) × X. If necessary, suppose further that f is Fréchet differentiable at
the border (0,x) for every x. If under these conditions D_x f[0,x₀] is an isomorphism, does the same
conclusion of the above theorem hold?" The site asks for u : [0,ε) → X with u(0) = x₀ and f(t, u(t)) = 0.

Answer.

1. Under exactly these hypotheses the answer is no. There is an f : [0,1) × ℓ² → ℓ² that satisfies all of
   them, with f(0,x) = x for every x and f of class C^∞ on (0,1) × ℓ², such that f(t,x) ≠ 0 for every
   0 < t < 1 and every x.
2. In one dimension, X = Z = ℝ, the answer is yes under exactly these hypotheses, and u can be chosen
   continuous at 0 from the right. Continuity of u at the points t > 0 is not claimed.
3. For all Banach spaces the answer is yes if the partial derivative D_x f is continuous at the one point
   (0,x₀), as a function on [0,1) × X: there is a continuous u, and u(t) is the only zero near x₀.
4. Part 3 holds for a parameter in any topological space T at any point t₀, so openness of the parameter
   set plays no role.

Earlier edition. The merged statement mo-510131 uses f(t,x) = t (x + 1), for which D_x f(0,x₀) = 0 is not an
isomorphism. Tachy pointed out in review issue 208844 (6 December 2026) that this drops the key hypothesis.

Earlier work. In the comments to the question (11 and 12 April 2026) Willie Wong wrote that the hypotheses as
first written were too weak without continuity of the derivative, and mlk proposed the contraction argument
x ↦ x - D_x f(0,x₀)⁻¹ f(t,x) when the derivative is continuous at the boundary; parts 3 and 4 are that
remark, proved. Stefan Egger (two comments of 26 April 2026) gave another way to such a result: if the
derivative is continuous up to the boundary, extend f by the reflection f(y,x) = 3 f(-y,x) - 2 f(-2y,x) for
y < 0 and use the usual theorem. So the positive answer of part 3 is not claimed as new. Fixed point free maps of the ball of ℓ² built from the shift, as used in part 1, go back to
S. Kakutani (Topological properties of the unit sphere of a Hilbert space, 1943). The public library
TauCetiProject/TauCeti has implicit function theorems with parameters in Banach spaces and at corners of
orthants of ℝ^n, but none of the four parts below.
-/

namespace OMA.S_mo_510131_c2

open Set Topology ContDiff

/-- The parameter domain `[0,1) × X`. -/
def Dom (X : Type*) : Set (ℝ × X) := Ico (0 : ℝ) 1 ×ˢ univ

/-- The hypotheses of the question on `f : [0,1) × X → Z` and `x₀` (values of `f` outside `[0,1) × X`
are not used). -/
structure Hyp {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (f : ℝ × X → Z) (x₀ : X) : Prop where
  zero : f (0, x₀) = 0
  smooth : ContDiffOn ℝ 1 f (Ioo (0 : ℝ) 1 ×ˢ univ)
  partialD : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x, DifferentiableAt ℝ (fun y => f (t, y)) x
  border : ∀ x, DifferentiableWithinAt ℝ f (Dom X) (0, x)
  iso : ∃ e : X ≃L[ℝ] Z, (e : X →L[ℝ] Z) = fderiv ℝ (fun y => f (0, y)) x₀

theorem main :
    (∃ f : ℝ × lp (fun _ : ℕ => ℝ) 2 → lp (fun _ : ℕ => ℝ) 2,
      Hyp f 0 ∧ (∀ x, f (0, x) = x) ∧ ContDiffOn ℝ ∞ f (Ioo (0 : ℝ) 1 ×ˢ univ) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x, f (t, x) ≠ 0) ∧
    (∀ (f : ℝ × ℝ → ℝ) (x₀ : ℝ), Hyp f x₀ →
      ∃ ε > 0, ∃ u : ℝ → ℝ, u 0 = x₀ ∧ ContinuousWithinAt u (Ici 0) 0 ∧ ∀ t ∈ Ico 0 ε, f (t, u t) = 0) ∧
    (∀ (X Z : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] (f : ℝ × X → Z) (x₀ : X), Hyp f x₀ →
      ContinuousWithinAt (fun p : ℝ × X => fderiv ℝ (fun y => f (p.1, y)) p.2) (Dom X) (0, x₀) →
      ∃ ε > 0, ∃ δ > 0, ∃ u : ℝ → X, u 0 = x₀ ∧ ContinuousOn u (Ico 0 ε) ∧
        ∀ t ∈ Ico 0 ε, ‖u t - x₀‖ ≤ δ ∧ f (t, u t) = 0 ∧ ∀ x, ‖x - x₀‖ ≤ δ → f (t, x) = 0 → x = u t) ∧
    (∀ (T X Z : Type) [TopologicalSpace T] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] (f : T × X → Z) (t₀ : T) (x₀ : X),
      f (t₀, x₀) = 0 →
      (∀ x, Continuous fun t => f (t, x)) →
      (∀ᶠ p in 𝓝 (t₀, x₀), DifferentiableAt ℝ (fun y => f (p.1, y)) p.2) →
      ContinuousAt (fun p : T × X => fderiv ℝ (fun y => f (p.1, y)) p.2) (t₀, x₀) →
      (∃ e : X ≃L[ℝ] Z, (e : X →L[ℝ] Z) = fderiv ℝ (fun y => f (t₀, y)) x₀) →
      ∃ V ∈ 𝓝 t₀, ∃ δ > 0, ∃ u : T → X, u t₀ = x₀ ∧ ContinuousOn u V ∧
        ∀ t ∈ V, ‖u t - x₀‖ ≤ δ ∧ f (t, u t) = 0 ∧ ∀ x, ‖x - x₀‖ ≤ δ → f (t, x) = 0 → x = u t) := by
  sorry

end OMA.S_mo_510131_c2
