-- corrects: mo-336543
import Mathlib

/-!
# Linear independence of the functions `φ(wᵀ x_i)`: exactly the non-polynomial `φ`

Source: https://mathoverflow.net/questions/336543
Credit: @pankajarm

The question: let `x_1, ..., x_n ∈ R^d` be points so that no one point is in the positive span
of another, that is, there is no pair `x_i, x_j` with `x_i = α x_j` for a positive scalar `α`.
Let `φ : R → R` be a function. The asker wants the most general conditions on `φ` such that the
functions `φ(w^T x_1), ..., φ(w^T x_n)` of `w ∈ R^d` are linearly independent, and names three
examples for which they would like to show this: `φ(z) = log(1 + e^z)`, `φ(z) = max(0, z)` and
`φ(z) = 1/(1 + e^{-z})`.

In the comments the asker says the points are arbitrary (any choice of points not in co-radial
position) and then writes that the result should hold for `φ` that is not a polynomial as long
as no `x_i = α x_j` with `α` not necessarily positive, unlike the question. So the hypothesis
the asker settles on is that the points are pairwise non-proportional, and the conjectured
condition is that `φ` is not a polynomial.

The answer stated here.

1. For continuous `φ` the conjectured condition is exactly right: the functions
   `w ↦ φ(wᵀ x_i)` are linearly independent for every `n`, `d` and every choice of nonzero,
   pairwise non-proportional points if and only if `φ` is not a polynomial function.
2. In particular this holds for the three examples: softplus, ReLU and the sigmoid.
3. A remark on the hypothesis as first written (only positive multiples excluded): there the
   claim fails for all three examples, already with nonzero points, because a point `x` may
   occur together with `-x` and
   `log(1 + e^z) - log(1 + e^{-z}) = z`, `max(0, z) - max(0, -z) = z`,
   `1/(1 + e^{-z}) + 1/(1 + e^{z}) = 1`.

Formalization. Points are `x : Fin n → Fin d → ℝ`. The function attached to `x i` is
`w ↦ φ (∑ k, w k * x i k)` on `Fin d → ℝ`, with `LinearIndependent ℝ` in the space of functions
`(Fin d → ℝ) → ℝ`, as in the earlier edition. `NonProportional x` says that every point is
nonzero and no point is a real multiple of another; the points have to be nonzero, since the
function of the zero point is the constant `φ 0`. `IndependentFor φ` is the independence for
all such configurations. `IsPolynomialFunction φ` says that `φ` agrees everywhere with a real
polynomial. `NoPositiveMultiple` is the hypothesis as first written in the question and
`FailsFor φ` says that some configuration of nonzero points satisfying it gives functions that
are not linearly independent.

Not stated here: functions `φ` that are not continuous.

Earlier work: the earlier edition stated independence for the three examples under
`NoPositiveMultiple` alone. It was refuted first by @zarnab222-dev (upstream pull request 96707,
29 Nov 2026), with a Lean proof of the sigmoid counterexample: the four nonzero points
`e₁, -e₁, e₂, -e₂` and `s(z) + s(-z) = 1`. The text of that pull request also names the ReLU
relation `max(0, z) - max(0, -z) = z` with six points and says that the same pattern serves the
other two functions, without a Lean proof of these. The same day @caa1982's pull request 96755 (closed) gave a
Lean proof that refutes the ReLU part with the six nonzero points `±e₁, ±e₂, ±(e₁ + e₂)` and
`max(0, t) - max(0, -t) = t`. A later, shorter proof by
@adamwoodland-personal (pull request 179557, 2 Dec 2026), which refutes the ReLU part with one
point equal to zero in `R^0`, is the one now on upstream main. @jswiergo (upstream issue 259425,
11 Dec 2026) described the counterexamples again by hand, for the sigmoid with the same four points
and for softplus and ReLU with the points `±e₁, ±e₂, ±(e₁ + e₂)` and `f(z) - f(-z) = z`. Part 3 here
rests on the same three identities; the counterexamples are not claimed as new. Upstream issue
277237 (@CydeWeys, 13 Dec 2026) reports that the disproof on upstream main uses only the degenerate
zero point. The condition that `φ` is not a polynomial is the asker's own conjecture from the
comments; that sums of ridge functions with pairwise non-proportional directions force polynomial
profiles is classical. Parts 1 and 2 are in none of these pull requests or issues.
-/

namespace OMA.S_mo_336543_c2

/-- Every point is nonzero and no point is a real multiple of another point. -/
def NonProportional {n d : ℕ} (x : Fin n → Fin d → ℝ) : Prop :=
  (∀ i, x i ≠ 0) ∧ ∀ i j, i ≠ j → ∀ α : ℝ, x i ≠ α • x j

/-- For every configuration of nonzero, pairwise non-proportional points, the functions
`w ↦ φ (wᵀ x_i)` are linearly independent. -/
def IndependentFor (φ : ℝ → ℝ) : Prop :=
  ∀ (n d : ℕ) (x : Fin n → Fin d → ℝ), NonProportional x →
    LinearIndependent ℝ (fun i : Fin n => fun w : Fin d → ℝ => φ (∑ k, w k * x i k))

/-- `φ` agrees everywhere with a real polynomial. -/
def IsPolynomialFunction (φ : ℝ → ℝ) : Prop :=
  ∃ p : Polynomial ℝ, ∀ z, φ z = p.eval z

/-- The hypothesis as first written: no point is a positive multiple of another point. -/
def NoPositiveMultiple {n d : ℕ} (x : Fin n → Fin d → ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ α : ℝ, 0 < α → x i ≠ α • x j

/-- There is a configuration of nonzero points, none a positive multiple of another, for which
the functions `w ↦ φ (wᵀ x_i)` are not linearly independent. -/
def FailsFor (φ : ℝ → ℝ) : Prop :=
  ∃ (n d : ℕ) (x : Fin n → Fin d → ℝ), (∀ i, x i ≠ 0) ∧ NoPositiveMultiple x ∧
    ¬ LinearIndependent ℝ (fun i : Fin n => fun w : Fin d → ℝ => φ (∑ k, w k * x i k))

/-- For continuous `φ`, independence for all non-proportional configurations holds exactly when
`φ` is not a polynomial; it holds for softplus, ReLU and the sigmoid; and under the hypothesis
as first written it fails for all three. -/
theorem main :
    (∀ φ : ℝ → ℝ, Continuous φ → (IndependentFor φ ↔ ¬ IsPolynomialFunction φ)) ∧
    IndependentFor (fun z => Real.log (1 + Real.exp z)) ∧
    IndependentFor (fun z => max 0 z) ∧
    IndependentFor (fun z => 1 / (1 + Real.exp (-z))) ∧
    FailsFor (fun z => Real.log (1 + Real.exp z)) ∧
    FailsFor (fun z => max 0 z) ∧
    FailsFor (fun z => 1 / (1 + Real.exp (-z))) := by
  sorry

end OMA.S_mo_336543_c2
