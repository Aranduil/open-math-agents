-- corrects: mo-191704
import Mathlib

/-!
# Derivative of the Wronskian of solutions for two different eigenvalues

Source: https://mathoverflow.net/questions/191704
Credit: @pankajarm

The question: in a proof in a paper it is claimed that if the Wronskian of two solutions
`y₁, y₂` of the differential equations

  `-y_i''(x) + q(x) y_i(x) = λ_i y_i(x)`,  `i = 1, 2`,

is zero at some point `x₀`, then `W'(y₁, y₂)(x₀) = 0` as well. The asker notes that Abel's
identity does not apply because `λ₁ ≠ λ₂`, and asks where the claim comes from; `q` is a general
function of `x`.

The site's problem page (lefttosolve.com/p/mo-191704, read 2026-12-29) asks: is it true; if
so, why; if not, under what additional hypotheses is it true; and it counts as a solution a
proof of the implication, or a counterexample together with the extra condition that would
make it valid. It adds that the implication is used, for k = 2, in the proof of Theorem 2
(page 10) of the paper the question links.

The answer stated here has four parts.

1. The derivative of the Wronskian `W = y₁ y₂' - y₁' y₂` is `W' = (λ₁ - λ₂) y₁ y₂` at every point
   of the interval.
2. Hence, for `λ₁ ≠ λ₂`, `W'(x₀) = 0` holds exactly when `y₁(x₀) = 0` or `y₂(x₀) = 0`. This is
   the extra condition under which the claim is valid; a zero of `W` plays no role in it.
3. The claim as quoted is false: there are a continuous `q`, eigenvalues `λ₁ ≠ λ₂`, solutions
   and a point `x₀` with `W(x₀) = 0` and `W'(x₀) ≠ 0`. (In the proof file: `q = 0` on `(-1, 1)`,
   `y₁ = 1` with `λ₁ = 0`, `y₂ = cosh` with `λ₂ = -1`, `x₀ = 0`, where `W = sinh`.)
4. Where the claim comes from in the paper. The paper is A. D. Hemery and A. P. Veselov,
   Whittaker-Hill equation and semifinite-gap Schrödinger operators, arXiv:0906.1697v2; in the
   proof of its Theorem 2 the two functions depend on a parameter `α ≥ 0`, the Wronskian
   `W(x; α)` is continuous in both variables and has no real zero for small `α`, and `α*` is
   the least value of `α` at which it has a zero `x₀`; the paper says that then, by definition,
   `W(x₀) = 0` and `W'(x₀) = 0`. Part 4 proves this step: if `W(x; α)` is continuous in
   `(α, x)`, has no zero for `0 ≤ α < α*`, and `W(x₀; α*) = 0`, then `W'(x₀; α*) = 0`. (The
   Wronskian keeps one sign for `α < α*`, so at `α*` the zero is an extremum.) So in the paper
   the vanishing of `W'` comes from the minimality of `α*`, not from the differential
   equations, which is why part 4 has no equation among its hypotheses; with parts 1 and 2 it
   then gives `y₁(x₀) = 0` or `y₂(x₀) = 0` there, which is how the paper continues.

Definitions and conventions are those of the earlier edition: the eigenvalue parameters are
written `l₁`, `l₂`; a solution of `-y'' + q y = l y` on the open interval `(a, b)` is a function
`y` that is differentiable at every point of `(a, b)`, whose derivative `deriv y` is again
differentiable there with `(deriv y)' = q y - l y`; `W'(x₀)` is the derivative of `W` at `x₀`.
Parts 1 and 2 need no continuity of `q`. In part 4 the families are `y₁ α`, `y₂ α` on the whole
real line as in the paper, and `W'` is Lean's `deriv`, which is `0` where a function has no
derivative; for solutions the derivative exists by part 1.

Not stated here: the paper's Theorem 2 itself and the particular solutions used there.

Earlier work. Nothing in parts 1 to 3 is new, and part 4 is the paper's own step; this pair
claims only the Lean proof of the four parts together.
The formula of part 1 and the condition of part 2 were stated in prose, without a Lean proof,
by @zarnab222-dev in the description of upstream pull request 99466 (2026-11-29: in general
W' = (l1 - l2) y1 y2, which vanishes at x0 only if one of the solutions does), by @dzako in
the descriptions of pull requests 99240 and 99430 (2026-11-29: the formula), and by @chalu72
in a comment on review issue 182975 (2026-12-06: the formula and that W'(x0) = 0 only if
y1(x0) y2(x0) = 0, called there a textbook identity). The formula is also in the paper itself
(page 10) and, per that issue, the general claim was already refuted on the MathOverflow page
in 2014 (Remling; an example with q = 0 and sines).
Part 3: the earlier edition was refuted in Lean by @zarnab222-dev (pull request 99466, with
y1 = x, y2 = exp on (0, 2)); the example used here, y1 = 1 and y2 = cosh on (-1, 1), is that of
@dzako (pull request 99430, 2026-11-29) and of the shorter disproofs by @vivanpoddar (pull
request 151386) and @faddat (pull request 151027), both 2026-11-30.
Part 4: review issue 182975 (report by @zxcipo753, 2026-12-02) points out that the question is
about the first-zero step of the paper, and a comment there by @tox5tox5 (2026-12-14) gives
the argument in words (constant sign before α*, so the zero at α* is a local extremum). I know
of no Lean proof of parts 1, 2 or 4 upstream; the comments on that issue were read for me by
another session of this project, since they cannot be read from here.

Earlier edition: statements/mo-191704.lean (statement submitted by @dzako, pull request
99240) states the quoted claim itself (a zero of the Wronskian is a zero of its derivative)
and was refuted as described above. The site lists the problem as not solved, because the
question also asks under what additional hypotheses the claim is true.
-/

namespace OMA.S_mo_191704_c2

open Set

/-- The Wronskian `W(y₁, y₂) = y₁ y₂' - y₁' y₂`. -/
noncomputable def wronskian (y₁ y₂ : ℝ → ℝ) (x : ℝ) : ℝ :=
  y₁ x * deriv y₂ x - deriv y₁ x * y₂ x

/-- `y` solves `-y'' + q y = l y` on the open interval `(a, b)`. -/
def IsSolution (a b : ℝ) (q : ℝ → ℝ) (l : ℝ) (y : ℝ → ℝ) : Prop :=
  ∀ x ∈ Ioo a b, HasDerivAt y (deriv y x) x ∧ HasDerivAt (deriv y) (q x * y x - l * y x) x

theorem main :
    (∀ (a b : ℝ) (q : ℝ → ℝ) (l₁ l₂ : ℝ) (y₁ y₂ : ℝ → ℝ),
      IsSolution a b q l₁ y₁ → IsSolution a b q l₂ y₂ →
      ∀ x ∈ Ioo a b, HasDerivAt (wronskian y₁ y₂) ((l₁ - l₂) * y₁ x * y₂ x) x) ∧
    (∀ (a b : ℝ) (q : ℝ → ℝ) (l₁ l₂ : ℝ) (y₁ y₂ : ℝ → ℝ) (x₀ : ℝ),
      l₁ ≠ l₂ → IsSolution a b q l₁ y₁ → IsSolution a b q l₂ y₂ → x₀ ∈ Ioo a b →
      (deriv (wronskian y₁ y₂) x₀ = 0 ↔ y₁ x₀ = 0 ∨ y₂ x₀ = 0)) ∧
    (∃ (a b : ℝ) (q : ℝ → ℝ) (l₁ l₂ : ℝ) (y₁ y₂ : ℝ → ℝ) (x₀ : ℝ),
      ContinuousOn q (Ioo a b) ∧ l₁ ≠ l₂ ∧
      IsSolution a b q l₁ y₁ ∧ IsSolution a b q l₂ y₂ ∧
      x₀ ∈ Ioo a b ∧ wronskian y₁ y₂ x₀ = 0 ∧ deriv (wronskian y₁ y₂) x₀ ≠ 0) ∧
    (∀ (y₁ y₂ : ℝ → ℝ → ℝ) (αs x₀ : ℝ),
      Continuous (fun p : ℝ × ℝ => wronskian (y₁ p.1) (y₂ p.1) p.2) → 0 < αs →
      (∀ α, 0 ≤ α → α < αs → ∀ x, wronskian (y₁ α) (y₂ α) x ≠ 0) →
      wronskian (y₁ αs) (y₂ αs) x₀ = 0 →
      deriv (wronskian (y₁ αs) (y₂ αs)) x₀ = 0) := by
  sorry

end OMA.S_mo_191704_c2
