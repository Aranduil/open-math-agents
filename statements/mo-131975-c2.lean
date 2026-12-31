-- corrects: mo-131975
import Mathlib

/-!
# Vanishing divided differences on equally spaced grids (smooth functions)

Source: https://mathoverflow.net/questions/131975
Credit: @yhay81

The question (posted by George) states: for a real-valued function `f` on `[0, 1]`, if the divided
difference `[0, 1/(N+m), ..., (N+m)/(N+m); f]` vanishes for every positive integer `m`, must `f`
agree on `[0, 1]` with a polynomial of degree at most `N`? A remark states that `f` may be assumed
to satisfy smoothness properties, for example to be infinitely differentiable or analytic on
`[0, 1]`. In comments, JCM asks whether continuity of `f` on `[0, 1]` is required (noting
Dirichlet's indicator of the irrationals), George confirms that `f` must be supposed at least
continuous on `[0, 1]` and repeats that differentiability may be assumed, and Todd Trimble
comments on close votes. The question has no answers on MathOverflow.

The former edition (`mo-131975`) omits all regularity hypotheses, allowing the indicator of a
single irrational point as a degenerate counterexample. This edition adds the hypothesis
`ContDiffOn ℝ (⊤ : ℕ∞) f (Set.Icc (0 : ℝ) 1)` (infinitely differentiable on `[0, 1]`, matching
the remark; note that in `WithTop ℕ∞`, `(⊤ : ℕ∞)` is `C^∞`, whereas `⊤` denotes analyticity).
Because every infinitely differentiable function on `[0, 1]` is continuous on `[0, 1]`, any
counterexample to this edition also refutes the continuous version clarified by George. The
former edition lists no `Credit:` line in its docstring.

Not covered: the analytic hypothesis mentioned in the remark (and the theorem of Konyagin and
Popov for functions analytic in a neighborhood of the ellipse `4 (x - 1/2)^2 + 9 y^2 ≤ 1`), and the
full characterization of supports of smooth solutions (Valery V. Volchkov and Vitaly V. Volchkov,
arXiv:2612.16511).
-/

namespace OMA.S_mo_131975_c2

noncomputable def dividedDifference (f nodes : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, i => f i
  | n + 1, i =>
    (dividedDifference f nodes n (i + 1) - dividedDifference f nodes n i) /
      (nodes (i + n + 1) - nodes i)

theorem main :
    ∀ (N : ℕ) (f : ℝ → ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) f (Set.Icc (0 : ℝ) 1) →
      (∀ m : ℕ, 0 < m →
        dividedDifference (fun i => f ((i : ℝ) / (N + m : ℕ)))
          (fun i => (i : ℝ) / (N + m : ℕ)) (N + m) 0 = 0) →
      ∃ p : Polynomial ℝ, p.natDegree ≤ N ∧
        ∀ x ∈ Set.Icc (0 : ℝ) 1, p.eval x = f x := by
  sorry

end OMA.S_mo_131975_c2
