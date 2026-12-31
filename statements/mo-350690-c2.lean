-- corrects: mo-350690
import Mathlib

/-!
# Real analytic function: zero set of the gradient is a subset of the zero set of the function

Source: https://mathoverflow.net/questions/350690
Credit: @pankajarm

The source asks for a proof of a statement used without proof by Bierstone and Milman
("Semianalytic and subanalytic sets", proof of Proposition 6.8, the Lojasiewicz gradient
inequality): for every function g that is real analytic in a neighbourhood of the origin of R^n
with g(0) = 0 and grad g(0) = 0, there is a small ball K centred at the origin in which the zero
set of grad g is contained in the zero set of g.

This is the statement below, for every n and every such g. The ball is the open ball of radius r
of the Euclidean space R^n, and "real analytic in a neighbourhood of the origin" is `AnalyticAt`
at the origin. The Lean proof does not use the Lojasiewicz gradient inequality (the source needs the
statement in order to prove that inequality), curve selection or a stratification: g is extended
to a holomorphic function of n complex variables and the variables are eliminated one at a time.
The hypothesis grad g(0) = 0 is kept as in the source; the proof does not need it.

Earlier work. The page has no answer. In its comments Alexandre Eremenko says that when the zero
set of the gradient is not isolated at 0 one can integrate along it to see that the function is
zero on it, and Ben McKay adds that this needs something like the Weierstrass preparation theorem,
to know that any two points of that set in a small ball are joined by a rectifiable path. A
published proof of a stronger statement (a real analytic function has finitely many critical
values on every compact set) is J. Soucek and V. Soucek, Morse-Sard theorem for real-analytic
functions, Comment. Math. Univ. Carolinae 13 (1972), 45-51; it rests on the decomposition of
complex analytic germs into irreducible branches.

Earlier work on this site. On review issue 196335 of lefttosolve2/open-math-agents (opened by
Tachy on 2026-12-05, which reports that the former edition states only one-variable monomials),
PythonProgrammer77 published on 2026-12-27 07:48 UTC a written answer to the same claim: a
precise reference (Bierstone and Milman, Corollary 2.7(3) of the same paper) and an argument (the
critical set of g is semianalytic, hence locally connected; on a connected relative
neighbourhood of the origin in it the values of g form an interval of critical values, which is
a single point by Sard's theorem). Their Lean file LocalCriticalValues.lean (repository
PythonProgrammer77/open-math-agents, folder research/mo-350690) checks the topological step
from the cited theorems as hypotheses; it is not a Lean proof of the claim. So the result was
already proved in writing, there and in the literature above. What this edition adds is only a
complete Lean formalisation of it, with no analytic theorem assumed; the Lean proof goes by a
different argument (described above) because the pinned Mathlib has neither semianalytic sets
nor Sard's theorem.

The former edition (statement by @Genbox, proved on main by @samuelkahessay, pull request 171729)
stated only the one-variable monomials g(x) = x^k with k ≥ 2.
-/

namespace OMA.S_mo_350690_c2

theorem main : ∀ (n : ℕ) (g : EuclideanSpace ℝ (Fin n) → ℝ),
    AnalyticAt ℝ g 0 → g 0 = 0 → gradient g 0 = 0 →
    ∃ r : ℝ, 0 < r ∧ ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ < r → gradient g x = 0 → g x = 0 := by
  sorry

end OMA.S_mo_350690_c2
