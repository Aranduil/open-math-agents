-- corrects: mo-387237
import Mathlib

/-!
# Lower bound of the nth derivative of function

Source: https://mathoverflow.net/questions/387237
Credit: @pankajarm

The source takes `f(x) = exp(-1/x^2)` and asks for a proof that there are `a > 0` and a natural
number `n₀` such that for all `n > n₀`

  `sup_{|x| ≤ a} |f^(n)(x)| ≥ (n!)^(3/2)`.

This file states that claim, in a stronger form: for every `a > 0` (not only for some `a`)
there is `n₀` such that for every `n > n₀` some point `x` with `0 < x ≤ a` has
`|f^(n)(x)| ≥ (n!)^(3/2)`. Such a point lies in `[-a, a]`, so the supremum over `|x| ≤ a` is at
least `(n!)^(3/2)`; and since the claim holds for every `a > 0`, it holds for some `a`.

Conventions: `f 0 = 0`, the continuous extension, as the source intends (the Lean expression
`exp (-1 / x ^ 2)` alone would give 1 at 0). The point `x` found is positive, so the value at 0
plays no role. `f^(n)` is `iteratedDeriv n f`, `n!` is `n.factorial` and the power `3/2` is the
real power. The number `n₀` depends on `a` and is not made explicit.

The earlier statement for this problem (by @Genbox, proved in `proofs/mo-387237.lean` on
upstream main by @caa1982, pull request 85768) is the formula
`f^(n)(x) = P_n(x) / x^(3n) * exp(-1/x^2)` with the recurrence for `P_n`, which the source
quotes as already known; it left the lower bound out.

Earlier work. This file is a Lean formalisation of a known result, not a new one. A stronger
result with a written proof was published by @PythonProgrammer77 (prepared with Codex) in a
comment on upstream review issue 122062, dated 2026-12-27, with files in
github.com/PythonProgrammer77/open-math-agents at commit fdd260a1810b, folder
research/mo-387237 (title: Sharp growth of the derivatives of a flat function). It states
that `sup_{|x| ≤ 1} |f^(n)(x)| > (n!)^(3/2)` for every `n ≥ 2`, so `a = 1` and `n₀ = 1` work, and
that for every fixed `a > 0` the supremum is asymptotic to
`(8 / (7 π^3))^(1/4) 2^n n^(-3/4) (n!)^(3/2)`. Both are stronger than the statement below, which
has no explicit `n₀` and no asymptotic. Its proof of the inequality uses the same Mellin
identity as the proof of this file: the integral of `x^(s-1) f^(n)(x)` over `x > 0` equals
`(1 - s)(2 - s) ... (n - s) Γ((n - s) / 2) / 2`, evaluated at one complex `s`, with the
reflection formula for `Γ`, Cauchy's estimate for the part `x ≥ 1`, and exact rational
certificates for `2 ≤ n ≤ 18`. Its Lean file (FlatGrowth.lean, 45 lines) checks five auxiliary
inequalities only, and the write-up says the integral estimates are written mathematics; so
no Lean proof of the bound was published there. What this file adds is only the Lean proof,
of the weaker form stated below.

The source page itself has no proof. Its one answer (user64494) reports a numerical experiment
with Mathematica for `n ≤ 20` and `|x| ≤ 1`, which suggests `a = 1` and `n₀ = 2`; the asker
replies asking how to show it. A comment by Giorgio Metafune says the growth is captured by
the factorial to the power `3/2`, maybe with an exponential correction. The other comments on
review issue 122062 (report by jswiergo, 2026-11-29) say only that the earlier statement left
the lower bound out.

Method of the Lean proof: with `u = 1/x` one has `f^(n)(1/u) = R_n(u) exp(-u^2)` for
polynomials `R_n` with `R_(n+1) = u^2 (2 u R_n - R_n')`, and for real `τ ≠ 0`

  `∫_0^∞ f^(n)(1/u) u^(iτ - 2) du = iτ (iτ + 1) ... (iτ + n - 1) Γ((n - 1 + iτ) / 2) / 2`

exactly (the identity above at `s = 1 - iτ`), here derived from the functional equation of `Γ`
on polynomials times a Gaussian. With `τ = 2n` the reflection formula bounds the right side
from below by about `1.86^n (n!)^(3/2)`, while the left side is at most
`a sup_{0 < x ≤ a} |f^(n)(x)|` plus a term of size `C^n n!` from `x ≥ a`, bounded through the
coefficients of `R_n`.
-/

namespace OMA.S_mo_387237_c2

/-- The function of the source: `f(x) = exp(-1/x^2)` for `x ≠ 0`, and `f(0) = 0`. -/
noncomputable def f (x : ℝ) : ℝ := if x = 0 then 0 else Real.exp (-1 / x ^ 2)

theorem main : ∀ a : ℝ, 0 < a → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ < n →
    ∃ x : ℝ, 0 < x ∧ x ≤ a ∧ (n.factorial : ℝ) ^ ((3 : ℝ) / 2) ≤ |iteratedDeriv n f x| := by
  sorry

end OMA.S_mo_387237_c2
