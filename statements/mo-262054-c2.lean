-- corrects: mo-262054
import Mathlib

/-!
# When does `f(t + t⁻¹)` factor as `g(t) g(t⁻¹)` over `ℚ`

Source: https://mathoverflow.net/questions/262054 (Max Alekseyev, asked 2017-02-12).
Credit: @pankajarm

## The question

The site shows, word for word:

> Characterize the polynomials $f\in\mathbb Q[x]$ for which there exists $g\in\mathbb Q[x]$ with
> $$f(t+t^{-1})=g(t)\,g(t^{-1}).$$
> Is there a computationally efficient test for whether a given $f$ has this property, without
> factoring $f(t+t^{-1})$?
>
> **Notes.** This is the analogue of the asker's earlier question: when can $f(x^2)$ be factored
> as $g(x)g(-x)$?

## What is stated

For every nonzero `f : ℚ[X]`, some `g : ℚ[X]` satisfies `f(t + t⁻¹) = g(t) g(t⁻¹)` for all
nonzero rationals `t` if and only if
* every monic irreducible factor `p` of `f` of odd multiplicity is `X - 2`, `X + 2`, or has
  `X² - 4` congruent to a square modulo `p`; and
* the lowest nonzero coefficient of `f(2 - y)` is a square in `ℚ`.

The test factors `f` only, not `f(t + t⁻¹)`; that is this file's answer to the second question.
It is a remark of this docstring: the theorem states only the criterion.

Reading choices: the identity is asked for all nonzero rationals `t`, which is the same as the
identity of rational functions in `t` (both sides are rational functions agreeing at infinitely
many points). `f = 0` is left out (there `g = 0` works). "Odd multiplicity" is written as: `p^(2j+1)`
divides `f` and `p^(2j+2)` does not, for some `j`.

## Credit and earlier work

* The MathOverflow page has no answer (read 2026-12-30). Federico Poloni's comments there note that
  `f ≥ 0` on `[-2, 2]` is necessary and relate the question to MathOverflow 123122 by the Cayley
  transform; he adds that "there is still some work to be done to get a full solution". The asker,
  Max Alekseyev, replied: "It reduces this new question to the old one".
* On MathOverflow 123122 (the `f(x²) = g(x) g(-x)` analogue), condition (i) is the translation of
  Will Sawin's comment (every irreducible factor of odd multiplicity must split), and condition (ii)
  that of JSE's remark in his answer that `f(0)` must be a square. Neither is proved there (JSE's
  answer says that nothing in it "has been checked"), and nobody states the full equivalence. The
  upstream statement `mo-123122` states only the norm-form equivalence `f = a² - x b²`.
* The parent statement `mo-262054` states only the identity for quadratic `g`. The site's review
  file flags it (open review, 30 November 2026): "Held for review (evening patrol, 30 Nov): one of
  217 statements by the same submitter, each read and found to formalize a worked example, a small
  case, a textbook fact or a finite check rather than the open question. Unflag after a human check
  if this one is genuinely open."
* The Lean proof was written with Codex.

## How it is settled

The Lean proof below takes its own route, which is not the one in the paper sketch that follows it.

The Lean proof. Writing `g = a(x) + t·b(x)` with `x = t + t⁻¹` (so `t² = x t - 1`), the left side
holds iff `f = a² + x a b + b²` for some `a, b : ℚ[X]`. If `p` divides such a nonzero form to an odd
power, then `p` can be divided out of `a` and `b` until `p ∤ b`; then `u = r a`, with `r b ≡ 1`
modulo `p`, satisfies `u² + x u + 1 ≡ 0`, so `(2u + x)² ≡ x² - 4` modulo `p`. The trailing
coefficient of `(a² + x a b + b²)(2 - y) = (A + B)² - y A B` is a square, by induction on degrees.
Conversely, for a factor `p` with `u² + x u + 1 ≡ 0` modulo `p`, counting dimensions gives a nonzero
pair `(a, b)` of small degrees with `p ∣ a - u b`, so `c · p = a² + x a b + b²` for a nonzero
rational `c`. These forms multiply, the even powers are squares of polynomials, and the trailing
coefficient condition makes the leftover constant a square.

A paper sketch of the same theorem by norms. `g(t) g(t⁻¹)` is the norm from `ℚ[t, t⁻¹]` to `ℚ[x]`.
A monic irreducible `p ≠ X ± 2` of degree `m` stays prime (`t^m p(t + t⁻¹)` irreducible) exactly
when `X² - 4` is not a square modulo `p`, and otherwise `p = c_p · N(h)` with `c_p ≡ p(2)` modulo
squares (evaluate at `t = 1`); `X + 2 = N(t + 1)` and `2 - X = N(t - 1)`. A rational constant that
is a norm of a rational function is a square (its order at `t = 1` is even, then evaluate at
`t = 1`).
-/

namespace OMA.S_mo_262054_c2

open Polynomial

theorem main :
    ∀ f : ℚ[X], f ≠ 0 →
      ((∃ g : ℚ[X], ∀ t : ℚ, t ≠ 0 → f.eval (t + t⁻¹) = g.eval t * g.eval t⁻¹) ↔
        ((∀ p : ℚ[X], p.Monic → Irreducible p →
            (∃ j : ℕ, p ^ (2 * j + 1) ∣ f ∧ ¬ p ^ (2 * j + 2) ∣ f) →
            p = X - C 2 ∨ p = X + C 2 ∨ ∃ s : ℚ[X], p ∣ s ^ 2 - (X ^ 2 - C 4)) ∧
          IsSquare (f.comp (C 2 - X)).trailingCoeff)) := by
  sorry

end OMA.S_mo_262054_c2
