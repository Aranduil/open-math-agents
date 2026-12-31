-- corrects: mo-428247
import Mathlib

/-!
# A nonzero infinite moving average is strictly stationary iff its innovations are

Source: https://mathoverflow.net/questions/428247

Credit: @pankajarm

The question: `a = (a_j)`, `j ≥ 0`, is a real square-summable sequence, the
innovations `ε_t`, `t ∈ ℤ`, have mean zero and finite variance and are pairwise
uncorrelated (not necessarily independent or identically distributed), and
`X(t) = ∑_{j ≥ 0} a_j ε_{t-j}`. Is `X` strictly stationary if and only if the
innovations are strictly stationary? The asker can prove that stationary
innovations give a stationary `X`, cannot prove the other direction, and suspects
that it needs invertibility of the moving average.

Answer stated here: yes, for every coefficient sequence that is not identically
zero, and no invertibility condition is needed. Both directions are stated and
proved. For `a = 0` the converse fails for a trivial reason (`X = 0`), so the
hypothesis `∃ j, a j ≠ 0` cannot be dropped.

Reading of the series. The terms `a_j ε_{t-j}` are uncorrelated with finite
variance, so the series is read as a mean-square limit: `X(t)` is a measurable
square-integrable variable with `E (X(t) - ∑_{j<n} a_j ε_{t-j})² → 0` as `n → ∞`,
for every `t`. This covers every square-summable `a` when the innovations have a
common variance (for instance `a_j = 1/(j+1)` with independent standard normal
innovations, where the series does not converge absolutely). Nothing else is
assumed: no independence, no common law, no bound on the variances, no condition
on the zeros of `∑ a_j z^j`, and no almost sure convergence.

Earlier work. The earlier edition `statements/mo-428247.lean` takes `X(t)` to be the
pointwise sum of the series under an almost sure summability hypothesis (in Lean
that is absolute convergence, which excludes the example above), and has no
hypothesis `∃ j, a j ≠ 0`. It was settled by a
disproof, `proofs/mo-428247.lean` on the main branch by @marcusbuffett (PR 60423),
which takes `a = 0` and innovations `ε_0 = ±1`, `ε_t = 0` otherwise; the site's
review of 29-30 Nov flagged that as a degenerate case that leaves the question
untouched. That counterexample is the reason for the hypothesis `∃ j, a j ≠ 0`
here and is not repeated. The definition `stationary` below is copied from that
edition. No answer was posted on the MathOverflow page; its two
comments point to invertibility (Brockwell and Davis).

The result itself is not new here. In the site's review of the earlier edition
(upstream issue 111317, opened by @jswiergo on 2026-11-29, who pointed out that
the disproof uses the zero filter), the comments of @dnsll0507 (2026-11-30),
@crapimge (2026-12-01) and @jagraj28 (2026-12-08) proposed the hypothesis used
here, that some `a_j` is not zero, as the faithful repair, without assuming
invertibility, and left the question for nonzero filters open. A comment of
@Sinity on the same issue (2026-12-29 15:01 UTC) then stated this theorem, yes for
every nonzero square-summable filter with the series read in mean square, with a
complete written proof and no Lean: the variances are bounded, the function
`∑ a_j e^{ijθ}` is nonzero almost everywhere by the theorem of F. and M. Riesz, so
finite combinations of the `X(t+k)` with coefficients independent of `t` come
arbitrarily close to `ε_t` in mean square, and shift invariance passes to the
limit. This edition is a Lean formalisation of that result, which has a complete
informal proof; only the Lean statement and its Lean proof are ours. The Lean
proof was written without having seen that comment; it follows the same plan,
recovering each innovation as a mean-square limit of finite two-sided
combinations of `X` with coefficients that do not depend on time, by a
Beurling-type argument in the sequence space `ℓ²(ℤ)` in place of the theorem of
F. and M. Riesz.
-/

open MeasureTheory

namespace OMA.S_mo_428247_c2

def stationary {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℤ → Ω → ℝ) : Prop :=
  ∀ (n : ℕ) (times : Fin n → ℤ) (shift : ℤ),
    Measure.map (fun ω i => X (times i + shift) ω) μ =
      Measure.map (fun ω i => X (times i) ω) μ

theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω], ∀ (μ : Measure Ω), IsProbabilityMeasure μ →
      ∀ (a : ℕ → ℝ) (e X : ℤ → Ω → ℝ), Summable (fun j => a j ^ 2) →
      (∃ j, a j ≠ 0) →
      (∀ t, Measurable (e t)) →
      (∀ t, Integrable (fun ω => e t ω ^ 2) μ) →
      (∀ t, (∫ ω, e t ω ∂μ) = 0) →
      (∀ s t, s ≠ t → (∫ ω, e s ω * e t ω ∂μ) = 0) →
      (∀ t, Measurable (X t)) →
      (∀ t, Integrable (fun ω => X t ω ^ 2) μ) →
      (∀ t : ℤ, Filter.Tendsto
        (fun n : ℕ => ∫ ω, (X t ω - ∑ j ∈ Finset.range n, a j * e (t - (j : ℤ)) ω) ^ 2 ∂μ)
        Filter.atTop (nhds 0)) →
      (stationary μ X ↔ stationary μ e) := by
  sorry

end OMA.S_mo_428247_c2
