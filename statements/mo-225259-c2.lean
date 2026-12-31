-- corrects: mo-225259
import Mathlib

/-!
# Fractional contact order of smooth curves gives the integer jet

Source: https://mathoverflow.net/questions/225259 (Ali Taghavi)

The question: call two curves through a point equivalent when `‖α(t) - β(t)‖ = o(|t|^k)` in a local
smooth chart; for integer `k` this is the `k`-jet relation, and the question asks what one gets
for non-integer `k`. A smooth curve is written in local coordinates at its base point, with the
curve parameter zero at that point. For an order `r` in `[m, m+1)` the little-o relation holds
exactly when all derivatives through order `m` agree in the chart, so the fractional-order classes
are the `m`-jet classes.

What was corrected (review issue #390934, supplementing report #345906): in current Mathlib the
hypothesis `ContDiff ℝ ⊤` means analytic (order `ω`), so the previous `main` covered only
analytic curves, while the question is about smooth curves. This edition keeps the previous
`main` unchanged as its first conjunct and adds, as the second conjunct, the same claim for
infinitely differentiable curves, `ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)` (written `∞` in Mathlib).
The mathematics is Taylor's theorem with little-o remainder.
-/

open Filter Asymptotics
open scoped Topology

namespace OMA.S_mo_225259_c2

theorem main : (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : ℝ → E) (m : ℕ) (r : ℝ),
    ContDiff ℝ ⊤ f → ContDiff ℝ ⊤ g → (m : ℝ) ≤ r → r < (m : ℝ) + 1 →
    (((fun t => f t - g t) =o[𝓝 0] (fun t : ℝ => |t| ^ r)) ↔
      ∀ j ≤ m, iteratedDeriv j f 0 = iteratedDeriv j g 0)) ∧
    (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : ℝ → E) (m : ℕ) (r : ℝ),
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g →
    (m : ℝ) ≤ r → r < (m : ℝ) + 1 →
    (((fun t => f t - g t) =o[𝓝 0] (fun t : ℝ => |t| ^ r)) ↔
      ∀ j ≤ m, iteratedDeriv j f 0 = iteratedDeriv j g 0)) := by
  sorry

end OMA.S_mo_225259_c2
