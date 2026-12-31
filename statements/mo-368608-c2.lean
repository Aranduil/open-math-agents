-- corrects: mo-368608
import Mathlib

/-!
# Balls in uniquely ergodic minimal systems with null frontiers

Source: https://mathoverflow.net/questions/368608
Credit: @joaonevess

Question (MathOverflow 368608): if `(X, T)` is a minimal system that is uniquely ergodic with
invariant Borel probability measure `μ`, does there exist a point `p ∈ X` and a compatible metric
`d` on `X` (generating the same topology) such that `μ (∂ B_d(p, r)) = 0` for all `r > 0`?

What changed from `mo-368608`:
- In the parent statement, `∃ (p : X) (d : MetricSpace X), NullBallFrontiers μ d p` brought `d`
  into local typeclass scope, so `inferInstance` and `frontier` inside `NullBallFrontiers`
  resolved to `d`'s own topology instead of the original topology of `m`.
- Here `NullBallFrontiers` takes the original topology `t : TopologicalSpace X` explicitly, and
  `main` passes `m.toUniformSpace.toTopologicalSpace` (bound outside `∃ d`) so both the topology
  equality and `frontier` refer to the original topology.

Conventions:
- A minimal system is modeled as a nonempty compact metric space `(X, m)` with a continuous map
  `T : X → X` whose forward orbit `{T^[n] x | n : ℕ}` is dense for every `x ∈ X`.
- Unique ergodicity is modeled by `IsProbabilityMeasure μ`, `MeasurePreserving T μ μ`, and
  uniqueness among all `T`-invariant Borel probability measures.
- The boundary `∂ B_d(p, r)` is `@frontier X m.toUniformSpace.toTopologicalSpace` of the open ball
  `@Metric.ball X d.toPseudoMetricSpace p r`.

Not covered:
- None beyond standard formalization choices above.
-/

namespace OMA.S_mo_368608_c2

open MeasureTheory Set Function Topology

def NullBallFrontiers {X : Type*} (t : TopologicalSpace X) [MeasurableSpace X]
    (μ : Measure X) (d : MetricSpace X) (p : X) : Prop :=
  d.toUniformSpace.toTopologicalSpace = t ∧
    ∀ r : ℝ, 0 < r → μ (@frontier X t (@Metric.ball X d.toPseudoMetricSpace p r)) = 0

theorem main :
    ∀ (X : Type*) [m : MetricSpace X] [CompactSpace X] [Nonempty X]
      [MeasurableSpace X] [BorelSpace X] (T : X → X),
      Continuous T → (∀ x, DenseRange fun n : ℕ => T^[n] x) →
      ∀ μ : Measure X, IsProbabilityMeasure μ → MeasurePreserving T μ μ →
        (∀ ν : Measure X, IsProbabilityMeasure ν → MeasurePreserving T ν ν → ν = μ) →
        ∃ (p : X) (d : MetricSpace X),
          NullBallFrontiers m.toUniformSpace.toTopologicalSpace μ d p := by
  sorry

end OMA.S_mo_368608_c2
