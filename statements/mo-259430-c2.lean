-- corrects: mo-259430
import Mathlib

/-!
# A set of Lebesgue density one half at every point of a compact metric probability space

Source: https://mathoverflow.net/questions/259430
Credit: @pankajarm

The question (Aryeh Kontorovich, 12 January 2017): "is there an example of a set of positive measure whose
Lebesgue density is bounded away from 0 and 1 everywhere? Edit: to be more specific, I am looking for a metric
probability space and a measurable set with positive measure such that its Lebesgue density is bounded away
from 0 and 1 almost everywhere." The title asks for density 1/2 as the special case.

Answer. Yes, with density exactly 1/2 at every point. There are a compact metric space X, a Borel probability
measure μ on X and a Borel set A with μ(A) > 0 such that for every point x of X all balls about x have
positive measure and μ(A ∩ B(x,r)) / μ(B(x,r)) → 1/2 as r → 0. This holds for closed balls and for open balls.
So the limit in the site's definition of the density exists at every point, and any constant 0 < δ ≤ 1/2 works.

Earlier edition. The merged statement mo-259430 is Lebesgue's density theorem on the real line. It does not
speak of metric probability spaces or of a density away from 0 and 1. CydeWeys pointed this out in review
issue 195500 (5 December 2026). Before that, max-otc's pull request 138128 (30 November 2026, closed) gave a
corrected statement without a proof: a metric probability space and a measurable set of positive measure whose
density ratio stays in [ε, 1 - ε] for all small r at almost every point. The theorem below implies it.

Earlier work. The positive answer follows from published results and is not claimed as new. Roy O. Davies
(Measures not approximable or not specifiable by means of balls, Mathematika 18, 1971, 157-160) built a compact
metric space with two different probability measures that agree on all closed balls. R. B. Darst (Two singular
measures can agree on balls, Mathematika 20, 1973, 224-225) showed that two such measures can be mutually
singular. If A carries one of them and has measure zero for the other, then A has density 1/2 at every point
for their mean. The space used in the proof file is of Davies's kind: a product of finite graphs, in which the
distance of two points depends on the first coordinate where they differ and on whether the two entries are
adjacent there. The answer by Ethan E. on the question page (6 August 2025) modifies a construction of Preiss
to give a set C whose density is a prescribed β at the points of C. The complement of C there is a countable
set of atoms, at which the density of C is 0, so that answer does not cover almost every point of the space.
What is claimed here is only the Lean proof.
-/

namespace OMA.S_mo_259430_c2

open MeasureTheory Filter Topology

theorem main :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : MeasurableSpace X) (_ : BorelSpace X)
      (μ : Measure X) (_ : IsProbabilityMeasure μ) (A : Set X),
      MeasurableSet A ∧ 0 < μ A ∧
      ∀ x : X,
        (∀ r > 0, 0 < μ (Metric.ball x r)) ∧
        Tendsto (fun r => μ.real (A ∩ Metric.closedBall x r) / μ.real (Metric.closedBall x r))
          (𝓝[>] 0) (𝓝 (1 / 2)) ∧
        Tendsto (fun r => μ.real (A ∩ Metric.ball x r) / μ.real (Metric.ball x r))
          (𝓝[>] 0) (𝓝 (1 / 2)) := by
  sorry

end OMA.S_mo_259430_c2
