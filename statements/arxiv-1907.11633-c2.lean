-- corrects: arxiv-1907.11633
import Mathlib

/-!
https://arxiv.org/abs/1907.11633
Credit: corrected version by @pankajarm (former edition by @faddat).

The former edition proved a scalar integral identity for the conjugate Poisson
kernel in Lemma 3.4. It left out the necessity of martingale cotype for the
variation bound on centered averages.

Stated here: Theorem 1.1(ii). For a real Banach space X, including a complex
Banach space viewed over the reals, take real exponents 1 < p < infinity and
2 ≤ q < infinity. Average on (x-t,x+t) by Bochner integration divided by 2t.
The variation is the supremum of the q-norms of consecutive differences
over all finite strictly increasing lists of positive radii. The supremum and
integrals of nonnegative powers allow infinity. If for every Lp input on the
real line the integral of the p-th power of variation is bounded by C^p
times the input p-moment with one positive C, then X has martingale cotype q.
One constant K bounds the sum of q-moments of the conditional expectation
increments by K times the input q-moment for every probability space, every
increasing filtration indexed by the naturals and every Lq input. The first
increment is the expectation at time zero, with the preceding value set to zero.

Not stated here: the sufficient condition in Theorem 1.1(i) and the Hilbert
transform results in Theorem 1.2. The question left open concerns necessity
for averages.

Earlier work. Guixiang Hong, Wei Liu and Tao Ma, Vector-valued q-variational
inequalities for averaging operators and Hilbert transform, arXiv:1907.11633
(2019), Theorem 1.1(ii), prove this implication. Their Section 2 uses
transference and the Walsh-Paley criterion of Pisier, Martingales with values
in uniformly convex spaces (1975). The Tau Ceti contributors, TauCeti
(e2c8ac2987a2e87e2003d6742532d36824f7ad20, Apache-2.0), formalized finite
martingale cotype tests in TypeCotype, extension to general filtrations in
TypeCotype/OnCover and change of outer exponent in TypeCotype/ChangeExponent.
The implication here starts from the real-line averaging inequality.

@unbowedgod #140461 and #140463 (2026-11-30) gave the kernel statement and a
proof. @pankajarm #179075 (2026-12-02), @Interne52105110 #186086, @faddat
#186118 and @mjkang-estrella #186285 (2026-12-03), @rongou #198182
(2026-12-05), @kaceymon #205082, @kent234535 #214516, @tomduenas #211616
and @faddat #209417 (2026-12-06) submitted proofs of that identity.
@CydeWeys #234509 (2026-12-09) identified the gap, confirmed by @vmancier
and @eltociear (2026-12-25). The maintainer review of 2026-12-13 identified
the averaging question. @kaceymon #289030 (2026-12-13) discussed checking
the parent submissions.

The mathematical result is already published. Only this Lean statement and
its Lean proof are claimed here.
-/

namespace OMA.S_arxiv_1907_11633_c2

open MeasureTheory Set

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

noncomputable def average (f : ℝ → X) (t x : ℝ) : X :=
  (2 * t)⁻¹ • ∫ y in Ioo (x - t) (x + t), f y

noncomputable def variation (q : ℝ) (f : ℝ → X) (x : ℝ) : ENNReal :=
  ⨆ (n : ℕ) (t : ℕ → ℝ) (_ : 0 < t 0) (_ : ∀ j < n, t j < t (j + 1)),
    ENNReal.ofReal ((∑ j ∈ Finset.range n,
      ‖average f (t (j + 1)) x - average f (t j) x‖ ^ q) ^ (1 / q))

noncomputable def moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (q : ℝ) (f : Ω → X) : ENNReal :=
  ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ q) ∂μ

noncomputable def jump {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω)
    (F : Filtration ℕ m) (f : Ω → X) : ℕ → Ω → X
  | 0 => μ[f | F 0]
  | n + 1 => μ[f | F (n + 1)] - μ[f | F n]

def Cotype (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (q : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧
    ∀ {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (F : Filtration ℕ m) (f : Ω → X), MemLp f (ENNReal.ofReal q) μ →
      (∑' n, moment μ q (jump μ F f n)) ≤ ENNReal.ofReal K * moment μ q f

def Bound (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (p q : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → X, MemLp f (ENNReal.ofReal p) volume →
    (∫⁻ x, variation q f x ^ p) ≤ ENNReal.ofReal (C ^ p) * moment volume p f

theorem main : ∀ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (p q : ℝ), 1 < p → 2 ≤ q → Bound X p q → Cotype X q := by
  sorry

end OMA.S_arxiv_1907_11633_c2
