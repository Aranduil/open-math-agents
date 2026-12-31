-- corrects: mo-392409
import Mathlib

/-!
# Existence and explicit construction of the Robbins-Monro draws

Source: https://mathoverflow.net/questions/392409
Credit: corrected version by @pankajarm (current upstream statement by @AndrewG179, disproved by
@bigdegenenergy; an earlier edition by @bufoproover).

The question. Let `M : ℝ → ℝ` and `α` be such that `M(x) = α` has exactly one root. For
each real `x` let `H(· | x)` be a distribution function, the law of a random variable `Y(x)`
with mean `M(x)`. Let `aₙ` be real with `∑ aₙ² < ∞`, let `X₁` be a constant, and put
`Xₙ₊₁ - Xₙ = aₙ (α - Yₙ)`, where `Yₙ` is a random variable with
`P(Yₙ ≤ y | Xₙ) = H(y | Xₙ)`. Why does such a sequence exist on some probability space, and
how can it be constructed explicitly? We read the answer sought as an existence proof with an
explicit construction, stating any measurability assumption needed on `x ↦ H(· | x)`. The question
also remarks that, given a σ-algebra `F` and a random variable `Z`, a random variable `Y` with
`E[Y | F] = Z` need not exist on a given space.

What is stated. The law `H(· | x)` is given as a Borel probability measure `law x` on `ℝ`,
whose distribution function is `cdf (law x)`. The measurability assumption is that
`x ↦ H(y | x)` is Borel measurable for every real `y`. Under it, the theorem gives the following
explicit construction. The probability space is the countable product of uniform measures on
`[0, 1]`, with points `u = (u₀, u₁, ...)`. The iterates start at `X₀ = x₁` (Lean index `0`
is the source's index `1`) and the draws are `Yₙ = q(law Xₙ, uₙ)`, where `q(μ, v)` is the
lower quantile `inf {y | v ≤ cdf μ y}` for `0 < v < 1` (set to `0` at the null levels `0`
and `1`); then `Xₙ₊₁ = Xₙ + aₙ (α - Yₙ)`. All `Xₙ` and `Yₙ` are measurable, and almost surely
under the law of `Xₙ` the regular conditional law of `Yₙ` given `Xₙ` is `law Xₙ` (as
measures, so `P(Yₙ ≤ y | Xₙ) = H(y | Xₙ)` for every `y`). The same holds for the conditional
law of `Yₙ` given the whole past `(X₀, ..., Xₙ, Y₀, ..., Yₙ₋₁)`, which is the form the
recursion of Robbins and Monro uses. The second conjunct is the remark: there are a
probability space, a sub-σ-algebra `F` and an `F`-measurable `Z` (here `Z(x) = 1/x` on
`(0, 1]` with the uniform law, `F` the Borel sets) such that no integrable `Y` has
`E[Y | F] = Z` almost surely. This uses the ordinary conditional expectation of integrable
variables; the example depends on `Y` being integrable (with conditional expectations of
nonnegative variables taking values in `[0, ∞]`, `Y = Z = 1/x` would work).

Reading choices. The hypotheses on `M`, `α` and `aₙ` are kept as in the question; the
construction does not use them. Some measurability in `x` is needed: the disproof by
@bufoproover (pull request 198448, opened 5 December and merged 13 December 2026, whose files
are not in the upstream repository now) gives a family `law` that is not measurable in `x` for
which no such process exists on that product space.

What changed. The current upstream statement (by @AndrewG179, pull request 165432, merged
8 December 2026) forces the whole process onto the finite uniform space carrying a given
sample, which made the two-point disproof by @bigdegenenergy (pull request 229458) possible;
the edition by @bufoproover assumed no measurability in `x`, which made it false for a
non-measurable family. This edition adds the measurability assumption that the question asks
to state and asks for the construction.

Earlier work. The construction by quantiles of independent uniforms is the classical
randomization lemma (Kallenberg, Foundations of Modern Probability, Lemma 4.22). Mathlib has
its kernel form, `ProbabilityTheory.Kernel.exists_measurable_map_eq_unitInterval` in
Probability/Kernel/Representation.lean (Gaëtan Serré, Rémy Degenne), with a map that is not
the quantile, and the Ionescu-Tulcea construction with `condDistrib_trajMeasure` in
Probability/Kernel/IonescuTulcea/Traj.lean, which gives existence of such a process from a
kernel. On the review issue for this problem (236042, reported by @CydeWeys), @jswiergo
suggested on 11 December 2026 the product space with fresh uniforms and
`Yₙ = H⁻¹(Uₙ | Xₙ)`, and @jagraj28 on 13 December 2026 a product space or Ionescu-Tulcea;
both are one-sentence ideas without a proof. The edition by @bufoproover describes the same
quantile construction in its docstring. TauCetiProject/TauCeti (commit 454fb9bf9e66) has the
ingredients in Lean, not this statement: Probability/Quantile.lean,
Probability/Kernel/Randomization.lean, Probability/MarkovChain/Simulation.lean and
Probability/MarkovChain/Filtered/Randomized.lean, with `Measure.quantile`,
`measurable_quantile_cdf_family`, `measurePreserving_quantile_unitInterval`,
`IndepFun.map_prodMk_eq_compProd_of_map`, `randomizedChain`, `hasLaw_randomizedChain` and
`isMarkovChain_randomizedChain` (quantiles, inverse transform sampling, kernel randomization
and noise-driven chains). Its general noise-driven chain theorem, applied to the state
`(n, Xₙ, Yₙ₋₁)` with the update `(n, x, y), u ↦ (n + 1, x + aₙ (α - q(x, u)), q(x, u))`,
gives much of the first conjunct. google-deepmind/formal-papers (commit 73c76b4ba558) has the
time-dependent form in Lean: PaperLib/Probability/MarkovChain/InhomogeneousChain.lean with
`inhomogRandomizedChain`, `hasLaw_inhomogRandomizedChain` and `hasLaw_inhomogMarkovLaw_iff`, and
PaperLib/Probability/Distributions/UniformSimulation.lean with `quantileUnitInterval` and
`map_quantileUnitInterval`. Applied to the state `(Xₙ, Yₙ₋₁)` with the update
`(x, y), u ↦ (x + aₙ (α - q(x, u)), q(x, u))`, they also give much of the first conjunct.
The proof here was written separately and does not use either
library. This edition claims the statement above (explicit quantile draws, the conditional law
given `Xₙ` and given the whole past) and its own proof.
-/

namespace OMA.S_mo_392409_c2

open MeasureTheory ProbabilityTheory

/-- The lower quantile of a law on the reals at a level `v` with `0 < v < 1`, and `0` at the
two null levels. -/
noncomputable def lowerQuantile (μ : Measure ℝ) (v : unitInterval) : ℝ :=
  if 0 < (v : ℝ) ∧ (v : ℝ) < 1 then sInf {y : ℝ | (v : ℝ) ≤ cdf μ y} else 0

/-- The product of countably many uniform measures on `[0, 1]`. -/
noncomputable abbrev levels : Measure (ℕ → unitInterval) :=
  Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)

theorem main :
    (∀ (M : ℝ → ℝ) (α : ℝ) (law : ℝ → ProbabilityMeasure ℝ),
      (∃! x : ℝ, M x = α) →
      (∀ x : ℝ, Integrable (fun y : ℝ => y) (law x : Measure ℝ) ∧
        M x = ∫ y : ℝ, y ∂(law x : Measure ℝ)) →
      (∀ y : ℝ, Measurable fun x : ℝ => cdf (law x : Measure ℝ) y) →
      ∀ a : ℕ → ℝ, Summable (fun n => (a n) ^ 2) →
      ∀ x₁ : ℝ,
        ∃ X Y : ℕ → (ℕ → unitInterval) → ℝ,
          (∀ n, Measurable (X n)) ∧
          (∀ n, Measurable (Y n)) ∧
          (∀ u, X 0 u = x₁) ∧
          (∀ n u, X (n + 1) u - X n u = a n * (α - Y n u)) ∧
          (∀ n u, Y n u = lowerQuantile (law (X n u) : Measure ℝ) (u n)) ∧
          (∀ n, ∀ᵐ x ∂(levels.map (X n)),
            condDistrib (Y n) (X n) levels x = (law x : Measure ℝ)) ∧
          (∀ n, ∀ᵐ h ∂(levels.map fun u => ((fun i : Fin (n + 1) => X i u),
              (fun i : Fin n => Y i u))),
            condDistrib (Y n) (fun u => ((fun i : Fin (n + 1) => X i u),
              (fun i : Fin n => Y i u))) levels h = (law (h.1 (Fin.last n)) : Measure ℝ))) ∧
    (∃ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∃ (P : Measure Ω) (F : MeasurableSpace Ω) (Z : Ω → ℝ),
        IsProbabilityMeasure P ∧ F ≤ m ∧ Measurable[F] Z ∧
          ¬ (∃ Y : Ω → ℝ, Integrable Y P ∧ (condExp F P Y =ᵐ[P] Z))) := by
  sorry

end OMA.S_mo_392409_c2
