-- corrects: mo-334112
import Mathlib

/-!
# Lower bound for the truncated mean of a sum of independent Bernoullis (corrected edition)

Source: Melika, https://mathoverflow.net/questions/334112 (2019), with the comment by `fedja`
(score 2) on independence and the lower bound `1 - α ^ (k / (k + 1))`.
Credit: @yhay81

Correction of `mo-334112` (originally submitted by @hehz2020): the original statement dropped
independence (quantifying over arbitrary finitely supported distributions on `ℕ`) and allowed
`α = 1`, and was refuted by the dependent law `X ∈ {0, N}` with probability `1/2` each at
`k = 1, α = 1`. In the thread, `fedja`'s comment explicitly notes that independence is needed
("Assuming independence (otherwise there is nothing to say)") and states the positive lower bound
`1 - α ^ (k / (k + 1))` (which is positive for `0 < α < 1`).

This corrected edition states the exact independent-Bernoulli problem: for any positive cap
`k : ℕ`, any `0 < α < 1`, and any finite family of independent Bernoulli random variables with
parameters `p : List ℝ` in `[0, 1]` whose sum `X` has positive mean and satisfies
`Pr[X > k] < α`, we have `(1 - α ^ (k / (k + 1))) * E[X] ≤ E[min(X, k)]`.

Conventions:
* `bernoulliPMF ps m` is the exact probability `Pr[∑_{i} X_i = m]` for independent
  `X_i ~ Bernoulli(p_i)` given by the list of parameters `ps : List ℝ`, defined by discrete
  convolution (`support ⊆ {0, …, ps.length}`).
* `expect ps f = ∑ m ∈ Finset.range (ps.length + 1), bernoulliPMF ps m * f m` is `E[f(X)]`.
* `Pr[X > k] = expect ps (fun m => if k < m then 1 else 0)`.
* The bound uses `c = 1 - α ^ ((k : ℝ) / ((k : ℝ) + 1))`, strictly positive for `0 < α < 1`
  and `0 < k`, matching `fedja`'s comment.
-/

namespace OMA.S_mo_334112_c2

/-- Probability mass function of a sum of independent Bernoulli random variables with parameters `ps`. -/
def bernoulliPMF : List ℝ → ℕ → ℝ
  | [], 0 => 1
  | [], _ + 1 => 0
  | p :: ps, 0 => (1 - p) * bernoulliPMF ps 0
  | p :: ps, m + 1 => (1 - p) * bernoulliPMF ps (m + 1) + p * bernoulliPMF ps m

/-- Expectation of `f(X)` for `X` distributed as `bernoulliPMF ps`. -/
def expect (ps : List ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ m ∈ Finset.range (ps.length + 1), bernoulliPMF ps m * f m

theorem main :
    ∀ k : ℕ, 0 < k → ∀ α : ℝ, 0 < α → α < 1 →
      ∃ c : ℝ, 0 < c ∧ ∀ (ps : List ℝ), (∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) →
        0 < expect ps (fun m => (m : ℝ)) →
        expect ps (fun m => if k < m then 1 else 0) < α →
        c * expect ps (fun m => (m : ℝ)) ≤ expect ps (fun m => ((min m k : ℕ) : ℝ)) := by
  sorry

end OMA.S_mo_334112_c2
