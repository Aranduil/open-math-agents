import OMAStatements.S_arxiv_2605_20131
import Mathlib

/-!
# Small-Rank vs General-Rank Split for Kazhdan-Lusztig Unimodality (arxiv-2605.20131)

Separates the positive-unimodal Kazhdan-Lusztig monomial evaluation conjecture into
small symmetric groups (`n ≤ 3`), the intermediate rank `n = 4`, and general ranks `5 ≤ n`.
-/

namespace OMA.R_arxiv_2605_20131_R2

open OMA.S_arxiv_2605_20131

/-- Small symmetric groups `n ≤ 3`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 3 → ∃ (R K : PolynomialFamily n) (reduced : Perm n → AdjacentWord n),
    RPolynomials R ∧ KLPolynomials R K ∧ (∀ w, ReducedExpression w (reduced w)) ∧
      ∀ shape : Nat.Partition n, ∃ weights : Nat.Partition n →₀ ℤ,
        MonomialWeights shape weights ∧
          ∀ w : Perm n, PositiveUnimodalSupport (monomialEvaluation K reduced weights w)

/-- Intermediate rank `n = 4`. -/
def H2 : Prop :=
  ∃ (R K : PolynomialFamily 4) (reduced : Perm 4 → AdjacentWord 4),
    RPolynomials R ∧ KLPolynomials R K ∧ (∀ w, ReducedExpression w (reduced w)) ∧
      ∀ shape : Nat.Partition 4, ∃ weights : Nat.Partition 4 →₀ ℤ,
        MonomialWeights shape weights ∧
          ∀ w : Perm 4, PositiveUnimodalSupport (monomialEvaluation K reduced weights w)

/-- General symmetric groups `5 ≤ n`. -/
def H3 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∃ (R K : PolynomialFamily n) (reduced : Perm n → AdjacentWord n),
    RPolynomials R ∧ KLPolynomials R K ∧ (∀ w, ReducedExpression w (reduced w)) ∧
      ∀ shape : Nat.Partition n, ∃ weights : Nat.Partition n →₀ ℤ,
        MonomialWeights shape weights ∧
          ∀ w : Perm n, PositiveUnimodalSupport (monomialEvaluation K reduced weights w)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2605_20131.main := by
  intro h1 h2 h3 n
  by_cases hn3 : n ≤ 3
  · exact h1 n hn3
  · by_cases hn4 : n = 4
    · subst hn4
      exact h2
    · exact h3 n (by omega)

end OMA.R_arxiv_2605_20131_R2
