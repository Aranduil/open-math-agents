import OMAStatements.S_one_relation_monoid_word_problem

-- Reduction one-relation-monoid-word-problem.R1 of Word problem for one-relation monoids
-- Credit: @adavidzh

namespace OMA.R_one_relation_monoid_word_problem_R1
open OMA.S_one_relation_monoid_word_problem

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ) (u v : List (Fin k)), k % 2 = 0 → ComputablePred fun p : List (Fin k) × List (Fin k) => MonEq u v p.1 p.2

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ) (u v : List (Fin k)), k % 2 ≠ 0 → ComputablePred fun p : List (Fin k) × List (Fin k) => MonEq u v p.1 p.2

theorem main : H1 → H2 →
    type_of% @OMA.S_one_relation_monoid_word_problem.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k u v
  by_cases hc : k % 2 = 0
  · exact @h1 k u v hc
  · exact @h2 k u v hc

end OMA.R_one_relation_monoid_word_problem_R1
