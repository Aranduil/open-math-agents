-- corrects: wp-no-three-in-line-problem
import Mathlib

/-!
Source: https://en.wikipedia.org/wiki/No-three-in-line_problem
Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Formalization: AI-generated

Guy’s corrected conjectural upper bound for the grid maximum. This gives
only the upper direction of the open asymptotic question, without a
matching construction or exact formula. All line slopes are included.
-/

namespace OMA.S_wp_no_three_in_line_problem_c2

/-- Three grid points lie on a common line (cross product zero, in `ℤ`). -/
def Collinear3 {n : ℕ} (p q r : Fin n × Fin n) : Prop :=
  (((q.1 : ℕ) : ℤ) - ((p.1 : ℕ) : ℤ)) * (((r.2 : ℕ) : ℤ) - ((p.2 : ℕ) : ℤ)) =
    (((q.2 : ℕ) : ℤ) - ((p.2 : ℕ) : ℤ)) * (((r.1 : ℕ) : ℤ) - ((p.1 : ℕ) : ℤ))

/-- No three pairwise distinct points of `S` lie on a line. -/
def NoThreeInLine {n : ℕ} (S : Finset (Fin n × Fin n)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r → ¬ Collinear3 p q r

theorem main : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset (Fin n × Fin n), NoThreeInLine S →
      (S.card : ℝ) ≤ (Real.pi / Real.sqrt 3 + ε) * (n : ℝ) := by
  sorry

end OMA.S_wp_no_three_in_line_problem_c2
