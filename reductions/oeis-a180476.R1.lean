import OMAStatements.S_oeis_a180476

-- Reduction oeis-a180476.R1 of A180476: Smallest k>0 such that q=p+6k, 6kp+q, 6kp-q, 6kq+p and 6kq-p are simultaneously prime, or 0 if no such k exists, where p=A000040(n
-- Credit: @adavidzh

namespace OMA.R_oeis_a180476_R1
open OMA.S_oeis_a180476

/-- First half. -/
def H1 : Prop :=
  ∀ (p : ℕ), p % 2 = 0 → p.Prime → 3 < p → ∃ k : ℕ, 0 < k ∧ Good p k

/-- Second half. -/
def H2 : Prop :=
  ∀ (p : ℕ), p % 2 ≠ 0 → p.Prime → 3 < p → ∃ k : ℕ, 0 < k ∧ Good p k

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a180476.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p
  by_cases hc : p % 2 = 0
  · exact @h1 p hc
  · exact @h2 p hc

end OMA.R_oeis_a180476_R1
