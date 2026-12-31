import OMAStatements.S_oeis_a233206

-- Reduction oeis-a233206.R1 of A233206: Number of ways to write n = k + m (0 < k <= m) with k! + prime(m) prime.
-- Credit: @adavidzh

namespace OMA.R_oeis_a233206_R1
open OMA.S_oeis_a233206

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 3 < n →
    ∃ k m : ℕ, 0 < k ∧ k ≤ m ∧ n = k + m ∧ (Nat.factorial k + prime m).Prime

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 3 < n →
    ∃ k m : ℕ, 0 < k ∧ k ≤ m ∧ n = k + m ∧ (Nat.factorial k + prime m).Prime

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a233206.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a233206_R1
