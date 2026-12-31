import OMAReductions.R_oeis_a365938_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at k = 5296.
-/

namespace OMA.R_oeis_a365938_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a365938

def H1 : Prop :=
  ∀ k : ℕ, 2648 < k → k ≤ 5296 → G k 1 = 1

def H2 : Prop :=
  ∀ k : ℕ, 5296 < k → G k 1 = 1

theorem main : H1 → H2 → OMA.R_oeis_a365938_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 5296
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a365938_R1_H2_R1_H2_R1_H2_R1_H2_R1
