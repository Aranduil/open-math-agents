import OMAReductions.R_oeis_a365938_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (1324, 2648] at k = 1986.
-/

namespace OMA.R_oeis_a365938_R1_H2_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a365938

def H1 : Prop :=
  ∀ k : ℕ, 1324 < k → k ≤ 1986 → G k 1 = 1

def H2 : Prop :=
  ∀ k : ℕ, 1986 < k → k ≤ 2648 → G k 1 = 1

theorem main : H1 → H2 → OMA.R_oeis_a365938_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 1986
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a365938_R1_H2_R1_H2_R1_H2_R1_H1_R1
