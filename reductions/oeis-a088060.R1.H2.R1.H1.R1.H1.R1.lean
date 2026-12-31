import OMAReductions.R_oeis_a088060_R1_H2_R1_H1_R1

/-!
Bisect H1 at c = 75.
-/

namespace OMA.R_oeis_a088060_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ c : ℕ, c ≤ 75 → Set.Finite {m : ℕ | 1 ≤ m ∧ ∃ d : ℕ, 0 < d ∧ m ≤ c*(d+5) ∧
    IsSquare (Nat.fib m + Nat.fib (m+d))}

def H2 : Prop :=
  ∀ c : ℕ, 75 < c → c ≤ 150 → Set.Finite {m : ℕ | 1 ≤ m ∧ ∃ d : ℕ, 0 < d ∧ m ≤ c*(d+5) ∧
    IsSquare (Nat.fib m + Nat.fib (m+d))}

theorem main : H1 → H2 → OMA.R_oeis_a088060_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 c hhi
  by_cases h : c ≤ 75
  · exact h1 c h
  · exact h2 c (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a088060_R1_H2_R1_H1_R1_H1_R1
