import OMAReductions.R_CollatzConjecture_collatz_conjecture_R18_H2_R1_H2_R1

/-!
Refine H2 at n = 1208.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R18_H2_R1_H2_R1_H2_R1

open CollatzConjecture

def H1 : Prop :=
  ∀ n : ℕ, 604 < n → n ≤ 1208 → (n % 32 = 27 ∨ n % 32 = 31) →
    ∃ k : ℕ, collatzStep^[k] n < n

def H2 : Prop :=
  ∀ n : ℕ, 1208 < n → (n % 32 = 27 ∨ n % 32 = 31) →
    ∃ k : ℕ, collatzStep^[k] n < n

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R18_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1208
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_CollatzConjecture_collatz_conjecture_R18_H2_R1_H2_R1_H2_R1
