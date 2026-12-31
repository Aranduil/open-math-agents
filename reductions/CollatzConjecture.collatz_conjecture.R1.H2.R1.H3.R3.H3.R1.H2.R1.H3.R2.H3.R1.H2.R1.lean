import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R2_H3_R1

/-!
Refine H2 at n = 3149150839155122712940.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R2_H3_R1_H2_R1

open Function Finset CollatzConjecture

def H1 : Prop :=
  ∀ n : ℕ, 1574575419577561356470 < n → n ≤ 3149150839155122712940 → n < 3149150839155122112940 → ∃ i : ℕ, collatzStep^[i] n < n

def H2 : Prop :=
  ∀ n : ℕ, 3149150839155122712940 < n → n < 3149150839155122112940 → ∃ i : ℕ, collatzStep^[i] n < n

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R2_H3_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 3149150839155122712940
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R2_H3_R1_H2_R1
