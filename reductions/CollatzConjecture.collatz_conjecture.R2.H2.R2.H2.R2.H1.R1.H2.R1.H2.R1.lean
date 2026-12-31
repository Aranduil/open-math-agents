import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R2_H1_R1_H2_R1

/-!
Refine H2 at n = 8000.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R2_H1_R1_H2_R1_H2_R1

open CollatzConjecture

def H1 : Prop :=
  ∀ n : ℕ, 4000 < n → n ≤ 8000 → n % 256 = 27 → n % 3 ≠ 2 →
    ∃ k : ℕ, 0 < k ∧
      ((Finset.range (1955 * k)).filter (fun i => collatzStep^[i] n % 2 = 1)).card ≤ 755 * k

def H2 : Prop :=
  ∀ n : ℕ, 8000 < n → n % 256 = 27 → n % 3 ≠ 2 →
    ∃ k : ℕ, 0 < k ∧
      ((Finset.range (1955 * k)).filter (fun i => collatzStep^[i] n % 2 = 1)).card ≤ 755 * k

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 8000
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R2_H1_R1_H2_R1_H2_R1
