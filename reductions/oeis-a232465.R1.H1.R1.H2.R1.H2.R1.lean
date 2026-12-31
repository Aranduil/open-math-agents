import OMAReductions.R_oeis_a232465_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 1204.
-/

namespace OMA.R_oeis_a232465_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a232465

def H1 : Prop :=
  ∀ n : ℕ, 602 < n → n ≤ 1204 → (¬ ∃ k : ℕ, 0 < k ∧ 2 * k ≤ n ∧ (prime k + prime (n - k) - 1).Prime) →
        n ∈ ({1, 3, 6} : Set ℕ)

def H2 : Prop :=
  ∀ n : ℕ, 1204 < n → (¬ ∃ k : ℕ, 0 < k ∧ 2 * k ≤ n ∧ (prime k + prime (n - k) - 1).Prime) →
        n ∈ ({1, 3, 6} : Set ℕ)

theorem main : H1 → H2 → OMA.R_oeis_a232465_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1204
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a232465_R1_H1_R1_H2_R1_H2_R1
