import OMAReductions.R_mo_485037_R1_H2_R1_H1_R1

/-!
Bisect H1 at m = 75.
-/

namespace OMA.R_mo_485037_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ m n : ℕ, m ≤ 75 → 2 < m → m < n →
    ¬ ((m % 6 = 3 ∧ n % 3 ≠ 0) ∨ (n % 6 = 3 ∧ m % 3 ≠ 0)) →
    OMA.S_mo_485037.IsPerfectPower (Nat.fib m * Nat.fib n) →
    Nat.fib m * Nat.fib n = 2 ^ 4

def H2 : Prop :=
  ∀ m n : ℕ, 75 < m → m ≤ 150 → 2 < m → m < n →
    ¬ ((m % 6 = 3 ∧ n % 3 ≠ 0) ∨ (n % 6 = 3 ∧ m % 3 ≠ 0)) →
    OMA.S_mo_485037.IsPerfectPower (Nat.fib m * Nat.fib n) →
    Nat.fib m * Nat.fib n = 2 ^ 4

theorem main : H1 → H2 → OMA.R_mo_485037_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 m n hhi
  by_cases h : m ≤ 75
  · exact h1 m n h
  · exact h2 m n (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_485037_R1_H2_R1_H1_R1_H1_R1
