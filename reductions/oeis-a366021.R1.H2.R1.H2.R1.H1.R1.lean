import OMAReductions.R_oeis_a366021_R1_H2_R1_H2_R1

/-!
Bisect H1 at N = 150.
-/

namespace OMA.R_oeis_a366021_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a366021

def H1 : Prop :=
  ∀ N : ℕ, N ≤ 150 → (∀ n, N ≤ n → a n ≤ n → Nat.Prime (a n)) →
    (∀ m : ℕ, N < m → ¬ Nat.Prime m → ∃ i : ℕ, i < m ∧ a i = m) →
    ∀ m : ℕ, 10 < m → m ≤ N → ¬ Nat.Prime m → ∃ i : ℕ, a i = m

def H2 : Prop :=
  ∀ N : ℕ, 150 < N → N ≤ 300 → (∀ n, N ≤ n → a n ≤ n → Nat.Prime (a n)) →
    (∀ m : ℕ, N < m → ¬ Nat.Prime m → ∃ i : ℕ, i < m ∧ a i = m) →
    ∀ m : ℕ, 10 < m → m ≤ N → ¬ Nat.Prime m → ∃ i : ℕ, a i = m

theorem main : H1 → H2 → OMA.R_oeis_a366021_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 N hhi
  by_cases h : N ≤ 150
  · exact h1 N h
  · exact h2 N (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a366021_R1_H2_R1_H2_R1_H1_R1
