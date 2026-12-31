import OMAReductions.R_oeis_a037059_R1_H1_R1_H1_R1

/-!
Refine H2 at n = 300.
-/

namespace OMA.R_oeis_a037059_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → n ≤ 300 → n ≠ 1 → ∃ k c q : ℕ, k ≤ n ∧ c ∈ ({1, 2, 4, 5, 7, 8} : Finset ℕ) ∧
    (q : ℤ) = ((10 ^ (n + 1) / 3 : ℕ) : ℤ) + ((c : ℤ) - 3) * (10 : ℤ) ^ k ∧
    OMA.S_oeis_a037059.IsLeastPrimeWithDigits 3 n q

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 300 → n ≠ 1 → ∃ k c q : ℕ, k ≤ n ∧ c ∈ ({1, 2, 4, 5, 7, 8} : Finset ℕ) ∧
    (q : ℤ) = ((10 ^ (n + 1) / 3 : ℕ) : ℤ) + ((c : ℤ) - 3) * (10 : ℤ) ^ k ∧
    OMA.S_oeis_a037059.IsLeastPrimeWithDigits 3 n q

theorem main : H1 → H2 → OMA.R_oeis_a037059_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 300
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a037059_R1_H1_R1_H1_R1_H2_R1
