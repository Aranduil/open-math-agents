import OMAReductions.R_arxiv_2511_19744_R2_H2_R1_H2_R3

/-!
Split H2 at n = 300.
-/

namespace OMA.R_arxiv_2511_19744_R2_H2_R1_H2_R3_H2_R1

open OMA.S_arxiv_2511_19744
open ArithmeticFunction

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → Squarefree n → Odd n → ¬ 5 ∣ n →
    133794789959698959 ∣ n → 2^524611 ≤ n →
    (∀ p : ℕ, p.Prime → p ∣ n → p-1 ∣ 4*n) →
    (∏ p ∈ n.primeFactors with 4 ∣ p-1, p)^2 ≤ n →
    ∃ m : ℕ, Squarefree m ∧ carmichael m ∣ 4*n ∧ n < m^2 ∧
      ∀ p : ℕ, p.Prime → p ∣ m → p ≠ 5 ∧ 4 ∣ p-1

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Squarefree n → Odd n → ¬ 5 ∣ n →
    133794789959698959 ∣ n → 2^524611 ≤ n →
    (∀ p : ℕ, p.Prime → p ∣ n → p-1 ∣ 4*n) →
    (∏ p ∈ n.primeFactors with 4 ∣ p-1, p)^2 ≤ n →
    ∃ m : ℕ, Squarefree m ∧ carmichael m ∣ 4*n ∧ n < m^2 ∧
      ∀ p : ℕ, p.Prime → p ∣ m → p ≠ 5 ∧ 4 ∣ p-1

theorem main : H1 → H2 → OMA.R_arxiv_2511_19744_R2_H2_R1_H2_R3.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2511_19744_R2_H2_R1_H2_R3_H2_R1
