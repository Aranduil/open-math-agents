import OMAReductions.R_oeis_a306761_R1_H1_R1

/-!
Refine H1 at n = 11.
-/

namespace OMA.R_oeis_a306761_R1_H1_R1_H1_R1

open OMA.S_oeis_a306761

def H1 : Prop :=
  ∀ n k : ℕ, 1 < n → n ≤ 11 → k ∈ S n → Odd k → (∀ p ∈ k.primeFactors, p % 9 = 1) → ∃ t ∈ S n, t < k

def H2 : Prop :=
  ∀ n k : ℕ, 11 < n → k ∈ S n → Odd k → (∀ p ∈ k.primeFactors, p % 9 = 1) → ∃ t ∈ S n, t < k

theorem main : H1 → H2 → OMA.R_oeis_a306761_R1_H1_R1.H1 := by
  intro h1 h2 n k hlo
  by_cases h : n ≤ 11
  · exact h1 n k hlo h
  · exact h2 n k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a306761_R1_H1_R1_H1_R1
