import OMAReductions.R_oeis_a242180_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 9500.
-/

namespace OMA.R_oeis_a242180_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a242180 Finset

def H1 : Prop :=
  ∀ n : ℕ, 4750 < n → n ≤ 9500 → (∏ p ∈ (q n).primeFactors with p ≤ n, p ^ (q n).factorization p) ^ 2 < q n

def H2 : Prop :=
  ∀ n : ℕ, 9500 < n → (∏ p ∈ (q n).primeFactors with p ≤ n, p ^ (q n).factorization p) ^ 2 < q n

theorem main : H1 → H2 → OMA.R_oeis_a242180_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 9500
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a242180_R1_H1_R1_H2_R1_H2_R1
