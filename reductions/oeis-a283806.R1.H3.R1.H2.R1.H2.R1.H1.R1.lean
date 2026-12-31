import OMAReductions.R_oeis_a283806_R1_H3_R1_H2_R1_H2_R1

/-!
Bisect H1 at k = 150.
-/

namespace OMA.R_oeis_a283806_R1_H3_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 150 → ∀ S : Finset ℕ, S.card ≤ k →
    (∀ q ∈ S, q.Prime ∧ ∃ d : ℕ, 0 < d ∧ d ≤ 2^(k-1) ∧ q ∣ 2^d-1 ∧
      (∑ p ∈ d.primeFactors, d.factorization p * (p-1)) < k) →
    ∀ p ∈ S, ∀ j < (2^(k-1))^k, ∃ i < (2^(k-1))^k, ∀ q ∈ S, ¬ p+2^j ≡ 2^i [MOD q]

def H2 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → ∀ S : Finset ℕ, S.card ≤ k →
    (∀ q ∈ S, q.Prime ∧ ∃ d : ℕ, 0 < d ∧ d ≤ 2^(k-1) ∧ q ∣ 2^d-1 ∧
      (∑ p ∈ d.primeFactors, d.factorization p * (p-1)) < k) →
    ∀ p ∈ S, ∀ j < (2^(k-1))^k, ∃ i < (2^(k-1))^k, ∀ q ∈ S, ¬ p+2^j ≡ 2^i [MOD q]

theorem main : H1 → H2 → OMA.R_oeis_a283806_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hhi
  by_cases h : k ≤ 150
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a283806_R1_H3_R1_H2_R1_H2_R1_H1_R1
