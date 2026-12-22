import OMAReductions.R_oeis_a327943_R1

namespace OMA.R_oeis_a327943_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ B : ℕ, B ≤ 2 → ∃ m q : ℕ,
    0 < m ∧ q ∈ m.primeFactors ∧ B < q ∧
    ∀ p ∈ m.primeFactors,
      (k : ℤ) ^ (m / p ^ (m.factorization p)) ≡ 1 - k [ZMOD (p : ℤ)] ∧
      (1 - (k : ℤ)) ^ p ≡ 1 - k [ZMOD (p : ℤ) ^ (m.factorization p)]

def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ B : ℕ, 3 ≤ B → ∃ m q : ℕ,
    0 < m ∧ q ∈ m.primeFactors ∧ B < q ∧
    ∀ p ∈ m.primeFactors,
      (k : ℤ) ^ (m / p ^ (m.factorization p)) ≡ 1 - k [ZMOD (p : ℤ)] ∧
      (1 - (k : ℤ)) ^ p ≡ 1 - k [ZMOD (p : ℤ) ^ (m.factorization p)]

theorem main : H1 → H2 → OMA.R_oeis_a327943_R1.H2 := by
  intro h1 h2 k hk B
  by_cases hB : B ≤ 2
  · exact h1 k hk B hB
  · exact h2 k hk B (by omega)

end OMA.R_oeis_a327943_R1_H2_R1
