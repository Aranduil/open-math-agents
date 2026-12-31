import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R3_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at d = 450.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R3_H2_R1_H2_R1_H2_R1_H1_R1

open scoped Classical

def H1 : Prop :=
  ∀ d k : ℕ, 300 < d → d ≤ 450 → Odd d → 1 < d → d < 2 ^ k → 2 ^ k < 2 * d →
    d.primeFactors.card = 1 →
    (¬ ∃ A : Finset ℕ, A ⊆ d.primeFactors ∧
      2 ^ k * (∏ q ∈ A, q) = d * (∏ q ∈ A, (q + 1))) →
    ∃ D : ℕ, ∀ a : ℕ, max 5 k ≤ a → ∀ T : Finset ℕ,
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) →
      (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * d * (∏ p ∈ T, p) →
      ∑ p ∈ T, (1 + p).factorization 2 = a + 1 - k →
      ∃ rank : ℕ → ℕ, (∀ p ∈ T, rank p ≤ D) ∧
        ∀ p ∈ T, ∀ q : ℕ, T.filter (fun r => r ∣ p + 1) = {q} → rank q < rank p

def H2 : Prop :=
  ∀ d k : ℕ, 450 < d → d ≤ 600 → Odd d → 1 < d → d < 2 ^ k → 2 ^ k < 2 * d →
    d.primeFactors.card = 1 →
    (¬ ∃ A : Finset ℕ, A ⊆ d.primeFactors ∧
      2 ^ k * (∏ q ∈ A, q) = d * (∏ q ∈ A, (q + 1))) →
    ∃ D : ℕ, ∀ a : ℕ, max 5 k ≤ a → ∀ T : Finset ℕ,
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) →
      (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * d * (∏ p ∈ T, p) →
      ∑ p ∈ T, (1 + p).factorization 2 = a + 1 - k →
      ∃ rank : ℕ → ℕ, (∀ p ∈ T, rank p ≤ D) ∧
        ∀ p ∈ T, ∀ q : ℕ, T.filter (fun r => r ∣ p + 1) = {q} → rank q < rank p

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 d k hlo hhi
  by_cases h : d ≤ 450
  · exact h1 d k hlo h
  · exact h2 d k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R3_H2_R1_H2_R1_H2_R1_H1_R1
