import OMAReductions.R_oeis_a284760_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 1228.
-/

namespace OMA.R_oeis_a284760_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ n : ℕ, 614 < n → n ≤ 1228 → Odd n → ¬ n.Prime → Squarefree n →
    (∀ d : ℕ, 1 < d → d ∣ n → d < n →
      ¬ ∀ p : ℕ, p.Prime → p ∣ d → n ≡ d [MOD (p ^ (2 * d.factorization p)).totient]) →
    (∀ p : ℕ, p.Prime → p ∣ n →
      5 ≤ p ∧ (¬ p - 1 ∣ n - 3) ∧ (¬ p - 1 ∣ n - 5)) →
    ¬ (n : ℤ) ^ 2 ∣ (bernoulli (n - 3)).num

def H2 : Prop :=
  ∀ n : ℕ, 1228 < n → Odd n → ¬ n.Prime → Squarefree n →
    (∀ d : ℕ, 1 < d → d ∣ n → d < n →
      ¬ ∀ p : ℕ, p.Prime → p ∣ d → n ≡ d [MOD (p ^ (2 * d.factorization p)).totient]) →
    (∀ p : ℕ, p.Prime → p ∣ n →
      5 ≤ p ∧ (¬ p - 1 ∣ n - 3) ∧ (¬ p - 1 ∣ n - 5)) →
    ¬ (n : ℤ) ^ 2 ∣ (bernoulli (n - 3)).num

theorem main : H1 → H2 → OMA.R_oeis_a284760_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1228
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a284760_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
