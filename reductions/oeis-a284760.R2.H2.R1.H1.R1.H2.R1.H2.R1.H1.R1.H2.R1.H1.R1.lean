import OMAReductions.R_oeis_a284760_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-!
Bisect H1 band (307, 614] at n = 460.
-/

namespace OMA.R_oeis_a284760_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ n : ℕ, 307 < n → n ≤ 460 → Odd n → ¬ n.Prime → Squarefree n →
    (∀ d : ℕ, 1 < d → d ∣ n → d < n →
      ¬ ∀ p : ℕ, p.Prime → p ∣ d → n ≡ d [MOD (p ^ (2 * d.factorization p)).totient]) →
    (∀ p : ℕ, p.Prime → p ∣ n →
      5 ≤ p ∧ (¬ p - 1 ∣ n - 3) ∧ (¬ p - 1 ∣ n - 5)) →
    ¬ (n : ℤ) ^ 2 ∣ (bernoulli (n - 3)).num

def H2 : Prop :=
  ∀ n : ℕ, 460 < n → n ≤ 614 → Odd n → ¬ n.Prime → Squarefree n →
    (∀ d : ℕ, 1 < d → d ∣ n → d < n →
      ¬ ∀ p : ℕ, p.Prime → p ∣ d → n ≡ d [MOD (p ^ (2 * d.factorization p)).totient]) →
    (∀ p : ℕ, p.Prime → p ∣ n →
      5 ≤ p ∧ (¬ p - 1 ∣ n - 3) ∧ (¬ p - 1 ∣ n - 5)) →
    ¬ (n : ℤ) ^ 2 ∣ (bernoulli (n - 3)).num

theorem main : H1 → H2 → OMA.R_oeis_a284760_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 460
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a284760_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
