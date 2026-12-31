import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 140.
-/

namespace OMA.R_AgrawalConjecture_agrawal_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Polynomial Finset

def H1 : Prop :=
  ∀ n p : ℕ, 70 < n → n ≤ 140 → ¬ n.Prime → Odd n → 3 ≤ n.minFac →
    p.Prime → (p % 6 = 1 ∨ p % 6 = 5) → 2 ≤ n % p → n % p + 2 ≤ p →
    (p + 2) * n.minFac ≤ n →
    ∃ q k : ℕ, q.Prime ∧ 1 ≤ k ∧ q ^ k ∣ n ∧
      ¬ (X ^ p - 1 : (ZMod (q ^ k))[X]) ∣ (X - 1) ^ n - (X ^ n - 1)

def H2 : Prop :=
  ∀ n p : ℕ, 140 < n → ¬ n.Prime → Odd n → 3 ≤ n.minFac →
    p.Prime → (p % 6 = 1 ∨ p % 6 = 5) → 2 ≤ n % p → n % p + 2 ≤ p →
    (p + 2) * n.minFac ≤ n →
    ∃ q k : ℕ, q.Prime ∧ 1 ≤ k ∧ q ^ k ∣ n ∧
      ¬ (X ^ p - 1 : (ZMod (q ^ k))[X]) ∣ (X - 1) ^ n - (X ^ n - 1)

theorem main : H1 → H2 → OMA.R_AgrawalConjecture_agrawal_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n p hlo
  by_cases h : n ≤ 140
  · exact h1 n p hlo h
  · exact h2 n p (Nat.lt_of_not_ge h)

end OMA.R_AgrawalConjecture_agrawal_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
