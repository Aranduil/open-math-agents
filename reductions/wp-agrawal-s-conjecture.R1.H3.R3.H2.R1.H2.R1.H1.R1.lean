import OMAReductions.R_wp_agrawal_s_conjecture_R1_H3_R3_H2_R1_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_wp_agrawal_s_conjecture_R1_H3_R3_H2_R1_H2_R1_H1_R1

open Polynomial

def H1 : Prop :=
  ∀ n p : ℕ, n ≤ 150 → 9 ≤ n → ¬ n.Prime → Odd n → 11 ≤ p → p.Prime → Nat.Coprime n p →
    (p + 1) * n.minFac ≤ n →
    (p + 2) * n.minFac ≤ n →
    (IsPrimePow n → p < n.minFac) →
    p ^ (n - 1) ≡ 1 [MOD n] →
    (∀ q : ℕ, q.Prime → q ^ 2 ∣ n → p ^ (q - 1) ≡ 1 [MOD q ^ 2]) →
    ((X : (ZMod n)[X]) ^ p - 1) ^ n.minFac ∣ (X - 1) ^ n - (X ^ n - 1) →
    p ∣ n ^ 2 - 1

def H2 : Prop :=
  ∀ n p : ℕ, 150 < n → n ≤ 300 → 9 ≤ n → ¬ n.Prime → Odd n → 11 ≤ p → p.Prime → Nat.Coprime n p →
    (p + 1) * n.minFac ≤ n →
    (p + 2) * n.minFac ≤ n →
    (IsPrimePow n → p < n.minFac) →
    p ^ (n - 1) ≡ 1 [MOD n] →
    (∀ q : ℕ, q.Prime → q ^ 2 ∣ n → p ^ (q - 1) ≡ 1 [MOD q ^ 2]) →
    ((X : (ZMod n)[X]) ^ p - 1) ^ n.minFac ∣ (X - 1) ^ n - (X ^ n - 1) →
    p ∣ n ^ 2 - 1

theorem main : H1 → H2 → OMA.R_wp_agrawal_s_conjecture_R1_H3_R3_H2_R1_H2_R1.H1 := by
  intro h1 h2 n p hhi
  by_cases h : n ≤ 150
  · exact h1 n p h
  · exact h2 n p (Nat.lt_of_not_ge h) hhi

end OMA.R_wp_agrawal_s_conjecture_R1_H3_R3_H2_R1_H2_R1_H1_R1
