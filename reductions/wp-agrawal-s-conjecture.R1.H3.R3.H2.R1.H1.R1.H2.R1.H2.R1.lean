import OMAReductions.R_wp_agrawal_s_conjecture_R1_H3_R3_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 1236.
-/

namespace OMA.R_wp_agrawal_s_conjecture_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1

open Polynomial

def H1 : Prop :=
  ∀ n : ℕ, 618 < n → n ≤ 1236 → ¬ n.Prime → Odd n → Nat.Coprime n 7 →
    8 * n.minFac ≤ n →
    9 * n.minFac ≤ n →
    (IsPrimePow n → 7 < n.minFac) →
    7 ^ (n - 1) ≡ 1 [MOD n] →
    (∀ q : ℕ, q.Prime → q ^ 2 ∣ n → 7 ^ (q - 1) ≡ 1 [MOD q ^ 2]) →
    ((X : (ZMod n)[X]) ^ 7 - 1) ^ n.minFac ∣ (X - 1) ^ n - (X ^ n - 1) →
    7 ∣ n ^ 2 - 1

def H2 : Prop :=
  ∀ n : ℕ, 1236 < n → ¬ n.Prime → Odd n → Nat.Coprime n 7 →
    8 * n.minFac ≤ n →
    9 * n.minFac ≤ n →
    (IsPrimePow n → 7 < n.minFac) →
    7 ^ (n - 1) ≡ 1 [MOD n] →
    (∀ q : ℕ, q.Prime → q ^ 2 ∣ n → 7 ^ (q - 1) ≡ 1 [MOD q ^ 2]) →
    ((X : (ZMod n)[X]) ^ 7 - 1) ^ n.minFac ∣ (X - 1) ^ n - (X ^ n - 1) →
    7 ∣ n ^ 2 - 1

theorem main : H1 → H2 → OMA.R_wp_agrawal_s_conjecture_R1_H3_R3_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1236
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_wp_agrawal_s_conjecture_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1
