import OMAReductions.R_oeis_a276495_R1_H3_R1_H3_R1_H2_R1

/-!
Bisect H1 band (15349044, 30698088] at n = 23023566.
-/

namespace OMA.R_oeis_a276495_R1_H3_R1_H3_R1_H2_R1_H1_R1

open OMA.S_oeis_a276495 (IsDePolignac)

def H1 : Prop :=
  ∀ n : ℕ, 15349044 < n → n ≤ 23023566 → n < 30666137 → IsDePolignac n →
    ∀ k : ℕ, 49 ≤ k → k ≤ 983 →
    (∀ i : ℕ, 1 ≤ i → i < k → ∃ d : ℕ, 2 ≤ d ∧ d ≤ 65535 ∧ d ∣ n + 2^i ∧ d ≠ n + 2^i) →
    ∀ a b c : ℕ, 65537 ≤ a → a ≤ b → b ≤ c → a.Prime → b.Prime →
      (∀ p : ℕ, p.Prime → p ∣ c → b ≤ p) → n + 2^k = a*b*c →
      ∃ j : ℕ, k < j ∧ (n + 2^j).Prime

def H2 : Prop :=
  ∀ n : ℕ, 23023566 < n → n ≤ 30698088 → n < 30666137 → IsDePolignac n →
    ∀ k : ℕ, 49 ≤ k → k ≤ 983 →
    (∀ i : ℕ, 1 ≤ i → i < k → ∃ d : ℕ, 2 ≤ d ∧ d ≤ 65535 ∧ d ∣ n + 2^i ∧ d ≠ n + 2^i) →
    ∀ a b c : ℕ, 65537 ≤ a → a ≤ b → b ≤ c → a.Prime → b.Prime →
      (∀ p : ℕ, p.Prime → p ∣ c → b ≤ p) → n + 2^k = a*b*c →
      ∃ j : ℕ, k < j ∧ (n + 2^j).Prime

theorem main : H1 → H2 → OMA.R_oeis_a276495_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 23023566
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a276495_R1_H3_R1_H3_R1_H2_R1_H1_R1
