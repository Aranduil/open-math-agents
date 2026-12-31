import OMAReductions.R_oeis_a000043_R1_H2_R1_H1_R1_H3_R1

/-!
Bisect H1 band (1, 301] at k = 151.
-/

namespace OMA.R_oeis_a000043_R1_H2_R1_H1_R1_H3_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, 1 < k → k ≤ 151 → Odd k → ¬ k.Prime → 3 ∣ k → k % 7 ≠ 1 →
    (¬ ∃ a : ℕ, k = 2 ^ a + 1) → k ∣ 2 ^ k - 2 →
    Nat.Coprime (k - 1) (2 ^ k - 1) →
    (∀ p : ℕ, p.Prime → p ∣ k →
      Nat.Coprime (k - 1) (2 ^ p - 1) ∧ (k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD 2 ^ p - 1]) →
    ¬ ((k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD (2 ^ k - 1) * k ^ 2])

def H2 : Prop :=
  ∀ k : ℕ, 151 < k → k ≤ 301 → Odd k → ¬ k.Prime → 3 ∣ k → k % 7 ≠ 1 →
    (¬ ∃ a : ℕ, k = 2 ^ a + 1) → k ∣ 2 ^ k - 2 →
    Nat.Coprime (k - 1) (2 ^ k - 1) →
    (∀ p : ℕ, p.Prime → p ∣ k →
      Nat.Coprime (k - 1) (2 ^ p - 1) ∧ (k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD 2 ^ p - 1]) →
    ¬ ((k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD (2 ^ k - 1) * k ^ 2])

theorem main : H1 → H2 → OMA.R_oeis_a000043_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 151
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a000043_R1_H2_R1_H1_R1_H3_R1_H1_R1
