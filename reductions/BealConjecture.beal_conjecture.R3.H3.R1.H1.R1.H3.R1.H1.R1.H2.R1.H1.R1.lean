import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1

/-!
Bisect H1 band (300, 600] at a = 450.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ a b k s t : ℕ, 300 < a → a ≤ 450 → 0 < a → 0 < b → a.Coprime b → k.Prime → Odd k → k ≠ 7 →
    ¬ k ∣ a + b → a + b = s ^ 4 → 2 ≤ s → 2 * k + 1 ≤ t →
    t % (2 * k) = 1 → t % 2 = 1 → a.Coprime s → b.Coprime s → s.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * k ∣ q - 1) →
    t < s ^ (k - 1) → (s ^ (k - 1)) ^ 4 ≤ 2 ^ (k - 1) * t ^ 4 →
    ((a % 2 = 1 ∧ b % 2 = 1 ∧ 2 ∣ s ∧ 16 ∣ a + b) ∨ (a % 2 ≠ b % 2 ∧ s % 2 = 1)) →
    (a ^ k + b ^ k) / (a + b) ≠ t ^ 4

def H2 : Prop :=
  ∀ a b k s t : ℕ, 450 < a → a ≤ 600 → 0 < a → 0 < b → a.Coprime b → k.Prime → Odd k → k ≠ 7 →
    ¬ k ∣ a + b → a + b = s ^ 4 → 2 ≤ s → 2 * k + 1 ≤ t →
    t % (2 * k) = 1 → t % 2 = 1 → a.Coprime s → b.Coprime s → s.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * k ∣ q - 1) →
    t < s ^ (k - 1) → (s ^ (k - 1)) ^ 4 ≤ 2 ^ (k - 1) * t ^ 4 →
    ((a % 2 = 1 ∧ b % 2 = 1 ∧ 2 ∣ s ∧ 16 ∣ a + b) ∨ (a % 2 ≠ b % 2 ∧ s % 2 = 1)) →
    (a ^ k + b ^ k) / (a + b) ≠ t ^ 4

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 a b k s t hlo hhi
  by_cases h : a ≤ 450
  · exact h1 a b k s t hlo h
  · exact h2 a b k s t (Nat.lt_of_not_ge h) hhi

end OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
