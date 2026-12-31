import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R3_H1_R1_H1_R1_H1_R1_H2_R1

/-!
Bisect H1 band (300, 600] at s = 450.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ s : ℕ, 300 < s → s ≤ 450 → ∀ k Y₁ : ℤ,
    0 < s → Odd s → ¬ 3 ∣ s → k ≠ 0 → IsCoprime k (s : ℤ) →
    -10 * (s : ℤ) ^ 2 < 1161 * k → (k < 0 → 11 ≤ s) →
    (5 ∣ s → k % 5 = 2 ∨ k % 5 = 3) →
    Odd Y₁ → ¬ (3 : ℤ) ∣ Y₁ → (5 ∣ s ↔ (5 : ℤ) ∣ Y₁) → (5 ∣ s → ¬ (25 : ℤ) ∣ Y₁) →
    ((2 : ℤ) ∣ k → (32 : ℤ) ∣ 3 * Y₁ - 3 * (s : ℤ) ^ 5 ∨ (32 : ℤ) ∣ 3 * Y₁ + 3 * (s : ℤ) ^ 5) →
    (¬ (2 : ℤ) ∣ k → (32 : ℤ) ∣ 3 * Y₁ - (3 * (s : ℤ) ^ 5 + 16) ∨
      (32 : ℤ) ∣ 3 * Y₁ + (3 * (s : ℤ) ^ 5 + 16)) →
    Y₁ ^ 2 ≠ (s : ℤ) ^ 10 + 2400 * k * (s : ℤ) ^ 8 + 2255040 * k ^ 2 * (s : ℤ) ^ 6 +
      1007769600 * k ^ 3 * (s : ℤ) ^ 4 + 204073344000 * k ^ 4 * (s : ℤ) ^ 2 +
      13223952691200 * k ^ 5

def H2 : Prop :=
  ∀ s : ℕ, 450 < s → s ≤ 600 → ∀ k Y₁ : ℤ,
    0 < s → Odd s → ¬ 3 ∣ s → k ≠ 0 → IsCoprime k (s : ℤ) →
    -10 * (s : ℤ) ^ 2 < 1161 * k → (k < 0 → 11 ≤ s) →
    (5 ∣ s → k % 5 = 2 ∨ k % 5 = 3) →
    Odd Y₁ → ¬ (3 : ℤ) ∣ Y₁ → (5 ∣ s ↔ (5 : ℤ) ∣ Y₁) → (5 ∣ s → ¬ (25 : ℤ) ∣ Y₁) →
    ((2 : ℤ) ∣ k → (32 : ℤ) ∣ 3 * Y₁ - 3 * (s : ℤ) ^ 5 ∨ (32 : ℤ) ∣ 3 * Y₁ + 3 * (s : ℤ) ^ 5) →
    (¬ (2 : ℤ) ∣ k → (32 : ℤ) ∣ 3 * Y₁ - (3 * (s : ℤ) ^ 5 + 16) ∨
      (32 : ℤ) ∣ 3 * Y₁ + (3 * (s : ℤ) ^ 5 + 16)) →
    Y₁ ^ 2 ≠ (s : ℤ) ^ 10 + 2400 * k * (s : ℤ) ^ 8 + 2255040 * k ^ 2 * (s : ℤ) ^ 6 +
      1007769600 * k ^ 3 * (s : ℤ) ^ 4 + 204073344000 * k ^ 4 * (s : ℤ) ^ 2 +
      13223952691200 * k ^ 5

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 s hlo hhi
  by_cases h : s ≤ 450
  · exact h1 s hlo h
  · exact h2 s (Nat.lt_of_not_ge h) hhi

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
