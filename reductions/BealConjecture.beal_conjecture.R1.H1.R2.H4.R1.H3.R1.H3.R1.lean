import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2_H4_R1_H3_R1

/-!
Split H3 at a = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H4_R1_H3_R1_H3_R1

def H1 : Prop :=
  ∀ {a b c y : ℕ}, a ≤ 300 → 0 < a → 0 < b → 13 ≤ c → 2 ≤ max a b →
    a.Coprime b → a.Coprime c → b.Coprime c →
    y.Prime → 7 ≤ y →
    2 ∣ a * b * c → (a + b) % 3 = c % 3 →
    ((2 ∣ a ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ b % 8 = c % 8 ∧ 32 ∣ a ^ 5 ∧ b ^ y % 32 = c ^ 3 % 32) ∨
     (2 ∣ b ∧ a % 2 = 1 ∧ c % 2 = 1 ∧ a % 8 = c % 8 ∧ 128 ∣ b ^ y ∧ a ^ 5 % 128 = c ^ 3 % 128 ∧
       ((a % 8 = 1 ∨ a % 8 = 7) → a % 16 = c % 16) ∧
       ((a % 8 = 3 ∨ a % 8 = 5) → (a + 8) % 16 = c % 16)) ∨
     (2 ∣ c ∧ 14 ≤ c ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ (a + b) % 8 = 0 ∧ 8 ∣ c ^ 3)) →
    (3 ∣ a → (c % 3 = 1 → b % 9 = 1) ∧ (c % 3 = 2 → b % 9 = 8)) →
    (3 ∣ b → (c % 3 = 1 → a % 9 = 1) ∧ (c % 3 = 2 → a % 9 = 8)) →
    (3 ∣ c → 27 ∣ c ^ 3 ∧ 27 ∣ a ^ 5 + b ^ y) →
    a ^ 5 + b ^ y ≠ c ^ 3

def H2 : Prop :=
  ∀ {a b c y : ℕ}, 300 < a → 0 < a → 0 < b → 13 ≤ c → 2 ≤ max a b →
    a.Coprime b → a.Coprime c → b.Coprime c →
    y.Prime → 7 ≤ y →
    2 ∣ a * b * c → (a + b) % 3 = c % 3 →
    ((2 ∣ a ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ b % 8 = c % 8 ∧ 32 ∣ a ^ 5 ∧ b ^ y % 32 = c ^ 3 % 32) ∨
     (2 ∣ b ∧ a % 2 = 1 ∧ c % 2 = 1 ∧ a % 8 = c % 8 ∧ 128 ∣ b ^ y ∧ a ^ 5 % 128 = c ^ 3 % 128 ∧
       ((a % 8 = 1 ∨ a % 8 = 7) → a % 16 = c % 16) ∧
       ((a % 8 = 3 ∨ a % 8 = 5) → (a + 8) % 16 = c % 16)) ∨
     (2 ∣ c ∧ 14 ≤ c ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ (a + b) % 8 = 0 ∧ 8 ∣ c ^ 3)) →
    (3 ∣ a → (c % 3 = 1 → b % 9 = 1) ∧ (c % 3 = 2 → b % 9 = 8)) →
    (3 ∣ b → (c % 3 = 1 → a % 9 = 1) ∧ (c % 3 = 2 → a % 9 = 8)) →
    (3 ∣ c → 27 ∣ c ^ 3 ∧ 27 ∣ a ^ 5 + b ^ y) →
    a ^ 5 + b ^ y ≠ c ^ 3

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H4_R1_H3_R1.H3 := by
  intro h1 h2 a b c y
  by_cases h : a ≤ 300
  · exact h1 h
  · exact h2 (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H4_R1_H3_R1_H3_R1
