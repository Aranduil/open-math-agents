import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H1_R2_H1_R1_H1_R1

/-!
Refine H2 at a = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H1_R2_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ a b m : ℕ, 150 < a → a ≤ 300 → a ≤ 300 → 1 < a → 1 < b → a % 2 = 1 → b % 2 = 1 → Nat.gcd a b = 1 →
    11 ≤ m → a % 8 + b % 8 = 8 → (a + b) % 3 = 1 →
    3 ∣ a → b % 3 = 1 → 27 ∣ a ^ 3 → b ^ 5 % 9 = 4 ^ m % 9 →
    1024 ∣ a ^ 3 + b ^ 5 → 4194304 ∣ a ^ 3 + b ^ 5 →
    ((m % 2 = 0 ∧ (a ^ 3 + b) % 5 = 1) ∨ (m % 2 = 1 ∧ (a ^ 3 + b) % 5 = 4)) →
    a ^ 3 + b ^ 5 ≠ (2 ^ m) ^ 2

def H2 : Prop :=
  ∀ a b m : ℕ, 300 < a → a ≤ 300 → 1 < a → 1 < b → a % 2 = 1 → b % 2 = 1 → Nat.gcd a b = 1 →
    11 ≤ m → a % 8 + b % 8 = 8 → (a + b) % 3 = 1 →
    3 ∣ a → b % 3 = 1 → 27 ∣ a ^ 3 → b ^ 5 % 9 = 4 ^ m % 9 →
    1024 ∣ a ^ 3 + b ^ 5 → 4194304 ∣ a ^ 3 + b ^ 5 →
    ((m % 2 = 0 ∧ (a ^ 3 + b) % 5 = 1) ∨ (m % 2 = 1 ∧ (a ^ 3 + b) % 5 = 4)) →
    a ^ 3 + b ^ 5 ≠ (2 ^ m) ^ 2

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H1_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 a b m hlo
  by_cases h : a ≤ 300
  · exact h1 a b m hlo h
  · exact h2 a b m (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H1_R2_H1_R1_H1_R1_H2_R1
