import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H1_R2_H1_R1_H1_R1

/-!
Bisect H1 at a = 75.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H1_R2_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ a b m : ℕ, a ≤ 75 → 1 < a → 1 < b → a % 2 = 1 → b % 2 = 1 → Nat.gcd a b = 1 →
    11 ≤ m → a % 8 + b % 8 = 8 → (a + b) % 3 = 1 →
    3 ∣ a → b % 3 = 1 → 27 ∣ a ^ 3 → b ^ 5 % 9 = 4 ^ m % 9 →
    1024 ∣ a ^ 3 + b ^ 5 → 4194304 ∣ a ^ 3 + b ^ 5 →
    ((m % 2 = 0 ∧ (a ^ 3 + b) % 5 = 1) ∨ (m % 2 = 1 ∧ (a ^ 3 + b) % 5 = 4)) →
    a ^ 3 + b ^ 5 ≠ (2 ^ m) ^ 2

def H2 : Prop :=
  ∀ a b m : ℕ, 75 < a → a ≤ 150 → 1 < a → 1 < b → a % 2 = 1 → b % 2 = 1 → Nat.gcd a b = 1 →
    11 ≤ m → a % 8 + b % 8 = 8 → (a + b) % 3 = 1 →
    3 ∣ a → b % 3 = 1 → 27 ∣ a ^ 3 → b ^ 5 % 9 = 4 ^ m % 9 →
    1024 ∣ a ^ 3 + b ^ 5 → 4194304 ∣ a ^ 3 + b ^ 5 →
    ((m % 2 = 0 ∧ (a ^ 3 + b) % 5 = 1) ∨ (m % 2 = 1 ∧ (a ^ 3 + b) % 5 = 4)) →
    a ^ 3 + b ^ 5 ≠ (2 ^ m) ^ 2

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H1_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 a b m hhi
  by_cases h : a ≤ 75
  · exact h1 a b m h
  · exact h2 a b m (Nat.lt_of_not_ge h) hhi

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H1_R2_H1_R1_H1_R1_H1_R1
