import OMAReductions.R_BealConjecture_beal_conjecture_R3_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1

/-!
Bisect H1 band (300, 600] at a = 450.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ a b q r : ℕ, 300 < a → a ≤ 450 → 0 < a → a < b → a.Coprime b → a.Coprime q → b.Coprime q →
    q.Prime → 17 ≤ q → q % 16 = 1 → q ≠ 29 → r.Prime → Odd r →
    ((2 ∣ a ∧ b % 2 = 1) ∨ (2 ∣ b ∧ a % 2 = 1)) →
    ¬ (q ^ r % 5 = 0 ∨ q ^ r % 5 = 3 ∨ q ^ r % 5 = 4) →
    ¬ (q ^ r % 13 = 0 ∨ q ^ r % 13 = 7 ∨ q ^ r % 13 = 8 ∨ q ^ r % 13 = 11) →
    q ^ r % 17 ∉ ([6, 7, 10, 11] : List ℕ) →
    q ^ r % 29 ∉ ([0, 4, 5, 6, 9, 13, 22, 28] : List ℕ) →
    a ^ 4 + b ^ 4 ≠ q ^ r

def H2 : Prop :=
  ∀ a b q r : ℕ, 450 < a → a ≤ 600 → 0 < a → a < b → a.Coprime b → a.Coprime q → b.Coprime q →
    q.Prime → 17 ≤ q → q % 16 = 1 → q ≠ 29 → r.Prime → Odd r →
    ((2 ∣ a ∧ b % 2 = 1) ∨ (2 ∣ b ∧ a % 2 = 1)) →
    ¬ (q ^ r % 5 = 0 ∨ q ^ r % 5 = 3 ∨ q ^ r % 5 = 4) →
    ¬ (q ^ r % 13 = 0 ∨ q ^ r % 13 = 7 ∨ q ^ r % 13 = 8 ∨ q ^ r % 13 = 11) →
    q ^ r % 17 ∉ ([6, 7, 10, 11] : List ℕ) →
    q ^ r % 29 ∉ ([0, 4, 5, 6, 9, 13, 22, 28] : List ℕ) →
    a ^ 4 + b ^ 4 ≠ q ^ r

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 a b q r hlo hhi
  by_cases h : a ≤ 450
  · exact h1 a b q r hlo h
  · exact h2 a b q r (Nat.lt_of_not_ge h) hhi

end OMA.R_BealConjecture_beal_conjecture_R3_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
