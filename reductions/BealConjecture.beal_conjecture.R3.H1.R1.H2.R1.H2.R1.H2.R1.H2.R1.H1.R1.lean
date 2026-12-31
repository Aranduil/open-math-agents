import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at a = 450.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ a b c r : ℕ, 300 < a → a ≤ 450 → 0 < a → 0 < b → 0 < c → a.Coprime b →
    r.Prime → Odd r → 5 ≤ r →
    (a.Coprime c ∧ b.Coprime c) →
    (2 ≤ c ∧ 2 ≤ max a b) →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c)) →
    (Even a → c % 8 = 1) →
    (Even b → a % 8 = c % 8 ∧ a ^ 3 % 16 = c ^ r % 16) →
    (Even c → a % 16 = 15) →
    a ^ 3 + b ^ 4 ≠ c ^ r

def H2 : Prop :=
  ∀ a b c r : ℕ, 450 < a → a ≤ 600 → 0 < a → 0 < b → 0 < c → a.Coprime b →
    r.Prime → Odd r → 5 ≤ r →
    (a.Coprime c ∧ b.Coprime c) →
    (2 ≤ c ∧ 2 ≤ max a b) →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c)) →
    (Even a → c % 8 = 1) →
    (Even b → a % 8 = c % 8 ∧ a ^ 3 % 16 = c ^ r % 16) →
    (Even c → a % 16 = 15) →
    a ^ 3 + b ^ 4 ≠ c ^ r

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 a b c r hlo hhi
  by_cases h : a ≤ 450
  · exact h1 a b c r hlo h
  · exact h2 a b c r (Nat.lt_of_not_ge h) hhi

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
