import OMAReductions.R_BealConjecture_beal_conjecture_R2_H2_R1_H1_R1_H1_R1_H2_R1

/-!
Bisect H1 band (300, 600] at b = 450.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ b c p r k : ℕ, 300 < b → b ≤ 450 → b % 2 = 1 → c % 2 = 1 → b.Coprime c → p.Coprime r →
    (p = 4 ∨ (p.Prime ∧ 2 < p)) → (p = 4 ∨ IsSquare b) →
    6 ∣ k → 6 ≤ k → 64 ∣ 2 ^ k → r.Prime → 30 < r → r % 8 = 7 →
    3 ∣ b → 3 ≤ b → c % 8 = 1 → c % 9 = 1 → c % 72 = 1 → 73 ≤ c →
    (∃ P : ℤ, ∃ U : ℕ → ℤ, 1 < (c : ℤ) ∧ IsCoprime P (c : ℤ) ∧
      (¬ (c : ℤ) ∣ P ^ 2) ∧ P ^ 2 < 4 * (c : ℤ) ∧ U 0 = 0 ∧ U 1 = 1 ∧
      (∀ j, U (j + 2) = P * U (j + 1) - (c : ℤ) * U j) ∧ U r = -1) →
    (∀ d u : ℕ, b ^ p = d ^ 3 → c ^ r ≠ u ^ 2) →
    (∀ u d : ℕ, b ^ p = u ^ 2 → c ^ r ≠ d ^ 3) →
    2 ^ k + b ^ p ≠ c ^ r

def H2 : Prop :=
  ∀ b c p r k : ℕ, 450 < b → b ≤ 600 → b % 2 = 1 → c % 2 = 1 → b.Coprime c → p.Coprime r →
    (p = 4 ∨ (p.Prime ∧ 2 < p)) → (p = 4 ∨ IsSquare b) →
    6 ∣ k → 6 ≤ k → 64 ∣ 2 ^ k → r.Prime → 30 < r → r % 8 = 7 →
    3 ∣ b → 3 ≤ b → c % 8 = 1 → c % 9 = 1 → c % 72 = 1 → 73 ≤ c →
    (∃ P : ℤ, ∃ U : ℕ → ℤ, 1 < (c : ℤ) ∧ IsCoprime P (c : ℤ) ∧
      (¬ (c : ℤ) ∣ P ^ 2) ∧ P ^ 2 < 4 * (c : ℤ) ∧ U 0 = 0 ∧ U 1 = 1 ∧
      (∀ j, U (j + 2) = P * U (j + 1) - (c : ℤ) * U j) ∧ U r = -1) →
    (∀ d u : ℕ, b ^ p = d ^ 3 → c ^ r ≠ u ^ 2) →
    (∀ u d : ℕ, b ^ p = u ^ 2 → c ^ r ≠ d ^ 3) →
    2 ^ k + b ^ p ≠ c ^ r

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 b c p r k hlo hhi
  by_cases h : b ≤ 450
  · exact h1 b c p r k hlo h
  · exact h2 b c p r k (Nat.lt_of_not_ge h) hhi

end OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
