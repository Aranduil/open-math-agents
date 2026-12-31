import OMAReductions.R_BealConjecture_beal_conjecture_R3_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1

/-!
Refine H2 at a = 1200.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ a b t : ℕ, 600 < a → a ≤ 1200 → ∀ u v c d : ℤ,
    0 < a → 5 ∣ a → 97657 ≤ b → (b % 150 = 7 ∨ b % 150 = 43) → (b % 11 = 1 ∨ b % 11 = 4) → 0 < t →
    a.Coprime b → ¬ 3 ∣ a →
    (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) →
    IsCoprime u v → u ^ 2 - u * v + v ^ 2 = (b : ℤ) →
    IsCoprime (5 * c) d → c ≠ 0 → 59 ≤ d.natAbs →
    (a : ℤ) = 5 * c * d → 2 * u - v = 625 * c ^ 5 →
    ¬ (3 : ℤ) ∣ c → d % 30 = 29 → d ^ 5 % 11 = 1 →
    (v % 25 = 1 ∨ v % 25 = 7 ∨ v % 25 = 18 ∨ v % 25 = 24) →
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ d → q % 30 = 1 ∨ q % 30 = 29) →
    (2 ∣ a → (20000 : ℤ) ∣ 2 * u - v ∧ b % 24 = 19 ∧ d % 8 = 1) →
    (a : ℤ) ^ 10 + 3 * (t : ℤ) ^ 2 = 4 * (b : ℤ) ^ 5 →
    (t : ℤ) = v * (5 * (b : ℤ) ^ 2 - 15 * (b : ℤ) * v ^ 2 + 9 * v ^ 4) →
    (b : ℤ) ^ 2 - 9 * (b : ℤ) * v ^ 2 + 9 * v ^ 4 ≠ 5 * d ^ 5

def H2 : Prop :=
  ∀ a b t : ℕ, 1200 < a → ∀ u v c d : ℤ,
    0 < a → 5 ∣ a → 97657 ≤ b → (b % 150 = 7 ∨ b % 150 = 43) → (b % 11 = 1 ∨ b % 11 = 4) → 0 < t →
    a.Coprime b → ¬ 3 ∣ a →
    (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) →
    IsCoprime u v → u ^ 2 - u * v + v ^ 2 = (b : ℤ) →
    IsCoprime (5 * c) d → c ≠ 0 → 59 ≤ d.natAbs →
    (a : ℤ) = 5 * c * d → 2 * u - v = 625 * c ^ 5 →
    ¬ (3 : ℤ) ∣ c → d % 30 = 29 → d ^ 5 % 11 = 1 →
    (v % 25 = 1 ∨ v % 25 = 7 ∨ v % 25 = 18 ∨ v % 25 = 24) →
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ d → q % 30 = 1 ∨ q % 30 = 29) →
    (2 ∣ a → (20000 : ℤ) ∣ 2 * u - v ∧ b % 24 = 19 ∧ d % 8 = 1) →
    (a : ℤ) ^ 10 + 3 * (t : ℤ) ^ 2 = 4 * (b : ℤ) ^ 5 →
    (t : ℤ) = v * (5 * (b : ℤ) ^ 2 - 15 * (b : ℤ) * v ^ 2 + 9 * v ^ 4) →
    (b : ℤ) ^ 2 - 9 * (b : ℤ) * v ^ 2 + 9 * v ^ 4 ≠ 5 * d ^ 5

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 a b t hlo
  by_cases h : a ≤ 1200
  · exact h1 a b t hlo h
  · exact h2 a b t (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R3_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
