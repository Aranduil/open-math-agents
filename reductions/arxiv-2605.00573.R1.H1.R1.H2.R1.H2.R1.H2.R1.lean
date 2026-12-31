import OMAReductions.R_arxiv_2605_00573_R1_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at a = 1200.
-/

namespace OMA.R_arxiv_2605_00573_R1_H1_R1_H2_R1_H2_R1_H2_R1

open OMA.S_arxiv_2605_00573

def H1 : Prop :=
  ∀ a b m n : ℕ, 600 < a → a ≤ 1200 → IsMasterHit a b m n →
    (¬ ∃ g h : ℤ,
        ((((a : ℤ) ^ 2 = (g ^ 3 - 3 * g * h ^ 2) ^ 2 ∧ (b : ℤ) ^ 2 = (3 * g ^ 2 * h - h ^ 3) ^ 2) ∨
          ((a : ℤ) ^ 2 = (3 * g ^ 2 * h - h ^ 3) ^ 2 ∧ (b : ℤ) ^ 2 = (g ^ 3 - 3 * g * h ^ 2) ^ 2)) ∧
          (((m : ℤ) = 4 * g * h ∧ (n : ℤ) = g ^ 2 + h ^ 2) ∨
            ((m : ℤ) = g ^ 2 + h ^ 2 ∧ (n : ℤ) = 4 * g * h)))) →
    (¬ ∃ g h : ℤ,
        ((((m : ℤ) ^ 2 = (g ^ 3 - 3 * g * h ^ 2) ^ 2 ∧ (n : ℤ) ^ 2 = (3 * g ^ 2 * h - h ^ 3) ^ 2) ∨
          ((m : ℤ) ^ 2 = (3 * g ^ 2 * h - h ^ 3) ^ 2 ∧ (n : ℤ) ^ 2 = (g ^ 3 - 3 * g * h ^ 2) ^ 2)) ∧
          (((a : ℤ) = 4 * g * h ∧ (b : ℤ) = g ^ 2 + h ^ 2) ∨
            ((a : ℤ) = g ^ 2 + h ^ 2 ∧ (b : ℤ) = 4 * g * h)))) →
    ∀ r : ℕ,
      ((w a b * u m n) / Nat.gcd (w a b * u m n) (u a b * v m n)) ^ 2 +
        ((u a b * v m n) / Nat.gcd (w a b * u m n) (u a b * v m n)) ^ 2 ≠ r ^ 2

def H2 : Prop :=
  ∀ a b m n : ℕ, 1200 < a → IsMasterHit a b m n →
    (¬ ∃ g h : ℤ,
        ((((a : ℤ) ^ 2 = (g ^ 3 - 3 * g * h ^ 2) ^ 2 ∧ (b : ℤ) ^ 2 = (3 * g ^ 2 * h - h ^ 3) ^ 2) ∨
          ((a : ℤ) ^ 2 = (3 * g ^ 2 * h - h ^ 3) ^ 2 ∧ (b : ℤ) ^ 2 = (g ^ 3 - 3 * g * h ^ 2) ^ 2)) ∧
          (((m : ℤ) = 4 * g * h ∧ (n : ℤ) = g ^ 2 + h ^ 2) ∨
            ((m : ℤ) = g ^ 2 + h ^ 2 ∧ (n : ℤ) = 4 * g * h)))) →
    (¬ ∃ g h : ℤ,
        ((((m : ℤ) ^ 2 = (g ^ 3 - 3 * g * h ^ 2) ^ 2 ∧ (n : ℤ) ^ 2 = (3 * g ^ 2 * h - h ^ 3) ^ 2) ∨
          ((m : ℤ) ^ 2 = (3 * g ^ 2 * h - h ^ 3) ^ 2 ∧ (n : ℤ) ^ 2 = (g ^ 3 - 3 * g * h ^ 2) ^ 2)) ∧
          (((a : ℤ) = 4 * g * h ∧ (b : ℤ) = g ^ 2 + h ^ 2) ∨
            ((a : ℤ) = g ^ 2 + h ^ 2 ∧ (b : ℤ) = 4 * g * h)))) →
    ∀ r : ℕ,
      ((w a b * u m n) / Nat.gcd (w a b * u m n) (u a b * v m n)) ^ 2 +
        ((u a b * v m n) / Nat.gcd (w a b * u m n) (u a b * v m n)) ^ 2 ≠ r ^ 2

theorem main : H1 → H2 → OMA.R_arxiv_2605_00573_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 a b m n hlo
  by_cases h : a ≤ 1200
  · exact h1 a b m n hlo h
  · exact h2 a b m n (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2605_00573_R1_H1_R1_H2_R1_H2_R1_H2_R1
