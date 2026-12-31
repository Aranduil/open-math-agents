import OMAReductions.R_arxiv_2605_00573_R1_H1_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at a = 450.
-/

namespace OMA.R_arxiv_2605_00573_R1_H1_R1_H2_R1_H2_R1_H1_R1

open OMA.S_arxiv_2605_00573

def H1 : Prop :=
  ∀ a b m n : ℕ, 300 < a → a ≤ 450 → IsMasterHit a b m n →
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
  ∀ a b m n : ℕ, 450 < a → a ≤ 600 → IsMasterHit a b m n →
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

theorem main : H1 → H2 → OMA.R_arxiv_2605_00573_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 a b m n hlo hhi
  by_cases h : a ≤ 450
  · exact h1 a b m n hlo h
  · exact h2 a b m n (Nat.lt_of_not_ge h) hhi

end OMA.R_arxiv_2605_00573_R1_H1_R1_H2_R1_H2_R1_H1_R1
