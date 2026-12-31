import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at A = 1200.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ A B C p : ℕ, 600 < A → A ≤ 1200 → A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < p → p.Prime →
    Nat.gcd A B = 1 → (A.Coprime C ∧ B.Coprime C) →
    (2 ≤ C ∧ 2 ≤ max A B) →
    ((Even A ∧ Odd B ∧ Odd C) ∨ (Odd A ∧ Even B ∧ Odd C) ∨ (Odd A ∧ Odd B ∧ Even C)) →
    (Even A → B % 16 = C % 16) →
    (Even B → C % 8 = 1 ∧ (5 ≤ p → C % 16 = 1)) →
    (Even C → B % 8 = 7 ∧ (5 ≤ p → B % 16 = 15)) →
    A ^ 4 + B ^ p ≠ C ^ p

def H2 : Prop :=
  ∀ A B C p : ℕ, 1200 < A → A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < p → p.Prime →
    Nat.gcd A B = 1 → (A.Coprime C ∧ B.Coprime C) →
    (2 ≤ C ∧ 2 ≤ max A B) →
    ((Even A ∧ Odd B ∧ Odd C) ∨ (Odd A ∧ Even B ∧ Odd C) ∨ (Odd A ∧ Odd B ∧ Even C)) →
    (Even A → B % 16 = C % 16) →
    (Even B → C % 8 = 1 ∧ (5 ≤ p → C % 16 = 1)) →
    (Even C → B % 8 = 7 ∧ (5 ≤ p → B % 16 = 15)) →
    A ^ 4 + B ^ p ≠ C ^ p

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 A B C p hlo
  by_cases h : A ≤ 1200
  · exact h1 A B C p hlo h
  · exact h2 A B C p (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
