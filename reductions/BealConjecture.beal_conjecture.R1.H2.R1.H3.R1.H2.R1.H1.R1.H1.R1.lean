import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1_H2_R1_H1_R1

/-!
Bisect H1 at A = 150.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ A B C p : ℕ, A ≤ 150 → A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < p → p.Prime →
    Nat.gcd A B = 1 → (A.Coprime C ∧ B.Coprime C) →
    (2 ≤ C ∧ 2 ≤ max A B) →
    ((Even A ∧ Odd B ∧ Odd C) ∨ (Odd A ∧ Even B ∧ Odd C) ∨ (Odd A ∧ Odd B ∧ Even C)) →
    (Even A → B % 16 = C % 16) →
    (Even B → C % 8 = 1 ∧ (5 ≤ p → C % 16 = 1)) →
    (Even C → B % 8 = 7 ∧ (5 ≤ p → B % 16 = 15)) →
    A ^ 4 + B ^ p ≠ C ^ p

def H2 : Prop :=
  ∀ A B C p : ℕ, 150 < A → A ≤ 300 → A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < p → p.Prime →
    Nat.gcd A B = 1 → (A.Coprime C ∧ B.Coprime C) →
    (2 ≤ C ∧ 2 ≤ max A B) →
    ((Even A ∧ Odd B ∧ Odd C) ∨ (Odd A ∧ Even B ∧ Odd C) ∨ (Odd A ∧ Odd B ∧ Even C)) →
    (Even A → B % 16 = C % 16) →
    (Even B → C % 8 = 1 ∧ (5 ≤ p → C % 16 = 1)) →
    (Even C → B % 8 = 7 ∧ (5 ≤ p → B % 16 = 15)) →
    A ^ 4 + B ^ p ≠ C ^ p

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 A B C p hhi
  by_cases h : A ≤ 150
  · exact h1 A B C p h
  · exact h2 A B C p (Nat.lt_of_not_ge h) hhi

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
