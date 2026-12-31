import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at A = 1200.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ A B C p : ℕ, 600 < A → A ≤ 1200 → A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < p → p.Prime →
    A.Coprime B → A % 2 = 0 → B % 2 = 1 → A^4 + B^4 ≠ C^p

def H2 : Prop :=
  ∀ A B C p : ℕ, 1200 < A → A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < p → p.Prime →
    A.Coprime B → A % 2 = 0 → B % 2 = 1 → A^4 + B^4 ≠ C^p

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 A B C p hlo
  by_cases h : A ≤ 1200
  · exact h1 A B C p hlo h
  · exact h2 A B C p (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
