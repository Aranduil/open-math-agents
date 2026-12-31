import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at A = 450.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ A B C p : ℕ, 300 < A → A ≤ 450 → A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < p → p.Prime →
    A.Coprime B → A % 2 = 0 → B % 2 = 1 → A^4 + B^4 ≠ C^p

def H2 : Prop :=
  ∀ A B C p : ℕ, 450 < A → A ≤ 600 → A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < p → p.Prime →
    A.Coprime B → A % 2 = 0 → B % 2 = 1 → A^4 + B^4 ≠ C^p

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 A B C p hlo hhi
  by_cases h : A ≤ 450
  · exact h1 A B C p hlo h
  · exact h2 A B C p (Nat.lt_of_not_ge h) hhi

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
