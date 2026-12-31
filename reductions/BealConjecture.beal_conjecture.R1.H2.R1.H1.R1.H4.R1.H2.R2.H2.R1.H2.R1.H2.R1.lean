import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1_H4_R1_H2_R2_H2_R1_H2_R1

/-!
Refine H2 at A = 1200.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1_H4_R1_H2_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ A B C p : ℕ, 600 < A → A ≤ 1200 → 0 < A → 0 < B → 0 < C → 7 ≤ p → p.Prime → p % 4 = 3 →
    A.Coprime B → A.Coprime C → B.Coprime C → 2 ∣ A → B % 2 = 1 →
    ¬ 5 ∣ A * B → C % 80 = 33 → 113 ≤ C → ¬ 13 ∣ C →
    (∀ q : ℕ, q.Prime → q ∣ C → 17 ≤ q ∧ q % 8 = 1) →
    A ^ 4 + B ^ 4 ≠ C ^ p

def H2 : Prop :=
  ∀ A B C p : ℕ, 1200 < A → 0 < A → 0 < B → 0 < C → 7 ≤ p → p.Prime → p % 4 = 3 →
    A.Coprime B → A.Coprime C → B.Coprime C → 2 ∣ A → B % 2 = 1 →
    ¬ 5 ∣ A * B → C % 80 = 33 → 113 ≤ C → ¬ 13 ∣ C →
    (∀ q : ℕ, q.Prime → q ∣ C → 17 ≤ q ∧ q % 8 = 1) →
    A ^ 4 + B ^ 4 ≠ C ^ p

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1_H4_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 A B C p hlo
  by_cases h : A ≤ 1200
  · exact h1 A B C p hlo h
  · exact h2 A B C p (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1_H4_R1_H2_R2_H2_R1_H2_R1_H2_R1
