import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1_H4_R1_H1_R2_H1_R1_H1_R1

/-!
Bisect H1 at A = 75.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1_H4_R1_H1_R2_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ A B C : ℕ, A ≤ 75 → 0 < A → 0 < B → 0 < C →
    A.Coprime B → A.Coprime C → B.Coprime C → 2 ∣ A → B % 2 = 1 →
    17 ≤ C → C % 16 = 1 → ¬ 13 ∣ C →
    ((5 ∣ A * B ∧ C % 80 = 1 ∧ 241 ≤ C) ∨ (¬ 5 ∣ A * B ∧ C % 80 = 17)) →
    (∀ q : ℕ, q.Prime → q ∣ C → 17 ≤ q ∧ q % 8 = 1) →
    A ^ 4 + B ^ 4 ≠ C ^ 5

def H2 : Prop :=
  ∀ A B C : ℕ, 75 < A → A ≤ 150 → 0 < A → 0 < B → 0 < C →
    A.Coprime B → A.Coprime C → B.Coprime C → 2 ∣ A → B % 2 = 1 →
    17 ≤ C → C % 16 = 1 → ¬ 13 ∣ C →
    ((5 ∣ A * B ∧ C % 80 = 1 ∧ 241 ≤ C) ∨ (¬ 5 ∣ A * B ∧ C % 80 = 17)) →
    (∀ q : ℕ, q.Prime → q ∣ C → 17 ≤ q ∧ q % 8 = 1) →
    A ^ 4 + B ^ 4 ≠ C ^ 5

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1_H4_R1_H1_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 A B C hhi
  by_cases h : A ≤ 75
  · exact h1 A B C h
  · exact h2 A B C (Nat.lt_of_not_ge h) hhi

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1_H4_R1_H1_R2_H1_R1_H1_R1_H1_R1
