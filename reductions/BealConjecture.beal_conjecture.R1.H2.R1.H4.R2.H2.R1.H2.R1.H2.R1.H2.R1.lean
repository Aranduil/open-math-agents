import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R2_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at A = 1200.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R2_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ A B C q : ℕ, 600 < A → A ≤ 1200 → A ≠ 0 → B ≠ 0 → 8 ≤ C → q.Prime → 7 ≤ q →
    A.Coprime B → A.Coprime C → B.Coprime C →
    2 ∣ C → A % 2 = 1 → B % 2 = 1 → A % 8 + B % 8 = 8 → 8 ∣ A + B →
    16 ∣ A ^ 3 + B ^ q →
    (q % 4 = 3 → 16 ∣ A + B) →
    (q % 4 = 1 → ((A % 8 = 1 ∨ A % 8 = 7) → 16 ∣ A + B) ∧
      ((A % 8 = 3 ∨ A % 8 = 5) → (A + B) % 16 = 8)) →
    ((3 ∣ C ∧ (A + B) % 3 = 0 ∧ 81 ∣ A ^ 3 + B ^ q ∧
        ((A % 3 = 1 ∧ B % 9 = 8) ∨ (A % 3 = 2 ∧ B % 9 = 1))) ∨
      (¬ 3 ∣ C ∧ (A + B) % 3 = 1)) →
    A ^ 3 + B ^ q ≠ C ^ 4

def H2 : Prop :=
  ∀ A B C q : ℕ, 1200 < A → A ≠ 0 → B ≠ 0 → 8 ≤ C → q.Prime → 7 ≤ q →
    A.Coprime B → A.Coprime C → B.Coprime C →
    2 ∣ C → A % 2 = 1 → B % 2 = 1 → A % 8 + B % 8 = 8 → 8 ∣ A + B →
    16 ∣ A ^ 3 + B ^ q →
    (q % 4 = 3 → 16 ∣ A + B) →
    (q % 4 = 1 → ((A % 8 = 1 ∨ A % 8 = 7) → 16 ∣ A + B) ∧
      ((A % 8 = 3 ∨ A % 8 = 5) → (A + B) % 16 = 8)) →
    ((3 ∣ C ∧ (A + B) % 3 = 0 ∧ 81 ∣ A ^ 3 + B ^ q ∧
        ((A % 3 = 1 ∧ B % 9 = 8) ∨ (A % 3 = 2 ∧ B % 9 = 1))) ∨
      (¬ 3 ∣ C ∧ (A + B) % 3 = 1)) →
    A ^ 3 + B ^ q ≠ C ^ 4

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 A B C q hlo
  by_cases h : A ≤ 1200
  · exact h1 A B C q hlo h
  · exact h2 A B C q (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R2_H2_R1_H2_R1_H2_R1_H2_R1
