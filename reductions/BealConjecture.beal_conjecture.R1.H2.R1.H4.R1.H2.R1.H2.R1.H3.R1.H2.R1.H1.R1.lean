import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1

/-!
Bisect H1 band (300, 600] at A = 450.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ A B C p q : ℕ, 300 < A → A ≤ 450 → 0 < A → 0 < B → 7 ≤ C → (5 ≤ p → 11 ≤ C) → p.Prime → q.Prime →
    3 ≤ p → p < q → 7 ≤ q →
    A.Coprime B → A.Coprime C → B.Coprime C →
    C % 2 = 1 → C ^ 4 % 16 = 1 →
    ((2 ∣ A ∧ B % 2 = 1 ∧ B % 8 = 1 ∧
        ((32 ∣ A ^ p ∧ (p = 3 → 4 ∣ A ∧ 64 ∣ A ^ 3) ∧ B % 16 = 1 ∧ B % 32 = C ^ 4 % 32) ∨
          (p = 3 ∧ A % 4 = 2 ∧ B % 16 = 9))) ∨
      (2 ∣ B ∧ A % 2 = 1 ∧ A % 8 = 1 ∧ 128 ∣ B ^ q ∧ A % 16 = 1 ∧ A % 32 = C ^ 4 % 32)) →
    ((3 ∣ C ∧ (A + B) % 3 = 0 ∧ 81 ∣ A ^ p + B ^ q ∧
        (p = 3 → (A % 3 = 1 ∧ B % 9 = 8) ∨ (A % 3 = 2 ∧ B % 9 = 1))) ∨
      (¬ 3 ∣ C ∧ (A + B) % 3 = 1)) →
    A ^ p + B ^ q ≠ C ^ 4

def H2 : Prop :=
  ∀ A B C p q : ℕ, 450 < A → A ≤ 600 → 0 < A → 0 < B → 7 ≤ C → (5 ≤ p → 11 ≤ C) → p.Prime → q.Prime →
    3 ≤ p → p < q → 7 ≤ q →
    A.Coprime B → A.Coprime C → B.Coprime C →
    C % 2 = 1 → C ^ 4 % 16 = 1 →
    ((2 ∣ A ∧ B % 2 = 1 ∧ B % 8 = 1 ∧
        ((32 ∣ A ^ p ∧ (p = 3 → 4 ∣ A ∧ 64 ∣ A ^ 3) ∧ B % 16 = 1 ∧ B % 32 = C ^ 4 % 32) ∨
          (p = 3 ∧ A % 4 = 2 ∧ B % 16 = 9))) ∨
      (2 ∣ B ∧ A % 2 = 1 ∧ A % 8 = 1 ∧ 128 ∣ B ^ q ∧ A % 16 = 1 ∧ A % 32 = C ^ 4 % 32)) →
    ((3 ∣ C ∧ (A + B) % 3 = 0 ∧ 81 ∣ A ^ p + B ^ q ∧
        (p = 3 → (A % 3 = 1 ∧ B % 9 = 8) ∨ (A % 3 = 2 ∧ B % 9 = 1))) ∨
      (¬ 3 ∣ C ∧ (A + B) % 3 = 1)) →
    A ^ p + B ^ q ≠ C ^ 4

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 A B C p q hlo hhi
  by_cases h : A ≤ 450
  · exact h1 A B C p q hlo h
  · exact h2 A B C p q (Nat.lt_of_not_ge h) hhi

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
