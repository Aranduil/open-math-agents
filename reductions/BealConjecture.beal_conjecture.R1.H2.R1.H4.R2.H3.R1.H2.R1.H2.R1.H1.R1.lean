import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R2_H3_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at A = 450.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R2_H3_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ A B C q : ℕ, 300 < A → A ≤ 450 → A ≠ 0 → B ≠ 0 → 7 ≤ C → q.Prime → 5 ≤ q →
    A.Coprime B → A.Coprime C → B.Coprime C →
    C % 2 = 1 → C ^ 4 % 16 = 1 →
    ((4 ∣ A ∧ 64 ∣ A ^ 3 ∧ B % 16 = 1 ∧ B % 32 = C ^ 4 % 32) ∨
      (2 ∣ B ∧ 32 ∣ B ^ q ∧ A % 16 = 1 ∧ A % 32 = C ^ 4 % 32)) →
    ((3 ∣ C ∧ (A + B) % 3 = 0 ∧ 81 ∣ A ^ 3 + B ^ q ∧
        ((A % 3 = 1 ∧ B % 9 = 8) ∨ (A % 3 = 2 ∧ B % 9 = 1))) ∨
      (¬ 3 ∣ C ∧ (A + B) % 3 = 1)) →
    (q = 5 → (5 ∣ C ∧ (A ^ 3 + B) % 5 = 0 ∧ 625 ∣ A ^ 3 + B ^ 5) ∨
      (¬ 5 ∣ C ∧ (A ^ 3 + B) % 5 = 1)) →
    A ^ 3 + B ^ q ≠ C ^ 4

def H2 : Prop :=
  ∀ A B C q : ℕ, 450 < A → A ≤ 600 → A ≠ 0 → B ≠ 0 → 7 ≤ C → q.Prime → 5 ≤ q →
    A.Coprime B → A.Coprime C → B.Coprime C →
    C % 2 = 1 → C ^ 4 % 16 = 1 →
    ((4 ∣ A ∧ 64 ∣ A ^ 3 ∧ B % 16 = 1 ∧ B % 32 = C ^ 4 % 32) ∨
      (2 ∣ B ∧ 32 ∣ B ^ q ∧ A % 16 = 1 ∧ A % 32 = C ^ 4 % 32)) →
    ((3 ∣ C ∧ (A + B) % 3 = 0 ∧ 81 ∣ A ^ 3 + B ^ q ∧
        ((A % 3 = 1 ∧ B % 9 = 8) ∨ (A % 3 = 2 ∧ B % 9 = 1))) ∨
      (¬ 3 ∣ C ∧ (A + B) % 3 = 1)) →
    (q = 5 → (5 ∣ C ∧ (A ^ 3 + B) % 5 = 0 ∧ 625 ∣ A ^ 3 + B ^ 5) ∨
      (¬ 5 ∣ C ∧ (A ^ 3 + B) % 5 = 1)) →
    A ^ 3 + B ^ q ≠ C ^ 4

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R2_H3_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 A B C q hlo hhi
  by_cases h : A ≤ 450
  · exact h1 A B C q hlo h
  · exact h2 A B C q (Nat.lt_of_not_ge h) hhi

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R2_H3_R1_H2_R1_H2_R1_H1_R1
