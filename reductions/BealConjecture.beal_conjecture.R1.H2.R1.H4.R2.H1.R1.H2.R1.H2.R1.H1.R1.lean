import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R2_H1_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at A = 450.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R2_H1_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ A B C u v : ℕ, 300 < A → A ≤ 450 → 0 < A → A < B → 21 ≤ C →
    A.Coprime B → A.Coprime C → B.Coprime C →
    3 ∣ C → (A + B) % 3 = 0 →
    1 ≤ u → 7 ≤ v → 3 * u * v = C → u.Coprime v →
    Odd v → ¬ 3 ∣ v → (∀ r : ℕ, r.Prime → r ∣ v → r % 6 = 1) → v % 6 = 1 →
    A + B = 27 * u ^ 4 →
    (A : ℤ) ^ 2 - (A : ℤ) * (B : ℤ) + (B : ℤ) ^ 2 = 3 * (v : ℤ) ^ 4 →
    4 * (v : ℤ) ^ 4 = 243 * (u : ℤ) ^ 8 + ((B : ℤ) - (A : ℤ)) ^ 2 →
    (2 ∣ C → 16 ∣ A + B ∧ 2 ∣ u) →
    (¬ 2 ∣ C → Odd u) →
    A ^ 3 + B ^ 3 ≠ C ^ 4

def H2 : Prop :=
  ∀ A B C u v : ℕ, 450 < A → A ≤ 600 → 0 < A → A < B → 21 ≤ C →
    A.Coprime B → A.Coprime C → B.Coprime C →
    3 ∣ C → (A + B) % 3 = 0 →
    1 ≤ u → 7 ≤ v → 3 * u * v = C → u.Coprime v →
    Odd v → ¬ 3 ∣ v → (∀ r : ℕ, r.Prime → r ∣ v → r % 6 = 1) → v % 6 = 1 →
    A + B = 27 * u ^ 4 →
    (A : ℤ) ^ 2 - (A : ℤ) * (B : ℤ) + (B : ℤ) ^ 2 = 3 * (v : ℤ) ^ 4 →
    4 * (v : ℤ) ^ 4 = 243 * (u : ℤ) ^ 8 + ((B : ℤ) - (A : ℤ)) ^ 2 →
    (2 ∣ C → 16 ∣ A + B ∧ 2 ∣ u) →
    (¬ 2 ∣ C → Odd u) →
    A ^ 3 + B ^ 3 ≠ C ^ 4

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 A B C u v hlo hhi
  by_cases h : A ≤ 450
  · exact h1 A B C u v hlo h
  · exact h2 A B C u v (Nat.lt_of_not_ge h) hhi

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R2_H1_R1_H2_R1_H2_R1_H1_R1
