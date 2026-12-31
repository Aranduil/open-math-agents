import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R2_H1_R1_H3_R1_H2_R1

/-!
Bisect H1 band (300, 600] at A = 450.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R2_H1_R1_H3_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ A B C p u v : ℕ, 300 < A → A ≤ 450 → 0 < A → A < B → 2 ≤ C →
    p.Prime → 5 ≤ p →
    A.Coprime B → A.Coprime C → B.Coprime C →
    ¬ p ∣ C → 2 ≤ u → 2 * p + 1 ≤ v → u * v = C → u.Coprime v →
    Odd v → ¬ p ∣ v → (∀ r : ℕ, r.Prime → r ∣ v → r % (2 * p) = 1) → v % (2 * p) = 1 →
    ((3 ∣ C ∧ (A + B) % 3 = 0) ∨ (¬ 3 ∣ C ∧ (A + B) % 3 = 1)) →
    A + B = u ^ 4 →
    (∑ k ∈ Finset.range p, (A : ℤ) ^ k * (-(B : ℤ)) ^ (p - 1 - k)) = (v : ℤ) ^ 4 →
    (2 ∣ C → 16 ∣ A + B ∧ 2 ∣ u) →
    (¬ 2 ∣ C → Odd u) →
    A ^ p + B ^ p ≠ C ^ 4

def H2 : Prop :=
  ∀ A B C p u v : ℕ, 450 < A → A ≤ 600 → 0 < A → A < B → 2 ≤ C →
    p.Prime → 5 ≤ p →
    A.Coprime B → A.Coprime C → B.Coprime C →
    ¬ p ∣ C → 2 ≤ u → 2 * p + 1 ≤ v → u * v = C → u.Coprime v →
    Odd v → ¬ p ∣ v → (∀ r : ℕ, r.Prime → r ∣ v → r % (2 * p) = 1) → v % (2 * p) = 1 →
    ((3 ∣ C ∧ (A + B) % 3 = 0) ∨ (¬ 3 ∣ C ∧ (A + B) % 3 = 1)) →
    A + B = u ^ 4 →
    (∑ k ∈ Finset.range p, (A : ℤ) ^ k * (-(B : ℤ)) ^ (p - 1 - k)) = (v : ℤ) ^ 4 →
    (2 ∣ C → 16 ∣ A + B ∧ 2 ∣ u) →
    (¬ 2 ∣ C → Odd u) →
    A ^ p + B ^ p ≠ C ^ 4

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R2_H1_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 A B C p u v hlo hhi
  by_cases h : A ≤ 450
  · exact h1 A B C p u v hlo h
  · exact h2 A B C p u v (Nat.lt_of_not_ge h) hhi

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R2_H1_R1_H3_R1_H2_R1_H1_R1
