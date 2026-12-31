import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1

/-!
Bisect H1 at A = 150.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ A B C p u v : ℕ, A ≤ 150 → 0 < A → A < B → 14 ≤ C → p.Prime → 3 ≤ p →
    A.Coprime B → A.Coprime C → B.Coprime C →
    ((3 ∣ C ∧ (A + B) % 3 = 0) ∨ (¬ 3 ∣ C ∧ (A + B) % 3 = 1)) →
    u.Coprime v → Odd v → ¬ p ∣ v → 2 * p + 1 ≤ v →
    (∀ r : ℕ, r.Prime → r ∣ v → r % (2 * p) = 1) → v % (2 * p) = 1 →
    (2 ∣ C → 16 ∣ A + B ∧ 2 ∣ u) →
    (¬ 2 ∣ C → Odd u) →
    ((¬ p ∣ C ∧ 2 ≤ u ∧ u * v = C ∧ A + B = u ^ 4 ∧
        (∑ k ∈ Finset.range p, (A : ℤ) ^ k * (-(B : ℤ)) ^ (p - 1 - k)) = (v : ℤ) ^ 4 ∧
        (2 ∣ C → p % 16 = 1)) ∨
      (p ∣ C ∧ 1 ≤ u ∧ p * u * v = C ∧ A + B = p ^ 3 * u ^ 4 ∧
        (∑ k ∈ Finset.range p, (A : ℤ) ^ k * (-(B : ℤ)) ^ (p - 1 - k)) = (p : ℤ) * (v : ℤ) ^ 4)) →
    A ^ p + B ^ p ≠ C ^ 4

def H2 : Prop :=
  ∀ A B C p u v : ℕ, 150 < A → A ≤ 300 → 0 < A → A < B → 14 ≤ C → p.Prime → 3 ≤ p →
    A.Coprime B → A.Coprime C → B.Coprime C →
    ((3 ∣ C ∧ (A + B) % 3 = 0) ∨ (¬ 3 ∣ C ∧ (A + B) % 3 = 1)) →
    u.Coprime v → Odd v → ¬ p ∣ v → 2 * p + 1 ≤ v →
    (∀ r : ℕ, r.Prime → r ∣ v → r % (2 * p) = 1) → v % (2 * p) = 1 →
    (2 ∣ C → 16 ∣ A + B ∧ 2 ∣ u) →
    (¬ 2 ∣ C → Odd u) →
    ((¬ p ∣ C ∧ 2 ≤ u ∧ u * v = C ∧ A + B = u ^ 4 ∧
        (∑ k ∈ Finset.range p, (A : ℤ) ^ k * (-(B : ℤ)) ^ (p - 1 - k)) = (v : ℤ) ^ 4 ∧
        (2 ∣ C → p % 16 = 1)) ∨
      (p ∣ C ∧ 1 ≤ u ∧ p * u * v = C ∧ A + B = p ^ 3 * u ^ 4 ∧
        (∑ k ∈ Finset.range p, (A : ℤ) ^ k * (-(B : ℤ)) ^ (p - 1 - k)) = (p : ℤ) * (v : ℤ) ^ 4)) →
    A ^ p + B ^ p ≠ C ^ 4

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 A B C p u v hhi
  by_cases h : A ≤ 150
  · exact h1 A B C p u v h
  · exact h2 A B C p u v (Nat.lt_of_not_ge h) hhi

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
