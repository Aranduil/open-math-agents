import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1

/-!
Bisect H1 band (300, 600] at p = 450.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ p a b t : ℕ, 300 < p → p ≤ 450 → ∀ u w : ℤ,
    p.Prime → 11 ≤ p → 0 < a → 290565367 ≤ b → 0 < t → t ≠ 3 ^ (p - 1) * a ^ p →
    a.Coprime b → t.Coprime b → ¬ 3 ∣ b → ¬ 3 ∣ t → b % 6 = 1 → Odd b →
    (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) →
    IsCoprime u w → ¬ (3 : ℤ) ∣ u → w ≠ 0 → w ∣ (a : ℤ) ^ p →
    (b : ℤ) = u ^ 2 - 3 ^ (p - 2) * u * w + 3 ^ (2 * p - 4) * w ^ 2 →
    3 ^ (2 * p - 3) * (a : ℤ) ^ (2 * p) + (t : ℤ) ^ 2 = 4 * (b : ℤ) ^ p →
    (∃ Q : ℤ, (a : ℤ) ^ p = w * Q ∧ Odd Q ∧ ¬ (3 : ℤ) ∣ Q ∧
      (∀ q : ℕ, q.Prime → (q : ℤ) ∣ w → (q : ℤ) ∣ Q → q = p) ∧
      (∀ q : ℕ, q.Prime → (q : ℤ) ∣ Q → q ≠ p → q % (6 * p) = 1 ∨ q % (6 * p) = 6 * p - 1)) →
    (Even a → (2 ^ p : ℤ) ∣ w ∧ (2048 : ℤ) ∣ w ∧ b % 24 = 1) →
    ((p : ℤ) ∣ w → ((p : ℤ) ^ (p - 1)) ∣ w) →
    (⟨2 * u - 3 ^ (p - 2) * w, 3 ^ (p - 2) * w⟩ : Zsqrtd (-3)) ^ p ≠
      ⟨2 ^ (p - 1) * (t : ℤ), 2 ^ (p - 1) * (3 ^ (p - 2) * (a : ℤ) ^ p)⟩

def H2 : Prop :=
  ∀ p a b t : ℕ, 450 < p → p ≤ 600 → ∀ u w : ℤ,
    p.Prime → 11 ≤ p → 0 < a → 290565367 ≤ b → 0 < t → t ≠ 3 ^ (p - 1) * a ^ p →
    a.Coprime b → t.Coprime b → ¬ 3 ∣ b → ¬ 3 ∣ t → b % 6 = 1 → Odd b →
    (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) →
    IsCoprime u w → ¬ (3 : ℤ) ∣ u → w ≠ 0 → w ∣ (a : ℤ) ^ p →
    (b : ℤ) = u ^ 2 - 3 ^ (p - 2) * u * w + 3 ^ (2 * p - 4) * w ^ 2 →
    3 ^ (2 * p - 3) * (a : ℤ) ^ (2 * p) + (t : ℤ) ^ 2 = 4 * (b : ℤ) ^ p →
    (∃ Q : ℤ, (a : ℤ) ^ p = w * Q ∧ Odd Q ∧ ¬ (3 : ℤ) ∣ Q ∧
      (∀ q : ℕ, q.Prime → (q : ℤ) ∣ w → (q : ℤ) ∣ Q → q = p) ∧
      (∀ q : ℕ, q.Prime → (q : ℤ) ∣ Q → q ≠ p → q % (6 * p) = 1 ∨ q % (6 * p) = 6 * p - 1)) →
    (Even a → (2 ^ p : ℤ) ∣ w ∧ (2048 : ℤ) ∣ w ∧ b % 24 = 1) →
    ((p : ℤ) ∣ w → ((p : ℤ) ^ (p - 1)) ∣ w) →
    (⟨2 * u - 3 ^ (p - 2) * w, 3 ^ (p - 2) * w⟩ : Zsqrtd (-3)) ^ p ≠
      ⟨2 ^ (p - 1) * (t : ℤ), 2 ^ (p - 1) * (3 ^ (p - 2) * (a : ℤ) ^ p)⟩

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 p a b t hlo hhi
  by_cases h : p ≤ 450
  · exact h1 p a b t hlo h
  · exact h2 p a b t (Nat.lt_of_not_ge h) hhi

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
