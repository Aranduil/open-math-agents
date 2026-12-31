import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1

/-!
Bisect H1 band (300, 600] at p = 450.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ p a b t : ℕ, 300 < p → p ≤ 450 → ∀ u v : ℤ,
    p.Prime → 11 ≤ p → 0 < a → 7 ≤ b → 0 < t → t ≠ a ^ p →
    a.Coprime b → t.Coprime b → ¬ 3 ∣ a → ¬ 3 ∣ b → b % 6 = 1 → Odd b →
    (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) →
    IsCoprime u v → u ^ 2 - u * v + v ^ 2 = (b : ℤ) →
    4 * (b : ℤ) = (2 * u - v) ^ 2 + 3 * v ^ 2 →
    ¬ (3 : ℤ) ∣ u + v → ¬ (3 : ℤ) ∣ 2 * u - v →
    2 * u - v ≠ 0 → v ≠ 0 → v % 2 = (a : ℤ) % 2 →
    (a : ℤ) ^ (2 * p) + 3 * (t : ℤ) ^ 2 = 4 * (b : ℤ) ^ p →
    (∃ Q : ℤ, (a : ℤ) ^ p = (2 * u - v) * Q ∧ Odd Q ∧
      (∀ q : ℕ, q.Prime → (q : ℤ) ∣ 2 * u - v → (q : ℤ) ∣ Q → q = p) ∧
      (∀ q : ℕ, q.Prime → (q : ℤ) ∣ Q → q ≠ p → q % (6 * p) = 1 ∨ q % (6 * p) = 6 * p - 1)) →
    (Even a → (2 ^ p : ℤ) ∣ 2 * u - v ∧ (2048 : ℤ) ∣ 2 * u - v ∧ b % 24 = 19 ∧ 1048579 ≤ b) →
    (p ∣ a → ((p : ℤ) ^ (p - 1)) ∣ 2 * u - v) →
    (⟨2 * u - v, v⟩ : Zsqrtd (-3)) ^ p ≠ ⟨2 ^ (p - 1) * (a : ℤ) ^ p, 2 ^ (p - 1) * (t : ℤ)⟩

def H2 : Prop :=
  ∀ p a b t : ℕ, 450 < p → p ≤ 600 → ∀ u v : ℤ,
    p.Prime → 11 ≤ p → 0 < a → 7 ≤ b → 0 < t → t ≠ a ^ p →
    a.Coprime b → t.Coprime b → ¬ 3 ∣ a → ¬ 3 ∣ b → b % 6 = 1 → Odd b →
    (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) →
    IsCoprime u v → u ^ 2 - u * v + v ^ 2 = (b : ℤ) →
    4 * (b : ℤ) = (2 * u - v) ^ 2 + 3 * v ^ 2 →
    ¬ (3 : ℤ) ∣ u + v → ¬ (3 : ℤ) ∣ 2 * u - v →
    2 * u - v ≠ 0 → v ≠ 0 → v % 2 = (a : ℤ) % 2 →
    (a : ℤ) ^ (2 * p) + 3 * (t : ℤ) ^ 2 = 4 * (b : ℤ) ^ p →
    (∃ Q : ℤ, (a : ℤ) ^ p = (2 * u - v) * Q ∧ Odd Q ∧
      (∀ q : ℕ, q.Prime → (q : ℤ) ∣ 2 * u - v → (q : ℤ) ∣ Q → q = p) ∧
      (∀ q : ℕ, q.Prime → (q : ℤ) ∣ Q → q ≠ p → q % (6 * p) = 1 ∨ q % (6 * p) = 6 * p - 1)) →
    (Even a → (2 ^ p : ℤ) ∣ 2 * u - v ∧ (2048 : ℤ) ∣ 2 * u - v ∧ b % 24 = 19 ∧ 1048579 ≤ b) →
    (p ∣ a → ((p : ℤ) ^ (p - 1)) ∣ 2 * u - v) →
    (⟨2 * u - v, v⟩ : Zsqrtd (-3)) ^ p ≠ ⟨2 ^ (p - 1) * (a : ℤ) ^ p, 2 ^ (p - 1) * (t : ℤ)⟩

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro h1 h2 p a b t hlo hhi
  by_cases h : p ≤ 450
  · exact h1 p a b t hlo h
  · exact h2 p a b t (Nat.lt_of_not_ge h) hhi

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1
