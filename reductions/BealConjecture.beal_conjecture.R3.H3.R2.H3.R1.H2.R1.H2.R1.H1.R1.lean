import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H3_R1_H2_R1_H2_R1

/-!
Bisect H1 at r = 150.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ r a b t : ℕ, r ≤ 150 → ∀ u v : ℤ,
    r.Prime → 7 ≤ r → 0 < a → 7 ≤ b → b % 6 = 1 → 0 < t →
    a.Coprime b → ¬ 3 ∣ a → ¬ 3 ∣ b →
    (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) →
    IsCoprime u v → u ^ 2 - u * v + v ^ 2 = (b : ℤ) →
    ¬ (3 : ℤ) ∣ u + v → ¬ (3 : ℤ) ∣ 2 * u - v →
    2 * u - v ≠ 0 → v ≠ 0 → v % 2 = (a : ℤ) % 2 →
    (2 * u - v) ∣ (a : ℤ) ^ r → v ∣ (t : ℤ) →
    (⟨2 * u - v, v⟩ : Zsqrtd (-3)) ^ r ≠ ⟨2 ^ (r - 1) * (a : ℤ) ^ r, 2 ^ (r - 1) * (t : ℤ)⟩

def H2 : Prop :=
  ∀ r a b t : ℕ, 150 < r → r ≤ 300 → ∀ u v : ℤ,
    r.Prime → 7 ≤ r → 0 < a → 7 ≤ b → b % 6 = 1 → 0 < t →
    a.Coprime b → ¬ 3 ∣ a → ¬ 3 ∣ b →
    (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) →
    IsCoprime u v → u ^ 2 - u * v + v ^ 2 = (b : ℤ) →
    ¬ (3 : ℤ) ∣ u + v → ¬ (3 : ℤ) ∣ 2 * u - v →
    2 * u - v ≠ 0 → v ≠ 0 → v % 2 = (a : ℤ) % 2 →
    (2 * u - v) ∣ (a : ℤ) ^ r → v ∣ (t : ℤ) →
    (⟨2 * u - v, v⟩ : Zsqrtd (-3)) ^ r ≠ ⟨2 ^ (r - 1) * (a : ℤ) ^ r, 2 ^ (r - 1) * (t : ℤ)⟩

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H3_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 r a b t hhi
  by_cases h : r ≤ 150
  · exact h1 r a b t h
  · exact h2 r a b t (Nat.lt_of_not_ge h) hhi

end OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1
