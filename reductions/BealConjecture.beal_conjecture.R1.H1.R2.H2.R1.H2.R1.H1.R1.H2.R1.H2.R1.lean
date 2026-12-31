import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at u = 1200.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ u v s t : ℕ, 600 < u → u ≤ 1200 → 0 < v → v < u → u.Coprime v →
    ¬ 5 ∣ u → ¬ 5 ∣ v → 3 ≤ s → 1381 ≤ t → Odd t → t % 10 = 1 →
    s.Coprime t → u.Coprime s → v.Coprime s → ¬ 5 ∣ t →
    (∀ q : ℕ, q.Prime → q ∣ t → 10 ∣ q - 1) →
    t ^ 3 < 78125 * s ^ 12 → 78125 * s ^ 12 ≤ 16 * t ^ 3 →
    u + v = 25 * s ^ 3 →
    4 * t ^ 3 + 78125 * s ^ 12 = (u ^ 2 + v ^ 2) ^ 2 →
    (Even s → t % 40 = 1) →
    (3 ∣ s → t % 30 = 1) →
    (25 : ℤ) ∣ (t : ℤ) ^ 3 - (v : ℤ) ^ 4 →
    (u ^ 5 + v ^ 5) / (u + v) ≠ 5 * t ^ 3

def H2 : Prop :=
  ∀ u v s t : ℕ, 1200 < u → 0 < v → v < u → u.Coprime v →
    ¬ 5 ∣ u → ¬ 5 ∣ v → 3 ≤ s → 1381 ≤ t → Odd t → t % 10 = 1 →
    s.Coprime t → u.Coprime s → v.Coprime s → ¬ 5 ∣ t →
    (∀ q : ℕ, q.Prime → q ∣ t → 10 ∣ q - 1) →
    t ^ 3 < 78125 * s ^ 12 → 78125 * s ^ 12 ≤ 16 * t ^ 3 →
    u + v = 25 * s ^ 3 →
    4 * t ^ 3 + 78125 * s ^ 12 = (u ^ 2 + v ^ 2) ^ 2 →
    (Even s → t % 40 = 1) →
    (3 ∣ s → t % 30 = 1) →
    (25 : ℤ) ∣ (t : ℤ) ^ 3 - (v : ℤ) ^ 4 →
    (u ^ 5 + v ^ 5) / (u + v) ≠ 5 * t ^ 3

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 u v s t hlo
  by_cases h : u ≤ 1200
  · exact h1 u v s t hlo h
  · exact h2 u v s t (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
