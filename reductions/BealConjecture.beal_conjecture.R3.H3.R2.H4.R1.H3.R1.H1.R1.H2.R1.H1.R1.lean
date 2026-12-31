import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1_H3_R1_H1_R1_H2_R1

/-!
Bisect H1 band (300, 600] at u = 450.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ u v p s t : ℕ, 300 < u → u ≤ 450 → 0 < v → v < u → u.Coprime v → p.Prime → 11 ≤ p →
    ¬ p ∣ u + v → ¬ p ∣ s → ¬ p ∣ t → u + v = s ^ 7 →
    2 ≤ s → 381 ≤ t → 2 * p + 1 ≤ t → t % (2 * p) = 1 → t % 2 = 1 →
    u.Coprime s → v.Coprime s → s.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) →
    t < s ^ (p - 1) → (s ^ (p - 1)) ^ 7 ≤ 2 ^ (p - 1) * t ^ 7 →
    (2 ∣ s → 128 ∣ u + v ∧ t % 8 = p % 8) →
    (3 ∣ s → t % 3 = p % 3) →
    (u ^ p + v ^ p) / (u + v) ≠ t ^ 7

def H2 : Prop :=
  ∀ u v p s t : ℕ, 450 < u → u ≤ 600 → 0 < v → v < u → u.Coprime v → p.Prime → 11 ≤ p →
    ¬ p ∣ u + v → ¬ p ∣ s → ¬ p ∣ t → u + v = s ^ 7 →
    2 ≤ s → 381 ≤ t → 2 * p + 1 ≤ t → t % (2 * p) = 1 → t % 2 = 1 →
    u.Coprime s → v.Coprime s → s.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) →
    t < s ^ (p - 1) → (s ^ (p - 1)) ^ 7 ≤ 2 ^ (p - 1) * t ^ 7 →
    (2 ∣ s → 128 ∣ u + v ∧ t % 8 = p % 8) →
    (3 ∣ s → t % 3 = p % 3) →
    (u ^ p + v ^ p) / (u + v) ≠ t ^ 7

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 u v p s t hlo hhi
  by_cases h : u ≤ 450
  · exact h1 u v p s t hlo h
  · exact h2 u v p s t (Nat.lt_of_not_ge h) hhi

end OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
