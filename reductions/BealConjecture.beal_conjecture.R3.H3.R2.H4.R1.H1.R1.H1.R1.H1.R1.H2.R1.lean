import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1_H1_R1_H1_R1_H1_R1

/-!
Refine H2 at u = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ u v r s t : ℕ, 150 < u → u ≤ 300 → u ≤ 300 → 0 < v → v < u → u.Coprime v → r.Prime → 7 ≤ r →
    ¬ 5 ∣ u + v → ¬ 5 ∣ s → ¬ 5 ∣ t → u + v = s ^ r →
    3 ≤ s → 61 ≤ t → t % 10 = 1 → t % 2 = 1 →
    u.Coprime s → v.Coprime s → s.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ t → 10 ∣ q - 1) →
    t < s ^ 4 → (s ^ 4) ^ r ≤ 16 * t ^ r →
    4 * t ^ r + s ^ (4 * r) = 5 * (u ^ 2 + v ^ 2) ^ 2 →
    (2 ∣ s → t % 40 = 21) →
    (3 ∣ s → t % 30 = 11) →
    (u ^ 5 + v ^ 5) / (u + v) ≠ t ^ r

def H2 : Prop :=
  ∀ u v r s t : ℕ, 300 < u → u ≤ 300 → 0 < v → v < u → u.Coprime v → r.Prime → 7 ≤ r →
    ¬ 5 ∣ u + v → ¬ 5 ∣ s → ¬ 5 ∣ t → u + v = s ^ r →
    3 ≤ s → 61 ≤ t → t % 10 = 1 → t % 2 = 1 →
    u.Coprime s → v.Coprime s → s.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ t → 10 ∣ q - 1) →
    t < s ^ 4 → (s ^ 4) ^ r ≤ 16 * t ^ r →
    4 * t ^ r + s ^ (4 * r) = 5 * (u ^ 2 + v ^ 2) ^ 2 →
    (2 ∣ s → t % 40 = 21) →
    (3 ∣ s → t % 30 = 11) →
    (u ^ 5 + v ^ 5) / (u + v) ≠ t ^ r

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 u v r s t hlo
  by_cases h : u ≤ 300
  · exact h1 u v r s t hlo h
  · exact h2 u v r s t (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
