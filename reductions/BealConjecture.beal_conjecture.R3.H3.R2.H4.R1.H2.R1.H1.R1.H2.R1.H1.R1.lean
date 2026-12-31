import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1_H2_R1_H1_R1_H2_R1

/-!
Bisect H1 band (300, 600] at u = 450.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ u v r s t : ℕ, 300 < u → u ≤ 450 → 0 < v → v < u → u.Coprime v → r.Prime → 11 ≤ r →
    ¬ 7 ∣ u + v → ¬ 7 ∣ s → ¬ 7 ∣ t → u + v = s ^ r →
    3 ≤ s → 29 ≤ t → t % 14 = 1 → t % 2 = 1 →
    u.Coprime s → v.Coprime s → s.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ t → 14 ∣ q - 1) →
    t < s ^ 6 → (s ^ 6) ^ r ≤ 64 * t ^ r →
    4 * (t : ℤ) ^ r =
      ((s : ℤ) ^ r * (2 * (u : ℤ) ^ 2 - 3 * (u : ℤ) * (v : ℤ) + 2 * (v : ℤ) ^ 2)) ^ 2 +
      7 * ((u : ℤ) * (v : ℤ) * ((u : ℤ) - (v : ℤ))) ^ 2 →
    (2 ∣ s → 2048 ∣ u + v ∧ t % 56 = 15 ∧ 71 ≤ t) →
    (3 ∣ s → t % 42 = 1) →
    (u ^ 7 + v ^ 7) / (u + v) ≠ t ^ r

def H2 : Prop :=
  ∀ u v r s t : ℕ, 450 < u → u ≤ 600 → 0 < v → v < u → u.Coprime v → r.Prime → 11 ≤ r →
    ¬ 7 ∣ u + v → ¬ 7 ∣ s → ¬ 7 ∣ t → u + v = s ^ r →
    3 ≤ s → 29 ≤ t → t % 14 = 1 → t % 2 = 1 →
    u.Coprime s → v.Coprime s → s.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ t → 14 ∣ q - 1) →
    t < s ^ 6 → (s ^ 6) ^ r ≤ 64 * t ^ r →
    4 * (t : ℤ) ^ r =
      ((s : ℤ) ^ r * (2 * (u : ℤ) ^ 2 - 3 * (u : ℤ) * (v : ℤ) + 2 * (v : ℤ) ^ 2)) ^ 2 +
      7 * ((u : ℤ) * (v : ℤ) * ((u : ℤ) - (v : ℤ))) ^ 2 →
    (2 ∣ s → 2048 ∣ u + v ∧ t % 56 = 15 ∧ 71 ≤ t) →
    (3 ∣ s → t % 42 = 1) →
    (u ^ 7 + v ^ 7) / (u + v) ≠ t ^ r

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 u v r s t hlo hhi
  by_cases h : u ≤ 450
  · exact h1 u v r s t hlo h
  · exact h2 u v r s t (Nat.lt_of_not_ge h) hhi

end OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
