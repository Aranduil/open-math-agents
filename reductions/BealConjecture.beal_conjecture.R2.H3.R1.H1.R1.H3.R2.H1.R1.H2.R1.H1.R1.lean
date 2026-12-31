import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H3_R2_H1_R1_H2_R1

/-!
Bisect H1 band (300, 600] at u = 450.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H3_R2_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ u d p t a : ℕ, 300 < u → u ≤ 450 → u % 2 = 1 → d % 8 = 7 → 7 ≤ d → u.Coprime d →
    p.Prime → 37 ≤ p → 3 ≤ t → t % 2 = 1 →
    0 < a → a % 2 = 1 → a.Coprime d →
    d + a ^ 2 = 2 ^ t → 2 ^ t < ((p - 1).sqrt + 1) * 4 ^ (p / 2 + 1) →
    ¬ 3 ∣ d → ¬ 5 ∣ d → ¬ 11 ∣ d → ¬ 13 ∣ d → ¬ 19 ∣ d → ¬ 29 ∣ d →
    (∀ q : ℕ, q.Prime → q ∣ d → ∃ x : ZMod q, x ^ 2 = 2) →
    ((3 ∣ u ∧ d % 24 = 23) ∨ (¬ 3 ∣ u ∧ d % 24 = 7)) →
    ((d % 16 = 7 ∧ (u % 8 = 3 ∨ u % 8 = 5)) ∨ (d % 16 = 15 ∧ (u % 8 = 1 ∨ u % 8 = 7))) →
    u ^ 2 + d ^ p ≠ 2 ^ (p * t)

def H2 : Prop :=
  ∀ u d p t a : ℕ, 450 < u → u ≤ 600 → u % 2 = 1 → d % 8 = 7 → 7 ≤ d → u.Coprime d →
    p.Prime → 37 ≤ p → 3 ≤ t → t % 2 = 1 →
    0 < a → a % 2 = 1 → a.Coprime d →
    d + a ^ 2 = 2 ^ t → 2 ^ t < ((p - 1).sqrt + 1) * 4 ^ (p / 2 + 1) →
    ¬ 3 ∣ d → ¬ 5 ∣ d → ¬ 11 ∣ d → ¬ 13 ∣ d → ¬ 19 ∣ d → ¬ 29 ∣ d →
    (∀ q : ℕ, q.Prime → q ∣ d → ∃ x : ZMod q, x ^ 2 = 2) →
    ((3 ∣ u ∧ d % 24 = 23) ∨ (¬ 3 ∣ u ∧ d % 24 = 7)) →
    ((d % 16 = 7 ∧ (u % 8 = 3 ∨ u % 8 = 5)) ∨ (d % 16 = 15 ∧ (u % 8 = 1 ∨ u % 8 = 7))) →
    u ^ 2 + d ^ p ≠ 2 ^ (p * t)

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H3_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 u d p t a hlo hhi
  by_cases h : u ≤ 450
  · exact h1 u d p t a hlo h
  · exact h2 u d p t a (Nat.lt_of_not_ge h) hhi

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H3_R2_H1_R1_H2_R1_H1_R1
