import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H3_R2_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at u = 450.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H3_R2_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ u d p t a z : ℕ, 300 < u → u ≤ 450 → u % 2 = 1 → d % 8 = 7 → 7 ≤ d → u.Coprime d →
    p.Prime → 17 ≤ p → p % 8 = 1 → 5 ≤ t → t % 2 = 1 →
    0 < a → 0 < z → a % 2 = 1 → z % 2 = 1 → a.Coprime d → z.Coprime d →
    d + p * a ^ 2 = 2 ^ t → u = p * a * z →
    ¬ 3 ∣ d → ¬ 5 ∣ d → ¬ 11 ∣ d → ¬ 13 ∣ d → ¬ 19 ∣ d → ¬ 29 ∣ d →
    (∀ q : ℕ, q.Prime → q ∣ d → ∃ x : ZMod q, x ^ 2 = 2) →
    ((3 ∣ u ∧ d % 24 = 23) ∨ (¬ 3 ∣ u ∧ d % 24 = 7)) →
    ((d % 16 = 7 ∧ (u % 8 = 3 ∨ u % 8 = 5)) ∨ (d % 16 = 15 ∧ (u % 8 = 1 ∨ u % 8 = 7))) →
    u ^ 2 + d ^ p ≠ 2 ^ (p * t)

def H2 : Prop :=
  ∀ u d p t a z : ℕ, 450 < u → u ≤ 600 → u % 2 = 1 → d % 8 = 7 → 7 ≤ d → u.Coprime d →
    p.Prime → 17 ≤ p → p % 8 = 1 → 5 ≤ t → t % 2 = 1 →
    0 < a → 0 < z → a % 2 = 1 → z % 2 = 1 → a.Coprime d → z.Coprime d →
    d + p * a ^ 2 = 2 ^ t → u = p * a * z →
    ¬ 3 ∣ d → ¬ 5 ∣ d → ¬ 11 ∣ d → ¬ 13 ∣ d → ¬ 19 ∣ d → ¬ 29 ∣ d →
    (∀ q : ℕ, q.Prime → q ∣ d → ∃ x : ZMod q, x ^ 2 = 2) →
    ((3 ∣ u ∧ d % 24 = 23) ∨ (¬ 3 ∣ u ∧ d % 24 = 7)) →
    ((d % 16 = 7 ∧ (u % 8 = 3 ∨ u % 8 = 5)) ∨ (d % 16 = 15 ∧ (u % 8 = 1 ∨ u % 8 = 7))) →
    u ^ 2 + d ^ p ≠ 2 ^ (p * t)

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H3_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 u d p t a z hlo hhi
  by_cases h : u ≤ 450
  · exact h1 u d p t a z hlo h
  · exact h2 u d p t a z (Nat.lt_of_not_ge h) hhi

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H3_R2_H2_R1_H2_R1_H1_R1
