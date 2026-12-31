import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H3_R2_H4_R1_H1_R1

/-!
Refine H2 at u = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H3_R2_H4_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ u d p k : ℕ, 150 < u → u ≤ 300 → u ≤ 300 → u % 2 = 1 → ¬ 3 ∣ u → d % 24 = 7 → 7 ≤ d → u.Coprime d →
    p.Prime → 7 ≤ p → 21 ≤ k → k % 2 = 1 → ¬ p ∣ k →
    ¬ 3 ∣ d → ¬ 5 ∣ d → ¬ 11 ∣ d → ¬ 13 ∣ d → ¬ 19 ∣ d → ¬ 29 ∣ d →
    (∀ q : ℕ, q.Prime → q ∣ d → ∃ x : ZMod q, x ^ 2 = 2) →
    ((d % 16 = 7 ∧ (u % 8 = 3 ∨ u % 8 = 5)) ∨ (d % 16 = 15 ∧ (u % 8 = 1 ∨ u % 8 = 7))) →
    u ^ 2 + d ^ p ≠ 2 ^ k

def H2 : Prop :=
  ∀ u d p k : ℕ, 300 < u → u ≤ 300 → u % 2 = 1 → ¬ 3 ∣ u → d % 24 = 7 → 7 ≤ d → u.Coprime d →
    p.Prime → 7 ≤ p → 21 ≤ k → k % 2 = 1 → ¬ p ∣ k →
    ¬ 3 ∣ d → ¬ 5 ∣ d → ¬ 11 ∣ d → ¬ 13 ∣ d → ¬ 19 ∣ d → ¬ 29 ∣ d →
    (∀ q : ℕ, q.Prime → q ∣ d → ∃ x : ZMod q, x ^ 2 = 2) →
    ((d % 16 = 7 ∧ (u % 8 = 3 ∨ u % 8 = 5)) ∨ (d % 16 = 15 ∧ (u % 8 = 1 ∨ u % 8 = 7))) →
    u ^ 2 + d ^ p ≠ 2 ^ k

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H3_R2_H4_R1_H1_R1.H2 := by
  intro h1 h2 u d p k hlo
  by_cases h : u ≤ 300
  · exact h1 u d p k hlo h
  · exact h2 u d p k (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H3_R2_H4_R1_H1_R1_H2_R1
