import OMAReductions.R_OeisA1146_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at k = 1200.
-/

namespace OMA.R_OeisA1146_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k t : ℕ, 600 < k → k ≤ 1200 → 9 ≤ t → 1 < k →
    orderOf (2 : ZMod (k - 1)) = 2 ^ t →
    2 ^ t ∣ k →
    65535 ∣ k - 1 →
    k - 1 ∣ 2 ^ 2 ^ t - 1 →
    k - 1 < 2 ^ 2 ^ t - 1 →
    (∃ q : ℕ, q.Prime ∧ q ∣ k - 1 ∧ q ∣ 2 ^ 2 ^ (t - 1) + 1 ∧ 2 ^ (t + 1) ∣ q - 1) →
    orderOf (2 : ZMod (k + 1)) ∣ k →
    orderOf (2 : ZMod (k ^ 2 + 1)) ∣ k →
    (∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧
      (q ∣ orderOf (2 : ZMod (k + 1)) ∨ q ∣ orderOf (2 : ZMod (k ^ 2 + 1)))) →
    False

def H2 : Prop :=
  ∀ k t : ℕ, 1200 < k → 9 ≤ t → 1 < k →
    orderOf (2 : ZMod (k - 1)) = 2 ^ t →
    2 ^ t ∣ k →
    65535 ∣ k - 1 →
    k - 1 ∣ 2 ^ 2 ^ t - 1 →
    k - 1 < 2 ^ 2 ^ t - 1 →
    (∃ q : ℕ, q.Prime ∧ q ∣ k - 1 ∧ q ∣ 2 ^ 2 ^ (t - 1) + 1 ∧ 2 ^ (t + 1) ∣ q - 1) →
    orderOf (2 : ZMod (k + 1)) ∣ k →
    orderOf (2 : ZMod (k ^ 2 + 1)) ∣ k →
    (∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧
      (q ∣ orderOf (2 : ZMod (k + 1)) ∨ q ∣ orderOf (2 : ZMod (k ^ 2 + 1)))) →
    False

theorem main : H1 → H2 → OMA.R_OeisA1146_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k t hlo
  by_cases h : k ≤ 1200
  · exact h1 k t hlo h
  · exact h2 k t (Nat.lt_of_not_ge h)

end OMA.R_OeisA1146_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
