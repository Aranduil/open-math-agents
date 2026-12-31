import OMAReductions.R_OeisA1146_conjecture_R2_H1_R1_H1_R1_H2_R1

/-!
Refine H2 at k = 1200.
-/

namespace OMA.R_OeisA1146_conjecture_R2_H1_R1_H1_R1_H2_R1_H2_R1

open OMA.R_OeisA1146_conjecture_R2

def H1 : Prop :=
  ∀ k q : ℕ, 600 < k → k ≤ 1200 → 48 ≤ k → 12 ∣ k →
    k ^ 4 - 1 ∣ 2 ^ k - 1 →
    q.Prime → q ∣ k - 1 →
    6 ∣ q - 1 → 6 ∣ (k - 1) / q + 1 →
    3 ∣ orderOf (2 : ZMod q) →
    False

def H2 : Prop :=
  ∀ k q : ℕ, 1200 < k → 48 ≤ k → 12 ∣ k →
    k ^ 4 - 1 ∣ 2 ^ k - 1 →
    q.Prime → q ∣ k - 1 →
    6 ∣ q - 1 → 6 ∣ (k - 1) / q + 1 →
    3 ∣ orderOf (2 : ZMod q) →
    False

theorem main : H1 → H2 → OMA.R_OeisA1146_conjecture_R2_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k q hlo
  by_cases h : k ≤ 1200
  · exact h1 k q hlo h
  · exact h2 k q (Nat.lt_of_not_ge h)

end OMA.R_OeisA1146_conjecture_R2_H1_R1_H1_R1_H2_R1_H2_R1
