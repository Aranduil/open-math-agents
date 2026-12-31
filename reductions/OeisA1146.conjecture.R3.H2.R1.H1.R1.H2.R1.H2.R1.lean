import OMAReductions.R_OeisA1146_conjecture_R3_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at k = 1200.
-/

namespace OMA.R_OeisA1146_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k q : ℕ, 600 < k → k ≤ 1200 → 1 < k → k ^ 4 - 1 ∣ 2 ^ k - 1 → q.Prime →
    q ∣ k ^ 2 - 1 → ¬ Nat.Coprime (ordCompl[2] k) (q - 1) →
    q ∣ 2 ^ (ordProj[2] k) - 1

def H2 : Prop :=
  ∀ k q : ℕ, 1200 < k → 1 < k → k ^ 4 - 1 ∣ 2 ^ k - 1 → q.Prime →
    q ∣ k ^ 2 - 1 → ¬ Nat.Coprime (ordCompl[2] k) (q - 1) →
    q ∣ 2 ^ (ordProj[2] k) - 1

theorem main : H1 → H2 → OMA.R_OeisA1146_conjecture_R3_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k q hlo
  by_cases h : k ≤ 1200
  · exact h1 k q hlo h
  · exact h2 k q (Nat.lt_of_not_ge h)

end OMA.R_OeisA1146_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1
