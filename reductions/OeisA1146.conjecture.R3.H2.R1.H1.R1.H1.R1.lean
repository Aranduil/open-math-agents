import OMAReductions.R_OeisA1146_conjecture_R3_H2_R1_H1_R1

/-!
Bisect H1 at k = 150.
-/

namespace OMA.R_OeisA1146_conjecture_R3_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ k q : ℕ, k ≤ 150 → 1 < k → k ^ 4 - 1 ∣ 2 ^ k - 1 → q.Prime →
    q ∣ k ^ 2 - 1 → ¬ Nat.Coprime (ordCompl[2] k) (q - 1) →
    q ∣ 2 ^ (ordProj[2] k) - 1

def H2 : Prop :=
  ∀ k q : ℕ, 150 < k → k ≤ 300 → 1 < k → k ^ 4 - 1 ∣ 2 ^ k - 1 → q.Prime →
    q ∣ k ^ 2 - 1 → ¬ Nat.Coprime (ordCompl[2] k) (q - 1) →
    q ∣ 2 ^ (ordProj[2] k) - 1

theorem main : H1 → H2 → OMA.R_OeisA1146_conjecture_R3_H2_R1_H1_R1.H1 := by
  intro h1 h2 k q hhi
  by_cases h : k ≤ 150
  · exact h1 k q h
  · exact h2 k q (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA1146_conjecture_R3_H2_R1_H1_R1_H1_R1
