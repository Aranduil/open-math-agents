import OMAReductions.R_BealConjecture_beal_conjecture_R2_H2_R1_H2_R1_H2_R1_H1_R1

/-!
Bisect H1 at u = 75.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ u v : ℕ, u ≤ 75 → ∀ t : ℤ, 0 < u → 1 < v → u.Coprime v → ¬ 3 ∣ v →
    (∀ q : ℕ, q.Prime → q ∣ v → q % 6 = 1) →
    4 * (v : ℤ) ^ 23 ≠ 3 ^ 43 * (u : ℤ) ^ 46 + t ^ 2

def H2 : Prop :=
  ∀ u v : ℕ, 75 < u → u ≤ 150 → ∀ t : ℤ, 0 < u → 1 < v → u.Coprime v → ¬ 3 ∣ v →
    (∀ q : ℕ, q.Prime → q ∣ v → q % 6 = 1) →
    4 * (v : ℤ) ^ 23 ≠ 3 ^ 43 * (u : ℤ) ^ 46 + t ^ 2

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 u v hhi
  by_cases h : u ≤ 75
  · exact h1 u v h
  · exact h2 u v (Nat.lt_of_not_ge h) hhi

end OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
