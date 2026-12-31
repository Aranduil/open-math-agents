import OMAReductions.R_Erdos375_erdos_375_R1_H1_R2_H1_R1

/-!
Bisect H1 at p = 150.
-/

namespace OMA.R_Erdos375_erdos_375_R1_H1_R2_H1_R1_H1_R1

def H1 : Prop :=
  ∀ p q : ℕ, p ≤ 150 → 127 ≤ p → p ≤ 4 * 10^18 → p.Prime → q.Prime → p < q →
    (∀ r, p < r → r < q → ¬ r.Prime) → q ≤ p + p.sqrt + 1

def H2 : Prop :=
  ∀ p q : ℕ, 150 < p → p ≤ 300 → 127 ≤ p → p ≤ 4 * 10^18 → p.Prime → q.Prime → p < q →
    (∀ r, p < r → r < q → ¬ r.Prime) → q ≤ p + p.sqrt + 1

theorem main : H1 → H2 → OMA.R_Erdos375_erdos_375_R1_H1_R2_H1_R1.H1 := by
  intro h1 h2 p q hhi
  by_cases h : p ≤ 150
  · exact h1 p q h
  · exact h2 p q (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos375_erdos_375_R1_H1_R2_H1_R1_H1_R1
