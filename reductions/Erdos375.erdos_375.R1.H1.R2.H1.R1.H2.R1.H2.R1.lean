import OMAReductions.R_Erdos375_erdos_375_R1_H1_R2_H1_R1_H2_R1

/-!
Refine H2 at p = 1200.
-/

namespace OMA.R_Erdos375_erdos_375_R1_H1_R2_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p q : ℕ, 600 < p → p ≤ 1200 → 127 ≤ p → p ≤ 4 * 10^18 → p.Prime → q.Prime → p < q →
    (∀ r, p < r → r < q → ¬ r.Prime) → q ≤ p + p.sqrt + 1

def H2 : Prop :=
  ∀ p q : ℕ, 1200 < p → 127 ≤ p → p ≤ 4 * 10^18 → p.Prime → q.Prime → p < q →
    (∀ r, p < r → r < q → ¬ r.Prime) → q ≤ p + p.sqrt + 1

theorem main : H1 → H2 → OMA.R_Erdos375_erdos_375_R1_H1_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 p q hlo
  by_cases h : p ≤ 1200
  · exact h1 p q hlo h
  · exact h2 p q (Nat.lt_of_not_ge h)

end OMA.R_Erdos375_erdos_375_R1_H1_R2_H1_R1_H2_R1_H2_R1
