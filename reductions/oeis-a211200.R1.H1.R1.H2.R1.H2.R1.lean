import OMAReductions.R_oeis_a211200_R1_H1_R1_H2_R1

/-!
Refine H2 at p = 1200.
-/

namespace OMA.R_oeis_a211200_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p a : ℕ, 600 < p → p ≤ 1200 → p.Prime → 5 ≤ p → 2 ≤ a → 55 ≤ p ^ a →
    ¬ OMA.S_oeis_a211200.IsRecordIndex (p ^ a)

def H2 : Prop :=
  ∀ p a : ℕ, 1200 < p → p.Prime → 5 ≤ p → 2 ≤ a → 55 ≤ p ^ a →
    ¬ OMA.S_oeis_a211200.IsRecordIndex (p ^ a)

theorem main : H1 → H2 → OMA.R_oeis_a211200_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 p a hlo
  by_cases h : p ≤ 1200
  · exact h1 p a hlo h
  · exact h2 p a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a211200_R1_H1_R1_H2_R1_H2_R1
