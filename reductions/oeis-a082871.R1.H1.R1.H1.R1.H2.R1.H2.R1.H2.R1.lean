import OMAReductions.R_oeis_a082871_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at p = 3452.
-/

namespace OMA.R_oeis_a082871_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, 1726 < p → p ≤ 3452 → p.Prime → p ^ 2 ∣ 1 + Nat.factorial (p - 1) →
    ¬ IsSquare ((1 + Nat.factorial (p - 1)) / p ^ 2)

def H2 : Prop :=
  ∀ p : ℕ, 3452 < p → p.Prime → p ^ 2 ∣ 1 + Nat.factorial (p - 1) →
    ¬ IsSquare ((1 + Nat.factorial (p - 1)) / p ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a082871_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 3452
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a082871_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
