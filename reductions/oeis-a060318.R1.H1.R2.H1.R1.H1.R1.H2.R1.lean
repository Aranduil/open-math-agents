import OMAReductions.R_oeis_a060318_R1_H1_R2_H1_R1_H1_R1

/-!
Refine H2 at v = 300.
-/

namespace OMA.R_oeis_a060318_R1_H1_R2_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ v u : ℕ, 150 < v → v ≤ 300 → v ≤ 300 → u % 9 = 2 → 2 < u →
    2 ∈ Nat.digits 3 (2^(2*(3^v*u)+1)-1)

def H2 : Prop :=
  ∀ v u : ℕ, 300 < v → v ≤ 300 → u % 9 = 2 → 2 < u →
    2 ∈ Nat.digits 3 (2^(2*(3^v*u)+1)-1)

theorem main : H1 → H2 → OMA.R_oeis_a060318_R1_H1_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 v u hlo
  by_cases h : v ≤ 300
  · exact h1 v u hlo h
  · exact h2 v u (Nat.lt_of_not_ge h)

end OMA.R_oeis_a060318_R1_H1_R2_H1_R1_H1_R1_H2_R1
