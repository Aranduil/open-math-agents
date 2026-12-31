import OMAReductions.R_oeis_a060318_R1_H1_R2_H2_R1_H1_R1

/-!
Bisect H1 at v = 75.
-/

namespace OMA.R_oeis_a060318_R1_H1_R2_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ v u : ℕ, v ≤ 75 → u % 9 = 8 → 8 < u →
    2 ∈ Nat.digits 3 (2^(2*(3^v*u)+1)-1)

def H2 : Prop :=
  ∀ v u : ℕ, 75 < v → v ≤ 150 → u % 9 = 8 → 8 < u →
    2 ∈ Nat.digits 3 (2^(2*(3^v*u)+1)-1)

theorem main : H1 → H2 → OMA.R_oeis_a060318_R1_H1_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 v u hhi
  by_cases h : v ≤ 75
  · exact h1 v u h
  · exact h2 v u (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a060318_R1_H1_R2_H2_R1_H1_R1_H1_R1
