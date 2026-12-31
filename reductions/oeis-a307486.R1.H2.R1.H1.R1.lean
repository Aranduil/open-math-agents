import OMAReductions.R_oeis_a307486_R1_H2_R1

/-!
Bisect H1 band (0, 300] at D = 150.
-/

namespace OMA.R_oeis_a307486_R1_H2_R1_H1_R1

open OMA.S_oeis_a307486

def H1 : Prop :=
  ∀ D : ℕ, 0 < D → D ≤ 150 → ∃ U : ℕ, ∀ u v : ℕ, U ≤ u → v * v ≤ u →
    ¬ ((1 + D * 2 ^ u * 3 ^ v * 2).Prime ∧ (1 + D * 2 ^ u * 3 ^ v * 3).Prime)

def H2 : Prop :=
  ∀ D : ℕ, 150 < D → D ≤ 300 → ∃ U : ℕ, ∀ u v : ℕ, U ≤ u → v * v ≤ u →
    ¬ ((1 + D * 2 ^ u * 3 ^ v * 2).Prime ∧ (1 + D * 2 ^ u * 3 ^ v * 3).Prime)

theorem main : H1 → H2 → OMA.R_oeis_a307486_R1_H2_R1.H1 := by
  intro h1 h2 D hlo hhi
  by_cases h : D ≤ 150
  · exact h1 D hlo h
  · exact h2 D (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a307486_R1_H2_R1_H1_R1
