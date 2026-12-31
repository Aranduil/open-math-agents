import OMAReductions.R_mo_249258_R1_H1_R1

/-!
Bisect H1 at p = 150.
-/

namespace OMA.R_mo_249258_R1_H1_R1_H1_R1

open OMA.S_mo_249258 MulAction

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 150 → p.Prime → 2 < p →
    ∀ (X : Type) [MetricSpace X] [ProperSpace X] [Nonempty X],
      UniquelyGeodesic X → ∀ f : X → X, Isometry f → f^[p] = id → ∃ x, f x = x

def H2 : Prop :=
  ∀ p : ℕ, 150 < p → p ≤ 300 → p.Prime → 2 < p →
    ∀ (X : Type) [MetricSpace X] [ProperSpace X] [Nonempty X],
      UniquelyGeodesic X → ∀ f : X → X, Isometry f → f^[p] = id → ∃ x, f x = x

theorem main : H1 → H2 → OMA.R_mo_249258_R1_H1_R1.H1 := by
  intro h1 h2 p hhi
  by_cases h : p ≤ 150
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_249258_R1_H1_R1_H1_R1
