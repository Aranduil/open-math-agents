import OMAReductions.R_oeis_a401165_R1_H2_R1

/-!
Bisect H1 at q = 150.
-/

namespace OMA.R_oeis_a401165_R1_H2_R1_H1_R1

open OMA.S_oeis_a401165

def H1 : Prop :=
  ∀ q : ℕ, q ≤ 150 → ∀ (D : Finset (CyclicGroup q)),
    2 ≤ q → IsPlanarDifferenceSet D → IsSingerType D

def H2 : Prop :=
  ∀ q : ℕ, 150 < q → q ≤ 300 → ∀ (D : Finset (CyclicGroup q)),
    2 ≤ q → IsPlanarDifferenceSet D → IsSingerType D

theorem main : H1 → H2 → OMA.R_oeis_a401165_R1_H2_R1.H1 := by
  intro h1 h2 q hhi
  by_cases h : q ≤ 150
  · exact h1 q h
  · exact h2 q (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a401165_R1_H2_R1_H1_R1
