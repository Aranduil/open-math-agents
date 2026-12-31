import OMAReductions.R_oeis_a354732_R1_H4_R1_H2_R1

/-!
Refine H2 at i = 1200.
-/

namespace OMA.R_oeis_a354732_R1_H4_R1_H2_R1_H2_R1

open OMA.S_oeis_a354732

def H1 : Prop :=
  ∀ i j : ℕ, 600 < i → i ≤ 1200 → 1 ≤ i → i < j → (a i).Prime → (a j).Prime → a i < a j

def H2 : Prop :=
  ∀ i j : ℕ, 1200 < i → 1 ≤ i → i < j → (a i).Prime → (a j).Prime → a i < a j

theorem main : H1 → H2 → OMA.R_oeis_a354732_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 i j hlo
  by_cases h : i ≤ 1200
  · exact h1 i j hlo h
  · exact h2 i j (Nat.lt_of_not_ge h)

end OMA.R_oeis_a354732_R1_H4_R1_H2_R1_H2_R1
