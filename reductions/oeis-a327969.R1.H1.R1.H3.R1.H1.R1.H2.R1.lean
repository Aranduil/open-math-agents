import OMAReductions.R_oeis_a327969_R1_H1_R1_H3_R1_H1_R1

/-!
Refine H2 at y = 300.
-/

namespace OMA.R_oeis_a327969_R1_H1_R1_H3_R1_H1_R1_H2_R1

open OMA.S_oeis_a327969

def H1 : Prop :=
  ∀ y : ℕ, 150 < y → y ≤ 300 → y ≤ 300 → Relation.ReflTransGen Move 128 y → ∀ k : ℕ, 0 < k →
    ad y ≠ ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i

def H2 : Prop :=
  ∀ y : ℕ, 300 < y → y ≤ 300 → Relation.ReflTransGen Move 128 y → ∀ k : ℕ, 0 < k →
    ad y ≠ ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i

theorem main : H1 → H2 → OMA.R_oeis_a327969_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 y hlo
  by_cases h : y ≤ 300
  · exact h1 y hlo h
  · exact h2 y (Nat.lt_of_not_ge h)

end OMA.R_oeis_a327969_R1_H1_R1_H3_R1_H1_R1_H2_R1
