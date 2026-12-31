import OMAReductions.R_oeis_a327969_R1_H1_R1_H3_R1_H1_R1

/-!
Bisect H1 at y = 75.
-/

namespace OMA.R_oeis_a327969_R1_H1_R1_H3_R1_H1_R1_H1_R1

open OMA.S_oeis_a327969

def H1 : Prop :=
  ∀ y : ℕ, y ≤ 75 → Relation.ReflTransGen Move 128 y → ∀ k : ℕ, 0 < k →
    ad y ≠ ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i

def H2 : Prop :=
  ∀ y : ℕ, 75 < y → y ≤ 150 → Relation.ReflTransGen Move 128 y → ∀ k : ℕ, 0 < k →
    ad y ≠ ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i

theorem main : H1 → H2 → OMA.R_oeis_a327969_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 y hhi
  by_cases h : y ≤ 75
  · exact h1 y h
  · exact h2 y (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a327969_R1_H1_R1_H3_R1_H1_R1_H1_R1
