import OMAReductions.R_oeis_a327969_R1_H1_R1_H2_R1_H1_R1

/-!
Bisect H1 at u = 75.
-/

namespace OMA.R_oeis_a327969_R1_H1_R1_H2_R1_H1_R1_H1_R1

open OMA.S_oeis_a327969

def H1 : Prop :=
  ∀ u : ℕ, u ≤ 75 → Relation.ReflTransGen Move 128 u → ∀ k : ℕ, 0 < k →
    u ≠ ∑ i ∈ Finset.range k, ∏ j ∈ Finset.range i, Nat.nth Nat.Prime j

def H2 : Prop :=
  ∀ u : ℕ, 75 < u → u ≤ 150 → Relation.ReflTransGen Move 128 u → ∀ k : ℕ, 0 < k →
    u ≠ ∑ i ∈ Finset.range k, ∏ j ∈ Finset.range i, Nat.nth Nat.Prime j

theorem main : H1 → H2 → OMA.R_oeis_a327969_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 u hhi
  by_cases h : u ≤ 75
  · exact h1 u h
  · exact h2 u (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a327969_R1_H1_R1_H2_R1_H1_R1_H1_R1
