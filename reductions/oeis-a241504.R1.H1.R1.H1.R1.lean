import OMAReductions.R_oeis_a241504_R1_H1_R1

/-!
Bisect H1 at p = 150.
-/

namespace OMA.R_oeis_a241504_R1_H1_R1_H1_R1

open OMA.S_oeis_a241504

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 150 → p.Prime → 100 < p → p % 4 = 1 → (¬ ∃ a : ℕ, p = 2 ^ a + 1) →
    ∃ g : ℕ, 0 < g ∧ g < p ∧ IsPrimitiveRoot (g : ZMod p) (p - 1) ∧ IsPartitionNumber g

def H2 : Prop :=
  ∀ p : ℕ, 150 < p → p ≤ 300 → p.Prime → 100 < p → p % 4 = 1 → (¬ ∃ a : ℕ, p = 2 ^ a + 1) →
    ∃ g : ℕ, 0 < g ∧ g < p ∧ IsPrimitiveRoot (g : ZMod p) (p - 1) ∧ IsPartitionNumber g

theorem main : H1 → H2 → OMA.R_oeis_a241504_R1_H1_R1.H1 := by
  intro h1 h2 p hhi
  by_cases h : p ≤ 150
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a241504_R1_H1_R1_H1_R1
