import OMAReductions.R_oeis_a100571_R1

-- Reduction oeis-a100571.R1.H1.R1 of step oeis-a100571.R1.H1
-- Credit: @Gonhog-Creator
-- Band split at m = 50: the small band has certified witnesses
-- (verified externally: i in 1..12, primes <= 397, complements prime)
-- and fits the initial-theorem table machinery; the tail stays open.

namespace OMA.R_oeis_a100571_R1_H1_R1

def H1 : Prop := ∀ m : ℕ, 25 ≤ m → m ≤ 50 → m % 2 = 0 →
  ∃ i : ℕ, let s := ∑ j ∈ Finset.range (m-1), Nat.nth Nat.Prime (i+j)
           s + Nat.nth Nat.Prime (i+m-2) < m^3 ∧ (m^3-s).Prime

def H2 : Prop := ∀ m : ℕ, 50 < m → m % 2 = 0 →
  ∃ i : ℕ, let s := ∑ j ∈ Finset.range (m-1), Nat.nth Nat.Prime (i+j)
           s + Nat.nth Nat.Prime (i+m-2) < m^3 ∧ (m^3-s).Prime

theorem main : H1 → H2 → OMA.R_oeis_a100571_R1.H1 := by
  intro h1 h2 m hm hpar
  by_cases h : m ≤ 50
  · exact h1 m hm h hpar
  · exact h2 m (Nat.lt_of_not_ge h) hpar

end OMA.R_oeis_a100571_R1_H1_R1
