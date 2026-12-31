import OMAReductions.R_oeis_a132946_R1_H1_R1_H2_R1

/-!
Bisect H1 band (300, 600] at B = 450.
-/

namespace OMA.R_oeis_a132946_R1_H1_R1_H2_R1_H1_R1

open OMA.S_oeis_a132946 Finset Function

def H1 : Prop :=
  ∀ B : ℕ, 300 < B → B ≤ 450 → ∃ n : ℕ, n + B ≤ 2 * (∑ i ∈ range n,
    if ∀ d ∈ (Nat.nth Nat.Prime (traj i - 1) - 1).divisors,
        d ≤ traj i → d ∈ used (traj i - 1) then (1 : ℕ) else 0)

def H2 : Prop :=
  ∀ B : ℕ, 450 < B → B ≤ 600 → ∃ n : ℕ, n + B ≤ 2 * (∑ i ∈ range n,
    if ∀ d ∈ (Nat.nth Nat.Prime (traj i - 1) - 1).divisors,
        d ≤ traj i → d ∈ used (traj i - 1) then (1 : ℕ) else 0)

theorem main : H1 → H2 → OMA.R_oeis_a132946_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 B hlo hhi
  by_cases h : B ≤ 450
  · exact h1 B hlo h
  · exact h2 B (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a132946_R1_H1_R1_H2_R1_H1_R1
