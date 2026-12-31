import OMAReductions.R_Rule30_centerColumn_frequency_half_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at k = 1204.
-/

namespace OMA.R_Rule30_centerColumn_frequency_half_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 602 < k → k ≤ 1204 → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (k : ℤ) * (∑ n ∈ Finset.range N,
      if (List.range n).all (fun t => !(Rule30.state t ((n : ℤ) - 1 - (t : ℤ)))) then (1 : ℤ) else 0) ≤ (N : ℤ)

def H2 : Prop :=
  ∀ k : ℕ, 1204 < k → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (k : ℤ) * (∑ n ∈ Finset.range N,
      if (List.range n).all (fun t => !(Rule30.state t ((n : ℤ) - 1 - (t : ℤ)))) then (1 : ℤ) else 0) ≤ (N : ℤ)

theorem main : H1 → H2 → OMA.R_Rule30_centerColumn_frequency_half_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1204
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Rule30_centerColumn_frequency_half_R1_H2_R1_H2_R1_H2_R1_H2_R1
