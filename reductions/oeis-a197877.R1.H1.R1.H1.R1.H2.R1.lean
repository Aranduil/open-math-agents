import OMAReductions.R_oeis_a197877_R1_H1_R1_H1_R1

/-!
Refine H2 at k = 300.
-/

namespace OMA.R_oeis_a197877_R1_H1_R1_H1_R1_H2_R1

open OMA.S_oeis_a197877

def H1 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → k ≤ 300 → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ((k : ℝ) + 1 - ε) * Real.log (N : ℝ) ≤
      (((Finset.Icc 2 N).filter (fun i => A096535 i ≤ k)).card : ℝ)

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → k ≤ 300 → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ((k : ℝ) + 1 - ε) * Real.log (N : ℝ) ≤
      (((Finset.Icc 2 N).filter (fun i => A096535 i ≤ k)).card : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a197877_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 300
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a197877_R1_H1_R1_H1_R1_H2_R1
