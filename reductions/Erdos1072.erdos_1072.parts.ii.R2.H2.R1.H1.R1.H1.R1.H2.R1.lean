import OMAReductions.R_Erdos1072_erdos_1072_parts_ii_R2_H2_R1_H1_R1_H1_R1

/-!
Refine H2 at K = 300.
-/

namespace OMA.R_Erdos1072_erdos_1072_parts_ii_R2_H2_R1_H1_R1_H1_R1_H2_R1

open Nat Filter Finset Set
open scoped Topology Classical

def H1 : Prop :=
  ∀ K m : ℕ, 150 < K → K ≤ 300 → K ≤ 300 → 1 ≤ K → 1 ≤ m → ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N →
    (m : ℝ) * (((Finset.range N).filter (fun p => p.Prime ∧ p % 4 = 1 ∧
      ∀ k : ℕ, K * k ≤ p → (k ! : ZMod p) ≠ -1)).card : ℝ) * Real.log (N : ℝ) ≤ (N : ℝ)

def H2 : Prop :=
  ∀ K m : ℕ, 300 < K → K ≤ 300 → 1 ≤ K → 1 ≤ m → ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N →
    (m : ℝ) * (((Finset.range N).filter (fun p => p.Prime ∧ p % 4 = 1 ∧
      ∀ k : ℕ, K * k ≤ p → (k ! : ZMod p) ≠ -1)).card : ℝ) * Real.log (N : ℝ) ≤ (N : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos1072_erdos_1072_parts_ii_R2_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 K m hlo
  by_cases h : K ≤ 300
  · exact h1 K m hlo h
  · exact h2 K m (Nat.lt_of_not_ge h)

end OMA.R_Erdos1072_erdos_1072_parts_ii_R2_H2_R1_H1_R1_H1_R1_H2_R1
