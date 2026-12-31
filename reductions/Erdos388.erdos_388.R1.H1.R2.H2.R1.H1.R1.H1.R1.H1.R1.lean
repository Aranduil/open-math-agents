import OMAReductions.R_Erdos388_erdos_388_R1_H1_R2_H2_R1_H1_R1_H1_R1

/-!
Bisect H1 at k = 75.
-/

namespace OMA.R_Erdos388_erdos_388_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1

open Finset Polynomial
open Polynomial Finset
open Polynomial Finset
open Finset Polynomial
open LeftToSolve.Erdos388

def H1 : Prop :=
  ∀ k l : ℕ, k ≤ 75 → 3 < l → l < k → ¬ l ∣ k →
    {p : ℕ × ℕ | p.1 + k ≤ p.2 ∧
      ∏ i ∈ Icc 1 k, (p.1 + i) = ∏ j ∈ Icc 1 l, (p.2 + j)}.Infinite →
    l ∣ 2 * k

def H2 : Prop :=
  ∀ k l : ℕ, 75 < k → k ≤ 150 → 3 < l → l < k → ¬ l ∣ k →
    {p : ℕ × ℕ | p.1 + k ≤ p.2 ∧
      ∏ i ∈ Icc 1 k, (p.1 + i) = ∏ j ∈ Icc 1 l, (p.2 + j)}.Infinite →
    l ∣ 2 * k

theorem main : H1 → H2 → OMA.R_Erdos388_erdos_388_R1_H1_R2_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 k l hhi
  by_cases h : k ≤ 75
  · exact h1 k l h
  · exact h2 k l (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos388_erdos_388_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1
