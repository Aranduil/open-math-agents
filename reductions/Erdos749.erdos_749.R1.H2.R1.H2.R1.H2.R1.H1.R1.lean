import OMAReductions.R_Erdos749_erdos_749_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (302, 604] at k = 453.
-/

namespace OMA.R_Erdos749_erdos_749_R1_H2_R1_H2_R1_H2_R1_H1_R1

open Filter Set Pointwise AdditiveCombinatorics Asymptotics
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, 302 < k → k ≤ 453 → ∃ (A : Set ℕ) (C N0 : ℕ),
      (∀ n : ℕ, sumRep A n ≤ C) ∧
      (∀ N : ℕ, N0 ≤ N →
        (k - 1) * N ≤ k * ((Finset.range N).filter (fun n => n ∈ A + A)).card)

def H2 : Prop :=
  ∀ k : ℕ, 453 < k → k ≤ 604 → ∃ (A : Set ℕ) (C N0 : ℕ),
      (∀ n : ℕ, sumRep A n ≤ C) ∧
      (∀ N : ℕ, N0 ≤ N →
        (k - 1) * N ≤ k * ((Finset.range N).filter (fun n => n ∈ A + A)).card)

theorem main : H1 → H2 → OMA.R_Erdos749_erdos_749_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 453
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos749_erdos_749_R1_H2_R1_H2_R1_H2_R1_H1_R1
