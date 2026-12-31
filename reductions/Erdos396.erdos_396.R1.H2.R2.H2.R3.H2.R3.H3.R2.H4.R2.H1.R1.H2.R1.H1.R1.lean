import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R2_H4_R2_H1_R1_H2_R1

/-!
Bisect H1 band (305, 610] at k = 457.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R2_H4_R2_H1_R1_H2_R1_H1_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, 305 < k → k ≤ 457 → ∀ M A : ℕ, ∃ s X : ℕ, M ≤ s ∧ 2*k+1 ≤ 2^s ∧
    (2^s)^(4*((k+1)*(2*s)+2*s+1)) ≤ X ∧
    A*X < 2^s*((range X).filter fun n => k < n ∧ ∀ i ∈ range (k+1),
      ∀ p ∈ (n-i).primeFactors, 2^s < p → p^2 ≤ 2*(n-i)).card

def H2 : Prop :=
  ∀ k : ℕ, 457 < k → k ≤ 610 → ∀ M A : ℕ, ∃ s X : ℕ, M ≤ s ∧ 2*k+1 ≤ 2^s ∧
    (2^s)^(4*((k+1)*(2*s)+2*s+1)) ≤ X ∧
    A*X < 2^s*((range X).filter fun n => k < n ∧ ∀ i ∈ range (k+1),
      ∀ p ∈ (n-i).primeFactors, 2^s < p → p^2 ≤ 2*(n-i)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R2_H4_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 457
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R2_H4_R2_H1_R1_H2_R1_H1_R1
