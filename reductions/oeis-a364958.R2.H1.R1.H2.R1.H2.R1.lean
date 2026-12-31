import OMAReductions.R_oeis_a364958_R2_H1_R1_H2_R1

/-!
Refine H2 at n = 1564.
-/

namespace OMA.R_oeis_a364958_R2_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a364958 Finset
open scoped BigOperators Classical
open OMA.S_oeis_a364958 ParallelA364958

def H1 : Prop :=
  ∀ n : ℕ, 782 < n → n ≤ 1564 → ¬3 ∣ n → Even n →
      (Nat.digits 3 n).sum = (n.primeFactorsList.filter (fun p : ℕ => p ≠ 3)).length+1 → a n ≠ n

def H2 : Prop :=
  ∀ n : ℕ, 1564 < n → ¬3 ∣ n → Even n →
      (Nat.digits 3 n).sum = (n.primeFactorsList.filter (fun p : ℕ => p ≠ 3)).length+1 → a n ≠ n

theorem main : H1 → H2 → OMA.R_oeis_a364958_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1564
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a364958_R2_H1_R1_H2_R1_H2_R1
