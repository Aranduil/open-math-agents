import OMAReductions.R_oeis_a010048_R1_H2_R2_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at n = 450.
-/

namespace OMA.R_oeis_a010048_R1_H2_R2_H2_R1_H2_R1_H1_R1

open Polynomial Finset OMA.S_oeis_a010048

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 450 → Even n → 4 ≤ n → ∀ f g : ℤ[X],
    (∑ k ∈ Finset.range (n + 1), C (fibonomial n k : ℤ) * X ^ k) = f * g →
    2 ≤ f.natDegree → 2 ≤ g.natDegree → False

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → n ≤ 600 → Even n → 4 ≤ n → ∀ f g : ℤ[X],
    (∑ k ∈ Finset.range (n + 1), C (fibonomial n k : ℤ) * X ^ k) = f * g →
    2 ≤ f.natDegree → 2 ≤ g.natDegree → False

theorem main : H1 → H2 → OMA.R_oeis_a010048_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 450
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a010048_R1_H2_R2_H2_R1_H2_R1_H1_R1
