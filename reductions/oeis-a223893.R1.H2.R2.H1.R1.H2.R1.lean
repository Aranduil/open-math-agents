import OMAReductions.R_oeis_a223893_R1_H2_R2_H1_R1

/-!
Refine H2 at N = 800.
-/

namespace OMA.R_oeis_a223893_R1_H2_R2_H1_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ N : ℕ, 400 < N → N ≤ 800 → N%2 = 0 →
    let R := (range N).filter fun x => 2 < x ∧ x%2 = 1 ∧ x^2 < x.minFac^5
    let A := fun n : ℕ => ∏ p ∈ n.primeFactors.erase 2, (p-1)
    let D := fun n : ℕ => ∏ p ∈ n.primeFactors.erase 2, (p-2)
    let W := fun x y : ℕ => 2 < x ∧ 2 < y ∧ x%2 = 1 ∧ y%2 = 1 ∧ x ≠ y ∧
      (x+y = N ∨ x+y+2 = N)
    let T := (range N ×ˢ range N).filter fun z => W z.1 z.2 ∧
      z.1^2 < z.1.minFac^5 ∧ z.2^2 < z.2.minFac^5
    R.card^2 * (A N * D (N-2) + A (N-2) * D N) <
      N * D N * D (N-2) * T.card

def H2 : Prop :=
  ∀ N : ℕ, 800 < N → N%2 = 0 →
    let R := (range N).filter fun x => 2 < x ∧ x%2 = 1 ∧ x^2 < x.minFac^5
    let A := fun n : ℕ => ∏ p ∈ n.primeFactors.erase 2, (p-1)
    let D := fun n : ℕ => ∏ p ∈ n.primeFactors.erase 2, (p-2)
    let W := fun x y : ℕ => 2 < x ∧ 2 < y ∧ x%2 = 1 ∧ y%2 = 1 ∧ x ≠ y ∧
      (x+y = N ∨ x+y+2 = N)
    let T := (range N ×ˢ range N).filter fun z => W z.1 z.2 ∧
      z.1^2 < z.1.minFac^5 ∧ z.2^2 < z.2.minFac^5
    R.card^2 * (A N * D (N-2) + A (N-2) * D N) <
      N * D N * D (N-2) * T.card

theorem main : H1 → H2 → OMA.R_oeis_a223893_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 N hlo
  by_cases h : N ≤ 800
  · exact h1 N hlo h
  · exact h2 N (Nat.lt_of_not_ge h)

end OMA.R_oeis_a223893_R1_H2_R2_H1_R1_H2_R1
