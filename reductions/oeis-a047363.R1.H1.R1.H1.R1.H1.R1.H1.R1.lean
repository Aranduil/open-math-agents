import OMAReductions.R_oeis_a047363_R1_H1_R1_H1_R1_H1_R1

/-!
Bisect H1 band (0, 150] at m = 75.
-/

namespace OMA.R_oeis_a047363_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Finset ArithmeticFunction Filter

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ 75 → (∀ k : ℕ, 6*m ≠ k^3) → m % 7 = 0 →
    Tendsto (fun X : ℕ => ((range (X+1)).filter fun p =>
      p.Prime ∧ 6*m+1 < p^2 ∧ p < (p^3-6*m).minFac ∧ p < (p^3+6*m).minFac).card)
      atTop atTop

def H2 : Prop :=
  ∀ m : ℕ, 75 < m → m ≤ 150 → (∀ k : ℕ, 6*m ≠ k^3) → m % 7 = 0 →
    Tendsto (fun X : ℕ => ((range (X+1)).filter fun p =>
      p.Prime ∧ 6*m+1 < p^2 ∧ p < (p^3-6*m).minFac ∧ p < (p^3+6*m).minFac).card)
      atTop atTop

theorem main : H1 → H2 → OMA.R_oeis_a047363_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 75
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a047363_R1_H1_R1_H1_R1_H1_R1_H1_R1
