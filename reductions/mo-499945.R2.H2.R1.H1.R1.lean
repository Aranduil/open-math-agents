import OMAReductions.R_mo_499945_R2_H2_R1

/-!
Bisect H1 band [1, 301] at k = 151.
-/

namespace OMA.R_mo_499945_R2_H2_R1_H1_R1

open Polynomial

def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 151 → ∃ r : ℕ, 1 ≤ r ∧ ∃ h : MvPolynomial (Fin (r + 1)) ℝ,
    h ≠ 0 ∧ ∀ a : Fin (r + 1) → ℝ, MvPolynomial.eval a h ≠ 0 → a (Fin.last r) ≠ 0 →
      ∀ p : Fin k → MvPolynomial (Fin 1) ℝ, Function.Injective p →
        (∀ i, (p i).totalDegree ≠ 0) →
        (∃ i j, i ≠ j ∧ (p i).totalDegree = (p j).totalDegree) →
        LinearIndependent ℝ fun i =>
          aeval (p i) (∑ j : Fin (r + 1), C (a j) * X ^ (j : ℕ))

def H2 : Prop :=
  ∀ k : ℕ, 151 < k → k ≤ 301 → ∃ r : ℕ, 1 ≤ r ∧ ∃ h : MvPolynomial (Fin (r + 1)) ℝ,
    h ≠ 0 ∧ ∀ a : Fin (r + 1) → ℝ, MvPolynomial.eval a h ≠ 0 → a (Fin.last r) ≠ 0 →
      ∀ p : Fin k → MvPolynomial (Fin 1) ℝ, Function.Injective p →
        (∀ i, (p i).totalDegree ≠ 0) →
        (∃ i j, i ≠ j ∧ (p i).totalDegree = (p j).totalDegree) →
        LinearIndependent ℝ fun i =>
          aeval (p i) (∑ j : Fin (r + 1), C (a j) * X ^ (j : ℕ))

theorem main : H1 → H2 → OMA.R_mo_499945_R2_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 151
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_499945_R2_H2_R1_H1_R1
