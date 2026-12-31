import OMAReductions.R_CramerConjecture_cramer_conjecture_variants_strict_bound_R1_H2_R2

/-!
Split H1 at p = 300.
-/

namespace OMA.R_CramerConjecture_cramer_conjecture_variants_strict_bound_R1_H2_R2_H1_R1

open Finset CramerConjecture
open scoped Classical
open ArithmeticFunction
open scoped ArithmeticFunction

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 1000003 ≤ p → ∃ q : ℕ, p < q ∧
    (q : ℝ) < p + Real.log p ^ 2 ∧ Chebyshev.psi p < Chebyshev.psi q

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 1000003 ≤ p → ∃ q : ℕ, p < q ∧
    (q : ℝ) < p + Real.log p ^ 2 ∧ Chebyshev.psi p < Chebyshev.psi q

theorem main : H1 → H2 → OMA.R_CramerConjecture_cramer_conjecture_variants_strict_bound_R1_H2_R2.H1 := by
  intro h1 h2 p
  by_cases h : p ≤ 300
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_CramerConjecture_cramer_conjecture_variants_strict_bound_R1_H2_R2_H1_R1
