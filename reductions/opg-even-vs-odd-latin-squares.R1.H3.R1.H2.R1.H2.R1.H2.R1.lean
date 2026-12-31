import OMAReductions.R_opg_even_vs_odd_latin_squares_R1_H3_R1_H2_R1_H2_R1

/-!
Refine H2 at m = 1200.
-/

namespace OMA.R_opg_even_vs_odd_latin_squares_R1_H3_R1_H2_R1_H2_R1_H2_R1

open OMA.S_opg_even_vs_odd_latin_squares
open OMA.R_opg_even_vs_odd_latin_squares_R1
open Equiv Finset

def H1 : Prop :=
  ∀ m : ℕ, 600 < m → m ≤ 1200 → 50 ≤ m + 1 → Even (m + 1) → ¬ m.Prime → ¬ (m + 2).Prime →
    (¬ ∃ r p : ℕ, 1 ≤ r ∧ p.Prime ∧ Odd p ∧ m + 1 = 2 ^ r * p) →
    (IsPrimePow m ∨ IsPrimePow (m + 2)) →
    MvPolynomial.coeff
      (Finsupp.equivFunOnFinite.symm (fun _ : Fin (m + 1) × Fin (m + 1) => 1))
      ((Matrix.of fun i j : Fin (m + 1) =>
          (MvPolynomial.X (i, j) : MvPolynomial (Fin (m + 1) × Fin (m + 1)) ℤ)).det ^ (m + 1)) ≠ 0

def H2 : Prop :=
  ∀ m : ℕ, 1200 < m → 50 ≤ m + 1 → Even (m + 1) → ¬ m.Prime → ¬ (m + 2).Prime →
    (¬ ∃ r p : ℕ, 1 ≤ r ∧ p.Prime ∧ Odd p ∧ m + 1 = 2 ^ r * p) →
    (IsPrimePow m ∨ IsPrimePow (m + 2)) →
    MvPolynomial.coeff
      (Finsupp.equivFunOnFinite.symm (fun _ : Fin (m + 1) × Fin (m + 1) => 1))
      ((Matrix.of fun i j : Fin (m + 1) =>
          (MvPolynomial.X (i, j) : MvPolynomial (Fin (m + 1) × Fin (m + 1)) ℤ)).det ^ (m + 1)) ≠ 0

theorem main : H1 → H2 → OMA.R_opg_even_vs_odd_latin_squares_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 1200
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_opg_even_vs_odd_latin_squares_R1_H3_R1_H2_R1_H2_R1_H2_R1
