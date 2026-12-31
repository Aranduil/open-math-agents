import OMAReductions.R_oeis_a271644_R1_H2_R2

/-!
Split tail 10000 < n at n = 11000.
-/

namespace OMA.R_oeis_a271644_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 10000 < n → n ≤ 11000 → Squarefree n → ¬n.Prime →
    (∃ p ∈ n.primeFactors, p % 4 = 3) →
    (∃ p ∈ n.primeFactors, p % 8 = 5 ∨ p % 8 = 7) →
    ((n % 5 = 1 ∨ n % 5 = 4 ∨ n % 25 = 5 ∨ n % 25 = 20) →
      ∃ p ∈ n.primeFactors, p % 20 ∈ ({11,13,17,19} : Finset ℕ)) →
    ((n % 5 = 2 ∨ n % 5 = 3 ∨ n % 25 = 5 ∨ n % 25 = 20) →
      ∃ p ∈ n.primeFactors, p % 40 ∈ ({3,17,21,27,29,31,33,39} : Finset ℕ)) →
    ∃ w x y z : ℕ, 0 < w ∧ n = w^2 + x^2 + y^2 + z^2 ∧ IsSquare (w*x + 2*x*y + 2*y*z)

def H2 : Prop :=
  ∀ n : ℕ, 11000 < n → Squarefree n → ¬n.Prime →
    (∃ p ∈ n.primeFactors, p % 4 = 3) →
    (∃ p ∈ n.primeFactors, p % 8 = 5 ∨ p % 8 = 7) →
    ((n % 5 = 1 ∨ n % 5 = 4 ∨ n % 25 = 5 ∨ n % 25 = 20) →
      ∃ p ∈ n.primeFactors, p % 20 ∈ ({11,13,17,19} : Finset ℕ)) →
    ((n % 5 = 2 ∨ n % 5 = 3 ∨ n % 25 = 5 ∨ n % 25 = 20) →
      ∃ p ∈ n.primeFactors, p % 40 ∈ ({3,17,21,27,29,31,33,39} : Finset ℕ)) →
    ∃ w x y z : ℕ, 0 < w ∧ n = w^2 + x^2 + y^2 + z^2 ∧ IsSquare (w*x + 2*x*y + 2*y*z)

theorem main : H1 → H2 → OMA.R_oeis_a271644_R1_H2_R2.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 11000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a271644_R1_H2_R2_H2_R1
