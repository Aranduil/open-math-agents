import OMAReductions.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at p = 1200.
-/

namespace OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

open SierpinskiEgyptianFractionConjecture

def H1 : Prop :=
  ∀ p : ℕ, 600 < p → p ≤ 1200 → p.Prime → p % 1260 = 1 → 18001 < p → ((p + 4) / 5).Prime →
    (∀ d : ℕ, d ∣ p + 5 → d % 5 ≠ 4) →
    (∀ d : ℕ, d ∣ p ^ 2 + 5 → d % 5 ≠ 4) →
    (∀ d : ℕ, d ∣ p + 1 → d % 5 ≠ 4) →
    ((p + 5) / 6).Prime →
    (∀ r : ℕ, r ∣ (p + 9) / 10 → r % 9 = 1) →
    ¬ ((p + 9) / 10).Prime →
    (∀ r : ℕ, r ∣ (p + 14) / 15 → r % 7 = 1) →
    ¬ ((p + 14) / 15).Prime → HasSierpinskiDecomposition p

def H2 : Prop :=
  ∀ p : ℕ, 1200 < p → p.Prime → p % 1260 = 1 → 18001 < p → ((p + 4) / 5).Prime →
    (∀ d : ℕ, d ∣ p + 5 → d % 5 ≠ 4) →
    (∀ d : ℕ, d ∣ p ^ 2 + 5 → d % 5 ≠ 4) →
    (∀ d : ℕ, d ∣ p + 1 → d % 5 ≠ 4) →
    ((p + 5) / 6).Prime →
    (∀ r : ℕ, r ∣ (p + 9) / 10 → r % 9 = 1) →
    ¬ ((p + 9) / 10).Prime →
    (∀ r : ℕ, r ∣ (p + 14) / 15 → r % 7 = 1) →
    ¬ ((p + 14) / 15).Prime → HasSierpinskiDecomposition p

theorem main : H1 → H2 → OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 1200
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
