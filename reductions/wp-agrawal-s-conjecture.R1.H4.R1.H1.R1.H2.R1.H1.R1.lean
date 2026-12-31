import OMAReductions.R_wp_agrawal_s_conjecture_R1_H4_R1_H1_R1_H2_R1

/-!
Bisect H1 at p = 150.
-/

namespace OMA.R_wp_agrawal_s_conjecture_R1_H4_R1_H1_R1_H2_R1_H1_R1

open Polynomial

def H1 : Prop :=
  ∀ p q j : ℕ, p ≤ 150 → p.Prime → q.Prime → q ≠ 2 → 2 ≤ j → p ≠ q →
    Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ (q ^ j) - 1} : Set _))
        ((Polynomial.X - 1) ^ p) =
      Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ (q ^ j) - 1} : Set _))
        (Polynomial.X ^ p - 1) →
    False

def H2 : Prop :=
  ∀ p q j : ℕ, 150 < p → p ≤ 300 → p.Prime → q.Prime → q ≠ 2 → 2 ≤ j → p ≠ q →
    Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ (q ^ j) - 1} : Set _))
        ((Polynomial.X - 1) ^ p) =
      Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ (q ^ j) - 1} : Set _))
        (Polynomial.X ^ p - 1) →
    False

theorem main : H1 → H2 → OMA.R_wp_agrawal_s_conjecture_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 p q j hhi
  by_cases h : p ≤ 150
  · exact h1 p q j h
  · exact h2 p q j (Nat.lt_of_not_ge h) hhi

end OMA.R_wp_agrawal_s_conjecture_R1_H4_R1_H1_R1_H2_R1_H1_R1
