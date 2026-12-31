import OMAReductions.R_oeis_a008848_R1_H3_R2_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at p = 450.
-/

namespace OMA.R_oeis_a008848_R1_H3_R2_H2_R1_H2_R1_H1_R1

open ArithmeticFunction Finset BigOperators
open OMA.S_oeis_a008848

def H1 : Prop :=
  ∀ p k b d u v q m w z : ℕ, 300 < p → p ≤ 450 → p.Prime → 0 < k → Even k → p.Coprime b → 0 < b → IsSquare b →
    Squarefree d → q.Prime →
    (q = 313 ∨ q = 2288805793 ∨ q = 86136917171761 ∨ 23666840016182721134955337 ≤ q) → q ∣ d →
    sigma 1 (p^k) = d*u^2 → sigma 1 b = d*v^2 →
    (d*u*v)^2 = q^2*m → q.Coprime m → IsSquare m →
    q^2+q+1 = 3*w^2 → sigma 1 m ≠ 3*z^2

def H2 : Prop :=
  ∀ p k b d u v q m w z : ℕ, 450 < p → p ≤ 600 → p.Prime → 0 < k → Even k → p.Coprime b → 0 < b → IsSquare b →
    Squarefree d → q.Prime →
    (q = 313 ∨ q = 2288805793 ∨ q = 86136917171761 ∨ 23666840016182721134955337 ≤ q) → q ∣ d →
    sigma 1 (p^k) = d*u^2 → sigma 1 b = d*v^2 →
    (d*u*v)^2 = q^2*m → q.Coprime m → IsSquare m →
    q^2+q+1 = 3*w^2 → sigma 1 m ≠ 3*z^2

theorem main : H1 → H2 → OMA.R_oeis_a008848_R1_H3_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 p k b d u v q m w z hlo hhi
  by_cases h : p ≤ 450
  · exact h1 p k b d u v q m w z hlo h
  · exact h2 p k b d u v q m w z (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a008848_R1_H3_R2_H2_R1_H2_R1_H1_R1
