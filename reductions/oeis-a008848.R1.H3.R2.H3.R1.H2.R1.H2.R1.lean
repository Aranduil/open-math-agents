import OMAReductions.R_oeis_a008848_R1_H3_R2_H3_R1_H2_R1

/-!
Refine H2 at p = 1200.
-/

namespace OMA.R_oeis_a008848_R1_H3_R2_H3_R1_H2_R1_H2_R1

open ArithmeticFunction Finset BigOperators
open OMA.S_oeis_a008848

def H1 : Prop :=
  ∀ p k b d u v q j m e w z : ℕ, 600 < p → p ≤ 1200 → p.Prime → 0 < k → Even k → p.Coprime b → 0 < b → IsSquare b →
    Squarefree d → q.Prime → q ≠ 3 → q ∣ d →
    sigma 1 (p^k) = d*u^2 → sigma 1 b = d*v^2 →
    0 < j → Even j → (d*u*v)^2 = q^j*m → q.Coprime m → IsSquare m →
    Squarefree e → (∃ r : ℕ, r.Prime ∧ r ≠ 3 ∧ r ∣ e) →
    sigma 1 (q^j) = e*w^2 → sigma 1 m ≠ e*z^2

def H2 : Prop :=
  ∀ p k b d u v q j m e w z : ℕ, 1200 < p → p.Prime → 0 < k → Even k → p.Coprime b → 0 < b → IsSquare b →
    Squarefree d → q.Prime → q ≠ 3 → q ∣ d →
    sigma 1 (p^k) = d*u^2 → sigma 1 b = d*v^2 →
    0 < j → Even j → (d*u*v)^2 = q^j*m → q.Coprime m → IsSquare m →
    Squarefree e → (∃ r : ℕ, r.Prime ∧ r ≠ 3 ∧ r ∣ e) →
    sigma 1 (q^j) = e*w^2 → sigma 1 m ≠ e*z^2

theorem main : H1 → H2 → OMA.R_oeis_a008848_R1_H3_R2_H3_R1_H2_R1.H2 := by
  intro h1 h2 p k b d u v q j m e w z hlo
  by_cases h : p ≤ 1200
  · exact h1 p k b d u v q j m e w z hlo h
  · exact h2 p k b d u v q j m e w z (Nat.lt_of_not_ge h)

end OMA.R_oeis_a008848_R1_H3_R2_H3_R1_H2_R1_H2_R1
