import OMAReductions.R_oeis_a024206_R1_H2_R1_H2_R1

/-!
Bisect H1 at p = 150.
-/

namespace OMA.R_oeis_a024206_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ p m u v : ℕ, p ≤ 150 → p.Prime → 100 < p → p ∣ m+1 → u.Prime → p < u → u < v →
    u = (2*m+1).minFac → m*(m+1) = primorial p → u*v = 2*m+1 →
    p^3 < m / m.gcd (u^2-1) → p^3 < (m+1) / (m+1).gcd (u^2-1) →
    4 ≤ (m / m.gcd (u^2-1)).primeFactors.card →
    4 ≤ ((m+1) / (m+1).gcd (u^2-1)).primeFactors.card → False

def H2 : Prop :=
  ∀ p m u v : ℕ, 150 < p → p ≤ 300 → p.Prime → 100 < p → p ∣ m+1 → u.Prime → p < u → u < v →
    u = (2*m+1).minFac → m*(m+1) = primorial p → u*v = 2*m+1 →
    p^3 < m / m.gcd (u^2-1) → p^3 < (m+1) / (m+1).gcd (u^2-1) →
    4 ≤ (m / m.gcd (u^2-1)).primeFactors.card →
    4 ≤ ((m+1) / (m+1).gcd (u^2-1)).primeFactors.card → False

theorem main : H1 → H2 → OMA.R_oeis_a024206_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 p m u v hhi
  by_cases h : p ≤ 150
  · exact h1 p m u v h
  · exact h2 p m u v (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a024206_R1_H2_R1_H2_R1_H1_R1
