import OMAReductions.R_oeis_a300666_R1_H2_R1_H2_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_oeis_a300666_R1_H2_R1_H2_R1_H1_R1

open scoped NumberTheorySymbols

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 100000 < p → (p%8=1 ∨ p%8=3) →
    (∃ a b : ℤ, 0≤a ∧ 0≤b ∧
      ((p:ℤ)=a^2+50*b^2 ∧ 25*b<2*a ∨ (p:ℤ)=25*a^2+2*b^2 ∧ 6*a<b)) →
    ((p%20=1 ∨ p%20=3 ∨ p%20=7 ∨ p%20=9) →
      ∃ x y : ℤ, 0≤x ∧ 0≤y ∧ 11*y<2*x ∧
        (x^2+5*y^2=(p:ℤ) ∨ x^2+5*y^2=2*(p:ℤ))) →
    (IsSquare ((-53:ℤ) : ZMod p) →
      ∃ x y : ℤ, x^2+53*y^2=(p:ℤ) ∨ x^2+53*y^2=2*(p:ℤ)) →
    (∀ t s u v : ℤ, -20 ≤ t → t ≤ 1 → -1000 ≤ s → s ≤ 3 → 0 < u →
      ((p:ℤ)+t*u)^2≤3*u^2 →
      v^2≠(12-4*s-16*t^2)*(p:ℤ)^2 + (24*t+4*s*t-8*t^3)*(p:ℤ)*u -
         (20-12*t^2+2*t^4+s^2)*u^2) →
    ∃ r : ℕ, (∀ q ∈ r.primeFactors, q % 4 = 3 → Even (padicValNat q r)) ∧
      ((∃ a b : ℕ, b ^ 2 ≤ 3 * a ^ 2 ∧
        a ^ 4 + (3 * a ^ 2 - b ^ 2) ^ 2 + r = 3 * p ^ 4) ∨
       (∃ a b : ℕ, 3 ∣ b ^ 2 + 2 * a ^ 2 ∧
        ((b ^ 2 + 2 * a ^ 2) / 3) ^ 2 + 4 * a ^ 4 + r = 3 * p ^ 4))

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 100000 < p → (p%8=1 ∨ p%8=3) →
    (∃ a b : ℤ, 0≤a ∧ 0≤b ∧
      ((p:ℤ)=a^2+50*b^2 ∧ 25*b<2*a ∨ (p:ℤ)=25*a^2+2*b^2 ∧ 6*a<b)) →
    ((p%20=1 ∨ p%20=3 ∨ p%20=7 ∨ p%20=9) →
      ∃ x y : ℤ, 0≤x ∧ 0≤y ∧ 11*y<2*x ∧
        (x^2+5*y^2=(p:ℤ) ∨ x^2+5*y^2=2*(p:ℤ))) →
    (IsSquare ((-53:ℤ) : ZMod p) →
      ∃ x y : ℤ, x^2+53*y^2=(p:ℤ) ∨ x^2+53*y^2=2*(p:ℤ)) →
    (∀ t s u v : ℤ, -20 ≤ t → t ≤ 1 → -1000 ≤ s → s ≤ 3 → 0 < u →
      ((p:ℤ)+t*u)^2≤3*u^2 →
      v^2≠(12-4*s-16*t^2)*(p:ℤ)^2 + (24*t+4*s*t-8*t^3)*(p:ℤ)*u -
         (20-12*t^2+2*t^4+s^2)*u^2) →
    ∃ r : ℕ, (∀ q ∈ r.primeFactors, q % 4 = 3 → Even (padicValNat q r)) ∧
      ((∃ a b : ℕ, b ^ 2 ≤ 3 * a ^ 2 ∧
        a ^ 4 + (3 * a ^ 2 - b ^ 2) ^ 2 + r = 3 * p ^ 4) ∨
       (∃ a b : ℕ, 3 ∣ b ^ 2 + 2 * a ^ 2 ∧
        ((b ^ 2 + 2 * a ^ 2) / 3) ^ 2 + 4 * a ^ 4 + r = 3 * p ^ 4))

theorem main : H1 → H2 → OMA.R_oeis_a300666_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 p
  by_cases h : p ≤ 300
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a300666_R1_H2_R1_H2_R1_H1_R1
