import OMAReductions.R_oeis_a141399_R1_H3_R1

/-!
Bisect H1 band [30, 330] at r = 180.
-/

namespace OMA.R_oeis_a141399_R1_H3_R1_H1_R1

open OMA.S_oeis_a141399
open Pell

def H1 : Prop :=
  ∀ r : ℕ, 30 ≤ r → r ≤ 180 → ∀ D : ℕ, D ∣ 6*(S_oeis_a141399.primorial r)^2 →
    ∀ u : Solution₁ (D : ℤ), IsFundamental u → Odd u.x →
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ u.y → (p : ℤ) ∣ D) →
      u.x^2 < 4*(S_oeis_a141399.primorial r : ℤ)+1

def H2 : Prop :=
  ∀ r : ℕ, 180 < r → r ≤ 330 → ∀ D : ℕ, D ∣ 6*(S_oeis_a141399.primorial r)^2 →
    ∀ u : Solution₁ (D : ℤ), IsFundamental u → Odd u.x →
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ u.y → (p : ℤ) ∣ D) →
      u.x^2 < 4*(S_oeis_a141399.primorial r : ℤ)+1

theorem main : H1 → H2 → OMA.R_oeis_a141399_R1_H3_R1.H1 := by
  intro h1 h2 r hlo hhi
  by_cases h : r ≤ 180
  · exact h1 r hlo h
  · exact h2 r (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a141399_R1_H3_R1_H1_R1
