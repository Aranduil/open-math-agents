import OMAReductions.R_oeis_a141399_R1_H2_R1_H2_R1

/-!
Refine H2 at D = 1200.
-/

namespace OMA.R_oeis_a141399_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a141399
open Pell

def H1 : Prop :=
  ∀ D : ℕ, 600 < D → D ≤ 1200 → D ∣ 6*(S_oeis_a141399.primorial 29)^2 →
    ∀ u : Solution₁ (D : ℤ), IsFundamental u → Odd u.x →
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ u.y → (p : ℤ) ∣ D) →
      u.x < 572990042167693644135641

def H2 : Prop :=
  ∀ D : ℕ, 1200 < D → D ∣ 6*(S_oeis_a141399.primorial 29)^2 →
    ∀ u : Solution₁ (D : ℤ), IsFundamental u → Odd u.x →
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ u.y → (p : ℤ) ∣ D) →
      u.x < 572990042167693644135641

theorem main : H1 → H2 → OMA.R_oeis_a141399_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 D hlo
  by_cases h : D ≤ 1200
  · exact h1 D hlo h
  · exact h2 D (Nat.lt_of_not_ge h)

end OMA.R_oeis_a141399_R1_H2_R1_H2_R1_H2_R1
