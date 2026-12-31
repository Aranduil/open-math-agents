import OMAReductions.R_MathOverflow434111_restricted_prime_number_theorem_R3_H1_R1

-- Reduction MathOverflow434111.restricted_prime_number_theorem.R3.H1.R1.H2.R1 of step MathOverflow434111.restricted_prime_number_theorem.R3.H1.R1.H2
-- Credit: @adavidzh


namespace OMA.R_MathOverflow434111_restricted_prime_number_theorem_R3_H1_R1_H2_R1

open Filter Asymptotics MathOverflow434111 Nat
open OMA.R_MathOverflow434111_restricted_prime_number_theorem_R3_H1_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (ε : ℝ), ε < 0 → 0 < ε → ∀ᶠ m : ℕ in atTop,
    (((Finset.Icc 1 m).filter (fun k => Nat.Prime (S (2 * k)))).card : ℝ) ≤
      (1 + ε) * ((m : ℝ) / Real.log (m : ℝ))

/-- Second half. -/
def H2 : Prop :=
  ∀ (ε : ℝ), ¬ (ε < 0) → 0 < ε → ∀ᶠ m : ℕ in atTop,
    (((Finset.Icc 1 m).filter (fun k => Nat.Prime (S (2 * k)))).card : ℝ) ≤
      (1 + ε) * ((m : ℝ) / Real.log (m : ℝ))

theorem main : H1 → H2 →
    OMA.R_MathOverflow434111_restricted_prime_number_theorem_R3_H1_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro ε
  by_cases hc : ε < 0
  · exact @h1 ε hc
  · exact @h2 ε hc

end OMA.R_MathOverflow434111_restricted_prime_number_theorem_R3_H1_R1_H2_R1
