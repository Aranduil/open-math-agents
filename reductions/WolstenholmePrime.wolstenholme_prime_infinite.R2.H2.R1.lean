import OMAReductions.R_WolstenholmePrime_wolstenholme_prime_infinite_R2

-- Reduction WolstenholmePrime.wolstenholme_prime_infinite.R2.H2.R1 of step WolstenholmePrime.wolstenholme_prime_infinite.R2.H2
-- Credit: @adavidzh


namespace OMA.R_WolstenholmePrime_wolstenholme_prime_infinite_R2_H2_R1

open Finset
open OMA.R_WolstenholmePrime_wolstenholme_prime_infinite_R2

/-- First half. -/
def H1 : Prop :=
  { p : ℕ | (p > 7 ∧ p.Prime ∧ (p : ℤ) ∣ (bernoulli' (p - 3)).num) ∧ p % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { p : ℕ | (p > 7 ∧ p.Prime ∧ (p : ℤ) ∣ (bernoulli' (p - 3)).num) ∧ p % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    OMA.R_WolstenholmePrime_wolstenholme_prime_infinite_R2.H2 := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_WolstenholmePrime_wolstenholme_prime_infinite_R2_H2_R1
