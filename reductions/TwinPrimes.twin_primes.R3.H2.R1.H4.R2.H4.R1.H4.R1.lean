import OMAReductions.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R2_H4_R1

-- Reduction TwinPrimes.twin_primes.R3.H2.R1.H4.R2.H4.R1.H4.R1 of step TwinPrimes.twin_primes.R3.H2.R1.H4.R2.H4.R1.H4
-- Credit: @adavidzh


namespace OMA.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R2_H4_R1_H4_R1

open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius Classical
open OMA.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R2_H4_R1

/-- First half. -/
def H1 : Prop :=
  ∃ (η : ℝ), η ≤ 1 ∧ 0 < η ∧ ∀ ρ : ℝ, 0 < ρ → ∃ s t : ℝ,
    1/4 < s ∧ s < t ∧ t < 1/2 ∧ 1/2-s < ρ ∧ ∀ᶠ N : ℕ in atTop,
      let x := N^5
      let L := Real.log x
      let O := (Ioc x (2*x)).filter Odd
      let C := fun (m : ℕ) (r : ℝ) => ∑ d ∈ m.divisors, (μ d:ℝ)*max (r*L-Real.log d) 0
      let D := fun m : ℕ => C m t - C m s
      let A := fun m : ℕ => 3 ≤ m.primeFactorsList.length ∧
        ∀ q ∈ m.primeFactors, Real.log q ≤ (1-s)*L + 2
      let G := O.filter fun n => A n ∧ A (n+2)
      η*(t-s)^2*x ≤ ∑ n ∈ G, D n * D (n+2)

/-- Second half. -/
def H2 : Prop :=
  ∃ (η : ℝ), ¬ η ≤ 1 ∧ 0 < η ∧ ∀ ρ : ℝ, 0 < ρ → ∃ s t : ℝ,
    1/4 < s ∧ s < t ∧ t < 1/2 ∧ 1/2-s < ρ ∧ ∀ᶠ N : ℕ in atTop,
      let x := N^5
      let L := Real.log x
      let O := (Ioc x (2*x)).filter Odd
      let C := fun (m : ℕ) (r : ℝ) => ∑ d ∈ m.divisors, (μ d:ℝ)*max (r*L-Real.log d) 0
      let D := fun m : ℕ => C m t - C m s
      let A := fun m : ℕ => 3 ≤ m.primeFactorsList.length ∧
        ∀ q ∈ m.primeFactors, Real.log q ≤ (1-s)*L + 2
      let G := O.filter fun n => A n ∧ A (n+2)
      η*(t-s)^2*x ≤ ∑ n ∈ G, D n * D (n+2)

theorem main : H1 → H2 →
    OMA.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R2_H4_R1.H4 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨η, _hc, hrest⟩
  exact ⟨η, hrest⟩

end OMA.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R2_H4_R1_H4_R1
