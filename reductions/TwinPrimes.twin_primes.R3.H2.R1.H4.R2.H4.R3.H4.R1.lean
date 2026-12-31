import OMAReductions.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R2_H4_R3

-- Reduction TwinPrimes.twin_primes.R3.H2.R1.H4.R2.H4.R3.H4.R1 of step TwinPrimes.twin_primes.R3.H2.R1.H4.R2.H4.R3.H4
-- Credit: @adavidzh


namespace OMA.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R2_H4_R3_H4_R1

open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius Classical
open OMA.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R2_H4_R3

/-- First half. -/
def H1 : Prop :=
  ∃ (C : ℕ), C % 2 = 0 ∧ 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    let x := N^5
    let r := Nat.sqrt (Nat.log 2 x / 16)
    let U := fun m : ℕ => m.primesLE \ (2^r:ℕ).primesLE
    let low := fun m : ℕ => 2 * (∏ p ∈ U m, (p-1)) ≤ ∏ p ∈ U m, p
    ∀ y : ℕ, low y → (∀ m < y, ¬ low m) →
      let P := U y
      let O := (Ioc x (2*x)).filter Odd
      let E := O.filter fun n => ¬ n.Prime ∧ ¬ (n+2).Prime
      let free := fun n : ℕ => ∀ p ∈ P, ¬p ∣ n
      let same := fun n : ℕ => (free n ↔ free (n+2))
      let S := ((E.filter same).card:ℤ) - ((E.filter fun n => ¬same n).card:ℤ)
      (x:ℤ) ≤ C * (Nat.log 2 x:ℤ)^2 * S

/-- Second half. -/
def H2 : Prop :=
  ∃ (C : ℕ), C % 2 ≠ 0 ∧ 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    let x := N^5
    let r := Nat.sqrt (Nat.log 2 x / 16)
    let U := fun m : ℕ => m.primesLE \ (2^r:ℕ).primesLE
    let low := fun m : ℕ => 2 * (∏ p ∈ U m, (p-1)) ≤ ∏ p ∈ U m, p
    ∀ y : ℕ, low y → (∀ m < y, ¬ low m) →
      let P := U y
      let O := (Ioc x (2*x)).filter Odd
      let E := O.filter fun n => ¬ n.Prime ∧ ¬ (n+2).Prime
      let free := fun n : ℕ => ∀ p ∈ P, ¬p ∣ n
      let same := fun n : ℕ => (free n ↔ free (n+2))
      let S := ((E.filter same).card:ℤ) - ((E.filter fun n => ¬same n).card:ℤ)
      (x:ℤ) ≤ C * (Nat.log 2 x:ℤ)^2 * S

theorem main : H1 → H2 →
    OMA.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R2_H4_R3.H4 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨C, _hc, hrest⟩
  exact ⟨C, hrest⟩

end OMA.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R2_H4_R3_H4_R1
