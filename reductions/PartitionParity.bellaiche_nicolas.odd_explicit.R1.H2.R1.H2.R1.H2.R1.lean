import OMAReductions.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1_H2_R1_H2_R1

namespace OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1_H2_R1_H2_R1_H2_R1

open Finset Real
open scoped Classical

def H1 : Prop :=
  ∀ bound : ℝ, exp (exp 24) < bound →
    let logHeight := log (log bound)
    ∀ exponent height : ℕ, exponent ≤ 2 → height + 1 = 2 ^ exponent → 4 ≤ height →
      logHeight ≤ 8 * (height : ℝ) → 4 * ((height : ℝ) - 1) < logHeight →
      let places := range (exponent + 1)
      let count := ((range (⌊bound⌋₊ + 1)).filter fun degree =>
        Odd (((places.finsuppAntidiag degree).filter fun parts =>
          ∀ place ∈ places, ∃ root : ℕ, parts place = 4 ^ place * (2 * root + 1) ^ 2).card)).card
      let order := height - 1
      0.05 * π ^ 2 * bound * (logHeight - log logHeight) ^ order ≤
        (count : ℝ) * ((order.factorial : ℝ) * 4 ^ (order + 1)) * log bound

def H2 : Prop :=
  ∀ bound : ℝ, exp (exp 24) < bound →
    let logHeight := log (log bound)
    ∀ exponent height : ℕ, 3 ≤ exponent → height + 1 = 2 ^ exponent → 4 ≤ height →
      logHeight ≤ 8 * (height : ℝ) → 4 * ((height : ℝ) - 1) < logHeight →
      let places := range (exponent + 1)
      let count := ((range (⌊bound⌋₊ + 1)).filter fun degree =>
        Odd (((places.finsuppAntidiag degree).filter fun parts =>
          ∀ place ∈ places, ∃ root : ℕ, parts place = 4 ^ place * (2 * root + 1) ^ 2).card)).card
      let order := height - 1
      0.05 * π ^ 2 * bound * (logHeight - log logHeight) ^ order ≤
        (count : ℝ) * ((order.factorial : ℝ) * 4 ^ (order + 1)) * log bound

theorem main :
    H1 → H2 →
      OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 bound hb
  dsimp only
  intro exponent height hpow h4 hhi hlo
  by_cases hexp : exponent ≤ 2
  · exact h1 bound hb exponent height hexp hpow h4 hhi hlo
  · exact h2 bound hb exponent height (by omega) hpow h4 hhi hlo

end OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1_H2_R1_H2_R1_H2_R1
