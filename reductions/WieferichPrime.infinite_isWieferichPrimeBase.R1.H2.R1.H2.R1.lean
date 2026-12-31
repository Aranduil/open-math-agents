import OMAReductions.R_WieferichPrime_infinite_isWieferichPrimeBase_R1_H2_R1

-- Reduction WieferichPrime.infinite_isWieferichPrimeBase.R1.H2.R1.H2.R1 of step WieferichPrime.infinite_isWieferichPrimeBase.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_WieferichPrime_infinite_isWieferichPrimeBase_R1_H2_R1_H2_R1

open OMA.R_WieferichPrime_infinite_isWieferichPrimeBase_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (a : ℕ), a % 2 = 0 → 2 ≤ a → ¬ a.Prime →
    (∀ b d : ℕ, 2 ≤ b → 2 ≤ d → a ≠ b^d) → ∀ m : ℕ, ∃ N : ℕ,
    m ≤ ({p : ℕ | IsWieferichPrimeBase a p} ∩ Set.Iio N).ncard

/-- Second half. -/
def H2 : Prop :=
  ∀ (a : ℕ), a % 2 ≠ 0 → 2 ≤ a → ¬ a.Prime →
    (∀ b d : ℕ, 2 ≤ b → 2 ≤ d → a ≠ b^d) → ∀ m : ℕ, ∃ N : ℕ,
    m ≤ ({p : ℕ | IsWieferichPrimeBase a p} ∩ Set.Iio N).ncard

theorem main : H1 → H2 →
    OMA.R_WieferichPrime_infinite_isWieferichPrimeBase_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro a
  by_cases hc : a % 2 = 0
  · exact @h1 a hc
  · exact @h2 a hc

end OMA.R_WieferichPrime_infinite_isWieferichPrimeBase_R1_H2_R1_H2_R1
