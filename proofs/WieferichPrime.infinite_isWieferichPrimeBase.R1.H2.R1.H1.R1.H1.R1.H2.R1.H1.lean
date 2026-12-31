import OMAReductions.R_WieferichPrime_infinite_isWieferichPrimeBase_R1_H2_R1_H1_R1_H1_R1_H2_R1

-- Step WieferichPrime.infinite_isWieferichPrimeBase.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction WieferichPrime.infinite_isWieferichPrimeBase.R1.H2.R1.H1.R1.H1.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ (a : ℕ), a % 2 = 0 → a % 2 ≠ 0 → a ≤ 300 → a.Prime → ∀ m : ℕ, ∃ N : ℕ, m ≤ ({p : ℕ | IsWieferichPrimeBase a p} ∩ Set.Iio N).ncard

theorem OMA.solution : OMA.R_WieferichPrime_infinite_isWieferichPrimeBase_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro a h0 h1
  exact absurd h0 h1
