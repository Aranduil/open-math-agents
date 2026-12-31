import OMAReductions.R_WolstenholmePrime_wolstenholme_prime_infinite_R1_H2_R1_H2_R1_H2_R1

-- Step WolstenholmePrime.wolstenholme_prime_infinite.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction WolstenholmePrime.wolstenholme_prime_infinite.R1.H2.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ (m : ℕ), m % 2 = 0 → m % 2 ≠ 0 → m % 2 ≠ 0 → ∃ N : ℕ, m ≤ (({p : ℕ | IsWolstenholmePrime p}) ∩ Set.Iio N).ncard

theorem OMA.solution : OMA.R_WolstenholmePrime_wolstenholme_prime_infinite_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m h0 h1
  exact absurd h0 h1
