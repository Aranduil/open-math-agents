import OMAReductions.R_WolstenholmePrime_wolstenholme_prime_infinite_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_WolstenholmePrime_wolstenholme_prime_infinite_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_WolstenholmePrime_wolstenholme_prime_infinite_R1_H2_R1_H2_R1.H1
  intro m heq hne
  exact (hne heq).elim
