import OMAReductions.R_WieferichPrime_infinite_isWieferichPrimeBase_R1_H2_R1_H1_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_WieferichPrime_infinite_isWieferichPrimeBase_R1_H2_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_WieferichPrime_infinite_isWieferichPrimeBase_R1_H2_R1_H1_R1_H2_R1.H1
  intro a ha hgt hp
  have hd : 2 ∣ a := Nat.dvd_of_mod_eq_zero ha
  rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega