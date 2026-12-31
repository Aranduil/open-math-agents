import OMAReductions.R_WieferichPrime_infinite_isWieferichPrimeBase_R3_H2_R1

theorem OMA.solution : OMA.R_WieferichPrime_infinite_isWieferichPrimeBase_R3_H2_R1.H1 := by
  unfold OMA.R_WieferichPrime_infinite_isWieferichPrimeBase_R3_H2_R1.H1
  intros
  exfalso
  first | omega | linarith
