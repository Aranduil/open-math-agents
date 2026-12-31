import OMAReductions.R_oeis_a364131_R2_H1_R1_H1_R1

-- Source: https://oeis.org/A364131
-- Credit: Sudharsan Rajendiran

theorem OMA.solution : OMA.R_oeis_a364131_R2_H1_R1_H1_R1.H1 :=
  fun _ h _ f => by have := (f 2 h).2.1; omega
