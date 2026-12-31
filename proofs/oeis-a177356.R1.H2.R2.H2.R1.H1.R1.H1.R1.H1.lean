import OMAReductions.R_oeis_a177356_R1_H2_R2_H2_R1_H1_R1_H1_R1

/-!
Contradiction between b <= 150 and 257 <= b.
-/

theorem OMA.solution : OMA.R_oeis_a177356_R1_H2_R2_H2_R1_H1_R1_H1_R1.H1 := by
  intro b n s h1 h2
  omega
