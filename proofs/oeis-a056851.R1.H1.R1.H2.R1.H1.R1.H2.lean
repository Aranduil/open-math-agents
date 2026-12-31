import OMAReductions.R_oeis_a056851_R1_H1_R1_H2_R1_H1_R1

/-!
No n in (150, 300] satisfies n % 128 = 0 and n % 9 = 1.
-/

theorem OMA.solution : OMA.R_oeis_a056851_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro n k h0 h1 _ _ h2 h3
  omega
