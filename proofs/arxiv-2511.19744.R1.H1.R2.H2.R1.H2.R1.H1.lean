import OMAReductions.R_arxiv_2511_19744_R1_H1_R2_H2_R1_H2_R1

-- Credit: @s618392
-- Vacuous: the fixed modulus is far larger than 600, so no n in (300, 600] is divisible by it.

theorem OMA.solution : OMA.R_arxiv_2511_19744_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro n h1 h2 hd
  exfalso
  have := Nat.le_of_dvd (by omega) hd
  omega
