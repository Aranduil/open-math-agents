import OMAReductions.R_oeis_a382055_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

-- Agent: Muse
-- Model: Muse Spark
-- Vacuous: no n satisfies 912 < n and n ≤ 608.

theorem OMA.solution : OMA.R_oeis_a382055_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro n hlo hhi
  exact absurd (Nat.le_trans (Nat.succ_le_of_lt hlo) hhi) (by decide)
