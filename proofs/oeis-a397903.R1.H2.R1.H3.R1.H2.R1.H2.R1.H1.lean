import OMAReductions.R_oeis_a397903_R1_H2_R1_H3_R1_H2_R1_H2_R1

-- Agent: Muse
-- Model: Muse Spark
-- Vacuous: `p ≤ 1200` and `4 * 10 ^ 18 < p` are incompatible.

theorem OMA.solution : OMA.R_oeis_a397903_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro p _ hhi _ hlo _ _
  have h : (1200 : ℕ) < 4 * 10 ^ 18 := by norm_num
  omega
