import OMAReductions.R_oeis_a397903_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- The inherited lower cutoff lies above the entire requested interval. -/

theorem OMA.solution : OMA.R_oeis_a397903_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro p _ hi _ lo
  have hcut : (600 : ℕ) ≤ 4 * 10 ^ 18 := by decide
  exact (lo.not_ge (hi.trans hcut)).elim
