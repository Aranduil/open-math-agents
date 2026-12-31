import OMAReductions.R_oeis_a002385_R3_H2_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-! A four-digit gap is impossible when p itself has at most three digits. -/

theorem OMA.solution : OMA.R_oeis_a002385_R3_H2_R1_H1_R1.H2 := by
  intro p m g _ hp _ _ hg hd hgap
  have hlen : (Nat.digits 10 p).length ≤ 3 :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) p).mpr
      (lt_of_le_of_lt hp (by decide))
  omega
