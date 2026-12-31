import OMAReductions.R_Erdos30_erdos_30_R2_H2_R3_H2_R1

/-!
Proof of `OMA.R_Erdos30_erdos_30_R2_H2_R3_H2_R1.H1`: the hypotheses `η < 0` and `0 < η`
are contradictory.
-/

theorem OMA.solution :
    OMA.R_Erdos30_erdos_30_R2_H2_R3_H2_R1.H1 :=
  fun _ hlt hgt => False.elim (lt_asymm hlt hgt)
