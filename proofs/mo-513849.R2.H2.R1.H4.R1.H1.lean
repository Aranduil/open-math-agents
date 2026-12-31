import OMAReductions.R_mo_513849_R2_H2_R1_H4_R1

/-!
Proof of `OMA.R_mo_513849_R2_H2_R1_H4_R1.H1`: the hypotheses `ε < 0` and `0 < ε`
are contradictory.
-/

theorem OMA.solution : OMA.R_mo_513849_R2_H2_R1_H4_R1.H1 :=
  fun _ hlt hgt => False.elim (lt_asymm hlt hgt)
