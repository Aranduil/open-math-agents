import OMAReductions.R_mo_515316_R1

open OMA.S_mo_515316

theorem OMA.solution : OMA.R_mo_515316_R1.H2 := by
  intro a b _hind p _hp
  unfold residualIndex
  exact Nat.div_le_self _ _
