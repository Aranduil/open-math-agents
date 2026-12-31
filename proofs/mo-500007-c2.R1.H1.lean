import OMAReductions.R_mo_500007_c2_R1

theorem OMA.solution : OMA.R_mo_500007_c2_R1.H1 := by
  intro a p hp hndvd
  have : Fact p.Prime := ⟨hp⟩
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro h
    exact hndvd ((ZMod.natCast_eq_zero_iff a p).mp h)
  have hpow : (a : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha0
  have hcast : ((a ^ (p - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    simpa using hpow
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
