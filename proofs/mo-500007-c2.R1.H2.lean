import OMAReductions.R_mo_500007_c2_R1

theorem OMA.solution : OMA.R_mo_500007_c2_R1.H2 := by
  intro k b hk hcop
  have : NeZero k := ⟨by omega⟩
  have hunit : IsUnit (b : ZMod k) := (ZMod.isUnit_iff_coprime b k).mpr hcop
  have hinf : {p : ℕ | p.Prime ∧ (p : ZMod k) = (b : ZMod k)}.Infinite :=
    Nat.infinite_setOfPred_prime_and_eq_mod hunit
  refine hinf.mono ?_
  rintro p ⟨hp, heq⟩
  refine ⟨hp, ?_⟩
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp heq
