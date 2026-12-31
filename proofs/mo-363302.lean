import OMAStatements.S_mo_363302

-- Problem: mo-363302 (statement written in this run, statements/mo-363302.lean)
-- Credit: @julianibarz

theorem OMA.solution : type_of% @OMA.S_mo_363302.main := by
  intro G V _ _ _ _ _ K _ P hP e h0 hpow hdecomp K1 hK1 hle g hg
  obtain ⟨⟨k, v⟩, rfl⟩ := hdecomp g
  change (k : G) * (e v : G) ∈ K1 at hg
  have hev : (e v : G) ∈ K1 := by
    simpa using K1.mul_mem (K1.inv_mem (hle k.property)) hg
  have hcompact : IsCompact (e ⁻¹' (Subtype.val ⁻¹' (K1 : Set G))) :=
    e.isCompact_preimage.mpr (hP.isClosedEmbedding_subtypeVal.isCompact_preimage hK1)
  obtain ⟨C, hC⟩ := hcompact.isBounded.exists_norm_le
  have hv : v = 0 := by
    by_contra hne
    have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hne
    obtain ⟨n, hn⟩ := exists_nat_gt (C / ‖v‖)
    have hmem : n • v ∈ e ⁻¹' (Subtype.val ⁻¹' (K1 : Set G)) := by
      change (e (n • v) : G) ∈ K1
      rw [hpow]
      exact K1.pow_mem hev n
    have hbound := hC (n • v) hmem
    rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast] at hbound
    exact (not_lt_of_ge hbound) ((div_lt_iff₀ hpos).mp hn)
  change (k : G) * (e v : G) ∈ K
  rw [hv, h0, mul_one]
  exact k.property
