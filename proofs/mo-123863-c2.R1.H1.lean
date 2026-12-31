import OMAReductions.R_mo_123863_c2_R1

open OMA.S_mo_123863_c2

theorem OMA.solution : OMA.R_mo_123863_c2_R1.H1 := by
  unfold OMA.R_mo_123863_c2_R1.H1
  have hK1 : K 1 = ⊥ := by
    unfold K
    have h2 : (2 : ℝ) ^ ((1 : ℝ) / (1 : ℕ)) = (2 : ℝ) := by norm_num
    rw [h2, IntermediateField.adjoin_eq_bot_iff]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨2, by norm_num⟩
  let e : K 1 ≃ₐ[ℚ] ℚ :=
    (IntermediateField.equivOfEq hK1).trans (IntermediateField.botEquiv ℚ ℝ)
  have : NumberField (K 1) :=
    { to_charZero := inferInstance
      to_finiteDimensional := e.toLinearEquiv.symm.finiteDimensional }
  let eInt : NumberField.RingOfIntegers (K 1) ≃+* NumberField.RingOfIntegers ℚ :=
    { toFun := fun x => ⟨e x.val, x.property.map e.toAlgHom⟩
      invFun := fun y => ⟨e.symm y.val, y.property.map e.symm.toAlgHom⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val)
      map_mul' := fun a b => Subtype.ext (map_mul e a.val b.val)
      map_add' := fun a b => Subtype.ext (map_add e a.val b.val) }
  let eZ : NumberField.RingOfIntegers (K 1) ≃+* ℤ :=
    eInt.trans Rat.ringOfIntegersEquiv
  exact IsPrincipalIdealRing.of_surjective eZ.symm.toRingHom eZ.symm.surjective
