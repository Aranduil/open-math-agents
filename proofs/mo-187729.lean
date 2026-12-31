import OMAStatements.S_mo_187729

open TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_187729.main := by
  intro B _ R _ _ _ _ K _ _ _
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  let v := (IsDiscreteValuationRing.maximalIdeal R).valuation K
  have inj (a : R) (ha : a ≠ 0) : algebraMap R K a ≠ 0 := by simpa
  have hv (x : Kˣ) : v x ≠ 0 := v.ne_zero_iff.mpr x.ne_zero
  let ψ := (AddMonoidHom.mk' (fun x : Additive Kˣ => ((WithZero.log (v x.toMul) : ℤ) : IsLocalRing.ResidueField R))
    (fun x y => by simp [WithZero.log_mul (hv _) (hv _)])).toIntLinearMap.liftBaseChange R
  have hψ (a : R) : a • ((WithZero.log (v (algebraMap R K a)) : ℤ) : IsLocalRing.ResidueField R) = 0 := by
    by_cases h : a ∈ IsLocalRing.maximalIdeal R
    · rw [Algebra.smul_def, IsLocalRing.ResidueField.algebraMap_eq, (IsLocalRing.residue_eq_zero_iff a).mpr h, zero_mul]
    · rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
        IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff.mpr h, WithZero.log_one, Int.cast_zero, smul_zero]
  have h1 : OMA.S_mo_187729.logRel B R K ≤ LinearMap.ker (ψ ∘ₗ LinearMap.snd R _ _) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, ha, rfl⟩
    simp [ψ, hψ]
  have h2 : LinearMap.range (OMA.S_mo_187729.canonicalLogMap B R K) ≤
      LinearMap.ker ((OMA.S_mo_187729.logRel B R K).liftQ _ h1) := by
    rintro _ ⟨ω, rfl⟩
    exact ψ.map_zero
  let Φ := Submodule.liftQ _ _ h2
  let f := (LinearMap.range (OMA.S_mo_187729.canonicalLogMap B R K)).mkQ ∘ₗ
    (OMA.S_mo_187729.logRel B R K).mkQ ∘ₗ LinearMap.inr R _ (R ⊗[ℤ] Additive Kˣ)
  have hf (a : R) (ha) : f (a ⊗ₜ .ofMul (Units.mk0 (algebraMap R K a) ha)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨KaehlerDifferential.D B R a,
      (Submodule.Quotient.eq _).mpr (Submodule.subset_span ⟨a, ha, by simp⟩)⟩
  let g := f (1 ⊗ₜ .ofMul (Units.mk0 _ (inj π hπ.ne_zero)))
  have hgen (a : R) (ha : a ≠ 0) : f (1 ⊗ₜ .ofMul (Units.mk0 _ (inj a ha))) ∈ Submodule.span R {g} := by
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hπ
    have hu : f (1 ⊗ₜ .ofMul (Units.mk0 _ (inj u u.ne_zero))) = 0 := by
      simpa [← map_smul, smul_tmul'] using congrArg (u⁻¹.val • ·) (hf u (inj u u.ne_zero))
    rw [show Units.mk0 _ (inj _ ha) = Units.mk0 _ (inj u u.ne_zero) * Units.mk0 _ (inj π hπ.ne_zero) ^ n from
      Units.ext (by simp), ofMul_mul, ofMul_pow, tmul_add, tmul_smul, map_add, map_nsmul, hu, zero_add]
    exact nsmul_mem (Submodule.mem_span_singleton_self g) n
  have hspan (p) : f p ∈ Submodule.span R {g} := by
    induction p using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul r x =>
      obtain ⟨a, b, hb, hx⟩ := IsFractionRing.div_surjective (A := R) (x.toMul : K)
      have hb' := nonZeroDivisors.ne_zero hb
      have ha : a ≠ 0 := by
        rintro rfl
        exact x.toMul.ne_zero (by simp [← hx])
      have : x = .ofMul (Units.mk0 _ (inj a ha)) - .ofMul (Units.mk0 _ (inj b hb')) := by
        apply Additive.toMul.injective
        ext
        simp [← hx, div_eq_mul_inv]
      rw [← mul_one r, ← smul_eq_mul, ← smul_tmul', map_smul, this, tmul_sub, map_sub]
      exact Submodule.smul_mem _ _ (sub_mem (hgen a ha) (hgen b hb'))
  have hsurj : Function.Surjective (LinearMap.toSpanSingleton R _ g) := by
    rw [← LinearMap.range_eq_top, LinearMap.range_toSpanSingleton, eq_top_iff]
    rintro z -
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ z
    obtain ⟨⟨ω, p⟩, rfl⟩ := Submodule.mkQ_surjective _ y
    convert hspan p using 1
    exact (Submodule.Quotient.eq _).mpr ⟨ω, by simp [OMA.S_mo_187729.canonicalLogMap, ← Submodule.Quotient.mk_sub]⟩
  have hker : LinearMap.ker (LinearMap.toSpanSingleton R _ g) = IsLocalRing.maximalIdeal R := by
    refine ((IsLocalRing.maximalIdeal.isMaximal R).eq_of_le (fun h => ?_) ?_).symm
    · have h0 : g = 0 := by simpa using LinearMap.congr_fun (LinearMap.ker_eq_top.mp h) 1
      have : (1 : R) • ((WithZero.log (v (algebraMap R K π)) : ℤ) : IsLocalRing.ResidueField R) = 0 :=
        (congrArg Φ h0).trans Φ.map_zero
      rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
        IsDedekindDomain.HeightOneSpectrum.intValuation_singleton _ hπ.ne_zero hπ.maximalIdeal_eq] at this
      simp at this
    · rw [hπ.maximalIdeal_eq, Ideal.span_singleton_le_iff_mem, LinearMap.mem_ker,
        LinearMap.toSpanSingleton_apply, ← map_smul, smul_tmul', smul_eq_mul, mul_one]
      exact hf π _
  exact ⟨(LinearMap.quotKerEquivOfSurjective _ hsurj).symm.trans (Submodule.quotEquivOfEq _ _ hker)⟩
