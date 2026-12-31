import OMAStatements.S_mo_375313

open OMA.S_mo_375313 groupCohomology QuotientGroup

theorem OMA.solution : type_of% @OMA.S_mo_375313.main := by
  intro k K _ _ _ _ _ _
  let : FiniteDimensional k K := Module.Finite.of_restrictScalars_finite ℚ k K
  have hs : Function.Surjective (invariantDelta k K) := by
    intro f
    obtain ⟨x, hx⟩ := isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units f.val f.property.1
    have he : delta k K x = f.val := funext hx
    refine ⟨⟨x, ?_⟩, Subtype.ext he⟩
    change delta k K x ∈ unitCocycles k K
    rw [he]
    exact f.property
  have hk : (invariantDelta k K).ker = baseGenerators k K := by
    ext x
    rw [MonoidHom.mem_ker, Subtype.ext_iff]
    change delta k K x.val = 1 ↔ ∃ y : kˣ,
      Units.map (algebraMap k K).toMonoidHom y = x.val
    constructor
    · intro h
      have hf : ∀ σ : K ≃ₐ[k] K, σ (x.val : K) = (x.val : K) := by
        intro σ
        have hσ : (σ • x.val) / x.val = 1 := congrFun h σ
        exact congrArg Units.val (div_eq_one.mp hσ)
      obtain ⟨a, ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := k) (x.val : K)).mpr hf
      have ha0 : a ≠ 0 := by
        intro hz
        exact x.val.ne_zero (by rw [← ha, hz, map_zero])
      exact ⟨Units.mk0 a ha0, Units.ext ha⟩
    · rintro ⟨y, hy⟩
      rw [← hy]
      funext σ
      apply div_eq_one.mpr
      exact Units.ext (σ.commutes (y : k))
  let q := mk' ((integralGenerators k K).map (invariantDelta k K))
  have hq : Function.Surjective (q.comp (invariantDelta k K)) :=
    (mk'_surjective _).comp hs
  refine ⟨(quotientKerEquivOfSurjective _ hq).symm.trans (quotientMulEquivOfEq ?_)⟩
  simp [q, ← MonoidHom.comap_ker, Subgroup.comap_map_eq, hk]
