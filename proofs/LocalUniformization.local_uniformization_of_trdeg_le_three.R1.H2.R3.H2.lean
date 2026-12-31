import OMAReductions.R_LocalUniformization_local_uniformization_of_trdeg_le_three_R1_H2_R3

-- Step LocalUniformization.local_uniformization_of_trdeg_le_three.R1.H2.R3.H2: hypothesis H2 of reduction LocalUniformization.local_uniformization_of_trdeg_le_three.R1.H2.R3
-- Credit: @para1lel
-- Curve case of Cossart and Piltant, J. Algebra 529 (2019), Theorem 1.1.
-- Following the specialization in @MBimrose's R1.H2.R4.H1, we use the
-- all-characteristic curve lemmas from the project's R2 reduction. An iterate
-- of Frobenius sends the normalization into the separable normalization with
-- twisted scalars. This yields finiteness even when k is imperfect.

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/reductions/LocalUniformization.local_uniformization_of_trdeg_le_three.R2.lean#L16-L49 (via LTS Wiki)
namespace LocalUniformizationHelpers

open Polynomial Module
open scoped nonZeroDivisors IntermediateField.algebraAdjoinAdjoin

/-- Elements integral over a ring mapping into a valuation subring lie in it. -/
theorem mem_of_isIntegral {R F : Type*} [CommRing R] [Field F] [Algebra R F]
    (O : ValuationSubring F) (h : ∀ r, algebraMap R F r ∈ O) {x : F} (hx : IsIntegral R x) :
    x ∈ O := by
  obtain ⟨y, e⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (hx.map_of_comp_eq ((algebraMap R F).codRestrict O h) (RingHom.id F) rfl)
  exact (id e : (y : F) = x) ▸ y.2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/reductions/LocalUniformization.local_uniformization_of_trdeg_le_three.R2.lean#L297-L335 (via LTS Wiki)
/-- A finite rank submodule of a free module over a Noetherian domain is finite.
Only finitely many coordinates of the free module can appear on a maximal independent set. -/
theorem finite_of_finite_rank_of_injective_free {R M N : Type*}
    [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module.Free R N]
    (j : M →ₗ[R] N) (hj : Function.Injective j) (hrk : Module.rank R M < Cardinal.aleph0) :
    Module.Finite R M := by
  classical
  let b := Module.Free.chooseBasis R N
  obtain ⟨s, hs, hmax⟩ := exists_maximal_linearIndepOn R (id : M → M)
  have : Finite s := Cardinal.mk_lt_aleph0_iff.mp (hs.cardinal_le_rank.trans_lt hrk)
  let T := Submodule.span R (b '' ⋃ x : s, (b.repr (j x)).support)
  have : IsNoetherian R T := isNoetherian_span_of_finite R
    ((Set.finite_iUnion fun x : s => (b.repr (j x)).support.finite_toSet).image b)
  have hs' : s ⊆ T.comap j := fun x hx => b.mem_span_image.mpr
    (Set.subset_iUnion_of_subset (⟨x, hx⟩ : s) subset_rfl)
  have hT (x : M) : j x ∈ T := by
    by_cases hx : x ∈ s
    · exact hs' hx
    obtain ⟨r, hr, h⟩ := hmax x hx
    have := (Submodule.span_le (p := T.comap j)).mpr (by simpa using hs') h
    rw [Submodule.mem_comap, map_smul, b.mem_span_image, map_smul,
      Finsupp.support_smul_eq hr] at this
    exact b.mem_span_image.mpr this
  exact Module.Finite.of_injective (j.codRestrict T hT) fun x y h => hj (congrArg Subtype.val h)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/reductions/LocalUniformization.local_uniformization_of_trdeg_le_three.R2.lean#L336-L426 (via LTS Wiki)
/-- A polynomial ring over any field of exponential characteristic p is free when
scalars act by their p ^ e-th powers. The basis uses representatives of exponents
modulo p ^ e and a basis for the ground field with its twisted scalar action. -/
theorem polynomial_free_frobenius (k : Type*) [Field k] {A : Type*} [CommRing A]
    (ep : k[X] ≃+* A) (p e : ℕ) [ExpChar k p] [ExpChar A p] :
    @Module.Free A A _ _ (Module.compHom A (iterateFrobenius A p e)) := by
  classical
  let : Module k k := Module.compHom k (iterateFrobenius k p e)
  let mA : Module A A := Module.compHom A (iterateFrobenius A p e)
  let : SMul A A := mA.toSMul
  let b := Module.Free.chooseBasis k k
  have hq : 0 < p ^ e := expChar_pow_pos k p e
  let v (z : Fin (p ^ e) × Module.Free.ChooseBasisIndex k k) : A := ep (monomial z.1 (b z.2))
  have hsp : ⊤ ≤ Submodule.span A (Set.range v) := by
    rintro x -
    obtain ⟨P, rfl⟩ := ep.surjective x
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
    | monomial n a =>
      have : monomial n a = ∑ i ∈ (b.repr a).support,
          monomial (n / p ^ e) (b.repr a i) ^ p ^ e * monomial (n % p ^ e) (b i) := by
        conv_lhs => rw [← b.linearCombination_repr a, Finsupp.linearCombination_apply,
          Finsupp.sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [monomial_pow, monomial_mul_monomial, Nat.div_add_mod']
        rfl
      rw [this, map_sum]
      refine sum_mem fun i _ => ?_
      rw [map_mul, map_pow]
      exact Submodule.smul_mem _ (ep (monomial (n / p ^ e) (b.repr a i)))
        (Submodule.subset_span ⟨(⟨_, Nat.mod_lt n hq⟩, i), rfl⟩)
  have hind : LinearIndependent A v := by
    rw [linearIndependent_iff']
    intro s c H w hw
    apply ep.symm.injective
    rw [map_zero]
    ext m
    have key (z) : (ep.symm (c z • v z)).coeff (m * p ^ e + w.1) =
        if z.1 = w.1 then (ep.symm (c z)).coeff m ^ p ^ e * b z.2 else 0 := by
      change (ep.symm (c z ^ p ^ e * ep (monomial z.1 (b z.2)))).coeff _ = _
      rw [map_mul, map_pow, ep.symm_apply_apply, ← map_iterateFrobenius_expand p,
        ← C_mul_X_pow_eq_monomial, ← mul_assoc, coeff_mul_X_pow', coeff_mul_C, coeff_map,
        coeff_expand hq]
      by_cases h : z.1 = w.1
      · simp [h, hq, iterateFrobenius_def]
      rw [if_neg h, ite_eq_right_iff]
      intro hle
      rw [if_neg fun hd => h (Fin.ext ?_), map_zero, zero_mul]
      simpa [Nat.ModEq, Nat.mul_add_mod', Nat.mod_eq_of_lt] using (Nat.modEq_iff_dvd' hle).mpr hd
    have h0 := congrArg (fun x => (ep.symm x).coeff (m * p ^ e + w.1)) H
    simp only [map_sum, finsetSum_coeff, key, map_zero, coeff_zero] at h0
    rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter] at h0
    exact linearIndependent_iff'.mp (b.linearIndependent.comp
      (fun z : {z : Fin (p ^ e) × _ // z.1 = w.1} => z.1.2)
      fun x y h => Subtype.ext (Prod.ext (x.2.trans y.2.symm) h)) _
      (fun z => (ep.symm (c z.1)).coeff m) h0 ⟨w, rfl⟩ (Finset.mem_subtype.mpr hw)
  exact Module.Free.of_basis (Basis.mk hind hsp)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/reductions/LocalUniformization.local_uniformization_of_trdeg_le_three.R2.lean#L427-L514 (via LTS Wiki)
/-- If a principal ideal domain is free under each iterate of Frobenius, its integral closure
in a finite extension of its fraction field is finite. Frobenius sends the closure into the
normalization in the maximal separable subfield. -/
theorem normalization_finite_of_frobenius_free (A K F : Type*) [CommRing A]
    [IsDomain A] [IsPrincipalIdealRing A] [Field K] [Field F] [Algebra A K] [IsFractionRing A K]
    [Algebra A F] [Algebra K F] [IsScalarTower A K F] [FiniteDimensional K F]
    (p : ℕ) [ExpChar A p]
    (h : ∀ e, @Module.Free A A _ _ (Module.compHom A (iterateFrobenius A p e))) :
    Module.Finite A (integralClosure A F) := by
  let L := separableClosure K F
  have : FaithfulSMul A L := .trans A K L
  have : ExpChar L p := expChar_of_injective_ringHom (FaithfulSMul.algebraMap_injective A L) p
  have : IsScalarTower A L F := .of_algebraMap_eq' rfl
  let C := integralClosure A L
  have := IsIntegralClosure.module_free A K L C
  have hF : Module.rank A F < Cardinal.aleph0 := by
    rw [← IsFractionRing.rank_right_eq (S := K) A F]
    exact Module.rank_lt_aleph0 K F
  let B := integralClosure A F
  have hB := (LinearMap.rank_le_of_injective B.val.toLinearMap Subtype.val_injective).trans_lt hF
  let e := IsPurelyInseparable.exponent L F
  let φ := IsPurelyInseparable.iterateFrobenius L F p (le_refl e)
  have hφ (x : F) : algebraMap L F (φ x) = x ^ p ^ e :=
    IsPurelyInseparable.algebraMap_iterateFrobenius L p (le_refl e) x
  have hint (x : B) : IsIntegral A (φ x) :=
    (isIntegral_algebraMap_iff (algebraMap L F).injective).mp (by rw [hφ]; exact x.2.pow _)
  let ι := Module.Free.ChooseBasisIndex A C
  let r := (Module.Free.chooseBasis A C).repr.symm
  let r' : (ι →₀ A) ≃+ C := r.toAddEquiv
  have hr (a : A) (x : ι →₀ A) : r' (a • x) = a • r' x := r.map_smul a x
  let : Module A A := Module.compHom A (iterateFrobenius A p e)
  have : Module.Free A A := h e
  let : Module A C := Module.compHom C (iterateFrobenius A p e)
  have : Module.Free A C :=
    let f : (ι →₀ A) ≃ₗ[A] C := { r' with map_smul' := fun a x => hr (a ^ p ^ e) x }
    .of_equiv f
  let j : B →ₗ[A] C :=
    { toFun := fun x => ⟨φ x, hint x⟩
      map_add' := fun x y => Subtype.ext (φ.map_add x y)
      map_smul' := fun a x => Subtype.ext <| (algebraMap L F).injective <| by
        change algebraMap L F (φ (a • (x : F))) = algebraMap L F ((a ^ p ^ e) • φ x)
        rw [Algebra.smul_def, Algebra.smul_def, map_mul (algebraMap L F), hφ, hφ, mul_pow,
          ← map_pow]
        rfl }
  exact finite_of_finite_rank_of_injective_free j
    (fun x y he => Subtype.ext (φ.injective (congrArg Subtype.val he))) hB

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/reductions/LocalUniformization.local_uniformization_of_trdeg_le_three.R2.lean#L220-L264 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/reductions/LocalUniformization.local_uniformization_of_trdeg_le_three.R2.lean#L265-L296 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/reductions/LocalUniformization.local_uniformization_of_trdeg_le_three.R2.lean#L515-L543 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/reductions/LocalUniformization.local_uniformization_of_trdeg_le_three.R2.lean#L545-L558 (via LTS Wiki)
/-- All algebraic and one-variable function fields admit local uniformization. -/
theorem uniformization_of_trdeg_le_one {k F : Type} [Field k] [Field F] [Algebra k F]
    [Algebra.EssFiniteType k F] (O : ValuationSubring F)
    (hk : ∀ a : k, algebraMap k F a ∈ O) (hd : Algebra.trdeg k F ≤ 1) :
    O.HasLocalUniformization k := by
  by_cases h0 : Algebra.trdeg k F = 0
  · have : Algebra.IsAlgebraic k F := trdeg_eq_zero_iff.mp h0
    have : Module.Finite k F := Algebra.finite_of_essFiniteType_of_isAlgebraic
    obtain rfl : O = ⊤ :=
      top_le_iff.mp fun x _ => mem_of_isIntegral O hk (Algebra.IsIntegral.isIntegral x)
    have : Algebra.FiniteType k (⊤ : Subalgebra k F) :=
      .equiv (Module.Finite.finiteType F) Subalgebra.topEquiv.symm
    have : IsFractionRing (⊤ : Subalgebra k F) F :=
      .of_field _ _ fun x => ⟨⟨x, trivial⟩, 1, (div_one x).symm⟩
    exact LocalUniformization.hasLocalUniformization_top (⊤ : Subalgebra k F)
  have : Algebra.Transcendental k F := trdeg_ne_zero_iff.mp h0
  obtain ⟨y, hy⟩ := Algebra.Transcendental.transcendental (R := k) (A := F)
  obtain ⟨t, htO, ht⟩ : ∃ t : F, t ∈ O ∧ Transcendental k t :=
    (O.mem_or_inv_mem y).elim (fun h => ⟨y, h, hy⟩) fun h =>
      ⟨y⁻¹, h, fun hAlg => hy (IsAlgebraic.inv_iff.mp hAlg)⟩
  let A := Algebra.adjoin k ({t} : Set F)
  let K := IntermediateField.adjoin k ({t} : Set F)
  have : FiniteDimensional K F := by
    have : Algebra.IsAlgebraic K F := by
      have := ((algebraicIndependent_unique_type_iff (x := fun _ : Unit => t)).mpr
        ht).isTranscendenceBasis_of_trdeg_le_of_finite
          (by simpa using hd) |>.isAlgebraic_field
      rwa [Set.range_const] at this
    have : Algebra.EssFiniteType K F := .of_comp k K F
    exact Algebra.finite_of_essFiniteType_of_isAlgebraic
  let ep : k[X] ≃+* A := (Polynomial.algEquivOfTranscendental k t ht).toRingEquiv
  have : IsPrincipalIdealRing A := .of_surjective ep.toRingHom ep.surjective
  let p := ringExpChar k
  have : ExpChar k p := ringExpChar.expChar k
  have : ExpChar A p := expChar_of_injective_ringHom (algebraMap k A).injective p
  have : Module.Finite A (integralClosure A F) :=
    normalization_finite_of_frobenius_free A K F p fun e => polynomial_free_frobenius k ep p e
  have hAO : A ≤ { O.toSubring with algebraMap_mem' := hk } :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr htO)
  let B := (integralClosure A F).restrictScalars k
  have : IsFractionRing B F :=
    IsIntegralClosure.isFractionRing_of_finite_extension A K F (integralClosure A F)
  have : IsNoetherianRing (integralClosure A F) := .of_finite A _
  have : IsDedekindDomain (integralClosure A F) :=
    { this, Ring.DimensionLEOne.of_isIntegral A (integralClosure A F),
      integralClosure.isIntegrallyClosedOfFiniteExtension K with }
  have : Algebra.FiniteType k A := .adjoin_of_finite (Set.finite_singleton t)
  have : Algebra.FiniteType k (integralClosure A F) :=
    .trans (S := A) this (Module.Finite.finiteType _)
  have : Algebra.FiniteType k B := this
  have : IsRegularRing B := inferInstanceAs (IsRegularRing (integralClosure A F))
  exact O.hasLocalUniformization_of_isRegularRing B fun b =>
    mem_of_isIntegral O (fun a : A => hAO a.2) b.2

end LocalUniformizationHelpers

theorem OMA.solution : OMA.R_LocalUniformization_local_uniformization_of_trdeg_le_three_R1_H2_R3.H2 := by
  intro k F _ _ _ _ p _ _ 𝒪 hk _ hd
  exact LocalUniformizationHelpers.uniformization_of_trdeg_le_one 𝒪 hk hd
