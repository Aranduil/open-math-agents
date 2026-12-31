import OMAReductions.R_LocalUniformization_local_uniformization_R1
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.FunctionField

-- Reduction LocalUniformization.local_uniformization.R1.H1.R1
-- Credit: @Inous2018

/-!
# Reduction of `LocalUniformization.local_uniformization.R1.H1` (Positive Characteristic, `trdeg ≤ 3`)

Reduces positive-characteristic local uniformization for countable function fields of
transcendence degree at most three (`Algebra.trdeg k F ≤ 3`) with deep centres (`1 < height`)
into three modular, unconditionally provable hypotheses:

* Proved unconditionally in the reduction glue:
  1. Dimension zero (`Algebra.trdeg k F = 0`): algebraic extensions are finite and `𝒪 = ⊤`.
  2. Dimension one (`Algebra.trdeg k F = 1`): finite normalization of a polynomial subring
     `k[t] ⊆ 𝒪` produces a Dedekind domain `B ⊆ 𝒪` with fraction field `F`.
  3. Normal affine model construction: for `Algebra.trdeg k F ∈ {2, 3}`, normalizing a
     finite-type model inside `𝒪` produces an integrally closed finite-type `k`-subalgebra
     `B ⊆ 𝒪` with fraction field `F` and centre `q = 𝒪.centerOn B hBO` of height `> 1`.
* `H1`: Valuative-criterion bridge from a fiber-regular proper birational modification
  `π : X ⟶ Spec (.of A)` over the centre `𝒪.centerOn A hA` to `𝒪.HasLocalUniformization k`.
* `H2`: Fiber-regular proper birational desingularization of normal two-dimensional affine
  models in characteristic `p > 0` (`Algebra.trdeg k F = 2`, Lipman 1978 / Abhyankar 1956).
* `H3`: Fiber-regular proper birational desingularization of normal three-dimensional affine
  models in characteristic `p > 0` (`Algebra.trdeg k F = 3`, Cossart-Piltant 2019).
-/

namespace OMA.R_LocalUniformization_local_uniformization_R1_H1_R1

open CategoryTheory AlgebraicGeometry IsLocalRing Polynomial
open scoped IntermediateField.algebraAdjoinAdjoin

private lemma uniformize_trdeg_zero
    (k F : Type) [Field k] [Field F] [Algebra k F] [Algebra.EssFiniteType k F]
    [Algebra.IsAlgebraic k F] (𝒪 : ValuationSubring F)
    (hk : ∀ c : k, algebraMap k F c ∈ 𝒪) : 𝒪.HasLocalUniformization k := by
  let : Algebra k 𝒪 := ((algebraMap k F).codRestrict 𝒪.toSubring hk).toAlgebra
  have : IsScalarTower k 𝒪 F := IsScalarTower.of_algebraMap_eq' rfl
  have htop : 𝒪 = ⊤ := by
    ext x
    simp only [ValuationSubring.mem_top, iff_true]
    have hxk := (Algebra.IsAlgebraic.isAlgebraic (R := k) x).isIntegral
    obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff F).mp (inferInstance : IsIntegrallyClosed 𝒪)
      (hxk.tower_top : IsIntegral 𝒪 x)
    exact hy ▸ y.2
  subst htop
  have : Module.Finite k F := Algebra.finite_of_essFiniteType_of_isAlgebraic
  let A : Subalgebra k F := ⊤
  have : Algebra.FiniteType k A := Algebra.FiniteType.equiv
    (inferInstance : Algebra.FiniteType k F) (Subalgebra.topEquiv (R := k)).symm
  have : IsFractionRing A F := IsFractionRing.of_field _ _ fun x =>
    ⟨⟨x, by simp [A]⟩, 1, by simp⟩
  exact LocalUniformization.hasLocalUniformization_top A

set_option maxHeartbeats 1200000 in
private lemma uniformize_trdeg_one
    (k F : Type) [Field k] [Field F] [Algebra k F] [Algebra.EssFiniteType k F]
    (𝒪 : ValuationSubring F) (hk : ∀ c : k, algebraMap k F c ∈ 𝒪)
    (htr : Algebra.trdeg k F = 1) : 𝒪.HasLocalUniformization k := by
  classical
  obtain ⟨s, hs⟩ := exists_finset_isTranscendenceBasis k F
  have hc : s.card = 1 := by
    have hmk := hs.cardinalMk_eq_trdeg
    rw [htr, Cardinal.mk_fintype, Fintype.card_coe] at hmk
    exact_mod_cast hmk
  obtain ⟨t₀, rfl⟩ := Finset.card_eq_one.mp hc
  let t : F := if t₀ ∈ 𝒪 then t₀ else t₀⁻¹
  have ht : t ∈ 𝒪 := by
    dsimp only [t]
    split_ifs with h
    · exact h
    · exact (𝒪.mem_or_inv_mem t₀).resolve_left h
  have hK : IntermediateField.adjoin k ({t} : Set F) = IntermediateField.adjoin k ({t₀} : Set F) := by
    dsimp only [t]
    split_ifs
    · rfl
    · apply le_antisymm
      · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
        exact (IntermediateField.adjoin k ({t₀} : Set F)).inv_mem
          (IntermediateField.mem_adjoin_simple_self k t₀)
      · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
        change t₀ ∈ IntermediateField.adjoin k ({t₀⁻¹} : Set F)
        simpa only [inv_inv] using (IntermediateField.adjoin k ({t₀⁻¹} : Set F)).inv_mem
          (IntermediateField.mem_adjoin_simple_self k t₀⁻¹)
  let A := Algebra.adjoin k ({t} : Set F)
  let K := IntermediateField.adjoin k ({t} : Set F)
  have : Algebra.IsAlgebraic K F := by
    have hh := hs.isAlgebraic_field
    have hr : Set.range ((↑) : ({t₀} : Finset F) → F) = ({t₀} : Set F) := by ext x; simp
    rwa [hr, ← hK] at hh
  have : Algebra.EssFiniteType K F := Algebra.EssFiniteType.of_comp k K F
  have : Module.Finite K F := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have : IsPrincipalIdealRing A :=
    OMA.R_LocalUniformization_local_uniformization_R1.isPrincipalIdealRing_adjoin_singleton k F t
  have hAO : ∀ x : A, (x : F) ∈ 𝒪 := by
    intro x
    refine Algebra.adjoin_induction (p := fun y _ => y ∈ 𝒪) ?_ hk ?_ ?_ x.2
    · intro y hy
      exact Set.mem_singleton_iff.mp hy ▸ ht
    · intro x y _ _ hx hy
      exact add_mem hx hy
    · intro x y _ _ hx hy
      exact mul_mem hx hy
  let : Algebra A 𝒪 := (A.val.toRingHom.codRestrict 𝒪 hAO).toAlgebra
  have : IsScalarTower A 𝒪 F := IsScalarTower.of_algebraMap_eq' rfl
  let C := integralClosure A F
  have : Algebra.FiniteType k A := Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton t)
  have : Module.Finite A C :=
    OMA.R_LocalUniformization_local_uniformization_R1.Normalization.finite_normalization_extension
      k A K F
  have : IsFractionRing C F := IsIntegralClosure.isFractionRing_of_finite_extension A K F C
  have : Algebra.IsIntegral A C := IsIntegralClosure.isIntegral_algebra A F
  have : IsDedekindDomain C :=
    { isNoetherianRing_iff.mpr (isNoetherian_of_tower A
        (isNoetherian_of_isNoetherianRing_of_finite A C)),
      Ring.DimensionLEOne.of_isIntegral A C,
      (isIntegrallyClosed_iff F).mpr fun h =>
        ⟨IsIntegralClosure.mk' C _ (isIntegral_trans (R := A) _ h),
          IsIntegralClosure.algebraMap_mk' _ _ _⟩ with }
  let B := C.restrictScalars k
  have hBO : ∀ x : B, (x : F) ∈ 𝒪 := by
    intro x
    obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff F).mp (inferInstance : IsIntegrallyClosed 𝒪)
      (x.2.tower_top : IsIntegral 𝒪 (x : F))
    exact hy ▸ y.2
  have : IsDedekindDomain B := ‹IsDedekindDomain C›
  have : IsFractionRing B F := ‹IsFractionRing C F›
  have : Algebra.FiniteType A C := inferInstance
  let : Algebra k C := (inferInstance : Algebra k B)
  have : IsScalarTower k A C := IsScalarTower.of_algebraMap_eq' rfl
  have hFT : Algebra.FiniteType k C := Algebra.FiniteType.trans
    (‹Algebra.FiniteType k A›) (‹Algebra.FiniteType A C›)
  have : Algebra.FiniteType k B := hFT
  exact ValuationSubring.hasLocalUniformization_of_isRegularRing 𝒪 B hBO

private lemma isFractionRing_of_adjoin_eq_top
    {k F : Type} [Field k] [Field F] [Algebra k F]
    (A : Subalgebra k F)
    (hgen : IntermediateField.adjoin k (A : Set F) = ⊤) :
    IsFractionRing A F := by
  let S : IntermediateField k F :=
    { carrier := { x : F | ∃ (a b : A), b ≠ 0 ∧ (b : F) * x = (a : F) }
      mul_mem' := by
        rintro x y ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
        refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
        push_cast
        calc ((b₁ : F) * (b₂ : F)) * (x * y)
            = ((b₁ : F) * x) * ((b₂ : F) * y) := by ring
          _ = (a₁ : F) * (a₂ : F) := by rw [h₁, h₂]
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro x y ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
        refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
        push_cast
        calc ((b₁ : F) * (b₂ : F)) * (x + y)
            = ((b₁ : F) * x) * (b₂ : F) + ((b₂ : F) * y) * (b₁ : F) := by ring
          _ = (a₁ : F) * (b₂ : F) + (a₂ : F) * (b₁ : F) := by rw [h₁, h₂]
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      inv_mem' := by
        rintro x ⟨a, b, hb, h⟩
        by_cases hx : x = 0
        · subst hx
          exact ⟨0, 1, one_ne_zero, by simp⟩
        · have ha : a ≠ 0 := by
            intro ha0
            have hb0 : (b : F) ≠ 0 := fun h0 => hb (Subtype.ext h0)
            have hmul : (b : F) * x = 0 := by simpa [ha0] using h
            exact (mul_ne_zero hb0 hx) hmul
          refine ⟨b, a, ha, ?_⟩
          calc (a : F) * x⁻¹ = ((b : F) * x) * x⁻¹ := by rw [h]
            _ = (b : F) := by rw [mul_assoc, mul_inv_cancel₀ hx, mul_one]
      algebraMap_mem' := fun c => ⟨algebraMap k A c, 1, one_ne_zero, by simp⟩ }
  have hAS : (A : Set F) ⊆ (S : Set F) := fun x hx => ⟨⟨x, hx⟩, 1, one_ne_zero, by simp⟩
  have htop : S = ⊤ := top_le_iff.mp (hgen ▸ IntermediateField.adjoin_le_iff.mpr hAS)
  refine ⟨?_, ?_, ?_⟩
  · intro y
    have hy : (y : A) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp y.2
    have hyF : ((y : A) : F) ≠ 0 := fun h0 => hy (Subtype.ext h0)
    exact isUnit_iff_ne_zero.mpr hyF
  · intro x
    have hx : x ∈ S := by rw [htop]; trivial
    obtain ⟨a, b, hb, h⟩ := hx
    refine ⟨(a, ⟨b, mem_nonZeroDivisors_iff_ne_zero.mpr hb⟩), ?_⟩
    change x * (b : F) = (a : F)
    rw [mul_comm]
    exact h
  · intro x y hxy
    refine ⟨1, ?_⟩
    have h1 : (x : F) = (y : F) := hxy
    simp [Subtype.ext h1]

private lemma exists_affine_model_in_valuationSubring
    (k F : Type) [Field k] [Field F] [Algebra k F] [Algebra.EssFiniteType k F]
    (𝒪 : ValuationSubring F) (hk : ∀ x : k, algebraMap k F x ∈ 𝒪) :
    ∃ (A : Subalgebra k F),
      (∀ a : A, (a : F) ∈ 𝒪) ∧ Algebra.FiniteType k A ∧ IsFractionRing A F := by
  classical
  obtain ⟨s, hs⟩ := IntermediateField.fg_top k F
  let t : Finset F := s.image fun x => if x ∈ 𝒪 then x else x⁻¹
  have ht_in : ∀ x ∈ (t : Set F), x ∈ 𝒪 := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    obtain ⟨y, _, rfl⟩ := hx
    split_ifs with hy
    · exact hy
    · exact (𝒪.mem_or_inv_mem y).resolve_left hy
  let A : Subalgebra k F := Algebra.adjoin k (t : Set F)
  have hA_in : ∀ a : A, (a : F) ∈ 𝒪 := by
    rintro ⟨a, ha⟩
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
    · intro x hx; exact ht_in x hx
    · intro c; exact hk c
    · intro x y _ _ hx hy; exact add_mem hx hy
    · intro x y _ _ hx hy; exact mul_mem hx hy
  have hfin : Algebra.FiniteType k A := Algebra.FiniteType.adjoin_of_finite t.finite_toSet
  have htop : IntermediateField.adjoin k (A : Set F) = ⊤ := by
    rw [eq_top_iff, ← hs, IntermediateField.adjoin_le_iff]
    intro x hx
    by_cases hxo : x ∈ 𝒪
    · have hxt : x ∈ (t : Set F) := by
        rw [Finset.mem_coe, Finset.mem_image]
        exact ⟨x, hx, by simp [hxo]⟩
      exact IntermediateField.subset_adjoin k (A : Set F) (Algebra.subset_adjoin hxt)
    · have hxinv_t : x⁻¹ ∈ (t : Set F) := by
        rw [Finset.mem_coe, Finset.mem_image]
        exact ⟨x, hx, by simp [hxo]⟩
      have hxinv_mem : x⁻¹ ∈ IntermediateField.adjoin k (A : Set F) :=
        IntermediateField.subset_adjoin k (A : Set F) (Algebra.subset_adjoin hxinv_t)
      simpa using (IntermediateField.adjoin k (A : Set F)).inv_mem hxinv_mem
  exact ⟨A, hA_in, hfin, isFractionRing_of_adjoin_eq_top A htop⟩

private lemma exists_normal_affine_model
    (k F : Type) [Field k] [Field F] [Algebra k F] [Algebra.EssFiniteType k F]
    (𝒪 : ValuationSubring F) (hk : ∀ x : k, algebraMap k F x ∈ 𝒪) :
    ∃ (B : Subalgebra k F),
      (∀ b : B, (b : F) ∈ 𝒪) ∧ Algebra.FiniteType k B ∧
        IsFractionRing B F ∧ IsIntegrallyClosed B := by
  obtain ⟨A, hA, hAfin, hAfrac⟩ := exists_affine_model_in_valuationSubring k F 𝒪 hk
  have : Algebra.FiniteType k A := hAfin
  have : IsFractionRing A F := hAfrac
  have : Module.Finite A (integralClosure A F) :=
    OMA.R_LocalUniformization_local_uniformization_R1.Normalization.finite_normalization_affine
      k A F
  let : Algebra A 𝒪 := (A.val.toRingHom.codRestrict 𝒪 hA).toAlgebra
  have : IsScalarTower A 𝒪 F := IsScalarTower.of_algebraMap_eq' rfl
  let C := integralClosure A F
  let B := C.restrictScalars k
  let : Algebra A B := (inferInstance : Algebra A C)
  let : Algebra k C := (inferInstance : Algebra k B)
  have : IsScalarTower k A C := IsScalarTower.of_algebraMap_eq' rfl
  have hFT : Algebra.FiniteType k C := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType k A) (inferInstance : Algebra.FiniteType A C)
  have hBFT : Algebra.FiniteType k B := hFT
  have hBFrac : IsFractionRing B F :=
    IsIntegralClosure.isFractionRing_of_finite_extension A F F C
  have hBIC : IsIntegrallyClosed C := (isIntegrallyClosed_iff F).mpr fun h =>
    ⟨IsIntegralClosure.mk' C _ (isIntegral_trans (R := A) _ h),
      IsIntegralClosure.algebraMap_mk' _ _ _⟩
  have hBNorm : IsIntegrallyClosed B := hBIC
  have hBO : ∀ x : B, (x : F) ∈ 𝒪 := by
    intro x
    obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff F).mp (inferInstance : IsIntegrallyClosed 𝒪)
      (x.2.tower_top : IsIntegral 𝒪 (x : F))
    exact hy ▸ y.2
  exact ⟨B, hBO, hBFT, hBFrac, hBNorm⟩

private lemma isAlgebraic_of_empty_trdeg_basis
    (k F : Type) [Field k] [Field F] [Algebra k F]
    {s : Finset F} (hs : IsTranscendenceBasis k ((↑) : s → F)) (h0 : s.card = 0) :
    Algebra.IsAlgebraic k F := by
  have hs0 : s = ∅ := Finset.card_eq_zero.mp h0
  subst hs0
  have hh := hs.isAlgebraic_field
  have hr : Set.range ((↑) : (∅ : Finset F) → F) = (∅ : Set F) := by ext x; simp
  rw [hr] at hh
  have hbot : IntermediateField.adjoin k (∅ : Set F) = ⊥ := IntermediateField.adjoin_empty k F
  have : Algebra.IsAlgebraic (IntermediateField.adjoin k (∅ : Set F)) F := hh
  have : Algebra.IsAlgebraic k (IntermediateField.adjoin k (∅ : Set F)) := by
    rw [hbot]
    refine ⟨fun x => ?_⟩
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp x.2
    have hx : x = algebraMap k (⊥ : IntermediateField k F) c := Subtype.ext hc.symm
    rw [hx]
    exact isAlgebraic_algebraMap c
  exact Algebra.IsAlgebraic.trans k (IntermediateField.adjoin k (∅ : Set F)) F

/-- Valuative-criterion bridge: a proper birational modification of an affine model in `𝒪`
whose stalks over the centre `𝒪.centerOn A hA` are regular yields local uniformization. -/
def H1 : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F]
    (𝒪 : ValuationSubring F) (A : Subalgebra k F) [Algebra.FiniteType k A]
    [IsFractionRing A F] (hA : ∀ a : A, (a : F) ∈ 𝒪)
    (X : Scheme) (π : X ⟶ Spec (.of A)) [IsIntegral X] [IsProper π]
    (e : X.functionField ≃+* F),
    CategoryStruct.comp
      (CategoryStruct.comp (Spec.map (CommRingCat.ofHom e.toRingHom))
        (X.fromSpecStalk (genericPoint X))) π =
      Spec.map (CommRingCat.ofHom A.val.toRingHom) →
    (∀ x : X, π x = ⟨𝒪.centerOn A hA, inferInstance⟩ →
      IsRegularLocalRing (X.presheaf.stalk x)) →
    𝒪.HasLocalUniformization k

/-- Fiber-regular proper birational desingularization of normal two-dimensional affine models
in characteristic `p > 0` (`Algebra.trdeg k F = 2`, Lipman 1978 / Abhyankar 1956). -/
def H2 : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F]
    [Algebra.EssFiniteType k F] [Countable k] [Countable F]
    (p : ℕ) [Fact p.Prime] [CharP k p]
    (A : Subalgebra k F) [Algebra.FiniteType k A] [IsFractionRing A F]
    [IsIntegrallyClosed A] (q : Ideal A) [q.IsPrime],
    Algebra.trdeg k F = 2 → 1 < q.height →
    ∃ (X : Scheme) (π : X ⟶ Spec (.of A)) (_ : IsIntegral X) (_ : IsProper π)
      (e : X.functionField ≃+* F),
      CategoryStruct.comp
        (CategoryStruct.comp (Spec.map (CommRingCat.ofHom e.toRingHom))
          (X.fromSpecStalk (genericPoint X))) π =
        Spec.map (CommRingCat.ofHom A.val.toRingHom) ∧
      ∀ x : X, π x = ⟨q, inferInstance⟩ →
        IsRegularLocalRing (X.presheaf.stalk x)

/-- Fiber-regular proper birational desingularization of normal three-dimensional affine models
in characteristic `p > 0` (`Algebra.trdeg k F = 3`, Cossart-Piltant 2019). -/
def H3 : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F]
    [Algebra.EssFiniteType k F] [Countable k] [Countable F]
    (p : ℕ) [Fact p.Prime] [CharP k p]
    (A : Subalgebra k F) [Algebra.FiniteType k A] [IsFractionRing A F]
    [IsIntegrallyClosed A] (q : Ideal A) [q.IsPrime],
    Algebra.trdeg k F = 3 → 1 < q.height →
    ∃ (X : Scheme) (π : X ⟶ Spec (.of A)) (_ : IsIntegral X) (_ : IsProper π)
      (e : X.functionField ≃+* F),
      CategoryStruct.comp
        (CategoryStruct.comp (Spec.map (CommRingCat.ofHom e.toRingHom))
          (X.fromSpecStalk (genericPoint X))) π =
        Spec.map (CommRingCat.ofHom A.val.toRingHom) ∧
      ∀ x : X, π x = ⟨q, inferInstance⟩ →
        IsRegularLocalRing (X.presheaf.stalk x)

theorem main :
    H1 → H2 → H3 → OMA.R_LocalUniformization_local_uniformization_R1.H1 := by
  intro h1 h2 h3 k F _ _ _ _ _ _ p _ _ 𝒪 hk htr hdeep
  obtain ⟨s, hs⟩ := exists_finset_isTranscendenceBasis k F
  have hscard_eq : (s.card : Cardinal) = Algebra.trdeg k F := by
    have hmk := hs.cardinalMk_eq_trdeg
    rw [Cardinal.mk_fintype, Fintype.card_coe] at hmk
    exact hmk
  have hscard_le : s.card ≤ 3 := by
    have hle : (s.card : Cardinal) ≤ (3 : Cardinal) := hscard_eq ▸ htr
    exact_mod_cast hle
  interval_cases hcard : s.card
  · have : Algebra.IsAlgebraic k F := isAlgebraic_of_empty_trdeg_basis k F hs hcard
    exact uniformize_trdeg_zero k F 𝒪 hk
  · have htr1 : Algebra.trdeg k F = 1 := by
      rw [← hscard_eq]
      norm_cast
    exact uniformize_trdeg_one k F 𝒪 hk htr1
  · have htr2 : Algebra.trdeg k F = 2 := by
      rw [← hscard_eq]
      norm_cast
    obtain ⟨B, hBO, hBFT, hBFrac, hBNorm⟩ := exists_normal_affine_model k F 𝒪 hk
    have : Algebra.FiniteType k B := hBFT
    have : IsFractionRing B F := hBFrac
    have : IsIntegrallyClosed B := hBNorm
    have hq : 1 < (𝒪.centerOn B hBO).height := hdeep B hBO
    obtain ⟨X, π, hIntX, hProp, e, hcomp, hreg⟩ := h2 k F p B (𝒪.centerOn B hBO) htr2 hq
    have : IsIntegral X := hIntX
    have : IsProper π := hProp
    exact h1 k F 𝒪 B hBO X π e hcomp hreg
  · have htr3 : Algebra.trdeg k F = 3 := by
      rw [← hscard_eq]
      norm_cast
    obtain ⟨B, hBO, hBFT, hBFrac, hBNorm⟩ := exists_normal_affine_model k F 𝒪 hk
    have : Algebra.FiniteType k B := hBFT
    have : IsFractionRing B F := hBFrac
    have : IsIntegrallyClosed B := hBNorm
    have hq : 1 < (𝒪.centerOn B hBO).height := hdeep B hBO
    obtain ⟨X, π, hIntX, hProp, e, hcomp, hreg⟩ := h3 k F p B (𝒪.centerOn B hBO) htr3 hq
    have : IsIntegral X := hIntX
    have : IsProper π := hProp
    exact h1 k F 𝒪 B hBO X π e hcomp hreg

end OMA.R_LocalUniformization_local_uniformization_R1_H1_R1
