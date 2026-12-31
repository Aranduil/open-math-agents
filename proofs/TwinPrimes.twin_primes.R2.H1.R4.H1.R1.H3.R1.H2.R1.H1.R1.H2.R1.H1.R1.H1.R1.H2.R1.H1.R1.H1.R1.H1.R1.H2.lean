import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/- Isolated proof extraction: removed unused project import and narrowed the theorem-local variable scopes. -/



namespace MeasuredThresholdCore
/- Shared measured regular threshold, transfer, and dilation estimates. -/
namespace H1.ShortC2
end H1.ShortC2
namespace H1Head.Spectrum
end H1Head.Spectrum
/- H1CShortC2PoincareRows -/
section
open Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open Set MeasureTheory
open scoped MatrixGroups
namespace H1.ShortC2
private def positiveCuspRow (p : Fin 2 → ℤ) : Prop :=
  0 < p 0 ∨ p 0 = 0 ∧ p 1 = 1
theorem same_bottom_row_iff {A B : SL(2, ℤ)} :
    A 1 = B 1 ↔ ∃ k : ℤ, A = T ^ k * B := by
  constructor
  · intro h
    let g : SL(2, ℤ) := A * B⁻¹
    have hrow : g 1 = ((1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 := by
      calc
        g 1 = (B * B⁻¹ : SL(2, ℤ)) 1 := by
          funext j
          simp only [g, coe_mul, Matrix.mul_apply, h]
        _ = _ := by rw [mul_inv_cancel]
    have hc : g 1 0 = 0 := by have hh := congrFun hrow 0; simpa using hh
    have hd : g 1 1 = 1 := by have hh := congrFun hrow 1; simpa using hh
    have ha : g 0 0 = 1 := by
      have hh := g.det_coe
      rw [Matrix.det_fin_two, hc, hd] at hh
      simpa only [mul_one, mul_zero, sub_zero] using hh
    have hg : g = T ^ (g 0 1) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [ha, hc, hd, coe_T_zpow,
          show (1 : Fin (0 + 2)) = (1 : Fin 2) from rfl]
    refine ⟨g 0 1, ?_⟩
    rw [← hg]
    simp [g, mul_assoc]
  · rintro ⟨k, rfl⟩
    funext j
    fin_cases j <;>
      simp [coe_mul, coe_T_zpow, Matrix.mul_fin_two,
        show (1 : Fin (0 + 2)) = (1 : Fin 2) from rfl]
theorem gamma0_has_positive_row {q : ℕ} (g : SL(2, ℤ))
    (hg : g ∈ CongruenceSubgroup.Gamma0 q) :
    ∃ g' : SL(2, ℤ), g' ∈ CongruenceSubgroup.Gamma0 q ∧
      positiveCuspRow (g' 1) ∧ ∀ z : ℍ, g' • z = g • z := by
  have hgneg : -g ∈ CongruenceSubgroup.Gamma0 q := by
    rw [CongruenceSubgroup.Gamma0_mem] at hg ⊢
    simpa using congrArg Neg.neg hg
  rcases lt_trichotomy 0 (g 1 0) with hc | hc | hc
  · exact ⟨g, hg, Or.inl hc, fun _ => rfl⟩
  · have hd : g 0 0 * g 1 1 = 1 := by
      have hh := g.det_coe
      rw [Matrix.det_fin_two, hc.symm] at hh
      simpa only [mul_zero, sub_zero] using hh
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hd with ⟨_, hd⟩ | ⟨_, hd⟩
    · exact ⟨g, hg, Or.inr ⟨hc.symm, hd⟩, fun _ => rfl⟩
    · exact ⟨-g, hgneg, Or.inr (by simp [hc.symm, hd]), ModularGroup.SL_neg_smul g⟩
  · exact ⟨-g, hgneg, Or.inl (by simpa using neg_pos.mpr hc), ModularGroup.SL_neg_smul g⟩
private def translationStrip : Set ℍ := {z | 0 ≤ z.re ∧ z.re < 1}
theorem measurable_translationStrip : MeasurableSet translationStrip := by
  exact (measurableSet_le measurable_const continuous_re.measurable).inter
    (measurableSet_lt continuous_re.measurable measurable_const)
theorem existsUnique_zpow_translate_mem_strip (z : ℍ) :
    ∃! k : ℤ, T ^ k • z ∈ translationStrip := by
  let k : ℤ := -⌊z.re⌋
  have hk : T ^ k • z ∈ translationStrip := by
    change 0 ≤ (T ^ k • z).re ∧ (T ^ k • z).re < 1
    rw [ModularGroup.re_T_zpow_smul]
    have h₁ := Int.floor_le z.re
    have h₂ := Int.lt_floor_add_one z.re
    dsimp [k]
    push_cast
    constructor <;> linarith
  refine ⟨k, hk, fun n hn => ?_⟩
  change 0 ≤ (T ^ k • z).re ∧ (T ^ k • z).re < 1 at hk
  change 0 ≤ (T ^ n • z).re ∧ (T ^ n • z).re < 1 at hn
  rw [ModularGroup.re_T_zpow_smul] at hk hn
  have h₁ : ((n:ℝ)-(k:ℝ)) < 1 := by linarith [hk.1, hn.2]
  have h₂ : ((k:ℝ)-(n:ℝ)) < 1 := by linarith [hn.1, hk.2]
  have h₁' : n-k < (1:ℤ) := by exact_mod_cast h₁
  have h₂' : k-n < (1:ℤ) := by exact_mod_cast h₂
  omega
theorem bottom_row_height_bounds (g : SL(2, ℤ)) (z : ℍ) {lo hi : ℝ} (hlo : 0 < lo)
    (hzlo : lo ≤ z.im) (hzhi : z.im ≤ hi) (hglo : lo ≤ (g • z).im) :
    |(g 1 0 : ℝ)| ≤ Real.sqrt (hi/lo)/lo ∧
      |(g 1 0 : ℝ)*z.re+(g 1 1 : ℝ)| ≤ Real.sqrt (hi/lo) := by
  have hD : Complex.normSq (denom g z) ≤ hi/lo := by
    apply (le_div_iff₀ hlo).2
    calc
      _ ≤ Complex.normSq (denom g z) * (g • z).im :=
        mul_le_mul_of_nonneg_left hglo (Complex.normSq_nonneg _)
      _ = z.im := by
        rw [ModularGroup.im_smul_eq_div_normSq, mul_comm,
          div_mul_cancel₀ _ (normSq_denom_pos g z.im_ne_zero).ne']
      _ ≤ _ := hzhi
  have he : Complex.normSq (denom g z) =
      ((g 1 0 : ℝ)*z.re+(g 1 1 : ℝ))^2 + ((g 1 0 : ℝ)*z.im)^2 := by
    rw [ModularGroup.denom_apply, Complex.normSq_apply]
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    <;> ring
  rw [he] at hD
  have hc : |(g 1 0 : ℝ)*z.im| ≤ Real.sqrt (hi/lo) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ((g 1 0 : ℝ)*z.re+(g 1 1 : ℝ))])
  rw [abs_mul, abs_of_pos z.im_pos] at hc
  refine ⟨(le_div_iff₀ hlo).2
    ((mul_le_mul_of_nonneg_left hzlo (abs_nonneg _)).trans hc), ?_⟩
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ((g 1 0 : ℝ)*z.im)])
end H1.ShortC2
end
/- H1CShortC2PoincareGroup -/
section
open Function Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open MeasureTheory MeasureTheory.Measure Set
open scoped MatrixGroups Pointwise
namespace H1.ShortC2
private noncomputable def modularAct : SL(2, ℤ) →* Equiv.Perm ℍ :=
  MulAction.toPermHom (SL(2, ℤ)) ℍ
private noncomputable abbrev EffectiveModularGroup := modularAct.range
private noncomputable def effectiveModularHom : SL(2, ℤ) →* EffectiveModularGroup :=
  modularAct.rangeRestrict
theorem effectiveModularHom_surjective : Surjective effectiveModularHom :=
  modularAct.rangeRestrict_surjective
private instance : Countable EffectiveModularGroup := by
  have : Countable (SL(2, ℤ)) := by
    apply Function.Injective.countable (f := fun A : SL(2, ℤ) => fun i j : Fin 2 => A i j)
    exact fun _ _ e => Subtype.ext e
  exact effectiveModularHom_surjective.countable
theorem effectiveModular_smul (A : SL(2, ℤ)) (z : ℍ) :
    effectiveModularHom A • z = A • z := rfl
private instance : MeasurableConstSMul EffectiveModularGroup ℍ where
  measurable_const_smul g := by
    obtain ⟨A, hA⟩ := effectiveModularHom_surjective g
    rw [← hA]
    change Measurable fun z : ℍ => (A : GL (Fin 2) ℝ) • z
    exact measurable_const_smul _
private instance : SMulInvariantMeasure EffectiveModularGroup ℍ (volume : Measure ℍ) where
  measure_preimage_smul g s hs := by
    obtain ⟨A, hA⟩ := effectiveModularHom_surjective g
    rw [← hA]
    change volume ((fun z : ℍ => (A : GL (Fin 2) ℝ) • z) ⁻¹' s) = volume s
    exact (measurePreserving_smul (A : GL (Fin 2) ℝ) volume).measure_preimage
      hs.nullMeasurableSet
theorem complex_volume_re_eq_zero (r : ℝ) :
    (volume : Measure ℂ) {z | z.re = r} = 0 := by
  have he : {z : ℂ | z.re = r} =
      Complex.measurableEquivRealProd ⁻¹' ({r} ×ˢ (univ : Set ℝ)) := by
    ext z
    simp [Complex.measurableEquivRealProd_apply]
  rw [he, Complex.volume_preserving_equiv_real_prod.measure_preimage
    ((measurableSet_singleton r).prod MeasurableSet.univ).nullMeasurableSet]
  change ((volume : Measure ℝ).prod volume) ({r} ×ˢ (univ : Set ℝ)) = 0
  simp
theorem upperHalfPlane_volume_image_null {s : Set ℍ} {t : Set ℂ}
    (hst : UpperHalfPlane.coe '' s ⊆ t) (ht : (volume : Measure ℂ) t = 0) :
    (volume : Measure ℍ) s = 0 := by
  have hn := measure_mono_null hst ht
  rw [UpperHalfPlane.volume_eq_lintegral, Measure.restrict_eq_zero.2 hn,
    lintegral_zero_measure]
theorem modular_domain_boundary_null : (volume : Measure ℍ) (fd \ fdo) = 0 := by
  let boundary : Set ℂ :=
    (Metric.sphere 0 1 ∪ {z | z.re = 1 / 2}) ∪ {z | z.re = -(1 / 2)}
  have hb : (volume : Measure ℂ) boundary = 0 := by
    have hb₁ : (volume : Measure ℂ) (Metric.sphere 0 1) = 0 :=
      addHaar_sphere (volume : Measure ℂ) _ _
    exact measure_union_null (measure_union_null hb₁ (complex_volume_re_eq_zero _))
      (complex_volume_re_eq_zero _)
  apply upperHalfPlane_volume_image_null _ hb
  rintro _ ⟨z, hz, rfl⟩
  have hD : 1 ≤ Complex.normSq (z : ℂ) ∧ |z.re| ≤ (1:ℝ)/2 := hz.1
  have ho : ¬ (1 < Complex.normSq (z : ℂ) ∧ |z.re| < (1:ℝ)/2) := hz.2
  by_cases hn : 1 < Complex.normSq (z : ℂ)
  · have h : |z.re| = (1:ℝ)/2 :=
      le_antisymm hD.2 (not_lt.mp fun h => ho ⟨hn,h⟩)
    by_cases hzpos : 0 ≤ z.re
    · exact Or.inl (Or.inr (by simpa [abs_of_nonneg hzpos] using h))
    · exact Or.inr (by
        rw [abs_of_neg (lt_of_not_ge hzpos)] at h
        change z.re = -(1/2)
        linarith)
  · refine Or.inl (Or.inl ?_)
    have he : Complex.normSq (z : ℂ) = 1 := le_antisymm (not_lt.mp hn) hD.1
    rw [Metric.mem_sphere, dist_zero_right]
    rw [Complex.normSq_eq_norm_sq] at he
    nlinarith [norm_nonneg (z : ℂ)]
theorem effectiveModularFundamentalDomain :
    IsFundamentalDomain EffectiveModularGroup fdo (volume : Measure ℍ) := by
  refine IsFundamentalDomain.mk'' ModularGroup.isOpen_fdo.measurableSet.nullMeasurableSet
    ?_ ?_ (fun g => (measurePreserving_smul g volume).quasiMeasurePreserving)
  · have hnull : (volume : Measure ℍ) (⋃ g : EffectiveModularGroup, g • (fd \ fdo)) = 0 := by
      apply measure_iUnion_null_iff.mpr
      intro g
      rw [measure_smul, modular_domain_boundary_null]
    have hae : ∀ᵐ z ∂(volume : Measure ℍ), z ∉ (⋃ g : EffectiveModularGroup, g • (fd \ fdo)) :=
      ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hnull)
    exact hae.mono fun z hz => by
      obtain ⟨A, hA⟩ := exists_smul_mem_fd z
      let g := effectiveModularHom A
      refine ⟨g, ?_⟩
      by_contra hn
      have hB : g • z ∈ fd \ fdo := ⟨hA, hn⟩
      exact hz (Set.mem_iUnion.2 ⟨g⁻¹, g • z, hB, inv_smul_smul _ _⟩)
  · intro g hg
    apply Disjoint.aedisjoint
    rw [Set.disjoint_left]
    rintro _ ⟨z,hz,rfl⟩ hg_z
    obtain ⟨A, hA⟩ := effectiveModularHom_surjective g
    have hAz : A • z ∈ fdo := by
      change g • z ∈ fdo at hg_z
      rw [← hA, effectiveModular_smul] at hg_z
      exact hg_z
    have he := eq_one_or_neg_one_of_mem_fdo_mem_fdo hz hAz
    apply hg
    apply Subtype.ext
    apply Equiv.ext
    intro w
    change g • w = w
    rw [← hA, effectiveModular_smul]
    rcases he with h | h <;> simp [h]
private noncomputable def effectiveGamma0 (q : ℕ) : Subgroup EffectiveModularGroup :=
  (CongruenceSubgroup.Gamma0 q).map effectiveModularHom
private noncomputable def integerTranslation : Multiplicative ℤ →* SL(2, ℤ) where
  toFun k := T ^ k.toAdd
  map_one' := by simp
  map_mul' k j := by
    change T ^ (k.toAdd+j.toAdd) = T ^ k.toAdd * T ^ j.toAdd
    exact zpow_add _ _ _
theorem integerTranslation_mem_gamma0 (q : ℕ) (k : Multiplicative ℤ) :
    integerTranslation k ∈ CongruenceSubgroup.Gamma0 q := by
  rw [CongruenceSubgroup.Gamma0_mem]
  simp [integerTranslation, coe_T_zpow]
private noncomputable def effectiveTranslation (q : ℕ) :
    Multiplicative ℤ →* effectiveGamma0 q :=
  (effectiveModularHom.comp integerTranslation).codRestrict (effectiveGamma0 q)
    (fun k => ⟨integerTranslation k, integerTranslation_mem_gamma0 q k, rfl⟩)
private noncomputable def translationSubgroup (q : ℕ) : Subgroup (effectiveGamma0 q) :=
  (effectiveTranslation q).range
theorem translationStrip_isFundamentalDomain (q : ℕ) :
    IsFundamentalDomain (translationSubgroup q) translationStrip (volume : Measure ℍ) := by
  apply IsFundamentalDomain.mk' measurable_translationStrip.nullMeasurableSet
  intro z
  obtain ⟨k, hk, huniq⟩ := existsUnique_zpow_translate_mem_strip z
  let g := (effectiveTranslation q).rangeRestrict (Multiplicative.ofAdd k)
  refine ⟨g, ?_, ?_⟩
  · change T ^ k • z ∈ translationStrip
    exact hk
  · intro h hh
    obtain ⟨j, rfl⟩ := (effectiveTranslation q).rangeRestrict_surjective h
    change T ^ j.toAdd • z ∈ translationStrip at hh
    have hj : j.toAdd = k := huniq _ hh
    change (effectiveTranslation q).rangeRestrict j =
      (effectiveTranslation q).rangeRestrict (Multiplicative.ofAdd k)
    exact congrArg (fun n : ℤ => (effectiveTranslation q).rangeRestrict
      (Multiplicative.ofAdd n)) hj
end H1.ShortC2
end
/- H1CShortC2PoincareCosets -/
section
open Function
namespace H1.ShortC2
variable {G : Type*} [Group G]
private noncomputable def poincareCosetRep (H : Subgroup G) (i : G ⧸ H) : G := i.out⁻¹
theorem poincareCosetRep_index (H : Subgroup G) (h : H) (i : G ⧸ H) :
    QuotientGroup.mk (((h : G)*poincareCosetRep H i)⁻¹) = i := by
  rw [poincareCosetRep, mul_inv_rev, inv_inv,
    QuotientGroup.mk_mul_of_mem _ (H.inv_mem h.property), QuotientGroup.out_eq']
theorem poincareCosetRep_bijective (H : Subgroup G) :
    Bijective (fun p : H × (G ⧸ H) => (p.1 : G)*poincareCosetRep H p.2) := by
  constructor
  · rintro ⟨h,i⟩ ⟨k,j⟩ he
    have hidx : i = j := (poincareCosetRep_index H h i).symm.trans
      ((congrArg (fun g : G => (QuotientGroup.mk g⁻¹ : G ⧸ H)) he).trans
        (poincareCosetRep_index H k j))
    subst j
    exact Prod.ext (Subtype.ext (mul_right_cancel he)) rfl
  · intro g
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H g⁻¹
    refine ⟨⟨h, QuotientGroup.mk g⁻¹⟩, ?_⟩
    simp [poincareCosetRep, hh, mul_inv_rev, ← mul_assoc]
end H1.ShortC2
end
/- H1CShortC2PoincareUnfold -/
section
open Function Set MeasureTheory
open scoped Pointwise ENNReal
namespace H1.ShortC2
section
variable {G X ι : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [Countable G] [Countable ι] {μ : Measure X} [SMulInvariantMeasure G X μ]
theorem translatedDomain_pairwise (H : Subgroup G) (r : ι → G)
    {D : Set X} (hD : IsFundamentalDomain G D μ)
    (hr : Injective fun p : H × ι => (p.1 : G)*r p.2) :
    Pairwise (AEDisjoint μ on fun i => r i • D) := by
  intro i j hij
  apply hD.aedisjoint
  intro hEq
  have hp : ((1 : H),i) = ((1 : H),j) := hr (by simpa using hEq)
  exact hij (congrArg Prod.snd hp)
end
variable {G X ι : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [MeasurableConstSMul G X] [Countable G] [Countable ι]
  {μ : Measure X} [SMulInvariantMeasure G X μ]
private def translatedDomain (r : ι → G) (D : Set X) : Set X := ⋃ i, r i • D
theorem translatedDomain_isFundamentalDomain (H : Subgroup G) (r : ι → G)
    {D : Set X} (hD : IsFundamentalDomain G D μ)
    (hr : Bijective fun p : H × ι => (p.1 : G)*r p.2) :
    IsFundamentalDomain H (translatedDomain r D) μ where
  nullMeasurableSet := .iUnion (fun i => hD.nullMeasurableSet_smul (r i))
  ae_covers := hD.ae_covers.mono fun x ⟨g, hg⟩ => by
    obtain ⟨⟨h,i⟩, he⟩ := hr.surjective g⁻¹
    refine ⟨h⁻¹, Set.mem_iUnion.2 ⟨i, ?_⟩⟩
    have hh : (h⁻¹ : H) • x = r i • (g • x) := calc
      _ = (h⁻¹ : H) • (g⁻¹ • (g • x)) := by rw [inv_smul_smul]
      _ = _ := by
        change ((h : G)⁻¹) • (g⁻¹ • (g • x)) = _
        rw [← he]
        simp [mul_smul]
    rw [hh]
    exact ⟨g • x, hg, rfl⟩
  aedisjoint := by
    intro h k hne
    change AEDisjoint μ ((h : G) • ⋃ i, r i • D) ((k : G) • ⋃ i, r i • D)
    simp only [smul_set_iUnion, smul_smul, AEDisjoint.iUnion_left_iff,
      AEDisjoint.iUnion_right_iff]
    intro i j
    apply hD.aedisjoint
    intro hEq
    have hpair : (h, j) = (k, i) := hr.injective hEq
    exact hne (congrArg Prod.fst hpair)
theorem poincare_lintegral_unfold (H : Subgroup G) (r : ι → G)
    {D S : Set X} (hD : IsFundamentalDomain G D μ)
    (hS : IsFundamentalDomain H S μ)
    (hr : Bijective fun p : H × ι => (p.1 : G)*r p.2)
    (F : X → ℝ≥0∞) (hF : ∀ (h : H) x, F (h • x) = F x) :
    (∫⁻ x in S, F x ∂μ) = ∑' i, ∫⁻ x in D, F (r i • x) ∂μ := by
  calc
    _ = ∫⁻ x in translatedDomain r D, F x ∂μ :=
      hS.setLIntegral_eq (translatedDomain_isFundamentalDomain H r hD hr) F hF
    _ = ∑' i, ∫⁻ x in r i • D, F x ∂μ :=
      lintegral_iUnion₀ (fun i => hD.nullMeasurableSet_smul (r i))
        (translatedDomain_pairwise H r hD hr.injective) F
    _ = _ := tsum_congr fun i =>
      ((measurePreserving_smul (r i) μ).setLIntegral_comp_emb
        (measurableEmbedding_const_smul _) _ _).symm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem poincare_integral_unfold (H : Subgroup G) (r : ι → G)
    {D S : Set X} (hD : IsFundamentalDomain G D μ)
    (hS : IsFundamentalDomain H S μ)
    (hr : Bijective fun p : H × ι => (p.1 : G)*r p.2)
    {F : X → E} (hF : ∀ (h : H) x, F (h • x) = F x)
    (hInt : IntegrableOn F S μ) :
    (∫ x in S, F x ∂μ) = ∑' i, ∫ x in D, F (r i • x) ∂μ := by
  have hd := translatedDomain_isFundamentalDomain H r hD hr
  have hInt' : IntegrableOn F (translatedDomain r D) μ :=
    (hS.integrableOn_iff hd hF).1 hInt
  calc
    _ = ∫ x in translatedDomain r D, F x ∂μ := hS.setIntegral_eq hd hF
    _ = ∑' i, ∫ x in r i • D, F x ∂μ :=
      integral_iUnion_ae (fun i => hD.nullMeasurableSet_smul (r i))
        (translatedDomain_pairwise H r hD hr.injective) hInt'
    _ = _ := tsum_congr fun i =>
      (measurePreserving_smul (r i) μ).setIntegral_image_emb
        (measurableEmbedding_const_smul _) _ _
end H1.ShortC2
end
/- H1CShortC2PoincareNorm -/
section
open Function MeasureTheory Set
open scoped ENNReal
namespace H1.ShortC2
variable {G X ι : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [MeasurableConstSMul G X] [Countable G] [Countable ι]
  {μ : Measure X} [SMulInvariantMeasure G X μ]
private noncomputable def poincareSeries (r : ι → G) (ψ : X → ℂ) (z : X) : ℂ :=
  ∑' i, ψ (r i • z)
private noncomputable def poincareDensity (z : ℂ) : ℝ≥0∞ := ENNReal.ofReal (‖z‖^2)
theorem measurable_poincareDensity : Measurable poincareDensity := by
  unfold poincareDensity
  fun_prop
theorem norm_sum_sq_le {s : Finset ι} (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖^2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖^2 := by
  have hh := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖f i‖) (fun _ => (1:ℝ))
  calc
    _ ≤ (∑ i ∈ s, ‖f i‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ _ := by simpa [mul_comm] using hh
theorem poincareDensity_le_of_finite_overlap (r : ι → G) (ψ : X → ℂ)
    (z : X) {M : ℕ} (s : Finset ι) (hs : s.card ≤ M)
    (hz : ∀ i ∉ s, ψ (r i • z) = 0) :
    poincareDensity (poincareSeries r ψ z) ≤
      (M : ℝ≥0∞) * ∑' i, poincareDensity (ψ (r i • z)) := by
  have hf : ∀ i ∉ s, poincareDensity (ψ (r i • z)) = 0 := by
    intro i hi
    simp [hz i hi, poincareDensity]
  rw [poincareSeries, tsum_eq_sum hz, tsum_eq_sum hf]
  unfold poincareDensity
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  exact (norm_sum_sq_le (s := s) (fun i => ψ (r i • z))).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity))
theorem poincare_norm_bound (H : Subgroup G) (r : ι → G)
    {D S : Set X} (hD : IsFundamentalDomain G D μ)
    (hS : IsFundamentalDomain H S μ)
    (hr : Bijective fun p : H × ι => (p.1 : G)*r p.2)
    (ψ : X → ℂ) (hψ : Measurable ψ)
    (hInv : ∀ (h : H) z, ψ (h • z) = ψ z)
    (M : ℕ)
    (hOverlap : ∀ z, ∃ s : Finset ι, s.card ≤ M ∧ ∀ i ∉ s, ψ (r i • z) = 0) :
    (∫⁻ z in D, poincareDensity (poincareSeries r ψ z) ∂μ) ≤
      (M : ℝ≥0∞) * ∫⁻ x in S, poincareDensity (ψ x) ∂μ := by
  have hm (i : ι) : AEMeasurable (fun z => poincareDensity (ψ (r i • z))) (μ.restrict D) :=
    (measurable_poincareDensity.comp (hψ.comp (measurable_const_smul _))).aemeasurable
  calc
    _ ≤ ∫⁻ z in D, (M : ℝ≥0∞) * ∑' i, poincareDensity (ψ (r i • z)) ∂μ := by
      apply lintegral_mono
      intro z
      obtain ⟨s, hs, hz⟩ := hOverlap z
      exact poincareDensity_le_of_finite_overlap r ψ z s hs hz
    _ = (M : ℝ≥0∞) * ∑' i, ∫⁻ z in D, poincareDensity (ψ (r i • z)) ∂μ := by
      rw [lintegral_const_mul' _ _ (by simp), lintegral_tsum hm]
    _ = _ := by
      rw [poincare_lintegral_unfold H r hD hS hr (fun z => poincareDensity (ψ z))
        (fun h z => by rw [hInv h z])]
end H1.ShortC2
end
/- H1CShortC2PoincareInner -/
section
open Function MeasureTheory Set
open scoped ENNReal ComplexConjugate
namespace H1.ShortC2
variable {G X ι : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [MeasurableConstSMul G X] [Countable G] [Countable ι]
  {μ : Measure X} [SMulInvariantMeasure G X μ]
theorem poincare_one_sided_inner (H : Subgroup G) (r : ι → G)
    {D S : Set X} (hD : IsFundamentalDomain G D μ)
    (hS : IsFundamentalDomain H S μ)
    (hr : Bijective fun p : H × ι => (p.1 : G)*r p.2)
    (ψ Φ : X → ℂ) (hψ : Measurable ψ) (hΦ : Measurable Φ)
    (hInvψ : ∀ (h : H) z, ψ (h • z) = ψ z)
    (hInvΦ : ∀ (g : G) z, Φ (g • z) = Φ z)
    (hInt : IntegrableOn (fun z => ψ z * conj (Φ z)) S μ) :
    (∫ z in D, poincareSeries r ψ z * conj (Φ z) ∂μ) =
      ∫ x in S, ψ x * conj (Φ x) ∂μ := by
  let F (z : X) := ψ z * conj (Φ z)
  let f (i : ι) (z : X) := ψ (r i • z) * conj (Φ z)
  have hF (h : H) (z : X) : F (h • z) = F z := by
    change ψ (h • z) * conj (Φ ((h : G) • z)) = _
    rw [hInvψ, hInvΦ]
  have hf (i : ι) (z : X) : f i z = F (r i • z) := by
    simp only [f, F, hInvΦ]
  have hm (i : ι) : AEStronglyMeasurable (f i) (μ.restrict D) := by
    dsimp [f]
    exact ((hψ.comp (measurable_const_smul _)).mul
      (Complex.continuous_conj.measurable.comp hΦ)).aestronglyMeasurable
  have hsum : (∑' i, ∫⁻ z in D, ‖f i z‖ₑ ∂μ) ≠ ∞ := by
    simp_rw [hf]
    rw [← poincare_lintegral_unfold H r hD hS hr (fun z => ‖F z‖ₑ)
      (fun h z => by rw [hF h z])]
    exact ne_of_lt hInt.hasFiniteIntegral
  calc
    _ = ∫ z in D, ∑' i, f i z ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      simp only [poincareSeries, f, tsum_mul_right]
    _ = ∑' i, ∫ z in D, f i z ∂μ := integral_tsum hm hsum
    _ = _ := by
      simp_rw [hf]
      exact (poincare_integral_unfold H r hD hS hr hF hInt).symm
end H1.ShortC2
end
/- H1CShortC2PoincareGlobal -/
section
open Function MeasureTheory UpperHalfPlane ModularGroup
open scoped MatrixGroups ComplexConjugate
namespace H1.ShortC2
variable {G X : Type*} [Group G] [Countable G] [MulAction G X]
private instance (H : Subgroup G) : Countable (G ⧸ H) :=
  QuotientGroup.mk_surjective.countable
theorem poincareSeries_coset_invariant (H : Subgroup G) (ψ : X → ℂ)
    (hInv : ∀ (h : H) z, ψ (h • z) = ψ z) (g : G) (z : X) :
    poincareSeries (poincareCosetRep H) ψ (g • z) =
      poincareSeries (poincareCosetRep H) ψ z := by
  let e : Equiv.Perm (G ⧸ H) := MulAction.toPerm (g⁻¹ : G)
  have he (i : G ⧸ H) :
      ψ (poincareCosetRep H i • (g • z)) = ψ (poincareCosetRep H (e i) • z) := by
    obtain ⟨⟨h,j⟩, hfac⟩ :=
      (poincareCosetRep_bijective H).surjective (poincareCosetRep H i * g)
    change (h : G) * poincareCosetRep H j = poincareCosetRep H i * g at hfac
    have hj : j = e i := calc
      j = QuotientGroup.mk (((h : G)*poincareCosetRep H j)⁻¹) :=
        (poincareCosetRep_index H h j).symm
      _ = QuotientGroup.mk (g⁻¹ * i.out) := by
        rw [hfac, mul_inv_rev, poincareCosetRep, inv_inv]
      _ = e i := MulAction.Quotient.mk_smul_out H g⁻¹ i
    calc
      _ = ψ ((poincareCosetRep H i * g) • z) := by rw [mul_smul]
      _ = ψ ((h : G) • (poincareCosetRep H j • z)) := by
        rw [← hfac, mul_smul]
      _ = _ := by
        change ψ (h • (poincareCosetRep H j • z)) = _
        rw [hInv, hj]
  unfold poincareSeries
  exact (tsum_congr he).trans (e.tsum_eq (fun i : G ⧸ H => ψ (poincareCosetRep H i • z)))
private noncomputable def gamma0PoincareDomain (q : ℕ) : Set ℍ :=
  translatedDomain (poincareCosetRep (effectiveGamma0 q)) fdo
theorem gamma0PoincareDomain_isFundamentalDomain (q : ℕ) :
    IsFundamentalDomain (effectiveGamma0 q) (gamma0PoincareDomain q) volume :=
  translatedDomain_isFundamentalDomain (effectiveGamma0 q) _
    effectiveModularFundamentalDomain (poincareCosetRep_bijective _)
private noncomputable def gamma0PoincareSeries (q : ℕ) (ψ : ℍ → ℂ) (z : ℍ) : ℂ :=
  poincareSeries (poincareCosetRep (translationSubgroup q)) ψ z
theorem gamma0PoincareSeries_invariant (q : ℕ) (ψ : ℍ → ℂ)
    (hψ : ∀ (k : translationSubgroup q) z, ψ (k • z) = ψ z)
    (g : effectiveGamma0 q) (z : ℍ) :
    gamma0PoincareSeries q ψ (g • z) = gamma0PoincareSeries q ψ z :=
  poincareSeries_coset_invariant (translationSubgroup q) ψ hψ g z
theorem gamma0Poincare_one_sided_inner (q : ℕ) (ψ Φ : ℍ → ℂ)
    (hψ : Measurable ψ) (hΦ : Measurable Φ)
    (hψInv : ∀ (k : translationSubgroup q) z, ψ (k • z) = ψ z)
    (hΦInv : ∀ (g : effectiveGamma0 q) z, Φ (g • z) = Φ z)
    (hInt : IntegrableOn (fun z => ψ z * conj (Φ z)) translationStrip volume) :
    (∫ z in gamma0PoincareDomain q, gamma0PoincareSeries q ψ z * conj (Φ z)) =
      ∫ z in translationStrip, ψ z * conj (Φ z) :=
  poincare_one_sided_inner (translationSubgroup q) _
    (gamma0PoincareDomain_isFundamentalDomain q) (translationStrip_isFundamentalDomain q)
    (poincareCosetRep_bijective _) ψ Φ hψ hΦ hψInv hΦInv hInt
end H1.ShortC2
end
/- H1CShortC2PoincareBox -/
section
namespace H1.ShortC2
private def poincareBottomBox (q : ℕ) (B lo x : ℝ) :=
  {p : ℤ × ℤ // 0 ≤ p.1 ∧ (q : ℤ) ∣ p.1 ∧
    (p.1 : ℝ) ≤ B/lo ∧ |(p.1 : ℝ)*x+(p.2 : ℝ)| ≤ B}
theorem poincareBottomBox_embedding {q : ℕ} (hq : 0 < q) {B lo : ℝ} (hlo : 0 < lo)
    (x : ℝ) :
    Nonempty (poincareBottomBox q B lo x ↪
      (Fin (⌊B/(lo*q)⌋₊+1) × Fin (⌈2*B⌉₊+1))) := by
  classical
  let k (p : poincareBottomBox q B lo x) : ℤ := p.val.1 / (q : ℤ)
  have hk (p : poincareBottomBox q B lo x) : k p * (q : ℤ) = p.val.1 :=
    Int.ediv_mul_cancel p.property.2.1
  have hk0 (p : poincareBottomBox q B lo x) : 0 ≤ k p :=
    Int.ediv_nonneg p.property.1 (by positivity)
  have hkR (p : poincareBottomBox q B lo x) :
      ((k p).toNat : ℝ) * q = (p.val.1 : ℝ) := by
    exact_mod_cast (by rw [Int.toNat_of_nonneg (hk0 p)]; exact hk p :
      ((k p).toNat : ℤ) * (q : ℤ) = p.val.1)
  have hkBound (p : poincareBottomBox q B lo x) :
      (k p).toNat ≤ ⌊B/(lo*q)⌋₊ := by
    apply Nat.le_floor
    apply (le_div_iff₀ (by positivity : 0 < lo*(q : ℝ))).2
    calc
      ((k p).toNat : ℝ) * (lo*(q:ℝ)) = (((k p).toNat : ℝ) * q) * lo := by ring
      _ = (p.val.1 : ℝ)*lo := by rw [hkR]
      _ ≤ B := (le_div_iff₀ hlo).1 p.property.2.2.1
  let leftEnd (c : ℤ) : ℝ := -(c : ℝ)*x-B
  let off (p : poincareBottomBox q B lo x) : ℤ := p.val.2-⌈leftEnd p.val.1⌉
  have hoff0 (p : poincareBottomBox q B lo x) : 0 ≤ off p := by
    have h := (abs_le.mp p.property.2.2.2).1
    have hLeft : leftEnd p.val.1 ≤ (p.val.2 : ℝ) := by
      dsimp only [leftEnd]
      linarith
    exact sub_nonneg.mpr (Int.ceil_le.mpr hLeft)
  have hoffBound (p : poincareBottomBox q B lo x) : (off p).toNat ≤ ⌈2*B⌉₊ := by
    have hcast : ((off p).toNat : ℝ) = (off p : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (hoff0 p)
    have hA := (abs_le.mp p.property.2.2.2).2
    have hB := Int.le_ceil (leftEnd p.val.1)
    have hle : (off p : ℝ) ≤ 2*B := by
      dsimp only [off]
      push_cast
      dsimp only [leftEnd] at hB
      linarith
    have hh : ((off p).toNat : ℝ) ≤ (⌈2*B⌉₊ : ℝ) := by
      rw [hcast]
      exact hle.trans (Nat.le_ceil (2*B))
    exact_mod_cast hh
  let code : poincareBottomBox q B lo x →
      Fin (⌊B/(lo*q)⌋₊+1) × Fin (⌈2*B⌉₊+1) :=
    fun p => (⟨(k p).toNat, Nat.lt_succ_of_le (hkBound p)⟩,
      ⟨(off p).toNat, Nat.lt_succ_of_le (hoffBound p)⟩)
  refine ⟨⟨code, ?_⟩⟩
  intro a b hab
  have hkNat : (k a).toNat = (k b).toNat :=
    congrArg (fun c => c.1.val) hab
  have hoffNat : (off a).toNat = (off b).toNat :=
    congrArg (fun c => c.2.val) hab
  have hki : k a = k b := by
    simpa only [Int.toNat_of_nonneg (hk0 a), Int.toNat_of_nonneg (hk0 b)] using
      congrArg (fun n : ℕ => (n : ℤ)) hkNat
  have hci : a.val.1 = b.val.1 := (hk a).symm.trans
    ((congrArg (fun n : ℤ => n*(q:ℤ)) hki).trans (hk b))
  have hdi : off a = off b := by
    simpa only [Int.toNat_of_nonneg (hoff0 a), Int.toNat_of_nonneg (hoff0 b)] using
      congrArg (fun n : ℕ => (n : ℤ)) hoffNat
  apply Subtype.ext
  refine Prod.ext hci ?_
  dsimp only [off] at hdi
  rw [hci] at hdi
  omega
end H1.ShortC2
end
/- H1CShortC2PoincareLayer -/
section
open MeasureTheory Set Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open scoped MatrixGroups ENNReal
namespace H1.ShortC2
theorem effectiveGamma0_positiveLift {q : ℕ} (g : effectiveGamma0 q) :
    ∃ A : SL(2, ℤ), A ∈ CongruenceSubgroup.Gamma0 q ∧ positiveCuspRow (A 1) ∧
      effectiveModularHom A = (g : EffectiveModularGroup) := by
  obtain ⟨A, hA, hAg⟩ := g.property
  obtain ⟨B, hB, hrow, hBA⟩ := gamma0_has_positive_row A hA
  refine ⟨B, hB, hrow, ?_⟩
  apply Subtype.ext
  apply Equiv.ext
  intro z
  change (effectiveModularHom B) • z = (g : EffectiveModularGroup) • z
  rw [← hAg, effectiveModular_smul, effectiveModular_smul]
  exact hBA z
private abbrev Gamma0CuspIndex (q : ℕ) := (effectiveGamma0 q) ⧸ (translationSubgroup q)
private noncomputable def gamma0HeightOverlap (q : ℕ) (lo hi : ℝ) : ℕ :=
  (⌊Real.sqrt (hi/lo)/(lo*q)⌋₊+1)*(⌈2*Real.sqrt (hi/lo)⌉₊+1)
theorem gamma0Poincare_finite_overlap {q : ℕ} (hq : 0 < q)
    {lo hi : ℝ} (hlo : 0 < lo) (ψ : ℍ → ℂ)
    (hψ : ∀ w, ψ w ≠ 0 → lo ≤ w.im ∧ w.im ≤ hi) (z : ℍ) :
    ∃ s : Finset (Gamma0CuspIndex q), s.card ≤ gamma0HeightOverlap q lo hi ∧
      ∀ i ∉ s, ψ (poincareCosetRep (translationSubgroup q) i • z) = 0 := by
  classical
  let r := poincareCosetRep (translationSubgroup q)
  let Visible := {i : Gamma0CuspIndex q // ψ (r i • z) ≠ 0}
  by_cases hne : Nonempty Visible
  · let a : Visible := Classical.choice hne
    let z₀ : ℍ := r a.val • z
    have hz₀ : lo ≤ z₀.im ∧ z₀.im ≤ hi := hψ _ a.property
    let g (i : Visible) := r i.val * (r a.val)⁻¹
    have hlift (i : Visible) := effectiveGamma0_positiveLift (g i)
    choose A hA hpos hact using hlift
    have hzA (i : Visible) : A i • z₀ = r i.val • z := by
      rw [← effectiveModular_smul, hact]
      change g i • z₀ = _
      simp [g, z₀, mul_smul]
    let B := Real.sqrt (hi/lo)
    have hrow (i : Visible) : (A i 1 0, A i 1 1) ∈
        {p : ℤ × ℤ | 0 ≤ p.1 ∧ (q : ℤ) ∣ p.1 ∧
          (p.1 : ℝ) ≤ B/lo ∧ |(p.1 : ℝ)*z₀.re+(p.2 : ℝ)| ≤ B} := by
      have h₀ : 0 ≤ A i 1 0 := (hpos i).elim (fun h => h.le) (fun h => h.1.ge)
      have hdiv : (q : ℤ) ∣ A i 1 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (CongruenceSubgroup.Gamma0_mem.mp (hA i))
      have hgeo := bottom_row_height_bounds (A i) z₀ hlo hz₀.1 hz₀.2
        (by rw [hzA i]; exact (hψ _ i.property).1)
      rw [abs_of_nonneg (by exact_mod_cast h₀ : 0 ≤ (A i 1 0 : ℝ))] at hgeo
      exact ⟨h₀,hdiv,hgeo.1,hgeo.2⟩
    let row (i : Visible) : poincareBottomBox q B lo z₀.re :=
      ⟨(A i 1 0, A i 1 1), hrow i⟩
    have hInj : Function.Injective row := by
      intro i j he
      have hcols : A i 1 = A j 1 := by
        funext k
        fin_cases k
        · exact congrArg (fun p : poincareBottomBox q B lo z₀.re => p.val.1) he
        · exact congrArg (fun p : poincareBottomBox q B lo z₀.re => p.val.2) he
      obtain ⟨m, hm⟩ := same_bottom_row_iff.1 hcols
      let h : translationSubgroup q :=
        (effectiveTranslation q).rangeRestrict (Multiplicative.ofAdd m)
      have heq : g i = (h : effectiveGamma0 q) * g j := by
        apply Subtype.ext
        change (g i : EffectiveModularGroup) =
          effectiveModularHom (T^m) * (g j : EffectiveModularGroup)
        rw [← hact i, ← hact j, hm, map_mul]
      have hrep : r i.val = (h : effectiveGamma0 q) * r j.val := by
        exact mul_right_cancel (show r i.val * (r a.val)⁻¹ =
          ((h : effectiveGamma0 q) * r j.val) * (r a.val)⁻¹ by
          simpa only [g, mul_assoc] using heq)
      apply Subtype.ext
      have hidx := poincareCosetRep_index (translationSubgroup q) h j.val
      change QuotientGroup.mk (((h : effectiveGamma0 q)*r j.val)⁻¹) = j.val at hidx
      rw [← hrep] at hidx
      have his : QuotientGroup.mk (r i.val)⁻¹ = i.val := by
        simpa [r] using poincareCosetRep_index (translationSubgroup q) 1 i.val
      exact his.symm.trans hidx
    let box := Classical.choice (poincareBottomBox_embedding hq (B := B) hlo z₀.re)
    let e (i : Visible) := box (row i)
    have he : Function.Injective e := box.injective.comp hInj
    letI : Finite Visible := Finite.of_injective e he
    letI inst : Fintype Visible := Fintype.ofFinite Visible
    let s : Finset (Gamma0CuspIndex q) :=
      (@Finset.univ Visible inst).map ⟨Subtype.val, Subtype.val_injective⟩
    have hs : s.card ≤ gamma0HeightOverlap q lo hi := by
      change ((@Finset.univ Visible inst).map (⟨Subtype.val,Subtype.val_injective⟩ :
        Visible ↪ Gamma0CuspIndex q)).card ≤ _
      rw [Finset.card_map, Finset.card_univ]
      simpa [gamma0HeightOverlap, B] using Fintype.card_le_of_injective e he
    refine ⟨s, hs, fun i hi => ?_⟩
    by_contra hψi
    apply hi
    exact Finset.mem_map.2 ⟨(⟨i,hψi⟩ : Visible), Finset.mem_univ _, rfl⟩
  · refine ⟨∅, Nat.zero_le _, fun i _ => ?_⟩
    by_contra hψi
    exact hne ⟨⟨i,hψi⟩⟩
theorem gamma0Poincare_layer_norm {q : ℕ} (hq : 0 < q) {lo hi : ℝ} (hlo : 0 < lo)
    (ψ : ℍ → ℂ) (hψ : Measurable ψ)
    (hInv : ∀ (k : translationSubgroup q) z, ψ (k • z) = ψ z)
    (hLayer : ∀ w, ψ w ≠ 0 → lo ≤ w.im ∧ w.im ≤ hi) :
    (∫⁻ z in gamma0PoincareDomain q, poincareDensity (gamma0PoincareSeries q ψ z)) ≤
      (gamma0HeightOverlap q lo hi : ℝ≥0∞) * ∫⁻ z in translationStrip, poincareDensity (ψ z) :=
  poincare_norm_bound (translationSubgroup q) _ (gamma0PoincareDomain_isFundamentalDomain q)
    (translationStrip_isFundamentalDomain q) (poincareCosetRep_bijective _) ψ hψ hInv _
    (gamma0Poincare_finite_overlap hq hlo ψ hLayer)
end H1.ShortC2
end
/- H1CShortC2PoincareParseval -/
section
open Complex MeasureTheory
open scoped ComplexConjugate
namespace H1.ShortC2
private noncomputable def poincarePhase (n : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (((n : ℂ)*(2*(Real.pi : ℂ)*Complex.I))*(x : ℂ))
theorem continuous_poincarePhase (n : ℤ) : Continuous (poincarePhase n) := by
  unfold poincarePhase
  fun_prop
theorem poincarePhase_add_integer (n k : ℤ) (x : ℝ) :
    poincarePhase n (x+k) = poincarePhase n x := by
  unfold poincarePhase
  rw [Complex.ofReal_add, Complex.ofReal_intCast, mul_add, Complex.exp_add]
  have he : Complex.exp (((n : ℂ)*(2*(Real.pi : ℂ)*Complex.I))*(k : ℂ)) = 1 := by
    convert Complex.exp_int_mul_two_pi_mul_I (n*k) using 2
    push_cast
    ring
  rw [he, mul_one]
theorem poincarePhase_mul_conj (n m : ℤ) (x : ℝ) :
    poincarePhase n x * conj (poincarePhase m x) = poincarePhase (n-m) x := by
  unfold poincarePhase
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  push_cast
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
  ring
theorem integral_poincarePhase (n : ℤ) :
    (∫ x in (0:ℝ)..1, poincarePhase n x) = if n = 0 then (1:ℂ) else 0 := by
  by_cases hn : n = 0
  · simp [hn, poincarePhase]
  · have hc : (n : ℂ)*(2*(Real.pi : ℂ)*Complex.I) ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hn)
        (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero)
    unfold poincarePhase
    rw [integral_exp_mul_complex hc]
    have hphase : Complex.exp ((n : ℂ)*(2*(Real.pi : ℂ)*Complex.I)) = 1 := by
      simpa only [← mul_assoc] using Complex.exp_int_mul_two_pi_mul_I n
    simp [hn, hphase]
theorem phase_kernel_integral (c : ℤ → ℂ) (n m : ℤ) :
    (∫ x in (0:ℝ)..1, c n * conj (c m) * poincarePhase (n-m) x) =
      if n = m then ((‖c n‖^2 : ℝ) : ℂ) else 0 := by
  rw [intervalIntegral.integral_const_mul, integral_poincarePhase]
  by_cases h : n = m
  · subst m
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  · simp [h, sub_ne_zero.mpr h]
theorem integral_norm_sq_poincarePhase_sum (s : Finset ℤ) (c : ℤ → ℂ) :
    (∫ x in (0:ℝ)..1, ‖∑ n ∈ s, c n * poincarePhase n x‖^2) =
      ∑ n ∈ s, ‖c n‖^2 := by
  classical
  have hexpand (x : ℝ) :
      ((‖∑ n ∈ s, c n * poincarePhase n x‖^2 : ℝ) : ℂ) =
        ∑ n ∈ s, ∑ m ∈ s, c n * conj (c m) * poincarePhase (n-m) x := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
    calc
      _ = c n * conj (c m) * (poincarePhase n x * conj (poincarePhase m x)) := by ring
      _ = _ := by rw [poincarePhase_mul_conj]
  have hcont (n m : ℤ) : Continuous (fun x : ℝ =>
      c n * conj (c m) * poincarePhase (n-m) x) :=
    continuous_const.mul (continuous_poincarePhase (n-m))
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [hexpand]
  push_cast
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [phase_kernel_integral]
      rw [Finset.sum_eq_single n]
      · simp
      · intro m _ hmn
        simp [Ne.symm hmn]
      · exact fun h => (h hn).elim
    · exact fun m _ => (hcont n m).intervalIntegrable _ _
  · intro n _
    exact (continuous_finsetSum _ fun m _ => hcont n m).intervalIntegrable _ _
end H1.ShortC2
end
/- H1CShortC2PoincareRadial -/
section
namespace H1.ShortC2
private noncomputable def poincareAngular (n : ℤ) : ℂ :=
  (n : ℂ)*(2*(Real.pi : ℂ)*Complex.I)
theorem hasDerivAt_poincare_ofReal (x : ℝ) : HasDerivAt (fun t : ℝ => (t:ℂ)) (1:ℂ) x := by
  let A : ℝ →L[ℝ] ℂ := ContinuousLinearMap.toSpanSingleton ℝ (1:ℂ)
  have hA (t : ℝ) : A t = (t:ℂ) := by simp [A, Complex.real_smul]
  have hF : (A : ℝ → ℂ) = (fun t : ℝ => (t:ℂ)) := funext hA
  have hs := A.hasFDerivAt (x := x)
  simpa only [hF, hA, Complex.ofReal_one] using hs.hasDerivAt
theorem hasDerivAt_poincarePhase (n : ℤ) (x : ℝ) :
    HasDerivAt (poincarePhase n) (poincareAngular n * poincarePhase n x) x := by
  have harg : HasDerivAt (fun t : ℝ => poincareAngular n*(t:ℂ)) (poincareAngular n) x := by
    simpa only [mul_one] using (hasDerivAt_poincare_ofReal x).const_mul (poincareAngular n)
  change HasDerivAt (fun t : ℝ => Complex.exp (poincareAngular n*(t:ℂ)))
    (poincareAngular n * Complex.exp (poincareAngular n*(x:ℂ))) x
  simpa only [Function.comp_def, mul_comm] using
    (Complex.hasDerivAt_exp (poincareAngular n*(x:ℂ))).comp x harg
private noncomputable def poincareRadialMode (n : ℤ) (φ : ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  φ ((n.natAbs : ℝ)*p.2) * poincarePhase n p.1 / (Real.sqrt (n.natAbs : ℝ) : ℂ)
theorem continuous_poincareRadialMode (n : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ) :
    Continuous (poincareRadialMode n φ) := by
  unfold poincareRadialMode
  exact ((hφ.comp (continuous_const.mul continuous_snd)).mul
    ((continuous_poincarePhase n).comp continuous_fst)).div_const _
theorem hasDerivAt_poincareRadialMode_x (n : ℤ) (φ : ℝ → ℂ) (x y : ℝ) :
    HasDerivAt (fun t : ℝ => poincareRadialMode n φ (t,y))
      (poincareAngular n * poincareRadialMode n φ (x,y)) x := by
  let δ : ℂ := (Real.sqrt (n.natAbs : ℝ) : ℂ)
  let f : ℂ := φ ((n.natAbs : ℝ)*y)
  have h := ((hasDerivAt_poincarePhase n x).const_mul f).div_const δ
  have hvalue : f * (poincareAngular n * poincarePhase n x) / δ =
      poincareAngular n * poincareRadialMode n φ (x,y) := by
    simp only [poincareRadialMode,f,δ,div_eq_mul_inv]
    ring
  rw [hvalue] at h
  exact h
theorem hasDerivAt_poincareRadialMode_y (n : ℤ) {φ dφ : ℝ → ℂ} (x y : ℝ)
    (hφ : HasDerivAt φ (dφ ((n.natAbs : ℝ)*y)) ((n.natAbs : ℝ)*y)) :
    HasDerivAt (fun t : ℝ => poincareRadialMode n φ (x,t))
      (((n.natAbs : ℝ) : ℂ) * poincareRadialMode n dφ (x,y)) y := by
  have ha : HasDerivAt (fun t : ℝ => (n.natAbs : ℝ)*t) (n.natAbs : ℝ) y := by
    simpa using (hasDerivAt_id y).const_mul (n.natAbs : ℝ)
  let δ : ℂ := (Real.sqrt (n.natAbs : ℝ) : ℂ)
  have hr := ((hφ.scomp y ha).mul_const (poincarePhase n x)).div_const δ
  have hvalue : ((n.natAbs : ℝ) • dφ ((n.natAbs : ℝ)*y)) * poincarePhase n x / δ =
      (((n.natAbs : ℝ) : ℂ) * poincareRadialMode n dφ (x,y)) := by
    simp only [poincareRadialMode,δ,Complex.real_smul,div_eq_mul_inv]
    ring
  rw [hvalue] at hr
  exact hr
theorem complex_natAbs_sq (n : ℤ) : (((n.natAbs : ℝ) : ℂ) ^ 2) = (n : ℂ)^2 := by
  cases n <;> simp [Int.cast_negSucc] <;> ring
private noncomputable def poincareRadialOperator (φ ddφ : ℝ → ℂ) (u : ℝ) : ℂ :=
  -((u^2 : ℝ) : ℂ)*ddφ u + (((2*Real.pi*u)^2 : ℝ) : ℂ)*φ u
theorem poincareRadialMode_laplacian (n : ℤ) (φ ddφ : ℝ → ℂ) (x y : ℝ) :
    -((y^2 : ℝ) : ℂ) *
        (poincareAngular n ^ 2 * poincareRadialMode n φ (x,y) +
          (((n.natAbs : ℝ) : ℂ)^2) * poincareRadialMode n ddφ (x,y)) =
      poincareRadialMode n (poincareRadialOperator φ ddφ) (x,y) := by
  have hω : poincareAngular n^2 = -(((n.natAbs : ℝ) : ℂ)^2 * (2*(Real.pi:ℂ))^2) := by
    rw [complex_natAbs_sq, poincareAngular, mul_pow, mul_pow, Complex.I_sq]
    ring
  rw [hω]
  unfold poincareRadialMode poincareRadialOperator
  push_cast
  simp only [div_eq_mul_inv]
  ring
end H1.ShortC2
end
/- H1CShortC2PoincareStrip -/
section
open Set MeasureTheory UpperHalfPlane
open scoped ENNReal NNReal
namespace H1.ShortC2
private noncomputable def hyperbolicDensityY (y : ℝ) : ℝ≥0∞ :=
  ↑((1 / ‖y‖₊)^2 : ℝ≥0)
theorem measurable_densityY : Measurable hyperbolicDensityY := by
  unfold hyperbolicDensityY
  fun_prop
theorem translationStrip_image_prod :
    Complex.measurableEquivRealProd '' (UpperHalfPlane.coe '' translationStrip) =
      Ico (0:ℝ) 1 ×ˢ Ioi (0:ℝ) := by
  ext p
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨hz,z.im_pos⟩
  · intro hp
    let z : ℍ := ⟨⟨p.1,p.2⟩,hp.2⟩
    exact ⟨z,⟨z,hp.1,rfl⟩,rfl⟩
theorem measurePreserving_upperHalfPlane_coe :
    MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
      (volume.restrict (range UpperHalfPlane.coe)) := by
  exact ⟨measurable_coe, by rw [measurableEmbedding_coe.map_comap]⟩
theorem lintegral_translationStrip_coords (F : ℝ × ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z in translationStrip, F (z.re,z.im)) =
      ∫⁻ y in Ioi 0, ∫⁻ x in Ico (0:ℝ) 1, hyperbolicDensityY y * F (x,y) := by
  let W : ℝ × ℝ → ℝ≥0∞ := fun p => hyperbolicDensityY p.2 * F p
  have hW : Measurable W := (measurable_densityY.comp measurable_snd).mul hF
  have hD :
      Measurable (fun z : ℍ => ↑((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0)^2) : ℍ → ℝ≥0∞) := by
    have hd (z : ℍ) : ‖z.im‖₊ = NNReal.mk z.im z.im_pos.le := Real.nnnorm_of_nonneg z.im_pos.le
    simp only [← hd]
    exact measurable_densityY.comp continuous_im.measurable
  have hF' : Measurable (fun z : ℍ => F (z.re,z.im)) :=
    hF.comp (continuous_re.measurable.prodMk continuous_im.measurable)
  calc
    _ = ∫⁻ z in translationStrip, W (z.re,z.im) ∂(volume.comap UpperHalfPlane.coe) := by
      rw [UpperHalfPlane.volume_def, setLIntegral_withDensity_eq_setLIntegral_mul _ hD hF'
        measurable_translationStrip]
      apply setLIntegral_congr_fun measurable_translationStrip
      intro z _
      change _ = hyperbolicDensityY z.im * F (z.re,z.im)
      unfold hyperbolicDensityY
      rw [Real.nnnorm_of_nonneg z.im_pos.le, Pi.mul_apply]
    _ = ∫⁻ w in UpperHalfPlane.coe '' translationStrip,
        W (Complex.measurableEquivRealProd w) ∂(volume.restrict (range UpperHalfPlane.coe)) := by
      exact measurePreserving_upperHalfPlane_coe.setLIntegral_comp_emb measurableEmbedding_coe
        (fun w => W (Complex.measurableEquivRealProd w)) translationStrip
    _ = ∫⁻ w in UpperHalfPlane.coe '' translationStrip,
        W (Complex.measurableEquivRealProd w) := by
      rw [Measure.restrict_restrict']
      · rw [inter_eq_self_of_subset_left (image_subset_range _ _)]
      · exact measurableEmbedding_coe.measurableSet_range
    _ = ∫⁻ p in Ico (0:ℝ) 1 ×ˢ Ioi 0, W p := by
      rw [← translationStrip_image_prod]
      exact Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_emb
        Complex.measurableEquivRealProd.measurableEmbedding W _
    _ = _ := by
      rw [Measure.volume_eq_prod, setLIntegral_prod_symm _ hW.aemeasurable]
theorem integral_translationStrip_cancel_density (F : ℝ × ℝ → ℂ) :
    (∫ z in translationStrip, ((z.im ^ 2 : ℝ) : ℂ) * F (z.re,z.im)) =
      ∫ p in Ico (0:ℝ) 1 ×ˢ Ioi (0:ℝ), F p ∂((volume : Measure ℝ).prod volume) := by
  have hD : Measurable (fun z : ℍ => (1 / NNReal.mk z.im z.im_pos.le : ℝ≥0)^2) := by
    refine (measurable_const.div ?_).pow_const _
    exact (continuous_im.subtype_mk _).measurable
  calc
    _ = ∫ z in translationStrip, F (z.re,z.im) ∂(volume.comap UpperHalfPlane.coe) := by
      rw [UpperHalfPlane.volume_def,
        setIntegral_withDensity_eq_setIntegral_smul hD _ measurable_translationStrip]
      apply setIntegral_congr_fun measurable_translationStrip
      intro z _
      have hY : ((↑((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0)^2) : ℝ) : ℂ) *
          ((z.im^2 : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_one]
        congr 1
        simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_mk]
        field_simp [z.im_ne_zero]
      change (((↑((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0)^2) : ℝ)) •
        (((z.im^2 : ℝ) : ℂ)*F (z.re,z.im))) = _
      rw [Complex.real_smul, ← mul_assoc, hY, one_mul]
    _ = ∫ w in UpperHalfPlane.coe '' translationStrip,
        F (Complex.measurableEquivRealProd w) ∂(volume.restrict (range UpperHalfPlane.coe)) :=
      (measurePreserving_upperHalfPlane_coe.setIntegral_image_emb measurableEmbedding_coe
        (fun w => F (Complex.measurableEquivRealProd w)) translationStrip).symm
    _ = ∫ w in UpperHalfPlane.coe '' translationStrip, F (Complex.measurableEquivRealProd w) := by
      rw [Measure.restrict_restrict']
      · rw [inter_eq_self_of_subset_left (image_subset_range _ _)]
      · exact measurableEmbedding_coe.measurableSet_range
    _ = _ := by
      rw [← translationStrip_image_prod, ← Measure.volume_eq_prod]
      exact (Complex.volume_preserving_equiv_real_prod.setIntegral_image_emb
        Complex.measurableEquivRealProd.measurableEmbedding F _).symm
end H1.ShortC2
end
/- H1CShortC2PoincareGreen -/
section
open Filter MeasureTheory Set
namespace H1.ShortC2
theorem integrableOn_rect {a b c d : ℝ} {F : ℝ × ℝ → ℂ}
    (hF : ContinuousOn F (Icc a b ×ˢ Icc c d)) :
    IntegrableOn F (Icc a b ×ˢ Icc c d) ((volume : Measure ℝ).prod volume) := by
  rw [← Measure.volume_eq_prod]
  exact hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
theorem setIntegral_rect_partial_mul_add_zero {a b c d : ℝ} (hcd : c ≤ d)
    {U dU V dV : ℝ × ℝ → ℂ}
    (hU : ContinuousOn U (Icc a b ×ˢ Icc c d))
    (hdU : ContinuousOn dU (Icc a b ×ˢ Icc c d))
    (hV : ContinuousOn V (Icc a b ×ˢ Icc c d))
    (hdV : ContinuousOn dV (Icc a b ×ˢ Icc c d))
    (hderU : ∀ x ∈ Icc a b, ∀ y ∈ Ioo c d, HasDerivAt (fun t => U (x,t)) (dU (x,y)) y)
    (hderV : ∀ x ∈ Icc a b, ∀ y ∈ Ioo c d, HasDerivAt (fun t => V (x,t)) (dV (x,y)) y)
    (hEdge : ∀ x ∈ Icc a b, U (x,d) * V (x,d) = U (x,c) * V (x,c)) :
    (∫ p in Icc a b ×ˢ Icc c d, (dU p * V p + U p * dV p) ∂(volume.prod volume)) = 0 := by
  have hContinuous : ContinuousOn (fun p => dU p * V p + U p * dV p)
      (Icc a b ×ˢ Icc c d) := (hdU.mul hV).add (hU.mul hdV)
  rw [setIntegral_prod (fun p => dU p * V p + U p * dV p) (integrableOn_rect hContinuous)]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  have hm : MapsTo (fun y : ℝ => (x,y)) (Icc c d) (Icc a b ×ˢ Icc c d) :=
    fun _ hy => ⟨hx,hy⟩
  have hc : Continuous (fun y : ℝ => (x,y)) := continuous_const.prodMk continuous_id
  have hu := hU.comp hc.continuousOn hm
  have hv := hV.comp hc.continuousOn hm
  have hdu := hdU.comp hc.continuousOn hm
  have hdv := hdV.comp hc.continuousOn hm
  have hh := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
    (a := c) (b := d) (u := fun t => U (x,t)) (v := fun t => V (x,t))
    (u' := fun t => dU (x,t)) (v' := fun t => dV (x,t))
    (by simpa only [uIcc_of_le hcd, Function.comp_def] using hu)
    (by simpa only [uIcc_of_le hcd, Function.comp_def] using hv)
    (by simpa [min_eq_left hcd,max_eq_right hcd] using hderU x hx)
    (by simpa [min_eq_left hcd,max_eq_right hcd] using hderV x hx)
    (ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hcd, Function.comp_def] using hdu))
    (ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hcd, Function.comp_def] using hdv))
  rw [intervalIntegral.integral_of_le hcd, ← integral_Icc_eq_integral_Ioc,
    hEdge x hx, sub_self] at hh
  exact hh
theorem poincareGreen_rect {a b : ℝ} (hab : a ≤ b)
    {Ux Uy Uxx Uyy V Vx Vy : ℝ × ℝ → ℂ}
    (hUx : ContinuousOn Ux (Icc (0:ℝ) 1 ×ˢ Icc a b))
    (hUy : ContinuousOn Uy (Icc (0:ℝ) 1 ×ˢ Icc a b))
    (hUxx : ContinuousOn Uxx (Icc (0:ℝ) 1 ×ˢ Icc a b))
    (hUyy : ContinuousOn Uyy (Icc (0:ℝ) 1 ×ˢ Icc a b))
    (hV : ContinuousOn V (Icc (0:ℝ) 1 ×ˢ Icc a b))
    (hVx : ContinuousOn Vx (Icc (0:ℝ) 1 ×ˢ Icc a b))
    (hVy : ContinuousOn Vy (Icc (0:ℝ) 1 ×ˢ Icc a b))
    (hDx : ∀ y ∈ Icc a b, ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (fun t => Ux (t,y)) (Uxx (x,y)) x)
    (hDy : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Ioo a b, HasDerivAt (fun t => Uy (x,t)) (Uyy (x,y)) y)
    (hDvx : ∀ y ∈ Icc a b, ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (fun t => V (t,y)) (Vx (x,y)) x)
    (hDvy : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Ioo a b, HasDerivAt (fun t => V (x,t)) (Vy (x,y)) y)
    (hPeriodUx : ∀ y ∈ Icc a b, Ux (1,y) = Ux (0,y))
    (hPeriodV : ∀ y ∈ Icc a b, V (1,y) = V (0,y))
    (hVanishing : ∀ x ∈ Icc (0:ℝ) 1, Uy (x,a) = 0 ∧ Uy (x,b) = 0) :
    let R := Icc (0:ℝ) 1 ×ˢ Icc a b
    (∫ p in R, (Ux p * Vx p + Uy p * Vy p) ∂(volume.prod volume)) =
      ∫ p in R, (-(Uxx p + Uyy p) * V p) ∂(volume.prod volume) := by
  let R := Icc (0:ℝ) 1 ×ˢ Icc a b
  have hSwap : MapsTo Prod.swap (Icc a b ×ˢ Icc (0:ℝ) 1) R := fun _ hp => ⟨hp.2,hp.1⟩
  have hx : (∫ p in R, (Uxx p * V p + Ux p * Vx p) ∂(volume.prod volume)) = 0 := by
    rw [← setIntegral_prod_swap]
    exact setIntegral_rect_partial_mul_add_zero (by norm_num : (0:ℝ) ≤ 1)
      (hUx.comp continuous_swap.continuousOn hSwap) (hUxx.comp continuous_swap.continuousOn hSwap)
      (hV.comp continuous_swap.continuousOn hSwap) (hVx.comp continuous_swap.continuousOn hSwap)
      hDx hDvx (fun y hy => by
        change Ux (1,y) * V (1,y) = Ux (0,y) * V (0,y)
        rw [hPeriodUx y hy, hPeriodV y hy])
  have hy : (∫ p in R, (Uyy p * V p + Uy p * Vy p) ∂(volume.prod volume)) = 0 :=
    setIntegral_rect_partial_mul_add_zero hab hUy hUyy hV hVy hDy hDvy
      (fun x hx => by simp [(hVanishing x hx).1,(hVanishing x hx).2])
  have ixx : IntegrableOn (fun p => Uxx p * V p) R (volume.prod volume) := integrableOn_rect (hUxx.mul hV)
  have iyy : IntegrableOn (fun p => Uyy p * V p) R (volume.prod volume) := integrableOn_rect (hUyy.mul hV)
  have ix : IntegrableOn (fun p => Ux p * Vx p) R (volume.prod volume) := integrableOn_rect (hUx.mul hVx)
  have iy : IntegrableOn (fun p => Uy p * Vy p) R (volume.prod volume) := integrableOn_rect (hUy.mul hVy)
  rw [integral_add ixx ix] at hx
  rw [integral_add iyy iy] at hy
  have he : (fun p => -(Uxx p + Uyy p) * V p) =
      (fun p => -(Uxx p * V p + Uyy p * V p)) := by funext p; ring
  change (∫ p in R, (Ux p * Vx p + Uy p * Vy p) ∂(volume.prod volume)) =
    ∫ p in R, (-(Uxx p + Uyy p) * V p) ∂(volume.prod volume)
  rw [integral_add ix iy, he, integral_neg, integral_add ixx iyy]
  linear_combination hx + hy
end H1.ShortC2
end
/- H1CShortC2PoincareRadialStrip -/
section
open Set MeasureTheory UpperHalfPlane
namespace H1.ShortC2
theorem setIntegral_full_strip_eq_rect {a b : ℝ} (ha : 0 < a)
    (F : ℝ × ℝ → ℂ) (hF : ∀ p : ℝ × ℝ, p.2 ∉ Icc a b → F p = 0) :
    (∫ p in Ico (0:ℝ) 1 ×ˢ Ioi (0:ℝ), F p ∂((volume : Measure ℝ).prod volume)) =
      ∫ p in Icc (0:ℝ) 1 ×ˢ Icc a b, F p ∂((volume : Measure ℝ).prod volume) := by
  have hRestrict : (volume : Measure ℝ).restrict (Ico 0 1) = volume.restrict (Icc 0 1) :=
    Measure.restrict_congr_set Ico_ae_eq_Icc
  calc
    _ = ∫ p in Icc (0:ℝ) 1 ×ˢ Ioi (0:ℝ), F p ∂((volume : Measure ℝ).prod volume) := by
      rw [← Measure.prod_restrict, hRestrict, Measure.prod_restrict]
    _ = _ := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_Icc.prod measurableSet_Ioi)
        (fun p hp => ⟨hp.1,ha.trans_le hp.2.1⟩)
      intro p hp
      exact hF p (fun hy => hp.2 ⟨hp.1.1,hy⟩)
theorem poincareGreen_radialMode_strip (n : ℤ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {φ dφ ddφ : ℝ → ℂ} (hφ : Continuous φ) (hdφ : Continuous dφ) (hddφ : Continuous ddφ)
    (hDerφ : ∀ u, HasDerivAt φ (dφ u) u) (hDerdφ : ∀ u, HasDerivAt dφ (ddφ u) u)
    (hSupport : ∀ y ∉ Ioo a b, φ ((n.natAbs : ℝ)*y) = 0 ∧ dφ ((n.natAbs : ℝ)*y) = 0 ∧
        ddφ ((n.natAbs : ℝ)*y) = 0)
    {V Vx Vy : ℝ × ℝ → ℂ}
    (hV : ContinuousOn V (Icc (0:ℝ) 1 ×ˢ Icc a b))
    (hVx : ContinuousOn Vx (Icc (0:ℝ) 1 ×ˢ Icc a b))
    (hVy : ContinuousOn Vy (Icc (0:ℝ) 1 ×ˢ Icc a b))
    (hDx : ∀ y ∈ Icc a b, ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (fun t => V (t,y)) (Vx (x,y)) x)
    (hDy : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Ioo a b, HasDerivAt (fun t => V (x,t)) (Vy (x,y)) y)
    (hPeriod : ∀ y ∈ Icc a b, V (1,y) = V (0,y)) :
    (∫ z in translationStrip, ((z.im^2 : ℝ):ℂ) *
      (poincareAngular n * poincareRadialMode n φ (z.re,z.im) * Vx (z.re,z.im) +
        (((n.natAbs : ℝ):ℂ) * poincareRadialMode n dφ (z.re,z.im)) * Vy (z.re,z.im))) =
      ∫ z in translationStrip, poincareRadialMode n (poincareRadialOperator φ ddφ) (z.re,z.im) *
        V (z.re,z.im) := by
  let Ux (p : ℝ × ℝ) := poincareAngular n * poincareRadialMode n φ p
  let Uy (p : ℝ × ℝ) := ((n.natAbs : ℝ):ℂ) * poincareRadialMode n dφ p
  let Uxx (p : ℝ × ℝ) := poincareAngular n^2 * poincareRadialMode n φ p
  let Uyy (p : ℝ × ℝ) := ((n.natAbs : ℝ):ℂ)^2 * poincareRadialMode n ddφ p
  let F (p : ℝ × ℝ) := Ux p * Vx p + Uy p * Vy p
  let G (p : ℝ × ℝ) := -(Uxx p + Uyy p) * V p
  have hOp (z : ℍ) : poincareRadialMode n (poincareRadialOperator φ ddφ) (z.re,z.im) * V (z.re,z.im) =
      ((z.im^2 : ℝ):ℂ) * G (z.re,z.im) := by
    rw [← poincareRadialMode_laplacian n φ ddφ z.re z.im]
    simp only [G, Uxx, Uyy]
    ring
  have hOff (p : ℝ × ℝ) (hp : p.2 ∉ Icc a b) : F p = 0 ∧ G p = 0 := by
    have hp' : p.2 ∉ Ioo a b := fun h => hp ⟨h.1.le,h.2.le⟩
    obtain ⟨h₀,h₁,h₂⟩ := hSupport p.2 hp'
    simp only [F,G,Ux,Uy,Uxx,Uyy,poincareRadialMode,h₀,h₁,h₂,
      zero_mul, zero_div, mul_zero, add_zero, neg_zero, and_self]
  change (∫ z in translationStrip, ((z.im^2 : ℝ):ℂ) * F (z.re,z.im)) = _
  simp_rw [hOp]
  rw [integral_translationStrip_cancel_density F, integral_translationStrip_cancel_density G,
    setIntegral_full_strip_eq_rect ha F (fun p hp => (hOff p hp).1),
    setIntegral_full_strip_eq_rect ha G (fun p hp => (hOff p hp).2)]
  exact poincareGreen_rect hab
    ((continuous_poincareRadialMode n hφ).const_mul _).continuousOn
    ((continuous_poincareRadialMode n hdφ).const_mul _).continuousOn
    ((continuous_poincareRadialMode n hφ).const_mul _).continuousOn
    ((continuous_poincareRadialMode n hddφ).const_mul _).continuousOn
    hV hVx hVy
    (fun y _ x _ => by
      simpa only [Ux,Uxx,pow_two,mul_assoc] using
        (hasDerivAt_poincareRadialMode_x n φ x y).const_mul (poincareAngular n))
    (fun x _ y _ => by
      simpa only [Uy,Uyy,pow_two,mul_assoc] using
        (hasDerivAt_poincareRadialMode_y n (dφ := ddφ) x y (hDerdφ _)).const_mul ((n.natAbs : ℝ):ℂ))
    hDx hDy
    (fun y _ => by
      have hh : poincarePhase n 1 = poincarePhase n 0 := by simpa using poincarePhase_add_integer n 1 0
      simp [Ux,poincareRadialMode,hh])
    hPeriod
    (fun x _ => by
      have h₀ := (hSupport a (fun hp => (lt_irrefl a) hp.1)).2.1
      have h₁ := (hSupport b (fun hp => (lt_irrefl b) hp.2)).2.1
      simp only [Uy,poincareRadialMode,h₀,h₁,zero_mul,zero_div,mul_zero,and_self])
end H1.ShortC2
end
/- H1CShortC2PoincareEnergy -/
section
open Matrix UpperHalfPlane
open scoped ComplexConjugate MatrixGroups
namespace H1.ShortC2
private noncomputable def poincareEnergy (z : ℍ) (A B : ℂ →L[ℝ] ℂ) : ℂ :=
  ((z.im ^ 2 : ℝ) : ℂ) * (A 1 * conj (B 1) + A Complex.I * conj (B Complex.I))
theorem realLinear_apply_complex (A : ℂ →L[ℝ] ℂ) (w : ℂ) :
    A w = (w.re : ℂ) * A 1 + (w.im : ℂ) * A Complex.I := by
  calc
    A w = A (w.re • (1 : ℂ) + w.im • Complex.I) := by
      apply congrArg A
      apply Complex.ext <;> simp [Complex.real_smul]
    _ = _ := by rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
theorem complexDirectional_rotation (A B : ℂ →L[ℝ] ℂ) (w : ℂ) :
    A w * conj (B w) + A (w*Complex.I) * conj (B (w*Complex.I)) =
      ((‖w‖^2 : ℝ) : ℂ) * (A 1 * conj (B 1) + A Complex.I * conj (B Complex.I)) := by
  rw [realLinear_apply_complex A w, realLinear_apply_complex B w,
    realLinear_apply_complex A (w*Complex.I), realLinear_apply_complex B (w*Complex.I),
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    zero_sub, zero_add, add_zero, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg,
    map_add, map_mul, map_neg, Complex.conj_ofReal]
  ring
theorem positive_moebiusDerivative_apply {g : GL (Fin 2) ℝ}
    (hg : 0 < g.det.val) (z : ℍ) (w : ℂ) :
    UpperHalfPlane.smulFDeriv g z w = (g.det.val / UpperHalfPlane.denom g z ^ 2)*w := by
  have h : 0 < g.val.det := hg
  simp [UpperHalfPlane.smulFDeriv, UpperHalfPlane.σ, h, mul_comm]
theorem positive_moebiusDerivative_height {g : GL (Fin 2) ℝ}
    (hg : 0 < g.det.val) (z : ℍ) :
    z.im * ‖(g.det.val : ℂ) / UpperHalfPlane.denom g z ^ 2‖ = (g • z).im := by
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hg,
    UpperHalfPlane.im_smul_eq_div_normSq, abs_of_pos hg, Complex.normSq_eq_norm_sq]
  ring
theorem poincareEnergy_moebius {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val)
    (z : ℍ) (A B : ℂ →L[ℝ] ℂ) :
    poincareEnergy z (A ∘L UpperHalfPlane.smulFDeriv g z)
      (B ∘L UpperHalfPlane.smulFDeriv g z) = poincareEnergy (g • z) A B := by
  unfold poincareEnergy
  simp only [ContinuousLinearMap.comp_apply, positive_moebiusDerivative_apply hg,
    mul_one, complexDirectional_rotation]
  rw [← mul_assoc, ← Complex.ofReal_mul, ← mul_pow, positive_moebiusDerivative_height hg z]
theorem poincareEnergy_comp_moebius {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val)
    (z : ℍ) {F G : ℂ → ℂ}
    (hF : DifferentiableAt ℝ F (g • z : ℍ)) (hG : DifferentiableAt ℝ G (g • z : ℍ)) :
    poincareEnergy z
      (fderiv ℝ (fun w : ℂ => F (g • UpperHalfPlane.ofComplex w : ℍ)) z)
      (fderiv ℝ (fun w : ℂ => G (g • UpperHalfPlane.ofComplex w : ℍ)) z) =
        poincareEnergy (g • z) (fderiv ℝ F (g • z : ℍ)) (fderiv ℝ G (g • z : ℍ)) := by
  let W (w : ℂ) := ((g • UpperHalfPlane.ofComplex w : ℍ) : ℂ)
  have hD : HasFDerivAt W (UpperHalfPlane.smulFDeriv g z) (z : ℂ) :=
    (UpperHalfPlane.hasStrictFDerivAt_smul g z).hasFDerivAt
  have hFw : HasFDerivAt F (fderiv ℝ F (g • z : ℍ)) (W (z : ℂ)) := by
    simpa [W] using hF.hasFDerivAt
  have hGw : HasFDerivAt G (fderiv ℝ G (g • z : ℍ)) (W (z : ℂ)) := by
    simpa [W] using hG.hasFDerivAt
  change poincareEnergy z (fderiv ℝ (F ∘ W) (z : ℂ)) (fderiv ℝ (G ∘ W) (z : ℂ)) = _
  rw [(hFw.comp (z : ℂ) hD).fderiv, (hGw.comp (z : ℂ) hD).fderiv]
  exact poincareEnergy_moebius hg z _ _
end H1.ShortC2
end
/- H1CShortC2PoincareLocal -/
section
open Filter Function MeasureTheory Set Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open scoped MatrixGroups Topology
namespace H1.ShortC2
theorem gamma0CuspIndex_eq_of_bottom_row {q : ℕ} {i j : Gamma0CuspIndex q}
    {A B : SL(2, ℤ)}
    (hA : effectiveModularHom A =
      ((poincareCosetRep (translationSubgroup q) i : effectiveGamma0 q) : EffectiveModularGroup))
    (hB : effectiveModularHom B =
      ((poincareCosetRep (translationSubgroup q) j : effectiveGamma0 q) : EffectiveModularGroup))
    (hrow : A 1 = B 1) : i = j := by
  obtain ⟨m, hm⟩ := same_bottom_row_iff.1 hrow
  let h : translationSubgroup q :=
    (effectiveTranslation q).rangeRestrict (Multiplicative.ofAdd m)
  have he : poincareCosetRep (translationSubgroup q) i =
      (h : effectiveGamma0 q)*poincareCosetRep (translationSubgroup q) j := by
    apply Subtype.ext
    change ((poincareCosetRep (translationSubgroup q) i : effectiveGamma0 q) : EffectiveModularGroup) =
      effectiveModularHom (T^m) *
        ((poincareCosetRep (translationSubgroup q) j : effectiveGamma0 q) : EffectiveModularGroup)
    rw [← hA, ← hB, hm, map_mul]
  have hi : QuotientGroup.mk (poincareCosetRep (translationSubgroup q) i)⁻¹ = i := by
    simpa using poincareCosetRep_index (translationSubgroup q) 1 i
  have hj := poincareCosetRep_index (translationSubgroup q) h j
  rw [← he] at hj
  exact hi.symm.trans hj
theorem gamma0Poincare_uniform_local_overlap (q : ℕ) {lo L U R : ℝ}
    (hlo : 0 < lo) (hL : 0 < L) (ψ : ℍ → ℂ)
    (hSupport : ∀ z, ψ z ≠ 0 → lo ≤ z.im) :
    ∃ s : Finset (Gamma0CuspIndex q), ∀ z : ℍ,
      (L ≤ z.im ∧ z.im ≤ U ∧ |z.re| ≤ R) →
      ∀ i ∉ s, ψ (poincareCosetRep (translationSubgroup q) i • z) = 0 := by
  classical
  let r := poincareCosetRep (translationSubgroup q)
  let Visible := {i : Gamma0CuspIndex q // ∃ z : ℍ,
    (L ≤ z.im ∧ z.im ≤ U ∧ |z.re| ≤ R) ∧ ψ (r i • z) ≠ 0}
  have hlift (i : Visible) := effectiveGamma0_positiveLift (r i.val)
  choose A hA hpos hact using hlift
  let l := min L lo
  have hl : 0 < l := lt_min hL hlo
  let B := Real.sqrt (U/l)
  let C := B/l
  let D := B+C*R
  let box : Set (ℤ × ℤ) := Icc 0 ⌈C⌉ ×ˢ Icc (-⌈D⌉) ⌈D⌉
  have hFin : box.Finite := (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  have hmem (i : Visible) : (A i 1 0, A i 1 1) ∈ box := by
    obtain ⟨z, hz, hψ⟩ := i.property
    have hsmul : A i • z = r i.val • z := by
      rw [← effectiveModular_smul, hact] <;> rfl
    have hg := bottom_row_height_bounds (A i) z hl ((min_le_left _ _).trans hz.1) hz.2.1
      (by rw [hsmul]; exact (min_le_right _ _).trans (hSupport _ hψ))
    have hc0 : 0 ≤ A i 1 0 := (hpos i).elim (fun h => h.le) (fun h => h.1.ge)
    have hd : |(A i 1 1 : ℝ)| ≤ D := by
      have hR := (abs_nonneg z.re).trans hz.2.2
      calc
        _ = |(A i 1 0 : ℝ)*z.re+(A i 1 1 : ℝ) - (A i 1 0 : ℝ)*z.re| := by ring_nf
        _ ≤ |(A i 1 0 : ℝ)*z.re+(A i 1 1 : ℝ)| + |(A i 1 0 : ℝ)*z.re| := by
          simpa using abs_sub_le ((A i 1 0 : ℝ)*z.re+(A i 1 1 : ℝ)) 0
            ((A i 1 0 : ℝ)*z.re)
        _ ≤ B+C*R := by
          rw [abs_mul]
          exact add_le_add hg.2 (mul_le_mul hg.1 hz.2.2 (abs_nonneg _) (by positivity))
    have hc : (A i 1 0 : ℝ) ≤ (⌈C⌉ : ℝ) :=
      (le_abs_self _).trans (hg.1.trans (Int.le_ceil _))
    have hD : -(⌈D⌉ : ℝ) ≤ (A i 1 1 : ℝ) ∧ (A i 1 1 : ℝ) ≤ (⌈D⌉ : ℝ) :=
      abs_le.mp (hd.trans (Int.le_ceil _))
    exact ⟨⟨hc0, by exact_mod_cast hc⟩, ⟨by exact_mod_cast hD.1, by exact_mod_cast hD.2⟩⟩
  let row (i : Visible) : box := ⟨(A i 1 0, A i 1 1), hmem i⟩
  have hInj : Injective row := by
    intro i j e
    apply Subtype.ext
    apply gamma0CuspIndex_eq_of_bottom_row (hact i) (hact j)
    funext k
    fin_cases k
    · exact congrArg (fun p : box => p.val.1) e
    · exact congrArg (fun p : box => p.val.2) e
  letI : Finite box := hFin
  letI : Finite Visible := Finite.of_injective row hInj
  letI inst : Fintype Visible := Fintype.ofFinite Visible
  refine ⟨(@Finset.univ Visible inst).map ⟨Subtype.val, Subtype.val_injective⟩, fun z hz i hi => ?_⟩
  by_contra hψ
  exact hi (Finset.mem_map.2 ⟨(⟨i,z,hz,hψ⟩ : Visible), Finset.mem_univ _, rfl⟩)
theorem gamma0Poincare_eventually_zero_outside (q : ℕ) {lo : ℝ} (hlo : 0 < lo)
    (ψ : ℍ → ℂ) (hψ : ∀ z, ψ z ≠ 0 → lo ≤ z.im) (z : ℍ) :
    ∃ s : Finset (Gamma0CuspIndex q), ∀ᶠ w in 𝓝 z, ∀ i ∉ s,
      ψ (poincareCosetRep (translationSubgroup q) i • w) = 0 := by
  obtain ⟨s,hs⟩ := gamma0Poincare_uniform_local_overlap q hlo
    (div_pos z.im_pos (by norm_num : (0:ℝ)<2)) (U := z.im+1) (R := |z.re|+1) ψ hψ
  let O : Set ℍ := {w | z.im/2 < w.im ∧ w.im < z.im+1 ∧ |w.re| < |z.re|+1}
  have hO : IsOpen O := (isOpen_lt continuous_const continuous_im).inter
    ((isOpen_lt continuous_im continuous_const).inter (isOpen_lt continuous_re.abs continuous_const))
  have hz : z ∈ O := ⟨by linarith [z.im_pos], by linarith, by linarith⟩
  have hN : ∀ᶠ w in 𝓝 z, w ∈ O := hO.mem_nhds hz
  refine ⟨s, hN.mono fun w hw => ?_⟩
  change w ∈ O at hw
  exact hs w ⟨hw.1.le, hw.2.1.le, hw.2.2.le⟩
theorem gamma0PoincareSeries_eventually_eq_finset_sum (q : ℕ) {lo : ℝ} (hlo : 0 < lo)
    (ψ : ℍ → ℂ) (hψ : ∀ z, ψ z ≠ 0 → lo ≤ z.im) (z : ℍ) :
    ∃ s : Finset (Gamma0CuspIndex q), ∀ᶠ w in 𝓝 z,
      gamma0PoincareSeries q ψ w = ∑ i ∈ s, ψ (poincareCosetRep (translationSubgroup q) i • w) := by
  obtain ⟨s,hs⟩ := gamma0Poincare_eventually_zero_outside q hlo ψ hψ z
  exact ⟨s, hs.mono fun w hw => tsum_eq_sum hw⟩
end H1.ShortC2
end
/- H1CShortC2PoincareEnergyUnfold -/
section
open Filter Function MeasureTheory Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open scoped ComplexConjugate MatrixGroups Topology
namespace H1.ShortC2
private noncomputable def poincareDifferential (F : ℍ → ℂ) (z : ℍ) : ℂ →L[ℝ] ℂ :=
  fderiv ℝ (F ∘ UpperHalfPlane.ofComplex) (z : ℂ)
private noncomputable def poincareEnergyDensity (F G : ℍ → ℂ) (z : ℍ) : ℂ :=
  poincareEnergy z (poincareDifferential F z) (poincareDifferential G z)
theorem effectiveGamma0_pullback {q : ℕ} (g : effectiveGamma0 q) :
    ∃ A : GL (Fin 2) ℝ, 0 < A.det.val ∧ ∀ z : ℍ, A • z = g • z := by
  obtain ⟨A,_,_,hA⟩ := effectiveGamma0_positiveLift g
  refine ⟨(A : GL (Fin 2) ℝ), ?_, fun z => ?_⟩
  · have hd : (A : GL (Fin 2) ℝ).det = 1 := SpecialLinearGroup.det_mapGL A
    rw [hd]
    norm_num
  · change A • z = g • z
    rw [← effectiveModular_smul, hA]
    rfl
theorem differentiableAt_effectiveGamma0_pullback {q : ℕ} (g : effectiveGamma0 q)
    (ψ : ℍ → ℂ) (z : ℍ)
    (hψ : DifferentiableAt ℝ (ψ ∘ UpperHalfPlane.ofComplex) ((g • z : ℍ) : ℂ)) :
    DifferentiableAt ℝ (fun w : ℂ => ψ (g • UpperHalfPlane.ofComplex w)) (z : ℂ) := by
  obtain ⟨A,_,hA⟩ := effectiveGamma0_pullback g
  have hs := (UpperHalfPlane.hasStrictFDerivAt_smul A z).hasFDerivAt.differentiableAt
  have hψ' : DifferentiableAt ℝ (ψ ∘ UpperHalfPlane.ofComplex)
      ((A • UpperHalfPlane.ofComplex (z : ℂ) : ℍ) : ℂ) := by simpa [hA] using hψ
  simpa only [Function.comp_def, UpperHalfPlane.ofComplex_apply, hA] using
    hψ'.comp (z : ℂ) hs
theorem poincareEnergyDensity_pullback_invariant {q : ℕ} (g : effectiveGamma0 q)
    {ψ Φ : ℍ → ℂ} (z : ℍ)
    (hψ : DifferentiableAt ℝ (ψ ∘ UpperHalfPlane.ofComplex) ((g • z : ℍ) : ℂ))
    (hΦ : DifferentiableAt ℝ (Φ ∘ UpperHalfPlane.ofComplex) ((g • z : ℍ) : ℂ))
    (hInvΦ : ∀ h : effectiveGamma0 q, ∀ w, Φ (h • w) = Φ w) :
    poincareEnergyDensity (fun w => ψ (g • w)) Φ z = poincareEnergyDensity ψ Φ (g • z) := by
  obtain ⟨A,hA,hact⟩ := effectiveGamma0_pullback g
  have hψ' : DifferentiableAt ℝ (ψ ∘ UpperHalfPlane.ofComplex) ((A • z : ℍ) : ℂ) := by
    simpa only [hact] using hψ
  have hΦ' : DifferentiableAt ℝ (Φ ∘ UpperHalfPlane.ofComplex) ((A • z : ℍ) : ℂ) := by
    simpa only [hact] using hΦ
  simpa only [poincareEnergyDensity, poincareDifferential, Function.comp_def,
    UpperHalfPlane.ofComplex_apply, hact, hInvΦ] using
    poincareEnergy_comp_moebius hA z hψ' hΦ'
theorem poincareEnergy_finset_sum {ι : Type*} (s : Finset ι)
    (F : ι → ℂ →L[ℝ] ℂ) (G : ℂ →L[ℝ] ℂ) (z : ℍ) :
    poincareEnergy z (∑ i ∈ s, F i) G = ∑ i ∈ s, poincareEnergy z (F i) G := by
  simp only [poincareEnergy, _root_.sum_apply, Finset.sum_mul,
    ← Finset.sum_add_distrib, Finset.mul_sum]
theorem gamma0PoincareEnergy_density_eq_series {q : ℕ} {lo : ℝ} (hlo : 0 < lo)
    {ψ Φ : ℍ → ℂ} (hψ : ∀ z, ψ z ≠ 0 → lo ≤ z.im)
    (hDiffψ : ∀ z : ℍ, DifferentiableAt ℝ (ψ ∘ UpperHalfPlane.ofComplex) (z : ℂ))
    (hDiffΦ : ∀ z : ℍ, DifferentiableAt ℝ (Φ ∘ UpperHalfPlane.ofComplex) (z : ℂ))
    (hInvΦ : ∀ h : effectiveGamma0 q, ∀ z, Φ (h • z) = Φ z) (z : ℍ) :
    poincareEnergyDensity (gamma0PoincareSeries q ψ) Φ z =
      gamma0PoincareSeries q (poincareEnergyDensity ψ Φ) z := by
  let r := poincareCosetRep (translationSubgroup q)
  let f (i : Gamma0CuspIndex q) (w : ℂ) := ψ (r i • UpperHalfPlane.ofComplex w)
  obtain ⟨s,hs⟩ := gamma0Poincare_eventually_zero_outside q hlo ψ hψ z
  have hC : ContinuousAt (fun w : ℂ => UpperHalfPlane.ofComplex w) (z : ℂ) :=
    UpperHalfPlane.ofComplex.continuousAt (by exact ⟨z,Set.mem_univ z,rfl⟩)
  have hLoc : ∀ᶠ w : ℂ in 𝓝 (z : ℂ), ∀ i ∉ s, f i w = 0 := by
    have ht := hC.tendsto
    rw [UpperHalfPlane.ofComplex_apply] at ht
    exact ht.eventually hs
  have hD (i : Gamma0CuspIndex q) : DifferentiableAt ℝ (f i) (z : ℂ) :=
    differentiableAt_effectiveGamma0_pullback (r i) ψ z (hDiffψ (r i • z))
  have hfderiv : poincareDifferential (gamma0PoincareSeries q ψ) z =
      ∑ i ∈ s, fderiv ℝ (f i) (z : ℂ) := by
    have hsum := HasFDerivAt.fun_sum (u := s) (fun i _ => (hD i).hasFDerivAt)
    unfold poincareDifferential
    refine (hsum.congr_of_eventuallyEq (hLoc.mono fun w hw => ?_)).fderiv
    exact tsum_eq_sum hw
  have hterm (i : Gamma0CuspIndex q) :
      poincareEnergy z (fderiv ℝ (f i) (z : ℂ)) (poincareDifferential Φ z) =
        poincareEnergyDensity ψ Φ (r i • z) :=
    poincareEnergyDensity_pullback_invariant (r i) z
      (hDiffψ (r i • z)) (hDiffΦ (r i • z)) hInvΦ
  have hzero (i : Gamma0CuspIndex q) (hi : i ∉ s) :
      poincareEnergyDensity ψ Φ (r i • z) = 0 := by
    have hconst := hasFDerivAt_const (𝕜 := ℝ) (0:ℂ) (z : ℂ)
    have hdi := (hconst.congr_of_eventuallyEq (hLoc.mono fun w hw => hw i hi)).fderiv
    rw [← hterm i, hdi]
    simp [poincareEnergy]
  unfold poincareEnergyDensity
  change poincareEnergy z (poincareDifferential (gamma0PoincareSeries q ψ) z)
    (poincareDifferential Φ z) = _
  rw [hfderiv, poincareEnergy_finset_sum]
  change _ = ∑' i, poincareEnergyDensity ψ Φ (r i • z)
  rw [tsum_eq_sum hzero]
  exact Finset.sum_congr rfl fun i _ => hterm i
theorem gamma0Poincare_one_sided_energy {q : ℕ} {lo : ℝ} (hlo : 0 < lo)
    {ψ Φ : ℍ → ℂ} (hψ : ∀ z, ψ z ≠ 0 → lo ≤ z.im)
    (hDiffψ : ∀ z : ℍ, DifferentiableAt ℝ (ψ ∘ UpperHalfPlane.ofComplex) (z : ℂ))
    (hDiffΦ : ∀ z : ℍ, DifferentiableAt ℝ (Φ ∘ UpperHalfPlane.ofComplex) (z : ℂ))
    (hInvψ : ∀ h : translationSubgroup q, ∀ z, ψ (h • z) = ψ z)
    (hInvΦ : ∀ h : effectiveGamma0 q, ∀ z, Φ (h • z) = Φ z)
    (hMeas : Measurable (poincareEnergyDensity ψ Φ))
    (hInt : IntegrableOn (poincareEnergyDensity ψ Φ) translationStrip volume) :
    (∫ z in gamma0PoincareDomain q, poincareEnergyDensity (gamma0PoincareSeries q ψ) Φ z) =
      ∫ z in translationStrip, poincareEnergyDensity ψ Φ z := by
  simp_rw [gamma0PoincareEnergy_density_eq_series hlo hψ hDiffψ hDiffΦ hInvΦ]
  have hInv (h : translationSubgroup q) (z : ℍ) :
      poincareEnergyDensity ψ Φ (h • z) = poincareEnergyDensity ψ Φ z := by
    change poincareEnergyDensity ψ Φ ((h : effectiveGamma0 q) • z) = poincareEnergyDensity ψ Φ z
    rw [← poincareEnergyDensity_pullback_invariant (h : effectiveGamma0 q) z
      (hDiffψ _) (hDiffΦ _) hInvΦ]
    rw [show (fun w : ℍ => ψ ((h : effectiveGamma0 q) • w)) = ψ from funext (hInvψ h)]
  simpa using gamma0Poincare_one_sided_inner q (poincareEnergyDensity ψ Φ) (fun _ => 1)
    hMeas measurable_const hInv (fun _ _ => rfl) (by simpa using hInt)
theorem gamma0PoincareEnergy_integrableOn {q : ℕ} {lo : ℝ} (hlo : 0 < lo)
    {ψ Φ : ℍ → ℂ} (hψ : ∀ z, ψ z ≠ 0 → lo ≤ z.im)
    (hDiffψ : ∀ z : ℍ, DifferentiableAt ℝ (ψ ∘ UpperHalfPlane.ofComplex) (z : ℂ))
    (hDiffΦ : ∀ z : ℍ, DifferentiableAt ℝ (Φ ∘ UpperHalfPlane.ofComplex) (z : ℂ))
    (hInvψ : ∀ h : translationSubgroup q, ∀ z, ψ (h • z) = ψ z)
    (hInvΦ : ∀ h : effectiveGamma0 q, ∀ z, Φ (h • z) = Φ z)
    (hMeas : Measurable (poincareEnergyDensity ψ Φ))
    (hMeasGlobal : Measurable (poincareEnergyDensity (gamma0PoincareSeries q ψ) Φ))
    (hInt : IntegrableOn (poincareEnergyDensity ψ Φ) translationStrip volume) :
    IntegrableOn (poincareEnergyDensity (gamma0PoincareSeries q ψ) Φ) (gamma0PoincareDomain q) volume := by
  let r := poincareCosetRep (translationSubgroup q)
  let E := poincareEnergyDensity ψ Φ
  have hInv (h : translationSubgroup q) (z : ℍ) : ‖E (h • z)‖ₑ = ‖E z‖ₑ := by
    change ‖poincareEnergyDensity ψ Φ ((h : effectiveGamma0 q) • z)‖ₑ =
      ‖poincareEnergyDensity ψ Φ z‖ₑ
    rw [← poincareEnergyDensity_pullback_invariant (h : effectiveGamma0 q) z
      (hDiffψ _) (hDiffΦ _) hInvΦ]
    rw [show (fun w : ℍ => ψ ((h : effectiveGamma0 q) • w)) = ψ from funext (hInvψ h)]
  have hm (i : Gamma0CuspIndex q) : AEMeasurable (fun z => ‖E (r i • z)‖ₑ)
      (volume.restrict (gamma0PoincareDomain q)) :=
    ((hMeas.comp (measurable_const_smul _)).enorm).aemeasurable
  refine ⟨hMeasGlobal.aestronglyMeasurable, ?_⟩
  change (∫⁻ z in gamma0PoincareDomain q, ‖poincareEnergyDensity (gamma0PoincareSeries q ψ) Φ z‖ₑ) < ⊤
  calc
    _ ≤ ∫⁻ z in gamma0PoincareDomain q, ∑' i, ‖E (r i • z)‖ₑ := by
      apply lintegral_mono
      intro z
      change ‖poincareEnergyDensity (gamma0PoincareSeries q ψ) Φ z‖ₑ ≤ ∑' i, ‖E (r i • z)‖ₑ
      rw [gamma0PoincareEnergy_density_eq_series hlo hψ hDiffψ hDiffΦ hInvΦ]
      exact enorm_tsum_le_tsum_enorm
    _ = ∑' i, ∫⁻ z in gamma0PoincareDomain q, ‖E (r i • z)‖ₑ := lintegral_tsum hm
    _ = ∫⁻ z in translationStrip, ‖E z‖ₑ :=
      (poincare_lintegral_unfold (translationSubgroup q) r (gamma0PoincareDomain_isFundamentalDomain q)
        (translationStrip_isFundamentalDomain q) (poincareCosetRep_bijective _) (fun z => ‖E z‖ₑ) hInv).symm
    _ < ⊤ := hInt.hasFiniteIntegral
end H1.ShortC2
end
/- H1CShortC2PoincareRadialWeak -/
section
open Filter Function Matrix ModularGroup MeasureTheory Set UpperHalfPlane
open scoped Topology ComplexConjugate MatrixGroups
namespace H1.ShortC2
private noncomputable def poincareRadialHalfPlane (n : ℤ) (φ : ℝ → ℂ) (z : ℍ) : ℂ :=
  poincareRadialMode n φ (z.re,z.im)
theorem radialHalfPlane_differentiableAt (n : ℤ) {φ dφ : ℝ → ℂ}
    (hφ : ∀ u, HasDerivAt φ (dφ u) u) (z : ℍ) :
    DifferentiableAt ℝ (poincareRadialHalfPlane n φ ∘ UpperHalfPlane.ofComplex) (z : ℂ) := by
  let F (w : ℂ) := poincareRadialMode n φ (w.re,w.im)
  have hα : DifferentiableAt ℝ (fun w : ℂ => (n.natAbs : ℝ)*w.im) (z : ℂ) :=
    (Complex.imCLM.differentiableAt (x := (z : ℂ))).const_mul _
  have hβ : DifferentiableAt ℝ (fun w : ℂ => poincarePhase n w.re) (z : ℂ) :=
    (hasDerivAt_poincarePhase n z.re).differentiableAt.comp (z : ℂ) Complex.reCLM.differentiableAt
  have hF : DifferentiableAt ℝ F (z : ℂ) := by
    have hα' : DifferentiableAt ℝ (fun w : ℂ => φ ((n.natAbs : ℝ)*w.im)) (z : ℂ) :=
      (hφ _).differentiableAt.comp (z : ℂ) hα
    simpa only [F, poincareRadialMode, div_eq_mul_inv, Pi.mul_apply] using
      (hα'.mul hβ).mul_const ((Real.sqrt (n.natAbs : ℝ) : ℂ)⁻¹)
  apply (hF.hasFDerivAt.congr_of_eventuallyEq ?_).differentiableAt
  filter_upwards [UpperHalfPlane.eventuallyEq_coe_comp_ofComplex z.im_pos] with w hw
  change poincareRadialMode n φ (((UpperHalfPlane.ofComplex w : ℍ) : ℂ).re,
    ((UpperHalfPlane.ofComplex w : ℍ) : ℂ).im) = F w
  rw [show ((UpperHalfPlane.ofComplex w : ℍ) : ℂ) = w from hw]
theorem poincare_horizontal_chart {F : ℍ → ℂ} (z : ℍ)
    (hF : DifferentiableAt ℝ (F ∘ UpperHalfPlane.ofComplex) (z : ℂ)) :
    HasDerivAt (fun t : ℝ => F (UpperHalfPlane.ofComplex ((t:ℂ)+(z.im:ℂ)*Complex.I)))
      (poincareDifferential F z 1) z.re := by
  let w (t : ℝ) : ℂ := (t:ℂ)+(z.im:ℂ)*Complex.I
  have hw : w z.re = (z : ℂ) := by apply Complex.ext <;> simp [w]
  have hd : HasDerivAt w (1:ℂ) z.re := by
    exact (hasDerivAt_poincare_ofReal z.re).add_const ((z.im:ℂ)*Complex.I)
  have hf : HasFDerivAt (F ∘ UpperHalfPlane.ofComplex) (poincareDifferential F z) (w z.re) := by
    rw [hw]
    exact hF.hasFDerivAt
  exact hf.comp_hasDerivAt z.re hd
theorem poincare_vertical_chart {F : ℍ → ℂ} (z : ℍ)
    (hF : DifferentiableAt ℝ (F ∘ UpperHalfPlane.ofComplex) (z : ℂ)) :
    HasDerivAt (fun t : ℝ => F (UpperHalfPlane.ofComplex ((z.re:ℂ)+(t:ℂ)*Complex.I)))
      (poincareDifferential F z Complex.I) z.im := by
  let w (t : ℝ) : ℂ := (z.re:ℂ)+(t:ℂ)*Complex.I
  have hw : w z.im = (z : ℂ) := by apply Complex.ext <;> simp [w]
  have hd : HasDerivAt w Complex.I z.im := by
    simpa only [one_mul] using ((hasDerivAt_poincare_ofReal z.im).mul_const Complex.I).const_add (z.re:ℂ)
  have hf : HasFDerivAt (F ∘ UpperHalfPlane.ofComplex) (poincareDifferential F z) (w z.im) := by
    rw [hw]
    exact hF.hasFDerivAt
  exact hf.comp_hasDerivAt z.im hd
theorem poincare_radialHalfPlane_differential (n : ℤ) {φ dφ : ℝ → ℂ}
    (hφ : ∀ u, HasDerivAt φ (dφ u) u) (z : ℍ) :
    poincareDifferential (poincareRadialHalfPlane n φ) z 1 =
        poincareAngular n * poincareRadialMode n φ (z.re,z.im) ∧
      poincareDifferential (poincareRadialHalfPlane n φ) z Complex.I =
        ((n.natAbs : ℝ):ℂ) * poincareRadialMode n dφ (z.re,z.im) := by
  have hDiff := radialHalfPlane_differentiableAt n hφ z
  constructor
  · have hcurve := (poincare_horizontal_chart z hDiff).congr_of_eventuallyEq (show
        (fun t : ℝ => poincareRadialMode n φ (t,z.im)) =ᶠ[𝓝 z.re]
          (fun t => poincareRadialHalfPlane n φ
            (UpperHalfPlane.ofComplex ((t:ℂ)+(z.im:ℂ)*Complex.I))) from by
          apply Eventually.of_forall
          intro t
          have ht : 0 < ((t:ℂ)+(z.im:ℂ)*Complex.I).im := by simpa using z.im_pos
          simp [poincareRadialHalfPlane, UpperHalfPlane.ofComplex_apply_of_im_pos ht])
    exact hcurve.deriv.symm.trans (hasDerivAt_poincareRadialMode_x n φ z.re z.im).deriv
  · have hcurve := (poincare_vertical_chart z hDiff).congr_of_eventuallyEq (show
        (fun t : ℝ => poincareRadialMode n φ (z.re,t)) =ᶠ[𝓝 z.im]
          (fun t => poincareRadialHalfPlane n φ
            (UpperHalfPlane.ofComplex ((z.re:ℂ)+(t:ℂ)*Complex.I))) from by
          filter_upwards [isOpen_Ioi.mem_nhds z.im_pos] with t ht
          have ht' : 0 < ((z.re:ℂ)+(t:ℂ)*Complex.I).im := by simpa using ht
          simp [poincareRadialHalfPlane, UpperHalfPlane.ofComplex_apply_of_im_pos ht'])
    exact hcurve.deriv.symm.trans (hasDerivAt_poincareRadialMode_y n z.re z.im (hφ _)).deriv
theorem radialHalfPlane_translation (q : ℕ) (n : ℤ) (φ : ℝ → ℂ)
    (h : translationSubgroup q) (z : ℍ) :
    poincareRadialHalfPlane n φ (h • z) = poincareRadialHalfPlane n φ z := by
  obtain ⟨k,rfl⟩ := (effectiveTranslation q).rangeRestrict_surjective h
  change poincareRadialHalfPlane n φ (T ^ k.toAdd • z) = _
  simp only [poincareRadialHalfPlane,poincareRadialMode,ModularGroup.re_T_zpow_smul,
    ModularGroup.im_T_zpow_smul,poincarePhase_add_integer]
theorem gamma0Poincare_radial_weak_identity (q : ℕ) (n : ℤ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {φ dφ ddφ : ℝ → ℂ} (hφ : Continuous φ) (hdφ : Continuous dφ) (hddφ : Continuous ddφ)
    (hDerφ : ∀ u, HasDerivAt φ (dφ u) u) (hDerdφ : ∀ u, HasDerivAt dφ (ddφ u) u)
    (hSupport : ∀ y ∉ Ioo a b, φ ((n.natAbs : ℝ)*y) = 0 ∧ dφ ((n.natAbs : ℝ)*y) = 0 ∧
        ddφ ((n.natAbs : ℝ)*y) = 0)
    {Φ : ℍ → ℂ} (hΦ : Measurable Φ)
    (hDiffΦ : ∀ z : ℍ, DifferentiableAt ℝ (Φ ∘ UpperHalfPlane.ofComplex) (z : ℂ))
    (hInvΦ : ∀ g : effectiveGamma0 q, ∀ z, Φ (g • z) = Φ z)
    {V Vx Vy : ℝ × ℝ → ℂ}
    (hV : ContinuousOn V (Icc (0:ℝ) 1 ×ˢ Icc a b))
    (hVx : ContinuousOn Vx (Icc (0:ℝ) 1 ×ˢ Icc a b))
    (hVy : ContinuousOn Vy (Icc (0:ℝ) 1 ×ˢ Icc a b))
    (hDx : ∀ y ∈ Icc a b, ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (fun t => V (t,y)) (Vx (x,y)) x)
    (hDy : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Ioo a b, HasDerivAt (fun t => V (x,t)) (Vy (x,y)) y)
    (hPeriod : ∀ y ∈ Icc a b, V (1,y) = V (0,y))
    (hValues : ∀ z : ℍ, V (z.re,z.im) = conj (Φ z) ∧
      Vx (z.re,z.im) = conj (poincareDifferential Φ z 1) ∧
      Vy (z.re,z.im) = conj (poincareDifferential Φ z Complex.I))
    (hMeasEnergy : Measurable (poincareEnergyDensity (poincareRadialHalfPlane n φ) Φ))
    (hIntEnergy : IntegrableOn (poincareEnergyDensity (poincareRadialHalfPlane n φ) Φ) translationStrip volume)
    (hIntOp : IntegrableOn (fun z => poincareRadialHalfPlane n (poincareRadialOperator φ ddφ) z * conj (Φ z))
      translationStrip volume) :
    (∫ z in gamma0PoincareDomain q, poincareEnergyDensity
      (gamma0PoincareSeries q (poincareRadialHalfPlane n φ)) Φ z) =
      ∫ z in gamma0PoincareDomain q,
        gamma0PoincareSeries q (poincareRadialHalfPlane n (poincareRadialOperator φ ddφ)) z * conj (Φ z) := by
  have hlo (z : ℍ) (hz : poincareRadialHalfPlane n φ z ≠ 0) : a ≤ z.im := by
    by_contra h
    have he := (hSupport z.im (fun hy => h hy.1.le)).1
    exact hz (by simp only [poincareRadialHalfPlane,poincareRadialMode,he,zero_mul,zero_div])
  have hMOp : Measurable (poincareRadialHalfPlane n (poincareRadialOperator φ ddφ)) := by
    have hC : Continuous (poincareRadialOperator φ ddφ) := by
      unfold poincareRadialOperator
      fun_prop
    exact ((continuous_poincareRadialMode n hC).comp (continuous_re.prodMk continuous_im)).measurable
  rw [gamma0Poincare_one_sided_energy ha hlo (radialHalfPlane_differentiableAt n hDerφ)
      hDiffΦ (radialHalfPlane_translation q n φ) hInvΦ hMeasEnergy hIntEnergy,
    gamma0Poincare_one_sided_inner q _ Φ hMOp hΦ
      (radialHalfPlane_translation q n _) hInvΦ hIntOp]
  have hEx (z : ℍ) := (poincare_radialHalfPlane_differential n hDerφ z).1
  have hEy (z : ℍ) := (poincare_radialHalfPlane_differential n hDerφ z).2
  simp_rw [poincareEnergyDensity,poincareEnergy,hEx,hEy]
  simpa only [poincareRadialHalfPlane,
    fun z => (hValues z).1, fun z => (hValues z).2.1, fun z => (hValues z).2.2] using
    poincareGreen_radialMode_strip n ha hab hφ hdφ hddφ hDerφ hDerdφ hSupport hV hVx hVy hDx hDy hPeriod
end H1.ShortC2
end
/- H1CShortC2PoincareSmooth -/
section
open Filter Function Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open scoped Topology MatrixGroups
namespace H1.ShortC2
theorem gamma0PoincareSeries_contDiffAt (q : ℕ) {lo : ℝ} (hlo : 0 < lo)
    {ψ : ℍ → ℂ} (hψ : ∀ z, ψ z ≠ 0 → lo ≤ z.im)
    (hSmooth : ∀ z : ℍ, ContDiffAt ℝ 1 (ψ ∘ UpperHalfPlane.ofComplex) (z : ℂ)) (z : ℍ) :
    ContDiffAt ℝ 1 ((gamma0PoincareSeries q ψ) ∘ UpperHalfPlane.ofComplex) (z : ℂ) := by
  let r := poincareCosetRep (translationSubgroup q)
  let f (i : Gamma0CuspIndex q) (w : ℂ) := ψ (r i • UpperHalfPlane.ofComplex w)
  obtain ⟨s,hs⟩ := gamma0PoincareSeries_eventually_eq_finset_sum q hlo ψ hψ z
  have hC : ContinuousAt (fun w : ℂ => UpperHalfPlane.ofComplex w) (z : ℂ) :=
    UpperHalfPlane.ofComplex.continuousAt (by exact ⟨z,Set.mem_univ z,rfl⟩)
  have ht := hC.tendsto
  rw [UpperHalfPlane.ofComplex_apply] at ht
  have hS (i : Gamma0CuspIndex q) : ContDiffAt ℝ 1 (f i) (z : ℂ) := by
    obtain ⟨M,_,_,hAct⟩ := effectiveGamma0_positiveLift (r i)
    let g : GL (Fin 2) ℝ := (M : GL (Fin 2) ℝ)
    have hd : g.det = 1 := SpecialLinearGroup.det_mapGL M
    have hg : 0 < g.det.val := by rw [hd]; norm_num
    have hG (w : ℍ) : g • w = r i • w := by
      change M • w = r i • w
      rw [← effectiveModular_smul, hAct] <;> rfl
    let W (w : ℂ) : ℂ := ((g • UpperHalfPlane.ofComplex w : ℍ) : ℂ)
    have hW : ContDiffAt ℂ 1 W (z : ℂ) :=
      (UpperHalfPlane.analyticAt_smul hg z).contDiffAt
    have hW' : ContDiffAt ℝ 1 W (z : ℂ) := hW.restrict_scalars ℝ
    have hψ' : ContDiffAt ℝ 1 (ψ ∘ UpperHalfPlane.ofComplex) (W (z : ℂ)) := by
      simpa only [W, UpperHalfPlane.ofComplex_apply, hG] using hSmooth (r i • z)
    simpa only [f, W, Function.comp_def, UpperHalfPlane.ofComplex_apply, hG] using
      hψ'.comp (z : ℂ) hW'
  apply (ContDiffAt.sum (s := s) (fun i _ => hS i)).congr_of_eventuallyEq
  exact ht.eventually hs
end H1.ShortC2
end
/- H1S1PoincareWeak -/
section
open Filter Function Matrix MeasureTheory ModularGroup Set UpperHalfPlane
open scoped ComplexConjugate MatrixGroups Topology
namespace H1.ShortC2
private noncomputable def rectPoint (p : ℝ × ℝ) : ℍ :=
  UpperHalfPlane.ofComplex ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)
theorem rectPoint_coords (p : ℝ × ℝ) (hp : 0 < p.2) :
    (rectPoint p).re = p.1 ∧ (rectPoint p).im = p.2 := by
  have h : 0 < ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I).im := by simpa using hp
  simp [rectPoint, UpperHalfPlane.ofComplex_apply_of_im_pos h]
theorem rectPoint_re_im (z : ℍ) : rectPoint (z.re, z.im) = z := by
  obtain ⟨hr, hi⟩ := rectPoint_coords (z.re,z.im) z.im_pos
  apply UpperHalfPlane.coe_injective
  exact Complex.ext hr hi
theorem continuousOn_rectPoint {a b : ℝ} (ha : 0 < a) :
    ContinuousOn rectPoint (Icc (0:ℝ) 1 ×ˢ Icc a b) := by
  apply UpperHalfPlane.ofComplex.continuousOn.comp
  · exact (Complex.continuous_ofReal.comp continuous_fst |>.add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).continuousOn
  · intro p hp
    have hp' : 0 < ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I).im := by
      simpa using ha.trans_le hp.2.1
    exact ⟨⟨_,hp'⟩, mem_univ _, rfl⟩
theorem integrableOn_translationStrip_of_compact_height {E : Type*} [NormedAddCommGroup E] {F : ℍ → E}
    (hF : Continuous F) {a b : ℝ} (ha : 0 < a)
    (hZero : ∀ z : ℍ, z.im ∉ Icc a b → F z = 0) :
    IntegrableOn F translationStrip volume := by
  let rect := Icc (0:ℝ) 1 ×ˢ Icc a b
  have hcompact : IsCompact (rectPoint '' rect) :=
    (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (continuousOn_rectPoint ha)
  have hfirst : IntegrableOn F (translationStrip ∩ {z : ℍ | z.im ∈ Icc a b}) volume := by
    refine (hF.continuousOn.integrableOn_compact hcompact).mono_set ?_
    intro z hz
    exact ⟨(z.re,z.im), ⟨⟨hz.1.1,hz.1.2.le⟩,hz.2⟩, rectPoint_re_im z⟩
  have hrest : IntegrableOn F (translationStrip \ {z : ℍ | z.im ∈ Icc a b}) volume := by
    refine (show IntegrableOn (0 : ℍ → E) _ volume from integrable_zero _ _ _).congr_fun ?_
      (measurable_translationStrip.diff (continuous_im.measurable measurableSet_Icc))
    intro z hz
    exact (hZero z hz.2).symm
  exact (hfirst.union hrest).mono_set fun z hz =>
    if h : z.im ∈ Icc a b then Or.inl ⟨hz,h⟩ else Or.inr ⟨hz,h⟩
theorem continuous_of_upperHalfPlane_chart {F : ℍ → ℂ}
    (hF : ∀ z : ℍ, ContDiffAt ℝ 1 (F ∘ UpperHalfPlane.ofComplex) (z : ℂ)) :
    Continuous F := by
  have heq : (fun z : ℍ => (F ∘ UpperHalfPlane.ofComplex) (z : ℂ)) = F := by
    funext z
    simp
  rw [← heq]
  exact continuous_iff_continuousAt.mpr fun z =>
    (hF z).continuousAt.comp UpperHalfPlane.continuous_coe.continuousAt
theorem continuous_poincareDifferential_of_chart {F : ℍ → ℂ}
    (hF : ∀ z : ℍ, ContDiffAt ℝ 1 (F ∘ UpperHalfPlane.ofComplex) (z : ℂ)) :
    Continuous (poincareDifferential F) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  exact ((hF z).continuousAt_fderiv (by norm_num)).comp UpperHalfPlane.continuous_coe.continuousAt
theorem gamma0Poincare_radial_weak_of_smooth (q : ℕ) (n : ℤ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) {φ dφ ddφ : ℝ → ℂ}
    (hφ : Continuous φ) (hdφ : Continuous dφ) (hddφ : Continuous ddφ)
    (hDerφ : ∀ u, HasDerivAt φ (dφ u) u) (hDerdφ : ∀ u, HasDerivAt dφ (ddφ u) u)
    (hSupport : ∀ y ∉ Ioo a b, φ ((n.natAbs : ℝ)*y) = 0 ∧ dφ ((n.natAbs : ℝ)*y) = 0 ∧
        ddφ ((n.natAbs : ℝ)*y) = 0)
    {Φ : ℍ → ℂ}
    (hΦ : ∀ z : ℍ, ContDiffAt ℝ 1 (Φ ∘ UpperHalfPlane.ofComplex) (z : ℂ))
    (hInv : ∀ g : effectiveGamma0 q, ∀ z, Φ (g • z) = Φ z) :
    (∫ z in gamma0PoincareDomain q, poincareEnergyDensity
      (gamma0PoincareSeries q (poincareRadialHalfPlane n φ)) Φ z) =
      ∫ z in gamma0PoincareDomain q,
        gamma0PoincareSeries q (poincareRadialHalfPlane n (poincareRadialOperator φ ddφ)) z * conj (Φ z) := by
  let V (p : ℝ × ℝ) := conj (Φ (rectPoint p))
  let Vx (p : ℝ × ℝ) := conj (poincareDifferential Φ (rectPoint p) 1)
  let Vy (p : ℝ × ℝ) := conj (poincareDifferential Φ (rectPoint p) Complex.I)
  have hΦc := continuous_of_upperHalfPlane_chart hΦ
  have hΦd := continuous_poincareDifferential_of_chart hΦ
  have hDiff (z : ℍ) : DifferentiableAt ℝ (Φ ∘ UpperHalfPlane.ofComplex) (z : ℂ) :=
    (hΦ z).differentiableAt (by norm_num)
  have hC (v : ℂ) : Continuous (fun z : ℍ => poincareDifferential Φ z v) :=
    hΦd.clm_apply continuous_const
  have hDx (p : ℍ) := (poincare_radialHalfPlane_differential n hDerφ p).1
  have hDy (p : ℍ) := (poincare_radialHalfPlane_differential n hDerφ p).2
  have hEnergyCont : Continuous (poincareEnergyDensity (poincareRadialHalfPlane n φ) Φ) := by
    change Continuous (fun z => poincareEnergy z
      (poincareDifferential (poincareRadialHalfPlane n φ) z) (poincareDifferential Φ z))
    simp only [poincareEnergy, hDx, hDy]
    have h1 := (continuous_poincareRadialMode n hφ).comp (continuous_re.prodMk continuous_im)
    have h2 := (continuous_poincareRadialMode n hdφ).comp (continuous_re.prodMk continuous_im)
    exact (Complex.continuous_ofReal.comp (continuous_im.pow 2)).mul
      (((h1.const_mul _).mul (Complex.continuous_conj.comp (hC 1))).add
        ((h2.const_mul _).mul (Complex.continuous_conj.comp (hC Complex.I))))
  have hOpCont : Continuous (poincareRadialOperator φ ddφ) := by
    unfold poincareRadialOperator
    fun_prop
  have hIntEnergy : IntegrableOn (poincareEnergyDensity (poincareRadialHalfPlane n φ) Φ)
      translationStrip volume := by
    apply integrableOn_translationStrip_of_compact_height hEnergyCont ha
    intro z hz
    obtain ⟨h1,h2,_⟩ := hSupport z.im (fun h => hz ⟨h.1.le,h.2.le⟩)
    simp only [poincareEnergyDensity, poincareEnergy, hDx, hDy, poincareRadialMode, h1, h2,
      zero_mul, zero_div, mul_zero, add_zero]
  have hIntOp : IntegrableOn
      (fun z => poincareRadialHalfPlane n (poincareRadialOperator φ ddφ) z * conj (Φ z))
      translationStrip volume := by
    have hop := (continuous_poincareRadialMode n hOpCont).comp (continuous_re.prodMk continuous_im)
    apply integrableOn_translationStrip_of_compact_height
      (hop.mul (Complex.continuous_conj.comp hΦc)) ha
    intro z hz
    obtain ⟨h1,_,h2⟩ := hSupport z.im (fun h => hz ⟨h.1.le,h.2.le⟩)
    change poincareRadialHalfPlane n (poincareRadialOperator φ ddφ) z * conj (Φ z) = 0
    simp only [poincareRadialHalfPlane, poincareRadialMode, poincareRadialOperator, h1, h2,
      mul_zero, add_zero, zero_mul, zero_div]
  refine gamma0Poincare_radial_weak_identity q n ha hab hφ hdφ hddφ hDerφ hDerdφ hSupport
    hΦc.measurable hDiff hInv (V := V) (Vx := Vx) (Vy := Vy) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    hEnergyCont.measurable hIntEnergy hIntOp
  · exact (Complex.continuous_conj.comp hΦc).continuousOn.comp (continuousOn_rectPoint ha)
      (mapsTo_univ _ _)
  · exact (Complex.continuous_conj.comp (hC 1)).continuousOn.comp (continuousOn_rectPoint ha)
      (mapsTo_univ _ _)
  · exact (Complex.continuous_conj.comp (hC Complex.I)).continuousOn.comp (continuousOn_rectPoint ha)
      (mapsTo_univ _ _)
  · intro y hy x _
    let z := rectPoint (x,y)
    obtain ⟨hx',hy'⟩ := rectPoint_coords (x,y) (ha.trans_le hy.1)
    change z.re = x at hx'
    change z.im = y at hy'
    change HasDerivAt (fun t : ℝ => conj (Φ (UpperHalfPlane.ofComplex ((t:ℂ)+(y:ℂ)*Complex.I))))
      (conj (poincareDifferential Φ z 1)) x
    simpa only [hx', hy', starRingEnd_apply] using
      (poincare_horizontal_chart z (hDiff z)).star
  · intro x _ y hy
    let z := rectPoint (x,y)
    obtain ⟨hx',hy'⟩ := rectPoint_coords (x,y) (ha.trans hy.1)
    change z.re = x at hx'
    change z.im = y at hy'
    change HasDerivAt (fun t : ℝ => conj (Φ (UpperHalfPlane.ofComplex ((x:ℂ)+(t:ℂ)*Complex.I))))
      (conj (poincareDifferential Φ z Complex.I)) y
    simpa only [hx', hy', starRingEnd_apply] using
      (poincare_vertical_chart z (hDiff z)).star
  · intro y hy
    let z := rectPoint (0,y)
    let g := effectiveTranslation q (Multiplicative.ofAdd 1)
    have hact : g • z = T^(1:ℤ) • z := rfl
    have hEq : g • z = rectPoint (1,y) := by
      rw [hact]
      apply UpperHalfPlane.coe_injective
      apply Complex.ext
      · change (T^(1:ℤ) • z).re = (rectPoint (1,y)).re
        rw [ModularGroup.re_T_zpow_smul, (rectPoint_coords (0,y) (ha.trans_le hy.1)).1,
          (rectPoint_coords (1,y) (ha.trans_le hy.1)).1]
        norm_num
      · change (T^(1:ℤ) • z).im = (rectPoint (1,y)).im
        rw [ModularGroup.im_T_zpow_smul, (rectPoint_coords (0,y) (ha.trans_le hy.1)).2,
          (rectPoint_coords (1,y) (ha.trans_le hy.1)).2]
    exact congrArg (fun s => conj (Φ s)) hEq.symm |>.trans (congrArg (starRingEnd ℂ) (hInv g z))
  · intro z
    simp only [V, Vx, Vy, rectPoint_re_im, and_self]
end H1.ShortC2
end
/- H1CSpectralResolvent -/
section
open scoped InnerProductSpace
namespace H1Spectrum
variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
private noncomputable def energyResolvent (J : V →L[ℂ] H) : H →L[ℂ] H :=
  J ∘L J.adjoint
theorem energyResolvent_injective (J : V →L[ℂ] H) (hJ : DenseRange J) :
    Function.Injective (energyResolvent J) := by
  change Function.Injective ((J : V → H) ∘ (J.adjoint : H → V))
  apply (J.self_comp_adjoint_injective_iff).2
  intro x y hxy
  apply (ext_iff_inner_right ℂ).2
  intro v
  have hclosed : IsClosed { v : H | ⟪x, v⟫_ℂ = ⟪y, v⟫_ℂ } :=
    isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
  apply closure_minimal _ hclosed (hJ v)
  rintro _ ⟨w, rfl⟩
  change ⟪x, J w⟫_ℂ = ⟪y, J w⟫_ℂ
  rw [← J.adjoint_inner_left, ← J.adjoint_inner_left, hxy]
theorem energyResolvent_positive_contraction (J : V →L[ℂ] H) (hJ : ‖J‖ ≤ 1) :
    (energyResolvent J).IsPositive ∧ ‖energyResolvent J‖ ≤ 1 := by
  refine ⟨?_, ?_⟩
  · simpa only [energyResolvent, ContinuousLinearMap.adjoint_adjoint] using
      J.adjoint.isPositive_adjoint_comp_self
  · have hnorm :
        ‖energyResolvent J‖ = ‖J.adjoint‖ * ‖J.adjoint‖ := by
      simpa only [energyResolvent, ContinuousLinearMap.adjoint_adjoint] using
        J.adjoint.norm_adjoint_comp_self
    rw [hnorm, LinearIsometryEquiv.norm_map]
    simpa using mul_le_mul hJ hJ (norm_nonneg J) (zero_le_one' ℝ)
theorem energyResolvent_apply_of_weak (J : V →L[ℂ] H)
    {core : Set V} (hcore : Dense core) {f : V} {g : H}
    (hweak : ∀ v ∈ core, ⟪f, v⟫_ℂ = ⟪g, J v⟫_ℂ) :
    energyResolvent J g = J f := by
  have heq : J.adjoint g = f := by
    apply (ext_iff_inner_right ℂ).2
    intro v
    rw [J.adjoint_inner_left]
    have hclosed : IsClosed { w : V | ⟪g, J w⟫_ℂ = ⟪f, w⟫_ℂ } :=
      isClosed_eq (continuous_const.inner J.continuous) (continuous_const.inner continuous_id)
    exact closure_minimal (fun w hw => (hweak w hw).symm) hclosed (hcore v)
  change J (J.adjoint g) = J f
  rw [heq]
end H1Spectrum
end
/- H1CSpectralEnergyGraph -/
section
open scoped InnerProductSpace
open Set Topology
namespace H1Spectrum
variable {E H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
private noncomputable def energyGraphProjection (P : E →L[ℂ] H) (D : Submodule ℂ E) :
    D.topologicalClosure →L[ℂ] (D.map P.toLinearMap).topologicalClosure :=
  (P.comp D.topologicalClosure.subtypeL).codRestrict
    (D.map P.toLinearMap).topologicalClosure fun x =>
      Submodule.topologicalClosure_map P D ⟨x, x.property, rfl⟩
theorem energyGraphProjection_denseRange (P : E →L[ℂ] H) (D : Submodule ℂ E) :
    DenseRange (energyGraphProjection P D) := by
  intro y
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  change (y : H) ∈ closure (Subtype.val '' range (energyGraphProjection P D))
  have hsubset : (↑(D.map P.toLinearMap) : Set H) ⊆
      Subtype.val '' range (energyGraphProjection P D) := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hx
    let u' : D.topologicalClosure := ⟨u, D.le_topologicalClosure hu⟩
    exact ⟨energyGraphProjection P D u', ⟨u', rfl⟩, rfl⟩
  exact (closure_mono hsubset) y.property
theorem norm_energyGraphProjection_le (P : E →L[ℂ] H) (D : Submodule ℂ E) :
    ‖energyGraphProjection P D‖ ≤ ‖P‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  exact P.le_opNorm (x : E)
theorem completeSubmoduleClosure {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (D : Submodule ℂ X) :
    CompleteSpace D.topologicalClosure :=
  completeSpace_coe_iff_isComplete.mpr D.isClosed_topologicalClosure.isComplete
variable [CompleteSpace E] [CompleteSpace H]
private noncomputable def energyGraphResolvent (P : E →L[ℂ] H) (D : Submodule ℂ E) :
    (D.map P.toLinearMap).topologicalClosure →L[ℂ] (D.map P.toLinearMap).topologicalClosure := by
  letI := completeSubmoduleClosure D
  letI := completeSubmoduleClosure (D.map P.toLinearMap)
  exact energyResolvent (energyGraphProjection P D)
theorem energyGraphResolvent_properties (P : E →L[ℂ] H) (D : Submodule ℂ E)
    (hP : ‖P‖ ≤ 1) :
    Function.Injective (energyGraphResolvent P D) ∧
    (energyGraphResolvent P D).IsPositive ∧ ‖energyGraphResolvent P D‖ ≤ 1 := by
  letI := completeSubmoduleClosure D
  letI := completeSubmoduleClosure (D.map P.toLinearMap)
  exact ⟨energyResolvent_injective _ (energyGraphProjection_denseRange P D),
    energyResolvent_positive_contraction _ ((norm_energyGraphProjection_le P D).trans hP)⟩
theorem energyGraphResolvent_apply_of_weak (P : E →L[ℂ] H) (D : Submodule ℂ E)
    (u : D.topologicalClosure) (f : (D.map P.toLinearMap).topologicalClosure)
    (hweak : ∀ x : D, ⟪(u : E), (x : E)⟫_ℂ = ⟪(f : H), P x⟫_ℂ) :
    energyGraphResolvent P D f = energyGraphProjection P D u := by
  letI := completeSubmoduleClosure D
  letI := completeSubmoduleClosure (D.map P.toLinearMap)
  have hclosed : IsClosed { x : E | ⟪(u : E), x⟫_ℂ = ⟪(f : H), P x⟫_ℂ } :=
    isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner P.continuous)
  have hsub : (D : Set E) ⊆ { x : E | ⟪(u : E), x⟫_ℂ = ⟪(f : H), P x⟫_ℂ } :=
    fun x hx => hweak ⟨x, hx⟩
  apply energyResolvent_apply_of_weak (core := univ) _ dense_univ
  intro x _
  exact closure_minimal hsub hclosed x.property
end H1Spectrum
end
/- H1S1PoincareEnergySpace -/
section
open Function MeasureTheory Set UpperHalfPlane
open scoped ComplexConjugate InnerProductSpace
namespace H1.ShortC2
noncomputable section
private abbrev PoincareL2 (q : ℕ) := Lp ℂ 2 (volume.restrict (gamma0PoincareDomain q))
private abbrev PoincareGraph (q : ℕ) :=
  WithLp 2 (PoincareL2 q × WithLp 2 (PoincareL2 q × PoincareL2 q))
private def scaledDerivative (Φ : ℍ → ℂ) (v : ℂ) (z : ℍ) : ℂ :=
  (z.im : ℂ) * poincareDifferential Φ z v
private abbrev PoincareEnergyTest (q : ℕ) :=
  { f : ℍ → ℂ // (∀ z : ℍ, ContDiffAt ℝ 1 (f ∘ UpperHalfPlane.ofComplex) (z : ℂ)) ∧
    (∀ (g : effectiveGamma0 q) z, f (g • z) = f z) ∧
    MemLp f 2 (volume.restrict (gamma0PoincareDomain q)) ∧
    MemLp (scaledDerivative f 1) 2 (volume.restrict (gamma0PoincareDomain q)) ∧
    MemLp (scaledDerivative f Complex.I) 2 (volume.restrict (gamma0PoincareDomain q)) }
private abbrev PoincareEnergyTest.toFun {q : ℕ} (f : PoincareEnergyTest q) : ℍ → ℂ := f.val
private theorem PoincareEnergyTest.smooth {q : ℕ} (f : PoincareEnergyTest q) :
    ∀ z : ℍ, ContDiffAt ℝ 1 (f.toFun ∘ UpperHalfPlane.ofComplex) (z : ℂ) := f.property.1
private theorem PoincareEnergyTest.invariant {q : ℕ} (f : PoincareEnergyTest q) :
    ∀ (g : effectiveGamma0 q) z, f.toFun (g • z) = f.toFun z := f.property.2.1
private theorem PoincareEnergyTest.value_mem {q : ℕ} (f : PoincareEnergyTest q) :
    MemLp f.toFun 2 (volume.restrict (gamma0PoincareDomain q)) := f.property.2.2.1
private theorem PoincareEnergyTest.x_mem {q : ℕ} (f : PoincareEnergyTest q) :
    MemLp (scaledDerivative f.toFun 1) 2 (volume.restrict (gamma0PoincareDomain q)) := f.property.2.2.2.1
private theorem PoincareEnergyTest.y_mem {q : ℕ} (f : PoincareEnergyTest q) :
    MemLp (scaledDerivative f.toFun Complex.I) 2 (volume.restrict (gamma0PoincareDomain q)) := f.property.2.2.2.2
private def PoincareEnergyTest.vector {q : ℕ} (f : PoincareEnergyTest q) : PoincareGraph q :=
  WithLp.toLp 2 (f.value_mem.toLp f.toFun,
    WithLp.toLp 2 (f.x_mem.toLp (scaledDerivative f.toFun 1),
      f.y_mem.toLp (scaledDerivative f.toFun Complex.I)))
private def poincareValueProjection (q : ℕ) : PoincareGraph q →L[ℂ] PoincareL2 q :=
  WithLp.fstL 2 ℂ _ _
private def poincareGraphCore (q : ℕ) : Submodule ℂ (PoincareGraph q) :=
  Submodule.span ℂ (range (PoincareEnergyTest.vector (q := q)))
private abbrev PoincareSpectralSpace (q : ℕ) :=
  ((poincareGraphCore q).map (poincareValueProjection q).toLinearMap).topologicalClosure
private def poincareResolvent (q : ℕ) : PoincareSpectralSpace q →L[ℂ] PoincareSpectralSpace q :=
  H1Spectrum.energyGraphResolvent (poincareValueProjection q) (poincareGraphCore q)
theorem poincareResolvent_properties (q : ℕ) :
    Injective (poincareResolvent q) ∧ (poincareResolvent q).IsPositive ∧ ‖poincareResolvent q‖ ≤ 1 :=
  H1Spectrum.energyGraphResolvent_properties _ _
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
      change ‖WithLp.fst u‖ ≤ 1 * ‖u‖
      simpa only [one_mul] using WithLp.norm_fst_le (PoincareL2 q) u)
private def PoincareEnergyTest.coreVector {q : ℕ} (f : PoincareEnergyTest q) :
    (poincareGraphCore q).topologicalClosure :=
  ⟨f.vector, (poincareGraphCore q).le_topologicalClosure (Submodule.subset_span (mem_range_self f))⟩
private def PoincareEnergyTest.spectralVector {q : ℕ} (f : PoincareEnergyTest q) : PoincareSpectralSpace q :=
  H1Spectrum.energyGraphProjection _ _ f.coreVector
theorem lpInner_toLp {μ : Measure ℍ} {f g : ℍ → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫_ℂ = ∫ z, g z * conj (f z) ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with z hz hw
  rw [hz, hw]
  rfl
theorem integrable_lpPair {μ : Measure ℍ} {f g : ℍ → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun z => g z * conj (f z)) μ := by
  refine (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with z hz hw
  rw [hz, hw]
  rfl
theorem poincareEnergyTest_inner {q : ℕ} (u v : PoincareEnergyTest q) :
    ⟪v.vector, u.vector⟫_ℂ =
      (∫ z in gamma0PoincareDomain q, u.toFun z * conj (v.toFun z)) +
        (∫ z in gamma0PoincareDomain q, poincareEnergyDensity u.toFun v.toFun z) := by
  rw [PoincareEnergyTest.vector, PoincareEnergyTest.vector,
    WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change ⟪v.value_mem.toLp v.toFun, u.value_mem.toLp u.toFun⟫_ℂ +
    (⟪v.x_mem.toLp _, u.x_mem.toLp _⟫_ℂ + ⟪v.y_mem.toLp _, u.y_mem.toLp _⟫_ℂ) = _
  rw [lpInner_toLp, lpInner_toLp, lpInner_toLp,
    ← integral_add (integrable_lpPair v.x_mem u.x_mem) (integrable_lpPair v.y_mem u.y_mem)]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    simp only [poincareEnergyDensity, poincareEnergy, scaledDerivative, map_mul, Complex.conj_ofReal,
      Complex.ofReal_pow]
    ring
theorem poincareResolvent_apply_of_integral {q : ℕ} (u f : PoincareEnergyTest q)
    (h : ∀ v : PoincareEnergyTest q,
      (∫ z in gamma0PoincareDomain q, u.toFun z * conj (v.toFun z)) +
        (∫ z in gamma0PoincareDomain q, poincareEnergyDensity u.toFun v.toFun z) =
      ∫ z in gamma0PoincareDomain q, f.toFun z * conj (v.toFun z)) :
    poincareResolvent q f.spectralVector = u.spectralVector := by
  have htest (v : PoincareEnergyTest q) :
      ⟪u.vector, v.vector⟫_ℂ = ⟪f.value_mem.toLp f.toFun, poincareValueProjection q v.vector⟫_ℂ := by
    have h' : ⟪v.vector, u.vector⟫_ℂ =
        ⟪poincareValueProjection q v.vector, f.value_mem.toLp f.toFun⟫_ℂ := by
      rw [poincareEnergyTest_inner, h v]
      exact (lpInner_toLp v.value_mem f.value_mem).symm
    simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) h'
  apply H1Spectrum.energyGraphResolvent_apply_of_weak
  intro v
  obtain ⟨v, hv⟩ := v
  change ⟪u.vector, (v : PoincareGraph q)⟫_ℂ =
    ⟪f.value_mem.toLp f.toFun, poincareValueProjection q (v : PoincareGraph q)⟫_ℂ
  change (v : PoincareGraph q) ∈ Submodule.span ℂ (range (PoincareEnergyTest.vector (q := q))) at hv
  induction hv using Submodule.span_induction with
  | mem v hv => obtain ⟨v, rfl⟩ := hv; exact htest v
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, inner_add_right, ha, hb]
  | smul c a _ ha => simp only [map_smul, inner_smul_right, ha]
end
end H1.ShortC2
end
/- H1S1PoincareEnergySeed -/
section
open Filter Function MeasureTheory Set UpperHalfPlane
open scoped ComplexConjugate ENNReal Topology
namespace H1.ShortC2
noncomputable section
theorem continuous_scaledDerivative {Φ : ℍ → ℂ}
    (hΦ : ∀ z : ℍ, ContDiffAt ℝ 1 (Φ ∘ UpperHalfPlane.ofComplex) (z : ℂ)) (v : ℂ) :
    Continuous (scaledDerivative Φ v) :=
  (Complex.continuous_ofReal.comp continuous_im).mul
    ((continuous_poincareDifferential_of_chart hΦ).clm_apply continuous_const)
theorem energyDensity_eq_scaledDerivative (Φ Ψ : ℍ → ℂ) (z : ℍ) :
    poincareEnergyDensity Φ Ψ z =
      scaledDerivative Φ 1 z * conj (scaledDerivative Ψ 1 z) +
        scaledDerivative Φ Complex.I z * conj (scaledDerivative Ψ Complex.I z) := by
  simp only [poincareEnergyDensity, poincareEnergy, scaledDerivative, map_mul,
    Complex.conj_ofReal, Complex.ofReal_pow]
  ring
theorem continuous_energyDensity {Φ Ψ : ℍ → ℂ}
    (hΦ : ∀ z : ℍ, ContDiffAt ℝ 1 (Φ ∘ UpperHalfPlane.ofComplex) (z : ℂ))
    (hΨ : ∀ z : ℍ, ContDiffAt ℝ 1 (Ψ ∘ UpperHalfPlane.ofComplex) (z : ℂ)) :
    Continuous (poincareEnergyDensity Φ Ψ) := by
  rw [show poincareEnergyDensity Φ Ψ = _ from funext (energyDensity_eq_scaledDerivative Φ Ψ)]
  exact ((continuous_scaledDerivative hΦ 1).mul
    (Complex.continuous_conj.comp (continuous_scaledDerivative hΨ 1))).add
      ((continuous_scaledDerivative hΦ Complex.I).mul
        (Complex.continuous_conj.comp (continuous_scaledDerivative hΨ Complex.I)))
theorem differential_zero_of_height_support {ψ : ℍ → ℂ} {a b : ℝ}
    (hs : ∀ z, ψ z ≠ 0 → z.im ∈ Icc a b) (z : ℍ) (hz : z.im ∉ Icc a b) :
    poincareDifferential ψ z = 0 := by
  unfold poincareDifferential
  have hN : ∀ᶠ w : ℂ in 𝓝 (z : ℂ), (UpperHalfPlane.ofComplex w).im ∉ Icc a b := by
    have hc : ContinuousAt (fun w : ℂ => (UpperHalfPlane.ofComplex w).im) (z : ℂ) :=
      continuous_im.continuousAt.comp (UpperHalfPlane.ofComplex.continuousAt (by exact ⟨z, mem_univ z, rfl⟩))
    have hzt : (UpperHalfPlane.ofComplex (z : ℂ)).im ∈ (Icc a b)ᶜ := by
      change (UpperHalfPlane.ofComplex (z : ℂ)).im ∉ Icc a b
      rwa [UpperHalfPlane.ofComplex_apply]
    have hn := hc (isClosed_Icc.isOpen_compl.mem_nhds hzt)
    filter_upwards [hn] with w hw
    exact hw
  have he : (fun _ : ℂ => (0:ℂ)) =ᶠ[𝓝 (z : ℂ)] ψ ∘ UpperHalfPlane.ofComplex :=
    hN.mono fun w hw => (not_ne_iff.mp (mt (hs (UpperHalfPlane.ofComplex w)) hw)).symm
  exact ((hasFDerivAt_const (𝕜 := ℝ) (0:ℂ) (z : ℂ)).congr_of_eventuallyEq he.symm).fderiv
private def energyTestOfSeed {q : ℕ} (hq : 0 < q) {a b : ℝ} (ha : 0 < a) {ψ : ℍ → ℂ}
    (hs : ∀ z, ψ z ≠ 0 → z.im ∈ Icc a b)
    (hψ : ∀ z : ℍ, ContDiffAt ℝ 1 (ψ ∘ UpperHalfPlane.ofComplex) (z : ℂ))
    (hInv : ∀ (g : translationSubgroup q) z, ψ (g • z) = ψ z) : PoincareEnergyTest q := by
  let Φ := gamma0PoincareSeries q ψ
  have hLower (z : ℍ) (hz : ψ z ≠ 0) : a ≤ z.im := (hs z hz).1
  have hΦ := gamma0PoincareSeries_contDiffAt q ha hLower hψ
  have hInvΦ := gamma0PoincareSeries_invariant q ψ hInv
  have hCψ := continuous_of_upperHalfPlane_chart hψ
  have hCΦ : Continuous Φ := continuous_of_upperHalfPlane_chart hΦ
  have hVal : MemLp Φ 2 (volume.restrict (gamma0PoincareDomain q)) := by
    apply (memLp_two_iff_integrable_sq_norm hCΦ.aestronglyMeasurable).2
    refine ⟨(hCΦ.norm.pow 2).aestronglyMeasurable, ?_⟩
    have hStrip : IntegrableOn (fun z => ‖ψ z‖^2) translationStrip volume :=
      integrableOn_translationStrip_of_compact_height
        (hCψ.norm.pow 2) ha fun z hz => by
          have : ψ z = 0 := not_ne_iff.mp (mt (hs z) hz)
          simp [this]
    have hStrip' : (∫⁻ z in translationStrip, poincareDensity (ψ z)) < ⊤ := by
      simpa only [HasFiniteIntegral, poincareDensity, Real.enorm_eq_ofReal (sq_nonneg _)]
        using hStrip.hasFiniteIntegral
    have hNorm := gamma0Poincare_layer_norm hq ha ψ hCψ.measurable hInv hs
    have hSphere : (∫⁻ z in gamma0PoincareDomain q, poincareDensity (Φ z)) < ⊤ :=
      hNorm.trans_lt (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hStrip')
    simpa only [HasFiniteIntegral, poincareDensity, Real.enorm_eq_ofReal (sq_nonneg _)] using hSphere
  have hE := continuous_energyDensity hψ hΦ
  have hEΦ := continuous_energyDensity hΦ hΦ
  have hStripE : IntegrableOn (poincareEnergyDensity ψ Φ) translationStrip volume := by
    refine integrableOn_translationStrip_of_compact_height hE (b := b) ha fun z hz => ?_
    rw [poincareEnergyDensity, differential_zero_of_height_support hs z hz]
    simp [poincareEnergy]
  have hInt : IntegrableOn (poincareEnergyDensity Φ Φ) (gamma0PoincareDomain q) volume :=
    gamma0PoincareEnergy_integrableOn ha hLower
      (fun z => (hψ z).differentiableAt (by norm_num))
      (fun z => (hΦ z).differentiableAt (by norm_num)) hInv hInvΦ hE.measurable hEΦ.measurable hStripE
  have hReal : IntegrableOn (fun z => ‖scaledDerivative Φ 1 z‖^2 + ‖scaledDerivative Φ Complex.I z‖^2)
      (gamma0PoincareDomain q) volume := by
    have hEq (z : ℍ) : (poincareEnergyDensity Φ Φ z).re =
        ‖scaledDerivative Φ 1 z‖^2 + ‖scaledDerivative Φ Complex.I z‖^2 := by
      rw [energyDensity_eq_scaledDerivative]
      simp only [Complex.mul_conj, Complex.add_re, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    exact hInt.re.congr (Eventually.of_forall hEq)
  refine ⟨Φ, hΦ, hInvΦ, hVal, ?_, ?_⟩
  · apply (memLp_two_iff_integrable_sq_norm (continuous_scaledDerivative hΦ 1).aestronglyMeasurable).2
    exact hReal.mono' ((continuous_scaledDerivative hΦ 1).norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        linarith only [sq_nonneg ‖scaledDerivative Φ Complex.I z‖])
  · apply (memLp_two_iff_integrable_sq_norm (continuous_scaledDerivative hΦ Complex.I).aestronglyMeasurable).2
    exact hReal.mono' ((continuous_scaledDerivative hΦ Complex.I).norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        linarith only [sq_nonneg ‖scaledDerivative Φ 1 z‖])
theorem contDiff_ofReal_one : ContDiff ℝ 1 (fun t : ℝ => (t:ℂ)) := by
  let A := ContinuousLinearMap.toSpanSingleton ℝ (1:ℂ)
  have hA : (A : ℝ → ℂ) = (fun t : ℝ => (t:ℂ)) := by
    funext t
    simp [A, Complex.real_smul]
  rw [← hA]
  exact A.contDiff
theorem contDiffAt_radialHalfPlane (n : ℤ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ) (z : ℍ) :
    ContDiffAt ℝ 1 (poincareRadialHalfPlane n φ ∘ UpperHalfPlane.ofComplex) (z : ℂ) := by
  let F (w : ℂ) := poincareRadialMode n φ (w.re,w.im)
  have hre : ContDiff ℝ 1 (fun w : ℂ => w.re) := Complex.reCLM.contDiff
  have him : ContDiff ℝ 1 (fun w : ℂ => w.im) := Complex.imCLM.contDiff
  have hPhase : ContDiff ℝ 1 (fun w : ℂ => poincarePhase n w.re) := by
    change ContDiff ℝ 1 (fun w : ℂ => Complex.exp (poincareAngular n*(w.re : ℂ)))
    have harg : ContDiff ℝ 1 (fun w : ℂ => poincareAngular n*(w.re : ℂ)) :=
      contDiff_const.mul (contDiff_ofReal_one.comp hre)
    have hExp : ContDiff ℂ 1 Complex.exp := Complex.contDiff_exp
    exact (hExp.restrict_scalars ℝ).comp harg
  have hRad : ContDiff ℝ 1 (fun w : ℂ => φ ((n.natAbs : ℝ)*w.im)) :=
    hφ.comp (contDiff_const.mul him)
  have hF : ContDiff ℝ 1 F := by
    simpa only [F, poincareRadialMode, div_eq_mul_inv, Pi.mul_apply] using
      (hRad.mul hPhase).mul contDiff_const
  apply hF.contDiffAt.congr_of_eventuallyEq
  filter_upwards [UpperHalfPlane.eventuallyEq_coe_comp_ofComplex z.im_pos] with w hw
  change poincareRadialMode n φ (((UpperHalfPlane.ofComplex w : ℍ) : ℂ).re,
    ((UpperHalfPlane.ofComplex w : ℍ) : ℂ).im) = F w
  rw [show ((UpperHalfPlane.ofComplex w : ℍ) : ℂ) = w from hw]
private def radialEnergyTest {q : ℕ} (hq : 0 < q) (n : ℤ) {a b : ℝ} (ha : 0 < a)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ) (hs : ∀ y ∉ Icc a b, φ ((n.natAbs : ℝ)*y) = 0) :
    PoincareEnergyTest q :=
  energyTestOfSeed hq (b := b) ha (fun z hz => by
    by_contra hz'
    exact hz (by simp only [poincareRadialHalfPlane, poincareRadialMode, hs z.im hz', zero_mul, zero_div]))
    (contDiffAt_radialHalfPlane n hφ) (radialHalfPlane_translation q n φ)
theorem radialEnergyTest_resolvent {q : ℕ} (hq : 0 < q) (n : ℤ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) {φ dφ ddφ : ℝ → ℂ}
    (hφ : ContDiff ℝ 1 φ) (hdφ : Continuous dφ) (hddφ : Continuous ddφ)
    (hDerφ : ∀ u, HasDerivAt φ (dφ u) u) (hDerdφ : ∀ u, HasDerivAt dφ (ddφ u) u)
    (hSupport : ∀ y ∉ Ioo a b, φ ((n.natAbs : ℝ)*y) = 0 ∧ dφ ((n.natAbs : ℝ)*y) = 0 ∧
        ddφ ((n.natAbs : ℝ)*y) = 0)
    (f : PoincareEnergyTest q)
    (hf : ∀ z : ℍ, f.toFun z = gamma0PoincareSeries q (poincareRadialHalfPlane n φ) z +
      gamma0PoincareSeries q (poincareRadialHalfPlane n (poincareRadialOperator φ ddφ)) z) :
    let support := fun (y : ℝ) (hy : y ∉ Icc a b) => (hSupport y (fun h => hy ⟨h.1.le,h.2.le⟩)).1
    poincareResolvent q f.spectralVector = (radialEnergyTest hq n ha hφ support).spectralVector := by
  dsimp only
  apply poincareResolvent_apply_of_integral
  intro v
  have he := gamma0Poincare_radial_weak_of_smooth q n ha hab hφ.continuous hdφ hddφ
    hDerφ hDerdφ hSupport v.smooth v.invariant
  change (∫ z in gamma0PoincareDomain q, gamma0PoincareSeries q (poincareRadialHalfPlane n φ) z * conj (v.toFun z)) +
    (∫ z in gamma0PoincareDomain q, poincareEnergyDensity
      (gamma0PoincareSeries q (poincareRadialHalfPlane n φ)) v.toFun z) = _
  rw [he]
  have hsplit : ∀ z : ℍ,
      gamma0PoincareSeries q (poincareRadialHalfPlane n (poincareRadialOperator φ ddφ)) z * conj (v.toFun z) =
        f.toFun z * conj (v.toFun z) - gamma0PoincareSeries q (poincareRadialHalfPlane n φ) z * conj (v.toFun z) := by
    intro z
    rw [hf z]
    ring
  simp_rw [hsplit]
  have hint : IntegrableOn (fun z => gamma0PoincareSeries q (poincareRadialHalfPlane n φ) z *
      conj (v.toFun z)) (gamma0PoincareDomain q) volume :=
    integrable_lpPair v.value_mem (radialEnergyTest hq n ha hφ
      (fun y hy => (hSupport y (fun h => hy ⟨h.1.le,h.2.le⟩)).1)).value_mem
  rw [integral_sub (integrable_lpPair v.value_mem f.value_mem) hint]
  ring
theorem poincare_sum_add_on_height {q : ℕ} {a : ℝ} (ha : 0 < a)
    (ψ Ψ : ℍ → ℂ) (hψ : ∀ z, ψ z ≠ 0 → a ≤ z.im) (hΨ : ∀ z, Ψ z ≠ 0 → a ≤ z.im)
    (z : ℍ) :
    gamma0PoincareSeries q (ψ + Ψ) z = gamma0PoincareSeries q ψ z + gamma0PoincareSeries q Ψ z := by
  have hs (f : ℍ → ℂ) (hf : ∀ z, f z ≠ 0 → a ≤ z.im) :
      Summable (fun i => f (poincareCosetRep (translationSubgroup q) i • z)) := by
    obtain ⟨s, hh⟩ := gamma0Poincare_eventually_zero_outside q ha f hf z
    exact summable_of_ne_finset_zero (s := s) (fun i hi => hh.self_of_nhds i hi)
  exact (hs ψ hψ).tsum_add (hs Ψ hΨ)
theorem radialEnergyTest_exact_resolvent {q : ℕ} (hq : 0 < q) (n : ℤ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) {φ dφ ddφ : ℝ → ℂ}
    (hφ : ContDiff ℝ 1 φ) (hdφ : Continuous dφ) (hddφ : ContDiff ℝ 1 ddφ)
    (hDerφ : ∀ u, HasDerivAt φ (dφ u) u) (hDerdφ : ∀ u, HasDerivAt dφ (ddφ u) u)
    (hSupport : ∀ y ∉ Ioo a b, φ ((n.natAbs : ℝ)*y) = 0 ∧ dφ ((n.natAbs : ℝ)*y) = 0 ∧
        ddφ ((n.natAbs : ℝ)*y) = 0) :
    ∃ u f : PoincareEnergyTest q,
      u.toFun = gamma0PoincareSeries q (poincareRadialHalfPlane n φ) ∧
      f.toFun = gamma0PoincareSeries q (poincareRadialHalfPlane n (φ + poincareRadialOperator φ ddφ)) ∧
      poincareResolvent q f.spectralVector = u.spectralVector := by
  let Lφ := poincareRadialOperator φ ddφ
  have hC : ContDiff ℝ 1 (φ + Lφ) := by
    apply hφ.add
    unfold Lφ poincareRadialOperator
    have hp : ContDiff ℝ 1 (fun u : ℝ => (2*(Real.pi:ℂ))*(u:ℂ)) :=
      contDiff_const.mul contDiff_ofReal_one
    simpa only [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat] using
      ((contDiff_ofReal_one.pow 2).neg.mul hddφ).add ((hp.pow 2).mul hφ)
  have hs (y : ℝ) (hy : y ∉ Ioo a b) : Lφ ((n.natAbs : ℝ)*y) = 0 := by
    simp only [Lφ, poincareRadialOperator, (hSupport y hy).1, (hSupport y hy).2.2, mul_zero, add_zero]
  let support := fun (y : ℝ) (hy : y ∉ Icc a b) => (hSupport y (fun h => hy ⟨h.1.le,h.2.le⟩)).1
  have hsPlus (y : ℝ) (hy : y ∉ Icc a b) : (φ + Lφ) ((n.natAbs : ℝ)*y) = 0 := by
    rw [Pi.add_apply, support y hy, hs y (fun h => hy ⟨h.1.le,h.2.le⟩), add_zero]
  let u := radialEnergyTest hq n ha hφ support
  let f := radialEnergyTest hq n ha hC hsPlus
  refine ⟨u, f, rfl, rfl, ?_⟩
  apply radialEnergyTest_resolvent hq n ha hab hφ hdφ hddφ.continuous hDerφ hDerdφ hSupport f
  intro z
  change gamma0PoincareSeries q (poincareRadialHalfPlane n (φ+Lφ)) z = _
  have heq : poincareRadialHalfPlane n (φ+Lφ) = poincareRadialHalfPlane n φ + poincareRadialHalfPlane n Lφ := by
    funext w
    simp only [poincareRadialHalfPlane, poincareRadialMode, Pi.add_apply, add_mul, add_div]
  rw [heq]
  apply poincare_sum_add_on_height ha
  · intro z hz
    by_contra hlo
    have hzero := (hSupport z.im (fun h => hlo h.1.le)).1
    exact hz (by simp only [poincareRadialHalfPlane, poincareRadialMode, hzero, zero_mul, zero_div])
  · intro z hz
    by_contra hlo
    have hzero := hs z.im (fun h => hlo h.1.le)
    exact hz (by simp only [poincareRadialHalfPlane, poincareRadialMode, hzero, zero_mul, zero_div])
end
end H1.ShortC2
end
/- H1S1PoincareLowerHeight -/
section
open MeasureTheory Set Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open scoped MatrixGroups ENNReal
namespace H1.ShortC2
theorem height_product_le_of_positive_row (A : SL(2, ℤ)) (z : ℍ)
    (hc : 0 < A 1 0) : z.im * (A • z).im ≤ 1 := by
  have hc' : (1 : ℝ) ≤ (A 1 0 : ℝ) := by exact_mod_cast (show 1 ≤ A 1 0 by omega)
  have he : Complex.normSq (denom A z) =
      ((A 1 0 : ℝ)*z.re+(A 1 1 : ℝ))^2 + ((A 1 0 : ℝ)*z.im)^2 := by
    rw [ModularGroup.denom_apply, Complex.normSq_apply]
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    <;> ring
  have hD : z.im^2 ≤ Complex.normSq (denom A z) := by
    rw [he]
    have h := pow_le_pow_left₀ z.im_pos.le (le_mul_of_one_le_left z.im_pos.le hc') 2
    linarith [sq_nonneg ((A 1 0 : ℝ)*z.re+(A 1 1 : ℝ))]
  rw [ModularGroup.im_smul_eq_div_normSq, ← mul_div_assoc]
  apply (div_le_iff₀ (normSq_denom_pos A z.im_ne_zero)).2
  simpa only [pow_two, one_mul] using hD
theorem gamma0Poincare_finite_overlap_of_lower_height {q : ℕ} (hq : 0 < q)
    {a : ℝ} (ha : 0 < a) (ψ : ℍ → ℂ) (hψ : ∀ z, ψ z ≠ 0 → a ≤ z.im) (z : ℍ) :
    let B := max 1 a⁻¹
    ∃ s : Finset (Gamma0CuspIndex q),
      s.card ≤ (⌊B/(a*q)⌋₊+1)*(⌈2*B⌉₊+1) ∧
      ∀ i ∉ s, ψ (poincareCosetRep (translationSubgroup q) i • z) = 0 := by
  classical
  let B := max (1:ℝ) a⁻¹
  change ∃ s : Finset (Gamma0CuspIndex q),
    s.card ≤ (⌊B/(a*q)⌋₊+1)*(⌈2*B⌉₊+1) ∧
    ∀ i ∉ s, ψ (poincareCosetRep (translationSubgroup q) i • z) = 0
  let r := poincareCosetRep (translationSubgroup q)
  let Visible := {i : Gamma0CuspIndex q // ψ (r i • z) ≠ 0}
  by_cases hne : Nonempty Visible
  · let i₀ : Visible := Classical.choice hne
    let z₀ : ℍ := r i₀.val • z
    have hlo : a ≤ z₀.im := hψ _ i₀.property
    let g (i : Visible) := r i.val * (r i₀.val)⁻¹
    have hlift (i : Visible) := effectiveGamma0_positiveLift (g i)
    choose A hA hpos hact using hlift
    have hzA (i : Visible) : A i • z₀ = r i.val • z := by
      rw [← effectiveModular_smul, hact]
      change g i • z₀ = _
      simp [g, z₀, mul_smul]
    have hB : 1 ≤ B := le_max_left _ _
    have hB' : 0 ≤ B := zero_le_one.trans hB
    have hrow (i : Visible) : (A i 1 0, A i 1 1) ∈
        {p : ℤ × ℤ | 0 ≤ p.1 ∧ (q : ℤ) ∣ p.1 ∧
          (p.1 : ℝ) ≤ B/a ∧ |(p.1 : ℝ)*z₀.re+(p.2 : ℝ)| ≤ B} := by
      rcases hpos i with hc | ⟨hc, hd⟩
      · have hdiv : (q : ℤ) ∣ A i 1 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (CongruenceSubgroup.Gamma0_mem.mp (hA i))
        have hg : a ≤ (A i • z₀).im := by rw [hzA]; exact hψ _ i.property
        have hzrec : z₀.im ≤ a⁻¹ := by
          rw [← one_div, le_div_iff₀ ha]
          exact (mul_le_mul_of_nonneg_left hg z₀.im_pos.le).trans
            (height_product_le_of_positive_row (A i) z₀ hc)
        have hhi : z₀.im ≤ a*B^2 := calc
          _ ≤ a⁻¹ := hzrec
          _ = a*(a⁻¹)^2 := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (inv_nonneg.mpr ha.le) (le_max_right 1 a⁻¹) 2) ha.le
        have hgeo := bottom_row_height_bounds (A i) z₀ ha hlo hhi hg
        rw [show a*B^2/a = B^2 by field_simp, Real.sqrt_sq hB',
          abs_of_nonneg (by exact_mod_cast hc.le : 0 ≤ (A i 1 0 : ℝ))] at hgeo
        exact ⟨hc.le, hdiv, hgeo.1, hgeo.2⟩
      · change 0 ≤ A i 1 0 ∧ (q : ℤ) ∣ A i 1 0 ∧
          (A i 1 0 : ℝ) ≤ B/a ∧ |(A i 1 0 : ℝ)*z₀.re+(A i 1 1 : ℝ)| ≤ B
        rw [hc, hd]
        simpa only [Int.cast_zero, Int.cast_one, zero_mul, zero_add, abs_one] using
          And.intro (le_refl (0:ℤ)) (And.intro (dvd_zero (q:ℤ)) (And.intro (div_nonneg hB' ha.le) hB))
    let row (i : Visible) : poincareBottomBox q B a z₀.re :=
      ⟨(A i 1 0, A i 1 1), hrow i⟩
    have hInj : Function.Injective row := by
      intro i j he
      have hcols : A i 1 = A j 1 := by
        funext k
        fin_cases k
        · exact congrArg (fun p : poincareBottomBox q B a z₀.re => p.val.1) he
        · exact congrArg (fun p : poincareBottomBox q B a z₀.re => p.val.2) he
      obtain ⟨m, hm⟩ := same_bottom_row_iff.1 hcols
      let h : translationSubgroup q :=
        (effectiveTranslation q).rangeRestrict (Multiplicative.ofAdd m)
      have heq : g i = (h : effectiveGamma0 q) * g j := by
        apply Subtype.ext
        change (g i : EffectiveModularGroup) =
          effectiveModularHom (T^m) * (g j : EffectiveModularGroup)
        rw [← hact i, ← hact j, hm, map_mul]
      have hrep : r i.val = (h : effectiveGamma0 q) * r j.val := by
        exact mul_right_cancel (show r i.val * (r i₀.val)⁻¹ =
          ((h : effectiveGamma0 q) * r j.val) * (r i₀.val)⁻¹ by
          simpa only [g, mul_assoc] using heq)
      apply Subtype.ext
      have hidx := poincareCosetRep_index (translationSubgroup q) h j.val
      change QuotientGroup.mk (((h : effectiveGamma0 q)*r j.val)⁻¹) = j.val at hidx
      rw [← hrep] at hidx
      have his : QuotientGroup.mk (r i.val)⁻¹ = i.val := by
        simpa [r] using poincareCosetRep_index (translationSubgroup q) 1 i.val
      exact his.symm.trans hidx
    let box := Classical.choice (poincareBottomBox_embedding hq (B := B) ha z₀.re)
    let e (i : Visible) := box (row i)
    have he : Function.Injective e := box.injective.comp hInj
    letI : Finite Visible := Finite.of_injective e he
    let inst : Fintype Visible := Fintype.ofFinite Visible
    let s : Finset (Gamma0CuspIndex q) :=
      (@Finset.univ Visible inst).map ⟨Subtype.val, Subtype.val_injective⟩
    refine ⟨s, ?_, fun i hi => ?_⟩
    · change ((@Finset.univ Visible inst).map (⟨Subtype.val,Subtype.val_injective⟩ :
        Visible ↪ Gamma0CuspIndex q)).card ≤ _
      rw [Finset.card_map, Finset.card_univ]
      simpa using Fintype.card_le_of_injective e he
    · by_contra hψi
      exact hi (Finset.mem_map.2 ⟨(⟨i,hψi⟩ : Visible), Finset.mem_univ _, rfl⟩)
  · refine ⟨∅, Nat.zero_le _, fun i _ => ?_⟩
    by_contra hψi
    exact hne ⟨⟨i,hψi⟩⟩
theorem gamma0Poincare_norm_of_lower_height {q : ℕ} (hq : 0 < q) {a : ℝ} (ha : 0 < a)
    (ψ : ℍ → ℂ) (hψ : Measurable ψ) (hInv : ∀ (k : translationSubgroup q) z, ψ (k • z) = ψ z)
    (hHeight : ∀ z, ψ z ≠ 0 → a ≤ z.im) :
    let B := max 1 a⁻¹
    let M : ℕ := (⌊B/(a*q)⌋₊+1)*(⌈2*B⌉₊+1)
    (∫⁻ z in gamma0PoincareDomain q, poincareDensity (gamma0PoincareSeries q ψ z)) ≤
      (M : ℝ≥0∞) * ∫⁻ z in translationStrip, poincareDensity (ψ z) :=
  poincare_norm_bound (translationSubgroup q) _ (gamma0PoincareDomain_isFundamentalDomain q)
    (translationStrip_isFundamentalDomain q) (poincareCosetRep_bijective _) ψ hψ hInv _
    (gamma0Poincare_finite_overlap_of_lower_height hq ha ψ hHeight)
end H1.ShortC2
end
/- H1CShortC2PoincareDilation -/
section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace H1.ShortC2
theorem hyperbolicDensityY_of_pos {y : ℝ} (hy : 0 < y) :
    hyperbolicDensityY y = ENNReal.ofReal (1/y^2) := by
  rw [hyperbolicDensityY, ← ENNReal.ofReal_coe_nnreal]
  congr 1
  simp [Real.norm_eq_abs, abs_of_pos hy, one_div, inv_pow]
theorem hyperbolicDensityY_dilate {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    ENNReal.ofReal a * hyperbolicDensityY (a*y) =
      ENNReal.ofReal (1/a) * hyperbolicDensityY y := by
  rw [hyperbolicDensityY_of_pos (mul_pos ha hy), hyperbolicDensityY_of_pos hy,
    ← ENNReal.ofReal_mul ha.le, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1/a)]
  congr 1
  field_simp
theorem lintegral_hyperbolicDensityY_dilate {a : ℝ} (ha : 0 < a) (F : ℝ → ℝ≥0∞) :
    (∫⁻ u in Ioi 0, hyperbolicDensityY u * F u) =
      ∫⁻ y in Ioi 0, ENNReal.ofReal (1/a) * (hyperbolicDensityY y * F (a*y)) := by
  let f : ℝ → ℝ := fun y => a*y
  have hset : f '' Ioi 0 = Ioi 0 := by
    ext u
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact mul_pos ha hy
    · intro hu
      exact ⟨u/a, div_pos hu ha, by simp [f, mul_div_cancel₀, ha.ne']⟩
  have hderiv (y : ℝ) (_ : y ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt f a (Ioi 0) y := by
    exact (show HasDerivAt f a y by simpa [f] using (hasDerivAt_id y).const_mul a)
      |>.hasDerivWithinAt
  have hInj : InjOn f (Ioi 0) := fun y _ z _ h => mul_left_cancel₀ ha.ne' h
  conv_lhs => rw [← hset, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hInj]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro y hy
  change ENNReal.ofReal |a| * (hyperbolicDensityY (a*y) * F (a*y)) = _
  rw [abs_of_pos ha, ← mul_assoc, hyperbolicDensityY_dilate ha hy, mul_assoc]
end H1.ShortC2
end
/- H1CShortC2PoincareSeed -/
section
open MeasureTheory Set UpperHalfPlane
open scoped ENNReal
namespace H1.ShortC2
private noncomputable def poincareAmplitude (c : ℤ → ℂ) (φ : ℝ → ℂ) (n : ℤ) (y : ℝ) : ℂ :=
  c n * φ ((n.natAbs : ℝ)*y) / (Real.sqrt (n.natAbs : ℝ) : ℂ)
private noncomputable def poincareRadialSeed (s : Finset ℤ) (c : ℤ → ℂ) (φ : ℝ → ℂ)
    (p : ℝ × ℝ) : ℂ :=
  ∑ n ∈ s, poincareAmplitude c φ n p.2 * poincarePhase n p.1
theorem continuous_poincareAmplitude (c : ℤ → ℂ) {φ : ℝ → ℂ} (hφ : Continuous φ) (n : ℤ) :
    Continuous (poincareAmplitude c φ n) := by
  unfold poincareAmplitude
  exact (continuous_const.mul (hφ.comp (continuous_const.mul continuous_id))).div_const _
theorem continuous_poincareRadialSeed (s : Finset ℤ) (c : ℤ → ℂ)
    {φ : ℝ → ℂ} (hφ : Continuous φ) : Continuous (poincareRadialSeed s c φ) := by
  unfold poincareRadialSeed
  exact continuous_finsetSum _ fun n _ =>
    ((continuous_poincareAmplitude c hφ n).comp continuous_snd).mul
      ((continuous_poincarePhase n).comp continuous_fst)
theorem lintegral_poincareRadialSeed_horizontal (s : Finset ℤ) (c : ℤ → ℂ)
    (φ : ℝ → ℂ) (y : ℝ) :
    (∫⁻ x in Ico (0:ℝ) 1, poincareDensity (poincareRadialSeed s c φ (x,y))) =
      ∑ n ∈ s, poincareDensity (poincareAmplitude c φ n y) := by
  let d : ℤ → ℂ := fun n => poincareAmplitude c φ n y
  have hcont : Continuous (fun x : ℝ => ‖∑ n ∈ s, d n * poincarePhase n x‖^2) :=
    (continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_poincarePhase n)).norm.pow _
  have hInt : IntegrableOn (fun x : ℝ => ‖∑ n ∈ s, d n * poincarePhase n x‖^2)
      (Ioc (0:ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ) ≤ 1)).1
      (hcont.intervalIntegrable _ _)
  change (∫⁻ x in Ico (0:ℝ) 1, ENNReal.ofReal (‖∑ n ∈ s, d n*poincarePhase n x‖^2)) = _
  rw [Measure.restrict_congr_set (μ := volume) Ico_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal hInt (Filter.Eventually.of_forall fun _ => sq_nonneg _),
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    integral_norm_sq_poincarePhase_sum,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
  rfl
theorem poincareDensity_amplitude {n : ℤ} (hn : n ≠ 0)
    (c : ℤ → ℂ) (φ : ℝ → ℂ) (y : ℝ) :
    poincareDensity (poincareAmplitude c φ n y) =
      poincareDensity (c n) *
        (ENNReal.ofReal (1/(n.natAbs : ℝ))*poincareDensity (φ ((n.natAbs : ℝ)*y))) := by
  have ha : (0:ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.2 hn
  have hs := Real.sq_sqrt ha.le
  unfold poincareDensity poincareAmplitude
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), div_pow, mul_pow, hs,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1/(n.natAbs : ℝ)),
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  ring
theorem lintegral_poincareRadialSeed_strip (s : Finset ℤ) (c : ℤ → ℂ)
    {φ : ℝ → ℂ} (hφ : Continuous φ) (hs : ∀ n ∈ s, n ≠ 0) :
    (∫⁻ z in translationStrip, poincareDensity (poincareRadialSeed s c φ (z.re,z.im))) =
      (∑ n ∈ s, poincareDensity (c n)) * ∫⁻ u in Ioi 0, hyperbolicDensityY u * poincareDensity (φ u) := by
  have hmeas : Measurable (fun p : ℝ × ℝ => poincareDensity (poincareRadialSeed s c φ p)) :=
    measurable_poincareDensity.comp (continuous_poincareRadialSeed s c hφ).measurable
  rw [lintegral_translationStrip_coords _ hmeas]
  have mh : Measurable hyperbolicDensityY := by unfold hyperbolicDensityY; fun_prop
  have hHor (y : ℝ) :
      (∫⁻ x in Ico (0:ℝ) 1, hyperbolicDensityY y * poincareDensity (poincareRadialSeed s c φ (x,y))) =
        ∑ n ∈ s, hyperbolicDensityY y * poincareDensity (poincareAmplitude c φ n y) := by
    have hM : Measurable (fun x : ℝ => poincareDensity (poincareRadialSeed s c φ (x,y))) :=
      measurable_poincareDensity.comp
      ((continuous_poincareRadialSeed s c hφ).comp
        (continuous_id.prodMk continuous_const)).measurable
    rw [lintegral_const_mul _ hM, lintegral_poincareRadialSeed_horizontal, Finset.mul_sum]
  simp_rw [hHor]
  rw [lintegral_finsetSum, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun n hn => ?_
    have ha : (0:ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.2 (hs n hn)
    have hf (y : ℝ) : hyperbolicDensityY y * poincareDensity (poincareAmplitude c φ n y) =
        poincareDensity (c n) * (ENNReal.ofReal (1/(n.natAbs : ℝ)) *
          (hyperbolicDensityY y * poincareDensity (φ ((n.natAbs : ℝ)*y)))) := by
      rw [poincareDensity_amplitude (hs n hn)]
      ac_rfl
    simp_rw [hf]
    rw [lintegral_const_mul' _ _ (by simp [poincareDensity])]
    exact congrArg (poincareDensity (c n) * ·)
      (lintegral_hyperbolicDensityY_dilate ha (fun u => poincareDensity (φ u))).symm
  · intro n _
    exact mh.mul (measurable_poincareDensity.comp (continuous_poincareAmplitude c hφ n).measurable)
end H1.ShortC2
end
/- H1S1RadialVector -/
section
open Filter Function MeasureTheory Set UpperHalfPlane
open scoped ENNReal InnerProductSpace
namespace H1.ShortC2
noncomputable section
private def compactRadialVector {q : ℕ} (hq : 0 < q) {n : ℤ} (hn : n ≠ 0) {a b : ℝ}
    (ha : 0 < a) {φ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ) (hs : ∀ u ∉ Icc a b, φ u = 0) :
    PoincareSpectralSpace q := by
  have hN : 0 < (n.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.2 hn
  refine (radialEnergyTest hq n (div_pos ha hN) (b := b/(n.natAbs:ℝ)) hφ ?_).spectralVector
  intro y hy
  apply hs
  intro hu
  exact hy ⟨(div_le_iff₀ hN).2 (by simpa only [mul_comm] using hu.1),
    (le_div_iff₀ hN).2 (by simpa only [mul_comm] using hu.2)⟩
private theorem PoincareEnergyTest.coe_spectralVector_ae {q : ℕ} (f : PoincareEnergyTest q) :
    (⇑f.spectralVector.val : ℍ → ℂ) =ᵐ[volume.restrict (gamma0PoincareDomain q)] f.toFun :=
  f.value_mem.coeFn_toLp
theorem coe_compactRadialVector_ae {q : ℕ} (hq : 0 < q) {n : ℤ} (hn : n ≠ 0) {a b : ℝ}
    (ha : 0 < a) {φ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ) (hs : ∀ u ∉ Icc a b, φ u = 0) :
    (⇑(compactRadialVector hq hn ha hφ hs : PoincareSpectralSpace q).val : ℍ → ℂ) =ᵐ[
      volume.restrict (gamma0PoincareDomain q)] gamma0PoincareSeries q (poincareRadialHalfPlane n φ) := by
  unfold compactRadialVector
  apply PoincareEnergyTest.coe_spectralVector_ae
theorem ofReal_norm_eq_enorm_aux {E : Type*} [NormedAddCommGroup E] (v : E) :
    ENNReal.ofReal ‖v‖ = ‖v‖ₑ := by
  change ENNReal.ofReal ((‖v‖₊ : NNReal) : ℝ) = (‖v‖₊ : ℝ≥0∞)
  exact ENNReal.ofReal_coe_nnreal
theorem spectralVector_enorm_sq_eq_lintegral {q : ℕ} (v : PoincareSpectralSpace q) {Φ : ℍ → ℂ}
    (hΦ : (⇑v.val : ℍ → ℂ) =ᵐ[volume.restrict (gamma0PoincareDomain q)] Φ) :
    (‖v‖ₑ)^2 = ∫⁻ z in gamma0PoincareDomain q, poincareDensity (Φ z) := by
  change (‖v.val‖ₑ)^2 = _
  rw [Lp.enorm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  rw [show (2:ℝ≥0∞).toReal = 2 by norm_num, one_div, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show (2:ℝ)⁻¹*(↑(2:ℕ):ℝ) = 1 by norm_num, ENNReal.rpow_one]
  apply lintegral_congr_ae
  filter_upwards [hΦ] with z hz
  rw [hz, poincareDensity, show (2:ℝ) = (2:ℕ) by norm_num, ENNReal.rpow_natCast,
    ← ofReal_norm_eq_enorm_aux, ← ENNReal.ofReal_pow (norm_nonneg _)]
theorem norm_compactRadialVector_le {q : ℕ} (hq : 0 < q) {n : ℤ} (hn : n ≠ 0) {a b : ℝ}
    (ha : 0 < a) {φ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ) (hs : ∀ u ∉ Icc a b, φ u = 0)
    {F : ℝ} (hF : 0 ≤ F) (hbound : ∀ u, ‖φ u‖ ≤ F) :
    let A := a/(n.natAbs:ℝ)
    let B := max 1 A⁻¹
    let M : ℕ := (⌊B/(A*q)⌋₊+1)*(⌈2*B⌉₊+1)
    ‖compactRadialVector hq hn ha hφ hs‖ ≤ Real.sqrt ((M:ℝ)/a)*F := by
  let ψ := poincareRadialHalfPlane n φ
  let A := a/(n.natAbs:ℝ)
  let B := max 1 A⁻¹
  let M : ℕ := (⌊B/(A*q)⌋₊+1)*(⌈2*B⌉₊+1)
  change ‖compactRadialVector hq hn ha hφ hs‖ ≤ Real.sqrt ((M:ℝ)/a)*F
  have hN : 0 < (n.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.2 hn
  have hψ : Continuous ψ := continuous_of_upperHalfPlane_chart (contDiffAt_radialHalfPlane n hφ)
  have hHeight (z : ℍ) (hz : ψ z ≠ 0) : A ≤ z.im := by
    apply (div_le_iff₀ hN).2
    rw [mul_comm]
    by_contra! h
    have hzero := hs _ (fun hu => h.not_ge hu.1)
    exact hz (by simp only [ψ, poincareRadialHalfPlane, poincareRadialMode, hzero, zero_mul, zero_div])
  have hstrip : (∫⁻ z in translationStrip, poincareDensity (ψ z)) =
      ∫⁻ u in Ioi 0, hyperbolicDensityY u * poincareDensity (φ u) := by
    have he (z : ℍ) : ψ z = poincareRadialSeed {n} (fun _ => 1) φ (z.re,z.im) := by
      simp only [ψ, poincareRadialHalfPlane, poincareRadialMode, poincareRadialSeed, Finset.sum_singleton,
        poincareAmplitude, one_mul, div_mul_eq_mul_div]
    simp_rw [he]
    rw [lintegral_poincareRadialSeed_strip {n} (fun _ => 1) hφ.continuous (by simpa using hn)]
    simp [poincareDensity]
  have hi : IntegrableOn (fun u : ℝ => u ^ (-2:ℝ)) (Ioi a) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) ha
  have hmass : (∫⁻ u in Ioi a, ENNReal.ofReal (u ^ (-2:ℝ))) = ENNReal.ofReal (1/a) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi]
    · rw [integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) ha]
      rw [show (-2:ℝ)+1 = -1 by norm_num, Real.rpow_neg_one]
      ring
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
      exact Real.rpow_nonneg (ha.trans hu).le _
  have hstripBound : (∫⁻ u in Ioi 0, hyperbolicDensityY u * poincareDensity (φ u)) ≤
      ENNReal.ofReal (F^2*(1/a)) := by
    let g (u : ℝ) := (Ioi a).indicator (fun t => ENNReal.ofReal (F^2)*ENNReal.ofReal (t^(-2:ℝ))) u
    have hi' : ∀ᵐ u ∂((volume : Measure ℝ).restrict (Ioi 0)), u ≠ a := by
      rw [ae_iff, show {u : ℝ | ¬u ≠ a} = {a} by ext u; simp]
      apply nonpos_iff_eq_zero.mp
      exact (Measure.restrict_le_self _).trans (le_of_eq (measure_singleton a))
    calc
      _ ≤ ∫⁻ u in Ioi 0, g u := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi, hi'] with u hu hne
        rcases lt_or_gt_of_ne hne with hua | hua
        · have hzero := hs u (fun h => hua.not_ge h.1)
          simp [poincareDensity, hzero]
        · dsimp only [g]
          rw [indicator_of_mem (show u ∈ Ioi a from hua), hyperbolicDensityY_of_pos hu]
          have hpow : 1/u^2 = u^(-2:ℝ) := by
            rw [Real.rpow_neg hu.le, show (2:ℝ) = (2:ℕ) by norm_num, Real.rpow_natCast, one_div]
          rw [hpow, mul_comm (ENNReal.ofReal (u^(-2:ℝ)))]
          gcongr
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hbound u) 2)
      _ ≤ ∫⁻ u, g u := lintegral_mono' Measure.restrict_le_self le_rfl
      _ = _ := by
        dsimp only [g]
        rw [lintegral_indicator measurableSet_Ioi, lintegral_const_mul' _ _ (by simp), hmass,
          ← ENNReal.ofReal_mul (sq_nonneg F)]
  have hl := gamma0Poincare_norm_of_lower_height hq (div_pos ha hN) ψ hψ.measurable
    (radialHalfPlane_translation q n φ) hHeight
  rw [hstrip] at hl
  let v := compactRadialVector hq hn ha hφ hs
  have hdens : (‖v‖ₑ)^2 = ∫⁻ z in gamma0PoincareDomain q,
      poincareDensity (gamma0PoincareSeries q ψ z) := by
    exact spectralVector_enorm_sq_eq_lintegral v (coe_compactRadialVector_ae hq hn ha hφ hs)
  have hle : (‖v‖ₑ)^2 ≤ ENNReal.ofReal ((M:ℝ)/a*F^2) := calc
    _ = _ := hdens
    _ ≤ (M : ℝ≥0∞) * ENNReal.ofReal (F^2*(1/a)) := hl.trans (by gcongr)
    _ = _ := by rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg M)]; congr 1; ring
  change ‖v‖ ≤ Real.sqrt ((M:ℝ)/a)*F
  rw [← ofReal_norm_eq_enorm_aux, ← ENNReal.ofReal_pow (norm_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  rwa [mul_pow, Real.sq_sqrt (by positivity)]
end
end H1.ShortC2
end
/- H1S1RealRadialTest -/
section
open Filter Function MeasureTheory Set UpperHalfPlane
namespace H1.ShortC2
noncomputable section
private abbrev RealRadialTest (a : ℝ) :=
  { f : ℝ → ℝ // ContDiff ℝ 1 f ∧ (∀ u < a, f u = 0) ∧ (∃ b, ∀ u > b, f u = 0) }
private abbrev RealRadialTest.toFun {a : ℝ} (f : RealRadialTest a) : ℝ → ℝ := f.val
private theorem RealRadialTest.smooth {a : ℝ} (f : RealRadialTest a) :
    ContDiff ℝ 1 f.toFun := f.property.1
private theorem RealRadialTest.zero_below {a : ℝ} (f : RealRadialTest a) :
    ∀ u < a, f.toFun u = 0 := f.property.2.1
private theorem RealRadialTest.zero_above {a : ℝ} (f : RealRadialTest a) :
    ∃ b, ∀ u > b, f.toFun u = 0 := f.property.2.2
private def RealRadialTest.add {a : ℝ} (φ ψ : RealRadialTest a) : RealRadialTest a := by
  refine ⟨φ.toFun + ψ.toFun, φ.smooth.add ψ.smooth, ?_, ?_⟩
  · intro u hu
    simp only [Pi.add_apply, φ.zero_below u hu, ψ.zero_below u hu, add_zero]
  · obtain ⟨bφ,hφ⟩ := φ.zero_above
    obtain ⟨bψ,hψ⟩ := ψ.zero_above
    exact ⟨max bφ bψ, fun u hu => by
      simp only [Pi.add_apply, hφ u ((le_max_left _ _).trans_lt hu),
        hψ u ((le_max_right _ _).trans_lt hu), add_zero]⟩
private def RealRadialTest.smul {a : ℝ} (c : ℝ) (φ : RealRadialTest a) : RealRadialTest a := by
  refine ⟨fun u => c*φ.toFun u, contDiff_const.mul φ.smooth, ?_, ?_⟩
  · intro u hu
    simp only [φ.zero_below u hu, mul_zero]
  · obtain ⟨b,hb⟩ := φ.zero_above
    exact ⟨b, fun u hu => by simp only [hb u hu, mul_zero]⟩
private theorem RealRadialTest.add_apply {a : ℝ} (φ ψ : RealRadialTest a) (u : ℝ) :
    (φ.add ψ).toFun u = φ.toFun u + ψ.toFun u := rfl
private theorem RealRadialTest.smul_apply {a : ℝ} (c : ℝ) (φ : RealRadialTest a) (u : ℝ) :
    (φ.smul c).toFun u = c * φ.toFun u := rfl
private def RealRadialTest.sub {a : ℝ} (φ ψ : RealRadialTest a) : RealRadialTest a :=
  φ.add (ψ.smul (-1))
@[simp]
private theorem RealRadialTest.sub_apply {a : ℝ} (φ ψ : RealRadialTest a) (u : ℝ) :
    (φ.sub ψ).toFun u = φ.toFun u - ψ.toFun u := by
  simp [RealRadialTest.sub, RealRadialTest.add_apply, RealRadialTest.smul_apply, sub_eq_add_neg]
private def RealRadialTest.vector {a : ℝ} (φ : RealRadialTest a) (ha : 0 < a)
    {q : ℕ} (hq : 0 < q) {n : ℤ} (hn : n ≠ 0) : PoincareSpectralSpace q :=
  compactRadialVector hq hn (b := Classical.choose φ.zero_above) ha
    (Complex.ofRealCLM.contDiff.comp φ.smooth) (fun u hu => by
      rcases lt_or_ge u a with h | h
      · simp [φ.zero_below u h]
      · have h' : Classical.choose φ.zero_above < u := lt_of_not_ge fun hh => hu ⟨h, hh⟩
        simp [Classical.choose_spec φ.zero_above u h'])
private theorem RealRadialTest.vector_ae {a : ℝ} (φ : RealRadialTest a) (ha : 0 < a)
    {q : ℕ} (hq : 0 < q) {n : ℤ} (hn : n ≠ 0) :
    (⇑(φ.vector ha hq hn).val : ℍ → ℂ) =ᵐ[volume.restrict (gamma0PoincareDomain q)]
      gamma0PoincareSeries q (poincareRadialHalfPlane n fun u => (φ.toFun u : ℂ)) :=
  coe_compactRadialVector_ae _ _ _ _ _
theorem radial_sum_summable {q : ℕ} {n : ℤ} (hn : n ≠ 0) {a : ℝ} (ha : 0 < a)
    (φ : RealRadialTest a) (z : ℍ) :
    Summable (fun i => poincareRadialHalfPlane n (fun u => (φ.toFun u : ℂ))
      (poincareCosetRep (translationSubgroup q) i • z)) := by
  have hN : 0 < (n.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.2 hn
  have hlo (w : ℍ) (hw : poincareRadialHalfPlane n (fun u => (φ.toFun u : ℂ)) w ≠ 0) :
      a/(n.natAbs : ℝ) ≤ w.im := by
    apply (div_le_iff₀ hN).2
    rw [mul_comm]
    by_contra! h
    exact hw (by simp only [poincareRadialHalfPlane, poincareRadialMode,
      φ.zero_below _ h, Complex.ofReal_zero, zero_mul, zero_div])
  obtain ⟨s, hz⟩ := gamma0Poincare_eventually_zero_outside q (div_pos ha hN) _ hlo z
  exact summable_of_ne_finset_zero (s := s) fun i hi => (hz.self_of_nhds i hi)
private theorem RealRadialTest.norm_vector_le {a : ℝ} (φ : RealRadialTest a) (ha : 0 < a)
    {q : ℕ} (hq : 0 < q) {n : ℤ} (hn : n ≠ 0) {F : ℝ} (hF : 0 ≤ F)
    (hbound : ∀ u, ‖φ.toFun u‖ ≤ F) :
    let A := a/(n.natAbs:ℝ)
    let B := max 1 A⁻¹
    let M : ℕ := (⌊B/(A*q)⌋₊+1)*(⌈2*B⌉₊+1)
    ‖φ.vector ha hq hn‖ ≤ Real.sqrt ((M:ℝ)/a)*F := by
  unfold RealRadialTest.vector
  apply norm_compactRadialVector_le _ _ _ _ _ hF
  intro u
  simpa only [Function.comp_apply, Complex.ofRealCLM_apply, Complex.norm_real] using hbound u
private theorem RealRadialTest.vector_add {a : ℝ} (φ ψ : RealRadialTest a) (ha : 0 < a)
    {q : ℕ} (hq : 0 < q) {n : ℤ} (hn : n ≠ 0) :
    (φ.add ψ).vector ha hq hn = φ.vector ha hq hn + ψ.vector ha hq hn := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [(φ.add ψ).vector_ae ha hq hn, φ.vector_ae ha hq hn, ψ.vector_ae ha hq hn,
    Lp.coeFn_add (φ.vector ha hq hn).val (ψ.vector ha hq hn).val] with z hz hφ hψ hadd
  change (((φ.add ψ).vector ha hq hn).val : ℍ → ℂ) z =
    (((φ.vector ha hq hn).val + (ψ.vector ha hq hn).val : PoincareL2 q) : ℍ → ℂ) z
  rw [hz, hadd]
  simp only [Pi.add_apply, hφ, hψ]
  unfold gamma0PoincareSeries poincareSeries
  convert (radial_sum_summable hn ha φ z).tsum_add (radial_sum_summable hn ha ψ z) using 1
  congr 1
  funext i
  simp [RealRadialTest.add_apply, poincareRadialHalfPlane, poincareRadialMode, add_mul, add_div]
private theorem RealRadialTest.vector_smul {a : ℝ} (c : ℝ) (φ : RealRadialTest a) (ha : 0 < a)
    {q : ℕ} (hq : 0 < q) {n : ℤ} (hn : n ≠ 0) :
    (φ.smul c).vector ha hq hn = c • φ.vector ha hq hn := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [(φ.smul c).vector_ae ha hq hn, φ.vector_ae ha hq hn,
    Lp.coeFn_smul c (φ.vector ha hq hn).val] with z hz hφ hsmul
  change (((φ.smul c).vector ha hq hn).val : ℍ → ℂ) z =
    ((c • (φ.vector ha hq hn).val : PoincareL2 q) : ℍ → ℂ) z
  rw [hz, hsmul]
  simp only [Pi.smul_apply, hφ]
  unfold gamma0PoincareSeries poincareSeries
  have he (i : Gamma0CuspIndex q) : poincareRadialHalfPlane n (fun x => ((φ.smul c).toFun x : ℂ))
      (poincareCosetRep (translationSubgroup q) i • z) =
    c • poincareRadialHalfPlane n (fun x => (φ.toFun x : ℂ)) (poincareCosetRep (translationSubgroup q) i • z) := by
    simp [RealRadialTest.smul_apply, poincareRadialHalfPlane, poincareRadialMode, Complex.real_smul,
      div_eq_mul_inv, mul_assoc]
  simp_rw [he]
  exact ((radial_sum_summable hn ha φ z).hasSum.const_smul c).tsum_eq
private theorem RealRadialTest.vector_sub {a : ℝ} (φ ψ : RealRadialTest a) (ha : 0 < a)
    {q : ℕ} (hq : 0 < q) {n : ℤ} (hn : n ≠ 0) :
    (φ.sub ψ).vector ha hq hn = φ.vector ha hq hn - ψ.vector ha hq hn := by
  rw [RealRadialTest.sub, RealRadialTest.vector_add, RealRadialTest.vector_smul,
    neg_one_smul, sub_eq_add_neg]
private theorem RealRadialTest.ext {a : ℝ} {φ ψ : RealRadialTest a} (h : φ.toFun = ψ.toFun) : φ = ψ := by
  cases φ
  cases ψ
  cases h
  rfl
theorem hasDerivAt_ofReal_comp {f : ℝ → ℝ} {d x : ℝ} (h : HasDerivAt f d x) :
    HasDerivAt (fun t => (f t : ℂ)) (d : ℂ) x := by
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
    (Complex.ofRealCLM.hasFDerivAt.comp x h.hasFDerivAt).hasDerivAt
theorem realRadialVector_resolvent {q : ℕ} (hq : 0 < q) {n : ℤ} (hn : n ≠ 0)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (φ f : RealRadialTest a) {dφ ddφ : ℝ → ℝ}
    (hdφ : Continuous dφ) (hddφ : ContDiff ℝ 1 ddφ)
    (h₁ : ∀ u, HasDerivAt φ.toFun (dφ u) u) (h₂ : ∀ u, HasDerivAt dφ (ddφ u) u)
    (hs : ∀ u ∉ Ioo a b, φ.toFun u = 0 ∧ dφ u = 0 ∧ ddφ u = 0)
    (hf : ∀ u, f.toFun u = φ.toFun u-u^2*ddφ u+(2*Real.pi*u)^2*φ.toFun u) :
    poincareResolvent q (f.vector ha hq hn) = φ.vector ha hq hn := by
  have hN : 0 < (n.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.2 hn
  let φC (u : ℝ) : ℂ := φ.toFun u
  let dC (u : ℝ) : ℂ := dφ u
  let ddC (u : ℝ) : ℂ := ddφ u
  have hφC : ContDiff ℝ 1 φC := Complex.ofRealCLM.contDiff.comp φ.smooth
  have hdC : Continuous dC := Complex.continuous_ofReal.comp hdφ
  have hddC : ContDiff ℝ 1 ddC := Complex.ofRealCLM.contDiff.comp hddφ
  have hsC (y : ℝ) (hy : y ∉ Ioo (a/(n.natAbs:ℝ)) (b/(n.natAbs:ℝ))) :
      φC ((n.natAbs:ℝ)*y) = 0 ∧ dC ((n.natAbs:ℝ)*y) = 0 ∧ ddC ((n.natAbs:ℝ)*y) = 0 := by
    obtain ⟨hφ,hd,hdd⟩ := hs ((n.natAbs:ℝ)*y) (fun hc => hy ⟨
      (div_lt_iff₀ hN).2 (by simpa only [mul_comm] using hc.1),
      (lt_div_iff₀ hN).2 (by simpa only [mul_comm] using hc.2)⟩)
    simp only [φC, dC, ddC, hφ, hd, hdd, Complex.ofReal_zero, and_self]
  obtain ⟨U,F,hU,hF,hT⟩ := radialEnergyTest_exact_resolvent hq n
    (div_pos ha hN) (div_le_div_of_nonneg_right hab hN.le) hφC hdC hddC
    (fun u => hasDerivAt_ofReal_comp (h₁ u)) (fun u => hasDerivAt_ofReal_comp (h₂ u)) hsC
  have hΦ : U.spectralVector = φ.vector ha hq hn := by
    apply Subtype.ext
    apply Lp.ext
    exact U.coe_spectralVector_ae.trans (by rw [hU]; exact (φ.vector_ae ha hq hn).symm)
  have hFProfile : φC + poincareRadialOperator φC ddC = fun u => (f.toFun u : ℂ) := by
    funext u
    rw [hf u]
    simp only [Pi.add_apply, poincareRadialOperator, φC, ddC, Complex.ofReal_add,
      Complex.ofReal_sub, Complex.ofReal_mul]
    ring
  have hSource : F.spectralVector = f.vector ha hq hn := by
    apply Subtype.ext
    apply Lp.ext
    exact F.coe_spectralVector_ae.trans (by rw [hF, hFProfile]; exact (f.vector_ae ha hq hn).symm)
  rwa [hSource, hΦ] at hT
end
end H1.ShortC2
end
/- H1S1RadialDilation -/
section
open Filter MeasureTheory Set UpperHalfPlane
namespace H1.ShortC2
noncomputable section
private def RealRadialTest.dilate {a : ℝ} (φ : RealRadialTest a) {Y : ℝ} (hY : 0 < Y) :
    RealRadialTest (a/Y) := by
  refine ⟨fun u => φ.toFun (Y*u)/Real.sqrt Y, ?_, ?_, ?_⟩
  · exact (φ.smooth.comp (contDiff_const.mul contDiff_id)).div_const _
  · intro u hu
    have hl : Y*u < a := by rw [mul_comm]; exact (lt_div_iff₀ hY).1 hu
    simp [φ.zero_below _ hl]
  · obtain ⟨b,hb⟩ := φ.zero_above
    refine ⟨b/Y,fun u hu => ?_⟩
    have h := (div_lt_iff₀ hY).1 hu
    simp [hb _ (by simpa only [mul_comm] using h)]
private theorem RealRadialTest.dilate_apply {a : ℝ} (φ : RealRadialTest a) {Y : ℝ} (hY : 0 < Y) (u : ℝ) :
    (φ.dilate hY).toFun u = φ.toFun (Y*u)/Real.sqrt Y := rfl
private def RealRadialTest.weakenLower {a a' : ℝ} (φ : RealRadialTest a) (h : a' ≤ a) :
    RealRadialTest a' :=
  ⟨φ.toFun,φ.smooth,(fun u hu => φ.zero_below u (hu.trans_le h)),φ.zero_above⟩
@[simp]
private theorem RealRadialTest.weakenLower_apply {a a' : ℝ} (φ : RealRadialTest a) (h : a' ≤ a) (u : ℝ) :
    (φ.weakenLower h).toFun u = φ.toFun u := rfl
@[simp]
private theorem RealRadialTest.weakenLower_vector {a a' : ℝ} (φ : RealRadialTest a) (h : a' ≤ a)
    (ha' : 0 < a') (ha : 0 < a) {q : ℕ} (hq : 0 < q) {n : ℤ} (hn : n ≠ 0) :
    (φ.weakenLower h).vector ha' hq hn = φ.vector ha hq hn := by
  apply Subtype.ext
  apply Lp.ext
  exact ((φ.weakenLower h).vector_ae ha' hq hn).trans (φ.vector_ae ha hq hn).symm
end
end H1.ShortC2
end
/- H1ASpectrumBesselK -/
section
open MeasureTheory Real Set
open scoped Interval
namespace H1Head.Spectrum
private noncomputable def realBesselKIntegrand (α x t : ℝ) : ℝ :=
  exp (-(x * cosh t)) * cosh (α*t)
private noncomputable def realBesselK (α x : ℝ) : ℝ :=
  ∫ t in Ioi 0, realBesselKIntegrand α x t
end H1Head.Spectrum
end
/- H1ASpectrumBesselMoment -/
section
open MeasureTheory Real Set Filter
namespace H1Head.Spectrum
theorem cosh_le_exp_nonneg {t : ℝ} (ht : 0 ≤ t) : cosh t ≤ exp t := by
  rw [Real.cosh_eq]
  have h := Real.exp_le_exp.mpr (show -t ≤ t by linarith)
  linarith
theorem hyperbolicExponentialEnvelope {A β z : ℝ} (hA : 0 < A) (hβ : 0 ≤ β)
    (hz : A ≤ z) (t : ℝ) :
    exp (-(z*cosh t))*exp (β*t) ≤
      exp ((β+1)*(log (2*(β+1)/A)-1))*exp (-t) := by
  have hβ' : 0 < β+1 := by linarith
  let T := log (2*(β+1)/A)
  have hT : exp T = 2*(β+1)/A := exp_log (by positivity)
  have hc : exp t/2 ≤ cosh t := by
    rw [Real.cosh_eq]
    linarith [exp_pos (-t)]
  have hlin : (β+1)*(1+(t-T)) ≤ z*cosh t := calc
    _ ≤ (β+1)*exp (t-T) :=
      mul_le_mul_of_nonneg_left (by simpa only [add_comm] using add_one_le_exp (t-T)) hβ'.le
    _ = A*(exp t/2) := by
      rw [exp_sub,hT]
      field_simp [hA.ne',hβ'.ne']
      <;> ring
    _ ≤ A*cosh t := mul_le_mul_of_nonneg_left hc hA.le
    _ ≤ _ := mul_le_mul_of_nonneg_right hz (cosh_pos _).le
  rw [← exp_add,← exp_add]
  apply exp_le_exp.mpr
  change -(z*cosh t)+β*t ≤ (β+1)*(T-1)+ -t
  linarith
private noncomputable def hyperbolicBesselMoment (g : ℝ → ℝ) (j : ℕ) (z : ℝ) : ℝ :=
  ∫ t in Ioi 0, (-cosh t)^j*exp (-(z*cosh t))*g t
theorem norm_hyperbolicBesselMoment_integrand_le {g : ℝ → ℝ} {A β z t : ℝ}
    (hA : 0 < A) (hβ : 0 ≤ β) (hz : A ≤ z) (ht : 0 ≤ t) (hgt : ‖g t‖ ≤ exp (β*t))
    (j : ℕ) :
    ‖(-cosh t)^j*exp (-(z*cosh t))*g t‖ ≤
      exp ((j+β+1)*(log (2*(j+β+1)/A)-1))*exp (-t) := by
  have hc : ‖-cosh t‖ ≤ exp t := by
    rw [norm_neg,Real.norm_eq_abs,abs_of_nonneg (cosh_pos t).le]
    exact cosh_le_exp_nonneg ht
  simp only [norm_mul,norm_pow,Real.norm_eq_abs (exp (-(z*cosh t))),
    abs_of_pos (exp_pos (-(z*cosh t)))]
  calc
    _ ≤ (exp t)^j*exp (-(z*cosh t))*exp (β*t) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hc j)
        (exp_pos _).le) hgt (norm_nonneg _) (by positivity)
    _ = exp (-(z*cosh t))*exp ((j+β)*t) := by
      rw [← Real.exp_nat_mul]
      rw [show ((j : ℝ)+β)*t = (j : ℝ)*t+β*t by ring,exp_add]
      ring
    _ ≤ _ := hyperbolicExponentialEnvelope hA (by positivity) hz t
theorem hyperbolicBesselMoment_integrable {g : ℝ → ℝ} {β z : ℝ}
    (hg : Measurable g) (hβ : 0 ≤ β) (hgb : ∀ t ≥ 0, ‖g t‖ ≤ exp (β*t))
    (hz : 0 < z) (j : ℕ) :
    IntegrableOn (fun t => (-cosh t)^j*exp (-(z*cosh t))*g t) (Ioi 0) := by
  let C := exp ((j+β+1)*(log (2*(j+β+1)/z)-1))
  have hdom : IntegrableOn (fun t => C*exp (-t)) (Ioi (0 : ℝ)) := by
    simpa only [IntegrableOn,neg_one_mul] using
      (integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0).const_mul C
  have hcont : Continuous (fun t => (-cosh t)^j*exp (-(z*cosh t))) := by fun_prop
  refine hdom.mono' (hcont.measurable.mul hg).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with t ht
  exact norm_hyperbolicBesselMoment_integrand_le hz hβ le_rfl ht.le (hgb _ ht.le) j
theorem hyperbolicBesselMoment_hasDerivAt {g : ℝ → ℝ} {β z : ℝ}
    (hg : Measurable g) (hβ : 0 ≤ β) (hgb : ∀ t ≥ 0, ‖g t‖ ≤ exp (β*t))
    (hz : 0 < z) (j : ℕ) :
    HasDerivAt (hyperbolicBesselMoment g j) (hyperbolicBesselMoment g (j+1) z) z := by
  let F (x t : ℝ) := (-cosh t)^j*exp (-(x*cosh t))*g t
  let G (x t : ℝ) := (-cosh t)^(j+1)*exp (-(x*cosh t))*g t
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hm (x : ℝ) : AEStronglyMeasurable (F x) μ := by
    have hc : Continuous (fun t => (-cosh t)^j*exp (-(x*cosh t))) := by fun_prop
    exact (hc.measurable.mul hg).aestronglyMeasurable
  have hm' : AEStronglyMeasurable (G z) μ := by
    have hc : Continuous (fun t => (-cosh t)^(j+1)*exp (-(z*cosh t))) := by fun_prop
    exact (hc.measurable.mul hg).aestronglyMeasurable
  let C := exp ((j+1+β+1)*(log (2*(j+1+β+1)/(z/2))-1))
  have hdom : Integrable (fun t => C*exp (-t)) μ := by
    simpa only [neg_one_mul] using
      (integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0).const_mul C
  have hb : ∀ᵐ t ∂μ, ∀ x ∈ Ioi (z/2), ‖G x t‖ ≤ C*exp (-t) := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with t ht x hx
    simpa only [G,C,Nat.cast_add,Nat.cast_one] using
      norm_hyperbolicBesselMoment_integrand_le (show 0 < z/2 by positivity) hβ hx.le ht.le
        (hgb t ht.le) (j+1)
  have hd (x t : ℝ) : HasDerivAt (F · t) (G x t) x := by
    have h := ((((hasDerivAt_id x).mul_const (cosh t)).neg.exp).const_mul
      ((-cosh t)^j)).mul_const (g t)
    simpa only [F,G,id_eq,Function.comp_def,Pi.neg_apply,one_mul,pow_succ,mul_assoc,mul_left_comm,mul_comm]
      using h
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioi_mem_nhds (show z/2 < z by linarith))
    (Eventually.of_forall hm) (hyperbolicBesselMoment_integrable hg hβ hgb hz j)
    hm' hb hdom (Eventually.of_forall (fun t x _ => hd x t))).2
end H1Head.Spectrum
end
/- H1CShortC2BesselK -/
section
open Filter MeasureTheory Set
namespace H1.ShortC2
private noncomputable def besselKIntegrand (τ x v : ℝ) : ℝ :=
  Real.exp (-x*Real.cosh v)*Real.cosh (τ*v)
private noncomputable def besselKReal (τ x : ℝ) : ℝ :=
  ∫ v in Ioi 0, besselKIntegrand τ x v
theorem cosh_le_exp_of_nonneg_part2 {v : ℝ} (hv : 0 ≤ v) :
    Real.cosh v ≤ Real.exp v := by
  rw [Real.cosh_eq]
  linarith [(Real.exp_le_exp).2 (show -v ≤ v by linarith)]
theorem exp_div_two_le_cosh (v : ℝ) : Real.exp v / 2 ≤ Real.cosh v := by
  rw [Real.cosh_eq]
  linarith [Real.exp_pos (-v)]
theorem continuous_besselKIntegrand (τ x : ℝ) : Continuous (besselKIntegrand τ x) := by
  unfold besselKIntegrand
  fun_prop
theorem besselKIntegrand_nonneg (τ x v : ℝ) : 0 ≤ besselKIntegrand τ x v := by
  exact mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le
theorem integrableOn_besselKIntegrand {τ x : ℝ} (hτ : 0 ≤ τ) (hx : 0 < x) :
    IntegrableOn (besselKIntegrand τ x) (Ioi 0) := by
  have hlim : ∀ᶠ v : ℝ in atTop, 2*(τ+1)/x < Real.exp v/v := by
    simpa only [pow_one] using (Real.tendsto_exp_div_pow_atTop 1).eventually
      (eventually_gt_atTop (2*(τ+1)/x))
  obtain ⟨V, hV⟩ := eventually_atTop.1 hlim
  let B := max 1 V
  have hB : 0 ≤ B := zero_le_one.trans (le_max_left _ _)
  have htail : IntegrableOn (besselKIntegrand τ x) (Ioi B) := by
    apply (integrableOn_exp_neg_Ioi B).mono'
      (continuous_besselKIntegrand τ x).aestronglyMeasurable
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall fun v hv => by
      have hvpos : 0 < v := hB.trans_lt hv
      have hvV : V ≤ v := (le_max_right _ _).trans hv.le
      have hE := (lt_div_iff₀ hvpos).1 (hV v hvV)
      have hE' : 2*(τ+1)*v < Real.exp v*x := by
        have hcancel : (2*(τ+1)/x)*v*x = 2*(τ+1)*v := calc
          _ = ((2*(τ+1)/x)*x)*v := by ring
          _ = _ := by rw [div_mul_cancel₀ _ hx.ne']
        simpa only [hcancel] using mul_lt_mul_of_pos_right hE hx
      have hcosh : (τ+1)*v ≤ x*Real.cosh v := by
        have hh := mul_le_mul_of_nonneg_left (exp_div_two_le_cosh v) hx.le
        linarith
      rw [Real.norm_of_nonneg (besselKIntegrand_nonneg τ x v)]
      unfold besselKIntegrand
      calc
        _ ≤ Real.exp (-x*Real.cosh v) * Real.exp (τ*v) :=
          mul_le_mul_of_nonneg_left (cosh_le_exp_of_nonneg_part2 (mul_nonneg hτ hvpos.le))
            (Real.exp_pos _).le
        _ = Real.exp (-x*Real.cosh v + τ*v) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (-v) := (Real.exp_le_exp).2 (by linarith)
  have hhead : IntegrableOn (besselKIntegrand τ x) (Ioc 0 B) :=
    ((continuous_besselKIntegrand τ x).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hunion : Ioc 0 B ∪ Ioi B = Ioi 0 := by
    ext v
    constructor
    · rintro (hv | hv)
      · exact hv.1
      · exact hB.trans_lt hv
    · intro hv
      by_cases h : v ≤ B
      · exact Or.inl ⟨hv, h⟩
      · exact Or.inr (lt_of_not_ge h)
  rw [← hunion, integrableOn_union]
  exact ⟨hhead, htail⟩
theorem besselKReal_scaled_lower {τ A Y : ℝ} (hτ : 0 ≤ τ) (hA : 0 < A) (hY : 1 ≤ Y) :
    Real.exp (-A*Real.exp 1)/2 * Y^τ ≤ besselKReal τ (A/Y) := by
  have hYpos : 0 < Y := one_pos.trans_le hY
  have hu : 0 ≤ Real.log Y := Real.log_nonneg hY
  have hside : Real.log Y ≤ Real.log Y+1 := by linarith
  have hInt := integrableOn_besselKIntegrand hτ (div_pos hA hYpos)
  have hfconst : ∀ v ∈ Icc (Real.log Y) (Real.log Y+1),
      Real.exp (-A*Real.exp 1)/2 * Y^τ ≤ besselKIntegrand τ (A/Y) v := by
    intro v hv
    have hv0 : 0 ≤ v := hu.trans hv.1
    have hvE : Real.exp v ≤ Y*Real.exp 1 := by
      simpa only [Real.exp_add, Real.exp_log hYpos] using (Real.exp_le_exp).2 hv.2
    have hcosh : A/Y*Real.cosh v ≤ A*Real.exp 1 := calc
      _ ≤ A/Y * Real.exp v :=
        mul_le_mul_of_nonneg_left (cosh_le_exp_of_nonneg_part2 hv0) (div_pos hA hYpos).le
      _ ≤ A/Y * (Y*Real.exp 1) :=
        mul_le_mul_of_nonneg_left hvE (div_pos hA hYpos).le
      _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ hYpos.ne']
    have he : Real.exp (-A*Real.exp 1) ≤ Real.exp (-(A/Y)*Real.cosh v) :=
      (Real.exp_le_exp).2 (by linarith)
    have hp : Y^τ/2 ≤ Real.cosh (τ*v) := by
      rw [Real.rpow_def_of_pos hYpos]
      exact (div_le_div_of_nonneg_right ((Real.exp_le_exp).2 (by
        rw [mul_comm (Real.log Y) τ]
        exact mul_le_mul_of_nonneg_left hv.1 hτ)) (by positivity)).trans
        (exp_div_two_le_cosh _)
    unfold besselKIntegrand
    calc
      _ = Real.exp (-A*Real.exp 1) * (Y^τ/2) := by ring
      _ ≤ _ := mul_le_mul he hp (by positivity) (Real.exp_pos _).le
  calc
    _ = ∫ _v in Real.log Y..(Real.log Y+1), Real.exp (-A*Real.exp 1)/2 * Y^τ := by
      rw [intervalIntegral.integral_const, add_sub_cancel_left, one_smul]
    _ ≤ ∫ v in Real.log Y..(Real.log Y+1), besselKIntegrand τ (A/Y) v :=
      intervalIntegral.integral_mono_on hside (continuous_const.intervalIntegrable _ _)
        ((continuous_besselKIntegrand τ (A/Y)).intervalIntegrable _ _) hfconst
    _ ≤ besselKReal τ (A/Y) := by
      rw [intervalIntegral.integral_of_le hside, besselKReal]
      apply setIntegral_mono_set hInt
      · exact Eventually.of_forall (besselKIntegrand_nonneg τ (A/Y))
      · exact Eventually.of_forall fun v hv => hu.trans_lt hv.1
end H1.ShortC2
end
/- H1S1BesselPositivity -/
section
open Filter MeasureTheory Real Set
namespace H1Spectrum
noncomputable section
open H1Head.Spectrum
private def besselKImag (t z : ℝ) : ℝ := ∫ u in Ioi 0, exp (-(z*cosh u))*cos (t*u)
theorem self_le_exp_nonneg (u : ℝ) : u ≤ exp u := by linarith [Real.add_one_le_exp u]
theorem besselWeight_integrable {z : ℝ} (hz : 0 < z) {g : ℝ → ℝ}
    (hg : Measurable g) (hb : ∀ u ≥ 0, ‖g u‖ ≤ exp (2*u)) :
    IntegrableOn (fun u => exp (-(z*cosh u))*g u) (Ioi 0) := by
  simpa only [pow_zero, one_mul] using
    (hyperbolicBesselMoment_integrable hg (by norm_num : (0:ℝ) ≤ 2) hb hz 0)
theorem besselWeight_integrable_zero {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun u => exp (-(z*cosh u))) (Ioi 0) := by
  simpa only [mul_one] using besselWeight_integrable hz (g := fun _ => 1) measurable_const (fun u hu => by
    rw [norm_one, Real.one_le_exp_iff]; positivity)
theorem besselWeight_integrable_sq {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun u => exp (-(z*cosh u))*u^2) (Ioi 0) :=
  besselWeight_integrable hz (by fun_prop) (fun u hu => by
    rw [norm_pow, Real.norm_eq_abs, abs_of_nonneg hu, show (2:ℝ)*u = (2:ℕ)*u by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ hu (self_le_exp_nonneg u) 2)
theorem bessel_second_moment_le {z : ℝ} (hz : 0 < z) :
    (∫ u in Ioi 0, exp (-(z*cosh u))*u^2) ≤ realBesselK 0 z / z := by
  let w (u : ℝ) := exp (-(z*cosh u))
  have hw (u : ℝ) : 0 < w u := exp_pos _
  have hi0 : IntegrableOn w (Ioi 0) := besselWeight_integrable_zero hz
  have hi2 : IntegrableOn (fun u => w u*u^2) (Ioi 0) := besselWeight_integrable_sq hz
  have hish : IntegrableOn (fun u => w u*(u*sinh u)) (Ioi 0) := besselWeight_integrable hz (by fun_prop)
    (fun u hu => by
      have hsh : 0 ≤ sinh u := hu.trans (Real.self_le_sinh_iff.2 hu)
      have hsh' : sinh u ≤ exp u := by rw [Real.sinh_eq]; linarith [exp_pos u, exp_pos (-u)]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hu hsh), two_mul, exp_add]
      exact mul_le_mul (self_le_exp_nonneg u) hsh' hsh (by positivity))
  let F (u : ℝ) := u*w u
  let G (u : ℝ) := w u - z*(w u*(u*sinh u))
  have hd (u : ℝ) : HasDerivAt F (G u) u := by
    have hw' : HasDerivAt w (w u * (-(z*sinh u))) u :=
      (((Real.hasDerivAt_cosh u).const_mul z).neg.exp)
    have h := (hasDerivAt_id u).mul hw'
    change HasDerivAt F (1*w u + u*(w u * (-(z*sinh u)))) u at h
    have he : 1*w u + u*(w u * (-(z*sinh u))) = G u := by dsimp [G]; ring
    exact he ▸ h
  have hGi : IntegrableOn G (Ioi 0) := hi0.sub (hish.const_mul z)
  have ht : Tendsto F atTop (nhds 0) := by
    let C := exp ((1+1)*(log (2*(1+1)/z)-1))
    apply squeeze_zero_norm'
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
      calc
        ‖F u‖ = u*w u := Real.norm_of_nonneg (mul_nonneg hu (hw u).le)
        _ ≤ w u*exp (1*u) := by rw [one_mul, mul_comm (w u)]; gcongr; exact self_le_exp_nonneg u
        _ ≤ C*exp (-u) := hyperbolicExponentialEnvelope hz zero_le_one le_rfl u
    · simpa only [Function.comp_def, mul_zero] using
        tendsto_const_nhds.mul (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot :
          Tendsto (fun u : ℝ => exp (-u)) atTop (nhds 0))
  have hi := integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ => hd u) hGi ht
  have hmass : ∫ u in Ioi 0, w u = realBesselK 0 z := by
    simp only [w, realBesselK, realBesselKIntegrand, zero_mul, Real.cosh_zero, mul_one]
  have hshMass : (∫ u in Ioi 0, w u*(u*sinh u)) = realBesselK 0 z / z := by
    change (∫ u in Ioi 0, w u - z*(w u*(u*sinh u))) = 0-F 0 at hi
    rw [integral_sub hi0 (hish.const_mul z), integral_const_mul, hmass, show F 0 = 0 from zero_mul _] at hi
    apply (eq_div_iff hz.ne').2
    linarith
  rw [← hshMass]
  refine setIntegral_mono_on hi2 hish measurableSet_Ioi fun u hu => ?_
  apply mul_le_mul_of_nonneg_left _ (hw u).le
  exact (pow_two u).le.trans (mul_le_mul_of_nonneg_left (Real.self_le_sinh_iff.2 hu.le) hu.le)
theorem cos_quadratic_lower (v : ℝ) : 1-v^2/2 ≤ cos v := by
  have hsin : |sin (v/2)| ≤ |v/2| := Real.abs_sin_le_abs
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hsin 2
  rw [sq_abs, sq_abs] at hsq
  have hcos := Real.cos_two_mul (v/2)
  rw [show 2*(v/2) = v by ring] at hcos
  nlinarith [Real.sin_sq_add_cos_sq (v/2)]
theorem besselKImag_ge_realBesselK_zero (t : ℝ) {z : ℝ} (hz : 0 < z) :
    (1-t^2/(2*z))*realBesselK 0 z ≤ besselKImag t z := by
  let w (u : ℝ) := exp (-(z*cosh u))
  have hi0 : IntegrableOn w (Ioi 0) := besselWeight_integrable_zero hz
  have hi2 : IntegrableOn (fun u => w u*u^2) (Ioi 0) := besselWeight_integrable_sq hz
  have hcos : IntegrableOn (fun u => w u*cos (t*u)) (Ioi 0) := besselWeight_integrable hz (by fun_prop)
    (fun u hu => (by simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one (t*u) : ‖cos (t*u)‖ ≤ 1).trans
      (Real.one_le_exp (by positivity)))
  have hmass : ∫ u in Ioi 0, w u = realBesselK 0 z := by
    simp only [w, realBesselK, realBesselKIntegrand, zero_mul, Real.cosh_zero, mul_one]
  have hs := bessel_second_moment_le hz
  calc
    _ = realBesselK 0 z - (t^2/2)*(realBesselK 0 z/z) := by ring
    _ ≤ realBesselK 0 z - (t^2/2)*(∫ u in Ioi 0, w u*u^2) :=
      sub_le_sub_left (mul_le_mul_of_nonneg_left hs (by positivity)) _
    _ = ∫ u in Ioi 0, w u - (t^2/2)*(w u*u^2) := by
      rw [integral_sub hi0 (hi2.const_mul (t^2/2)), integral_const_mul, hmass]
    _ ≤ besselKImag t z := by
      refine setIntegral_mono_on (hi0.sub (hi2.const_mul (t^2/2))) hcos measurableSet_Ioi fun u _ => ?_
      calc
        _ = w u*(1-(t*u)^2/2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (cos_quadratic_lower (t*u)) (exp_pos _).le
theorem besselKImag_pos_of_sq_le {t z : ℝ} (hz : 0 < z) (h : t^2 ≤ z) :
    0 < besselKImag t z := by
  have hreal : realBesselK 0 z = H1.ShortC2.besselKReal 0 z := by
    unfold realBesselK H1.ShortC2.besselKReal
    apply integral_congr_ae
    apply Eventually.of_forall
    intro u
    change exp (-(z*cosh u))*cosh (0*u) = exp (-z*cosh u)*cosh (0*u)
    rw [neg_mul]
  have hpos : 0 < realBesselK 0 z := by
    rw [hreal]
    have hlow := H1.ShortC2.besselKReal_scaled_lower (τ := 0) (A := z) (Y := 1) le_rfl hz le_rfl
    simp only [div_one, Real.one_rpow, mul_one] at hlow
    exact (div_pos (Real.exp_pos (-z*Real.exp 1)) (by norm_num)).trans_le hlow
  apply (mul_pos _ hpos).trans_le (besselKImag_ge_realBesselK_zero t hz)
  have hhalf : t^2/(2*z) ≤ 1/2 := (div_le_iff₀ (by positivity)).2 (by nlinarith)
  linarith
end
end H1Spectrum
end
/- H1S1BesselTail -/
section
open Filter MeasureTheory Real Set Topology
namespace H1Spectrum
open H1Head.Spectrum
theorem cosh_le_exp_abs (x : ℝ) : cosh x ≤ exp |x| := by
  rw [Real.cosh_eq]
  linarith [exp_le_exp.mpr (le_abs_self x), exp_le_exp.mpr (neg_le_abs x)]
theorem integrable_exp_decayOn (C : ℝ) :
    IntegrableOn (fun t => C * exp (-t)) (Ioi (0:ℝ)) := by
  simpa only [IntegrableOn, neg_one_mul] using
    (integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0).const_mul C
theorem cosh_order_norm_bound {τ B t : ℝ} (hτ : |τ| ≤ B) (ht : 0 ≤ t) :
    ‖cosh (τ*t)‖ ≤ exp (B*t) := by
  rw [Real.norm_of_nonneg (cosh_pos _).le]
  refine (cosh_le_exp_abs _).trans (exp_le_exp.mpr ?_)
  rw [abs_mul, abs_of_nonneg ht]
  exact mul_le_mul_of_nonneg_right hτ ht
theorem hyperbolicBesselMoment_high_bound (j : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ C > 0, ∀ {g : ℝ → ℝ}, Measurable g → (∀ t ≥ 0, ‖g t‖ ≤ exp (β*t)) →
      ∀ z ≥ 1, ‖hyperbolicBesselMoment g j z‖ ≤ C * exp (-z) := by
  let C₀ := exp ((j+β+1)*(log (2*(j+β+1)/1)-1))
  refine ⟨exp 1*C₀, by positivity, ?_⟩
  intro g hg hb z hz
  have hf := hyperbolicBesselMoment_integrable hg hβ hb (zero_lt_one.trans_le hz) j
  have hE (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) :
      ‖(-cosh t)^j*exp (-(z*cosh t))*g t‖ ≤ (exp 1*C₀*exp (-z))*exp (-t) := by
    have ht' : 0 ≤ t := ht.le
    have hc : ‖-cosh t‖ ≤ exp t := by
      rw [norm_neg, Real.norm_of_nonneg (cosh_pos _).le]
      simpa only [abs_of_nonneg ht'] using cosh_le_exp_abs t
    have hcosh : 1 ≤ cosh t := by
      rw [Real.cosh_eq]
      linarith [Real.add_one_le_exp t, Real.add_one_le_exp (-t)]
    have hZ : -(z*cosh t) ≤ -z+1-(1*cosh t) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hcosh)]
    calc
      _ ≤ exp (-(z*cosh t))*exp ((j+β)*t) := by
        simp only [norm_mul, norm_pow, Real.norm_of_nonneg (exp_pos (-(z*cosh t))).le]
        rw [add_mul, exp_add, exp_nat_mul]
        calc
          _ ≤ exp t ^ j * exp (-(z*cosh t)) * exp (β*t) :=
            mul_le_mul (mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg _) hc j) (exp_pos _).le) (hb t ht')
              (norm_nonneg _) (by positivity)
          _ = _ := by ring
      _ ≤ exp (-z+1)*(exp (-(1*cosh t))*exp ((j+β)*t)) := by
        rw [← mul_assoc, ← exp_add (-z+1)]
        exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr hZ) (exp_pos _).le
      _ ≤ exp (-z+1)*(C₀*exp (-t)) := mul_le_mul_of_nonneg_left
        (hyperbolicExponentialEnvelope (by norm_num) (by positivity) le_rfl t) (exp_pos _).le
      _ = _ := by rw [exp_add]; ring
  calc
    ‖hyperbolicBesselMoment g j z‖ ≤ ∫ t in Ioi 0, ‖(-cosh t)^j*exp (-(z*cosh t))*g t‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi 0, (exp 1*C₀*exp (-z))*exp (-t) :=
      setIntegral_mono_on hf.norm (integrable_exp_decayOn _) measurableSet_Ioi hE
    _ = _ := by rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
theorem continuousAt_realBesselK {p : ℝ × ℝ} (hp : 0 < p.2) :
    ContinuousAt (fun x : ℝ × ℝ => realBesselK x.1 x.2) p := by
  let A := p.2/2
  let B := |p.1|+1
  let C := exp ((B+1)*(log (2*(B+1)/A)-1))
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hnear₁ : ∀ᶠ x : ℝ × ℝ in 𝓝 p, |x.1| < B :=
    continuous_fst.abs.continuousAt (Iio_mem_nhds (by dsimp [B]; linarith))
  have hnear₂ : ∀ᶠ x : ℝ × ℝ in 𝓝 p, A < x.2 :=
    continuous_snd.continuousAt (Ioi_mem_nhds (by dsimp [A]; linarith))
  unfold ContinuousAt realBesselK
  refine tendsto_integral_filter_of_dominated_convergence (fun t => C*exp (-t))
    (Eventually.of_forall fun x => ?_) ?_ (integrable_exp_decayOn C) ?_
  · exact (show Continuous (realBesselKIntegrand x.1 x.2) by
      unfold realBesselKIntegrand; fun_prop).aestronglyMeasurable
  · filter_upwards [hnear₁, hnear₂] with x hx₁ hx₂
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    rw [realBesselKIntegrand, norm_mul, Real.norm_of_nonneg (exp_pos (-(x.2*cosh t))).le]
    exact (mul_le_mul_of_nonneg_left (cosh_order_norm_bound hx₁.le ht.le) (exp_pos _).le).trans
      (hyperbolicExponentialEnvelope hA hB hx₂.le t)
  · exact Eventually.of_forall fun t => (show Continuous (fun x : ℝ × ℝ =>
        realBesselKIntegrand x.1 x.2 t) by unfold realBesselKIntegrand; fun_prop).continuousAt
theorem realBesselK_pos {τ z : ℝ} (hτ : 0 ≤ τ) (hz : 0 < z) : 0 < realBesselK τ z := by
  have heq : realBesselK τ z = H1.ShortC2.besselKReal τ z := by
    unfold realBesselK H1.ShortC2.besselKReal
    apply integral_congr_ae
    exact Eventually.of_forall fun u => by
      change exp (-(z*cosh u))*cosh (τ*u) = exp (-z*cosh u)*cosh (τ*u)
      rw [neg_mul]
  rw [heq]
  have hl := H1.ShortC2.besselKReal_scaled_lower (A := z) (Y := 1) hτ hz le_rfl
  simp only [div_one, Real.one_rpow, mul_one] at hl
  exact (div_pos (exp_pos _) (by norm_num)).trans_le hl
theorem realBesselK_eq_moment (τ : ℝ) :
    realBesselK τ = hyperbolicBesselMoment (fun t => cosh (τ*t)) 0 := by
  funext z
  simp only [realBesselK, realBesselKIntegrand, hyperbolicBesselMoment, pow_zero, one_mul]
end H1Spectrum
end
/- H1ASpectrumBesselODE -/
section
open MeasureTheory Real Set Filter
namespace H1Head.Spectrum
theorem abs_sinh_le_cosh_real (t : ℝ) : |sinh t| ≤ cosh t := by
  rw [Real.sinh_eq,Real.cosh_eq]
  apply abs_le.mpr
  constructor <;> linarith [exp_pos t,exp_pos (-t)]
theorem hyperbolicBesselMoment_ode {g g' : ℝ → ℝ} {β B σ z : ℝ}
    (hβ : 0 ≤ β) (hB : 0 ≤ B) (hz : 0 < z)
    (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : ∀ t, HasDerivAt g' (σ*g t) t)
    (hg₀ : g' 0 = 0) (hb : ∀ t ≥ 0, ‖g t‖ ≤ exp (β*t))
    (hb' : ∀ t ≥ 0, ‖g' t‖ ≤ B*exp (β*t)) :
    z^2*hyperbolicBesselMoment g 2 z + z*hyperbolicBesselMoment g 1 z -
      (z^2+σ)*hyperbolicBesselMoment g 0 z = 0 := by
  let e (t : ℝ) := exp (-(z*cosh t))
  let P (t : ℝ) := e t*((-z)*sinh t*g t-g' t)
  let f (j : ℕ) (t : ℝ) := (-cosh t)^j*e t*g t
  let Q (t : ℝ) := z^2*f 2 t+z*f 1 t-(z^2+σ)*f 0 t
  have hP (t : ℝ) : HasDerivAt P (Q t) t := by
    have h := (((Real.hasDerivAt_cosh t).const_mul z).neg.exp).mul
      ((((Real.hasDerivAt_sinh t).const_mul (-z)).mul (hg t)).sub (hg' t))
    convert h using 1 <;> try rfl
    dsimp [Q,f,e]
    linear_combination z^2*exp (-(z*cosh t))*g t*(Real.cosh_sq_sub_sinh_sq t)
  have hgcts : Continuous g := continuous_iff_continuousAt.mpr (fun t => (hg t).continuousAt)
  have hfi (j : ℕ) : IntegrableOn (f j) (Ioi 0) :=
    hyperbolicBesselMoment_integrable hgcts.measurable hβ hb hz j
  have hQi : IntegrableOn Q (Ioi 0) :=
    (((hfi 2).const_mul (z^2)).add ((hfi 1).const_mul z)).sub ((hfi 0).const_mul (z^2+σ))
  let C := exp (((β+1)+1)*(log (2*((β+1)+1)/z)-1))
  have hdec (t : ℝ) (ht : 0 ≤ t) : ‖P t‖ ≤ ((z+B)*C)*exp (-t) := by
    have hcosh : cosh t ≤ exp t := by
      rw [Real.cosh_eq]
      linarith [Real.exp_le_exp.mpr (show -t ≤ t by linarith)]
    have hsh : ‖sinh t‖ ≤ exp t := by
      rw [Real.norm_eq_abs]
      exact (abs_sinh_le_cosh_real t).trans hcosh
    have hex : exp (β*t) ≤ exp ((β+1)*t) := exp_le_exp.mpr (by linarith)
    have hfirst : ‖(-z)*sinh t*g t‖ ≤ z*exp ((β+1)*t) := by
      simp only [norm_mul,norm_neg,Real.norm_eq_abs z,abs_of_pos hz]
      calc
        _ ≤ (z*exp t)*exp (β*t) := mul_le_mul
          (mul_le_mul_of_nonneg_left hsh hz.le) (hb t ht) (norm_nonneg _)
          (mul_nonneg hz.le (exp_pos _).le)
        _ = _ := by rw [show (β+1)*t = t+β*t by ring,exp_add,mul_assoc]
    have hsecond : ‖g' t‖ ≤ B*exp ((β+1)*t) :=
      (hb' t ht).trans (mul_le_mul_of_nonneg_left hex hB)
    have hW : e t*exp ((β+1)*t) ≤ C*exp (-t) :=
      hyperbolicExponentialEnvelope hz (by linarith) le_rfl t
    have he : 0 ≤ e t := (exp_pos _).le
    simp only [P,norm_mul,Real.norm_of_nonneg he]
    calc
      _ ≤ e t*(‖(-z)*sinh t*g t‖+‖g' t‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (exp_pos _).le
      _ ≤ e t*(z*exp ((β+1)*t)+B*exp ((β+1)*t)) :=
        mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) (exp_pos _).le
      _ = (z+B)*(e t*exp ((β+1)*t)) := by ring
      _ ≤ (z+B)*(C*exp (-t)) := mul_le_mul_of_nonneg_left hW (by linarith)
      _ = _ := by ring
  have htend : Tendsto P atTop (nhds 0) := by
    apply squeeze_zero_norm'
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact hdec t ht
    · simpa only [Function.comp_def,mul_zero] using
        tendsto_const_nhds.mul (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot :
          Tendsto (fun t : ℝ => exp (-t)) atTop (nhds 0))
  have hi := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hP t) hQi htend
  have hP₀ : P 0 = 0 := by simp [P,hg₀]
  rw [hP₀,sub_self] at hi
  have hsplit : (∫ t in Ioi (0:ℝ), Q t) =
      (∫ t in Ioi (0:ℝ), z^2*f 2 t+z*f 1 t) - (∫ t in Ioi (0:ℝ), (z^2+σ)*f 0 t) :=
    integral_sub (((hfi 2).const_mul (z^2)).add ((hfi 1).const_mul z)) ((hfi 0).const_mul (z^2+σ))
  have hadd : (∫ t in Ioi (0:ℝ), z^2*f 2 t+z*f 1 t) =
      (∫ t in Ioi (0:ℝ), z^2*f 2 t) + (∫ t in Ioi (0:ℝ), z*f 1 t) :=
    integral_add ((hfi 2).const_mul (z^2)) ((hfi 1).const_mul z)
  rw [hsplit, hadd, integral_const_mul, integral_const_mul, integral_const_mul] at hi
  exact hi
theorem realBesselK_hasDerivAt {α z : ℝ} (hα : 0 ≤ α) (hz : 0 < z) :
    HasDerivAt (realBesselK α) (hyperbolicBesselMoment (fun t => cosh (α*t)) 1 z) z := by
  have hcosh (t : ℝ) (ht : 0 ≤ t) : ‖cosh (α*t)‖ ≤ exp (α*t) := by
    rw [Real.norm_eq_abs,abs_of_nonneg (cosh_pos _).le,Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (show -(α*t) ≤ α*t by nlinarith)]
  have h := hyperbolicBesselMoment_hasDerivAt (g := fun t => cosh (α*t))
    (continuous_cosh.comp (continuous_const.mul continuous_id)).measurable hα hcosh hz 0
  have he : hyperbolicBesselMoment (fun t => cosh (α*t)) 0 = realBesselK α := by
    funext y
    simp [hyperbolicBesselMoment,realBesselK,realBesselKIntegrand]
  rwa [he] at h
theorem realBesselK_ode {α z : ℝ} (hα : 0 ≤ α) (hz : 0 < z) :
    z^2*hyperbolicBesselMoment (fun t => cosh (α*t)) 2 z +
      z*hyperbolicBesselMoment (fun t => cosh (α*t)) 1 z -
      (z^2+α^2)*realBesselK α z = 0 := by
  let g (t : ℝ) := cosh (α*t)
  let g' (t : ℝ) := α*sinh (α*t)
  have hg (t : ℝ) : HasDerivAt g (g' t) t := by
    simpa only [g,g',id_eq,mul_one,mul_comm] using (((hasDerivAt_id t).const_mul α).cosh)
  have hg' (t : ℝ) : HasDerivAt g' (α^2*g t) t := by
    have h := (((hasDerivAt_id t).const_mul α).sinh).const_mul α
    simpa only [g,g',id_eq,mul_one,pow_two,mul_assoc,mul_left_comm,mul_comm] using h
  have hcosh (t : ℝ) (ht : 0 ≤ t) : ‖g t‖ ≤ exp (α*t) := by
    change ‖cosh (α*t)‖ ≤ _
    rw [Real.norm_of_nonneg (cosh_pos _).le,Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (show -(α*t) ≤ α*t by nlinarith)]
  have hsinh (t : ℝ) (ht : 0 ≤ t) : ‖g' t‖ ≤ α*exp (α*t) := by
    simp only [g',norm_mul,Real.norm_eq_abs α,abs_of_nonneg hα,Real.norm_eq_abs (sinh _)]
    exact mul_le_mul_of_nonneg_left ((abs_sinh_le_cosh_real (α*t)).trans
      (by simpa [g,Real.norm_eq_abs,abs_of_nonneg (cosh_pos _).le] using hcosh t ht)) hα
  simpa [g,hyperbolicBesselMoment,realBesselK,realBesselKIntegrand] using
    hyperbolicBesselMoment_ode hα hα hz hg hg' (by simp [g']) hcosh hsinh
end H1Head.Spectrum
end
/- H1AWuRealKSmall -/
section
open Filter MeasureTheory Real Set
open scoped Interval Topology
namespace H1AWu
private noncomputable def ordinaryKIntegrand (t x u : ℝ) : ℝ :=
  exp (-(x*cosh u)) * cos (2*t*u)
private noncomputable def ordinaryK (t x : ℝ) : ℝ :=
  ∫ u in Ioi 0, ordinaryKIntegrand t x u
end H1AWu
end
/- H1ASpectrumWhittakerODE -/
section
open Real
namespace H1Head.Spectrum
private noncomputable def radialBesselSolution (K : ℝ → ℝ) (a u : ℝ) : ℝ := √u*K (a*u)
private noncomputable def radialBesselFirst (K K' : ℝ → ℝ) (a u : ℝ) : ℝ :=
  (2*√u)⁻¹*K (a*u) + a*√u*K' (a*u)
private noncomputable def radialBesselSecond (K K' K'' : ℝ → ℝ) (a u : ℝ) : ℝ :=
  -K (a*u)/(4*(√u)^3) + a/√u*K' (a*u) + a^2*√u*K'' (a*u)
theorem radialBessel_solution_ode {K K' K'' : ℝ → ℝ} {a u σ : ℝ}
    (ha : 0 < a) (hu : 0 < u)
    (h₁ : ∀ z > 0, HasDerivAt K (K' z) z) (h₂ : ∀ z > 0, HasDerivAt K' (K'' z) z)
    (heq : ∀ z > 0, z^2*K'' z+z*K' z-(z^2+σ)*K z=0) :
    HasDerivAt (radialBesselSolution K a) (radialBesselFirst K K' a u) u ∧
      HasDerivAt (radialBesselFirst K K' a) (radialBesselSecond K K' K'' a u) u ∧
      -u^2*radialBesselSecond K K' K'' a u+(a*u)^2*radialBesselSolution K a u
        = (1/4-σ)*radialBesselSolution K a u := by
  have hs := Real.hasDerivAt_sqrt hu.ne'
  have hs₀ := (sqrt_pos.2 hu).ne'
  have hz : 0 < a*u := mul_pos ha hu
  have harg := (hasDerivAt_id u).const_mul a
  have hk := (h₁ (a*u) hz).comp u harg
  have hk' := (h₂ (a*u) hz).comp u harg
  have hi : HasDerivAt (fun v => (2*√v)⁻¹) (-(1/(4*(√u)^3))) u := by
    have h := (hs.const_mul (2 : ℝ)).inv (mul_ne_zero (by norm_num) hs₀)
    convert h using 1 <;> try rfl
    field_simp [hs₀]
    <;> ring
  refine ⟨?_,?_,?_⟩
  · have h := hs.mul hk
    convert h using 1 <;> try rfl
    dsimp [radialBesselFirst,Function.comp_def]
    field_simp [hs₀]
    <;> ring
  · have h := (hi.mul hk).add ((hs.const_mul a).mul hk')
    convert h using 1 <;> try rfl
    dsimp [radialBesselSecond,Function.comp_def]
    field_simp [hs₀]
    <;> ring
  · let r := √u
    let z := a*u
    have hr : r^2=u := sq_sqrt hu.le
    have hcalc : -u^2*(-K z/(4*r^3)+a/r*K' z+a^2*r*K'' z)+z^2*(r*K z) =
        (1/4-σ)*(r*K z)-r*(z^2*K'' z+z*K' z-(z^2+σ)*K z) := by
      dsimp [z]
      rw [← hr]
      field_simp [show r ≠ 0 from hs₀]
      <;> ring
    exact hcalc.trans (by rw [heq z hz,mul_zero,sub_zero]; rfl)
theorem ordinaryK_moment_derivatives (τ : ℝ) :
    let K := H1AWu.ordinaryK (τ/2)
    let K' := hyperbolicBesselMoment (fun t => cos (τ*t)) 1
    let K'' := hyperbolicBesselMoment (fun t => cos (τ*t)) 2
    (∀ z > 0, HasDerivAt K (K' z) z) ∧
      (∀ z > 0, HasDerivAt K' (K'' z) z) ∧
      (∀ z > 0, z^2*K'' z+z*K' z-(z^2-τ^2)*K z=0) := by
  let g (t : ℝ) := cos (τ*t)
  let g' (t : ℝ) := -τ*sin (τ*t)
  have hm : Measurable g :=
    (continuous_cos.comp (continuous_const.mul continuous_id)).measurable
  have hg (t : ℝ) : HasDerivAt g (g' t) t := by
    have h := ((hasDerivAt_id t).const_mul τ).cos
    convert h using 1 <;> simp [g,g',mul_comm]
  have hg' (t : ℝ) : HasDerivAt g' ((-τ^2)*g t) t := by
    have h := (((hasDerivAt_id t).const_mul τ).sin).const_mul (-τ)
    simpa only [g,g',id_eq,mul_one,pow_two,neg_mul,mul_neg,mul_comm,mul_left_comm,mul_assoc] using h
  have hb : ∀ t ≥ 0, ‖g t‖ ≤ exp (0*t) := by
    intro t _
    simpa [g,Real.norm_eq_abs] using abs_cos_le_one (τ*t)
  have hb' : ∀ t ≥ 0, ‖g' t‖ ≤ |τ| * exp (0*t) := by
    intro t _
    simp only [g',norm_mul,norm_neg,Real.norm_eq_abs,zero_mul,exp_zero,mul_one]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (abs_sin_le_one (τ*t)) (abs_nonneg τ)
  have hr : hyperbolicBesselMoment g 0 = H1AWu.ordinaryK (τ/2) := by
    funext x
    have hτ : (2 : ℝ)*(τ/2)=τ := by ring
    simp [hyperbolicBesselMoment,H1AWu.ordinaryK,H1AWu.ordinaryKIntegrand,g,hτ]
  have hder (z : ℝ) (hz : 0 < z) :
      HasDerivAt (H1AWu.ordinaryK (τ/2)) (hyperbolicBesselMoment g 1 z) z := by
    rw [← hr]
    exact hyperbolicBesselMoment_hasDerivAt hm le_rfl hb hz 0
  have hode (z : ℝ) (hz : 0 < z) := hyperbolicBesselMoment_ode
    le_rfl (abs_nonneg τ) hz hg hg' (by simp [g']) hb hb'
  refine ⟨hder,fun z hz => hyperbolicBesselMoment_hasDerivAt hm le_rfl hb hz 1,?_⟩
  intro z hz
  simpa only [hr,sub_eq_add_neg] using hode z hz
end H1Head.Spectrum
end
/- H1S1RegularWhittaker -/
section
open Filter MeasureTheory Real Set Topology
open H1Head.Spectrum
namespace H1Spectrum
noncomputable section
theorem besselKImag_eq_ordinary (t : ℝ) :
    besselKImag t = H1AWu.ordinaryK (t/2) := by
  funext z
  simp only [besselKImag,H1AWu.ordinaryK,H1AWu.ordinaryKIntegrand,show 2*(t/2) = t by ring]
theorem besselKImag_eq_moment (t : ℝ) :
    besselKImag t = hyperbolicBesselMoment (fun v => cos (t*v)) 0 := by
  funext z
  simp only [besselKImag,hyperbolicBesselMoment,pow_zero,one_mul]
theorem continuousAt_besselKImag {p : ℝ × ℝ} (hp : 0 < p.2) :
    ContinuousAt (fun x : ℝ × ℝ => besselKImag x.1 x.2) p := by
  let A := p.2/2
  let C := exp ((0+1)*(log (2*(0+1)/A)-1))
  have hA : 0 < A := half_pos hp
  have hnear : ∀ᶠ x : ℝ × ℝ in 𝓝 p, A < x.2 :=
    continuous_snd.continuousAt (Ioi_mem_nhds (half_lt_self hp))
  have hInt : IntegrableOn (fun v => C * exp (-v)) (Ioi (0:ℝ)) := by
    simpa only [IntegrableOn,neg_one_mul] using
      (integrableOn_exp_mul_Ioi (a := (-1:ℝ)) (by norm_num) 0).const_mul C
  unfold ContinuousAt besselKImag
  refine tendsto_integral_filter_of_dominated_convergence (fun v => C*exp (-v))
    (Eventually.of_forall fun x => ?_) ?_ hInt ?_
  · exact (show Continuous (fun v => exp (-(x.2*cosh v))*cos (x.1*v)) by fun_prop).aestronglyMeasurable
  · filter_upwards [hnear] with x hx
    exact Eventually.of_forall fun v => by
      rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le]
      apply (mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using abs_cos_le_one (x.1*v))
        (exp_pos _).le).trans
      simpa only [zero_mul,exp_zero,C] using hyperbolicExponentialEnvelope hA (le_refl (0:ℝ)) hx.le v
  · exact Eventually.of_forall fun v => (show Continuous
      (fun x : ℝ × ℝ => exp (-(x.2*cosh v))*cos (x.1*v)) by fun_prop).continuousAt
private def regularWhittaker (t u : ℝ) : ℝ := radialBesselSolution (besselKImag t) (2*π) u
private def regularWhittakerFirst (t u : ℝ) : ℝ :=
  radialBesselFirst (besselKImag t) (hyperbolicBesselMoment (fun v => cos (t*v)) 1) (2*π) u
theorem continuousAt_regularWhittaker {p : ℝ × ℝ} (hp : 0 < p.2) :
    ContinuousAt (fun x : ℝ × ℝ => regularWhittaker x.1 x.2) p := by
  let g (x : ℝ × ℝ) := (x.1,2*π*x.2)
  have ha : ContinuousAt g p := by dsimp [g]; fun_prop
  have hb : ContinuousAt (fun x : ℝ × ℝ => besselKImag x.1 x.2) (g p) :=
    continuousAt_besselKImag (by dsimp [g]; positivity)
  exact (continuous_sqrt.comp continuous_snd).continuousAt.mul (hb.comp (f := g) ha)
theorem regularWhittaker_pos {t u : ℝ} (hu : 0 < u) (ht : t^2 ≤ 2*π*u) :
    0 < regularWhittaker t u := mul_pos (sqrt_pos.2 hu) (besselKImag_pos_of_sq_le (by positivity) ht)
theorem regularWhittaker_derivatives (t : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (regularWhittaker t) (regularWhittakerFirst t u) u ∧
      HasDerivAt (regularWhittakerFirst t)
        (((2*π)^2-(1/4+t^2)/u^2)*regularWhittaker t u) u := by
  let K := besselKImag t
  let K₁ := hyperbolicBesselMoment (fun v => cos (t*v)) 1
  let K₂ := hyperbolicBesselMoment (fun v => cos (t*v)) 2
  obtain ⟨h₁,h₂,hode⟩ := ordinaryK_moment_derivatives t
  have hd₁ (z : ℝ) (hz : 0 < z) : HasDerivAt K (K₁ z) z := by
    simpa only [K,K₁,besselKImag_eq_ordinary] using h₁ z hz
  have hd₂ (z : ℝ) (hz : 0 < z) : HasDerivAt K₁ (K₂ z) z := h₂ z hz
  have hode' (z : ℝ) (hz : 0 < z) : z^2*K₂ z+z*K₁ z-(z^2+(-(t^2)))*K z = 0 := by
    simpa only [K,K₁,K₂,besselKImag_eq_ordinary,← sub_eq_add_neg] using hode z hz
  obtain ⟨hd,hd',he⟩ := radialBessel_solution_ode (a := 2*π) (by positivity) hu hd₁ hd₂ hode'
  change -u^2*radialBesselSecond K K₁ K₂ (2*π) u+(2*π*u)^2*regularWhittaker t u =
    (1/4-(-(t^2)))*regularWhittaker t u at he
  refine ⟨hd,?_⟩
  have hcalc : radialBesselSecond K K₁ K₂ (2*π) u =
      ((2*π)^2-(1/4+t^2)/u^2)*regularWhittaker t u := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hu.ne')
    calc
      _ = (2*π*u)^2*regularWhittaker t u-(1/4+t^2)*regularWhittaker t u := by
        rw [sub_neg_eq_add] at he
        linarith only [he]
      _ = _ := by field_simp [hu.ne']
  exact hcalc ▸ hd'
theorem regularWhittaker_exp_bound : ∃ C > 0, ∀ t : ℝ, ∀ u ≥ 1,
      ‖regularWhittaker t u‖+‖regularWhittakerFirst t u‖ ≤ C*exp (-u) := by
  obtain ⟨C₀,hC₀,h₀⟩ := hyperbolicBesselMoment_high_bound 0 (β := 0) le_rfl
  obtain ⟨C₁,hC₁,h₁⟩ := hyperbolicBesselMoment_high_bound 1 (β := 0) le_rfl
  let a := 2*π
  have ha : 0 < a := by dsimp [a]; positivity
  have ha₂ : 2 ≤ a := by dsimp [a]; linarith [Real.pi_gt_three]
  refine ⟨2*C₀+a*C₁,by positivity,fun t u hu => ?_⟩
  have hu₀ : 0 ≤ u := zero_le_one.trans hu
  have hz : 1 ≤ a*u := hu.trans (le_mul_of_one_le_left hu₀ (by linarith))
  have hg : Measurable (fun v : ℝ => cos (t*v)) := by fun_prop
  have hb (v : ℝ) (_ : 0 ≤ v) : ‖cos (t*v)‖ ≤ exp (0*v) := by
    simpa only [Real.norm_eq_abs,zero_mul,exp_zero] using abs_cos_le_one (t*v)
  let K := besselKImag t
  let K₁ := hyperbolicBesselMoment (fun v => cos (t*v)) 1
  have hK : ‖K (a*u)‖ ≤ C₀*exp (-(a*u)) := by
    rw [show K = _ from besselKImag_eq_moment t]
    exact h₀ hg hb _ hz
  have hK₁ : ‖K₁ (a*u)‖ ≤ C₁*exp (-(a*u)) := h₁ hg hb _ hz
  have hroot : sqrt u ≤ u := sqrt_le_self_iff.mpr (Or.inr hu)
  have hroot₁ : 1 ≤ sqrt u := by simpa only [sqrt_one] using sqrt_le_sqrt hu
  have hinv : (2*sqrt u)⁻¹ ≤ u := by
    rw [← one_div]
    exact ((div_le_one (by positivity : 0 < 2*sqrt u)).2 (by linarith)).trans hu
  have hex : u*exp (-(a*u)) ≤ exp (-u) := calc
    _ ≤ exp u*exp (-(a*u)) := mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp u]) (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_add]
      exact exp_le_exp.mpr (by nlinarith only [mul_nonneg (sub_nonneg.mpr ha₂) hu₀])
  calc
    _ ≤ sqrt u * ‖K (a*u)‖ + ((2*sqrt u)⁻¹*‖K (a*u)‖+(a*sqrt u)*‖K₁ (a*u)‖) := by
      change ‖sqrt u*K (a*u)‖+‖(2*sqrt u)⁻¹*K (a*u)+(a*sqrt u)*K₁ (a*u)‖ ≤ _
      refine add_le_add ?_ (norm_add_le _ _ |>.trans ?_)
      · rw [norm_mul,Real.norm_of_nonneg (sqrt_nonneg _)]
      · simp only [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (2*sqrt u)⁻¹),
          Real.norm_of_nonneg (mul_nonneg ha.le (sqrt_nonneg u)),le_refl]
    _ ≤ u*(C₀*exp (-(a*u)))+(u*(C₀*exp (-(a*u)))+(a*u)*(C₁*exp (-(a*u)))) :=
      add_le_add (mul_le_mul hroot hK (norm_nonneg _) hu₀)
        (add_le_add (mul_le_mul hinv hK (norm_nonneg _) hu₀)
          (mul_le_mul (mul_le_mul_of_nonneg_left hroot ha.le) hK₁ (norm_nonneg _) (mul_nonneg ha.le hu₀)))
    _ = (2*C₀+a*C₁)*(u*exp (-(a*u))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hex (by positivity)
end
end H1Spectrum
end
/- H1ASpectrumBesselLog -/
section
open Real
namespace H1Head.Spectrum
private noncomputable def ordinaryKLog (t a x : ℝ) : ℝ :=
  H1AWu.ordinaryK (t/2) (a*exp x)
private noncomputable def ordinaryKLogDerivative (t a x : ℝ) : ℝ :=
  (a*exp x)*hyperbolicBesselMoment (fun u => cos (t*u)) 1 (a*exp x)
private theorem ordinaryKLog_ode (t : ℝ) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasDerivAt (ordinaryKLog t a) (ordinaryKLogDerivative t a x) x ∧
      HasDerivAt (ordinaryKLogDerivative t a)
        ((a^2*exp (2*x)-t^2)*ordinaryKLog t a x) x := by
  let z (x : ℝ) := a*exp x
  let K := H1AWu.ordinaryK (t/2)
  let K₁ := hyperbolicBesselMoment (fun u => cos (t*u)) 1
  let K₂ := hyperbolicBesselMoment (fun u => cos (t*u)) 2
  obtain ⟨h₁,h₂,he⟩ := ordinaryK_moment_derivatives t
  have hz₀ : 0 < z x := mul_pos ha (exp_pos _)
  have hz : HasDerivAt z (z x) x := by
    simpa only [z,id_eq,mul_one] using ((hasDerivAt_id x).exp).const_mul a
  have hK : HasDerivAt (K ∘ z) (K₁ (z x)*z x) x := (h₁ (z x) hz₀).comp x hz
  have hK₁ : HasDerivAt (K₁ ∘ z) (K₂ (z x)*z x) x := (h₂ (z x) hz₀).comp x hz
  have hE : (z x)^2 = a^2*exp (2*x) := by
    dsimp [z]
    rw [mul_pow,show (2 : ℝ)*x = (2 : ℕ)*x by norm_num,Real.exp_nat_mul]
  refine ⟨?_,?_⟩
  · change HasDerivAt (K ∘ z) (z x*K₁ (z x)) x
    exact hK.congr_deriv (mul_comm _ _)
  · have h := hz.mul hK₁
    convert h using 1 <;> try rfl
    change (a^2*exp (2*x)-t^2)*K (z x) =
      z x*K₁ (z x)+z x*(K₂ (z x)*z x)
    rw [← hE]
    have heq : (z x)^2*K₂ (z x)+z x*K₁ (z x)-((z x)^2-t^2)*K (z x)=0 :=
      he (z x) hz₀
    linear_combination -heq
end H1Head.Spectrum
end
/- H1S1LogRadialTests -/
section
open Filter Function MeasureTheory Real Set
open H1.ShortC2 H1Head.Spectrum
open scoped ContDiff
open scoped ENNReal
namespace H1Spectrum
noncomputable section
private def unitLogWindow (x : ℝ) : ℝ := smoothTransition x * smoothTransition (1-x)
theorem unitLogWindow_smooth : ContDiff ℝ ∞ unitLogWindow :=
  smoothTransition.contDiff.mul
    (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
private def unitLogWindowMass : ℝ := ∫ x in (0:ℝ)..1, unitLogWindow x
theorem unitLogWindowMass_pos : 0 < unitLogWindowMass :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (unitLogWindow_smooth.continuous.intervalIntegrable _ _)
    (fun _ hx => mul_pos (smoothTransition.pos_of_pos hx.1) (smoothTransition.pos_of_pos (sub_pos.mpr hx.2)))
    zero_lt_one
private def normalizedLogWindow (L δ x : ℝ) : ℝ := unitLogWindow ((x-L)/δ)/(unitLogWindowMass*δ)
theorem normalizedLogWindow_smooth (L δ : ℝ) : ContDiff ℝ ∞ (normalizedLogWindow L δ) :=
  (unitLogWindow_smooth.comp ((contDiff_id.sub contDiff_const).div_const _)).div_const _
theorem normalizedLogWindow_support {L δ : ℝ} (hδ : 0 < δ) :
    support (normalizedLogWindow L δ) ⊆ Ioo L (L+δ) := by
  intro x hx
  apply mem_Ioo.mpr
  change normalizedLogWindow L δ x ≠ 0 at hx
  constructor
  · by_contra! he
    exact hx (by simp [normalizedLogWindow,unitLogWindow,
      smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) hδ.le)])
  · by_contra! he
    have ht : 1 ≤ (x-L)/δ := (le_div_iff₀ hδ).2 (by linarith)
    exact hx (by simp [normalizedLogWindow,unitLogWindow,
      smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht)])
theorem normalizedLogWindow_nonneg {L δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    0 ≤ normalizedLogWindow L δ x :=
  div_nonneg (mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _))
    (mul_nonneg unitLogWindowMass_pos.le hδ.le)
private theorem normalizedLogWindow_mass_le :
    ∃ C > 0, ∀ {L δ : ℝ} (hδ : 0 < δ) (x : ℝ), normalizedLogWindow L δ x ≤ C/δ := by
  refine ⟨1/unitLogWindowMass, one_div_pos.mpr unitLogWindowMass_pos, ?_⟩
  intro L δ _hδ x
  change unitLogWindow _/(unitLogWindowMass*δ) ≤ _
  rw [div_div]
  exact div_le_div_of_nonneg_right
    (mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _) (smoothTransition.le_one _))
    (mul_nonneg unitLogWindowMass_pos.le _hδ.le)
theorem normalizedLogWindow_mass {L δ : ℝ} (hδ : 0 < δ) :
    (∫ x in L..(L+δ), normalizedLogWindow L δ x) = 1 := by
  simp only [normalizedLogWindow,sub_div,intervalIntegral.integral_div]
  rw [intervalIntegral.integral_comp_div_sub _ hδ.ne',sub_self,
    show (L+δ)/δ-L/δ = 1 by field_simp [hδ.ne']; ring]
  change (δ*unitLogWindowMass)/(unitLogWindowMass*δ) = 1
  field_simp [hδ.ne',unitLogWindowMass_pos.ne']
private def logRadialTest {a L U : ℝ} (ha : a ≤ exp L) (w : ℝ → ℝ)
    (hw : ContDiff ℝ 1 w) (hs : support w ⊆ Icc L U) : RealRadialTest a :=
  ⟨fun u => sqrt u*w (log u),
   contDiff_iff_contDiffAt.2 fun u => by
    by_cases hu : 0 < u
    · exact (contDiffAt_id.sqrt hu.ne').mul (hw.contDiffAt.comp u (contDiffAt_id.log hu.ne'))
    · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
      have hul : u < exp L := (le_of_not_gt hu).trans_lt (exp_pos _)
      filter_upwards [Iio_mem_nhds hul] with v hv
      by_cases hvp : 0 < v
      · have he : log v < L := (log_lt_iff_lt_exp hvp).2 hv
        have hz : w (log v) = 0 := notMem_support.mp fun hm => (not_le_of_gt he) (hs hm).1
        simp only [hz,mul_zero]
      · simp only [sqrt_eq_zero_of_nonpos (le_of_not_gt hvp),zero_mul],
   fun u hu => by
    by_cases hup : 0 < u
    · have he : log u < L := (log_lt_iff_lt_exp hup).2 (hu.trans_le ha)
      have hz : w (log u) = 0 := notMem_support.mp fun hm => (not_le_of_gt he) (hs hm).1
      simp only [hz,mul_zero]
    · simp only [sqrt_eq_zero_of_nonpos (le_of_not_gt hup),zero_mul],
   ⟨exp U,fun u hu => by
    have he : U < log u := (lt_log_iff_exp_lt ((exp_pos _).trans hu)).2 hu
    have hz : w (log u) = 0 := notMem_support.mp fun hm => (not_le_of_gt he) (hs hm).2
    simp only [hz,mul_zero]⟩⟩
private theorem logRadialTest_support {a L U : ℝ} (ha : a ≤ exp L) {w : ℝ → ℝ}
    (hw : ContDiff ℝ 1 w) (hs : support w ⊆ Icc L U) :
    support (logRadialTest ha w hw hs).toFun ⊆ Icc (exp L) (exp U) := by
  intro u hu
  change sqrt u*w (log u) ≠ 0 at hu
  have hup : 0 < u := by
    by_contra! h
    exact hu (by simp only [sqrt_eq_zero_of_nonpos h,zero_mul])
  have hw' : w (log u) ≠ 0 := fun he => hu (by simp only [he,mul_zero])
  have hb := hs (mem_support.mpr hw')
  exact ⟨(le_log_iff_exp_le hup).1 hb.1, (log_le_iff_le_exp hup).1 hb.2⟩
private theorem regularWhittaker_exp (t x : ℝ) :
    regularWhittaker t (exp x) = sqrt (exp x) * ordinaryKLog t (2*π) x := by
  simp only [regularWhittaker,radialBesselSolution,ordinaryKLog,besselKImag,H1AWu.ordinaryK,
    H1AWu.ordinaryKIntegrand,show 2*(t/2) = t by ring]
private theorem interval_integral_exp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioi 0)) :
    (∫ x in log a..log b, f (exp x)*exp x) = ∫ u in a..b, f u := by
  have h := intervalIntegral.integral_comp_mul_deriv'
    (a := log a) (b := log b) (f := exp) (f' := exp) (g := f)
    (fun x _ => hasDerivAt_exp x) continuous_exp.continuousOn
    (hf.mono (by rintro _ ⟨x,_,rfl⟩; exact exp_pos x))
  simpa only [Function.comp_def,exp_log ha,exp_log hb] using h
private theorem regular_moment_eq_log_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (t : ℝ) (φ : RealRadialTest a) (w : ℝ → ℝ)
    (he : ∀ u ∈ Icc a b, φ.toFun u = sqrt u*w (log u)) (hab : a ≤ b) :
    (∫ u in a..b, regularWhittaker t u*φ.toFun u/u^2) =
      ∫ x in log a..log b, ordinaryKLog t (2*π) x*w x := by
  let F (u : ℝ) := regularWhittaker t u*φ.toFun u/u^2
  have hK : ContinuousOn (regularWhittaker t) (Ioi 0) :=
    fun _ hu => (regularWhittaker_derivatives t hu).1.continuousAt.continuousWithinAt
  have hC : ContinuousOn F (Ioi 0) :=
    (hK.mul φ.smooth.continuous.continuousOn).div (continuous_id.pow 2).continuousOn
      (fun _ hu => pow_ne_zero 2 (ne_of_gt hu))
  rw [← interval_integral_exp ha hb hC]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (Real.log_le_log ha hab)]
  intro x hx
  have hx' : exp x ∈ Icc a b :=
    ⟨by simpa only [exp_log ha] using (exp_le_exp.mpr hx.1),
      by simpa only [exp_log hb] using (exp_le_exp.mpr hx.2)⟩
  change F (exp x)*exp x = _
  rw [show F (exp x) = regularWhittaker t (exp x)*φ.toFun (exp x)/(exp x)^2 from rfl,
    regularWhittaker_exp,he _ hx',log_exp]
  calc
    _ = (sqrt (exp x))^2 * (ordinaryKLog t (2*π) x*w x)/(exp x) := by
      field_simp [ne_of_gt (exp_pos x)]
    _ = _ := by rw [sq_sqrt (exp_pos x).le]; field_simp [ne_of_gt (exp_pos x)]
private theorem logRadialTest_sq_integral {a L U : ℝ} (ha : a ≤ exp L) {w : ℝ → ℝ}
    (hw : ContDiff ℝ 1 w) (hs : support w ⊆ Icc L U) :
    let φ := logRadialTest ha w hw hs
    (∫ u in exp L..exp U, (φ.toFun u)^2/u^2) = ∫ x in L..U, (w x)^2 := by
  let φ := logRadialTest ha w hw hs
  let F (u : ℝ) := (φ.toFun u)^2/u^2
  have hC : ContinuousOn F (Ioi 0) := (φ.smooth.continuous.pow 2).continuousOn.div
    (continuous_id.pow 2).continuousOn (fun _ hu => pow_ne_zero 2 (ne_of_gt hu))
  change (∫ u in exp L..exp U, F u) = _
  rw [← interval_integral_exp (exp_pos L) (exp_pos U) hC,log_exp,log_exp]
  apply intervalIntegral.integral_congr
  intro x _
  change (sqrt (exp x)*w (log (exp x)))^2/(exp x)^2*exp x = _
  rw [log_exp,mul_pow,sq_sqrt (exp_pos x).le]
  field_simp [ne_of_gt (exp_pos x)]
private theorem logRadialTest_lintegral {a L U : ℝ} (ha : a ≤ exp L) (hLU : L ≤ U) {w : ℝ → ℝ}
    (hw : ContDiff ℝ 1 w) (hs : support w ⊆ Ioo L U) :
    let φ := logRadialTest ha w hw (hs.trans Ioo_subset_Icc_self)
    (∫⁻ u in Ioi 0, hyperbolicDensityY u*poincareDensity (φ.toFun u:ℂ)) =
      ENNReal.ofReal (∫ x in L..U, (w x)^2) := by
  let φ := logRadialTest ha w hw (hs.trans Ioo_subset_Icc_self)
  let S := Ioc (exp L) (exp U)
  let F (u : ℝ) := (φ.toFun u)^2/u^2
  have hC : ContinuousOn F (Ioi 0) := (φ.smooth.continuous.pow 2).continuousOn.div
    (continuous_id.pow 2).continuousOn (fun _ hu => pow_ne_zero 2 (ne_of_gt hu))
  have hF : IntervalIntegrable F volume (exp L) (exp U) :=
    (hC.mono fun _ hu => (exp_pos L).trans_le hu.1).intervalIntegrable_of_Icc (exp_le_exp.mpr hLU)
  have hs₀ : S ⊆ Ioi 0 := fun _ hu => (exp_pos L).trans hu.1
  have h0 (u : ℝ) (hu : 0 < u) (hU : u ∉ S) : φ.toFun u = 0 := by
    change sqrt u*w (log u) = 0
    have hz : w (log u) = 0 := notMem_support.mp fun hl => hU
      ⟨(lt_log_iff_exp_lt hu).1 (hs hl).1, ((log_lt_iff_lt_exp hu).1 (hs hl).2).le⟩
    rw [hz,mul_zero]
  have hp (u : ℝ) (hu : 0 < u) :
      hyperbolicDensityY u*poincareDensity (φ.toFun u:ℂ) = ENNReal.ofReal (F u) := by
    rw [hyperbolicDensityY_of_pos hu,poincareDensity,Complex.norm_real,Real.norm_eq_abs,
      sq_abs,← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold F
    ring
  change (∫⁻ u in Ioi 0, hyperbolicDensityY u*poincareDensity (φ.toFun u:ℂ)) = _
  rw [← logRadialTest_sq_integral ha hw (hs.trans Ioo_subset_Icc_self),
    intervalIntegral.integral_of_le (exp_le_exp.mpr hLU), ofReal_integral_eq_lintegral_ofReal hF.1
      (Eventually.of_forall fun x => div_nonneg (sq_nonneg _) (sq_nonneg _))]
  calc
    _ = ∫⁻ u in Ioi 0, S.indicator (fun u => ENNReal.ofReal (F u)) u := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with x hx
      by_cases hS : x ∈ S
      · rw [indicator_of_mem hS]
        exact hp x hx
      · rw [indicator_of_notMem hS,h0 x hx hS]
        simp [poincareDensity]
    _ = _ := by
      rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_self_of_subset_left hs₀]
private theorem normalizedLogWindow_sq_mass_le :
    ∃ C > 0, ∀ {L δ : ℝ} (hδ : 0 < δ),
      (∫ x in L..(L+δ), (normalizedLogWindow L δ x)^2) ≤ C/δ := by
  obtain ⟨C,hC,h⟩ := normalizedLogWindow_mass_le
  refine ⟨C,hC,?_⟩
  intro L δ hδ
  let w := normalizedLogWindow L δ
  have hw : Continuous w := (normalizedLogWindow_smooth L δ).continuous
  have hI : (∫ x in L..(L+δ), w x^2) ≤ ∫ x in L..(L+δ), (C/δ)*w x := by
    apply intervalIntegral.integral_mono_on (le_add_of_nonneg_right hδ.le)
      ((hw.pow 2).intervalIntegrable _ _) ((hw.const_mul _).intervalIntegrable _ _)
    intro x _
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (h hδ x) (normalizedLogWindow_nonneg hδ x)
  rw [intervalIntegral.integral_const_mul, show (∫ x in L..(L+δ), w x) = 1 from
    normalizedLogWindow_mass hδ, mul_one] at hI
  exact hI
end
end H1Spectrum
end
/- H1S1RadialCutoff -/
section
open Filter Set Topology
namespace H1Spectrum
noncomputable section
private def upperCut (x : ℝ) : ℝ := 1 - Real.smoothTransition x
theorem upperCut_contDiff {n : ℕ∞} : ContDiff ℝ (n : WithTop ℕ∞) upperCut :=
  contDiff_const.sub Real.smoothTransition.contDiff
theorem upperCut_one {x : ℝ} (hx : x ≤ 0) : upperCut x = 1 := by
  rw [upperCut, Real.smoothTransition.zero_of_nonpos hx, sub_zero]
theorem upperCut_zero {x : ℝ} (hx : 1 ≤ x) : upperCut x = 0 := by
  rw [upperCut, Real.smoothTransition.one_of_one_le hx, sub_self]
theorem upperCut_range (x : ℝ) : 0 ≤ upperCut x ∧ upperCut x ≤ 1 :=
  ⟨sub_nonneg.mpr (Real.smoothTransition.le_one x),
    sub_le_self _ (Real.smoothTransition.nonneg x)⟩
theorem contDiff_upperCut_first : ContDiff ℝ 2 (deriv upperCut) :=
  (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (2+1) upperCut from upperCut_contDiff)).2.2
theorem contDiff_upperCut_second : ContDiff ℝ 1 (deriv (deriv upperCut)) :=
  (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1+1) (deriv upperCut) from
    contDiff_upperCut_first)).2.2
theorem upperCut_first_zero {x : ℝ} (hx : x ∉ Icc 0 1) : deriv upperCut x = 0 := by
  rcases lt_or_ge x 0 with hx₀ | hx₀
  · refine ((hasDerivAt_const x (1:ℝ)).congr_of_eventuallyEq ?_).deriv
    filter_upwards [Iio_mem_nhds hx₀] with y hy
    exact upperCut_one hy.le
  · have hx₁ : 1 < x := lt_of_not_ge fun h => hx ⟨hx₀, h⟩
    refine ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_).deriv
    filter_upwards [Ioi_mem_nhds hx₁] with y hy
    exact upperCut_zero hy.le
theorem upperCut_second_zero {x : ℝ} (hx : x ∉ Icc 0 1) : deriv (deriv upperCut) x = 0 := by
  refine ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_).deriv
  filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy
  exact upperCut_first_zero hy
theorem upperCut_derivatives_bounded :
    ∃ C > 0, ∀ u : ℝ, ‖deriv upperCut u‖ + ‖deriv (deriv upperCut) u‖ ≤ C := by
  let f (u : ℝ) := ‖deriv upperCut u‖ + ‖deriv (deriv upperCut) u‖
  have hf : Continuous f := contDiff_upperCut_first.continuous.norm.add
    contDiff_upperCut_second.continuous.norm
  have hc : IsCompact (f '' Icc (0:ℝ) 1) := isCompact_Icc.image_of_continuousOn hf.continuousOn
  obtain ⟨C, hC⟩ := hc.bddAbove
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro u
  by_cases hu : u ∈ Icc (0:ℝ) 1
  · exact (hC (mem_image_of_mem f hu)).trans (le_max_right _ _)
  · rw [upperCut_first_zero hu, upperCut_second_zero hu, norm_zero, add_zero]
    exact zero_le_one.trans (le_max_left _ _)
theorem contDiff_one_of_derivative {f g : ℝ → ℝ} (hg : Continuous g)
    (h : ∀ x, HasDerivAt f (g x) x) : ContDiff ℝ 1 f := by
  refine contDiff_one_iff_deriv.2 ⟨fun x => (h x).differentiableAt, ?_⟩
  rwa [show deriv f = g from funext fun x => (h x).deriv]
theorem exists_radial_tail_cutoff_constant : ∃ C > 0,
    ∀ {a b R lam D : ℝ} {w w₁ w₂ f : ℝ → ℝ},
      a < b → b ≤ R → 1 ≤ R → 0 ≤ D → ContDiff ℝ 1 w₂ → ContDiff ℝ 1 f →
      (∀ x, HasDerivAt w (w₁ x) x) → (∀ x, HasDerivAt w₁ (w₂ x) x) →
      (∀ x ≤ a, w x = 0 ∧ w₁ x = 0 ∧ w₂ x = 0) →
      (∀ x ≥ b, f x = 0) →
      (∀ x ≥ R, ‖w x‖ + ‖w₁ x‖ ≤ D * Real.exp (-x)) →
      (∀ x, -x^2*w₂ x+((2*Real.pi*x)^2-lam)*w x = f x) →
      ∃ v v₁ v₂ E : ℝ → ℝ,
        ContDiff ℝ 1 v ∧ Continuous v₁ ∧ ContDiff ℝ 1 v₂ ∧ ContDiff ℝ 1 E ∧
        (∀ x, HasDerivAt v (v₁ x) x) ∧ (∀ x, HasDerivAt v₁ (v₂ x) x) ∧
        (∀ x ∉ Ioo a (R+2), v x = 0 ∧ v₁ x = 0 ∧ v₂ x = 0) ∧
        (∀ x ∉ Icc R (R+1), E x = 0) ∧
        (∀ x, -x^2*v₂ x+((2*Real.pi*x)^2-lam)*v x = f x + E x) ∧
        (∀ x, ‖v x‖ ≤ ‖w x‖) ∧
        (∀ x, ‖v x - w x‖ ≤ D * Real.exp (-R)) ∧
        (∀ x, ‖E x‖ ≤ 2*C*D*(R+1)^2*Real.exp (-R)) := by
  obtain ⟨C, hC, hCb⟩ := upperCut_derivatives_bounded
  refine ⟨C, hC, ?_⟩
  intro a b R lam D w w₁ w₂ f hab hbR hR hD hw₂ _ hw hw₁ hlow hfhi hdec heq
  let χ (x : ℝ) := upperCut (x-R)
  let χ₁ (x : ℝ) := deriv upperCut (x-R)
  let χ₂ (x : ℝ) := deriv (deriv upperCut) (x-R)
  let v (x : ℝ) := χ x*w x
  let v₁ (x : ℝ) := χ x*w₁ x+χ₁ x*w x
  let v₂ (x : ℝ) := χ x*w₂ x+2*χ₁ x*w₁ x+χ₂ x*w x
  let E (x : ℝ) := -x^2*(2*χ₁ x*w₁ x+χ₂ x*w x)
  have hχ (x : ℝ) : HasDerivAt χ (χ₁ x) x := by
    simpa only [χ, χ₁, Function.comp_def, sub_zero, one_smul, id_eq] using
      ((upperCut_contDiff (n := 1)).differentiable (by decide) (x-R)).hasDerivAt.scomp x
        ((hasDerivAt_id x).sub_const R)
  have hχ₁ (x : ℝ) : HasDerivAt χ₁ (χ₂ x) x := by
    simpa only [χ₁, χ₂, Function.comp_def, sub_zero, one_smul, id_eq] using
      (contDiff_upperCut_first.differentiable (by decide) (x-R)).hasDerivAt.scomp x
        ((hasDerivAt_id x).sub_const R)
  have hshift : ContDiff ℝ 1 (fun x : ℝ => x-R) := contDiff_id.sub contDiff_const
  have hχC : ContDiff ℝ 1 χ := upperCut_contDiff.comp hshift
  have hχ₁C : ContDiff ℝ 1 χ₁ := (contDiff_upperCut_first.of_le (by decide)).comp hshift
  have hχ₂C : ContDiff ℝ 1 χ₂ := contDiff_upperCut_second.comp hshift
  have hw₁C := contDiff_one_of_derivative hw₂.continuous hw₁
  have hwC := contDiff_one_of_derivative hw₁C.continuous hw
  refine ⟨v, v₁, v₂, E, hχC.mul hwC, (hχC.mul hw₁C |>.add (hχ₁C.mul hwC)).continuous,
    ((hχC.mul hw₂).add ((contDiff_const.mul hχ₁C).mul hw₁C)).add (hχ₂C.mul hwC),
    ((contDiff_id.pow 2).neg).mul (((contDiff_const.mul hχ₁C).mul hw₁C).add (hχ₂C.mul hwC)),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [show v₁ x = χ₁ x*w x+χ x*w₁ x by simp only [v₁]; ring]
    exact (hχ x).mul (hw x)
  · intro x
    have hd := ((hχ x).mul (hw₁ x)).add ((hχ₁ x).mul (hw x))
    have hid : χ₁ x*w₁ x+χ x*w₂ x+(χ₂ x*w x+χ₁ x*w₁ x) = v₂ x := by
      simp only [v₂]; ring
    exact hid ▸ hd
  · intro x hx
    rcases le_or_gt x a with hxa | hxa
    · obtain ⟨hw0, hw10, hw20⟩ := hlow x hxa
      simp [v, v₁, v₂, hw0, hw10, hw20]
    · have hxR : R+2 ≤ x := le_of_not_gt fun hh => hx ⟨hxa, hh⟩
      have hx' : x-R ∉ Icc 0 1 := fun h => by linarith only [h.2, hxR]
      have hz : χ x = 0 := upperCut_zero (by linarith)
      simp only [v, v₁, v₂, hz, χ₁, χ₂, upperCut_first_zero hx', upperCut_second_zero hx',
        zero_mul, mul_zero, add_zero, and_self]
  · intro x hx
    have hx' : x-R ∉ Icc 0 1 := fun h => hx ⟨by linarith only [h.1], by linarith only [h.2]⟩
    simp [E, χ₁, χ₂, upperCut_first_zero hx', upperCut_second_zero hx']
  · intro x
    have hkeep : χ x*f x = f x := by
      rcases le_or_gt x R with h | h
      · rw [show χ x = 1 from upperCut_one (sub_nonpos.mpr h), one_mul]
      · rw [hfhi x (hbR.trans h.le), mul_zero]
    calc
      _ = χ x * (-x^2*w₂ x+((2*Real.pi*x)^2-lam)*w x) + E x := by simp only [v, v₂, E]; ring
      _ = _ := by rw [heq x, hkeep]
  · intro x
    change ‖χ x*w x‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (upperCut_range _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (upperCut_range _).2
  · intro x
    rcases le_or_gt x R with hx | hx
    · simp only [v, χ, upperCut_one (sub_nonpos.mpr hx), one_mul, sub_self, norm_zero]
      exact mul_nonneg hD (Real.exp_pos _).le
    · have hdiff : ‖χ x - 1‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (upperCut_range _).2)]
        linarith only [(upperCut_range (x-R)).1]
      calc
        _ = ‖χ x - 1‖ * ‖w x‖ := by
          change ‖χ x*w x-w x‖ = _
          rw [← norm_mul]
          congr 1
          ring
        _ ≤ ‖w x‖ := mul_le_of_le_one_left (norm_nonneg _) hdiff
        _ ≤ D*Real.exp (-x) := (le_add_of_nonneg_right (norm_nonneg (w₁ x))).trans (hdec x hx.le)
        _ ≤ D*Real.exp (-R) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hx.le)) hD
  · intro x
    by_cases hx : x ∈ Icc R (R+1)
    · have hb : ‖w x‖ + ‖w₁ x‖ ≤ D*Real.exp (-R) := (hdec x hx.1).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hx.1)) hD)
      have hχb : ‖χ₁ x‖ + ‖χ₂ x‖ ≤ C := hCb (x-R)
      have hInner : ‖2*χ₁ x*w₁ x+χ₂ x*w x‖ ≤ 2*C*(D*Real.exp (-R)) := calc
        _ ≤ 2*‖χ₁ x‖*‖w₁ x‖+‖χ₂ x‖*‖w x‖ := by
          simpa only [norm_mul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] using
            norm_add_le (2*χ₁ x*w₁ x) (χ₂ x*w x)
        _ ≤ (2*(‖χ₁ x‖+‖χ₂ x‖))*(‖w x‖+‖w₁ x‖) := by
          nlinarith [mul_nonneg (norm_nonneg (χ₁ x)) (norm_nonneg (w x)),
            mul_nonneg (norm_nonneg (χ₂ x)) (norm_nonneg (w x)),
            mul_nonneg (norm_nonneg (χ₂ x)) (norm_nonneg (w₁ x))]
        _ ≤ _ := by gcongr
      calc
        ‖E x‖ = x^2 * ‖2*χ₁ x*w₁ x+χ₂ x*w x‖ := by
          change ‖-x^2*(2*χ₁ x*w₁ x+χ₂ x*w x)‖ = _
          rw [norm_mul, norm_neg, Real.norm_of_nonneg (sq_nonneg x)]
        _ ≤ (R+1)^2 * (2*C*(D*Real.exp (-R))) :=
          mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans (hR.trans hx.1)) hx.2 2)
            hInner (norm_nonneg _) (sq_nonneg _)
        _ = _ := by ring
    · have hx' : x-R ∉ Icc 0 1 := fun h => hx ⟨by linarith only [h.1], by linarith only [h.2]⟩
      simp only [E, χ₁, χ₂, upperCut_first_zero hx', upperCut_second_zero hx',
        mul_zero, zero_mul, add_zero, norm_zero]
      positivity
end
end H1Spectrum
end
/- H1S1RadialResolventTail -/
section
open Filter Set Topology
namespace H1.ShortC2
theorem exists_radial_resolvent_of_decaying_solution {a b lam D W : ℝ}
    {q : ℕ} (hq : 0 < q) {n : ℤ} (hn : n ≠ 0) (ha : 0 < a) (hab : a < b)
    (f : RealRadialTest a) {w w₁ w₂ : ℝ → ℝ} (hD : 0 ≤ D) (hW : 0 ≤ W)
    (hw₂ : ContDiff ℝ 1 w₂) (hw : ∀ x, HasDerivAt w (w₁ x) x)
    (hw₁ : ∀ x, HasDerivAt w₁ (w₂ x) x)
    (hleft : ∀ x ≤ a, w x = 0 ∧ w₁ x = 0 ∧ w₂ x = 0)
    (hfhi : ∀ x ≥ b, f.toFun x = 0) (hbound : ∀ x, ‖w x‖ ≤ W)
    (hdec : ∀ x ≥ b, ‖w x‖ + ‖w₁ x‖ ≤ D*Real.exp (-x))
    (heq : ∀ x, -x^2*w₂ x + ((2*Real.pi*x)^2-lam)*w x = f.toFun x) :
    let A := a/(n.natAbs:ℝ)
    let B := max 1 A⁻¹
    let M : ℕ := (⌊B/(A*q)⌋₊+1)*(⌈2*B⌉₊+1)
    ∃ z : PoincareSpectralSpace q, ‖z‖ ≤ Real.sqrt ((M:ℝ)/a)*W ∧
      poincareResolvent q ((1+lam) • z + f.vector ha hq hn) = z := by
  let A := a/(n.natAbs:ℝ)
  let B := max 1 A⁻¹
  let M : ℕ := (⌊B/(A*q)⌋₊+1)*(⌈2*B⌉₊+1)
  let K := Real.sqrt ((M:ℝ)/a)
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  let R (i : ℕ) : ℝ := max b 1+i
  have hRb (i : ℕ) : b ≤ R i := (le_max_left _ _).trans (le_add_of_nonneg_right (by positivity))
  have hR₁ (i : ℕ) : 1 ≤ R i := (le_max_right _ _).trans (le_add_of_nonneg_right (by positivity))
  have hRlim : Tendsto R atTop atTop := by
    refine tendsto_atTop.2 fun t => ?_
    obtain ⟨j,hj⟩ := exists_nat_gt t
    refine eventually_atTop.2 ⟨j,fun i hi => ?_⟩
    exact (hj.le.trans (by exact_mod_cast hi)).trans (le_add_of_nonneg_left ((zero_le_one : (0:ℝ) ≤ 1).trans (le_max_right b 1)))
  obtain ⟨C,hC,hcut⟩ := H1Spectrum.exists_radial_tail_cutoff_constant
  have hp (i : ℕ) := hcut hab (hRb i) (hR₁ i) hD hw₂ f.smooth hw hw₁ hleft hfhi
    (fun x hx => hdec x ((hRb i).trans hx)) heq
  choose v v₁ v₂ E hv hv₁ hv₂ hE hvd hv₁d hvs hEs he hnorm hnear herror using hp
  let test (i : ℕ) : RealRadialTest a :=
    ⟨v i, hv i, fun x hx => (hvs i x fun h => hx.not_ge h.1.le).1,
      ⟨R i+2, fun x hx => (hvs i x fun h => hx.not_ge h.2.le).1⟩⟩
  let error (i : ℕ) : RealRadialTest a :=
    ⟨E i, hE i, fun x hx => hEs i x (fun h => (hx.trans_le (hab.le.trans (hRb i))).not_ge h.1),
      ⟨R i+1, fun x hx => hEs i x (fun h => hx.not_ge h.2)⟩⟩
  let V (i : ℕ) := (test i).vector ha hq hn
  let U (i : ℕ) := (error i).vector ha hq hn
  have hVnorm (i : ℕ) : ‖V i‖ ≤ K*W :=
    (test i).norm_vector_le ha hq hn hW fun x => (hnorm i x).trans (hbound x)
  have hIdentity (i : ℕ) : poincareResolvent q ((1+lam) • V i+f.vector ha hq hn+U i) = V i := by
    let source := (((test i).smul (1+lam)).add f).add (error i)
    have hSource (u : ℝ) : source.toFun u =
        (test i).toFun u-u^2*v₂ i u+(2*Real.pi*u)^2*(test i).toFun u := by
      change (1+lam)*v i u+f.toFun u+E i u = v i u-u^2*v₂ i u+(2*Real.pi*u)^2*v i u
      linarith only [he i u]
    have h := realRadialVector_resolvent hq hn ha (by linarith only [hab, hRb i]) (test i) source
      (hv₁ i) (hv₂ i) (hvd i) (hv₁d i) (hvs i) hSource
    simpa only [source, V, U, RealRadialTest.vector_add, RealRadialTest.vector_smul] using h
  have hExp : Tendsto (fun i => Real.exp (-R i)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hRlim)
  have hTiny : Tendsto (fun i => K*(D*Real.exp (-R i))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_const_nhds.mul hExp)
  have hDist (i j : ℕ) : dist (V i) (V j) ≤ K*(D*Real.exp (-R i))+K*(D*Real.exp (-R j)) := by
    have hsmall (x : ℝ) : ‖((test i).sub (test j)).toFun x‖ ≤
        D*Real.exp (-R i)+D*Real.exp (-R j) := by
      rw [RealRadialTest.sub_apply]
      change ‖v i x-v j x‖ ≤ _
      have hsplit : v i x-v j x = (v i x-w x)-(v j x-w x) := by ring
      rw [hsplit]
      exact (norm_sub_le _ _).trans (add_le_add (hnear i x) (hnear j x))
    rw [dist_eq_norm, ← RealRadialTest.vector_sub (test i) (test j)]
    rw [← mul_add]
    exact ((test i).sub (test j)).norm_vector_le ha hq hn
      (add_nonneg (mul_nonneg hD (Real.exp_pos _).le) (mul_nonneg hD (Real.exp_pos _).le)) hsmall
  have hCauchy : CauchySeq V := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨p,hp⟩ := eventually_atTop.1 ((tendsto_order.1 hTiny).2 (ε/2) (by positivity))
    refine ⟨p, fun i hi j hj => (hDist i j).trans_lt ?_⟩
    linarith only [hp i hi, hp j hj]
  obtain ⟨z,hV⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hU : Tendsto U atTop (𝓝 0) := by
    have hRh : Tendsto (fun i => R i+1) atTop atTop := by
      refine tendsto_atTop.2 fun t => ?_
      filter_upwards [tendsto_atTop.1 hRlim t] with i hi
      exact hi.trans (le_add_of_nonneg_right zero_le_one)
    have hdecay := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hRh
    have hE' : Tendsto (fun i => (R i+1)^2*Real.exp (-R i)) atTop (𝓝 0) := by
      have h' : Tendsto (fun i => Real.exp 1*((R i+1)^2*Real.exp (-(R i+1)))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, mul_zero] using tendsto_const_nhds.mul hdecay
      convert h' using 1
      funext i
      rw [← mul_assoc, mul_comm (Real.exp 1), mul_assoc, ← Real.exp_add]
      congr 2
      ring
    have hDom : Tendsto (fun i => K*(2*C*D*((R i+1)^2*Real.exp (-R i))))
        atTop (𝓝 (K*(2*C*D*0))) := tendsto_const_nhds.mul (tendsto_const_nhds.mul hE')
    refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using hDom)
    refine Eventually.of_forall fun i => ?_
    have hi : ‖U i‖ ≤ K*(2*C*D*(R i+1)^2*Real.exp (-R i)) :=
      (error i).norm_vector_le ha hq hn (by positivity) (herror i)
    exact hi.trans_eq (by ring)
  refine ⟨z, le_of_tendsto hV.norm (Eventually.of_forall hVnorm), ?_⟩
  have hSourceLim : Tendsto (fun i => (1+lam) • V i+f.vector ha hq hn+U i) atTop
      (𝓝 ((1+lam) • z+f.vector ha hq hn)) := by
    simpa only [add_zero] using ((hV.const_smul (1+lam)).add tendsto_const_nhds).add hU
  exact tendsto_nhds_unique ((poincareResolvent q).continuous.continuousAt.tendsto.comp hSourceLim)
    (hV.congr' (Eventually.of_forall fun i => (hIdentity i).symm))
end H1.ShortC2
end
/- H1S1RealWhittaker -/
section
open MeasureTheory Real
namespace H1Spectrum
open H1Head.Spectrum
private noncomputable def realWhittaker (τ u : ℝ) : ℝ := radialBesselSolution (realBesselK τ) (2*π) u
private noncomputable def realWhittakerFirst (τ u : ℝ) : ℝ :=
  radialBesselFirst (realBesselK τ) (hyperbolicBesselMoment (fun t => cosh (τ*t)) 1) (2*π) u
theorem realWhittaker_pos {τ u : ℝ} (hτ : 0 ≤ τ) (hu : 0 < u) : 0 < realWhittaker τ u :=
  mul_pos (sqrt_pos.2 hu) (realBesselK_pos hτ (by positivity))
theorem continuousAt_realWhittaker {p : ℝ × ℝ} (hp : 0 < p.2) :
    ContinuousAt (fun q : ℝ × ℝ => realWhittaker q.1 q.2) p := by
  let g (q : ℝ × ℝ) := (q.1,2*π*q.2)
  have ha : ContinuousAt g p := by dsimp [g]; fun_prop
  have hb : ContinuousAt (fun q : ℝ × ℝ => realBesselK q.1 q.2) (g p) :=
    continuousAt_realBesselK (by dsimp [g]; positivity)
  exact (continuous_sqrt.comp continuous_snd).continuousAt.mul
    (hb.comp (f := g) ha)
theorem realWhittaker_derivatives {τ u : ℝ} (hτ : 0 ≤ τ) (hu : 0 < u) :
    HasDerivAt (realWhittaker τ) (realWhittakerFirst τ u) u ∧
      HasDerivAt (realWhittakerFirst τ)
        (((2*π)^2-(1/4-τ^2)/u^2)*realWhittaker τ u) u := by
  let K₁ := hyperbolicBesselMoment (fun t => cosh (τ*t)) 1
  let K₂ := hyperbolicBesselMoment (fun t => cosh (τ*t)) 2
  have h₁ (z : ℝ) (hz : 0 < z) : HasDerivAt (realBesselK τ) (K₁ z) z :=
    realBesselK_hasDerivAt hτ hz
  have h₂ (z : ℝ) (hz : 0 < z) : HasDerivAt K₁ (K₂ z) z :=
    hyperbolicBesselMoment_hasDerivAt (g := fun t => cosh (τ*t)) (by fun_prop) hτ
      (fun t ht => cosh_order_norm_bound (by rw [abs_of_nonneg hτ]) ht) hz 1
  obtain ⟨hd,hd',eq⟩ := radialBessel_solution_ode (a := 2*π) (by positivity) hu h₁ h₂
    (fun z hz => realBesselK_ode hτ hz)
  refine ⟨hd, ?_⟩
  change -u^2*radialBesselSecond (realBesselK τ) K₁ K₂ (2*π) u + (2*π*u)^2*realWhittaker τ u =
    (1/4-τ^2)*realWhittaker τ u at eq
  have hcalc : radialBesselSecond (realBesselK τ) K₁ K₂ (2*π) u =
      ((2*π)^2-(1/4-τ^2)/u^2)*realWhittaker τ u := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hu.ne')
    calc
      _ = (2*π*u)^2*realWhittaker τ u-(1/4-τ^2)*realWhittaker τ u := by linarith only [eq]
      _ = _ := by field_simp [hu.ne']
  exact hcalc ▸ hd'
theorem realWhittaker_scaled_lower {τ u B Y : ℝ} (hτ : 0 ≤ τ) (hu : 0 < u)
    (hY : 1 ≤ Y) (hB : u ≤ B/Y) :
    sqrt u*(exp (-(2*π*B*exp 1))/2)*Y^τ ≤ realWhittaker τ u := by
  have hY₀ : 0 < Y := zero_lt_one.trans_le hY
  have hz : 0 < 2*π*(Y*u) := by positivity
  have hfun (x : ℝ) : H1Head.Spectrum.realBesselK τ x = H1.ShortC2.besselKReal τ x := by
    unfold H1Head.Spectrum.realBesselK H1.ShortC2.besselKReal
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun v => by
      change exp (-(x*cosh v))*cosh (τ*v) = exp (-x*cosh v)*cosh (τ*v)
      rw [neg_mul]
  have harg : 2*π*(Y*u)/Y = 2*π*u := by field_simp
  have hlo := H1.ShortC2.besselKReal_scaled_lower hτ hz hY
  rw [harg, ← hfun] at hlo
  have hBu : Y*u ≤ B := by
    rw [mul_comm]
    exact (le_div_iff₀ hY₀).1 hB
  change _ ≤ sqrt u*H1Head.Spectrum.realBesselK τ (2*π*u)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ hlo) (sqrt_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (rpow_nonneg hY₀.le _)
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [neg_mul]
  refine exp_le_exp.mpr (neg_le_neg ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBu (by positivity)) (exp_pos _).le
theorem realWhittaker_exp_bound {B : ℝ} (hB : 0 ≤ B) : ∃ C > 0,
    ∀ τ ∈ Set.Icc 0 B, ∀ u ≥ 1,
      ‖realWhittaker τ u‖ + ‖realWhittakerFirst τ u‖ ≤ C*exp (-u) := by
  obtain ⟨C₀,hC₀,h₀⟩ := hyperbolicBesselMoment_high_bound 0 hB
  obtain ⟨C₁,hC₁,h₁⟩ := hyperbolicBesselMoment_high_bound 1 hB
  let a := 2*π
  have ha : 0 < a := by dsimp [a]; positivity
  have ha₂ : 2 ≤ a := by dsimp [a]; linarith [Real.pi_gt_three]
  refine ⟨2*C₀+a*C₁, by positivity, fun τ hτ u hu => ?_⟩
  have hu₀ : 0 ≤ u := zero_le_one.trans hu
  have hz : 1 ≤ a*u := hu.trans (le_mul_of_one_le_left hu₀ (by linarith))
  have hg : Measurable (fun t : ℝ => cosh (τ*t)) := by fun_prop
  have hb (t : ℝ) (ht : 0 ≤ t) : ‖cosh (τ*t)‖ ≤ exp (B*t) :=
    cosh_order_norm_bound (by rw [abs_of_nonneg hτ.1]; exact hτ.2) ht
  let K := realBesselK τ
  let K₁ := hyperbolicBesselMoment (fun t => cosh (τ*t)) 1
  have hK : ‖K (a*u)‖ ≤ C₀*exp (-(a*u)) := by
    rw [show K = _ from realBesselK_eq_moment τ]
    exact h₀ hg hb _ hz
  have hK₁ : ‖K₁ (a*u)‖ ≤ C₁*exp (-(a*u)) := h₁ hg hb _ hz
  have hroot : sqrt u ≤ u := sqrt_le_self_iff.mpr (Or.inr hu)
  have hroot₁ : 1 ≤ sqrt u := by simpa only [sqrt_one] using sqrt_le_sqrt hu
  have hinv : (2*sqrt u)⁻¹ ≤ u := by
    rw [← one_div]
    exact ((div_le_one (by positivity : 0 < 2*sqrt u)).2 (by linarith)).trans hu
  have hex : u*exp (-(a*u)) ≤ exp (-u) := calc
    _ ≤ exp u*exp (-(a*u)) := mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp u]) (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_add]
      exact exp_le_exp.mpr (by nlinarith only [mul_nonneg (sub_nonneg.mpr ha₂) hu₀])
  have hval : ‖realWhittaker τ u‖ ≤ C₀*exp (-u) := calc
    _ = sqrt u * ‖K (a*u)‖ := by
      change ‖sqrt u*K (a*u)‖ = _
      rw [norm_mul, Real.norm_of_nonneg (sqrt_nonneg _)]
    _ ≤ sqrt u*(C₀*exp (-(a*u))) := mul_le_mul_of_nonneg_left hK (sqrt_nonneg _)
    _ ≤ C₀*(u*exp (-(a*u))) := by
      rw [mul_left_comm C₀]
      exact mul_le_mul_of_nonneg_right hroot (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hex hC₀.le
  have hfirst : ‖realWhittakerFirst τ u‖ ≤ (C₀+a*C₁)*exp (-u) := calc
    _ ≤ (2*sqrt u)⁻¹ * ‖K (a*u)‖ + (a*sqrt u)*‖K₁ (a*u)‖ := by
      change ‖(2*sqrt u)⁻¹*K (a*u) + (a*sqrt u)*K₁ (a*u)‖ ≤ _
      simpa only [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (2*sqrt u)⁻¹),
        Real.norm_of_nonneg (mul_nonneg ha.le (sqrt_nonneg u))] using norm_add_le
          ((2*sqrt u)⁻¹*K (a*u)) ((a*sqrt u)*K₁ (a*u))
    _ ≤ u*(C₀*exp (-(a*u)))+(a*u)*(C₁*exp (-(a*u))) :=
      add_le_add (mul_le_mul hinv hK (norm_nonneg _) hu₀)
        (mul_le_mul (mul_le_mul_of_nonneg_left hroot ha.le) hK₁ (norm_nonneg _) (mul_nonneg ha.le hu₀))
    _ = (C₀+a*C₁)*(u*exp (-(a*u))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hex (by positivity)
  calc
    _ ≤ C₀*exp (-u)+(C₀+a*C₁)*exp (-u) := add_le_add hval hfirst
    _ = _ := by ring
end H1Spectrum
end
/- H1CSpectralMeasure -/
section
open scoped InnerProductSpace CompactlySupported
open CompactlySupportedContinuousMap MeasureTheory
namespace H1Spectrum
variable {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
private noncomputable def spectralFunctional (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (v : H) :
    C_c(spectrum ℝ T, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    { toFun := fun f => (⟪v, cfcHom hT f.toContinuousMap v⟫_ℂ).re
      map_add' := fun f g => by
        change (⟪v, cfcHom hT (f.toContinuousMap + g.toContinuousMap) v⟫_ℂ).re = _
        rw [map_add, ContinuousLinearMap.add_apply, inner_add_right, Complex.add_re]
      map_smul' := fun a f => by
        change (⟪v, cfcHom hT (a • f.toContinuousMap) v⟫_ℂ).re = _
        rw [map_smul, ContinuousLinearMap.smul_apply, inner_smul_right_eq_smul]
        simp only [Complex.smul_re, RingHom.id_apply] }
    (by
      intro f hf
      change 0 ≤ (⟪v, cfcHom hT f.toContinuousMap v⟫_ℂ).re
      let g : C(spectrum ℝ T, ℝ) :=
        ⟨fun x => Real.sqrt (f x), Real.continuous_sqrt.comp f.continuous⟩
      have hsq : g * g = f.toContinuousMap := by
        ext x
        exact Real.mul_self_sqrt (hf x)
      rw [← hsq, map_mul]
      change 0 ≤ (⟪v, cfcHom hT g (cfcHom hT g v)⟫_ℂ).re
      rw [← (cfcHom hT g).adjoint_inner_left, (cfcHom_predicate (R := ℝ) hT g).adjoint_eq]
      exact (sq_nonneg ‖cfcHom hT g v‖).trans_eq (norm_sq_eq_re_inner (𝕜 := ℂ) _))
private noncomputable def spectralMeasure (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (v : H) :
    Measure (spectrum ℝ T) :=
  RealRMK.rieszMeasure (spectralFunctional T hT v)
private instance (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (v : H) :
    (spectralMeasure T hT v).Regular :=
  RealRMK.regular_rieszMeasure _
theorem integral_spectralMeasure (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (v : H)
    (f : C(spectrum ℝ T, ℝ)) :
    ∫ x, f x ∂(spectralMeasure T hT v) = (⟪v, cfcHom hT f v⟫_ℂ).re := by
  exact RealRMK.integral_rieszMeasure (spectralFunctional T hT v)
    (continuousMapEquiv f)
theorem norm_multiplier_sq (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (v : H)
    (f : C(spectrum ℝ T, ℝ)) :
    ∫ x, (f x)^2 ∂(spectralMeasure T hT v) = ‖cfcHom hT f v‖^2 := by
  change ∫ x, (f ^ 2) x ∂(spectralMeasure T hT v) = _
  rw [integral_spectralMeasure, pow_two, map_mul]
  change (⟪v, cfcHom hT f (cfcHom hT f v)⟫_ℂ).re = _
  rw [← (cfcHom hT f).adjoint_inner_left, (cfcHom_predicate (R := ℝ) hT f).adjoint_eq]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
theorem spectralMeasure_mass (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (v : H) :
    (spectralMeasure T hT v).real Set.univ = ‖v‖^2 := by
  have h : (spectralMeasure T hT v).real Set.univ = (⟪v, v⟫_ℂ).re := by
    simpa only [ContinuousMap.one_apply, integral_const, smul_eq_mul, mul_one, map_one,
      ContinuousLinearMap.one_apply] using
      integral_spectralMeasure T hT v (1 : C(spectrum ℝ T, ℝ))
  exact h.trans (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm
end H1Spectrum
end
/- H1CSpectralBandComparison -/
section
open Filter MeasureTheory Topology
namespace H1Spectrum
variable {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem norm_cutoff_le_of_pointwise (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (f g : C(spectrum ℝ T, ℝ)) (v : H) {B : ℝ} (hB : 0 ≤ B)
    (hpoint : ∀ x, |f x| ≤ B * |g x|) :
    ‖cfcHom hT f v‖ ≤ B * ‖cfcHom hT g v‖ := by
  let μ := spectralMeasure T hT v
  have hf : Integrable (fun x => (f x)^2) μ :=
    (f.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg : Integrable (fun x => (g x)^2) μ :=
    (g.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsq : ∀ x, (f x)^2 ≤ B^2 * (g x)^2 := by
    intro x
    calc
      (f x)^2 = |f x|^2 := (sq_abs _).symm
      _ ≤ (B * |g x|)^2 := pow_le_pow_left₀ (abs_nonneg _) (hpoint x) 2
      _ = B^2 * (g x)^2 := by rw [mul_pow, sq_abs]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (norm_nonneg _))).mp
  calc
    ‖cfcHom hT f v‖^2 = ∫ x, (f x)^2 ∂μ := (norm_multiplier_sq T hT v f).symm
    _ ≤ ∫ x, B^2 * (g x)^2 ∂μ :=
      integral_mono hf (hg.const_mul _) hsq
    _ = (B * ‖cfcHom hT g v‖)^2 := by
      rw [integral_const_mul, norm_multiplier_sq, mul_pow]
end H1Spectrum
end
/- H1S1ExceptionalBand -/
section
namespace H1Spectrum
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
private def resolventBesselOrder (r : ℝ) : ℝ := Real.sqrt (5/4 - (max r (1/2))⁻¹)
theorem continuous_resolventBesselOrder : Continuous resolventBesselOrder := by
  apply Real.continuous_sqrt.comp
  exact continuous_const.sub ((continuous_id.max continuous_const).inv₀
    (fun r => (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_right r _)).ne'))
private def exceptionalCutoffWeight (T : H →L[ℂ] H) (cutoff : C(spectrum ℝ T, ℝ))
    (Y : ℝ) (hY : 0 < Y) : C(spectrum ℝ T, ℝ) :=
  cutoff * ⟨fun r => Y ^ resolventBesselOrder (r : ℝ),
    continuous_const.rpow (continuous_resolventBesselOrder.comp continuous_subtype_val)
      (fun _ => Or.inl hY.ne')⟩
end
end H1Spectrum
end
/- H1CSpectralLocalization -/
section
open scoped InnerProductSpace
open MeasureTheory
namespace H1Spectrum
variable {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem sum_norm_multiplier_sq_le (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    {ι : Type*} (s : Finset ι) (f : ι → C(spectrum ℝ T, ℝ))
    {B : ℝ} (hpoint : ∀ x, ∑ i ∈ s, (f i x)^2 ≤ B^2) (v : H) :
    ∑ i ∈ s, ‖cfcHom hT (f i) v‖^2 ≤ B^2 * ‖v‖^2 := by
  let μ := spectralMeasure T hT v
  have hi (i : ι) : Integrable (fun x => (f i x)^2) μ :=
    ((f i).continuous.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hc : Integrable (fun _ : spectrum ℝ T => B^2) μ :=
    continuous_const.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    ∑ i ∈ s, ‖cfcHom hT (f i) v‖^2 =
        ∫ x, ∑ i ∈ s, (f i x)^2 ∂μ := by
      rw [integral_finsetSum s (fun i _ => hi i)]
      exact Finset.sum_congr rfl fun i _ => (norm_multiplier_sq T hT v (f i)).symm
    _ ≤ ∫ _ : spectrum ℝ T, B^2 ∂μ :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _) hc (Filter.Eventually.of_forall hpoint)
    _ = B^2 * ‖v‖^2 := by
      rw [integral_const, smul_eq_mul, spectralMeasure_mass, mul_comm]
theorem norm_sum_multipliers_le (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    {ι : Type*} (s : Finset ι) (f : ι → C(spectrum ℝ T, ℝ)) (v : ι → H)
    {B : ℝ} (hB : 0 ≤ B) (hpoint : ∀ x, ∑ i ∈ s, (f i x)^2 ≤ B^2) :
    ‖∑ i ∈ s, cfcHom hT (f i) (v i)‖ ≤ B * Real.sqrt (∑ i ∈ s, ‖v i‖^2) := by
  let A (i : ι) : H →L[ℂ] H := cfcHom hT (f i)
  let z : H := ∑ i ∈ s, A i (v i)
  let K : ℝ := ∑ i ∈ s, ‖v i‖^2
  change ‖z‖ ≤ B * Real.sqrt K
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hz : ‖z‖ = 0
  · rw [hz]
    exact mul_nonneg hB (Real.sqrt_nonneg _)
  have hp : 0 < ‖z‖^2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
  have hA (i : ι) : (A i).adjoint = A i :=
    (cfcHom_predicate (R := ℝ) hT (f i)).adjoint_eq
  have hinner : ‖z‖^2 ≤ ∑ i ∈ s, ‖A i z‖ * ‖v i‖ := by
    calc
      ‖z‖^2 = (⟪z, z⟫_ℂ).re := norm_sq_eq_re_inner (𝕜 := ℂ) z
      _ = ∑ i ∈ s, (⟪z, A i (v i)⟫_ℂ).re := by
        change (⟪z, ∑ i ∈ s, A i (v i)⟫_ℂ).re = _
        rw [inner_sum]
        exact map_sum Complex.reCLM (fun i => ⟪z, A i (v i)⟫_ℂ) s
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
        rw [← (A i).adjoint_inner_left, hA i]
        exact re_inner_le_norm (𝕜 := ℂ) _ _
  have hsquare : ‖z‖^2 ≤ B^2 * K := by
    have hc := calc
      (‖z‖^2)^2 ≤ (∑ i ∈ s, ‖A i z‖ * ‖v i‖)^2 :=
        pow_le_pow_left₀ (sq_nonneg _) hinner 2
      _ ≤ (∑ i ∈ s, ‖A i z‖^2) * K :=
        Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖A i z‖) (fun i => ‖v i‖)
      _ ≤ (B^2 * ‖z‖^2) * K := by
        apply mul_le_mul_of_nonneg_right _ hK
        exact sum_norm_multiplier_sq_le T hT s f hpoint z
    apply (mul_le_mul_iff_left₀ hp).mp
    simpa only [pow_two, mul_assoc, mul_left_comm, mul_comm] using hc
  calc
    ‖z‖ = Real.sqrt (‖z‖^2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (B^2 * K) := Real.sqrt_le_sqrt hsquare
    _ = B * Real.sqrt K := by rw [Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB]
theorem frozen_multiplier_apply (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (f : C(spectrum ℝ T, ℝ)) (r : ℝ) (v : H) :
    cfcHom hT f (r • v - T v) =
      cfcHom hT (f * (ContinuousMap.const _ r -
        (ContinuousMap.id ℝ).restrict (spectrum ℝ T))) v := by
  rw [map_mul]
  change _ = cfcHom hT f (cfcHom hT (ContinuousMap.const _ r -
    (ContinuousMap.id ℝ).restrict (spectrum ℝ T)) v)
  have hconst : cfcHom hT (ContinuousMap.const (spectrum ℝ T) r) =
      algebraMap ℝ (H →L[ℂ] H) r := (cfcHom hT).commutes r
  have hsub :
      cfcHom hT (ContinuousMap.const _ r - (ContinuousMap.id ℝ).restrict (spectrum ℝ T)) =
        algebraMap ℝ (H →L[ℂ] H) r - T := by
    rw [map_sub, hconst, cfcHom_id (R := ℝ) hT]
  rw [hsub, ContinuousLinearMap.sub_apply, Algebra.algebraMap_eq_smul_one,
    ContinuousLinearMap.smul_apply]
  rfl
theorem norm_frozen_partition_error (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    {ι : Type*} (s : Finset ι) (p : ι → C(spectrum ℝ T, ℝ))
    (f a b : C(spectrum ℝ T, ℝ)) (r a₀ b₀ : ι → ℝ)
    (z u v : H) (w : ι → H)
    {bound : ℝ} (hbnd : 0 ≤ bound)
    (hpart : ∑ i ∈ s, p i = f)
    (hfixed : ∀ i ∈ s, z = a₀ i • u + b₀ i • v + (r i • w i - T (w i)))
    (hoverlap : ∀ x : spectrum ℝ T,
      ∑ i ∈ s, (p i x * (r i - (x : ℝ)))^2 ≤ bound^2) :
    ‖cfcHom hT f z - cfcHom hT (f * a) u - cfcHom hT (f * b) v‖ ≤
      ‖(∑ i ∈ s, a₀ i • p i) - f * a‖ * ‖u‖ +
      ‖(∑ i ∈ s, b₀ i • p i) - f * b‖ * ‖v‖ +
      bound * Real.sqrt (∑ i ∈ s, ‖w i‖^2) := by
  let err (i : ι) : C(spectrum ℝ T, ℝ) :=
    p i * (ContinuousMap.const _ (r i) - (ContinuousMap.id ℝ).restrict (spectrum ℝ T))
  let aApprox : C(spectrum ℝ T, ℝ) := ∑ i ∈ s, a₀ i • p i
  let bApprox : C(spectrum ℝ T, ℝ) := ∑ i ∈ s, b₀ i • p i
  let remainder : H := ∑ i ∈ s, cfcHom hT (err i) (w i)
  have real_smul (L : H →L[ℂ] H) (a : ℝ) (x : H) :
      L (a • x) = a • L x := by
    change L ((a : ℂ) • x) = (a : ℂ) • L x
    exact map_smul L (a : ℂ) x
  have hsplit :
      cfcHom hT f z = cfcHom hT aApprox u + cfcHom hT bApprox v + remainder := by
    rw [← hpart]
    simp only [aApprox, bApprox, remainder, map_sum, ContinuousLinearMap.sum_apply,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hfixed i hi]
    simp only [map_add, map_smul, real_smul, ContinuousLinearMap.smul_apply, err,
      frozen_multiplier_apply]
  have hrearrange :
      cfcHom hT f z - cfcHom hT (f * a) u - cfcHom hT (f * b) v =
        cfcHom hT (aApprox - f * a) u + cfcHom hT (bApprox - f * b) v + remainder := by
    rw [hsplit]
    simp only [map_sub, ContinuousLinearMap.sub_apply]
    abel
  have hrem : ‖remainder‖ ≤ bound * Real.sqrt (∑ i ∈ s, ‖w i‖^2) := by
    refine norm_sum_multipliers_le T hT s err w hbnd ?_
    intro x
    simpa [err] using hoverlap x
  have hbound (g : C(spectrum ℝ T, ℝ)) (x : H) :
      ‖cfcHom hT g x‖ ≤ ‖g‖ * ‖x‖ := by
    simpa only [norm_cfcHom T g hT] using (cfcHom hT g).le_opNorm x
  rw [hrearrange]
  apply (norm_add_le _ _).trans
  apply add_le_add _ hrem
  exact (norm_add_le _ _).trans (add_le_add (hbound _ _) (hbound _ _))
end H1Spectrum
end
/- H1CSpectralIdentification -/
section
open scoped InnerProductSpace
namespace H1Spectrum
private noncomputable def clip (x : ℝ) : ℝ := min 1 (max 0 x)
private noncomputable def meshWeight (i : ℕ) (x : ℝ) : ℝ :=
  clip ((i : ℝ) + 1 - x) - clip ((i : ℝ) - x)
theorem continuous_meshWeight (i : ℕ) : Continuous (meshWeight i) := by
  unfold meshWeight clip
  fun_prop
theorem clip_mono : Monotone clip := fun _ _ h =>
  min_le_min le_rfl (max_le_max le_rfl h)
theorem clip_of_nonpos {x : ℝ} (hx : x ≤ 0) : clip x = 0 := by
  simp [clip, max_eq_left hx]
theorem clip_of_one_le {x : ℝ} (hx : 1 ≤ x) : clip x = 1 := by
  exact min_eq_left (hx.trans (le_max_right 0 x))
theorem meshWeight_nonneg (i : ℕ) (x : ℝ) : 0 ≤ meshWeight i x :=
  sub_nonneg.mpr (clip_mono (by linarith))
theorem abs_lt_one_of_meshWeight_ne_zero {i : ℕ} {x : ℝ}
    (h : meshWeight i x ≠ 0) : |(i : ℝ) - x| < 1 := by
  apply abs_lt.mpr
  constructor
  · by_contra! hlow
    apply h
    rw [meshWeight, clip_of_nonpos (by linarith), clip_of_nonpos (by linarith), sub_self]
  · by_contra! hhigh
    apply h
    rw [meshWeight, clip_of_one_le (by linarith), clip_of_one_le hhigh, sub_self]
theorem sum_meshWeight (n : ℕ) {x : ℝ} (h₀ : 0 ≤ x) (hn : x ≤ n) :
    ∑ i ∈ Finset.range (n + 1), meshWeight i x = 1 := by
  have telescope (m : ℕ) :
      ∑ i ∈ Finset.range m, meshWeight i x = clip ((m : ℝ) - x) - clip (-x) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, meshWeight, Nat.cast_succ]
      ring
  rw [telescope, clip_of_one_le (by push_cast; linarith),
    clip_of_nonpos (neg_nonpos.mpr h₀), sub_zero]
variable {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem cutoff_eq_of_radial_resolvent (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    {lo hi : ℝ} (hband : lo < hi) (f : C(spectrum ℝ T, ℝ))
    (a b : C(ℝ, ℝ)) (z u v : H) (w : ℝ → H) {W : ℝ} (hW : 0 ≤ W)
    (hcut : ∀ x : spectrum ℝ T, (x : ℝ) ∉ Set.Icc lo hi → f x = 0)
    (hw : ∀ x ∈ Set.Icc lo hi, ‖w x‖ ≤ W)
    (hweak : ∀ x ∈ Set.Icc lo hi,
      z = a x • u + b x • v + (x • w x - T (w x))) :
    cfcHom hT f z = cfcHom hT (f * a.restrict (spectrum ℝ T)) u +
      cfcHom hT (f * b.restrict (spectrum ℝ T)) v := by
  let A := a.restrict (spectrum ℝ T)
  let B := b.restrict (spectrum ℝ T)
  let error : H := cfcHom hT f z - cfcHom hT (f * A) u - cfcHom hT (f * B) v
  have hzero : ‖error‖ = 0 := by
    apply le_antisymm _ (norm_nonneg _)
    apply le_of_forall_pos_le_add
    intro ε hε
    rw [zero_add]
    let E := ε / (2 * (1 + ‖f‖ * (‖u‖ + ‖v‖)))
    have hE : 0 < E := by dsimp [E]; positivity
    let d := hi - lo
    have hd : 0 < d := sub_pos.mpr hband
    have hcompact : IsCompact (Set.Icc lo hi) := isCompact_Icc
    obtain ⟨δa, hδa, ha⟩ := Metric.uniformContinuousOn_iff.mp
      (hcompact.uniformContinuousOn_of_continuous a.continuous.continuousOn) E hE
    obtain ⟨δb, hδb, hb⟩ := Metric.uniformContinuousOn_iff.mp
      (hcompact.uniformContinuousOn_of_continuous b.continuous.continuousOn) E hE
    let δ := min δa δb
    have hδ : 0 < δ := lt_min hδa hδb
    obtain ⟨k, hk⟩ := exists_nat_gt (max 1 (max (d / δ) (4 * ‖f‖ * d * W / ε)))
    have hk₁ : 1 < (k : ℝ) := (le_max_left _ _).trans_lt hk
    have hk₀ : 0 < (k : ℝ) := zero_lt_one.trans hk₁
    let n : ℕ := k * k
    have hn : 0 < (n : ℝ) := by simpa [n, Nat.cast_mul] using mul_pos hk₀ hk₀
    have hkn : (k : ℝ) ≤ n := by
      simpa [n, Nat.cast_mul] using mul_le_mul_of_nonneg_left hk₁.le hk₀.le
    let step := d / (n : ℝ)
    have hstep : 0 < step := div_pos hd hn
    have hstep_lt : step < δ := by
      apply (div_lt_iff₀ hn).mpr
      rw [mul_comm δ]
      apply (div_lt_iff₀ hδ).mp
      exact ((le_max_left (d / δ) _).trans (le_max_right _ _)).trans_lt (hk.trans_le hkn)
    let indices := Finset.range (n + 1)
    let center (i : ℕ) := lo + step * (i : ℝ)
    let scale (x : ℝ) := (n : ℝ) * ((x - lo) / d)
    let weight (i : ℕ) (x : spectrum ℝ T) := meshWeight i (scale x)
    let p (i : ℕ) : C(spectrum ℝ T, ℝ) :=
      ⟨fun x => f x * weight i x, f.continuous.mul
        ((continuous_meshWeight i).comp (by
          change Continuous (fun x : spectrum ℝ T => (n : ℝ) * (((x : ℝ) - lo) / d))
          fun_prop))⟩
    have hcenter (i : ℕ) (hi' : i ∈ indices) : center i ∈ Set.Icc lo hi := by
      have hle : (i : ℝ) ≤ n := by
        exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi')
      have hidentity : step * (n : ℝ) = d := div_mul_cancel₀ d hn.ne'
      refine ⟨le_add_of_nonneg_right (mul_nonneg hstep.le (Nat.cast_nonneg _)), ?_⟩
      change lo + step * (i : ℝ) ≤ hi
      calc
        _ ≤ lo + step * (n : ℝ) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hle hstep.le)
        _ = lo + d := congrArg (lo + ·) hidentity
        _ = hi := by dsimp [d]; ring
    have hsum (x : spectrum ℝ T) (hx : (x : ℝ) ∈ Set.Icc lo hi) :
        ∑ i ∈ indices, weight i x = 1 := by
      have h₀ : 0 ≤ scale x := mul_nonneg hn.le (div_nonneg (sub_nonneg.mpr hx.1) hd.le)
      have hle : scale x ≤ (n : ℝ) := calc
        scale x ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one hd).mpr (sub_le_sub_right hx.2 lo)) hn.le
        _ = n := mul_one _
      exact sum_meshWeight n h₀ hle
    have hpart : ∑ i ∈ indices, p i = f := by
      ext x
      simp only [ContinuousMap.sum_apply]
      change ∑ i ∈ indices, f x * weight i x = f x
      rw [← Finset.mul_sum]
      by_cases hx : (x : ℝ) ∈ Set.Icc lo hi
      · rw [hsum x hx, mul_one]
      · rw [hcut x hx, zero_mul]
    have hdist (i : ℕ) (x : spectrum ℝ T) (hp : weight i x ≠ 0) :
        |center i - (x : ℝ)| < step := by
      have hrepr : center i - (x : ℝ) = step * ((i : ℝ) - scale x) := by
        dsimp [center, step, scale]
        field_simp [hn.ne', hd.ne']
        <;> ring
      rw [hrepr, abs_mul, abs_of_pos hstep]
      exact (mul_lt_mul_of_pos_left (abs_lt_one_of_meshWeight_ne_zero hp) hstep).trans_eq
        (mul_one _)
    have hcoeff (c : C(ℝ, ℝ))
        (hc : ∀ x ∈ Set.Icc lo hi, ∀ y ∈ Set.Icc lo hi, dist x y < δ → dist (c x) (c y) < E) :
        ‖(∑ i ∈ indices, c (center i) • p i) - f * c.restrict (spectrum ℝ T)‖ ≤
          E * ‖f‖ := by
      apply (ContinuousMap.norm_le _ (mul_nonneg hE.le (norm_nonneg f))).2
      intro x
      change ‖(∑ i ∈ indices, c (center i) • p i) x - f x * c (x : ℝ)‖ ≤ E * ‖f‖
      simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
      change ‖(∑ i ∈ indices, c (center i) * (f x * weight i x)) - f x * c (x : ℝ)‖ ≤
        E * ‖f‖
      by_cases hx : (x : ℝ) ∈ Set.Icc lo hi
      · have heval : (∑ i ∈ indices, c (center i) * (f x * weight i x)) - f x * c (x : ℝ) =
            ∑ i ∈ indices, (c (center i) - c (x : ℝ)) * (f x * weight i x) := by
          simp only [sub_mul, Finset.sum_sub_distrib, ← mul_assoc]
          rw [← Finset.mul_sum, hsum x hx, mul_one, mul_comm (c (x : ℝ)) (f x)]
        rw [heval]
        apply (norm_sum_le _ _).trans
        calc
          ∑ i ∈ indices, ‖(c (center i) - c (x : ℝ)) * (f x * weight i x)‖ ≤
              ∑ i ∈ indices, (E * ‖f‖) * weight i x := by
            apply Finset.sum_le_sum
            intro i hi'
            have hpos := meshWeight_nonneg i (scale x)
            by_cases hp : weight i x = 0
            · simp [hp]
            · have hdist' : dist (center i) (x : ℝ) < δ := by
                rw [Real.dist_eq]
                exact (hdist i x hp).trans hstep_lt
              have hdiff := hc (center i) (hcenter i hi') (x : ℝ) hx hdist'
              rw [dist_eq_norm] at hdiff
              rw [norm_mul, norm_mul, Real.norm_eq_abs (weight i x), abs_of_nonneg hpos,
                ← mul_assoc]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul hdiff.le (f.norm_coe_le_norm x) (norm_nonneg _) hE.le) hpos
          _ = E * ‖f‖ := by rw [← Finset.mul_sum, hsum x hx, mul_one]
      · simpa [hcut x hx] using mul_nonneg hE.le (norm_nonneg f)
    have hrow (x : spectrum ℝ T) :
        ∑ i ∈ indices, (p i x * (center i - (x : ℝ))) ^ 2 ≤ (‖f‖ * step) ^ 2 := by
      have hM : 0 ≤ ‖f‖ * step := mul_nonneg (norm_nonneg _) hstep.le
      by_cases hx : (x : ℝ) ∈ Set.Icc lo hi
      · calc
          ∑ i ∈ indices, (p i x * (center i - (x : ℝ))) ^ 2 ≤
              ∑ i ∈ indices, (‖f‖ * step) ^ 2 * weight i x := by
            apply Finset.sum_le_sum
            intro i hi'
            have hpos := meshWeight_nonneg i (scale x)
            have hone : weight i x ≤ 1 := by
              rw [← hsum x hx]
              exact Finset.single_le_sum (fun j _ => meshWeight_nonneg j (scale x)) hi'
            by_cases hp : weight i x = 0
            · simp [p, hp]
            · have hc : |p i x * (center i - (x : ℝ))| ≤ (‖f‖ * step) * weight i x := calc
                _ = (‖f x‖ * |center i - (x : ℝ)|) * weight i x := by
                  change |(f x * weight i x) * (center i - (x : ℝ))| = _
                  rw [abs_mul, abs_mul, abs_of_nonneg hpos, Real.norm_eq_abs]
                  ring
                _ ≤ _ := mul_le_mul_of_nonneg_right
                  (mul_le_mul (f.norm_coe_le_norm x) (hdist i x hp).le (abs_nonneg _)
                    (norm_nonneg _)) hpos
              calc
                _ = |p i x * (center i - (x : ℝ))| ^ 2 := (sq_abs _).symm
                _ ≤ ((‖f‖ * step) * weight i x) ^ 2 :=
                  pow_le_pow_left₀ (abs_nonneg _) hc 2
                _ = (‖f‖ * step) ^ 2 * (weight i x)^2 := mul_pow _ _ _
                _ ≤ _ := mul_le_mul_of_nonneg_left
                  (by simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right hone hpos)
                  (sq_nonneg _)
          _ = (‖f‖ * step) ^ 2 := by rw [← Finset.mul_sum, hsum x hx, mul_one]
      · simp [p, hcut x hx, sq_nonneg]
    have hest := norm_frozen_partition_error T hT indices p f A B center
      (a ∘ center) (b ∘ center) z u v (w ∘ center) (mul_nonneg (norm_nonneg _) hstep.le)
      hpart (fun i hi' => hweak (center i) (hcenter i hi')) hrow
    have hsum_sq : ∑ i ∈ indices, ‖w (center i)‖^2 ≤ ((k : ℝ) + 1)^2 * W^2 := calc
      _ ≤ ∑ _i ∈ indices, W^2 := Finset.sum_le_sum fun i hi' =>
        pow_le_pow_left₀ (norm_nonneg _) (hw _ (hcenter i hi')) 2
      _ = ((n : ℝ) + 1) * W^2 := by simp [indices]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg W)
        simp only [n, Nat.cast_mul]
        nlinarith
    have hsqrt : Real.sqrt (∑ i ∈ indices, ‖w (center i)‖^2) ≤ ((k : ℝ) + 1) * W :=
      Real.sqrt_le_iff.mpr ⟨mul_nonneg (by positivity) hW,
        hsum_sq.trans_eq (mul_pow _ _ _).symm⟩
    have hsmall_row : (‖f‖ * step) * (((k : ℝ) + 1) * W) ≤ ε / 2 := calc
      _ ≤ (‖f‖ * step) * ((2 * (k : ℝ)) * W) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (norm_nonneg _) hstep.le)
        exact mul_le_mul_of_nonneg_right (by linarith) hW
      _ = (2 * ‖f‖ * d * W) / (k : ℝ) := by
        dsimp [step, n]
        push_cast
        field_simp [hk₀.ne']
        <;> ring
      _ ≤ ε / 2 := by
        have h := ((le_max_right (d / δ) _).trans (le_max_right (1 : ℝ) _)).trans_lt hk
        have hh := (div_lt_iff₀ hε).mp h
        apply (div_le_iff₀ hk₀).mpr
        linarith
    have hsmall_coeff : E * ‖f‖ * ‖u‖ + E * ‖f‖ * ‖v‖ ≤ ε / 2 := by
      have hden : 0 < 2 * (1 + ‖f‖ * (‖u‖ + ‖v‖)) := by positivity
      calc
        _ = (ε * (‖f‖ * (‖u‖ + ‖v‖))) / (2 * (1 + ‖f‖ * (‖u‖ + ‖v‖))) := by
          dsimp [E]
          ring
        _ ≤ _ := by
          apply (div_le_iff₀ hden).mpr
          nlinarith
    have hac := hcoeff a (fun x hx y hy hxy => ha x hx y hy (hxy.trans_le (min_le_left _ _)))
    have hbc := hcoeff b (fun x hx y hy hxy => hb x hx y hy (hxy.trans_le (min_le_right _ _)))
    calc
      ‖error‖ ≤ _ := hest
      _ ≤ (E * ‖f‖ * ‖u‖ + E * ‖f‖ * ‖v‖) +
          (‖f‖ * step) * (((k : ℝ) + 1) * W) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_right hac (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hbc (norm_nonneg _)))
          (mul_le_mul_of_nonneg_left hsqrt (mul_nonneg (norm_nonneg _) hstep.le))
      _ ≤ _ := by linarith
  have heq : error = 0 := norm_eq_zero.mp hzero
  exact (sub_eq_iff_eq_add.mp (sub_eq_zero.mp heq)).trans (add_comm _ _)
end H1Spectrum
end
/- H1CSpectralRadialLimit -/
section
open Filter Topology
namespace H1Spectrum
variable {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem cfcHom_commute_operator (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (f : C(spectrum ℝ T, ℝ)) (v : H) :
    T (cfcHom hT f v) = cfcHom hT f (T v) := by
  let coord : C(spectrum ℝ T, ℝ) := (ContinuousMap.id ℝ).restrict (spectrum ℝ T)
  have hc : cfcHom hT coord = T := cfcHom_id (R := ℝ) hT
  have hcomm : T * cfcHom hT f = cfcHom hT f * T := calc
    T * cfcHom hT f = cfcHom hT coord * cfcHom hT f :=
      congrArg (fun S : H →L[ℂ] H => S * cfcHom hT f) hc.symm
    _ = cfcHom hT (coord * f) := (map_mul (cfcHom hT) coord f).symm
    _ = cfcHom hT (f * coord) := by rw [mul_comm coord f]
    _ = cfcHom hT f * cfcHom hT coord := map_mul (cfcHom hT) f coord
    _ = cfcHom hT f * T := congrArg (fun S : H →L[ℂ] H => cfcHom hT f * S) hc
  exact congrArg (fun S : H →L[ℂ] H => S v) hcomm
private theorem norm_cfcHom_apply_le (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (f : C(spectrum ℝ T, ℝ)) (v : H) : ‖cfcHom hT f v‖ ≤ ‖f‖ * ‖v‖ := by
  simpa only [norm_cfcHom T f hT] using (cfcHom hT f).le_opNorm v
theorem radial_resolvent_corrector (T : H →L[ℂ] H) (z u v p : H)
    {lo r a b B : ℝ} (hlo : 0 < lo) (hlor : lo ≤ r) (hB : ‖p‖ ≤ B)
    (hweak : T (r⁻¹ • p + (z - a • u - b • v)) = p) :
    (T z = a • T u + b • T v + (r • (r⁻¹ • p) - T (r⁻¹ • p))) ∧
      ‖r⁻¹ • p‖ ≤ B / lo := by
  have hr : 0 < r := hlo.trans_le hlor
  refine ⟨?_, ?_⟩
  · calc
      T z = a • T u + b • T v +
          (T (r⁻¹ • p + (z - a • u - b • v)) - T (r⁻¹ • p)) := by
        rw [map_add, map_sub, map_sub, T.map_smul_of_tower a u, T.map_smul_of_tower b v]
        abel
      _ = _ := by rw [hweak, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  · calc
      ‖r⁻¹ • p‖ = r⁻¹ * ‖p‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr.le)]
      _ ≤ r⁻¹ * B := mul_le_mul_of_nonneg_left hB (inv_nonneg.mpr hr.le)
      _ ≤ lo⁻¹ * B := by
        apply mul_le_mul_of_nonneg_right _ ((norm_nonneg p).trans hB)
        simpa only [one_div] using one_div_le_one_div_of_le hlo hlor
      _ = B / lo := by rw [div_eq_mul_inv, mul_comm]
theorem cutoff_eq_of_energy_radial_resolvent (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (hTinj : Function.Injective T) {lo hi : ℝ} (hband : lo < hi)
    (f : C(spectrum ℝ T, ℝ)) (a b : C(ℝ, ℝ)) (z u v : H) (w : ℝ → H)
    {W : ℝ} (hW : 0 ≤ W)
    (hcut : ∀ x : spectrum ℝ T, (x : ℝ) ∉ Set.Icc lo hi → f x = 0)
    (hw : ∀ x ∈ Set.Icc lo hi, ‖w x‖ ≤ W)
    (hweak : ∀ x ∈ Set.Icc lo hi,
      T z = a x • T u + b x • T v + (x • w x - T (w x))) :
    cfcHom hT f z = cfcHom hT (f * a.restrict (spectrum ℝ T)) u +
      cfcHom hT (f * b.restrict (spectrum ℝ T)) v := by
  apply hTinj
  simpa only [map_add, cfcHom_commute_operator] using
    cutoff_eq_of_radial_resolvent T hT hband f a b (T z) (T u) (T v) w hW hcut hw hweak
private theorem norm_cutoff_near_zero_le (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (f : C(spectrum ℝ T, ℝ)) (v w : H) {δ : ℝ}
    (hδ : 0 ≤ δ) (hf : ∀ x : spectrum ℝ T, |f x| ≤ 1)
    (hs : ∀ x : spectrum ℝ T, |(x : ℝ)| * |f x| ≤ δ) :
    ‖cfcHom hT f v‖ ≤ ‖v - T w‖ + δ * ‖w‖ := by
  let coord : C(spectrum ℝ T, ℝ) := (ContinuousMap.id ℝ).restrict (spectrum ℝ T)
  have hc : cfcHom hT coord = T := cfcHom_id (R := ℝ) hT
  have hf' : ‖f‖ ≤ 1 := (ContinuousMap.norm_le f zero_le_one).2 fun x => by
    simpa only [Real.norm_eq_abs] using hf x
  have hs' : ‖coord * f‖ ≤ δ := (ContinuousMap.norm_le (coord * f) hδ).2 fun x => by
    rw [Real.norm_eq_abs, ContinuousMap.mul_apply, abs_mul]
    change |(x : ℝ)| * |f x| ≤ δ
    exact hs x
  have hsplit : cfcHom hT f v = cfcHom hT f (v - T w) + cfcHom hT (coord * f) w := by
    have hr : cfcHom hT (coord * f) w = cfcHom hT f (T w) := by
      rw [map_mul]
      change cfcHom hT coord (cfcHom hT f w) = cfcHom hT f (T w)
      exact (congrArg (fun S : H →L[ℂ] H => S (cfcHom hT f w)) hc).trans
        (cfcHom_commute_operator T hT f w)
    rw [hr, map_sub, sub_add_cancel]
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_cfcHom_apply_le T hT _ _).trans (by
      calc
        ‖f‖ * ‖v - T w‖ ≤ 1 * ‖v - T w‖ :=
          mul_le_mul_of_nonneg_right hf' (norm_nonneg _)
        _ = ‖v - T w‖ := one_mul _))
    ((norm_cfcHom_apply_le T hT _ _).trans (mul_le_mul_of_nonneg_right hs' (norm_nonneg _))))
end H1Spectrum
end
/- H1S1ExceptionalMultiplier -/
section
open Filter Set Topology
open scoped InnerProductSpace
open H1.ShortC2
namespace H1Spectrum
noncomputable section
private def hilbertRealMultiplier {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (g : C(spectrum ℝ T,ℝ)) : H →L[ℂ] H :=
  cfcHom hT g
private def poincareSpectralMultiplier (q : ℕ) (g : C(spectrum ℝ (poincareResolvent q),ℝ)) :
    PoincareSpectralSpace q →L[ℂ] PoincareSpectralSpace q :=
  hilbertRealMultiplier (poincareResolvent q) (poincareResolvent_properties q).2.1.isSelfAdjoint g
end
end H1Spectrum
end
/- H1CShortC2PoincareSeedLayer -/
section
open Set MeasureTheory Matrix ModularGroup UpperHalfPlane
open scoped ENNReal MatrixGroups
namespace H1.ShortC2
theorem poincareRadialSeed_translation_invariant (q : ℕ) (s : Finset ℤ)
    (c : ℤ → ℂ) (φ : ℝ → ℂ) (k : translationSubgroup q) (z : ℍ) :
    poincareRadialSeed s c φ ((k • z).re,(k • z).im) =
      poincareRadialSeed s c φ (z.re,z.im) := by
  obtain ⟨j,rfl⟩ := (effectiveTranslation q).rangeRestrict_surjective k
  change poincareRadialSeed s c φ ((T ^ j.toAdd • z).re,(T ^ j.toAdd • z).im) = _
  rw [ModularGroup.re_T_zpow_smul, ModularGroup.im_T_zpow_smul]
  simp only [poincareRadialSeed, poincarePhase_add_integer]
theorem poincareRadialSeed_layer_support {N a b : ℝ}
    (hN : 0 < N) {s : Finset ℤ} (hs : ∀ n ∈ s, N ≤ (n.natAbs : ℝ) ∧ (n.natAbs : ℝ) ≤ 2*N)
    (c : ℤ → ℂ) {φ : ℝ → ℂ} (hφ : ∀ u, φ u ≠ 0 → a ≤ u ∧ u ≤ b) (z : ℍ)
    (hz : poincareRadialSeed s c φ (z.re,z.im) ≠ 0) : a/(2*N) ≤ z.im ∧ z.im ≤ b/N := by
  have hne : ∃ n ∈ s, φ ((n.natAbs : ℝ)*z.im) ≠ 0 := by
    by_contra! hAll
    apply hz
    exact Finset.sum_eq_zero fun n hn => by
      simp only [poincareAmplitude, hAll n hn, mul_zero, zero_div, zero_mul]
  obtain ⟨n,hn,hzφ⟩ := hne
  obtain ⟨hL,hU⟩ := hφ _ hzφ
  obtain ⟨hnL,hnU⟩ := hs n hn
  refine ⟨(div_le_iff₀ (by positivity)).2 ?_, (le_div_iff₀ hN).2 ?_⟩
  · simpa only [mul_comm] using hL.trans (mul_le_mul_of_nonneg_right hnU z.im_pos.le)
  · simpa only [mul_comm] using (mul_le_mul_of_nonneg_right hnL z.im_pos.le).trans hU
theorem gamma0Poincare_radial_layer_norm {q : ℕ} (hq : 0 < q) {N a b : ℝ}
    (hN : 0 < N) (ha : 0 < a) {s : Finset ℤ}
    (hs : ∀ n ∈ s, N ≤ (n.natAbs : ℝ) ∧ (n.natAbs : ℝ) ≤ 2*N)
    (c : ℤ → ℂ) {φ : ℝ → ℂ} (hcont : Continuous φ)
    (hφ : ∀ u, φ u ≠ 0 → a ≤ u ∧ u ≤ b) :
    let ψ (z : ℍ) := poincareRadialSeed s c φ (z.re,z.im)
    (∫⁻ z in gamma0PoincareDomain q, poincareDensity (gamma0PoincareSeries q ψ z)) ≤
      (gamma0HeightOverlap q (a/(2*N)) (b/N) : ℝ≥0∞) *
        ((∑ n ∈ s, poincareDensity (c n)) * ∫⁻ u in Ioi 0, hyperbolicDensityY u * poincareDensity (φ u)) := by
  dsimp only
  have hns (n : ℤ) (hn : n ∈ s) : n ≠ 0 := by
    intro h
    subst n
    exact (not_le_of_gt hN) (by simpa using (hs 0 hn).1)
  rw [← lintegral_poincareRadialSeed_strip s c hcont hns]
  exact gamma0Poincare_layer_norm hq (by positivity) _
    ((continuous_poincareRadialSeed s c hcont).comp (continuous_re.prodMk continuous_im)).measurable
    (poincareRadialSeed_translation_invariant q s c φ) (poincareRadialSeed_layer_support hN hs c hφ)
end H1.ShortC2
end
/- H1S1PoincareSeedNorm -/
section
open MeasureTheory Set UpperHalfPlane
open scoped ENNReal
namespace H1.ShortC2
theorem gamma0HeightOverlap_radialScale_le {q : ℕ} (hq : 0 < q)
    {N Y a b : ℝ} (hN : 0 < N) (hY : 0 < Y) (ha : 0 < a) (hb : 0 < b) :
    let B := Real.sqrt (2*b/a)
    (gamma0HeightOverlap q ((a/Y)/(2*N)) ((b/Y)/N) : ℝ) ≤
      ((⌈2*B⌉₊ : ℝ)+1)*(1+(2*B/a)*(N*Y/q)) := by
  dsimp only
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hr : ((b/Y)/N)/((a/Y)/(2*N)) = 2*b/a := by field_simp
  rw [gamma0HeightOverlap, hr]
  push_cast
  have hratio : Real.sqrt (2*b/a)/((a/Y)/(2*N)*(q:ℝ)) =
      2*Real.sqrt (2*b/a)/a*(N*Y/q) := by field_simp
  rw [hratio, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hpos : 0 ≤ 2*Real.sqrt (2*b/a)/a*(N*Y/q) := by positivity
  simpa only [add_comm] using add_le_add (Nat.floor_le hpos) (le_refl (1:ℝ))
theorem gamma0Poincare_radial_dilated_norm {q : ℕ} (hq : 0 < q) {N Y a b : ℝ}
    (hN : 0 < N) (hY : 0 < Y) (ha : 0 < a) (hb : 0 < b)
    {s : Finset ℤ} (hs : ∀ n ∈ s, N ≤ (n.natAbs : ℝ) ∧ (n.natAbs : ℝ) ≤ 2*N)
    (c : ℤ → ℂ) {φ : ℝ → ℂ} (hcont : Continuous φ)
    (hφ : ∀ u, φ u ≠ 0 → a/Y ≤ u ∧ u ≤ b/Y) :
    let B := Real.sqrt (2*b/a)
    let ψ (z : ℍ) := poincareRadialSeed s c φ (z.re,z.im)
    (∫⁻ z in gamma0PoincareDomain q, poincareDensity (gamma0PoincareSeries q ψ z)) ≤
      ENNReal.ofReal (((⌈2*B⌉₊ : ℝ)+1)*(1+(2*B/a)*(N*Y/q))) *
        ((∑ n ∈ s, poincareDensity (c n)) * ∫⁻ u in Ioi 0, hyperbolicDensityY u * poincareDensity (φ u)) := by
  dsimp only
  refine (gamma0Poincare_radial_layer_norm hq hN (div_pos ha hY) hs c hcont hφ).trans ?_
  let B := Real.sqrt (2*b/a)
  have hbound : (gamma0HeightOverlap q ((a/Y)/(2*N)) ((b/Y)/N) : ℝ≥0∞) ≤
      ENNReal.ofReal (((⌈2*B⌉₊ : ℝ)+1)*(1+(2*B/a)*(N*Y/q))) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (gamma0HeightOverlap_radialScale_le hq hN hY ha hb)
  gcongr
end H1.ShortC2
end
/- H1S1ExceptionalCuspBound -/
section
open Filter Function MeasureTheory Set UpperHalfPlane
open scoped ENNReal NNReal
open H1.ShortC2
namespace H1Spectrum
noncomputable section
private def finiteRadialVector {a : ℝ} {q : ℕ} (ha : 0 < a) (hq : 0 < q) (s : Finset ℤ)
    (hs : ∀ n ∈ s, n ≠ 0) (c : ℤ → ℂ) (φ : RealRadialTest a) : PoincareSpectralSpace q :=
  ∑ i ∈ s.attach, c i.val • φ.vector ha hq (hs i.val i.property)
theorem finiteRadialVector_ae {a : ℝ} {q : ℕ} (ha : 0 < a) (hq : 0 < q) (s : Finset ℤ)
    (hs : ∀ n ∈ s, n ≠ 0) (c : ℤ → ℂ) (φ : RealRadialTest a) :
    (⇑(finiteRadialVector ha hq s hs c φ).val : ℍ → ℂ) =ᵐ[volume.restrict (gamma0PoincareDomain q)]
      gamma0PoincareSeries q (fun z => poincareRadialSeed s c (fun u => (φ.toFun u:ℂ)) (z.re,z.im)) := by
  let v (i : s) := φ.vector ha hq (hs i.val i.property)
  let f (i : s) := c i.val • (v i).val
  have hval : (finiteRadialVector ha hq s hs c φ).val = ∑ i ∈ s.attach, f i := by
    exact map_sum (Submodule.subtype _) (fun i : s => c i.val • v i) s.attach
  rw [hval]
  refine (Lp.coeFn_fun_finsetSum s.attach f).trans ?_
  have hev : ∀ᵐ z ∂volume.restrict (gamma0PoincareDomain q), ∀ i ∈ s.attach,
      f i z = c i.val * gamma0PoincareSeries q
        (poincareRadialHalfPlane i.val (fun u => (φ.toFun u:ℂ))) z := by
    rw [Filter.eventually_all_finset]
    intro i _
    filter_upwards [Lp.coeFn_smul (c i.val) (v i).val, φ.vector_ae ha hq (hs i.val i.property)] with z hu hz
    have hz' : (v i).val z = gamma0PoincareSeries q
        (poincareRadialHalfPlane i.val (fun u => (φ.toFun u : ℂ))) z := hz
    change f i z = _
    have h := hu
    change f i z = (c i.val) • (v i).val z at h
    rw [h,hz',smul_eq_mul]
  filter_upwards [hev] with z hz
  push_cast
  have hSeed (w : ℍ) : poincareRadialSeed s c (fun u => (φ.toFun u:ℂ)) (w.re,w.im) =
      ∑ i ∈ s.attach, c i.val • poincareRadialHalfPlane i.val (fun u => (φ.toFun u:ℂ)) w := by
    unfold poincareRadialSeed
    rw [← Finset.sum_attach]
    apply Finset.sum_congr rfl
    intro i _
    simp only [poincareAmplitude, poincareRadialHalfPlane, poincareRadialMode, smul_eq_mul, div_eq_mul_inv]
    ring
  simp_rw [hSeed]
  let g (i : s) (j : Gamma0CuspIndex q) :=
    poincareRadialHalfPlane i.val (fun u => (φ.toFun u:ℂ))
      (poincareCosetRep (translationSubgroup q) j • z)
  have hg (i : s) : Summable (g i) := radial_sum_summable (hs i.val i.property) ha φ z
  change (∑ i ∈ s.attach, f i z) = ∑' j, ∑ i ∈ s.attach, c i.val • g i j
  rw [Summable.tsum_finsetSum (fun i _ => (hg i).const_smul (c i.val))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [(hg i).tsum_const_smul (c i.val), smul_eq_mul]
  exact hz i hi
private theorem finiteRadialVector_norm_sq_le {a : ℝ} {q : ℕ} (ha : 0 < a) (hq : 0 < q)
    {N Y A B : ℝ} (hN : 0 < N) (hY : 0 < Y) (hA : 0 < A) (hB : 0 < B)
    {s : Finset ℤ} (hsizes : ∀ n ∈ s, N ≤ (n.natAbs:ℝ) ∧ (n.natAbs:ℝ) ≤ 2*N)
    (hn : ∀ n ∈ s, n ≠ 0) (c : ℤ → ℂ) (φ : RealRadialTest a)
    (hφ : ∀ u, φ.toFun u ≠ 0 → A/Y ≤ u ∧ u ≤ B/Y)
    {M : ℝ} (hM : 0 ≤ M)
    (hMass : (∫⁻ u in Ioi 0, hyperbolicDensityY u * poincareDensity (φ.toFun u:ℂ)) ≤ ENNReal.ofReal M) :
    let W := Real.sqrt (2*B/A)
    ‖finiteRadialVector ha hq s hn c φ‖^2 ≤
      (((⌈2*W⌉₊:ℝ)+1)*(1+(2*W/A)*(N*Y/q))) * ((∑ n ∈ s, ‖c n‖^2)*M) := by
  dsimp only
  let v := finiteRadialVector ha hq s hn c φ
  let W := Real.sqrt (2*B/A)
  let G := ((⌈2*W⌉₊:ℝ)+1)*(1+(2*W/A)*(N*Y/q))
  let C := ∑ n ∈ s, ‖c n‖^2
  have hG : 0 ≤ G := by dsimp only [G,W]; positivity
  have hC : 0 ≤ C := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hcoef : (∑ n ∈ s, poincareDensity (c n)) = ENNReal.ofReal C := by
    rw [show C = ∑ n ∈ s, ‖c n‖^2 from rfl, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    rfl
  have h := (spectralVector_enorm_sq_eq_lintegral v (finiteRadialVector_ae ha hq s hn c φ)).trans_le
    (gamma0Poincare_radial_dilated_norm hq hN hY hA hB hsizes c
      (Complex.continuous_ofReal.comp φ.smooth.continuous) (fun u hu => hφ u (by simpa using hu)))
  change (‖v‖ₑ)^2 ≤ ENNReal.ofReal G *
    ((∑ n ∈ s, poincareDensity (c n)) * ∫⁻ u in Ioi 0, hyperbolicDensityY u * poincareDensity (φ.toFun u:ℂ)) at h
  have he : (‖v‖ₑ)^2 = ENNReal.ofReal (‖v‖^2) := by
    change (↑‖v‖₊ : ℝ≥0∞)^2 = ENNReal.ofReal (((‖v‖₊:ℝ)^2))
    rw [← ENNReal.coe_pow,← NNReal.coe_pow,ENNReal.ofReal_coe_nnreal]
  rw [he,hcoef] at h
  change ‖v‖^2 ≤ G*(C*M)
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hG (mul_nonneg hC hM))).1
  rw [ENNReal.ofReal_mul hG,ENNReal.ofReal_mul hC]
  exact h.trans (by gcongr)
end
end H1Spectrum
end
/- H1S1BoundedRadialIVP -/
section
open Function MeasureTheory Set
open scoped NNReal
namespace H1Spectrum
noncomputable section
theorem ivp_primitive_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf : Continuous f) (a x : ℝ) :
    HasDerivAt (fun y => ∫ u in a..y, f u) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable a x)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
theorem ivp_integral_exp_le {η a x : ℝ} (hη : 0 < η) :
    (∫ t in a..x, Real.exp (-η*(x-t))) ≤ η⁻¹ := by
  rw [intervalIntegral.integral_comp_sub_left (fun t => Real.exp (-η*t)) x,sub_self]
  have h := intervalIntegral.mul_integral_comp_mul_left
    (f := Real.exp) (a := (0:ℝ)) (b := x-a) (c := -η)
  rw [mul_zero,integral_exp,Real.exp_zero] at h
  rw [inv_eq_one_div,le_div_iff₀ hη]
  linarith [Real.exp_pos (-η*(x-a))]
private def ivpState {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) (η : ℝ) (v : C(Icc a b,E)) (x : ℝ) : E :=
  Real.exp (η*(x-a)) • v (projIcc a b hab x)
theorem ivpState_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) (η : ℝ) (v : C(Icc a b,E)) : Continuous (ivpState hab η v) :=
  (by fun_prop : Continuous (fun x : ℝ => Real.exp (η*(x-a)))).smul
    (v.continuous.comp continuous_projIcc)
private def ivpStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} (hab : a ≤ b) (η : ℝ) {F : ℝ → E → E} (hF : Continuous (uncurry F))
    (x₀ : E) (v : C(Icc a b,E)) : C(Icc a b,E) := by
  let J (t : ℝ) := F t (ivpState hab η v t)
  have hJ : Continuous J := hF.comp (continuous_id.prodMk (ivpState_continuous hab η v))
  have hP : Continuous (fun x : ℝ => ∫ t in a..x, J t) := continuous_iff_continuousAt.2
    (fun x => (ivp_primitive_derivative hJ a x).continuousAt)
  exact ⟨fun x => Real.exp (-η*((x:ℝ)-a)) • (x₀+∫ t in a..(x:ℝ), J t),
    ((by fun_prop : Continuous (fun x : ℝ => Real.exp (-η*(x-a)))).comp continuous_subtype_val).smul
      ((continuous_const.add hP).comp continuous_subtype_val)⟩
theorem exists_bounded_ivp_on_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b L G : ℝ} (hab : a ≤ b) (hL : 0 ≤ L) (hG : 0 ≤ G)
    {F : ℝ → E → E} (hF : Continuous (uncurry F))
    (hLip : ∀ t ∈ Icc a b, ∀ u v : E, ‖F t u-F t v‖ ≤ L*‖u-v‖)
    (hForce : ∀ t ∈ Icc a b, ‖F t 0‖ ≤ G) (x₀ : E) :
    ∃ w : ℝ → E, w a = x₀ ∧ (∀ x ∈ Icc a b, HasDerivAt w (F x (w x)) x) ∧
      ∀ x ∈ Icc a b, ‖w x‖ ≤ 2*(‖x₀‖+G*(b-a))*Real.exp ((2*L+1)*(b-a)) := by
  let _ : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let η := 2*L+1
  have hη : 0 < η := by dsimp [η]; positivity
  let V := ivpStep hab η hF x₀
  have hcontract : ContractingWith (1/2 : ℝ≥0) V := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun v w => ?_⟩
    rw [dist_eq_norm,dist_eq_norm]
    apply (ContinuousMap.norm_le _ (by positivity)).2
    intro x
    let J (v : C(Icc a b,E)) (t : ℝ) := F t (ivpState hab η v t)
    have hJ (v : C(Icc a b,E)) : Continuous (J v) :=
      hF.comp (continuous_id.prodMk (ivpState_continuous hab η v))
    let D (t : ℝ) := Real.exp (-η*((x:ℝ)-a)) • (J v t-J w t)
    have hD : Continuous D := (continuous_const.smul ((hJ v).sub (hJ w)))
    have hDiff : (V v-V w) x = ∫ t in a..(x:ℝ), D t := by
      change Real.exp (-η*((x:ℝ)-a)) • (x₀+∫ t in a..(x:ℝ), J v t) -
        Real.exp (-η*((x:ℝ)-a)) • (x₀+∫ t in a..(x:ℝ), J w t) =
        ∫ t in a..(x:ℝ), (Real.exp (-η*((x:ℝ)-a)) • (J v - J w)) t
      simp only [Pi.smul_apply,Pi.sub_apply]
      rw [intervalIntegral.integral_smul,intervalIntegral.integral_sub
        ((hJ v).intervalIntegrable _ _) ((hJ w).intervalIntegrable _ _)]
      simp only [smul_sub,smul_add]
      abel
    rw [hDiff]
    calc
      _ ≤ ∫ t in a..(x:ℝ), ‖D t‖ := intervalIntegral.norm_integral_le_integral_norm x.2.1
      _ ≤ ∫ t in a..(x:ℝ), (L*‖v-w‖)*Real.exp (-η*((x:ℝ)-t)) := by
        apply intervalIntegral.integral_mono_on x.2.1 (hD.norm.intervalIntegrable _ _)
          ((by fun_prop : Continuous (fun t => (L*‖v-w‖)*Real.exp (-η*((x:ℝ)-t)))).intervalIntegrable _ _)
        intro t ht
        have ht' : t ∈ Icc a b := ⟨ht.1,ht.2.trans x.2.2⟩
        have hsub : ivpState hab η v t-ivpState hab η w t =
            Real.exp (η*(t-a)) • (v-w) (projIcc a b hab t) := by
          simp [ivpState,smul_sub]
        unfold D
        rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
        calc
          _ ≤ Real.exp (-η*((x:ℝ)-a))*(L*‖ivpState hab η v t-ivpState hab η w t‖) :=
            mul_le_mul_of_nonneg_left (hLip t ht' _ _) (Real.exp_pos _).le
          _ ≤ Real.exp (-η*((x:ℝ)-a))*(L*(Real.exp (η*(t-a))*‖v-w‖)) := by
            rw [hsub,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
            gcongr
            exact (v-w).norm_coe_le_norm _
          _ = _ := by
            rw [show Real.exp (-η*((x:ℝ)-t)) =
              Real.exp (-η*((x:ℝ)-a))*Real.exp (η*(t-a)) by rw [← Real.exp_add]; congr 1; ring]
            ring
      _ ≤ ((1/2:ℝ≥0):ℝ)*‖v-w‖ := by
        rw [intervalIntegral.integral_const_mul]
        have hratio : L*η⁻¹ ≤ 1/2 := by
          rw [← div_eq_mul_inv,div_le_iff₀ hη]
          dsimp [η]
          linarith
        calc
          _ ≤ (L*‖v-w‖)*η⁻¹ := mul_le_mul_of_nonneg_left (ivp_integral_exp_le hη) (by positivity)
          _ = (L*η⁻¹)*‖v-w‖ := by ring
          _ ≤ _ := by
            change _ ≤ (1/2:ℝ)*‖v-w‖
            exact mul_le_mul_of_nonneg_right hratio (norm_nonneg (v-w))
  let v := hcontract.fixedPoint
  have hv : V v = v := hcontract.fixedPoint_isFixedPt
  have h0 : ‖V 0‖ ≤ ‖x₀‖+G*(b-a) := by
    apply (ContinuousMap.norm_le _ (by positivity)).2
    intro x
    have hsmall : ‖∫ t in a..(x:ℝ), F t 0‖ ≤ G*(b-a) := by
      have hi : ‖∫ t in a..(x:ℝ), F t 0‖ ≤ G*|(x:ℝ)-a| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
          rw [uIoc_of_le x.2.1] at ht
          exact hForce t ⟨ht.1.le,ht.2.trans x.2.2⟩
      rw [abs_of_nonneg (sub_nonneg.mpr x.2.1)] at hi
      exact hi.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right x.2.2 a) hG)
    have he : Real.exp (-η*((x:ℝ)-a)) ≤ 1 := Real.exp_le_one_iff.2 (by
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη.le) (sub_nonneg.mpr x.2.1))
    change ‖Real.exp (-η*((x:ℝ)-a)) • (x₀+∫ t in a..(x:ℝ), F t (ivpState hab η 0 t))‖ ≤ _
    simp only [ivpState,ContinuousMap.zero_apply,smul_zero,norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) he).trans ((norm_add_le _ _).trans (add_le_add le_rfl hsmall))
  have hvbound : ‖v‖ ≤ 2*(‖x₀‖+G*(b-a)) := by
    have hd := hcontract.toLipschitzWith.dist_le_mul v 0
    rw [dist_eq_norm,dist_eq_norm,hv,sub_zero] at hd
    have ht : ‖v‖ ≤ ‖v-V 0‖+‖V 0‖ := by
      simpa only [sub_add_cancel] using norm_add_le (v-V 0) (V 0)
    norm_num at hd
    linarith only [hd,ht,h0]
  let J (t : ℝ) := F t (ivpState hab η v t)
  have hJ : Continuous J := hF.comp (continuous_id.prodMk (ivpState_continuous hab η v))
  let w (x : ℝ) := x₀+∫ t in a..x, J t
  have hstate (x : ℝ) (hx : x ∈ Icc a b) : ivpState hab η v x = w x := by
    have hi := congrArg (fun p : C(Icc a b,E) => p ⟨x,hx⟩) hv
    change Real.exp (-η*(x-a)) • w x = v ⟨x,hx⟩ at hi
    rw [ivpState,projIcc_of_mem hab hx,← hi,smul_smul,← Real.exp_add,
      neg_mul,add_neg_cancel,Real.exp_zero,one_smul]
  refine ⟨w,by simp [w],?_,?_⟩
  · intro x hx
    have hd := (ivp_primitive_derivative hJ a x).const_add x₀
    simpa only [J,hstate _ hx] using hd
  · intro x hx
    rw [← hstate x hx,ivpState,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
    have he : Real.exp (η*(x-a)) ≤ Real.exp (η*(b-a)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 a) hη.le)
    exact (mul_le_mul he ((v.norm_coe_le_norm _).trans hvbound) (norm_nonneg _) (Real.exp_pos _).le).trans_eq
      (mul_comm _ _)
theorem exists_bounded_radial_ivp {a b P G : ℝ} (hab : a ≤ b) (hG : 0 ≤ G)
    {p g : ℝ → ℝ} (hp : Continuous p) (hg : Continuous g)
    (hpB : ∀ t ∈ Icc a b, ‖p t‖ ≤ P) (hgB : ∀ t ∈ Icc a b, ‖g t‖ ≤ G) :
    ∃ w v : ℝ → ℝ, w a = 0 ∧ v a = 0 ∧
      (∀ u ∈ Icc a b, HasDerivAt w (v u) u ∧ HasDerivAt v (p u*w u+g u) u) ∧
      ∀ u ∈ Icc a b, max ‖w u‖ ‖v u‖ ≤ 2*(G*(b-a))*Real.exp ((2*max 1 P+1)*(b-a)) := by
  let F (t : ℝ) (y : ℝ × ℝ) : ℝ × ℝ := (y.2,p t*y.1+g t)
  have hF : Continuous (uncurry F) := by unfold uncurry F; fun_prop
  have hLip (t : ℝ) (ht : t ∈ Icc a b) (u v : ℝ × ℝ) :
      ‖F t u-F t v‖ ≤ max 1 P * ‖u-v‖ := by
    have hfst : ‖(u-v).1‖ ≤ ‖u-v‖ := by rw [Prod.norm_def]; exact le_max_left _ _
    have hsnd : ‖(u-v).2‖ ≤ ‖u-v‖ := by rw [Prod.norm_def]; exact le_max_right _ _
    rw [Prod.norm_def]
    apply max_le
    · exact hsnd.trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
    · change ‖p t*u.1+g t-(p t*v.1+g t)‖ ≤ _
      rw [show p t*u.1+g t-(p t*v.1+g t) = p t*(u.1-v.1) by ring,norm_mul]
      exact mul_le_mul ((hpB t ht).trans (le_max_right _ _)) hfst (norm_nonneg _)
        ((zero_le_one : (0:ℝ) ≤ 1).trans (le_max_left _ _))
  have h0 (t : ℝ) (ht : t ∈ Icc a b) : ‖F t 0‖ ≤ G := by
    simp only [F,Prod.norm_def,Prod.snd_zero,Prod.fst_zero,mul_zero,zero_add,norm_zero]
    exact max_le hG (hgB t ht)
  obtain ⟨u,hu,hder,hbd⟩ := exists_bounded_ivp_on_Icc hab (by positivity) hG hF hLip h0 0
  refine ⟨fun t => (u t).1,fun t => (u t).2,congrArg Prod.fst hu,congrArg Prod.snd hu,?_,?_⟩
  · intro t ht
    exact ⟨(hder t ht).fst,(hder t ht).snd⟩
  · intro t ht
    simpa only [← Prod.norm_def,norm_zero,zero_add] using hbd t ht
end
end H1Spectrum
end
/- H1S1RadialWronskian -/
section
open Filter MeasureTheory Set Topology
namespace H1Spectrum
theorem glue_derivative_on_three_intervals {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b) {w l m r dw : ℝ → E}
    (hL : ∀ x ≤ a, w x = l x ∧ HasDerivAt l (dw x) x)
    (hM : ∀ x ∈ Icc a b, w x = m x ∧ HasDerivAt m (dw x) x)
    (hR : ∀ x ≥ b, w x = r x ∧ HasDerivAt r (dw x) x) (x : ℝ) : HasDerivAt w (dw x) x := by
  have h₁ (hx : x ≤ a) : HasDerivWithinAt w (dw x) (Iic a) x :=
    ((hL x hx).2.hasDerivWithinAt).congr_of_mem (fun y hy => (hL y hy).1) hx
  have h₂ (hx : x ∈ Icc a b) : HasDerivWithinAt w (dw x) (Icc a b) x :=
    ((hM x hx).2.hasDerivWithinAt).congr_of_mem (fun y hy => (hM y hy).1) hx
  have h₃ (hx : b ≤ x) : HasDerivWithinAt w (dw x) (Ici b) x :=
    ((hR x hx).2.hasDerivWithinAt).congr_of_mem (fun y hy => (hR y hy).1) hx
  rcases lt_trichotomy x a with hx | hx | hx
  · exact (h₁ hx.le).hasDerivAt (Iic_mem_nhds hx)
  · subst x
    apply ((h₁ le_rfl).union (h₂ ⟨le_rfl,hab.le⟩)).hasDerivAt
    apply mem_of_superset (Iio_mem_nhds hab)
    intro y hy
    exact (le_total y a).elim Or.inl (fun h => Or.inr ⟨h,hy.le⟩)
  · rcases lt_trichotomy x b with hxb | hxb | hxb
    · exact (h₂ ⟨hx.le,hxb.le⟩).hasDerivAt (Icc_mem_nhds hx hxb)
    · subst x
      apply ((h₂ ⟨hab.le,le_rfl⟩).union (h₃ le_rfl)).hasDerivAt
      apply mem_of_superset (Ioi_mem_nhds hab)
      intro y hy
      exact (le_total y b).elim (fun h => Or.inl ⟨hy.le,h⟩) Or.inr
    · exact (h₃ hxb.le).hasDerivAt (Ici_mem_nhds hxb)
theorem radial_source_one_moment_of_endpoint_pos {a b P G κ : ℝ} (hab : a < b)
    {p g k k₁ : ℝ → ℝ} (hp : Continuous p) (hg : Continuous g) (hG : 0 ≤ G)
    (hpB : ∀ t ∈ Icc a b, ‖p t‖ ≤ P) (hgB : ∀ t ∈ Icc a b, ‖g t‖ ≤ G)
    (hs : ∀ t ∉ Ioo a b, g t = 0)
    (hk : ∀ t ≥ a, HasDerivAt k (k₁ t) t) (hk₁ : ∀ t ≥ a, HasDerivAt k₁ (p t*k t) t)
    (hκ : 0 < κ) (hb : κ ≤ k b) (hMoment : (∫ t in a..b, k t*g t) = 0) :
    let B := 2*(G*(b-a))*Real.exp ((2*max 1 P+1)*(b-a))
    ∃ w v : ℝ → ℝ, ∃ d : ℝ,
      (∀ t, HasDerivAt w (v t) t) ∧ (∀ t, HasDerivAt v (p t*w t+g t) t) ∧
      (∀ t ≤ a, w t = 0 ∧ v t = 0) ∧
      (∀ t ≥ b, w t = d*k t ∧ v t = d*k₁ t) ∧
      (∀ t ∈ Icc a b, max ‖w t‖ ‖v t‖ ≤ B) ∧ ‖d‖ ≤ B/κ := by
  dsimp only
  let B := 2*(G*(b-a))*Real.exp ((2*max 1 P+1)*(b-a))
  obtain ⟨w,v,hwa,hva,hder,hB⟩ := exists_bounded_radial_ivp hab.le hG hp hg hpB hgB
  let W (t : ℝ) := k t*v t-k₁ t*w t
  have hW (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt W (k t*g t) t := by
    have hd := ((hk t ht.1).mul (hder t ht).2).sub ((hk₁ t ht.1).mul (hder t ht).1)
    change HasDerivAt W (k₁ t*v t+k t*(p t*w t+g t)-(p t*k t*w t+k₁ t*v t)) t at hd
    exact hd.congr_deriv (by ring)
  have hkC : ContinuousOn k (Icc a b) := fun t ht => (hk t ht.1).continuousAt.continuousWithinAt
  have hInt : IntervalIntegrable (fun t => k t*g t) volume a b :=
    (hkC.mul hg.continuousOn).intervalIntegrable_of_Icc hab.le
  have hEnd : (∫ t in a..b, k t*g t) = W b-W a := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (by simpa only [uIcc_of_le hab.le] using hW) hInt
  have hWb : k b*v b-k₁ b*w b = 0 := by
    rw [hMoment,show W a = 0 by simp [W,hwa,hva],sub_zero] at hEnd
    exact hEnd.symm
  have hkb : 0 < k b := hκ.trans_le hb
  let d := w b/k b
  have hd : d*k b = w b := div_mul_cancel₀ _ hkb.ne'
  have hd₁ : d*k₁ b = v b := by
    change w b/k b*k₁ b = v b
    apply (mul_right_cancel₀ hkb.ne')
    rw [mul_right_comm,div_mul_cancel₀ _ hkb.ne']
    nlinarith only [hWb]
  let W₀ (t : ℝ) := if t < a then 0 else if b < t then d*k t else w t
  let W₁ (t : ℝ) := if t < a then 0 else if b < t then d*k₁ t else v t
  have hL (t : ℝ) (ht : t ≤ a) : W₀ t = 0 ∧ W₁ t = 0 := by
    rcases lt_or_eq_of_le ht with hlt | rfl
    · simp [W₀,W₁,hlt]
    · simp [W₀,W₁,hwa,hva,hab.not_gt]
  have hM (t : ℝ) (ht : t ∈ Icc a b) : W₀ t = w t ∧ W₁ t = v t := by
    simp [W₀,W₁,ht.1.not_gt,ht.2.not_gt]
  have hR (t : ℝ) (ht : b ≤ t) : W₀ t = d*k t ∧ W₁ t = d*k₁ t := by
    rcases lt_or_eq_of_le ht with hlt | rfl
    · simp [W₀,W₁,hlt,(hab.trans hlt).not_gt]
    · simp [W₀,W₁,hab.not_gt,hd,hd₁]
  refine ⟨W₀,W₁,d,?_,?_,hL,hR,?_,?_⟩
  · apply glue_derivative_on_three_intervals hab (l := 0) (m := w) (r := fun t => d*k t)
    · intro t ht
      exact ⟨(hL t ht).1, (hL t ht).2.symm ▸ hasDerivAt_const t (0:ℝ)⟩
    · intro t ht
      exact ⟨(hM t ht).1, (hM t ht).2.symm ▸ (hder t ht).1⟩
    · intro t ht
      exact ⟨(hR t ht).1, (hR t ht).2.symm ▸ (hk t (hab.le.trans ht)).const_mul d⟩
  · apply glue_derivative_on_three_intervals hab (l := 0) (m := v) (r := fun t => d*k₁ t)
    · intro t ht
      refine ⟨(hL t ht).2,?_⟩
      rw [(hL t ht).1,hs t (fun h => ht.not_gt h.1),mul_zero,add_zero]
      exact hasDerivAt_const t (0:ℝ)
    · intro t ht
      rw [(hM t ht).1]
      exact ⟨(hM t ht).2,(hder t ht).2⟩
    · intro t ht
      refine ⟨(hR t ht).2,?_⟩
      rw [(hR t ht).1,hs t (fun h => ht.not_gt h.2),add_zero,mul_left_comm (p t)]
      exact (hk₁ t (hab.le.trans ht)).const_mul d
  · intro t ht
    rw [(hM t ht).1,(hM t ht).2]
    exact hB t ht
  · change ‖w b/k b‖ ≤ B/κ
    rw [norm_div,Real.norm_of_nonneg hkb.le]
    exact (div_le_div_of_nonneg_right ((le_max_left ‖w b‖ ‖v b‖).trans (hB b ⟨hab.le,le_rfl⟩))
      hkb.le).trans (div_le_div_of_nonneg_left (by positivity) hκ hb)
end H1Spectrum
end
/- H1S1RegularMultiplier -/
section
open Filter Function MeasureTheory Set Topology
open H1.ShortC2
open scoped InnerProductSpace
namespace H1Spectrum
noncomputable section
private def regularBesselOrder (lo r : ℝ) : ℝ := Real.sqrt ((max lo r)⁻¹-5/4)
theorem continuous_regularBesselOrder {lo : ℝ} (hlo : 0 < lo) :
    Continuous (regularBesselOrder lo) := by
  unfold regularBesselOrder
  exact Real.continuous_sqrt.comp (((continuous_const.max continuous_id).inv₀
    (fun r => (hlo.trans_le (le_max_left lo r)).ne')).sub continuous_const)
theorem regularBesselOrder_eq {lo hi r : ℝ} (hlo : 0 < lo) (hhi : hi ≤ 4/5)
    (hr : r ∈ Icc lo hi) : 1/4+(regularBesselOrder lo r)^2 = r⁻¹-1 := by
  have hpos := hlo.trans_le hr.1
  have hlow : 5/4 ≤ r⁻¹ := by
    rw [← one_div,le_div_iff₀ hpos]
    linarith [hr.2.trans hhi]
  rw [regularBesselOrder,max_eq_right hr.1,Real.sq_sqrt (sub_nonneg.mpr hlow)]
  ring
private def regularRadialMoment (lo a b : ℝ) (φ : RealRadialTest a) (r : ℝ) : ℝ :=
  ∫ u in a..b, regularWhittaker (regularBesselOrder lo r) u * φ.toFun u/u^2
set_option maxHeartbeats 600000 in
private theorem continuous_regularRadialMoment {lo a b : ℝ} (hlo : 0 < lo) (ha : 0 < a) (hab : a ≤ b)
    (φ : RealRadialTest a) : Continuous (regularRadialMoment lo a b φ) := by
  let ρ (u : ℝ) := max (a/2) u
  have hρ : Continuous ρ := continuous_const.max continuous_id
  have hpos (u : ℝ) : 0 < ρ u := (half_pos ha).trans_le (le_max_left _ _)
  let k (p : ℝ × ℝ) := regularWhittaker (regularBesselOrder lo p.1) (ρ p.2)
  let Z (p : ℝ × ℝ) := (regularBesselOrder lo p.1,ρ p.2)
  have hZ : Continuous Z := ((continuous_regularBesselOrder hlo).comp continuous_fst).prodMk
    (hρ.comp continuous_snd)
  have hk : Continuous k := continuous_iff_continuousAt.2 fun p =>
    (continuousAt_regularWhittaker (p := Z p) (hpos p.2)).comp (f := Z) hZ.continuousAt
  have hJ : Continuous (uncurry (fun r u => regularWhittaker (regularBesselOrder lo r) (ρ u) *
      φ.toFun u/(ρ u)^2)) := (hk.mul (φ.smooth.continuous.comp continuous_snd)).div
    ((hρ.comp continuous_snd).pow 2) (fun p => pow_ne_zero _ (hpos p.2).ne')
  have hs : regularRadialMoment lo a b φ = fun r =>
      ∫ u in a..b, regularWhittaker (regularBesselOrder lo r) (ρ u)*φ.toFun u/(ρ u)^2 := by
    funext r
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab]
    intro u hu
    dsimp only
    have hu' : a/2 ≤ u := (by linarith : a/2 ≤ a).trans hu.1
    rw [show ρ u = u from max_eq_right hu']
  rw [hs]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hJ a b
private def correctedRadialTest {a : ℝ} (φ φ₀ φ₁ : RealRadialTest a) (m₀ m₁ : C(ℝ,ℝ)) (r : ℝ) :
    RealRadialTest a := (φ.sub (φ₀.smul (m₀ r))).sub (φ₁.smul (m₁ r))
set_option maxHeartbeats 900000 in
theorem exists_radial_ode_for_moments
    {lo hi a b : ℝ} (hlo : 0 < lo) (hband : lo < hi) (ha : 0 < a) (hab : a < b)
    (k k₁ : ℝ → ℝ → ℝ) (hkC : ContinuousOn (fun r => k r b) (Icc lo hi))
    (hKpos : ∀ r ∈ Icc lo hi, 0 < k r b)
    (hKderiv : ∀ r ∈ Icc lo hi, ∀ u ≥ a,
      HasDerivAt (k r) (k₁ r u) u ∧
      HasDerivAt (k₁ r) (((2*Real.pi)^2-(r⁻¹-1)/u^2)*k r u) u)
    (hKtail : ∃ E > 0, ∀ r ∈ Icc lo hi, ∀ u ≥ b, ‖k r u‖+‖k₁ r u‖ ≤ E*Real.exp (-u))
    (φ φ₀ φ₁ : RealRadialTest a) (m₀ m₁ : C(ℝ,ℝ))
    (hs : ∀ u ∉ Ioo a b, φ.toFun u = 0 ∧ φ₀.toFun u = 0 ∧ φ₁.toFun u = 0)
    (hMoment : ∀ r ∈ Icc lo hi, (∫ u in a..b,
        k r u *
          (φ.toFun u-m₀ r*φ₀.toFun u-m₁ r*φ₁.toFun u)/u^2) = 0) :
    ∃ D ≥ (0:ℝ), ∃ U ≥ (0:ℝ), ∀ r ∈ Icc lo hi, ∃ w v w₂ : ℝ → ℝ,
      ContDiff ℝ 1 w₂ ∧ (∀ u, HasDerivAt w (v u) u) ∧ (∀ u, HasDerivAt v (w₂ u) u) ∧
      (∀ u ≤ a, w u = 0 ∧ v u = 0 ∧ w₂ u = 0) ∧ (∀ u, ‖w u‖ ≤ U) ∧
      (∀ u ≥ b, ‖w u‖+‖v u‖ ≤ D*Real.exp (-u)) ∧
      (∀ u, -u^2*w₂ u+((2*Real.pi*u)^2-(r⁻¹-1))*w u = (correctedRadialTest φ φ₀ φ₁ m₀ m₁ r).toFun u) := by
  let f := correctedRadialTest φ φ₀ φ₁ m₀ m₁
  let ρ (u : ℝ) := max (a/2) u
  let lam (r : ℝ) := (max lo r)⁻¹-1
  let p (r u : ℝ) := (2*Real.pi)^2-lam r/(ρ u)^2
  let g (r u : ℝ) := -(f r).toFun u/(ρ u)^2
  have hρ (u : ℝ) : 0 < ρ u := (half_pos ha).trans_le (le_max_left _ _)
  have hρeq (u : ℝ) (hu : a/2 ≤ u) : ρ u = u := max_eq_right hu
  have hf (r u : ℝ) : (f r).toFun u = φ.toFun u-m₀ r*φ₀.toFun u-m₁ r*φ₁.toFun u := by
    simp only [f,correctedRadialTest,RealRadialTest.sub_apply,RealRadialTest.smul_apply]
  have hfSupp (r u : ℝ) (hu : u ∉ Ioo a b) : (f r).toFun u = 0 := by simp [hf,hs u hu]
  have hgSupp (r u : ℝ) (hu : u ∉ Ioo a b) : g r u = 0 := by simp [g,hfSupp r u hu]
  have hρC : Continuous ρ := continuous_const.max continuous_id
  have hLamC : Continuous lam := ((continuous_const.max continuous_id).inv₀
    (fun r => (hlo.trans_le (le_max_left lo r)).ne')).sub continuous_const
  have hpC : Continuous (uncurry p) := by
    exact continuous_const.sub ((hLamC.comp continuous_fst).div ((hρC.comp continuous_snd).pow 2)
      (fun x => pow_ne_zero _ (hρ x.2).ne'))
  have hgC : Continuous (uncurry g) := by
    change Continuous (fun t : ℝ × ℝ => -(f t.1).toFun t.2/(ρ t.2)^2)
    simp only [hf]
    have hφ := φ.smooth.continuous.comp (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))
    have hφ₀ := (m₀.continuous.comp (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))).mul
      (φ₀.smooth.continuous.comp continuous_snd)
    have hφ₁ := (m₁.continuous.comp (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))).mul
      (φ₁.smooth.continuous.comp continuous_snd)
    exact ((hφ.sub hφ₀).sub hφ₁).neg.div ((hρC.comp continuous_snd).pow 2)
      (fun x => pow_ne_zero _ (hρ x.2).ne')
  let band := Icc lo hi
  let box := band ×ˢ Icc a b
  have hbox : IsCompact box := isCompact_Icc.prod isCompact_Icc
  obtain ⟨P₀,hP₀⟩ := hbox.exists_bound_of_continuousOn hpC.continuousOn
  obtain ⟨G₀,hG₀⟩ := hbox.exists_bound_of_continuousOn hgC.continuousOn
  let P := max 1 P₀
  let G := max 0 G₀
  have hG : 0 ≤ G := le_max_left _ _
  obtain ⟨r₀,hr₀,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hband.le) hkC
  let κ := k r₀ b
  have hκ : 0 < κ := hKpos r₀ hr₀
  let B := 2*(G*(b-a))*Real.exp ((2*max 1 P+1)*(b-a))
  obtain ⟨E,hE,hExp⟩ := hKtail
  let D := E*(B/κ)
  let U := max B D
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hU : 0 ≤ U := hB.trans (le_max_left _ _)
  refine ⟨D,hD,U,hU,fun r hr => ?_⟩
  · have hLam : lam r = r⁻¹-1 := by simp only [lam,max_eq_right hr.1]
    have hk (u : ℝ) (hu : a ≤ u) : HasDerivAt (k r) (k₁ r u) u :=
      (hKderiv r hr u hu).1
    have hk₁ (u : ℝ) (hu : a ≤ u) : HasDerivAt (k₁ r) (p r u*k r u) u := by
      simp only [p,hρeq u ((by linarith : a/2 ≤ a).trans hu),hLam]
      exact (hKderiv r hr u hu).2
    have hm : (∫ u in a..b, k r u*g r u) = 0 := by
      calc
        _ = -(∫ u in a..b, k r u*(φ.toFun u-m₀ r*φ₀.toFun u-m₁ r*φ₁.toFun u)/u^2) := by
          rw [← intervalIntegral.integral_neg]
          apply intervalIntegral.integral_congr
          rw [uIcc_of_le hab.le]
          intro u hu
          simp only [g,hf,hρeq u ((by linarith : a/2 ≤ a).trans hu.1),mul_neg,neg_div]
          rw [mul_div_assoc]
        _ = 0 := by exact (congrArg Neg.neg (hMoment r hr)).trans neg_zero
    obtain ⟨w,v,d,hw,hv,hleft,htail,hM,hd⟩ := radial_source_one_moment_of_endpoint_pos hab
      (hpC.comp (continuous_const.prodMk continuous_id)) (hgC.comp (continuous_const.prodMk continuous_id)) hG
      (fun u hu => (hP₀ (r,u) ⟨hr,hu⟩).trans (le_max_right _ _))
      (fun u hu => (hG₀ (r,u) ⟨hr,hu⟩).trans (le_max_right _ _))
      (hgSupp r) hk hk₁ hκ (hmin hr) hm
    let w₂ (u : ℝ) := p r u*w u+g r u
    have hwC : ContDiff ℝ 1 w := contDiff_one_iff_deriv.2
      ⟨fun u => (hw u).differentiableAt, (show deriv w = v from funext fun u => (hw u).deriv) ▸
        (continuous_iff_continuousAt.2 fun u => (hv u).continuousAt)⟩
    have hleft₂ (u : ℝ) (hu : u ≤ a) : w u = 0 ∧ v u = 0 ∧ w₂ u = 0 := by
      obtain ⟨h₁,h₂⟩ := hleft u hu
      exact ⟨h₁,h₂,by simp only [w₂,h₁,mul_zero,hgSupp r u (fun h => hu.not_gt h.1),add_zero]⟩
    have hw₂C : ContDiff ℝ 1 w₂ := by
      apply contDiff_iff_contDiffAt.2
      intro u
      by_cases hu : u < a
      · have hz : ContDiffAt ℝ 1 (fun _ : ℝ => (0:ℝ)) u := contDiffAt_const
        apply hz.congr_of_eventuallyEq
        filter_upwards [Iio_mem_nhds hu] with x hx
        exact (hleft₂ x hx.le).2.2
      · have hpos : a/2 < u := (by linarith : a/2 < a).trans_le (le_of_not_gt hu)
        let F (x : ℝ) := ((2*Real.pi)^2-lam r/x^2)*w x-(f r).toFun x/x^2
        have hfC := (f r).smooth.contDiffAt (x := u)
        have hpow : ContDiffAt ℝ 1 (fun x : ℝ => x^2) u := contDiffAt_id.pow 2
        have hnonzero : u^2 ≠ 0 := pow_ne_zero _ ((half_pos ha).trans hpos).ne'
        have hcont : ContDiffAt ℝ 1 F u := by
          exact ((contDiffAt_const.sub (contDiffAt_const.div hpow hnonzero)).mul hwC.contDiffAt).sub
            (hfC.div hpow hnonzero)
        apply hcont.congr_of_eventuallyEq
        filter_upwards [Ioi_mem_nhds hpos] with x hx
        simp only [w₂,F,g,p,hρeq x hx.le,neg_div,sub_eq_add_neg]
    have hdec (u : ℝ) (hu : b ≤ u) : ‖w u‖+‖v u‖ ≤ D*Real.exp (-u) := by
      rw [(htail u hu).1,(htail u hu).2,norm_mul,norm_mul,← mul_add]
      exact (mul_le_mul hd (hExp r hr u hu) (by positivity) (by positivity)).trans_eq (by dsimp only [D]; ring)
    have hbound (u : ℝ) : ‖w u‖ ≤ U := by
      rcases le_or_gt u a with hu | hu
      · rw [(hleft u hu).1,norm_zero]; exact hU
      · rcases le_or_gt u b with hb' | hb'
        · exact (le_max_left _ _).trans ((hM u ⟨hu.le,hb'⟩).trans (le_max_left _ _))
        · exact (le_add_of_nonneg_right (norm_nonneg _)).trans
            ((hdec u hb'.le).trans ((mul_le_of_le_one_right hD (Real.exp_le_one_iff.2 (by linarith))).trans
              (le_max_right _ _)))
    have heq (u : ℝ) : -u^2*w₂ u+((2*Real.pi*u)^2-lam r)*w u = (f r).toFun u := by
      rcases le_or_gt u a with hu | hu
      · rw [(hleft₂ u hu).1,(hleft₂ u hu).2.2,mul_zero,mul_zero,add_zero,
          hfSupp r u (fun h => hu.not_gt h.1)]
      · simp only [w₂,p,g,hρeq u ((by linarith : a/2 ≤ a).trans hu.le)]
        field_simp [(ha.trans hu).ne']
        <;> ring
    exact ⟨w,v,w₂,hw₂C,hw,hv,hleft₂,hbound,hdec,by simpa only [hLam] using heq⟩
theorem exists_radial_corrector_for_moments {q : ℕ} (hq : 0 < q) {n : ℤ} (hn : n ≠ 0)
    {lo hi a b : ℝ} (hlo : 0 < lo) (hband : lo < hi) (ha : 0 < a) (hab : a < b)
    (k k₁ : ℝ → ℝ → ℝ) (hkC : ContinuousOn (fun r => k r b) (Icc lo hi))
    (hKpos : ∀ r ∈ Icc lo hi, 0 < k r b)
    (hKderiv : ∀ r ∈ Icc lo hi, ∀ u ≥ a, HasDerivAt (k r) (k₁ r u) u ∧
      HasDerivAt (k₁ r) (((2*Real.pi)^2-(r⁻¹-1)/u^2)*k r u) u)
    (hKtail : ∃ E > 0, ∀ r ∈ Icc lo hi, ∀ u ≥ b, ‖k r u‖+‖k₁ r u‖ ≤ E*Real.exp (-u))
    (φ φ₀ φ₁ : RealRadialTest a) (m₀ m₁ : C(ℝ,ℝ))
    (hs : ∀ u ∉ Ioo a b, φ.toFun u = 0 ∧ φ₀.toFun u = 0 ∧ φ₁.toFun u = 0)
    (hMoment : ∀ r ∈ Icc lo hi, (∫ u in a..b,
        k r u *
          (φ.toFun u-m₀ r*φ₀.toFun u-m₁ r*φ₁.toFun u)/u^2) = 0) :
    ∃ W ≥ (0:ℝ), ∀ r : ℝ, ∃ z : PoincareSpectralSpace q, r ∈ Icc lo hi →
      ‖z‖ ≤ W ∧ poincareResolvent q
        (r⁻¹ • z + (φ.vector ha hq hn-m₀ r • φ₀.vector ha hq hn-m₁ r • φ₁.vector ha hq hn)) = z := by
  obtain ⟨D,hD,U,hU,hsol⟩ := exists_radial_ode_for_moments hlo hband ha hab k k₁ hkC hKpos hKderiv hKtail
    φ φ₀ φ₁ m₀ m₁ hs hMoment
  let A := a/(n.natAbs:ℝ)
  let Q := max 1 A⁻¹
  let M : ℕ := (⌊Q/(A*q)⌋₊+1)*(⌈2*Q⌉₊+1)
  let W : ℝ := Real.sqrt ((M:ℝ)/a)*U
  refine ⟨W,mul_nonneg (Real.sqrt_nonneg _) hU,fun r => ?_⟩
  by_cases hr : r ∈ Icc lo hi
  · obtain ⟨w,v,w₂,hw₂,hw,hv,hleft,hbound,hdec,heq⟩ := hsol r hr
    let f := correctedRadialTest φ φ₀ φ₁ m₀ m₁ r
    have hfhi (u : ℝ) (hu : u ≥ b) : f.toFun u = 0 := by
      have hz := hs u (fun h => hu.not_gt h.2)
      simp only [f,correctedRadialTest,RealRadialTest.sub_apply,RealRadialTest.smul_apply,hz.1,hz.2.1,hz.2.2,
        mul_zero,sub_zero]
    obtain ⟨z,hz,hT⟩ := exists_radial_resolvent_of_decaying_solution hq hn ha hab f
      hD hU hw₂ hw hv hleft hfhi hbound hdec heq
    refine ⟨z,fun _ => ⟨hz,?_⟩⟩
    have he : 1+(r⁻¹-1) = r⁻¹ := by ring
    simpa only [he,f,correctedRadialTest,RealRadialTest.vector_sub,RealRadialTest.vector_smul] using hT
  · exact ⟨0,fun h => False.elim (hr h)⟩
theorem poincare_cutoff_eq_of_radial_moments {q : ℕ} (hq : 0 < q) {n : ℤ} (hn : n ≠ 0)
    {lo hi a b : ℝ} (hlo : 0 < lo) (hband : lo < hi) (ha : 0 < a) (hab : a < b)
    (k k₁ : ℝ → ℝ → ℝ) (hkC : ContinuousOn (fun r => k r b) (Icc lo hi))
    (hKpos : ∀ r ∈ Icc lo hi, 0 < k r b)
    (hKderiv : ∀ r ∈ Icc lo hi, ∀ u ≥ a, HasDerivAt (k r) (k₁ r u) u ∧
      HasDerivAt (k₁ r) (((2*Real.pi)^2-(r⁻¹-1)/u^2)*k r u) u)
    (hKtail : ∃ E > 0, ∀ r ∈ Icc lo hi, ∀ u ≥ b, ‖k r u‖+‖k₁ r u‖ ≤ E*Real.exp (-u))
    (φ φ₀ φ₁ : RealRadialTest a) (m₀ m₁ : C(ℝ,ℝ))
    (hs : ∀ u ∉ Ioo a b, φ.toFun u = 0 ∧ φ₀.toFun u = 0 ∧ φ₁.toFun u = 0)
    (hMoment : ∀ r ∈ Icc lo hi, (∫ u in a..b,
        k r u *
          (φ.toFun u-m₀ r*φ₀.toFun u-m₁ r*φ₁.toFun u)/u^2) = 0)
    (cutoff : C(spectrum ℝ (poincareResolvent q),ℝ))
    (hcut : ∀ r : spectrum ℝ (poincareResolvent q), (r:ℝ) ∉ Icc lo hi → cutoff r = 0) :
    let S := spectrum ℝ (poincareResolvent q)
    poincareSpectralMultiplier q cutoff (φ.vector ha hq hn) =
      poincareSpectralMultiplier q (cutoff*m₀.restrict S) (φ₀.vector ha hq hn) +
        poincareSpectralMultiplier q (cutoff*m₁.restrict S) (φ₁.vector ha hq hn) := by
  let T := poincareResolvent q
  obtain ⟨W,hW,hsol⟩ := exists_radial_corrector_for_moments hq hn hlo hband ha hab k k₁ hkC hKpos hKderiv hKtail
    φ φ₀ φ₁ m₀ m₁ hs hMoment
  choose z hz using hsol
  let w (r : ℝ) := r⁻¹ • z r
  have hstep (r : ℝ) (hr : r ∈ Icc lo hi) :=
    radial_resolvent_corrector T _ _ _ (z r) hlo hr.1 (hz r hr).1 (hz r hr).2
  apply cutoff_eq_of_energy_radial_resolvent T (poincareResolvent_properties q).2.1.isSelfAdjoint
    (poincareResolvent_properties q).1 hband cutoff m₀ m₁ _ _ _ w (div_nonneg hW hlo.le) hcut
  · exact fun r hr => (hstep r hr).2
  · exact fun r hr => (hstep r hr).1
private theorem poincare_regular_cutoff_eq_of_moments {q : ℕ} (hq : 0 < q) {n : ℤ} (hn : n ≠ 0)
    {lo hi a b : ℝ} (hlo : 0 < lo) (hband : lo < hi) (hhi : hi ≤ 4/5)
    (ha : 0 < a) (hab : a < b) (hb : 1 ≤ b) (hHigh : lo⁻¹-5/4 ≤ 2*Real.pi*b)
    (φ φ₀ φ₁ : RealRadialTest a) (m₀ m₁ : C(ℝ,ℝ))
    (hs : ∀ u ∉ Ioo a b, φ.toFun u = 0 ∧ φ₀.toFun u = 0 ∧ φ₁.toFun u = 0)
    (hMoment : ∀ r ∈ Icc lo hi, (∫ u in a..b,
        regularWhittaker (regularBesselOrder lo r) u *
          (φ.toFun u-m₀ r*φ₀.toFun u-m₁ r*φ₁.toFun u)/u^2) = 0)
    (cutoff : C(spectrum ℝ (poincareResolvent q),ℝ))
    (hcut : ∀ r : spectrum ℝ (poincareResolvent q), (r:ℝ) ∉ Icc lo hi → cutoff r = 0) :
    let S := spectrum ℝ (poincareResolvent q)
    poincareSpectralMultiplier q cutoff (φ.vector ha hq hn) =
      poincareSpectralMultiplier q (cutoff*m₀.restrict S) (φ₀.vector ha hq hn) +
        poincareSpectralMultiplier q (cutoff*m₁.restrict S) (φ₁.vector ha hq hn) := by
  let k (r u : ℝ) := regularWhittaker (regularBesselOrder lo r) u
  let k₁ (r u : ℝ) := regularWhittakerFirst (regularBesselOrder lo r) u
  have hKpos (r : ℝ) (hr : r ∈ Icc lo hi) : 0 < k r b := by
    apply regularWhittaker_pos (zero_lt_one.trans_le hb)
    have he := regularBesselOrder_eq hlo hhi hr
    have hinv : r⁻¹ ≤ lo⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le hlo hr.1
    change (regularBesselOrder lo r)^2 ≤ 2*Real.pi*b
    linarith only [hHigh,he,hinv]
  let refHeight (r : ℝ) := (regularBesselOrder lo r,b)
  have hRefHeight : Continuous refHeight := (continuous_regularBesselOrder hlo).prodMk continuous_const
  have hBpos : 0 < b := zero_lt_one.trans_le hb
  have hkC : Continuous (fun r => k r b) := continuous_iff_continuousAt.2 fun r =>
    (continuousAt_regularWhittaker (p := refHeight r) hBpos).comp (f := refHeight) hRefHeight.continuousAt
  have hder (r : ℝ) (hr : r ∈ Icc lo hi) (u : ℝ) (hu : a ≤ u) :
      HasDerivAt (k r) (k₁ r u) u ∧
        HasDerivAt (k₁ r) (((2*Real.pi)^2-(r⁻¹-1)/u^2)*k r u) u := by
    rw [← regularBesselOrder_eq hlo hhi hr]
    exact regularWhittaker_derivatives _ (ha.trans_le hu)
  obtain ⟨E,hE,hExp⟩ := regularWhittaker_exp_bound
  exact poincare_cutoff_eq_of_radial_moments hq hn hlo hband ha hab k k₁ hkC.continuousOn hKpos hder
    ⟨E,hE,fun r _ u hu => hExp (regularBesselOrder lo r) u (hb.trans hu)⟩ φ φ₀ φ₁ m₀ m₁ hs hMoment cutoff hcut
private theorem exists_regular_reference_coefficients {lo hi a b : ℝ}
    (hlo : 0 < lo) (hband : lo < hi) (ha : 0 < a) (hab : a ≤ b)
    (φ φ₀ φ₁ : RealRadialTest a)
    (hRef : ∀ r ∈ Icc lo hi, 0 < (regularRadialMoment lo a b φ₀ r)^2+(regularRadialMoment lo a b φ₁ r)^2) :
    let M := regularRadialMoment lo a b φ
    let M₀ := regularRadialMoment lo a b φ₀
    let M₁ := regularRadialMoment lo a b φ₁
    ∃ m₀ m₁ : C(ℝ,ℝ),
      (∀ r ∈ Icc lo hi, m₀ r = M r*M₀ r/(M₀ r^2+M₁ r^2) ∧
        m₁ r = M r*M₁ r/(M₀ r^2+M₁ r^2)) ∧
      ∀ r ∈ Icc lo hi, (∫ u in a..b, regularWhittaker (regularBesselOrder lo r) u *
        (φ.toFun u-m₀ r*φ₀.toFun u-m₁ r*φ₁.toFun u)/u^2) = 0 := by
  let M := regularRadialMoment lo a b φ
  let M₀ := regularRadialMoment lo a b φ₀
  let M₁ := regularRadialMoment lo a b φ₁
  let Δ (r : ℝ) := M₀ r^2+M₁ r^2
  have hM : Continuous M := continuous_regularRadialMoment hlo ha hab φ
  have hM₀ : Continuous M₀ := continuous_regularRadialMoment hlo ha hab φ₀
  have hM₁ : Continuous M₁ := continuous_regularRadialMoment hlo ha hab φ₁
  have hΔ : Continuous Δ := (hM₀.pow 2).add (hM₁.pow 2)
  obtain ⟨r₀,hr₀,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hband.le) hΔ.continuousOn
  let d (r : ℝ) := max (Δ r₀) (Δ r)
  have hdC : Continuous d := continuous_const.max hΔ
  have hd (r : ℝ) : 0 < d r := (hRef r₀ hr₀).trans_le (le_max_left _ _)
  let m₀ : C(ℝ,ℝ) := ⟨fun r => M r*M₀ r/d r,(hM.mul hM₀).div hdC (fun r => (hd r).ne')⟩
  let m₁ : C(ℝ,ℝ) := ⟨fun r => M r*M₁ r/d r,(hM.mul hM₁).div hdC (fun r => (hd r).ne')⟩
  have hm₀ (r : ℝ) (hr : r ∈ Icc lo hi) : m₀ r = M r*M₀ r/Δ r := by
    change M r*M₀ r/d r = _
    rw [show d r = Δ r from max_eq_right (hmin hr)]
  have hm₁ (r : ℝ) (hr : r ∈ Icc lo hi) : m₁ r = M r*M₁ r/Δ r := by
    change M r*M₁ r/d r = _
    rw [show d r = Δ r from max_eq_right (hmin hr)]
  refine ⟨m₀,m₁,fun r hr => ⟨hm₀ r hr,hm₁ r hr⟩,?_⟩
  intro r hr
  let k (u : ℝ) := regularWhittaker (regularBesselOrder lo r) u
  let P (ψ : RealRadialTest a) (u : ℝ) := k u*ψ.toFun u/u^2
  have hInt (ψ : RealRadialTest a) : IntervalIntegrable (P ψ) volume a b := by
    have hkC : ContinuousOn k (Icc a b) := fun u hu =>
      (regularWhittaker_derivatives _ (ha.trans_le hu.1)).1.continuousAt.continuousWithinAt
    have hpC : ContinuousOn (P ψ) (Icc a b) := (hkC.mul ψ.smooth.continuous.continuousOn).div
      (continuous_id.pow 2).continuousOn (fun u hu => pow_ne_zero _ (ha.trans_le hu.1).ne')
    exact hpC.intervalIntegrable_of_Icc hab
  have he (u : ℝ) : k u*(φ.toFun u-m₀ r*φ₀.toFun u-m₁ r*φ₁.toFun u)/u^2 =
      P φ u-m₀ r*P φ₀ u-m₁ r*P φ₁ u := by simp only [P,div_eq_mul_inv]; ring
  change (∫ u in a..b, k u*(φ.toFun u-m₀ r*φ₀.toFun u-m₁ r*φ₁.toFun u)/u^2) = 0
  simp_rw [he]
  rw [intervalIntegral.integral_sub ((hInt φ).sub ((hInt φ₀).const_mul _)) ((hInt φ₁).const_mul _),
    intervalIntegral.integral_sub (hInt φ) ((hInt φ₀).const_mul _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  change M r-m₀ r*M₀ r-m₁ r*M₁ r = 0
  rw [hm₀ r hr,hm₁ r hr]
  field_simp [show Δ r ≠ 0 from (hRef r hr).ne']
  simp only [Δ]
  ring
end
end H1Spectrum
end
/- H1S1OscillatorMoments -/
section
open MeasureTheory Set
namespace H1Spectrum
private theorem oscillator_moment_step {a b t : ℝ}
    {f g V w w₁ w₂ : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, HasDerivAt g ((V x-t^2)*f x) x)
    (hw : ∀ x, HasDerivAt w (w₁ x) x)
    (hw₁ : ∀ x, HasDerivAt w₁ (V x*w x-w₂ x) x) (hw₂ : Continuous w₂)
    (h0 : w a = 0 ∧ w₁ a = 0 ∧ w b = 0 ∧ w₁ b = 0) :
    (∫ x in a..b, f x*w₂ x) = t^2*(∫ x in a..b, f x*w x) := by
  let W (x : ℝ) := f x*w₁ x-g x*w x
  have hW (x : ℝ) : HasDerivAt W (t^2*(f x*w x)-f x*w₂ x) x := by
    have h := ((hf x).mul (hw₁ x)).sub ((hg x).mul (hw x))
    change HasDerivAt W _ x at h
    exact h.congr_deriv (by ring)
  have hfC : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have hwC : Continuous w := continuous_iff_continuousAt.2 fun x => (hw x).continuousAt
  have hI₁ : IntervalIntegrable (fun x => t^2*(f x*w x)) volume a b :=
    ((hfC.mul hwC).const_mul (t^2)).intervalIntegrable a b
  have hI₂ : IntervalIntegrable (fun x => f x*w₂ x) volume a b :=
    (hfC.mul hw₂).intervalIntegrable a b
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (fun x _ => hW x) (hI₁.sub hI₂)
  have ha : W a = 0 := by simp [W,h0.1,h0.2.1]
  have hb : W b = 0 := by simp [W,h0.2.2.1,h0.2.2.2]
  change (∫ x in a..b, t^2*(f x*w x)-f x*w₂ x) = W b-W a at hI
  rw [intervalIntegral.integral_sub hI₁ hI₂,intervalIntegral.integral_const_mul,ha,hb,sub_zero] at hI
  exact (sub_eq_zero.mp hI).symm
private theorem two_reference_moments_lower {A x y M₀ M₁ : ℝ} (hA : 0 ≤ A) (hE : A^2 = x^2+y^2)
    (h₀ : |M₀-x| ≤ A/4) (h₁ : |M₁-y| ≤ A/4) : A^2/8 ≤ M₀^2+M₁^2 := by
  have hxy : A ≤ |x|+|y| := (sq_le_sq₀ hA (by positivity)).1 (by
    nlinarith only [hE,sq_abs x,sq_abs y,mul_nonneg (abs_nonneg x) (abs_nonneg y)])
  have h₀' : |x| ≤ |M₀|+A/4 := by
    calc
      _ = |M₀-(M₀-x)| := by rw [sub_sub_cancel]
      _ ≤ |M₀|+|M₀-x| := abs_sub _ _
      _ ≤ _ := add_le_add le_rfl h₀
  have h₁' : |y| ≤ |M₁|+A/4 := by
    calc
      _ = |M₁-(M₁-y)| := by rw [sub_sub_cancel]
      _ ≤ |M₁|+|M₁-y| := abs_sub _ _
      _ ≤ _ := add_le_add le_rfl h₁
  have hL : A/2 ≤ |M₀|+|M₁| := by linarith only [hxy,h₀',h₁']
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ A/2) hL 2
  nlinarith only [hsq,sq_nonneg (|M₀| - |M₁|),sq_abs M₀,sq_abs M₁]
end H1Spectrum
end
/- H1S1RegularLogEnergy -/
section
namespace H1Spectrum
noncomputable section
private def regularLogEnergy (t : ℝ) (f g : ℝ → ℝ) (s : ℝ) : ℝ :=
  f s ^ 2 + (g s / t) ^ 2
private theorem regularLogEnergy_le {a t b s s₀ : ℝ} (ha : 0 ≤ a) (ht : 0 < t)
    {f g : ℝ → ℝ} (hf : ∀ u, HasDerivAt f (g u) u)
    (hg : ∀ u, HasDerivAt g ((a*Real.exp (2*u)-t^2)*f u) u)
    (hs : s ≤ b) (hs₀ : s₀ ≤ b) :
    regularLogEnergy t f g s ≤ Real.exp (a/(2*t)*Real.exp (2*b)) *
      regularLogEnergy t f g s₀ := by
  let E := regularLogEnergy t f g
  let Q (u : ℝ) := a/(2*t)*Real.exp (2*u)
  let dQ (u : ℝ) := a*Real.exp (2*u)/t
  let dE (u : ℝ) := dQ u * (2*f u*(g u/t))
  have hE (u : ℝ) : 0 ≤ E u := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hQ (u : ℝ) : 0 ≤ Q u := by dsimp only [Q]; positivity
  have hDm (u : ℝ) : 0 ≤ dQ u := by dsimp only [dQ]; positivity
  have hQmono : Monotone Q := fun u v huv =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  have hQder (u : ℝ) : HasDerivAt Q (dQ u) u := by
    have h := (((hasDerivAt_id u).const_mul (2:ℝ)).exp).const_mul (a/(2*t))
    convert h using 1 <;> first
      | rfl
      | (simp only [dQ,id_eq,mul_one]; field_simp [ht.ne'] <;> ring)
  have hEder (u : ℝ) : HasDerivAt E (dE u) u := by
    have h := ((hf u).pow 2).add (((hg u).div_const t).pow 2)
    convert h using 1 <;> first
      | rfl
      | (norm_num [dE,dQ] <;> field_simp [ht.ne'] <;> ring)
  have habs (u : ℝ) : |dE u| ≤ dQ u*E u := by
    rw [show dE u = dQ u*(2*f u*(g u/t)) from rfl,abs_mul,abs_of_nonneg (hDm u)]
    refine mul_le_mul_of_nonneg_left ?_ (hDm u)
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    change 2 * |f u| * |g u/t| ≤ f u^2+(g u/t)^2
    nlinarith only [sq_nonneg (|f u|-|g u/t|),sq_abs (f u),sq_abs (g u/t)]
  let P (u : ℝ) := Real.exp (Q u)*E u
  let M (u : ℝ) := Real.exp (-Q u)*E u
  have hP (u : ℝ) : HasDerivAt P (Real.exp (Q u)*(dQ u*E u+dE u)) u := by
    convert ((hQder u).exp.mul (hEder u)) using 1 <;> first | rfl | ring
  have hM (u : ℝ) : HasDerivAt M (Real.exp (-Q u)*(dE u-dQ u*E u)) u := by
    convert ((hQder u).neg.exp.mul (hEder u)) using 1 <;> first
      | rfl
      | (simp only [Pi.neg_apply]; ring)
  have hp : Monotone P := by
    apply monotone_of_deriv_nonneg (fun u => (hP u).differentiableAt)
    intro u
    rw [(hP u).deriv]
    exact mul_nonneg (Real.exp_pos _).le (by linarith [(abs_le.mp (habs u)).1])
  have hm : Antitone M := by
    apply antitone_of_deriv_nonpos (fun u => (hM u).differentiableAt)
    intro u
    rw [(hM u).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.mpr (abs_le.mp (habs u)).2)
  change E s ≤ Real.exp (Q b)*E s₀
  rcases le_total s s₀ with h | h
  · calc
      _ = Real.exp (-Q s)*P s := by
        rw [show P s = Real.exp (Q s)*E s from rfl,← mul_assoc,← Real.exp_add,
          neg_add_cancel,Real.exp_zero,one_mul]
      _ ≤ Real.exp (-Q s)*P s₀ := mul_le_mul_of_nonneg_left (hp h) (Real.exp_pos _).le
      _ = Real.exp (Q s₀-Q s)*E s₀ := by
        rw [show P s₀ = Real.exp (Q s₀)*E s₀ from rfl,← mul_assoc,← Real.exp_add,neg_add_eq_sub]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr ((sub_le_self _ (hQ s)).trans (hQmono hs₀))) (hE s₀)
  · calc
      _ = Real.exp (Q s)*M s := by
        rw [show M s = Real.exp (-Q s)*E s from rfl,← mul_assoc,← Real.exp_add,
          add_neg_cancel,Real.exp_zero,one_mul]
      _ ≤ Real.exp (Q s)*M s₀ := mul_le_mul_of_nonneg_left (hm h) (Real.exp_pos _).le
      _ = Real.exp (Q s-Q s₀)*E s₀ := by
        rw [show M s₀ = Real.exp (-Q s₀)*E s₀ from rfl,← mul_assoc,← Real.exp_add,sub_eq_add_neg]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr ((sub_le_self _ (hQ s₀)).trans (hQmono hs))) (hE s₀)
open H1Head.Spectrum Real
private theorem ordinaryK_log_energy_le {t b s s₀ : ℝ} (ht : 0 < t) (hs : s ≤ b) (hs₀ : s₀ ≤ b) :
    let f (u : ℝ) := H1AWu.ordinaryK (t/2) (2*π*exp u)
    let g (u : ℝ) := (2*π*exp u) * hyperbolicBesselMoment (fun v => cos (t*v)) 1 (2*π*exp u)
    regularLogEnergy t f g s ≤ exp ((2*π)^2/(2*t)*exp (2*b))*regularLogEnergy t f g s₀ := by
  let K := H1AWu.ordinaryK (t/2)
  let K' := hyperbolicBesselMoment (fun v => cos (t*v)) 1
  let K'' := hyperbolicBesselMoment (fun v => cos (t*v)) 2
  let x (u : ℝ) := 2*π*exp u
  let f (u : ℝ) := K (x u)
  let g (u : ℝ) := x u * K' (x u)
  obtain ⟨hK,hK',hode⟩ := ordinaryK_moment_derivatives t
  have hp (u : ℝ) : 0 < x u := by dsimp only [x]; positivity
  have hx (u : ℝ) : HasDerivAt x (x u) u := by
    simpa only [x,mul_one,id_eq] using ((hasDerivAt_id u).exp).const_mul (2*π)
  apply regularLogEnergy_le (a := (2*π)^2) (sq_nonneg _) ht (f := f) (g := g) ?_ ?_ hs hs₀
  · intro u
    simpa only [f,g,K,K',Function.comp_def,mul_comm] using (hK (x u) (hp u)).comp u (hx u)
  · intro u
    have h : HasDerivAt g (x u * (K'' (x u) * x u) + x u * K' (x u)) u := by
      change HasDerivAt (x * (K' ∘ x)) _ u
      simpa only [K',K'',Function.comp_def,add_comm] using
        (hx u).mul ((hK' (x u) (hp u)).comp u (hx u))
    convert h using 1
    have he : (x u)^2 = (2*π)^2*exp (2*u) := by
      rw [show x u = 2*π*exp u from rfl,mul_pow,pow_two (exp u),← Real.exp_add]
      congr 2
      ring
    calc
      _ = ((x u)^2-t^2)*K (x u) := by rw [he]
      _ = (x u)^2*K'' (x u)+x u*K' (x u) := by
        have hz := hode (x u) (hp u)
        exact (sub_eq_zero.mp hz).symm
      _ = _ := by ring
end
end H1Spectrum
end
/- H1S1RegularMomentDecay -/
section
open Filter MeasureTheory Real Set
open H1Head.Spectrum
open scoped ContDiff
namespace H1Spectrum
noncomputable section
private def regularLogAmplitude (t : ℝ) : ℝ :=
  sqrt (regularLogEnergy t (ordinaryKLog t (2*π)) (ordinaryKLogDerivative t (2*π)) 0)
private theorem regularLogAmplitude_nonneg (t : ℝ) : 0 ≤ regularLogAmplitude t :=
  sqrt_nonneg _
private theorem regularLogAmplitude_pos {t : ℝ} (ht : 0 < t) : 0 < regularLogAmplitude t := by
  let r := max 1 (t^2)
  have hr : 0 < r := zero_lt_one.trans_le (le_max_left _ _)
  have hTr : t^2 ≤ 2*π*r := (le_max_right _ _).trans
    (le_mul_of_one_le_left hr.le (by linarith [Real.pi_gt_three]))
  have hK := regularWhittaker_pos hr hTr
  have hlog : 0 ≤ log r := Real.log_nonneg (le_max_left _ _)
  let f := ordinaryKLog t (2*π)
  let g := ordinaryKLogDerivative t (2*π)
  have hkr : regularWhittaker t r = sqrt r*f (log r) := by
    change sqrt r*besselKImag t (2*π*r) = sqrt r*H1AWu.ordinaryK (t/2) (2*π*exp (log r))
    rw [Real.exp_log hr]
    simp only [besselKImag,H1AWu.ordinaryK,H1AWu.ordinaryKIntegrand,show 2*(t/2) = t by ring]
  rw [hkr] at hK
  have hf : 0 < f (log r) := (mul_pos_iff_of_pos_left (sqrt_pos.2 hr)).1 hK
  have he : 0 < regularLogEnergy t f g (log r) :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hf) (sq_nonneg _)
  have hE := ordinaryK_log_energy_le ht (le_refl (log r)) hlog
  change regularLogEnergy t f g (log r) ≤ _ * regularLogEnergy t f g 0 at hE
  apply sqrt_pos.2
  exact (mul_pos_iff_of_pos_left (exp_pos _)).1 (he.trans_le hE)
private theorem ordinaryK_log_amplitude_bound {t b s : ℝ} (ht : 1 ≤ t) (hb : 0 ≤ b) (hs : s ≤ b) :
    |ordinaryKLog t (2*π) s| ≤ exp ((2*π)^2*exp (2*b)/2)*regularLogAmplitude t := by
  let f := ordinaryKLog t (2*π)
  let g := ordinaryKLogDerivative t (2*π)
  have hE := ordinaryK_log_energy_le (zero_lt_one.trans_le ht) hs hb
  have ht' : 0 < 2*t := by positivity
  have hPow : (2*π)^2/(2*t)*exp (2*b) ≤ (2*π)^2*exp (2*b)/2 := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  have hpoint : |f s| ≤ sqrt (regularLogEnergy t f g s) := by
    rw [← sqrt_sq_eq_abs]
    exact sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  refine hpoint.trans ((sqrt_le_sqrt hE).trans ?_)
  rw [sqrt_mul (exp_pos _).le]
  refine mul_le_mul_of_nonneg_right ?_ (regularLogAmplitude_nonneg t)
  exact (sqrt_le_self_iff.mpr (Or.inr (one_le_exp (by positivity)))).trans (exp_le_exp.mpr hPow)
private theorem deriv_zero_off_Icc {w : ℝ → ℝ} {a₀ b₀ : ℝ}
    (hs : ∀ x ∉ Icc a₀ b₀, w x = 0) (x : ℝ) (hx : x ∉ Icc a₀ b₀) : deriv w x = 0 := by
  refine ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_).deriv
  filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy
  exact hs y hy
private theorem norm_interval_moment_le {a b B : ℝ} (hab : a ≤ b) {f w : ℝ → ℝ}
    (hf : Continuous f) (hw : Continuous w) (hB : ∀ x ∈ Icc a b, |f x| ≤ B) :
    |∫ x in a..b, f x*w x| ≤ (∫ x in a..b, |w x|)*B := by
  calc
    _ ≤ ∫ x in a..b, |f x*w x| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (f := fun x => f x*w x) hab
    _ ≤ ∫ x in a..b, |w x| * B := by
      apply intervalIntegral.integral_mono_on hab ((hf.mul hw).abs.intervalIntegrable _ _)
        ((hw.abs.mul_const B).intervalIntegrable _ _)
      intro x hx
      change |f x*w x| ≤ |w x| * B
      rw [abs_mul,mul_comm (|f x|)]
      exact mul_le_mul_of_nonneg_left (hB x hx) (abs_nonneg _)
    _ = _ := intervalIntegral.integral_mul_const B _
private def oscillatorProfileMass (a b : ℝ) (V : ℝ → ℝ) : ℕ → (ℝ → ℝ) → ℝ
  | 0, w => ∫ x in a..b, |w x|
  | k+1, w => oscillatorProfileMass a b V k (fun x => V x*w x) +
      oscillatorProfileMass a b V k (deriv (deriv w))
private theorem oscillatorProfileMass_nonneg {a b : ℝ} (hab : a ≤ b) (V : ℝ → ℝ)
    (k : ℕ) (w : ℝ → ℝ) : 0 ≤ oscillatorProfileMass a b V k w := by
  induction k generalizing w with
  | zero => exact intervalIntegral.integral_nonneg hab (fun _ _ => abs_nonneg _)
  | succ k ih => exact add_nonneg (ih _) (ih _)
private theorem natCast_le_contDiff_infty (n : ℕ) : (n : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.2 (show (n : ℕ∞) ≤ ⊤ from le_top)
private theorem oscillator_moment_decay_of_profileMass {a a₀ b₀ b : ℝ} (hab : a ≤ b)
    (ha : a < a₀) (hb : b₀ < b) {V : ℝ → ℝ} (hV : ContDiff ℝ ∞ V) (k : ℕ)
    {w : ℝ → ℝ} (hw : ContDiff ℝ (2*k:ℕ) w) (hs : ∀ x ∉ Icc a₀ b₀, w x = 0) :
    ∀ {t scale B : ℝ} (ht : 0 < t) (hscale : scale ∈ Icc (0:ℝ) 1) (hB : 0 ≤ B)
      {f g : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (g x) x)
      (hg : ∀ x, HasDerivAt g ((scale*V x-t^2)*f x) x)
      (hfb : ∀ x ∈ Icc a b, |f x| ≤ B),
      |∫ x in a..b, f x*w x| ≤ oscillatorProfileMass a b V k w*B/(t^2)^k := by
  induction k generalizing w with
  | zero =>
    intro t scale B ht hscale hB f g hf hg hfb
    simpa only [oscillatorProfileMass,pow_zero,div_one] using norm_interval_moment_le hab
      (continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt) hw.continuous hfb
  | succ k ih =>
    let A (x : ℝ) := V x*w x
    let D := deriv (deriv w)
    have hw₂ : ContDiff ℝ ((2*k+1)+1:ℕ) w := by simpa only [Nat.mul_succ,add_assoc] using hw
    have hwd := hw₂.differentiable (by simp)
    have hw' : ContDiff ℝ (2*k+1:ℕ) (deriv w) := by
      rw [Nat.cast_add,Nat.cast_one] at hw₂
      exact hw₂.deriv'
    have hw'd := hw'.differentiable (by simp)
    have hD : ContDiff ℝ (2*k:ℕ) D := by
      rw [Nat.cast_add,Nat.cast_one] at hw'
      exact hw'.deriv'
    have hA : ContDiff ℝ (2*k:ℕ) A := (hV.of_le (natCast_le_contDiff_infty _)).mul
      (hw₂.of_le (by exact_mod_cast (show 2*k ≤ (2*k+1)+1 by omega)))
    have hsA (x : ℝ) (hx : x ∉ Icc a₀ b₀) : A x = 0 := by simp [A,hs x hx]
    have hsD (x : ℝ) (hx : x ∉ Icc a₀ b₀) : D x = 0 :=
      deriv_zero_off_Icc (deriv_zero_off_Icc hs) x hx
    let C₁ := oscillatorProfileMass a b V k A
    let C₂ := oscillatorProfileMass a b V k D
    intro t scale B ht hscale hB f g hf hg hfb
    have hwa : a ∉ Icc a₀ b₀ := fun h => (not_le_of_gt ha) h.1
    have hwb : b ∉ Icc a₀ b₀ := fun h => (not_le_of_gt hb) h.2
    have hfC : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
    let W (x : ℝ) := scale*A x-D x
    have hW : Continuous W := (hA.continuous.const_mul scale).sub hD.continuous
    have hstep := oscillator_moment_step (a := a) (b := b) hf hg
      (fun x => (hwd x).hasDerivAt)
      (fun x => ((hw'd x).hasDerivAt).congr_deriv
        (show D x = (scale*V x)*w x-W x by dsimp [A,W]; ring))
      hW ⟨hs a hwa,deriv_zero_off_Icc hs a hwa,hs b hwb,deriv_zero_off_Icc hs b hwb⟩
    have hsplit : (∫ x in a..b, f x*W x) =
        scale*(∫ x in a..b, f x*A x)-(∫ x in a..b, f x*D x) := by
      have he (x : ℝ) : f x*W x = scale*(f x*A x)-f x*D x := by dsimp [W]; ring
      have hfA : IntervalIntegrable (fun x => scale*(f x*A x)) volume a b :=
        ((hfC.mul hA.continuous).const_mul scale).intervalIntegrable _ _
      have hfD : IntervalIntegrable (fun x => f x*D x) volume a b :=
        (hfC.mul hD.continuous).intervalIntegrable _ _
      simp_rw [he]
      rw [intervalIntegral.integral_sub hfA hfD,intervalIntegral.integral_const_mul]
    have hsq : 0 < t^2 := sq_pos_of_pos ht
    have hmul : t^2*|∫ x in a..b, f x*w x| ≤ (C₁+C₂)*B/(t^2)^k := calc
      _ = |∫ x in a..b, f x*W x| := by rw [hstep,abs_mul,abs_of_pos hsq]
      _ ≤ scale*|∫ x in a..b, f x*A x| + |∫ x in a..b, f x*D x| := by
        rw [hsplit]
        exact (abs_sub _ _).trans_eq (by rw [abs_mul,abs_of_nonneg hscale.1])
      _ ≤ C₁*B/(t^2)^k+C₂*B/(t^2)^k :=
        add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hscale.2).trans (ih hA hsA ht hscale hB hf hg hfb))
          (ih hD hsD ht hscale hB hf hg hfb)
      _ = _ := by ring
    change _ ≤ (C₁+C₂)*B/(t^2)^(k+1)
    rw [pow_succ, ← div_div]
    exact (le_div_iff₀ hsq).2 ((mul_comm _ _).trans_le hmul)
private theorem ordinaryK_log_shifted_moment_decay_of_profileMass {a a₀ b₀ b : ℝ} (hab : a ≤ b)
    (ha : a < a₀) (hb : b₀ < b) (k : ℕ)
    {w : ℝ → ℝ} (hw : ContDiff ℝ (2*k:ℕ) w) (hs : ∀ x ∉ Icc a₀ b₀, w x = 0) :
    let V (x : ℝ) := (2*π)^2*exp (2*x)
    let M := exp ((2*π)^2*exp (2*max 0 b)/2)
    ∀ {t L : ℝ} (ht : 1 ≤ t) (hL : 0 ≤ L),
      |∫ x in a..b, ordinaryKLog t (2*π) (x-L)*w x| ≤
        (oscillatorProfileMass a b V k w*M)*regularLogAmplitude t/(t^2)^k := by
  dsimp only
  let V (x : ℝ) := (2*π)^2*exp (2*x)
  have hV : ContDiff ℝ ∞ V := by dsimp only [V]; fun_prop
  let M := exp ((2*π)^2*exp (2*max 0 b)/2)
  intro t L ht hL
  let f (x : ℝ) := ordinaryKLog t (2*π) (x-L)
  let g (x : ℝ) := ordinaryKLogDerivative t (2*π) (x-L)
  let scale := exp (-2*L)
  have hscale : scale ∈ Icc (0:ℝ) 1 := ⟨(exp_pos _).le,exp_le_one_iff.mpr (by linarith)⟩
  have hsft (x : ℝ) : HasDerivAt (fun x : ℝ => x-L) 1 x := (hasDerivAt_id x).sub_const L
  have hf (x : ℝ) : HasDerivAt f (g x) x := by
    have h := (ordinaryKLog_ode t (a := 2*π) (by positivity) (x-L)).1.comp x (hsft x)
    simpa only [f,g,Function.comp_def,mul_one] using h
  have hg (x : ℝ) : HasDerivAt g ((scale*V x-t^2)*f x) x := by
    have h := (ordinaryKLog_ode t (a := 2*π) (by positivity) (x-L)).2.comp x (hsft x)
    have he : (2*π)^2*exp (2*(x-L)) = scale*V x := by
      rw [show 2*(x-L) = -2*L+2*x by ring,exp_add]
      dsimp [scale,V]
      ring
    simpa only [f,g,Function.comp_def,mul_one,he] using h
  have hfb (x : ℝ) (hx : x ∈ Icc a b) : |f x| ≤ M*regularLogAmplitude t :=
    ordinaryK_log_amplitude_bound ht (le_max_left 0 b)
      ((sub_le_self x hL).trans (hx.2.trans (le_max_right 0 b)))
  simpa only [f,mul_assoc] using
    oscillator_moment_decay_of_profileMass hab ha hb hV k hw hs (zero_lt_one.trans_le ht)
      hscale (mul_nonneg (exp_pos _).le (regularLogAmplitude_nonneg t)) hf hg hfb
end
end H1Spectrum
end
/- H1S1RegularLowOrder -/
section
open MeasureTheory Real Set
open H1Head.Spectrum
namespace H1Spectrum
noncomputable section
private theorem ordinaryK_log_growth_le (t s : ℝ) :
    |ordinaryKLog t (2*π) s| ≤ max 0 (-s)+1 := by
  let z := 2*π*exp s
  let M := max 0 (-s)
  let F (u : ℝ) := exp (-(z*cosh u))*cos (t*u)
  have hM : 0 ≤ M := le_max_left _ _
  have hzs : 0 < z := by dsimp only [z]; positivity
  have hF : IntegrableOn F (Ioi 0) := by
    have he (u : ℝ) (_ : 0 ≤ u) : ‖cos (t*u)‖ ≤ exp (0*u) := by
      simpa only [norm_eq_abs,zero_mul,exp_zero] using abs_cos_le_one (t*u)
    simpa only [F,pow_zero,one_mul] using
      hyperbolicBesselMoment_integrable (by fun_prop : Measurable (fun u : ℝ => cos (t*u))) le_rfl he hzs 0
  have h0 (u : ℝ) : ‖F u‖ ≤ exp (-(z*cosh u)) := by
    dsimp only [F]
    rw [norm_mul,norm_of_nonneg (exp_pos _).le,norm_eq_abs]
    exact mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)
  have hd : Disjoint (Ioc 0 M) (Ioi M) := disjoint_left.2 fun _ h₀ h₁ => (not_lt_of_ge h₀.2) h₁
  have hnorm : IntegrableOn (fun u => ‖F u‖) (Ioi 0) := hF.norm
  have h₁ : IntegrableOn (fun u => ‖F u‖) (Ioc 0 M) := hnorm.mono_set Ioc_subset_Ioi_self
  have h₂ : IntegrableOn (fun u => ‖F u‖) (Ioi M) := hnorm.mono_set (Ioi_subset_Ioi hM)
  have hnear : (∫ u in Ioc 0 M, ‖F u‖) ≤ M := by
    have hi : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc 0 M) :=
      (continuous_const.intervalIntegrable _ _).1
    calc
      _ ≤ ∫ _ in Ioc 0 M, (1:ℝ) := setIntegral_mono_on h₁ hi measurableSet_Ioc fun u _ =>
        (h0 u).trans (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hzs.le (cosh_pos u).le)))
      _ = _ := by rw [← intervalIntegral.integral_of_le hM]; simp
  have hfar : (∫ u in Ioi M, ‖F u‖) ≤ 1 := by
    have hi : IntegrableOn (fun u => exp M*exp (-u)) (Ioi M) := by
      simpa only [IntegrableOn,neg_one_mul] using (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) M).const_mul (exp M)
    calc
      _ ≤ ∫ u in Ioi M, exp M*exp (-u) := setIntegral_mono_on h₂ hi measurableSet_Ioi fun u _ => by
        refine (h0 u).trans ?_
        rw [← exp_add]
        apply exp_le_exp.mpr
        have hm : -M ≤ s := neg_le.mp (le_max_right (0:ℝ) (-s))
        have hcosh : exp u/2 ≤ cosh u := by rw [cosh_eq]; linarith only [exp_pos (-u)]
        have hE : u-M ≤ exp (u-M) := by linarith only [add_one_le_exp (u-M)]
        have hp : 1 ≤ π := by linarith only [Real.pi_gt_three]
        have hZ : exp (u-M) ≤ z*cosh u := calc
          _ ≤ exp (s+u) := exp_le_exp.mpr (by linarith only [hm])
          _ ≤ π*exp (s+u) := le_mul_of_one_le_left (exp_pos _).le hp
          _ = z*(exp u/2) := by dsimp only [z]; rw [exp_add]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hcosh hzs.le
        linarith only [hE.trans hZ]
      _ = _ := by rw [integral_const_mul,integral_exp_neg_Ioi,← exp_add,add_neg_cancel,exp_zero]
  have hK : ordinaryKLog t (2*π) s = ∫ u in Ioi 0,F u := by
    simp only [ordinaryKLog,H1AWu.ordinaryK,H1AWu.ordinaryKIntegrand,F,z,show 2*(t/2) = t by ring]
  rw [hK,← norm_eq_abs,← Ioc_union_Ioi_eq_Ioi hM]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [setIntegral_union hd measurableSet_Ioi h₁ h₂]
  exact add_le_add hnear hfar
private theorem ordinaryK_log_shifted_moment_growth_of_mass {a b : ℝ} (hab : a ≤ b)
    {w : ℝ → ℝ} (hw : Continuous w) (t L : ℝ) (hL : 0 ≤ L) :
    |∫ x in a..b, ordinaryKLog t (2*π) (x-L)*w x| ≤
      ((∫ x in a..b, |w x|)*(1+max 0 (-a)))*(1+L) := by
  let M := max 0 (-a)
  have hM : 0 ≤ M := le_max_left _ _
  let f (x : ℝ) := ordinaryKLog t (2*π) (x-L)
  have hf : Continuous f :=
    (continuous_iff_continuousAt.2 fun x => (ordinaryKLog_ode t (by positivity : 0 < 2*π) x).1.continuousAt).comp
      (continuous_id.sub continuous_const)
  have hB (x : ℝ) (hx : x ∈ Icc a b) : |f x| ≤ (1+M)*(1+L) := by
    refine (ordinaryK_log_growth_le t (x-L)).trans ?_
    have he₀ : 0 ≤ M+L := add_nonneg hM hL
    have he₁ : -(x-L) ≤ M+L := by linarith only [le_max_right 0 (-a),hx.1]
    have he : M+L+1 ≤ (1+M)*(1+L) := by nlinarith only [mul_nonneg hM hL]
    exact (add_le_add (max_le he₀ he₁) (le_refl (1:ℝ))).trans he
  exact (norm_interval_moment_le hab hf hw hB).trans_eq (mul_assoc _ _ _).symm
end
end H1Spectrum
end
/- H1S1ThresholdWhittaker -/
section
open Function MeasureTheory Real Set
open H1.ShortC2 H1Head.Spectrum
namespace H1Spectrum
noncomputable section
theorem regularWhittaker_zero_eq_real : regularWhittaker 0 = realWhittaker 0 := by
  funext u
  simp only [regularWhittaker,realWhittaker,radialBesselSolution,besselKImag,realBesselK,
    realBesselKIntegrand,zero_mul,cos_zero,cosh_zero,mul_one]
theorem regularWhittakerFirst_zero_eq_real : regularWhittakerFirst 0 = realWhittakerFirst 0 := by
  funext u
  simp only [regularWhittakerFirst,realWhittakerFirst,radialBesselFirst,besselKImag,realBesselK,
    realBesselKIntegrand,zero_mul,cos_zero,cosh_zero,mul_one]
private def thresholdWhittaker (lo r u : ℝ) : ℝ :=
  regularWhittaker (regularBesselOrder lo r) u + realWhittaker (resolventBesselOrder r) u -
    realWhittaker 0 u
private def thresholdWhittakerFirst (lo r u : ℝ) : ℝ :=
  regularWhittakerFirst (regularBesselOrder lo r) u + realWhittakerFirst (resolventBesselOrder r) u -
    realWhittakerFirst 0 u
theorem resolventBesselOrder_zero_of_le {r : ℝ} (hr : r ≤ 4/5) : resolventBesselOrder r = 0 := by
  have hpos : 0 < max r (1/2) := (by norm_num : (0:ℝ) < 1/2).trans_le (le_max_right _ _)
  have hmax : max r (1/2) ≤ 4/5 := max_le hr (by norm_num)
  have h : (5/4:ℝ) ≤ (max r (1/2))⁻¹ := by
    simpa only [one_div,inv_div] using one_div_le_one_div_of_le hpos hmax
  exact sqrt_eq_zero_of_nonpos (sub_nonpos.mpr h)
theorem regularBesselOrder_zero_of_ge {lo r : ℝ} (hr : 4/5 ≤ r) :
    regularBesselOrder lo r = 0 := by
  have hmax : 4/5 ≤ max lo r := hr.trans (le_max_right _ _)
  have h : (max lo r)⁻¹ ≤ 5/4 := by
    simpa only [one_div,inv_div] using one_div_le_one_div_of_le (by norm_num) hmax
  exact sqrt_eq_zero_of_nonpos (sub_nonpos.mpr h)
theorem thresholdWhittaker_eq_regular {lo r : ℝ} (hr : r ≤ 4/5) :
    thresholdWhittaker lo r = regularWhittaker (regularBesselOrder lo r) ∧
    thresholdWhittakerFirst lo r = regularWhittakerFirst (regularBesselOrder lo r) := by
  constructor <;> funext u <;>
    simp only [thresholdWhittaker,thresholdWhittakerFirst,resolventBesselOrder_zero_of_le hr,add_sub_cancel_right]
theorem thresholdWhittaker_eq_real {lo r : ℝ} (hr : 4/5 ≤ r) :
    thresholdWhittaker lo r = realWhittaker (resolventBesselOrder r) ∧
    thresholdWhittakerFirst lo r = realWhittakerFirst (resolventBesselOrder r) := by
  constructor <;> funext u <;>
    simp only [thresholdWhittaker,thresholdWhittakerFirst,regularBesselOrder_zero_of_ge hr,
      regularWhittaker_zero_eq_real,regularWhittakerFirst_zero_eq_real,add_comm (realWhittaker 0 u),
      add_comm (realWhittakerFirst 0 u),add_sub_cancel_right]
theorem continuousAt_thresholdWhittaker {lo : ℝ} (hlo : 0 < lo) {p : ℝ × ℝ} (hp : 0 < p.2) :
    ContinuousAt (fun q : ℝ × ℝ => thresholdWhittaker lo q.1 q.2) p := by
  let P (q : ℝ × ℝ) := (regularBesselOrder lo q.1,q.2)
  let E (q : ℝ × ℝ) := (resolventBesselOrder q.1,q.2)
  let Z (q : ℝ × ℝ) := ((0:ℝ),q.2)
  have hP : Continuous P := ((continuous_regularBesselOrder hlo).comp continuous_fst).prodMk continuous_snd
  have hE : Continuous E := (continuous_resolventBesselOrder.comp continuous_fst).prodMk continuous_snd
  have hZ : Continuous Z := continuous_const.prodMk continuous_snd
  have hp₀ := (continuousAt_regularWhittaker (p := P p) hp).comp (f := P) hP.continuousAt
  have he := (continuousAt_realWhittaker (p := E p) hp).comp (f := E) hE.continuousAt
  have hz := (continuousAt_realWhittaker (p := Z p) hp).comp (f := Z) hZ.continuousAt
  exact (hp₀.add he).sub hz
theorem real_order_sq_on_exceptional {r : ℝ} (hr : 4/5 ≤ r) :
    1/4-(resolventBesselOrder r)^2 = r⁻¹-1 := by
  have hp : 0 < r := (by norm_num : (0:ℝ) < 4/5).trans_le hr
  have h₁ : 1/2 ≤ r := (by norm_num : (1/2:ℝ) ≤ 4/5).trans hr
  have hinv : r⁻¹ ≤ 5/4 := by
    simpa only [one_div,inv_div] using one_div_le_one_div_of_le (by norm_num) hr
  rw [resolventBesselOrder,max_eq_left h₁,Real.sq_sqrt (sub_nonneg.mpr hinv)]
  ring
theorem thresholdWhittaker_derivatives {lo r u : ℝ} (hlo : 0 < lo) (hr : lo ≤ r) (hu : 0 < u) :
    HasDerivAt (thresholdWhittaker lo r) (thresholdWhittakerFirst lo r u) u ∧
      HasDerivAt (thresholdWhittakerFirst lo r)
        (((2*π)^2-(r⁻¹-1)/u^2)*thresholdWhittaker lo r u) u := by
  rcases le_total r (4/5:ℝ) with h | h
  · obtain ⟨h₁,h₂⟩ := thresholdWhittaker_eq_regular (lo := lo) h
    rw [h₁,h₂,← regularBesselOrder_eq hlo (le_refl (4/5:ℝ)) ⟨hr,h⟩]
    exact regularWhittaker_derivatives _ hu
  · obtain ⟨h₁,h₂⟩ := thresholdWhittaker_eq_real (lo := lo) h
    rw [h₁,h₂,← real_order_sq_on_exceptional h]
    exact realWhittaker_derivatives (sqrt_nonneg _) hu
theorem thresholdWhittaker_pos {lo r u : ℝ} (hlo : 0 < lo) (hr : lo ≤ r) (hu : 0 < u)
    (hHigh : lo⁻¹-5/4 ≤ 2*π*u) : 0 < thresholdWhittaker lo r u := by
  rcases le_total r (4/5:ℝ) with h | h
  · rw [(thresholdWhittaker_eq_regular h).1]
    apply regularWhittaker_pos hu
    have h₁ := regularBesselOrder_eq hlo (le_refl (4/5:ℝ)) ⟨hr,h⟩
    have h₂ : r⁻¹ ≤ lo⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le hlo hr
    linarith only [h₁,h₂,hHigh]
  · rw [(thresholdWhittaker_eq_real h).1]
    exact realWhittaker_pos (sqrt_nonneg _) hu
theorem thresholdWhittaker_exp_bound :
    ∃ C > 0, ∀ (lo r : ℝ), r ≤ 1 → ∀ u ≥ 1,
      ‖thresholdWhittaker lo r u‖+‖thresholdWhittakerFirst lo r u‖ ≤ C*exp (-u) := by
  obtain ⟨C₁,hC₁,h₁⟩ := regularWhittaker_exp_bound
  obtain ⟨C₂,hC₂,h₂⟩ := realWhittaker_exp_bound (by norm_num : (0:ℝ) ≤ 1/2)
  refine ⟨max C₁ C₂,hC₁.trans_le (le_max_left _ _),?_⟩
  intro lo r hr u hu
  rcases le_total r (4/5:ℝ) with h | h
  · rw [(thresholdWhittaker_eq_regular h).1,(thresholdWhittaker_eq_regular h).2]
    exact (h₁ _ u hu).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
  · rw [(thresholdWhittaker_eq_real h).1,(thresholdWhittaker_eq_real h).2]
    have hτ : resolventBesselOrder r ≤ 1/2 := by
      apply (sq_le_sq₀ (show 0 ≤ resolventBesselOrder r from sqrt_nonneg _) (by norm_num)).mp
      have he := real_order_sq_on_exceptional h
      have hi : (1:ℝ) ≤ r⁻¹ := (one_le_inv₀ ((by norm_num : (0:ℝ) < 4/5).trans_le h)).2 hr
      linarith only [hi,he]
    exact (h₂ _ ⟨sqrt_nonneg _,hτ⟩ u hu).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)
end
end H1Spectrum
end
/- H1S1ThresholdMultiplier -/
section
open Function MeasureTheory Real Set
open H1.ShortC2
namespace H1Spectrum
noncomputable section
private def thresholdRadialMoment (lo a b : ℝ) (φ : RealRadialTest a) (r : ℝ) : ℝ :=
  ∫ u in a..b, thresholdWhittaker lo r u*φ.toFun u/u^2
theorem continuous_thresholdRadialMoment {lo a b : ℝ} (hlo : 0 < lo) (ha : 0 < a)
    (hab : a ≤ b) (φ : RealRadialTest a) : Continuous (thresholdRadialMoment lo a b φ) := by
  let ρ (u : ℝ) := max (a/2) u
  let S (p : ℝ × ℝ) := (p.1,ρ p.2)
  have hρ : Continuous ρ := continuous_const.max continuous_id
  have hS : Continuous S := continuous_fst.prodMk (hρ.comp continuous_snd)
  have hρp (u : ℝ) : 0 < ρ u := (half_pos ha).trans_le (le_max_left _ _)
  let K (p : ℝ × ℝ) := thresholdWhittaker lo p.1 (ρ p.2)
  have hK : Continuous K := continuous_iff_continuousAt.2 fun p =>
    (continuousAt_thresholdWhittaker hlo (p := S p) (hρp p.2)).comp (f := S) hS.continuousAt
  let f (p : ℝ × ℝ) := K p*φ.toFun p.2/(ρ p.2)^2
  have hf : Continuous f := (hK.mul (φ.smooth.continuous.comp continuous_snd)).div
    ((hρ.comp continuous_snd).pow 2) (fun p => pow_ne_zero _ (hρp p.2).ne')
  have he : thresholdRadialMoment lo a b φ = fun r => ∫ u in a..b,f (r,u) := by
    funext r
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab]
    intro u hu
    have hur : ρ u = u := max_eq_right ((by linarith only [ha] : a/2 ≤ a).trans hu.1)
    simp only [f,K,hur]
  rw [he]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hf a b
private def zeroRadialTest (a : ℝ) : RealRadialTest a :=
  ⟨fun _ => 0,contDiff_const,fun _ _ => rfl,⟨0,fun _ _ => rfl⟩⟩
theorem zeroRadialTest_vector {a : ℝ} (ha : 0 < a) {q : ℕ} (hq : 0 < q) {n : ℤ} (hn : n ≠ 0) :
    (zeroRadialTest a).vector ha hq hn = 0 := by
  have h := RealRadialTest.vector_smul (0:ℝ) (zeroRadialTest a) ha hq hn
  have he : (zeroRadialTest a).smul 0 = zeroRadialTest a :=
    RealRadialTest.ext (funext fun u => by rw [RealRadialTest.smul_apply, zero_mul] <;> rfl)
  rwa [he,zero_smul] at h
set_option maxHeartbeats 730000 in
theorem finite_threshold_reference_multiplier {q : ℕ} (hq : 0 < q)
    {lo hi a b : ℝ} (hlo : 0 < lo) (hband : lo < hi) (hhi : hi ≤ 1)
    (ha : 0 < a) (hab : a < b) (hb : 1 ≤ b) (hHigh : lo⁻¹-5/4 ≤ 2*π*b)
    (φ ψ : RealRadialTest a) (hs : ∀ u ∉ Ioo a b, φ.toFun u = 0 ∧ ψ.toFun u = 0)
    (hψ : ∀ r ∈ Icc lo hi, 0 < thresholdRadialMoment lo a b ψ r)
    {s : Finset ℤ} (hn : ∀ n ∈ s, n ≠ 0) (c : ℤ → ℂ)
    (g : C(spectrum ℝ (poincareResolvent q),ℝ))
    (hg : ∀ r : spectrum ℝ (poincareResolvent q), (r:ℝ) ∉ Icc lo hi → g r = 0) :
    ∃ m : C(ℝ,ℝ),
      (∀ r ∈ Icc lo hi, m r = thresholdRadialMoment lo a b φ r/thresholdRadialMoment lo a b ψ r) ∧
      poincareSpectralMultiplier q g (finiteRadialVector ha hq s hn c φ) =
        poincareSpectralMultiplier q (g*m.restrict (spectrum ℝ (poincareResolvent q)))
          (finiteRadialVector ha hq s hn c ψ) := by
  let k := thresholdWhittaker lo
  let k₁ := thresholdWhittakerFirst lo
  let M := thresholdRadialMoment lo a b φ
  let N := thresholdRadialMoment lo a b ψ
  have hC := continuous_thresholdRadialMoment hlo ha hab.le φ
  have hNC := continuous_thresholdRadialMoment hlo ha hab.le ψ
  obtain ⟨r₀,hr₀,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hband.le) hNC.continuousOn
  let D (r : ℝ) := max (N r₀) (N r)
  have hD (r : ℝ) : 0 < D r := (hψ r₀ hr₀).trans_le (le_max_left _ _)
  let m : C(ℝ,ℝ) := ⟨M/D,hC.div (continuous_const.max hNC) (fun r => (hD r).ne')⟩
  have hm (r : ℝ) (hr : r ∈ Icc lo hi) : m r = M r/N r := by
    change M r/(max (N r₀) (N r)) = _
    rw [max_eq_right (hmin hr)]
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  let H (r : ℝ) := (r,b)
  have hH : Continuous H := continuous_id.prodMk continuous_const
  have hK : Continuous (fun r => k r b) := continuous_iff_continuousAt.2 fun r =>
    (continuousAt_thresholdWhittaker hlo (p := H r) hb₀).comp (f := H) hH.continuousAt
  obtain ⟨E,hE,hTail⟩ := thresholdWhittaker_exp_bound
  have hMoment (r : ℝ) (hr : r ∈ Icc lo hi) :
      (∫ u in a..b,k r u*(φ.toFun u-m r*ψ.toFun u-(0:C(ℝ,ℝ)) r*(zeroRadialTest a).toFun u)/u^2) = 0 := by
    let F (u : ℝ) := k r u*φ.toFun u/u^2
    let G (u : ℝ) := k r u*ψ.toFun u/u^2
    have hkC : ContinuousOn (k r) (Icc a b) := fun u hu =>
      ((thresholdWhittaker_derivatives hlo hr.1 (ha.trans_le hu.1)).1.continuousAt).continuousWithinAt
    have hP (χ : RealRadialTest a) :
        IntervalIntegrable (fun u => k r u*χ.toFun u/u^2) volume a b :=
      ((hkC.mul χ.smooth.continuous.continuousOn).div (continuous_id.pow 2).continuousOn
        (fun u hu => pow_ne_zero 2 (ha.trans_le hu.1).ne')).intervalIntegrable_of_Icc hab.le
    have hE (u : ℝ) :
        k r u*(φ.toFun u-m r*ψ.toFun u-(0:C(ℝ,ℝ)) r*(zeroRadialTest a).toFun u)/u^2 =
          F u-m r*G u := by simp only [F,G,ContinuousMap.zero_apply,zero_mul,sub_zero,div_eq_mul_inv]; ring
    have hG : IntervalIntegrable (fun u => m r*G u) volume a b := (hP ψ).const_mul _
    simp_rw [hE]
    rw [intervalIntegral.integral_sub (hP φ) hG,intervalIntegral.integral_const_mul]
    change M r-m r*N r = 0
    rw [hm r hr,div_mul_cancel₀ _ (hψ r hr).ne',sub_self]
  refine ⟨m,hm,?_⟩
  simp only [finiteRadialVector,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (c i.val • ·)
  have hStep := poincare_cutoff_eq_of_radial_moments hq (hn i.val i.property) hlo hband ha hab k k₁ hK.continuousOn
    (fun r hr => thresholdWhittaker_pos hlo hr.1 hb₀ hHigh)
    (fun _ hr _ hu => thresholdWhittaker_derivatives hlo hr.1 (ha.trans_le hu))
    ⟨E,hE,fun r hr u hu => hTail lo r (hr.2.trans hhi) u (hb.trans hu)⟩
    φ ψ (zeroRadialTest a) m 0 (fun u hu => ⟨(hs u hu).1,(hs u hu).2,rfl⟩) hMoment g hg
  simpa only [zeroRadialTest_vector ha hq (hn i.val i.property),map_zero,add_zero] using hStep
end
end H1Spectrum
end
/- H1S1RegularBand -/
section
open Set
open H1.ShortC2
namespace H1Spectrum
noncomputable section
private theorem abs_reference_coefficient_le {M m₀ m₁ R : ℝ} (hR : 0 ≤ R)
    (hRef : 0 < m₀^2+m₁^2) (hM : |M| ≤ R*Real.sqrt (m₀^2+m₁^2)) :
    |M*m₀/(m₀^2+m₁^2)| ≤ R := by
  have hm : |m₀| ≤ Real.sqrt (m₀^2+m₁^2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  rw [abs_div,abs_mul,abs_of_pos hRef]
  apply (div_le_iff₀ hRef).2
  calc
    _ ≤ (R*Real.sqrt (m₀^2+m₁^2))*Real.sqrt (m₀^2+m₁^2) :=
      mul_le_mul hM hm (abs_nonneg _) (mul_nonneg hR (Real.sqrt_nonneg _))
    _ = _ := by rw [mul_assoc,← pow_two,Real.sq_sqrt hRef.le]
private theorem norm_multiplier_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (cutoff : C(spectrum ℝ T,ℝ))
    (v : H) {R : ℝ} (hR : 0 ≤ R) (h : ∀ r, |cutoff r| ≤ R) :
    ‖(cfcHom (p := IsSelfAdjoint) hT cutoff) v‖ ≤ R*‖v‖ := by
  let e : C(spectrum ℝ T,ℝ) := 1
  have hp (r : spectrum ℝ T) : |cutoff r| ≤ R*|e r| := by
    change |cutoff r| ≤ R*|((1 : ℝ))|
    rw [abs_one,mul_one]
    exact h r
  have hle := norm_cutoff_le_of_pointwise T hT cutoff e v hR hp
  have he : cfcHom (p := IsSelfAdjoint) hT e = 1 := map_one (cfcHom (p := IsSelfAdjoint) hT)
  rw [he] at hle
  exact hle
private theorem finite_regular_norm_sq_le_of_moments {q : ℕ} (hq : 0 < q)
    {lo hi a b : ℝ} (hlo : 0 < lo) (hband : lo < hi) (hhi : hi ≤ 4/5)
    (ha : 0 < a) (hab : a < b) (hb : 1 ≤ b) (hHigh : lo⁻¹-5/4 ≤ 2*Real.pi*b)
    (φ φ₀ φ₁ : RealRadialTest a)
    (hs : ∀ u ∉ Ioo a b, φ.toFun u = 0 ∧ φ₀.toFun u = 0 ∧ φ₁.toFun u = 0)
    {s : Finset ℤ} (hn : ∀ n ∈ s, n ≠ 0) (c : ℤ → ℂ)
    (cutoff : C(spectrum ℝ (poincareResolvent q),ℝ))
    (hcut : ∀ r : spectrum ℝ (poincareResolvent q), (r:ℝ) ∉ Icc lo hi → cutoff r = 0)
    (hc : ∀ r, |cutoff r| ≤ 1) {R : ℝ} (hR : 0 ≤ R)
    (hRef : ∀ r ∈ Icc lo hi, 0 < (regularRadialMoment lo a b φ₀ r)^2+(regularRadialMoment lo a b φ₁ r)^2)
    (hm : ∀ r ∈ Icc lo hi, |regularRadialMoment lo a b φ r| ≤
      R*Real.sqrt ((regularRadialMoment lo a b φ₀ r)^2+(regularRadialMoment lo a b φ₁ r)^2)) :
    ‖poincareSpectralMultiplier q cutoff (finiteRadialVector ha hq s hn c φ)‖^2 ≤
      2*R^2*(‖finiteRadialVector ha hq s hn c φ₀‖^2+‖finiteRadialVector ha hq s hn c φ₁‖^2) := by
  let S := spectrum ℝ (poincareResolvent q)
  obtain ⟨m₀,m₁,hcoeff,hmoment⟩ := exists_regular_reference_coefficients hlo hband ha hab.le φ φ₀ φ₁ hRef
  let Q := poincareSpectralMultiplier q cutoff
  let Q₀ := poincareSpectralMultiplier q (cutoff*m₀.restrict S)
  let Q₁ := poincareSpectralMultiplier q (cutoff*m₁.restrict S)
  let v := finiteRadialVector ha hq s hn c φ
  let v₀ := finiteRadialVector ha hq s hn c φ₀
  let v₁ := finiteRadialVector ha hq s hn c φ₁
  have hv : Q v = Q₀ v₀+Q₁ v₁ := by
    simp only [v,v₀,v₁,finiteRadialVector,map_sum,map_smul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← smul_add]
    exact congrArg (c i.val • ·) (poincare_regular_cutoff_eq_of_moments hq (hn i.val i.property)
      hlo hband hhi ha hab hb hHigh φ φ₀ φ₁ m₀ m₁ hs hmoment cutoff hcut)
  have h₀ (r : S) : |(cutoff*m₀.restrict S) r| ≤ R := by
    by_cases hr : (r:ℝ) ∈ Icc lo hi
    · change |cutoff r*m₀ r| ≤ R
      rw [abs_mul,(hcoeff r hr).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hc r)).trans (abs_reference_coefficient_le hR (hRef r hr) (hm r hr))
    · simp only [ContinuousMap.mul_apply,hcut r hr,zero_mul,abs_zero,hR]
  have h₁ (r : S) : |(cutoff*m₁.restrict S) r| ≤ R := by
    by_cases hr : (r:ℝ) ∈ Icc lo hi
    · change |cutoff r*m₁ r| ≤ R
      rw [abs_mul,(hcoeff r hr).2,
        add_comm ((regularRadialMoment lo a b φ₀ r)^2)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hc r)).trans
        (abs_reference_coefficient_le hR (by simpa only [add_comm] using hRef r hr)
          (by simpa only [add_comm] using hm r hr))
    · simp only [ContinuousMap.mul_apply,hcut r hr,zero_mul,abs_zero,hR]
  have hQ : ‖Q v‖ ≤ R*(‖v₀‖+‖v₁‖) := calc
    _ ≤ ‖Q₀ v₀‖+‖Q₁ v₁‖ := hv ▸ norm_add_le _ _
    _ ≤ R*‖v₀‖+R*‖v₁‖ := add_le_add
      (norm_multiplier_le (poincareResolvent q) (poincareResolvent_properties q).2.1.isSelfAdjoint _ v₀ hR h₀)
      (norm_multiplier_le (poincareResolvent q) (poincareResolvent_properties q).2.1.isSelfAdjoint _ v₁ hR h₁)
    _ = _ := (mul_add _ _ _).symm
  have hsq : (‖v₀‖+‖v₁‖)^2 ≤ 2*(‖v₀‖^2+‖v₁‖^2) := by nlinarith only [sq_nonneg (‖v₀‖-‖v₁‖)]
  change ‖Q v‖^2 ≤ 2*R^2*(‖v₀‖^2+‖v₁‖^2)
  calc
    _ ≤ (R*(‖v₀‖+‖v₁‖))^2 := pow_le_pow_left₀ (norm_nonneg _) hQ 2
    _ = R^2*(‖v₀‖+‖v₁‖)^2 := mul_pow _ _ _
    _ ≤ R^2*(2*(‖v₀‖^2+‖v₁‖^2)) := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    _ = _ := by ring
end
end H1Spectrum
end
/- H1S1RegularLogSamples -/
section
open MeasureTheory Set Real
open H1Head.Spectrum
namespace H1Spectrum
noncomputable section
private theorem oscillatorQuadrature_le {s t P B : ℝ} (hs : 0 ≤ s) (ht : 0 < t)
    (hP : 0 ≤ P) (hB : 0 ≤ B) {f g V : ℝ → ℝ} (hV : Continuous V)
    (hf : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x, HasDerivAt g ((V x-t^2)*f x) x)
    (hVbd : ∀ x ∈ Icc 0 s, |V x| ≤ P) (hfbd : ∀ x ∈ Icc 0 s, |f x| ≤ B) :
    |f s-(f 0*cos (t*s)+(g 0/t)*sin (t*s))| ≤ (P*B/t)*s := by
  let θ (x : ℝ) := t*(s-x)
  let G (x : ℝ) := f x*cos (θ x)+(g x/t)*sin (θ x)
  let D (x : ℝ) := V x*f x*sin (θ x)/t
  have hθ (x : ℝ) : HasDerivAt θ (-t) x := by
    simpa only [θ,Pi.sub_apply,id_eq,zero_sub,mul_neg,mul_one] using
      ((hasDerivAt_const x s).sub (hasDerivAt_id x)).const_mul t
  have hd (x : ℝ) : HasDerivAt G (D x) x := by
    have he := ((hf x).mul (hθ x).cos).add (((hg x).div_const t).mul (hθ x).sin)
    change HasDerivAt G _ x at he
    refine he.congr_deriv ?_
    dsimp only [D]
    field_simp [ht.ne']
    <;> ring
  have hD : Continuous D := by
    have hfC : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
    unfold D θ
    fun_prop
  have hI : (∫ x in (0:ℝ)..s, D x) = G s-G 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hD.intervalIntegrable _ _)
  have hpoint (x : ℝ) (hx : x ∈ uIoc (0:ℝ) s) : ‖D x‖ ≤ P*B/t := by
    rw [uIoc_of_le hs] at hx
    have hx' : x ∈ Icc (0:ℝ) s := ⟨hx.1.le,hx.2⟩
    unfold D
    rw [Real.norm_eq_abs,abs_div,abs_of_pos ht,abs_mul,abs_mul]
    apply div_le_div_of_nonneg_right _ ht.le
    exact (mul_le_mul (mul_le_mul (hVbd x hx') (hfbd x hx') (abs_nonneg _) hP)
      (abs_sin_le_one _) (abs_nonneg _) (mul_nonneg hP hB)).trans_eq (mul_one _)
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
  rw [hI,Real.norm_eq_abs,sub_zero,abs_of_nonneg hs] at hle
  simpa only [G,θ,sub_self,mul_zero,cos_zero,sin_zero,mul_one,add_zero,sub_zero] using hle
private theorem ordinaryK_log_sample {t b s : ℝ} (ht : 0 < t) (hs : s ∈ Icc (0:ℝ) b) :
    let f := ordinaryKLog t (2*π)
    let g := ordinaryKLogDerivative t (2*π)
    let P := (2*π)^2*exp (2*b)
    let A := sqrt (regularLogEnergy t f g 0)
    |f s-(f 0*cos (t*s)+(g 0/t)*sin (t*s))| ≤ (P*(exp (P/(2*t))*A)/t)*s := by
  let f (u : ℝ) := H1AWu.ordinaryK (t/2) (2*π*exp u)
  let g (u : ℝ) := (2*π*exp u)*hyperbolicBesselMoment (fun v => cos (t*v)) 1 (2*π*exp u)
  let V (u : ℝ) := (2*π)^2*exp (2*u)
  let P := V b
  let A := sqrt (regularLogEnergy t f g 0)
  have hp : 0 < P := by dsimp [P,V]; positivity
  have hV : Continuous V := by unfold V; fun_prop
  have hfb (u : ℝ) (hu : u ∈ Icc (0:ℝ) s) : |f u| ≤ exp (P/(2*t))*A := by
    have hU : |f u| ≤ sqrt (regularLogEnergy t f g u) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    have h := ordinaryK_log_energy_le ht (hu.2.trans hs.2) (hs.1.trans hs.2)
    change regularLogEnergy t f g u ≤ exp ((2*π)^2/(2*t)*exp (2*b))*regularLogEnergy t f g 0 at h
    have he : (2*π)^2/(2*t)*exp (2*b) = P/(2*t) := by dsimp [P,V]; ring
    rw [he] at h
    refine hU.trans ((sqrt_le_sqrt h).trans ?_)
    rw [sqrt_mul (exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (sqrt_le_self_iff.mpr (Or.inr (one_le_exp (by positivity)))) (sqrt_nonneg _)
  have hEq (u : ℝ) : HasDerivAt f (g u) u ∧ HasDerivAt g ((V u-t^2)*f u) u := by
    exact ordinaryKLog_ode t (a := 2*π) (by positivity) u
  exact oscillatorQuadrature_le hs.1 ht hp.le (by positivity) hV
    (fun u => (hEq u).1) (fun u => (hEq u).2) (fun u hu => by
      rw [abs_of_nonneg (by dsimp [V]; positivity : 0 ≤ V u)]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [hu.2.trans hs.2])) (sq_nonneg _)) hfb
end
end H1Spectrum
end
/- H1S1RegularReference -/
section
open MeasureTheory Set Real
open H1Head.Spectrum
namespace H1Spectrum
noncomputable section
private theorem oscillatory_linear_lipschitz {A x y θ φ : ℝ} (hA : 0 ≤ A)
    (hx : |x| ≤ A) (hy : |y| ≤ A) :
    |(x*cos θ+y*sin θ)-(x*cos φ+y*sin φ)| ≤ 2*A*|θ-φ| := by
  rw [show (x*cos θ+y*sin θ)-(x*cos φ+y*sin φ) = x*(cos θ-cos φ)+y*(sin θ-sin φ) by ring]
  calc
    _ ≤ |x*(cos θ-cos φ)|+|y*(sin θ-sin φ)| := abs_add_le _ _
    _ ≤ A*|θ-φ|+A*|θ-φ| := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul hx (abs_cos_sub_cos_le _ _) (abs_nonneg _) hA)
        (mul_le_mul hy (abs_sin_sub_sin_le _ _) (abs_nonneg _) hA)
    _ = _ := by ring
private theorem ordinaryK_log_reference_windows {T t : ℝ}
    (hT : 64*(1+((2*π)^2*exp 2)*exp 1) ≤ T) (ht : t ∈ Icc T (T+1)) :
    let f := ordinaryKLog t (2*π)
    let g := ordinaryKLogDerivative t (2*π)
    let A := sqrt (regularLogEnergy t f g 0)
    let δ := 1/(64*T)
    let u₁ := π/(2*T)
    (∀ u ∈ Icc 0 δ, |f u-f 0| ≤ A/4) ∧
      (∀ u ∈ Icc u₁ (u₁+δ), |f u-g 0/t| ≤ A/4) := by
  let P := (2*π)^2*exp 2
  let f := ordinaryKLog t (2*π)
  let g := ordinaryKLogDerivative t (2*π)
  let A := sqrt (regularLogEnergy t f g 0)
  let δ := 1/(64*T)
  let u₁ := π/(2*T)
  change 64*(1+P*exp 1) ≤ T at hT
  have hP : 0 < P := by dsimp [P]; positivity
  have hexp : 1 ≤ exp 1 := one_le_exp (by norm_num)
  have hT64 : 64 ≤ T := by nlinarith [mul_nonneg hP.le (exp_pos 1).le]
  have hTpos : 0 < T := (by norm_num : (0:ℝ) < 64).trans_le hT64
  have htpos : 0 < t := hTpos.trans_le ht.1
  have hPsmall : P*exp 1 ≤ t/64 := by linarith only [hT,ht.1]
  have hPdiv : P/(2*t) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*t)).2
    have hp : P ≤ P*exp 1 := le_mul_of_one_le_right hP.le hexp
    linarith only [hp,hPsmall,htpos]
  have hcoef : P*exp (P/(2*t))/t ≤ 1/64 := by
    apply (div_le_iff₀ htpos).2
    exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hPdiv) hP.le).trans (by linarith only [hPsmall])
  have hA : 0 ≤ A := sqrt_nonneg _
  have hAn : |f 0| ≤ A := by
    rw [← Real.sqrt_sq_eq_abs]
    exact sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hAg : |g 0/t| ≤ A := by
    rw [← Real.sqrt_sq_eq_abs]
    exact sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hu₁ : 0 ≤ u₁ := by dsimp [u₁]; positivity
  have hu₁small : u₁ ≤ 1/32 := by
    dsimp [u₁]
    rw [div_le_iff₀ (by positivity : 0 < 2*T)]
    linarith only [Real.pi_lt_four,hT64]
  have hδsmall : δ ≤ 1/32 := by
    dsimp [δ]
    rw [div_le_iff₀ (by positivity : 0 < 64*T)]
    linarith only [hT64]
  have htδ : t*δ ≤ 1/32 := by
    dsimp [δ]
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity : 0 < 64*T)]
    linarith only [ht.2,hT64]
  have hs₁ : T*u₁ = π/2 := by dsimp [u₁]; field_simp
  have hAngle (u θ : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (hθ : |t*u-θ| ≤ 1/16) :
      |f u-(f 0*cos θ+(g 0/t)*sin θ)| ≤ A/4 := by
    have hD : |f u-(f 0*cos (t*u)+(g 0/t)*sin (t*u))| ≤ (P*(exp (P/(2*t))*A)/t)*u := by
      simpa only [P,f,g,A,mul_one] using
        ordinaryK_log_sample (b := 1) htpos hu
    have hD' : (P*(exp (P/(2*t))*A)/t)*u ≤ A/64 := by
      have h₀ : 0 ≤ P*exp (P/(2*t))/t := by positivity
      calc
        _ = ((P*exp (P/(2*t))/t)*u)*A := by ring
        _ ≤ (1/64:ℝ)*A := mul_le_mul_of_nonneg_right
          ((mul_le_of_le_one_right h₀ hu.2).trans hcoef) hA
        _ = _ := by ring
    let Y (θ : ℝ) := f 0*cos θ+(g 0/t)*sin θ
    have hY : |Y (t*u)-Y θ| ≤ (2*A)*(1/16) :=
      (oscillatory_linear_lipschitz hA hAn hAg).trans (mul_le_mul_of_nonneg_left hθ (by positivity))
    calc
      _ = |(f u-Y (t*u))+(Y (t*u)-Y θ)| := by congr 1; unfold Y; ring
      _ ≤ |f u-Y (t*u)|+|Y (t*u)-Y θ| := abs_add_le _ _
      _ ≤ A/64+(2*A)*(1/16) := add_le_add (hD.trans hD') hY
      _ ≤ _ := by linarith only [hA]
  constructor
  · intro u hu
    have h0 : |t*u-0| ≤ 1/16 := by
      rw [sub_zero,abs_of_nonneg (mul_nonneg htpos.le hu.1)]
      exact (mul_le_mul_of_nonneg_left hu.2 htpos.le).trans (htδ.trans (by norm_num))
    simpa only [cos_zero,sin_zero,mul_one,mul_zero,add_zero] using
      hAngle u 0 ⟨hu.1,hu.2.trans (hδsmall.trans (by norm_num))⟩ h0
  · intro u hu
    have hlow : π/2 ≤ t*u := hs₁ ▸ mul_le_mul ht.1 hu.1 hu₁ htpos.le
    have hhigh : t*u-π/2 ≤ 1/16 := calc
      _ ≤ t*(u₁+δ)-π/2 := sub_le_sub_right (mul_le_mul_of_nonneg_left hu.2 htpos.le) _
      _ = u₁*(t-T)+t*δ := by rw [← hs₁]; ring
      _ ≤ 1/32+1/32 := add_le_add (by
        have he : t-T ≤ 1 := by linarith only [ht.2]
        exact (mul_le_of_le_one_right hu₁ he).trans hu₁small) htδ
      _ = _ := by norm_num
    have hu0 : u ∈ Icc (0:ℝ) 1 := ⟨hu₁.trans hu.1,by linarith only [hu.2,hu₁small,hδsmall]⟩
    rw [← abs_of_nonneg (sub_nonneg.mpr hlow)] at hhigh
    simpa only [cos_pi_div_two,sin_pi_div_two,mul_zero,mul_one,zero_add] using hAngle u (π/2) hu0 hhigh
private theorem window_average_error {a b B x : ℝ} (hab : a ≤ b) {f w : ℝ → ℝ}
    (hf : Continuous f) (hw : Continuous w) (hnonneg : ∀ u ∈ Icc a b, 0 ≤ w u)
    (hMass : (∫ u in a..b,w u) = 1) (herr : ∀ u ∈ Icc a b, |f u-x| ≤ B) :
    |(∫ u in a..b, w u*f u)-x| ≤ B := by
  have hW := hw.intervalIntegrable (μ := volume) a b
  have hF : IntervalIntegrable (fun u => w u*f u) volume a b :=
    (hw.mul hf).intervalIntegrable _ _
  have hI : (∫ u in a..b,w u*(f u-x)) = (∫ u in a..b,w u*f u)-x := by
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub hF (hW.mul_const x),
      intervalIntegral.integral_mul_const,hMass,one_mul]
  rw [← hI]
  calc
    _ ≤ ∫ u in a..b, |w u*(f u-x)| := by
      simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
        (f := fun u => w u*(f u-x)) hab
    _ ≤ ∫ u in a..b,w u*B := by
      apply intervalIntegral.integral_mono_on hab
        ((hw.mul (hf.sub continuous_const)).abs.intervalIntegrable _ _) (hW.mul_const B)
      intro u hu
      change |w u*(f u-x)| ≤ w u*B
      rw [abs_mul,abs_of_nonneg (hnonneg u hu)]
      exact mul_le_mul_of_nonneg_left (herr u hu) (hnonneg u hu)
    _ = _ := by rw [intervalIntegral.integral_mul_const,hMass,one_mul]
private theorem ordinaryK_log_reference_mass {T t : ℝ}
    (hT : 64*(1+((2*π)^2*exp 2)*exp 1) ≤ T) (ht : t ∈ Icc T (T+1))
    {w₀ w₁ : ℝ → ℝ} (hw₀ : Continuous w₀) (hw₁ : Continuous w₁)
    (h₀ : ∀ u ∈ Icc 0 (1/(64*T)), 0 ≤ w₀ u)
    (h₁ : ∀ u ∈ Icc (π/(2*T)) (π/(2*T)+1/(64*T)), 0 ≤ w₁ u)
    (hm₀ : (∫ u in (0:ℝ)..(1/(64*T)),w₀ u) = 1)
    (hm₁ : (∫ u in (π/(2*T))..(π/(2*T)+1/(64*T)),w₁ u) = 1) :
    let f := ordinaryKLog t (2*π)
    let g := ordinaryKLogDerivative t (2*π)
    let u₁ := π/(2*T)
    let δ := 1/(64*T)
    regularLogEnergy t f g 0/8 ≤ (∫ u in (0:ℝ)..δ,w₀ u*f u)^2 +
      (∫ u in u₁..(u₁+δ),w₁ u*f u)^2 := by
  let f := ordinaryKLog t (2*π)
  let g := ordinaryKLogDerivative t (2*π)
  let δ := 1/(64*T)
  let u₁ := π/(2*T)
  let A := sqrt (regularLogEnergy t f g 0)
  have hTpos : 0 < T := (by positivity : 0 < 64*(1+((2*π)^2*exp 2)*exp 1)).trans_le hT
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hf : Continuous f := continuous_iff_continuousAt.2 fun x =>
    (ordinaryKLog_ode t (a := 2*π) (by positivity) x).1.continuousAt
  obtain ⟨hWin₀,hWin₁⟩ := ordinaryK_log_reference_windows hT ht
  have hE : A^2 = regularLogEnergy t f g 0 := sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  change regularLogEnergy t f g 0/8 ≤
    (∫ u in (0:ℝ)..δ,w₀ u*f u)^2+(∫ u in u₁..(u₁+δ),w₁ u*f u)^2
  rw [← hE]
  exact two_reference_moments_lower (sqrt_nonneg _) hE (window_average_error hδ hf hw₀ h₀ hm₀ hWin₀)
    (window_average_error (le_add_of_nonneg_right hδ) hf hw₁ h₁ hm₁ hWin₁)
end
end H1Spectrum
end
/- H1S1RegularReferenceTests -/
section
open Function MeasureTheory Real Set
open H1.ShortC2 H1Head.Spectrum
open scoped ENNReal
namespace H1Spectrum
noncomputable section
private def regularReferenceThreshold : ℝ := 64*(1+((2*π)^2*exp 2)*exp 1)
private theorem regularReferenceThreshold_ge : 64 ≤ regularReferenceThreshold := by
  unfold regularReferenceThreshold
  linarith only [show 0 ≤ (2*π)^2*exp 2*exp 1 by positivity]
private theorem window_radial_moment {a b L δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hL : a ≤ exp L) (hU : exp (L+δ) ≤ b) (t : ℝ) :
    let w := normalizedLogWindow L δ
    let φ := logRadialTest hL w ((normalizedLogWindow_smooth L δ).of_le (by simp))
      ((normalizedLogWindow_support hδ).trans Ioo_subset_Icc_self)
    (∫ u in a..b, regularWhittaker t u*φ.toFun u/u^2) =
      ∫ x in L..(L+δ), w x*ordinaryKLog t (2*π) x := by
  let w := normalizedLogWindow L δ
  let φ := logRadialTest hL w ((normalizedLogWindow_smooth L δ).of_le (by simp))
    ((normalizedLogWindow_support hδ).trans Ioo_subset_Icc_self)
  have hb : 0 < b := (exp_pos (L+δ)).trans_le hU
  have hab : a ≤ b := hL.trans ((exp_le_exp.mpr (le_add_of_nonneg_right hδ.le)).trans hU)
  change (∫ u in a..b, regularWhittaker t u*φ.toFun u/u^2) = _
  rw [regular_moment_eq_log_integral ha hb t φ w (fun _ _ => rfl) hab]
  let f (x : ℝ) := ordinaryKLog t (2*π) x*w x
  have hS : support f ⊆ Ioo L (L+δ) := fun x hx => normalizedLogWindow_support hδ
    (mem_support.mpr fun h => hx (by simp only [f,w,h,mul_zero]))
  have hW : support f ⊆ Ioc (log a) (log b) := by
    intro x hx
    exact ⟨((log_le_iff_le_exp ha).2 hL).trans_lt (hS hx).1,
      (hS hx).2.le.trans ((le_log_iff_exp_le hb).2 hU)⟩
  change (∫ x in log a..log b,f x) = _
  rw [intervalIntegral.integral_eq_integral_of_support_subset hW,
    ← intervalIntegral.integral_eq_integral_of_support_subset (hS.trans Ioo_subset_Ioc_self)]
  exact intervalIntegral.integral_congr fun _ _ => mul_comm _ _
private theorem exists_regular_reference_tests :
    ∃ K > 0, ∀ {a T : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hT : regularReferenceThreshold ≤ T),
      ∃ φ₀ φ₁ : RealRadialTest a,
        (support φ₀.toFun ⊆ Icc 1 (exp 1)) ∧ (support φ₁.toFun ⊆ Icc 1 (exp 1)) ∧
        (∫⁻ u in Ioi 0, hyperbolicDensityY u*poincareDensity (φ₀.toFun u:ℂ)) ≤ ENNReal.ofReal (K*T) ∧
        (∫⁻ u in Ioi 0, hyperbolicDensityY u*poincareDensity (φ₁.toFun u:ℂ)) ≤ ENNReal.ofReal (K*T) ∧
        ∀ {t b : ℝ} (ht : t ∈ Icc T (T+1)) (hb : exp 1 ≤ b),
          (regularLogAmplitude t)^2/8 ≤
            (∫ u in a..b, regularWhittaker t u*φ₀.toFun u/u^2)^2+
            (∫ u in a..b, regularWhittaker t u*φ₁.toFun u/u^2)^2 := by
  obtain ⟨K,hK,hKM⟩ := normalizedLogWindow_sq_mass_le
  refine ⟨64*K,by positivity,?_⟩
  intro a T ha ha₁ hT
  have hT64 := regularReferenceThreshold_ge.trans hT
  have hTp : 0 < T := (by norm_num : (0:ℝ) < 64).trans_le hT64
  let δ := 1/(64*T)
  let L := π/(2*T)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hδb : δ ≤ 1/2 := by
    dsimp only [δ]
    rw [div_le_iff₀ (by positivity : 0 < 64*T)]
    linarith only [hT64]
  have hLb : L ≤ 1/2 := by
    dsimp only [L]
    rw [div_le_iff₀ (by positivity : 0 < 2*T)]
    linarith only [hT64,Real.pi_lt_four]
  have hRef (A : ℝ) (hA : 0 ≤ A) (hAδ : A+δ ≤ 1) :
      let h₀ : a ≤ exp A := ha₁.trans (one_le_exp hA)
      let w := normalizedLogWindow A δ
      let ψ := logRadialTest h₀ w ((normalizedLogWindow_smooth A δ).of_le (by simp))
        ((normalizedLogWindow_support hδ).trans Ioo_subset_Icc_self)
      (support ψ.toFun ⊆ Icc 1 (exp 1)) ∧
      (∫⁻ u in Ioi 0, hyperbolicDensityY u*poincareDensity (ψ.toFun u:ℂ)) ≤ ENNReal.ofReal ((64*K)*T) ∧
      ∀ t b : ℝ, exp 1 ≤ b → (∫ u in a..b, regularWhittaker t u*ψ.toFun u/u^2) =
        ∫ x in A..(A+δ), w x*ordinaryKLog t (2*π) x := by
    let h₀ : a ≤ exp A := ha₁.trans (one_le_exp hA)
    let w := normalizedLogWindow A δ
    let hw : ContDiff ℝ 1 w := (normalizedLogWindow_smooth A δ).of_le (by simp)
    let hs := (normalizedLogWindow_support (L := A) hδ).trans Ioo_subset_Icc_self
    let ψ := logRadialTest h₀ w hw hs
    change (support ψ.toFun ⊆ Icc 1 (exp 1)) ∧ _ ∧ _
    refine ⟨(logRadialTest_support h₀ hw hs).trans (Icc_subset_Icc (one_le_exp hA) (exp_le_exp.mpr hAδ)),?_,?_⟩
    · rw [logRadialTest_lintegral h₀ (le_add_of_nonneg_right hδ.le) hw (normalizedLogWindow_support hδ)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ K/δ := hKM hδ
        _ = (64*K)*T := by dsimp only [δ]; field_simp
    · intro t b hb
      exact window_radial_moment ha hδ h₀ ((exp_le_exp.mpr hAδ).trans hb) t
  have hR₀ := hRef 0 le_rfl (by linarith only [hδb])
  have hR₁ := hRef L hL (by linarith only [hLb,hδb])
  dsimp only at hR₀ hR₁
  refine ⟨_,_,hR₀.1,hR₁.1,hR₀.2.1,hR₁.2.1,?_⟩
  intro t b ht hb
  rw [hR₀.2.2 t b hb,hR₁.2.2 t b hb,zero_add]
  have h := ordinaryK_log_reference_mass hT ht
    (normalizedLogWindow_smooth 0 δ).continuous (normalizedLogWindow_smooth L δ).continuous
    (fun x _ => normalizedLogWindow_nonneg hδ x) (fun x _ => normalizedLogWindow_nonneg hδ x)
    (by simpa only [zero_add] using normalizedLogWindow_mass (L := 0) hδ)
    (normalizedLogWindow_mass (L := L) hδ)
  have he : (regularLogAmplitude t)^2 =
      regularLogEnergy t (ordinaryKLog t (2*π)) (ordinaryKLogDerivative t (2*π)) 0 :=
    sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [he]
  exact h
end
end H1Spectrum
end
/- H1S1RegularUnitBand -/
section
open Function MeasureTheory Real Set
open H1.ShortC2 H1Head.Spectrum
open scoped ContDiff ENNReal
namespace H1Spectrum
noncomputable section
private def principalResolventCoordinate (t : ℝ) : ℝ := (5/4+t^2)⁻¹
private theorem principalResolventCoordinate_pos (t : ℝ) : 0 < principalResolventCoordinate t :=
  inv_pos.mpr (by positivity)
private theorem principalResolventCoordinate_le (t : ℝ) : principalResolventCoordinate t ≤ 4/5 := by
  change (5/4+t^2)⁻¹ ≤ _
  rw [← one_div,div_le_iff₀ (by positivity : 0 < (5/4:ℝ)+t^2)]
  nlinarith only [sq_nonneg t]
private theorem principalResolventCoordinate_unit_lt {T : ℝ} (hT : 0 ≤ T) :
    principalResolventCoordinate (T+1) < principalResolventCoordinate T := by
  exact (inv_lt_inv₀ (by positivity) (by positivity)).2 (by nlinarith only [hT])
private theorem regularBesselOrder_mem_principal_unit_band {T r : ℝ} (hT : 0 ≤ T)
    (hr : r ∈ Icc (principalResolventCoordinate (T+1)) (principalResolventCoordinate T)) :
    regularBesselOrder (principalResolventCoordinate (T+1)) r ∈ Icc T (T+1) := by
  have hp := (principalResolventCoordinate_pos (T+1)).trans_le hr.1
  have h₀ := (inv_le_inv₀ (principalResolventCoordinate_pos T) hp).2 hr.2
  have h₁ := (inv_le_inv₀ hp (principalResolventCoordinate_pos (T+1))).2 hr.1
  simp only [principalResolventCoordinate,inv_inv] at h₀ h₁
  rw [regularBesselOrder,max_eq_right hr.1]
  constructor
  · rw [← sqrt_sq hT]
    exact sqrt_le_sqrt (by linarith only [h₀])
  · have hTp : 0 ≤ T+1 := by positivity
    rw [← sqrt_sq hTp]
    exact sqrt_le_sqrt (by linarith only [h₁])
private theorem shifted_profile_moment {a b A A₀ B₀ B L : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hA : A < A₀) (hB : B₀ < B) (haL : a ≤ exp (A-L)) (hbL : exp (B-L) ≤ b)
    (w : ℝ → ℝ) (hs : ∀ x ∉ Icc A₀ B₀, w x = 0) (φ : RealRadialTest a)
    (hφ : ∀ u, φ.toFun u = sqrt u*w (log u+L)) (t : ℝ) :
    (∫ u in a..b, regularWhittaker t u*φ.toFun u/u^2) =
      ∫ x in A..B, ordinaryKLog t (2*π) (x-L)*w x := by
  let F (x : ℝ) := ordinaryKLog t (2*π) (x-L)*w x
  have hb : 0 < b := ha.trans_le hab
  rw [regular_moment_eq_log_integral ha hb t φ (fun x => w (x+L)) (fun u _ => hφ u) hab]
  have hE (x : ℝ) : ordinaryKLog t (2*π) x*w (x+L) = F (x+L) := by
    simp only [F,add_sub_cancel_right]
  simp_rw [hE]
  rw [intervalIntegral.integral_comp_add_right]
  have hS (x : ℝ) (hx : x ∈ support F) : x ∈ Icc A₀ B₀ := by
    by_contra hn
    exact hx (by simp only [F,hs x hn,mul_zero])
  have hSupp : support F ⊆ Ioc A B :=
    fun x hx => ⟨hA.trans_le (hS x hx).1,(hS x hx).2.trans hB.le⟩
  have hSupp' : support F ⊆ Ioc (log a+L) (log b+L) := by
    have ha' : log a+L ≤ A := by linarith only [(log_le_iff_le_exp ha).2 haL]
    have hb' : B ≤ log b+L := by linarith only [(le_log_iff_exp_le hb).2 hbL]
    exact hSupp.trans (Ioc_subset_Ioc ha' hb')
  rw [intervalIntegral.integral_eq_integral_of_support_subset hSupp',
    intervalIntegral.integral_eq_integral_of_support_subset hSupp]
private theorem reference_vector_norm_bound :
    ∃ G > 0, ∀ {a : ℝ} {q : ℕ} (ha : 0 < a) (hq : 0 < q) {N : ℝ} (hN : 0 < N)
      {s : Finset ℤ} (hsizes : ∀ n ∈ s, N ≤ (n.natAbs:ℝ) ∧ (n.natAbs:ℝ) ≤ 2*N)
      (hn : ∀ n ∈ s, n ≠ 0) (c : ℤ → ℂ) (φ : RealRadialTest a)
      (hφ : support φ.toFun ⊆ Icc 1 (exp 1)) {M : ℝ} (hM : 0 ≤ M)
      (hMass : (∫⁻ u in Ioi 0, hyperbolicDensityY u*poincareDensity (φ.toFun u:ℂ)) ≤ ENNReal.ofReal M),
      ‖finiteRadialVector ha hq s hn c φ‖^2 ≤ G*M*(1+N/q)*(∑ n ∈ s, ‖c n‖^2) := by
  let W := sqrt (2*exp 1)
  let F := (⌈2*W⌉₊:ℝ)+1
  let H := max 1 (2*W)
  have hH : 0 < H := zero_lt_one.trans_le (le_max_left _ _)
  have hF : 0 < F := by dsimp only [F]; positivity
  refine ⟨F*H,mul_pos hF hH,?_⟩
  intro a q ha hq N hN s hsizes hn c φ hφ M hM hmass
  have hgeo := finiteRadialVector_norm_sq_le ha hq hN (Y := 1) (by norm_num) zero_lt_one
    (exp_pos 1) hsizes hn c φ
    (fun u hu => by
      rw [div_one,div_one]
      exact ⟨(hφ (mem_support.mpr hu)).1,(hφ (mem_support.mpr hu)).2⟩) hM hmass
  have hle : 1+2*W*(N/q) ≤ H*(1+N/q) := by
    rw [mul_add,mul_one]
    exact add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have h := hgeo.trans (show _ ≤ F*(H*(1+N/q))*((∑ n ∈ s, ‖c n‖^2)*M) by
    simp only [W,F,div_one,mul_one]
    gcongr)
  exact h.trans_eq (by ring)
set_option maxHeartbeats 900000 in
private theorem finite_regular_unit_band_norm_sq_of_moment_decay {A A₀ B₀ B : ℝ}
    (hA : A < A₀) (hB : B₀ < B) (k : ℕ) :
    ∃ C ≥ 0, ∀ (w : ℝ → ℝ) (hs : ∀ x ∉ Icc A₀ B₀, w x = 0) {D : ℝ} (hD : 0 ≤ D)
      (hdec : ∀ {t L : ℝ}, 1 ≤ t → 0 ≤ L →
        |∫ x in A..B, ordinaryKLog t (2*π) (x-L)*w x| ≤ D*regularLogAmplitude t/(t^2)^k)
      {q : ℕ} (hq : 0 < q) {N : ℝ} (hN : 0 < N)
      {s : Finset ℤ} (hsizes : ∀ n ∈ s, N ≤ (n.natAbs:ℝ) ∧ (n.natAbs:ℝ) ≤ 2*N)
      (hn : ∀ n ∈ s, n ≠ 0) (c : ℤ → ℂ)
      {a T L : ℝ} (ha : 0 < a) (ha₁ : a < 1) (haL : a ≤ exp (A-L))
      (hT : regularReferenceThreshold ≤ T) (hL : 0 ≤ L)
      (φ : RealRadialTest a) (hφ : ∀ u, φ.toFun u = sqrt u*w (log u+L))
      (cutoff : C(spectrum ℝ (poincareResolvent q),ℝ))
      (hcut : ∀ r : spectrum ℝ (poincareResolvent q),
        (r:ℝ) ∉ Icc (principalResolventCoordinate (T+1)) (principalResolventCoordinate T) → cutoff r = 0)
      (hc : ∀ r, |cutoff r| ≤ 1),
      ‖poincareSpectralMultiplier q cutoff (finiteRadialVector ha hq s hn c φ)‖^2 ≤
        (C*D^2)*(T/(T^2)^(2*k))*(1+N/q)*(∑ n ∈ s, ‖c n‖^2) := by
  obtain ⟨K,hK,hrefs⟩ := exists_regular_reference_tests
  obtain ⟨G,hG,hgeo⟩ := reference_vector_norm_bound
  refine ⟨32*G*K, by positivity, ?_⟩
  intro w hs D hD hdec q hq N hN s hsizes hn c a T L ha ha₁ haL hT hL φ hφ cutoff hcut hc
  let P := sqrt 8*D
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  let lo := principalResolventCoordinate (T+1)
  let hi := principalResolventCoordinate T
  have hT₁ : 1 ≤ T := (by norm_num : (1:ℝ) ≤ 64).trans (regularReferenceThreshold_ge.trans hT)
  have hTp := zero_lt_one.trans_le hT₁
  have hlo := principalResolventCoordinate_pos (T+1)
  have hband := principalResolventCoordinate_unit_lt hTp.le
  have hhi := principalResolventCoordinate_le T
  let U := max (exp 1) (exp (B-L))
  let H := (lo⁻¹-5/4)/(2*π)
  let b := max U H+1
  have hUb : U < b := by dsimp only [b]; linarith only [le_max_left U H]
  have hUb' : exp 1 < b := (le_max_left _ _).trans_lt hUb
  have hb : 1 ≤ b := (one_le_exp (by norm_num)).trans hUb'.le
  have hab' : a < b := ha₁.trans_le hb
  have hHigh : lo⁻¹-5/4 ≤ 2*π*b := by
    have he : H ≤ b := (le_max_right U H).trans (le_add_of_nonneg_right zero_le_one)
    exact (div_le_iff₀ (by positivity)).1 he |>.trans_eq (mul_comm _ _)
  obtain ⟨φ₀,φ₁,hφ₀,hφ₁,hMass₀,hMass₁,hMoment⟩ := hrefs ha ha₁.le hT
  have hs' (u : ℝ) (hu : u ∉ Ioo a b) : φ.toFun u = 0 ∧ φ₀.toFun u = 0 ∧ φ₁.toFun u = 0 := by
    have hLow (v : ℝ) (hv : v ∈ Icc A₀ B₀) : a < exp (v-L) :=
      haL.trans_lt (exp_lt_exp.mpr (sub_lt_sub_right (hA.trans_le hv.1) L))
    have hHigh' (v : ℝ) (hv : v ∈ Icc A₀ B₀) : exp (v-L) < b :=
      (exp_le_exp.mpr (sub_le_sub_right (hv.2.trans hB.le) L)).trans_lt
        ((le_max_right _ _).trans_lt hUb)
    refine ⟨?_,notMem_support.mp (fun hg => hu ⟨ha₁.trans_le (hφ₀ hg).1,(hφ₀ hg).2.trans_lt hUb'⟩),
      notMem_support.mp (fun hg => hu ⟨ha₁.trans_le (hφ₁ hg).1,(hφ₁ hg).2.trans_lt hUb'⟩)⟩
    by_cases hpos : 0 < u
    · rw [hφ]
      have hz : w (log u+L) = 0 := hs _ (fun hw => hu
        ⟨by simpa only [add_sub_cancel_right,exp_log hpos] using hLow _ hw,
          by simpa only [add_sub_cancel_right,exp_log hpos] using hHigh' _ hw⟩)
      rw [hz,mul_zero]
    · rw [hφ,sqrt_eq_zero_of_nonpos (le_of_not_gt hpos),zero_mul]
  let Δ (r : ℝ) := (regularRadialMoment lo a b φ₀ r)^2+(regularRadialMoment lo a b φ₁ r)^2
  have hΔ (r : ℝ) (hr : r ∈ Icc lo hi) :
      (regularLogAmplitude (regularBesselOrder lo r))^2/8 ≤ Δ r :=
    hMoment (regularBesselOrder_mem_principal_unit_band hTp.le hr) hUb'.le
  have hRef (r : ℝ) (hr : r ∈ Icc lo hi) : 0 < Δ r := by
    have ht := (regularBesselOrder_mem_principal_unit_band hTp.le hr).1
    exact (div_pos (sq_pos_of_pos (regularLogAmplitude_pos (hTp.trans_le ht))) (by norm_num)).trans_le (hΔ r hr)
  let R := P/(T^2)^k
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hm (r : ℝ) (hr : r ∈ Icc lo hi) : |regularRadialMoment lo a b φ r| ≤ R*sqrt (Δ r) := by
    let t := regularBesselOrder lo r
    have ht : T ≤ t := (regularBesselOrder_mem_principal_unit_band hTp.le hr).1
    have hA' : regularLogAmplitude t ≤ sqrt 8*sqrt (Δ r) := by
      apply (sq_le_sq₀ (regularLogAmplitude_nonneg t) (by positivity)).1
      rw [mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 8),sq_sqrt (hRef r hr).le]
      linarith only [hΔ r hr]
    rw [regularRadialMoment, shifted_profile_moment ha hab'.le hA hB haL
      ((le_max_right _ _).trans hUb.le) w hs φ hφ t]
    calc
      _ ≤ D*regularLogAmplitude t/(t^2)^k := hdec (hT₁.trans ht) hL
      _ ≤ D*regularLogAmplitude t/(T^2)^k := div_le_div_of_nonneg_left (mul_nonneg hD (regularLogAmplitude_nonneg t))
        (pow_pos (sq_pos_of_pos hTp) _) (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ hTp.le ht _) _)
      _ ≤ _ := by
        have he := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hA' hD) (by positivity : 0 ≤ (T^2)^k)
        exact he.trans_eq (by dsimp only [P,R]; ring)
  have hBand := finite_regular_norm_sq_le_of_moments hq hlo hband hhi ha hab' hb hHigh φ φ₀ φ₁
    hs' hn c cutoff hcut hc hR hRef hm
  have h₀ := hgeo ha hq hN hsizes hn c φ₀ hφ₀ (mul_nonneg hK.le hTp.le) hMass₀
  have h₁ := hgeo ha hq hN hsizes hn c φ₁ hφ₁ (mul_nonneg hK.le hTp.le) hMass₁
  refine hBand.trans ((mul_le_mul_of_nonneg_left (add_le_add h₀ h₁) (by positivity)).trans_eq ?_)
  dsimp only [R,P]
  rw [div_pow,← pow_mul (T^2) k 2,mul_comm k 2,mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 8)]
  ring
end
end H1Spectrum
end
/- H1S1ThresholdPartition -/
section
open Set Real
open scoped InnerProductSpace
namespace H1Spectrum
noncomputable section
private def thresholdRamp (a δ : ℝ) : C(ℝ,ℝ) :=
  ⟨fun x => max 0 (min 1 ((x-a)/δ)),
    continuous_const.max (continuous_const.min ((continuous_id.sub continuous_const).div_const δ))⟩
theorem thresholdRamp_nonneg (a δ x : ℝ) : 0 ≤ thresholdRamp a δ x := le_max_left _ _
theorem thresholdRamp_le_one (a δ x : ℝ) : thresholdRamp a δ x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)
theorem thresholdRamp_zero {a δ x : ℝ} (hδ : 0 < δ) (hx : x ≤ a) : thresholdRamp a δ x = 0 :=
  max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx) hδ.le))
theorem thresholdRamp_one {a δ x : ℝ} (hδ : 0 < δ) (hx : a+δ ≤ x) : thresholdRamp a δ x = 1 := by
  have h : 1 ≤ (x-a)/δ := (one_le_div hδ).2 (by linarith only [hx])
  change max 0 (min 1 ((x-a)/δ)) = 1
  rw [min_eq_left h,max_eq_right zero_le_one]
private def thresholdLeftRamp (a δ : ℝ) : C(ℝ,ℝ) :=
  (thresholdRamp (-a) δ).comp ⟨(fun x => -x),continuous_neg⟩
theorem thresholdRamp_sum_le {a δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    thresholdLeftRamp a δ x + thresholdRamp a δ x ≤ 1 := by
  rcases le_total x a with hx | hx
  · rw [thresholdRamp_zero hδ hx,add_zero]
    exact thresholdRamp_le_one _ _ _
  · change thresholdRamp (-a) δ (-x)+thresholdRamp a δ x ≤ _
    rw [thresholdRamp_zero hδ (neg_le_neg hx),zero_add]
    exact thresholdRamp_le_one _ _ _
private def thresholdLeft (a δ : ℝ) : C(ℝ,ℝ) :=
  ⟨fun x => sqrt (thresholdLeftRamp a δ x),continuous_sqrt.comp (thresholdLeftRamp a δ).continuous⟩
private def thresholdRight (a δ : ℝ) : C(ℝ,ℝ) :=
  ⟨fun x => sqrt (thresholdRamp a δ x),continuous_sqrt.comp (thresholdRamp a δ).continuous⟩
private def thresholdMiddle (a δ : ℝ) : C(ℝ,ℝ) :=
  ⟨fun x => sqrt (1-(thresholdLeftRamp a δ x+thresholdRamp a δ x)),
    continuous_sqrt.comp (continuous_const.sub ((thresholdLeftRamp a δ).continuous.add (thresholdRamp a δ).continuous))⟩
theorem thresholdPartition_properties {a δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    |thresholdLeft a δ x| ≤ 1 ∧ |thresholdRight a δ x| ≤ 1 ∧ |thresholdMiddle a δ x| ≤ 1 ∧
    (a ≤ x → thresholdLeft a δ x = 0) ∧ (x ≤ a → thresholdRight a δ x = 0) ∧
    (x ∉ Ioo (a-δ) (a+δ) → thresholdMiddle a δ x = 0) ∧
    (thresholdLeft a δ x)^2+(thresholdRight a δ x)^2+(thresholdMiddle a δ x)^2 = 1 := by
  have hL : 0 ≤ thresholdLeftRamp a δ x := thresholdRamp_nonneg (-a) δ (-x)
  have hR : 0 ≤ thresholdRamp a δ x := thresholdRamp_nonneg a δ x
  have hM : 0 ≤ 1-(thresholdLeftRamp a δ x+thresholdRamp a δ x) :=
    sub_nonneg.mpr (thresholdRamp_sum_le (a := a) hδ x)
  have hB {c : ℝ} (hc : c ≤ 1) : |sqrt c| ≤ 1 := by
    rw [abs_of_nonneg (sqrt_nonneg _),← sqrt_one]
    exact sqrt_le_sqrt hc
  refine ⟨hB (thresholdRamp_le_one (-a) δ (-x)),hB (thresholdRamp_le_one a δ x),
    hB (sub_le_self _ (add_nonneg hL hR)),?_,?_,?_,?_⟩
  · intro hx
    change sqrt (thresholdRamp (-a) δ (-x)) = _
    rw [thresholdRamp_zero hδ (neg_le_neg hx),sqrt_zero]
  · intro hx
    change sqrt (thresholdRamp a δ x) = _
    rw [thresholdRamp_zero hδ hx,sqrt_zero]
  · intro hx
    change sqrt (1-(thresholdRamp (-a) δ (-x)+thresholdRamp a δ x)) = _
    by_cases h : x ≤ a-δ
    · rw [thresholdRamp_one hδ (by linarith only [h]),thresholdRamp_zero hδ (by linarith only [h,hδ]),
        add_zero,sub_self,sqrt_zero]
    · have hx' : a+δ ≤ x := le_of_not_gt (fun h' => hx ⟨lt_of_not_ge h,h'⟩)
      rw [thresholdRamp_zero hδ (by linarith only [hx',hδ]),thresholdRamp_one hδ hx',zero_add,sub_self,sqrt_zero]
  · change (sqrt (thresholdLeftRamp a δ x))^2+(sqrt (thresholdRamp a δ x))^2+
      (sqrt (1-(thresholdLeftRamp a δ x+thresholdRamp a δ x)))^2 = 1
    rw [sq_sqrt hL,sq_sqrt hR,sq_sqrt hM,add_sub_cancel]
end
end H1Spectrum
end
/- H1S1ThresholdNeighborhood -/
section
open Filter Real Set
open scoped Topology
open H1.ShortC2
namespace H1Spectrum
noncomputable section
set_option maxHeartbeats 750000 in
private theorem finite_threshold_middle_norm_le {q : ℕ} (hq : 0 < q)
    {lo hi a b ρ M : ℝ} (hlo : 0 < lo) (hloρ : lo < ρ) (hρhi : ρ < hi) (hhi : hi ≤ 1)
    (ha : 0 < a) (hab : a < b) (hb : 1 ≤ b) (hHigh : lo⁻¹-5/4 ≤ 2*π*b)
    (φ ψ : RealRadialTest a) (hs : ∀ u ∉ Ioo a b, φ.toFun u = 0 ∧ ψ.toFun u = 0)
    (hψ : ∀ r ∈ Icc lo hi, 0 < thresholdRadialMoment lo a b ψ r)
    (hM : |thresholdRadialMoment lo a b φ ρ / thresholdRadialMoment lo a b ψ ρ| ≤ M)
    {s : Finset ℤ} (hn : ∀ n ∈ s, n ≠ 0) (c : ℤ → ℂ) {η : ℝ} (hη : 0 < η) :
    ∃ δ₀ > 0, ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ →
      ‖poincareSpectralMultiplier q ((thresholdMiddle ρ δ).restrict (spectrum ℝ (poincareResolvent q)))
        (finiteRadialVector ha hq s hn c φ)‖ ≤ (M+η)*‖finiteRadialVector ha hq s hn c ψ‖ := by
  let F := thresholdRadialMoment lo a b φ
  let G := thresholdRadialMoment lo a b ψ
  have hρ : ρ ∈ Icc lo hi := ⟨hloρ.le,hρhi.le⟩
  have hG : 0 < G ρ := hψ ρ hρ
  have hC : ContinuousAt (fun r => |F r/G r|) ρ :=
    ((continuous_thresholdRadialMoment hlo ha hab.le φ).continuousAt.div
      (continuous_thresholdRadialMoment hlo ha hab.le ψ).continuousAt hG.ne').abs
  have hnbr : {r : ℝ | |F r/G r| < M+η} ∈ 𝓝 ρ :=
    hC (Iio_mem_nhds (lt_add_of_le_of_pos hM hη))
  obtain ⟨d,hd,hB⟩ := Metric.mem_nhds_iff.1 hnbr
  let δ₀ := min d (min (ρ-lo) (hi-ρ))
  have hδ₀ := lt_min hd (lt_min (sub_pos.2 hloρ) (sub_pos.2 hρhi))
  refine ⟨δ₀,hδ₀,?_⟩
  intro δ hδ hδ'
  let T := poincareResolvent q
  let g := (thresholdMiddle ρ δ).restrict (spectrum ℝ T)
  have h₀ (r : ℝ) (hr : r ∈ Ioo (ρ-δ) (ρ+δ)) : r ∈ Icc lo hi := by
    have h := hδ'.trans (min_le_right d (min (ρ-lo) (hi-ρ)))
    have h₁ := h.trans (min_le_left (ρ-lo) (hi-ρ))
    have h₂ := h.trans (min_le_right (ρ-lo) (hi-ρ))
    exact ⟨by linarith only [hr.1,h₁],by linarith only [hr.2,h₂]⟩
  have hgs (r : spectrum ℝ T) (hr : (r:ℝ) ∉ Icc lo hi) : g r = 0 :=
    (thresholdPartition_properties hδ (r:ℝ)).2.2.2.2.2.1 (fun h => hr (h₀ _ h))
  obtain ⟨m,hm,hVec⟩ := finite_threshold_reference_multiplier hq hlo (hloρ.trans hρhi) hhi
    ha hab hb hHigh φ ψ hs hψ hn c g hgs
  let v := finiteRadialVector ha hq s hn c ψ
  have hM₀ := (abs_nonneg _).trans hM
  have hm' (r : spectrum ℝ T) : |(g*m.restrict (spectrum ℝ T)) r| ≤ (M+η)*|(1:ℝ)| := by
    rw [abs_one,mul_one]
    change |g r*m (r:ℝ)| ≤ M+η
    by_cases hr : (r:ℝ) ∈ Ioo (ρ-δ) (ρ+δ)
    · have hd' : |(r:ℝ)-ρ| < d := by
        have h := hδ'.trans (min_le_left d (min (ρ-lo) (hi-ρ)))
        exact abs_lt.2 ⟨by linarith only [hr.1,h],by linarith only [hr.2,h]⟩
      have hmr : |F (r:ℝ)/G (r:ℝ)| < M+η := hB (by rwa [Metric.mem_ball,Real.dist_eq])
      rw [hm _ (h₀ _ hr),abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (thresholdPartition_properties hδ (r:ℝ)).2.2.1).trans hmr.le
    · rw [show g r = 0 from (thresholdPartition_properties hδ (r:ℝ)).2.2.2.2.2.1 hr,zero_mul,abs_zero]
      exact add_nonneg hM₀ hη.le
  change ‖poincareSpectralMultiplier q g (finiteRadialVector ha hq s hn c φ)‖ ≤ _
  rw [hVec]
  have h := norm_cutoff_le_of_pointwise T (poincareResolvent_properties q).2.1.isSelfAdjoint
    (g*m.restrict (spectrum ℝ T)) 1 v (add_nonneg hM₀ hη.le) hm'
  rwa [map_one,ContinuousLinearMap.one_apply] at h
end
end H1Spectrum
end
/- H1S1ThresholdNorm -/
section
open Function MeasureTheory Real Set
open H1.ShortC2 H1Head.Spectrum
open scoped ENNReal
namespace H1Spectrum
noncomputable section
private theorem thresholdRadialMoment_pos_of_reference {lo r a b A B : ℝ}
    (hlo : 0 < lo) (hr : lo ≤ r) (ha : 0 < a) (haA : a < A) (hAB : A < B) (hBb : B < b)
    (hHigh : lo⁻¹-5/4 ≤ 2*π*A)
    (ψ : RealRadialTest a) (hs : support ψ.toFun ⊆ Icc A B) (hψ : ∀ u, 0 ≤ ψ.toFun u)
    (hp : ∃ u, 0 < ψ.toFun u) :
    0 < thresholdRadialMoment lo a b ψ r := by
  let k := thresholdWhittaker lo r
  let f (u : ℝ) := k u*ψ.toFun u/u^2
  have hab : a < b := haA.trans (hAB.trans hBb)
  refine intervalIntegral.integral_pos hab ?_ ?_ ?_
  · have hk : ContinuousOn k (Icc a b) := fun u hu =>
      ((thresholdWhittaker_derivatives hlo hr (ha.trans_le hu.1)).1.continuousAt).continuousWithinAt
    exact (hk.mul ψ.smooth.continuous.continuousOn).div (continuous_id.pow 2).continuousOn
      (fun u hu => pow_ne_zero _ (ha.trans_le hu.1).ne')
  · intro u hu
    change 0 ≤ f u
    by_cases hz : ψ.toFun u = 0
    · simp only [f,hz,mul_zero,zero_div,le_refl]
    · have hu' := hs (mem_support.2 hz)
      exact div_nonneg (mul_nonneg (thresholdWhittaker_pos hlo hr (ha.trans hu.1)
        (hHigh.trans (mul_le_mul_of_nonneg_left hu'.1 (by positivity)))).le (hψ u)) (sq_nonneg _)
  · obtain ⟨u,hu⟩ := hp
    have h := hs (mem_support.2 hu.ne')
    have hmem := Icc_subset_Icc haA.le hBb.le h
    exact ⟨u,hmem,div_pos (mul_pos (thresholdWhittaker_pos hlo hr (ha.trans_le hmem.1)
      (hHigh.trans (mul_le_mul_of_nonneg_left h.1 (by positivity)))) hu)
      (pow_pos (ha.trans_le hmem.1) 2)⟩
private theorem threshold_reference_vector_sq_bound {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ C ≥ 0, ∀ {q : ℕ} (hq : 0 < q) {N a : ℝ} (hN : 0 < N) (ha : 0 < a)
      {s : Finset ℤ} (hsizes : ∀ n ∈ s, N ≤ (n.natAbs:ℝ) ∧ (n.natAbs:ℝ) ≤ 2*N)
      (hn : ∀ n ∈ s, n ≠ 0) (c : ℤ → ℂ) (ψ : RealRadialTest a)
      (hs : support ψ.toFun ⊆ Icc A B)
      (hMass : (∫⁻ u in Ioi 0, hyperbolicDensityY u*poincareDensity (ψ.toFun u:ℂ)) ≤ ENNReal.ofReal M),
      ‖finiteRadialVector ha hq s hn c ψ‖^2 ≤ C*(1+N/q)*(∑ n ∈ s, ‖c n‖^2) := by
  let W := sqrt (2*B/A)
  let F := (⌈2*W⌉₊:ℝ)+1
  let G := max 1 (2*W/A)
  have hG : 0 ≤ G := zero_le_one.trans (le_max_left _ _)
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  refine ⟨F*G*M,by positivity,?_⟩
  intro q hq N a hN ha s hsizes hn c ψ hs hmass
  have hgeo := finiteRadialVector_norm_sq_le ha hq hN (Y := 1) (by norm_num) hA hB
    hsizes hn c ψ (fun u hu => by simpa only [div_one,mem_Icc] using hs (mem_support.2 hu)) hM hmass
  have hle : 1+2*W/A*(N/q) ≤ G*(1+N/q) := by
    rw [mul_add,mul_one]
    exact add_le_add (le_max_left _ _)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  calc
    _ ≤ F*(1+2*W/A*(N/q))*((∑ n ∈ s, ‖c n‖^2)*M) := by
      simpa only [F,W,mul_one] using hgeo
    _ ≤ F*(G*(1+N/q))*((∑ n ∈ s, ‖c n‖^2)*M) := by gcongr
    _ = _ := by ring
set_option maxHeartbeats 850000 in
private theorem finite_regular_threshold_norm_sq_of_moment_growth {lo A A₀ B₀ B : ℝ}
    (hlo : 0 < lo) (hband : lo < 4/5) (hA : A < A₀) (hB : B₀ < B) :
    ∃ C ≥ 0, ∀ (w : ℝ → ℝ) (hs : ∀ x ∉ Icc A₀ B₀, w x = 0) {J : ℝ} (hJ : 0 ≤ J)
      (hJM : ∀ t L : ℝ, 0 ≤ L → |∫ x in A..B, ordinaryKLog t (2*π) (x-L)*w x| ≤ J*(1+L))
      {q : ℕ} (hq : 0 < q) {N : ℝ} (hN : 0 < N)
      {s : Finset ℤ} (hsizes : ∀ n ∈ s, N ≤ (n.natAbs:ℝ) ∧ (n.natAbs:ℝ) ≤ 2*N)
      (hn : ∀ n ∈ s, n ≠ 0) (c : ℤ → ℂ)
      {a L : ℝ} (ha : 0 < a) (ha₁ : a < 1) (haL : a ≤ exp (A-L))
      (hL : 0 ≤ L) (φ : RealRadialTest a) (hφ : ∀ u, φ.toFun u = sqrt u*w (log u+L))
      (g : C(spectrum ℝ (poincareResolvent q),ℝ))
      (hg : ∀ r, |g r| ≤ 1)
      (hgs : ∀ r : spectrum ℝ (poincareResolvent q), (r:ℝ) ∉ Icc lo (4/5:ℝ) → g r = 0),
      ‖poincareSpectralMultiplier q g (finiteRadialVector ha hq s hn c φ)‖^2 ≤
        C*J^2*(1+L)^2*(1+N/q)*(∑ n ∈ s, ‖c n‖^2) := by
  let H := max 0 (lo⁻¹-5/4)+1
  let D := exp H
  let E := exp (H+1)
  let b := max E (exp B)+1
  have hH : 0 < H := lt_of_lt_of_le zero_lt_one (by dsimp only [H]; linarith only [le_max_left 0 (lo⁻¹-5/4)])
  have hD : 1 < D := one_lt_exp_iff.mpr hH
  have hHigh : lo⁻¹-5/4 ≤ 2*π*D := calc
    _ ≤ H := by dsimp only [H]; linarith only [le_max_right 0 (lo⁻¹-5/4)]
    _ ≤ D := by linarith only [add_one_le_exp H]
    _ ≤ _ := le_mul_of_one_le_left (exp_pos H).le (by linarith only [Real.pi_gt_three])
  have hDE : D < E := exp_lt_exp.mpr (by linarith)
  have hEb : E < b := by dsimp only [b]; linarith only [le_max_left E (exp B)]
  have hBb : exp B < b := by dsimp only [b]; linarith only [le_max_right E (exp B)]
  have hb₁ := hD.le.trans (hDE.le.trans hEb.le)
  let W := normalizedLogWindow H 1
  have hW : ContDiff ℝ 1 W := (normalizedLogWindow_smooth H 1).of_le (by simp)
  have hWs : support W ⊆ Icc H (H+1) := (normalizedLogWindow_support zero_lt_one).trans Ioo_subset_Icc_self
  have hWnonneg (x : ℝ) : 0 ≤ W x := normalizedLogWindow_nonneg zero_lt_one x
  have hWp : ∃ x, 0 < W x := by
    by_contra! hn
    have he : W = 0 := funext (fun x => le_antisymm (hn x) (hWnonneg x))
    have hm := normalizedLogWindow_mass (L := H) zero_lt_one
    change (∫ x in H..(H+1),W x) = 1 at hm
    simp [he] at hm
  let ψ₁ := logRadialTest hD.le W hW hWs
  let F₁ := thresholdRadialMoment lo 1 b ψ₁
  have hbH : lo⁻¹-5/4 ≤ 2*π*b := hHigh.trans (mul_le_mul_of_nonneg_left
    (hDE.le.trans hEb.le) (by positivity))
  have hψnonneg (u : ℝ) : 0 ≤ sqrt u*W (log u) := mul_nonneg (sqrt_nonneg _) (hWnonneg _)
  have hψp : ∃ u, 0 < sqrt u*W (log u) := by
    obtain ⟨x,hx⟩ := hWp
    exact ⟨exp x,by rw [log_exp]; exact mul_pos (sqrt_pos.2 (exp_pos _)) hx⟩
  have hpos (r : ℝ) (hr : r ∈ Icc lo (4/5:ℝ)) : 0 < F₁ r :=
    thresholdRadialMoment_pos_of_reference hlo hr.1 zero_lt_one hD hDE hEb hHigh ψ₁
      (logRadialTest_support hD.le hW hWs) hψnonneg hψp
  have hcont := continuous_thresholdRadialMoment hlo zero_lt_one hb₁ ψ₁
  obtain ⟨r₀,hr₀,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hband.le) hcont.continuousOn
  let d := F₁ r₀
  have hd : 0 < d := hpos r₀ hr₀
  obtain ⟨M,hM,hMass⟩ := normalizedLogWindow_sq_mass_le
  obtain ⟨G,hG,hGeo⟩ := threshold_reference_vector_sq_bound (exp_pos H) (exp_pos (H+1)) M hM.le
  refine ⟨G/d^2,by positivity,?_⟩
  intro w hs J hJ hJM q hq N hN s hsizes hn c a L ha ha₁ haL hL φ hφ g hg hgs
  have haa := ha₁.trans hD
  have hab' := ha₁.trans_le hb₁
  let ψ := logRadialTest haa.le W hW hWs
  have hPs : support ψ.toFun ⊆ Icc D E := logRadialTest_support haa.le hW hWs
  have hEq (r : ℝ) : thresholdRadialMoment lo a b ψ r = F₁ r := by
    let f (u : ℝ) := thresholdWhittaker lo r u*(sqrt u*W (log u))/u^2
    change (∫ u in a..b,f u) = ∫ u in (1:ℝ)..b,f u
    rw [intervalIntegral.integral_of_le hab'.le,intervalIntegral.integral_of_le hb₁]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (f := f) (μ := volume) measurableSet_Ioc
      (Ioc_subset_Ioc_left ha₁.le) ?_
    intro u hu
    have hlt : u ≤ 1 := le_of_not_gt fun h => hu.2 ⟨h,hu.1.2⟩
    have hz : ψ.toFun u = 0 := notMem_support.1 (fun hw => (hlt.trans_lt hD).not_ge (hPs hw).1)
    change sqrt u*W (log u) = 0 at hz
    simp [f,hz]
  have hψmin (r : ℝ) (hr : r ∈ Icc lo (4/5:ℝ)) : d ≤ thresholdRadialMoment lo a b ψ r :=
    (hEq r).symm ▸ hmin hr
  have hB' : exp (B-L) ≤ b := (exp_le_exp.mpr (sub_le_self _ hL)).trans hBb.le
  have hSupports (u : ℝ) (hu : u ∉ Ioo a b) : φ.toFun u = 0 ∧ ψ.toFun u = 0 := by
    refine ⟨?_,notMem_support.1 (fun h => hu ⟨haa.trans_le (hPs h).1,(hPs h).2.trans_lt hEb⟩)⟩
    rw [hφ]
    by_cases hup : 0 < u
    · have hzero : w (log u+L) = 0 := hs _ (fun hs' => hu ⟨
        haL.trans_lt ((exp_lt_exp.mpr (by linarith only [hA,hs'.1])).trans_eq (exp_log hup)),
        ((exp_log hup).symm.trans_lt (exp_lt_exp.mpr (by linarith only [hB,hs'.2]))).trans_le hB'⟩)
      rw [hzero,mul_zero]
    · simp only [sqrt_eq_zero_of_nonpos (le_of_not_gt hup),zero_mul]
  obtain ⟨m,hm,hMult⟩ := finite_threshold_reference_multiplier hq hlo hband
    (by norm_num) ha hab' hb₁ hbH φ ψ hSupports (fun r hr => hd.trans_le (hψmin r hr)) hn c g hgs
  have hφM (r : ℝ) (hr : r ∈ Icc lo (4/5:ℝ)) :
      |thresholdRadialMoment lo a b φ r| ≤ J*(1+L) := by
    unfold thresholdRadialMoment
    rw [(thresholdWhittaker_eq_regular hr.2).1,shifted_profile_moment ha hab'.le hA hB haL hB' w hs φ hφ]
    exact hJM _ L hL
  let T := poincareResolvent q
  let S := spectrum ℝ T
  have hbound (r : S) : |(g*m.restrict S) r| ≤ J/d*(1+L) := by
    by_cases hr : (r:ℝ) ∈ Icc lo (4/5:ℝ)
    · change |g r*m (r:ℝ)| ≤ _
      rw [hm _ hr,abs_mul,abs_div,abs_of_pos (hd.trans_le (hψmin r hr))]
      calc
        _ ≤ |thresholdRadialMoment lo a b φ r|/thresholdRadialMoment lo a b ψ r :=
          mul_le_of_le_one_left (div_nonneg (abs_nonneg _) (hd.le.trans (hψmin r hr))) (hg r)
        _ ≤ J*(1+L)/d := div_le_div₀ (by positivity) (hφM r hr) hd (hψmin r hr)
        _ = _ := by ring
    · change |g r*m (r:ℝ)| ≤ _
      rw [hgs r hr,zero_mul,abs_zero]
      positivity
  have hcond : 0 ≤ J/d*(1+L) := by positivity
  let v := finiteRadialVector ha hq s hn c ψ
  have hComp := norm_cutoff_le_of_pointwise T (poincareResolvent_properties q).2.1.isSelfAdjoint
    (g*m.restrict S) 1 v hcond (fun r => by
      change |(g*m.restrict S) r| ≤ J/d*(1+L)*|(1:ℝ)|
      rw [abs_one,mul_one]
      exact hbound r)
  rw [map_one] at hComp
  have hNrm : ‖poincareSpectralMultiplier q g (finiteRadialVector ha hq s hn c φ)‖ ≤ J/d*(1+L)*‖v‖ := by
    rw [hMult]
    exact hComp
  have hmass :
      (∫⁻ u in Ioi 0, hyperbolicDensityY u*poincareDensity (ψ.toFun u:ℂ)) ≤ ENNReal.ofReal M := by
    rw [logRadialTest_lintegral haa.le (by linarith : H ≤ H+1) hW (normalizedLogWindow_support zero_lt_one)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [div_one] using hMass (L := H) zero_lt_one
  have hV := hGeo hq hN ha hsizes hn c ψ hPs hmass
  calc
    _ ≤ (J/d*(1+L)*‖v‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hNrm 2
    _ ≤ (J/d*(1+L))^2*(G*(1+N/q)*(∑ n ∈ s, ‖c n‖^2)) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hV (sq_nonneg _)
    _ = _ := by ring
set_option maxHeartbeats 900000 in
private theorem finite_threshold_middle_norm_sq_of_log_mass {A A₀ B₀ B : ℝ}
    (hab : A ≤ B) (hA : A < A₀) (hB : B₀ < B) :
    ∃ C ≥ 0, ∀ (w : ℝ → ℝ) (hw : Continuous w) (hs : ∀ x ∉ Icc A₀ B₀, w x = 0)
      {J : ℝ} (hJ : 1 ≤ J) (hMass : (∫ x in A..B, |w x|)*(1+max 0 (-A)) ≤ J)
      {q : ℕ} (hq : 0 < q) {N : ℝ} (hN : 0 < N)
      {s : Finset ℤ} (hsizes : ∀ n ∈ s, N ≤ (n.natAbs:ℝ) ∧ (n.natAbs:ℝ) ≤ 2*N)
      (hn : ∀ n ∈ s, n ≠ 0) (c : ℤ → ℂ)
      {a L : ℝ} (ha : 0 < a) (ha₁ : a < 1) (haL : a ≤ exp (A-L))
      (hL : 0 ≤ L) (φ : RealRadialTest a) (hφ : ∀ u, φ.toFun u = sqrt u*w (log u+L)),
      ∃ δ₀ > 0, ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ →
        ‖poincareSpectralMultiplier q ((thresholdMiddle (4/5) δ).restrict (spectrum ℝ (poincareResolvent q)))
          (finiteRadialVector ha hq s hn c φ)‖^2 ≤ C*J^2*(1+L)^2*(1+N/q)*(∑ n ∈ s, ‖c n‖^2) := by
  let b := max (exp 2) (exp B)+1
  have he : exp 2 < b := by dsimp only [b]; linarith only [le_max_left (exp 2) (exp B)]
  have hbb : exp B < b := by dsimp only [b]; linarith only [le_max_right (exp 2) (exp B)]
  have h₁ : 1 < exp 1 := one_lt_exp_iff.mpr zero_lt_one
  have h₁₂ : exp 1 < exp 2 := exp_lt_exp.mpr (by norm_num)
  have hb := h₁.trans (h₁₂.trans he)
  have hHi : (1/2:ℝ)⁻¹-5/4 ≤ 2*π*exp 1 := by
    norm_num
    nlinarith only [mul_lt_mul_of_pos_left h₁ (show 0 < π by positivity),Real.pi_gt_three]
  let W := normalizedLogWindow 1 1
  have hW : ContDiff ℝ 1 W := (normalizedLogWindow_smooth 1 1).of_le (by simp)
  have hWs : support W ⊆ Icc 1 2 := by
    simpa only [one_add_one_eq_two] using
      (normalizedLogWindow_support (L := 1) zero_lt_one).trans Ioo_subset_Icc_self
  have hW₀ (x : ℝ) : 0 ≤ W x := normalizedLogWindow_nonneg zero_lt_one x
  obtain ⟨x,hx⟩ : ∃ x, 0 < W x := by
    by_contra! h
    have eq : W = 0 := funext fun x => le_antisymm (h x) (hW₀ x)
    have hm := normalizedLogWindow_mass (L := 1) zero_lt_one
    change (∫ u in (1:ℝ)..(1+1), W u) = 1 at hm
    simp [eq] at hm
  let ref := logRadialTest h₁.le W hW hWs
  let d := thresholdRadialMoment (1/2) 1 b ref (4/5)
  have hd : 0 < d := thresholdRadialMoment_pos_of_reference (by norm_num) (by norm_num)
    zero_lt_one h₁ h₁₂ he hHi ref (logRadialTest_support h₁.le hW hWs)
    (fun u => mul_nonneg (sqrt_nonneg _) (hW₀ _))
    ⟨exp x,by change 0 < sqrt (exp x)*W (log (exp x)); rw [log_exp]; positivity⟩
  obtain ⟨M,hM,hMmass⟩ := normalizedLogWindow_sq_mass_le
  obtain ⟨G,hG,hgeo⟩ := threshold_reference_vector_sq_bound (exp_pos 1) (exp_pos 2) M hM.le
  refine ⟨(1/d+1)^2*G,by positivity,?_⟩
  intro w hw hs J hJ hMass q hq N hN s hsizes hn c a L ha ha₁ haL hL φ hφ
  have haD := ha₁.trans h₁
  let ψ := logRadialTest haD.le W hW hWs
  have hψs := logRadialTest_support haD.le hW hWs
  have hψ₀ (u : ℝ) : 0 ≤ ψ.toFun u := mul_nonneg (sqrt_nonneg _) (hW₀ _)
  have hψ₁ : ∃ u, 0 < ψ.toFun u :=
    ⟨exp x,by change 0 < sqrt (exp x)*W (log (exp x)); rw [log_exp]; positivity⟩
  have hPos (r : ℝ) (hr : r ∈ Icc (1/2:ℝ) 1) : 0 < thresholdRadialMoment (1/2) a b ψ r :=
    thresholdRadialMoment_pos_of_reference (by norm_num) hr.1 ha haD h₁₂ he hHi ψ hψs hψ₀ hψ₁
  have hEq : thresholdRadialMoment (1/2) a b ψ (4/5) = d := by
    let f (u : ℝ) := thresholdWhittaker (1/2) (4/5) u*(sqrt u*W (log u))/u^2
    change (∫ u in a..b,f u) = ∫ u in (1:ℝ)..b,f u
    rw [intervalIntegral.integral_of_le (ha₁.trans hb).le,intervalIntegral.integral_of_le hb.le]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (f := f) (μ := volume) measurableSet_Ioc
      (Ioc_subset_Ioc_left ha₁.le) ?_
    intro u hu
    have hu₁ : u ≤ 1 := le_of_not_gt (fun h => hu.2 ⟨h,hu.1.2⟩)
    have hz := notMem_support.1 (fun hu => (hu₁.trans_lt h₁).not_ge (hψs hu).1)
    change sqrt u*W (log u) = 0 at hz
    simp [f,hz]
  have hB' : exp (B-L) ≤ b := (exp_le_exp.mpr (sub_le_self B hL)).trans hbb.le
  have hSupp (u : ℝ) (hu : u ∉ Ioo a b) : φ.toFun u = 0 ∧ ψ.toFun u = 0 := by
    refine ⟨?_,notMem_support.1 (fun h => hu ⟨haD.trans_le (hψs h).1,(hψs h).2.trans_lt he⟩)⟩
    rw [hφ]
    by_cases hup : 0 < u
    · have hz : w (log u+L) = 0 := hs _ (fun hw => hu ⟨
        haL.trans_lt ((exp_lt_exp.mpr (by linarith only [hA,hw.1])).trans_eq (exp_log hup)),
        ((exp_log hup).symm.trans_lt (exp_lt_exp.mpr (by linarith only [hB,hw.2]))).trans_le hB'⟩)
      rw [hz,mul_zero]
    · simp only [sqrt_eq_zero_of_nonpos (le_of_not_gt hup),zero_mul]
  have hMoment : |thresholdRadialMoment (1/2) a b φ (4/5)| ≤ J*(1+L) := by
    unfold thresholdRadialMoment
    rw [(thresholdWhittaker_eq_regular (by norm_num : (4/5:ℝ) ≤ 4/5)).1,
      shifted_profile_moment ha (ha₁.trans hb).le hA hB haL hB' w hs φ hφ]
    exact (ordinaryK_log_shifted_moment_growth_of_mass hab hw _ L hL).trans
      (mul_le_mul_of_nonneg_right hMass (by positivity))
  have hRatio : |thresholdRadialMoment (1/2) a b φ (4/5) / thresholdRadialMoment (1/2) a b ψ (4/5)| ≤
      (1/d)*J*(1+L) := by
    rw [hEq,abs_div,abs_of_pos hd]
    exact (div_le_div_of_nonneg_right hMoment hd.le).trans_eq (by ring)
  obtain ⟨δ₀,hδ₀,hNear⟩ := finite_threshold_middle_norm_le hq (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (1/2:ℝ) < 4/5) (by norm_num : (4/5:ℝ) < 1) le_rfl ha (ha₁.trans hb) hb.le
    (hHi.trans (mul_le_mul_of_nonneg_left (h₁₂.trans he).le (by positivity)))
    φ ψ hSupp hPos hRatio hn c zero_lt_one
  have hψMass :
      (∫⁻ u in Ioi 0, hyperbolicDensityY u*poincareDensity (ψ.toFun u:ℂ)) ≤ ENNReal.ofReal M := by
    rw [logRadialTest_lintegral haD.le (by norm_num : (1:ℝ) ≤ 2) hW (by
      simpa only [one_add_one_eq_two] using normalizedLogWindow_support (L := 1) zero_lt_one)]
    exact ENNReal.ofReal_le_ofReal (by
      simpa only [one_add_one_eq_two,div_one] using hMmass (L := 1) zero_lt_one)
  have hGeo := hgeo hq hN ha hsizes hn c ψ hψs hψMass
  refine ⟨δ₀,hδ₀,fun hδ hδ' => ?_⟩
  have hJ₁ : 1 ≤ J*(1+L) := hJ.trans (le_mul_of_one_le_right (by positivity) (by linarith))
  have hC : (1/d)*J*(1+L)+1 ≤ (1/d+1)*J*(1+L) := by
    calc
      _ ≤ (1/d)*J*(1+L)+J*(1+L) := add_le_add le_rfl hJ₁
      _ = _ := by ring
  have hNorm := (hNear hδ hδ').trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
  refine (pow_le_pow_left₀ (norm_nonneg _) hNorm 2).trans ?_
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left hGeo (sq_nonneg _)).trans_eq (by ring)
end
end H1Spectrum
end
/- H1S1SpectralBandSum -/
section
open Filter Function Real Set Topology
open H1.ShortC2 H1Head.Spectrum
open scoped ContDiff ENNReal InnerProductSpace
namespace H1Spectrum
noncomputable section
private def bandResolutionEdge (A : ℝ) (j : ℕ) : ℝ :=
  principalResolventCoordinate (A+(j:ℝ)/2)
private theorem bandResolutionEdge_step {A : ℝ} (hA : 0 ≤ A) (j : ℕ) :
    bandResolutionEdge A (j+1) < bandResolutionEdge A j := by
  let B := A+(j:ℝ)/2
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hj : A+((j+1:ℕ):ℝ)/2 = B+1/2 := by push_cast; dsimp only [B]; ring
  change principalResolventCoordinate (A+((j+1:ℕ):ℝ)/2) < principalResolventCoordinate B
  rw [hj]
  unfold principalResolventCoordinate
  exact (inv_lt_inv₀ (by positivity) (by positivity)).2 (by nlinarith only [hB])
private def bandResolutionRamp (A : ℝ) (j : ℕ) : C(ℝ,ℝ) :=
  ⟨fun r => max 0 (min 1 ((r-bandResolutionEdge A (j+1))/(bandResolutionEdge A j-bandResolutionEdge A (j+1)))),
    continuous_const.max (continuous_const.min ((continuous_id.sub continuous_const).div_const _))⟩
private theorem bandResolutionRamp_range (A : ℝ) (j : ℕ) (r : ℝ) :
    bandResolutionRamp A j r ∈ Icc (0:ℝ) 1 := ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
private theorem bandResolutionRamp_zero {A : ℝ} (hA : 0 ≤ A) {j : ℕ} {r : ℝ}
    (hr : r ≤ bandResolutionEdge A (j+1)) : bandResolutionRamp A j r = 0 := by
  change max 0 (min 1 ((r-bandResolutionEdge A (j+1))/(bandResolutionEdge A j-bandResolutionEdge A (j+1)))) = 0
  apply max_eq_left
  exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr)
    (sub_nonneg.mpr (bandResolutionEdge_step hA j).le))
private theorem bandResolutionRamp_one {A : ℝ} (hA : 0 ≤ A) {j : ℕ} {r : ℝ}
    (hr : bandResolutionEdge A j ≤ r) : bandResolutionRamp A j r = 1 := by
  change max 0 (min 1 ((r-bandResolutionEdge A (j+1))/(bandResolutionEdge A j-bandResolutionEdge A (j+1)))) = 1
  have h : 1 ≤ (r-bandResolutionEdge A (j+1))/(bandResolutionEdge A j-bandResolutionEdge A (j+1)) :=
    (le_div_iff₀ (sub_pos.mpr (bandResolutionEdge_step hA j))).2
    (by simpa only [one_mul] using sub_le_sub_right hr (bandResolutionEdge A (j+1)))
  rw [min_eq_left h, max_eq_right zero_le_one]
private theorem bandResolutionEdge_arbitrarily_small {A ε : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ j : ℕ, bandResolutionEdge A j ≤ ε := by
  obtain ⟨j,hj⟩ := exists_nat_gt (2*(1+ε⁻¹))
  let B := A+(j:ℝ)/2
  have hB : 1+ε⁻¹ ≤ B := by dsimp only [B]; linarith only [hA,hj]
  have hB₁ : 1 ≤ B := by linarith only [hB,(inv_pos.mpr hε).le]
  have hSq : ε⁻¹ ≤ 5/4+B^2 := by
    nlinarith only [hB,mul_nonneg (zero_le_one.trans hB₁) (sub_nonneg.mpr hB₁)]
  refine ⟨j,?_⟩
  change (5/4+B^2)⁻¹ ≤ ε
  conv_rhs => rw [← inv_inv ε]
  exact (inv_le_inv₀ (by positivity) (inv_pos.mpr hε)).2 hSq
private theorem finite_band_telescope {H : Type*} [NormedAddCommGroup H] (v : ℕ → H)
    (h₀ : v 0 = 0) (M : ℝ)
    (h : ∀ j : ℕ, ‖v (j+1)-v j‖ ≤ M/(((j:ℝ)+1)*((j:ℝ)+2))) (j : ℕ) :
    ‖v j‖ ≤ M*(1-1/((j:ℝ)+1)) := by
  induction j with
  | zero => simp [h₀]
  | succ j ih =>
    calc
      _ ≤ ‖v (j+1)-v j‖+‖v j‖ := by
        simpa only [sub_add_cancel] using norm_add_le (v (j+1)-v j) (v j)
      _ ≤ M/(((j:ℝ)+1)*((j:ℝ)+2))+M*(1-1/((j:ℝ)+1)) := add_le_add (h j) ih
      _ = _ := by push_cast; field_simp; ring
set_option maxHeartbeats 850000 in
private theorem cfc_high_band_sum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (hDense : DenseRange T)
    (hpos : ∀ r : spectrum ℝ T, (0:ℝ) ≤ r) (v : H) {A M : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M)
    (g : C(spectrum ℝ T,ℝ)) (hg : ∀ r, |g r| ≤ 1)
    (hgs : ∀ r : spectrum ℝ T, bandResolutionEdge A 1 < (r:ℝ) → g r = 0)
    (hBand : ∀ (j : ℕ) (f : C(spectrum ℝ T,ℝ)),
      (∀ r, |f r| ≤ 1) →
      (∀ r : spectrum ℝ T, (r:ℝ) ∉ Icc (bandResolutionEdge A (j+2)) (bandResolutionEdge A j) → f r = 0) →
      ‖cfcHom hT f v‖ ≤ M/(((j:ℝ)+1)*((j:ℝ)+2))) :
    ‖cfcHom hT g v‖ ≤ M := by
  let S := spectrum ℝ T
  let d (j : ℕ) := (bandResolutionRamp A j).restrict S
  let v' (j : ℕ) := cfcHom hT (g*d j) v
  have h0 : g*d 0 = 0 := by
    ext r
    change g r*bandResolutionRamp A 0 r = 0
    rcases le_or_gt (r:ℝ) (bandResolutionEdge A 1) with hr | hr
    · rw [bandResolutionRamp_zero hA hr,mul_zero]
    · rw [hgs r hr,zero_mul]
  have hv0 : v' 0 = 0 := by simp only [v',h0,map_zero,zero_apply]
  have hstep (j : ℕ) : ‖v' (j+1)-v' j‖ ≤ M/(((j:ℝ)+1)*((j:ℝ)+2)) := by
    let f := g*(d (j+1)-d j)
    have hf (r : S) : |f r| ≤ 1 := by
      change |g r*(bandResolutionRamp A (j+1) r-bandResolutionRamp A j r)| ≤ 1
      rw [abs_mul]
      have hRange : |bandResolutionRamp A (j+1) r-bandResolutionRamp A j r| ≤ 1 := abs_le.2
        ⟨by linarith only [(bandResolutionRamp_range A (j+1) r).1,(bandResolutionRamp_range A j r).2],
          by linarith only [(bandResolutionRamp_range A (j+1) r).2,(bandResolutionRamp_range A j r).1]⟩
      exact mul_le_one₀ (hg r) (abs_nonneg _) hRange
    have hs (r : S) (hr : (r:ℝ) ∉ Icc (bandResolutionEdge A (j+2)) (bandResolutionEdge A j)) : f r = 0 := by
      change g r*(bandResolutionRamp A (j+1) r-bandResolutionRamp A j r) = 0
      have hr' : (r:ℝ) < bandResolutionEdge A (j+2) ∨ bandResolutionEdge A j < r := by
        simpa only [mem_Icc,not_and_or,not_le] using hr
      rcases hr' with h | h
      · rw [bandResolutionRamp_zero hA h.le,
          bandResolutionRamp_zero hA (h.le.trans (bandResolutionEdge_step hA (j+1)).le),sub_self,mul_zero]
      · rw [bandResolutionRamp_one hA ((bandResolutionEdge_step hA j).le.trans h.le),
          bandResolutionRamp_one hA h.le,sub_self,mul_zero]
    have h := hBand j f hf hs
    simpa only [f,mul_sub,map_sub,sub_apply,v'] using h
  have hBound (j : ℕ) : ‖v' j‖ ≤ M :=
    (finite_band_telescope v' hv0 M hstep j).trans
      (mul_le_of_le_one_right hM (sub_le_self _ (by positivity)))
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨w,hw⟩ := Metric.denseRange_iff.mp hDense v (ε/2) (half_pos hε)
  have hw' : ‖v-T w‖ ≤ ε/2 := by
    simpa only [dist_eq_norm] using hw.le
  let δ := ε/(2*(1+‖w‖))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨j,hj⟩ := bandResolutionEdge_arbitrarily_small hA hδ
  let f := g*(1-d j)
  have hf (r : S) : |f r| ≤ 1 := by
    change |g r*(1-bandResolutionRamp A j r)| ≤ 1
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (bandResolutionRamp_range A j r).2)]
    exact mul_le_one₀ (hg r) (sub_nonneg.mpr (bandResolutionRamp_range A j r).2)
      (sub_le_self _ (bandResolutionRamp_range A j r).1)
  have hs (r : S) : |(r:ℝ)| * |f r| ≤ δ := by
    by_cases hr : bandResolutionEdge A j ≤ (r:ℝ)
    · change |(r:ℝ)| * |g r*(1-bandResolutionRamp A j r)| ≤ δ
      rw [bandResolutionRamp_one hA hr,sub_self,mul_zero,abs_zero,mul_zero]
      exact hδ.le
    rw [abs_of_nonneg (hpos r)]
    exact (mul_le_of_le_one_right (hpos r) (hf r)).trans ((lt_of_not_ge hr).le.trans hj)
  have htail : ‖cfcHom hT f v‖ ≤ ε := by
    have hδw : δ*‖w‖ ≤ ε/2 := calc
      _ ≤ δ*(1+‖w‖) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hδ.le
      _ = _ := by dsimp only [δ]; field_simp
    calc
      _ ≤ ‖v-T w‖+δ*‖w‖ := norm_cutoff_near_zero_le T hT f v w hδ.le hf hs
      _ ≤ ε/2+ε/2 := add_le_add hw' hδw
      _ = ε := by ring
  have he : g = g*d j+f := by dsimp only [f]; ring
  calc
    _ ≤ ‖v' j‖+‖cfcHom hT f v‖ := by
      rw [he,map_add,add_apply]
      exact norm_add_le _ _
    _ ≤ _ := add_le_add (hBound j) htail
set_option maxHeartbeats 850000 in
private theorem finite_regular_high_spectrum_norm_sq_of_moment_decay {A A₀ B₀ B : ℝ}
    (hA : A < A₀) (hB : B₀ < B) :
    ∃ C ≥ 0, ∀ (w : ℝ → ℝ) (hs : ∀ x ∉ Icc A₀ B₀, w x = 0)
      {D : ℝ} (hD : 0 ≤ D)
      (hdec : ∀ {t L : ℝ}, 1 ≤ t → 0 ≤ L →
        |∫ x in A..B, ordinaryKLog t (2*π) (x-L)*w x| ≤ D*regularLogAmplitude t/(t^2)^2)
      {q : ℕ} (hq : 0 < q) {N : ℝ} (hN : 0 < N)
      {s : Finset ℤ} (hsizes : ∀ n ∈ s, N ≤ (n.natAbs:ℝ) ∧ (n.natAbs:ℝ) ≤ 2*N)
      (hn : ∀ n ∈ s, n ≠ 0) (c : ℤ → ℂ)
      {a L : ℝ} (ha : 0 < a) (ha₁ : a < 1) (haL : a ≤ Real.exp (A-L))
      (hL : 0 ≤ L) (φ : RealRadialTest a) (hφ : ∀ u, φ.toFun u = Real.sqrt u*w (Real.log u+L))
      (g : C(spectrum ℝ (poincareResolvent q),ℝ))
      (hg : ∀ r, |g r| ≤ 1)
      (hgs : ∀ r : spectrum ℝ (poincareResolvent q),
        principalResolventCoordinate (regularReferenceThreshold+1/2) < (r:ℝ) → g r = 0),
      ‖poincareSpectralMultiplier q g (finiteRadialVector ha hq s hn c φ)‖^2 ≤
        C*D^2*(1+N/q)*(∑ n ∈ s, ‖c n‖^2) := by
  obtain ⟨C₀,hC₀,hUnit⟩ := finite_regular_unit_band_norm_sq_of_moment_decay hA hB 2
  refine ⟨16*C₀,by positivity,?_⟩
  intro w hs D hDecay hdec q hq N hN s hsizes hn c a L ha ha₁ haL hL φ hφ g hg hgs
  let C := C₀*D^2
  have hC : 0 ≤ C := mul_nonneg hC₀ (sq_nonneg D)
  let T := poincareResolvent q
  let hT := (poincareResolvent_properties q).2.1.isSelfAdjoint
  let v := finiteRadialVector ha hq s hn c φ
  let U := (1+N/q)*(∑ n ∈ s, ‖c n‖^2)
  let M := 4*Real.sqrt (C*U)
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have h₀ : 0 ≤ regularReferenceThreshold := (by norm_num : (0:ℝ) ≤ 64).trans regularReferenceThreshold_ge
  have hS (r : spectrum ℝ T) : (0:ℝ) ≤ r :=
    spectrum_nonneg_of_nonneg ((ContinuousLinearMap.nonneg_iff_isPositive T).mpr
      (poincareResolvent_properties q).2.1) r.property
  have hD : DenseRange T := by
    have hKer : T.ker = ⊥ := LinearMap.ker_eq_bot.mpr (poincareResolvent_properties q).1
    have hRange := T.orthogonal_ker
    rw [hT.adjoint_eq,hKer,Submodule.bot_orthogonal_eq_top] at hRange
    exact Submodule.dense_iff_topologicalClosure_eq_top.mpr hRange.symm
  have hBand (j : ℕ) (f : C(spectrum ℝ T,ℝ)) (hf : ∀ r, |f r| ≤ 1)
      (hfs : ∀ r : spectrum ℝ T,
        (r:ℝ) ∉ Icc (bandResolutionEdge regularReferenceThreshold (j+2)) (bandResolutionEdge regularReferenceThreshold j) →
          f r = 0) : ‖poincareSpectralMultiplier q f v‖ ≤ M/(((j:ℝ)+1)*((j:ℝ)+2)) := by
    let R := regularReferenceThreshold+(j:ℝ)/2
    have hR : 1 ≤ R := (by norm_num : (1:ℝ) ≤ 64).trans (regularReferenceThreshold_ge.trans
      (le_add_of_nonneg_right (by positivity)))
    have hEq : bandResolutionEdge regularReferenceThreshold (j+2) = principalResolventCoordinate (R+1) := by
      congr 1
      dsimp only [bandResolutionEdge,R]
      push_cast
      ring
    have he : regularReferenceThreshold ≤ R := le_add_of_nonneg_right (by positivity)
    have h := hUnit w hs hDecay hdec hq hN hsizes hn c ha ha₁ haL he hL φ hφ f
      (fun r hr => hfs r (hEq ▸ hr)) hf
    have hR₀ : 0 < R := zero_lt_one.trans_le hR
    have hP : ((j:ℝ)+1)*((j:ℝ)+2) ≤ 4*R^2 := by
      have hScale : (j:ℝ)+2 ≤ 2*R := by dsimp only [R]; linarith only [regularReferenceThreshold_ge]
      have hNn : (0:ℝ) ≤ (j:ℝ)+2 := by positivity
      nlinarith only [pow_le_pow_left₀ hNn hScale 2, hNn]
    have hW : ‖poincareSpectralMultiplier q f v‖ ≤ Real.sqrt (C*U)/R^2 := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [div_pow,Real.sq_sqrt (mul_nonneg hC hU)]
      refine h.trans ?_
      change C*(R/(R^2)^(2*2))*(1+N/q)*(∑ n ∈ s, ‖c n‖^2) ≤ C*U/(R^2)^2
      rw [show C*(R/(R^2)^(2*2))*(1+N/q)*(∑ n ∈ s, ‖c n‖^2) = C*U/R^7 by
         dsimp only [U]; norm_num; field_simp [hR₀.ne']]
      rw [← pow_mul]
      exact div_le_div_of_nonneg_left (mul_nonneg hC hU) (by positivity)
        (pow_le_pow_right₀ hR (by decide))
    calc
      _ ≤ Real.sqrt (C*U)/R^2 := hW
      _ = M/(4*R^2) := by dsimp only [M]; ring
      _ ≤ _ := div_le_div_of_nonneg_left hM (by positivity) hP
  have h := cfc_high_band_sum T hT hD hS v h₀ hM g hg
    (fun r hr => hgs r (by simpa only [bandResolutionEdge,Nat.cast_one] using hr)) hBand
  change ‖poincareSpectralMultiplier q g v‖ ≤ M at h
  have hs' := pow_le_pow_left₀ (norm_nonneg _) h 2
  refine hs'.trans_eq ?_
  dsimp only [M]
  rw [mul_pow,Real.sq_sqrt (mul_nonneg hC hU)]
  dsimp only [U,C]
  ring
end
end H1Spectrum
end
/- H1S1RegularSpectrum -/
section
open Real Set
open H1.ShortC2 H1Head.Spectrum
open scoped ContDiff ENNReal InnerProductSpace
namespace H1Spectrum
noncomputable section
private theorem cfc_apply_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (g₀ g₁ : C(spectrum ℝ T,ℝ)) (v : H) :
    cfcHom hT (g₀+g₁) v = cfcHom hT g₀ v + cfcHom hT g₁ v := by
  rw [map_add,add_apply]
set_option maxHeartbeats 750000 in
private theorem finite_regular_spectrum_norm_sq_of_moment_bounds {A A₀ B₀ B : ℝ}
    (hA : A < A₀) (hB : B₀ < B) :
    ∃ C₀ ≥ 0, ∃ C₁ ≥ 0, ∀ (w : ℝ → ℝ) (hs : ∀ x ∉ Icc A₀ B₀, w x = 0)
      {J D : ℝ} (hJ : 0 ≤ J) (hD : 0 ≤ D)
      (hJM : ∀ t L : ℝ, 0 ≤ L → |∫ x in A..B, ordinaryKLog t (2*π) (x-L)*w x| ≤ J*(1+L))
      (hdec : ∀ {t L : ℝ}, 1 ≤ t → 0 ≤ L →
        |∫ x in A..B, ordinaryKLog t (2*π) (x-L)*w x| ≤ D*regularLogAmplitude t/(t^2)^2)
      {q : ℕ} (hq : 0 < q) {N : ℝ} (hN : 0 < N)
      {s : Finset ℤ} (hsizes : ∀ n ∈ s, N ≤ (n.natAbs:ℝ) ∧ (n.natAbs:ℝ) ≤ 2*N)
      (hn : ∀ n ∈ s, n ≠ 0) (c : ℤ → ℂ)
      {a L : ℝ} (ha : 0 < a) (ha₁ : a < 1) (haL : a ≤ exp (A-L))
      (hL : 0 ≤ L) (φ : RealRadialTest a) (hφ : ∀ u, φ.toFun u = sqrt u*w (log u+L))
      (g : C(spectrum ℝ (poincareResolvent q),ℝ))
      (hg : ∀ r, |g r| ≤ 1)
      (hgs : ∀ r : spectrum ℝ (poincareResolvent q), 4/5 < (r:ℝ) → g r = 0),
      ‖poincareSpectralMultiplier q g (finiteRadialVector ha hq s hn c φ)‖^2 ≤
        (C₀*J^2+C₁*D^2)*(1+L)^2*(1+N/q)*(∑ n ∈ s, ‖c n‖^2) := by
  let R := regularReferenceThreshold+1/2
  have hR : 0 ≤ R := by dsimp only [R]; linarith only [regularReferenceThreshold_ge]
  let lo := principalResolventCoordinate (R+1)
  let mid := principalResolventCoordinate R
  have hlo : 0 < lo := principalResolventCoordinate_pos _
  have hmid : lo < mid := principalResolventCoordinate_unit_lt hR
  have hhi : mid ≤ 4/5 := principalResolventCoordinate_le _
  obtain ⟨C₀,hC₀,hLow⟩ := finite_regular_threshold_norm_sq_of_moment_growth hlo (hmid.trans_le hhi) hA hB
  obtain ⟨C₁,hC₁,hHigh⟩ := finite_regular_high_spectrum_norm_sq_of_moment_decay hA hB
  refine ⟨2*C₀,by positivity,2*C₁,by positivity,?_⟩
  intro w hs J D hJ hD hJM hdec
  intro q hq N hN s hsizes hn c a L ha ha₁ haL hL φ hφ g hg hgs
  let S := spectrum ℝ (poincareResolvent q)
  let e : C(S,ℝ) := ⟨fun r => max 0 (min 1 (((r:ℝ)-lo)/(mid-lo))),
    continuous_const.max (continuous_const.min ((continuous_subtype_val.sub continuous_const).div_const _))⟩
  let g₀ := g*e
  let g₁ := g*(1-e)
  have he0 (r : S) : 0 ≤ e r := le_max_left _ _
  have he1 (r : S) : e r ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have h0val (r : S) (hr : (r:ℝ) ≤ lo) : e r = 0 := by
    change max 0 (min 1 (((r:ℝ)-lo)/(mid-lo))) = 0
    exact max_eq_left ((min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) (sub_nonneg.mpr hmid.le)))
  have h1val (r : S) (hr : mid ≤ (r:ℝ)) : e r = 1 := by
    change max 0 (min 1 (((r:ℝ)-lo)/(mid-lo))) = 1
    have h : 1 ≤ ((r:ℝ)-lo)/(mid-lo) :=
      (le_div_iff₀ (sub_pos.mpr hmid)).2 (by simpa only [one_mul] using sub_le_sub_right hr lo)
    rw [min_eq_left h,max_eq_right zero_le_one]
  have hg₀ (r : S) : |g₀ r| ≤ 1 := by
    change |g r*e r| ≤ 1
    rw [abs_mul,abs_of_nonneg (he0 r)]
    exact mul_le_one₀ (hg r) (he0 r) (he1 r)
  have hg₁ (r : S) : |g₁ r| ≤ 1 := by
    change |g r*(1-e r)| ≤ 1
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (he1 r))]
    exact mul_le_one₀ (hg r) (sub_nonneg.mpr (he1 r)) (sub_le_self _ (he0 r))
  have hs₀ (r : S) (hr : (r:ℝ) ∉ Icc lo (4/5:ℝ)) : g₀ r = 0 := by
    have he : (r:ℝ) < lo ∨ 4/5 < (r:ℝ) := by simpa only [mem_Icc,not_and_or,not_le] using hr
    change g r*e r = 0
    rcases he with hl | hh
    · rw [h0val r hl.le,mul_zero]
    · rw [hgs r hh,zero_mul]
  have hs₁ (r : S) (hr : mid < (r:ℝ)) : g₁ r = 0 := by
    change g r*(1-e r) = 0
    rw [h1val r hr.le,sub_self,mul_zero]
  let v := finiteRadialVector ha hq s hn c φ
  let v₀ := poincareSpectralMultiplier q g₀ v
  let v₁ := poincareSpectralMultiplier q g₁ v
  have hv : poincareSpectralMultiplier q g v = v₀+v₁ := by
    have he : g = g₀+g₁ := by dsimp only [g₀,g₁]; ring
    conv_lhs => rw [he]
    exact cfc_apply_add (poincareResolvent q) (poincareResolvent_properties q).2.1.isSelfAdjoint g₀ g₁ v
  have hL₂ : 1 ≤ (1+L)^2 := one_le_pow₀ (by linarith only [hL])
  let U := (1+N/q)*(∑ n ∈ s, ‖c n‖^2)
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have h₀ : ‖v₀‖^2 ≤ C₀*J^2*(1+L)^2*U := by
    simpa only [U,mul_assoc] using hLow w hs hJ hJM hq hN hsizes hn c ha ha₁ haL hL φ hφ g₀ hg₀ hs₀
  have h₁ : ‖v₁‖^2 ≤ C₁*D^2*(1+L)^2*U := by
    have h := hHigh w hs hD hdec hq hN hsizes hn c ha ha₁ haL hL φ hφ g₁ hg₁ hs₁
    have he : ‖v₁‖^2 ≤ C₁*D^2*U := by simpa only [U,mul_assoc] using h
    exact he.trans (mul_le_mul_of_nonneg_right
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hL₂ (mul_nonneg hC₁ (sq_nonneg D))) hU)
  rw [show finiteRadialVector ha hq s hn c φ = v from rfl,hv]
  calc
    _ ≤ (‖v₀‖+‖v₁‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    _ ≤ 2*(‖v₀‖^2+‖v₁‖^2) := by nlinarith only [sq_nonneg (‖v₀‖-‖v₁‖)]
    _ ≤ 2*(C₀*J^2*(1+L)^2*U+C₁*D^2*(1+L)^2*U) :=
      mul_le_mul_of_nonneg_left (add_le_add h₀ h₁) (by norm_num)
    _ = _ := by dsimp only [U]; ring
set_option maxHeartbeats 650000 in
private theorem finite_regular_spectrum_norm_sq_of_four_derivatives {A A₀ B₀ B : ℝ} (hab : A ≤ B)
    (hA : A < A₀) (hB : B₀ < B) :
    ∃ C ≥ 0, ∀ (w : ℝ → ℝ) (hw : ContDiff ℝ (4:ℕ) w) (hs : ∀ x ∉ Icc A₀ B₀, w x = 0)
      {q : ℕ} (hq : 0 < q) {N : ℝ} (hN : 0 < N)
      {s : Finset ℤ} (hsizes : ∀ n ∈ s, N ≤ (n.natAbs:ℝ) ∧ (n.natAbs:ℝ) ≤ 2*N)
      (hn : ∀ n ∈ s, n ≠ 0) (c : ℤ → ℂ)
      {a L : ℝ} (ha : 0 < a) (ha₁ : a < 1) (haL : a ≤ exp (A-L))
      (hL : 0 ≤ L) (φ : RealRadialTest a) (hφ : ∀ u, φ.toFun u = sqrt u*w (log u+L))
      (g : C(spectrum ℝ (poincareResolvent q),ℝ))
      (hg : ∀ r, |g r| ≤ 1)
      (hgs : ∀ r : spectrum ℝ (poincareResolvent q), 4/5 < (r:ℝ) → g r = 0),
      let J := (∫ x in A..B, |w x|)*(1+max 0 (-A))
      let D := oscillatorProfileMass A B (fun x => (2*π)^2*exp (2*x)) 2 w*
        exp ((2*π)^2*exp (2*max 0 B)/2)
      ‖poincareSpectralMultiplier q g (finiteRadialVector ha hq s hn c φ)‖^2 ≤
        C*(J^2+D^2)*(1+L)^2*(1+N/q)*(∑ n ∈ s, ‖c n‖^2) := by
  obtain ⟨C₀,hC₀,C₁,hC₁,hBound⟩ := finite_regular_spectrum_norm_sq_of_moment_bounds hA hB
  refine ⟨C₀+C₁,add_nonneg hC₀ hC₁,?_⟩
  intro w hw hs q hq N hN s hsizes hn c a L ha ha₁ haL hL φ hφ g hg hgs
  dsimp only
  let J := (∫ x in A..B, |w x|)*(1+max 0 (-A))
  let D := oscillatorProfileMass A B (fun x => (2*π)^2*exp (2*x)) 2 w*
    exp ((2*π)^2*exp (2*max 0 B)/2)
  have hJ : 0 ≤ J := mul_nonneg (intervalIntegral.integral_nonneg hab (fun _ _ => abs_nonneg _))
    (add_nonneg zero_le_one (le_max_left _ _))
  have hD : 0 ≤ D := mul_nonneg (oscillatorProfileMass_nonneg hab _ _ _) (exp_pos _).le
  have hdec := @ordinaryK_log_shifted_moment_decay_of_profileMass A A₀ B₀ B hab hA hB 2 w hw hs
  have h := hBound w hs hJ hD (ordinaryK_log_shifted_moment_growth_of_mass hab hw.continuous)
    hdec hq hN hsizes hn c ha ha₁ haL hL φ hφ g hg hgs
  refine h.trans ?_
  change (C₀*J^2+C₁*D^2)*(1+L)^2*(1+N/q)*(∑ n ∈ s, ‖c n‖^2) ≤
    (C₀+C₁)*(J^2+D^2)*(1+L)^2*(1+N/q)*(∑ n ∈ s, ‖c n‖^2)
  have hC : C₀*J^2+C₁*D^2 ≤ (C₀+C₁)*(J^2+D^2) := by
    nlinarith only [mul_nonneg hC₀ (sq_nonneg D),mul_nonneg hC₁ (sq_nonneg J)]
  gcongr
end
end H1Spectrum
end
/- H1S1SwapSpectralPair -/
section
open Finset Real Set
open scoped InnerProductSpace
namespace H1Spectrum
open H1.ShortC2
noncomputable section
private def logRadialProfileMass (A B : ℝ) (w : ℝ → ℝ) : ℝ :=
  max 1 (max ((∫ x in A..B, |w x|)*(1+max 0 (-A)))
    (oscillatorProfileMass A B (fun x => (2*π)^2*exp (2*x)) 2 w*
      exp ((2*π)^2*exp (2*max 0 B)/2)))
theorem dilate_log_profile {a Y : ℝ} (hY : 0 < Y) (φ : RealRadialTest a)
    (w : ℝ → ℝ) (hφ : ∀ u, φ.toFun u = sqrt u*w (log u)) (u : ℝ) :
    (φ.dilate hY).toFun u = sqrt u*w (log u+log Y) := by
  rw [RealRadialTest.dilate_apply,hφ]
  by_cases hu : 0 < u
  · rw [log_mul hY.ne' hu.ne',add_comm (log Y),sqrt_mul hY.le]
    field_simp [(sqrt_pos.2 hY).ne']
  · have hu₀ := le_of_not_gt hu
    rw [sqrt_eq_zero_of_nonpos hu₀,sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hY.le hu₀)]
    simp
set_option maxHeartbeats 850000 in
private theorem finiteRadial_threshold_left_middle_norm_sq_le {A A₀ B₀ B : ℝ}
    (hab : A ≤ B) (hA : A < A₀) (hB : B₀ < B) :
    ∃ C ≥ 0, ∀ (w : ℝ → ℝ) (hw : ContDiff ℝ (4:ℕ) w) (hs : ∀ x ∉ Icc A₀ B₀, w x = 0)
      {M : ℝ} (hM : logRadialProfileMass A B w ≤ M)
      {q : ℕ} (hq : 0 < q) {P : ℝ} (hP : 0 < P)
      {I : Finset ℤ} (hI : ∀ n ∈ I, P ≤ (n.natAbs:ℝ) ∧ (n.natAbs:ℝ) ≤ 2*P)
      (hn : ∀ n ∈ I, n ≠ 0) (c : ℤ → ℂ)
      {a Y : ℝ} (ha : 0 < a) (ha₁ : a < 1) (haA : a ≤ exp A) (hY : 1 ≤ Y)
      (φ : RealRadialTest a) (hφ : ∀ u, φ.toFun u = sqrt u*w (log u)),
      let hY₀ := zero_lt_one.trans_le hY
      let v := finiteRadialVector (div_pos ha hY₀) hq I hn c (φ.dilate hY₀)
      let S := spectrum ℝ (poincareResolvent q)
      let B := C*(M*(1+log Y))^2*(1+P/q)*(∑ n ∈ I, ‖c n‖^2)
      ∃ δ₀ > 0, ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ →
        ‖poincareSpectralMultiplier q ((thresholdLeft (4/5) δ).restrict S) v‖^2 ≤ B ∧
        ‖poincareSpectralMultiplier q ((thresholdMiddle (4/5) δ).restrict S) v‖^2 ≤ B := by
  obtain ⟨K,hK,hLeft⟩ := finite_regular_spectrum_norm_sq_of_four_derivatives hab hA hB
  obtain ⟨J,hJ,hMiddle⟩ := finite_threshold_middle_norm_sq_of_log_mass hab hA hB
  refine ⟨2*K+J,by positivity,?_⟩
  intro w hw hs M hM q hq P hP I hI hn c a Y ha ha₁ haA hY φ hφ
  dsimp only
  let hY₀ := zero_lt_one.trans_le hY
  have haY₁ : a/Y < 1 := (div_le_self ha.le hY).trans_lt ha₁
  have haL : a/Y ≤ exp (A-log Y) := by
    rw [exp_sub,exp_log hY₀]
    exact div_le_div_of_nonneg_right haA hY₀.le
  let F := (∫ x in A..B, |w x|)*(1+max 0 (-A))
  let D := oscillatorProfileMass A B (fun x => (2*π)^2*exp (2*x)) 2 w*
    exp ((2*π)^2*exp (2*max 0 B)/2)
  have hF : 0 ≤ F := mul_nonneg (intervalIntegral.integral_nonneg hab (fun _ _ => abs_nonneg _))
    (by positivity)
  have hD : 0 ≤ D := mul_nonneg (oscillatorProfileMass_nonneg hab _ _ _) (exp_pos _).le
  have hM₁ : 1 ≤ M := (le_max_left _ _).trans hM
  have hFM : F ≤ M := (le_max_left F D).trans ((le_max_right _ _).trans hM)
  have hDM : D ≤ M := (le_max_right F D).trans ((le_max_right _ _).trans hM)
  let S := spectrum ℝ (poincareResolvent q)
  obtain ⟨δ₀,hδ₀,hMid⟩ := hMiddle w hw.continuous hs hM₁ hFM hq hP hI hn c
    (div_pos ha hY₀) haY₁ haL (log_nonneg hY) (φ.dilate hY₀) (dilate_log_profile hY₀ φ w hφ)
  refine ⟨δ₀,hδ₀,?_⟩
  intro δ hδ hδ'
  constructor
  · let e := (thresholdLeft (4/5) δ).restrict S
    have he₁ (r : S) : |e r| ≤ 1 :=
      (thresholdPartition_properties hδ (r:ℝ)).1
    have he₀ (r : S) (hr : (4/5:ℝ) < (r:ℝ)) : e r = 0 :=
      (thresholdPartition_properties hδ (r:ℝ)).2.2.2.1 hr.le
    refine (hLeft w hw hs hq hP hI hn c (div_pos ha hY₀) haY₁ haL (log_nonneg hY)
      (φ.dilate hY₀) (dilate_log_profile hY₀ φ w hφ) e he₁ he₀).trans ?_
    have hFD : F^2+D^2 ≤ 2*M^2 := by
      linarith only [pow_le_pow_left₀ hF hFM 2,pow_le_pow_left₀ hD hDM 2]
    have h := mul_le_mul_of_nonneg_left hFD hK
    change K*(F^2+D^2)*(1+log Y)^2*(1+P/(q:ℝ))*(∑ n ∈ I, ‖c n‖^2) ≤ _
    rw [mul_pow M]
    have hKN : K*(F^2+D^2) ≤ (2*K+J)*M^2 := by nlinarith only [h,mul_nonneg hJ (sq_nonneg M)]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKN
      (sq_nonneg (1+log Y))) (show 0 ≤ 1+P/(q:ℝ) by positivity))
      (sum_nonneg (fun n _ => sq_nonneg ‖c n‖))).trans_eq ?_
    ring
  · refine (hMid hδ hδ').trans ?_
    rw [mul_pow M]
    have hJK : J ≤ 2*K+J := by linarith
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hJK (sq_nonneg M)) (sq_nonneg (1+log Y)))
      (show 0 ≤ 1+P/(q:ℝ) by positivity)) (sum_nonneg (fun n _ => sq_nonneg ‖c n‖))).trans_eq ?_
    ring
end
end H1Spectrum
end

section
open Filter Finset Real
open scoped ArithmeticFunction.zeta BigOperators Classical Topology FourierTransform ComplexConjugate
open scoped ContDiff
open Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open Function MeasureTheory Set
open scoped MatrixGroups Pointwise Topology InnerProductSpace ComplexConjugate ContDiff
open scoped Interval
open H1.ShortC2 H1Spectrum
open scoped NNReal ENNReal
noncomputable section
private theorem thresholdEnergyGraph (q : ℕ) :
    Submodule.span ℂ {u : PoincareGraph q | ∃ f : ℍ → ℂ,
      (∀ z : ℍ, ContDiffAt ℝ 1 (f ∘ UpperHalfPlane.ofComplex) (z:ℂ)) ∧
      (∀ (g : effectiveGamma0 q) z, f (g • z) = f z) ∧
      ∃ (h : MemLp f 2 (volume.restrict (gamma0PoincareDomain q)))
        (hx : MemLp (scaledDerivative f 1) 2 (volume.restrict (gamma0PoincareDomain q)))
        (hy : MemLp (scaledDerivative f Complex.I) 2 (volume.restrict (gamma0PoincareDomain q))),
          u = WithLp.toLp 2 (h.toLp f,WithLp.toLp 2 (hx.toLp _,hy.toLp _))}
      = poincareGraphCore q := by
  unfold poincareGraphCore
  congr 1
  ext u
  constructor
  · rintro ⟨f,hf,hi,h,hx,hy,rfl⟩
    exact ⟨⟨f,hf,hi,h,hx,hy⟩,rfl⟩
  · rintro ⟨f,rfl⟩
    exact ⟨f.toFun,f.smooth,f.invariant,f.value_mem,f.x_mem,f.y_mem,rfl⟩
private theorem thresholdFiniteRadialSeries (q : ℕ) (hq : 0<q) {a : ℝ}
    (ha : 0<a) (φ : RealRadialTest a) (U : Finset ℤ) (hn : ∀ n∈U,n≠0) (c : ℤ→ℂ)
    (Y : ℝ) (hY : 0<Y) :
    ((finiteRadialVector (div_pos ha hY) hq U hn c (φ.dilate hY)).val : ℍ→ℂ) =ᵐ[
      volume.restrict (gamma0PoincareDomain q)] fun z=>∑' j:effectiveGamma0 q⧸(effectiveTranslation q).range,
      let x:=j.out⁻¹ • z
      ∑ n∈U,c n*(((φ.toFun (Y*(n.natAbs*x.im))/sqrt Y:ℝ):ℂ)*
        Complex.exp (n*(2*Real.pi*Complex.I)*(x.re:ℂ))/((sqrt n.natAbs:ℝ):ℂ)) := by
  have hv := finiteRadialVector_ae (div_pos ha hY) hq U hn c (φ.dilate hY)
  refine hv.trans (Filter.Eventually.of_forall (fun z => ?_))
  simp only [gamma0PoincareSeries,poincareSeries,poincareCosetRep,translationSubgroup,poincareRadialSeed,poincareAmplitude,
    poincarePhase,RealRadialTest.dilate_apply]
  refine tsum_congr (fun j => ?_)
  refine Finset.sum_congr rfl fun n _ => ?_
  (try push_cast) <;> ring!
private theorem logProfileTest {L l u:ℝ} (hL : L<l) (w:ℝ→ℝ)
    (hw : ContDiff ℝ (4:ℕ) w) (hs : ∀ x∉Set.Icc l u,w x=0) :
    let a := min (1/2:ℝ) (exp L)
    ∃ φ:RealRadialTest a,∀ x,φ.toFun x=sqrt x*w (log x) := by
  intro a
  let f (x : ℝ) := sqrt x*w (log x)
  have lower (x : ℝ) (hx : x < exp l) : f x = 0 := by
    by_cases hp : 0 < x
    · have hl : log x < l := (log_lt_iff_lt_exp hp).mpr hx
      change sqrt x*w (log x) = 0
      rw [hs (log x) (fun h => hl.not_ge h.1),mul_zero]
    · change sqrt x*w (log x) = 0
      rw [sqrt_eq_zero_of_nonpos (le_of_not_gt hp),zero_mul]
  have upper (x : ℝ) (hx : exp u < x) : f x = 0 := by
    have hp := (exp_pos u).trans hx
    have hu : u < log x := (lt_log_iff_exp_lt hp).mpr hx
    change sqrt x*w (log x) = 0
    rw [hs (log x) (fun h => hu.not_ge h.2),mul_zero]
  have smooth : ContDiff ℝ 1 f := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hp : 0 < x
    · change ContDiffAt ℝ 1 (fun y : ℝ => sqrt y*w (log y)) x
      have hw₁ : ContDiff ℝ 1 w := hw.of_le (by norm_num)
      fun_prop (disch := solve_by_elim [ne_of_gt])
    · have he : f =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
        filter_upwards [Iio_mem_nhds ((le_of_not_gt hp).trans_lt (exp_pos l))] with y hy
        exact lower y hy
      exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq he
  refine ⟨⟨f,smooth,?_,⟨exp u,upper⟩⟩,fun _ => rfl⟩
  intro x hx
  exact lower x ((hx.trans_le (min_le_right _ _)).trans (exp_lt_exp.mpr hL))
set_option maxHeartbeats 5000000 in
theorem threshold :
  let A:=MulAction.toPermHom (SL(2,ℤ)) ℍ
 let G:ℕ→Subgroup A.range:=fun q=>(CongruenceSubgroup.Gamma0 q).map A.rangeRestrict
 let μ(q:ℕ):Measure ℍ:=volume.restrict (⋃ i:A.range⧸G q,i.out⁻¹•fdo)
 ∀ L l u U:ℝ,L≤U→L<l→u<U→∃ C≥(0:ℝ),
 ∀ (w:ℝ→ℝ),ContDiff ℝ (4:ℕ) w→(∀ x∉Set.Icc l u,w x=0)→let I(f:ℝ→ℝ):=∫ x in L..U,|f x|
 let W(x:ℝ):=(2*π)^2*exp (2*x)
 let K(f:ℝ→ℝ):=I (fun x=>W x*f x)+I (deriv (deriv f))
 ∀ M:ℝ,max 1 (max (I w*(1+max 0 (-L)))
 ((K (fun x=>W x*w x)+K (deriv (deriv w)))*exp ((2*π)^2*exp (2*max 0 U)/2)))≤M→∀ q:ℕ,0<q→∀ (τ:Multiplicative ℤ→*G q),(∀ k,(τ k:A.range)=A.rangeRestrict (ModularGroup.T^k.toAdd))→∀ m:Measure ℍ,m=μ q→let H:=Lp ℂ 2 m
 let X:=WithLp 2 (H×WithLp 2 (H×H))
 let d(f:ℍ→ℂ)(v:ℂ)(z:ℍ):ℂ:=(z.im:ℂ)*fderiv ℝ (f∘ofComplex) z v
 ∀ B:Submodule ℂ X,B=Submodule.span ℂ {u|∃ f:ℍ→ℂ,
 (∀ z:ℍ,ContDiffAt ℝ 1 (f∘ofComplex) (z:ℂ))∧(∀ (γ:G q) z,f (γ•z)=f z)∧∃ (h:MemLp f 2 m)(h₁:MemLp (d f 1) 2 m)(h₂:MemLp (d f Complex.I) 2 m),
 u=WithLp.toLp 2 (h.toLp f,WithLp.toLp 2 (h₁.toLp (d f 1),h₂.toLp (d f Complex.I)))}→let p:X→L[ℂ] H:=WithLp.fstL 2 ℂ _ _
 let Z:=B.map p.toLinearMap
 let E:=B.topologicalClosure
 let S:=Z.topologicalClosure
 ∀ [CompleteSpace E] [CompleteSpace S] [ContinuousFunctionalCalculus ℝ (S→L[ℂ] S) IsSelfAdjoint],
 ∀ (J:E→L[ℂ] S),(∀ x,(J x).val=p x.val)→let T:S→L[ℂ] S:=J.comp (ContinuousLinearMap.adjoint (𝕜:=ℂ) (E:=E) (F:=S) J)
 ∀ hT:IsSelfAdjoint T,
 ∀ (P Y:ℝ),0<P→1≤Y→∀ (J:Finset ℤ)(c:ℤ→ℂ),
 (∀ n∈J,n≠0∧(n.natAbs:ℝ)∈Set.Icc P (2*P))→let f(x:ℝ):=sqrt x*w (log x+log Y)
 let F(z:ℍ):ℂ:=∑' j:G q⧸τ.range,(let x:=j.out⁻¹•z; ∑ n∈J,c n*((f (n.natAbs*x.im):ℂ)*Complex.exp (n*(2*π*Complex.I)*(x.re:ℂ))/((sqrt n.natAbs:ℝ):ℂ)))
 ∀ (v:S),(v.val:ℍ→ℂ)=ᵐ[m] F→let B:=C*(M*(1+log Y))^2*(1+P/q)*(∑ n∈J,‖c n‖^2)
 ∃ d>0,∀ δ∈Set.Ioc 0 d,∀ g h:C(spectrum ℝ T,ℝ),
 (∀ r:spectrum ℝ T,let a:ℝ:=r;let b:=max 0 (min 1 ((4/5-a)/δ))
 g r=sqrt b∧h r=sqrt (1-(b+max 0 (min 1 ((a-4/5)/δ)))))→‖cfcHom hT g v‖^2≤B∧‖cfcHom hT h v‖^2≤B := by
  intro A G μ L l u U hLU hl hu
  obtain ⟨C,hC,h⟩ := finiteRadial_threshold_left_middle_norm_sq_le hLU hl hu
  refine ⟨C,hC,?_⟩
  intro w hw hs ι W K M hM q hq τ hτ m hm
  subst m
  intro H X d B hB p Z E S hE hS hCFC J hJ T hT
  intro P Y hP hY I c hI f F v hv V
  have heτ : τ = effectiveTranslation q := by
    apply MonoidHom.ext
    intro k
    apply Subtype.ext
    exact hτ k
  subst τ
  have heB : B = poincareGraphCore q := hB.trans (thresholdEnergyGraph q)
  clear hB
  subst B
  have heJ : J = energyGraphProjection (poincareValueProjection q) (poincareGraphCore q) := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    exact hJ x
  subst J
  let a := min (1/2:ℝ) (exp L)
  have ha : 0<a := lt_min (by norm_num) (exp_pos _)
  have ha₁ : a<1 := (min_le_left _ _).trans_lt (by norm_num)
  have haL : a≤exp L := min_le_right _ _
  obtain ⟨φ,hφ⟩ := logProfileTest hl w hw hs
  let hY₀ := zero_lt_one.trans_le hY
  let hn : ∀ n∈I,n≠0 := fun n hn => (hI n hn).1
  have hv' := thresholdFiniteRadialSeries q hq ha φ I hn c Y hY₀
  simp only [← RealRadialTest.dilate_apply φ hY₀,dilate_log_profile hY₀ φ w hφ] at hv'
  have heV : v = finiteRadialVector (div_pos ha hY₀) hq I hn c (φ.dilate hY₀) := by
    apply Subtype.ext
    apply Lp.ext
    exact hv.trans hv'.symm
  subst v
  obtain ⟨δ₀,hδ₀,hBound⟩ := h w hw hs hM hq hP (fun n hn => (hI n hn).2)
    hn c ha ha₁ haL hY φ hφ
  refine ⟨δ₀,hδ₀,?_⟩
  intro δ hδ g j hj
  have hval (r : spectrum ℝ (poincareResolvent q)) :=
    show -(r:ℝ) - -(4/5:ℝ) = 4/5-(r:ℝ) by ring
  have eg : g = (thresholdLeft (4/5) δ).restrict _ := by
    ext r
    refine (hj r).1.trans ?_
    change _ = sqrt (max 0 (min 1 ((-(r:ℝ) - -(4/5:ℝ))/δ)))
    rw [hval r]
  have ej : j = (thresholdMiddle (4/5) δ).restrict _ := by
    ext r
    refine (hj r).2.trans ?_
    change _ = sqrt (1-(max 0 (min 1 ((-(r:ℝ) - -(4/5:ℝ))/δ))+
      max 0 (min 1 (((r:ℝ)-4/5)/δ))))
    rw [hval r]
  subst g
  subst j
  exact hBound hδ.1 hδ.2
end

end
end MeasuredThresholdCore
/- Adapted from Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0). -/
/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

/-- Exact local proof of the direct parent hypothesis. -/
theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 :=
  MeasuredThresholdCore.threshold
