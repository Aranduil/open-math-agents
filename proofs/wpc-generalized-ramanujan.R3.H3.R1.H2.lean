import OMAReductions.R_wpc_generalized_ramanujan_R3_H3_R1
import Mathlib

/-!
# Projective coefficients over one determinant annulus

Credit to @mjkang-estrella (Codex, gpt-6.3-astra).
The following three lemmas on open images, Haar measure and nth powers
are adapted from constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451
(licensed under Apache 2.0), Results/Clauses/AutomorphicForms/Eigenforms/
IntegrabilityModuloCentre.lean, lines 10–53 and 86–103.
The projective integrability definition is from Eigenforms/Defs.lean.
The proof of finite residue fields is adapted from the same source,
AutomorphicForms/GeneralLinear/Proofs/FinitePlaces/ResidueField.lean,
lines 5–78 and 84–85.
-/
open MeasureTheory Matrix Topology Filter
open scoped Pointwise ENNReal

namespace MainClauses.ArithmeticGeometry.Eigen

section Abstract

variable {S P : Type} [Group S] [TopologicalSpace S] [IsTopologicalGroup S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [LocallyCompactSpace P]
  [SecondCountableTopology P] [T2Space P] [MeasurableSpace P] [BorelSpace P]

theorem haar_map (q : S →* P) (hq : Continuous q) (hs : Function.Surjective q)
    (hk : IsCompact (q.ker : Set S)) (μ : Measure S) [μ.IsHaarMeasure] : (μ.map q).IsHaarMeasure := by
  have ho : IsOpenMap q := q.isOpenMap_of_sigmaCompact hs hq
  have : IsLocallyFiniteMeasure (μ.map q) := ⟨fun y => by
    obtain ⟨s, rfl⟩ := hs y
    obtain ⟨C, hC, hsC⟩ := exists_compact_mem_nhds s
    refine ⟨q '' C, ho.image_mem_nhds hsC, ?_⟩
    rw [Measure.map_apply hq.measurable (hC.image hq).measurableSet]
    refine lt_of_le_of_lt (measure_mono ?_) (hC.mul hk).measure_lt_top
    rintro x ⟨y, hy, hxy⟩
    exact ⟨y, hy, y⁻¹ * x, by simp [MonoidHom.mem_ker, hxy], by simp⟩⟩
  have := hq.isOpenPosMeasure_map (μ := μ) hs
  have : (μ.map q).IsMulLeftInvariant := isMulLeftInvariant_map (q : S →ₙ* P) hq.measurable hs
  exact {}

theorem map_eq_restrict (q : S →* P) (hq : Continuous q) (ho : IsOpen (q.range : Set P))
    (hk : IsCompact (q.ker : Set S)) (μ : Measure S) [μ.IsHaarMeasure] (ν : Measure P) [ν.IsHaarMeasure] :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ μ.map q = c • ν.restrict q.range := by
  have he : IsOpenEmbedding q.range.subtype := ho.isOpenEmbedding_subtypeVal
  have : LocallyCompactSpace q.range := he.locallyCompactSpace
  have : SecondCountableTopology q.range := he.isEmbedding.secondCountableTopology
  have hq' : Continuous q.rangeRestrict := hq.subtype_mk _
  have h1 := haar_map q.rangeRestrict hq' q.rangeRestrict_surjective
    (by rwa [MonoidHom.ker_rangeRestrict]) μ
  have h2 : (ν.comap q.range.subtype).IsHaarMeasure :=
    Measure.IsHaarMeasure.comap (mH := inferInstance) ν he
  have h3 := Measure.isMulLeftInvariant_eq_smul (μ.map q.rangeRestrict) (ν.comap q.range.subtype)
  have h4 := Measure.haarScalarFactor_pos_of_isHaarMeasure (μ.map q.rangeRestrict) (ν.comap q.range.subtype)
  generalize Measure.haarScalarFactor (μ.map q.rangeRestrict) (ν.comap q.range.subtype) = c at h3 h4
  refine ⟨c, by simpa using h4.ne', ENNReal.coe_ne_top, ?_⟩
  have h5 : μ.map q = (μ.map q.rangeRestrict).map q.range.subtype := by
    rw [Measure.map_map he.continuous.measurable hq'.measurable]; rfl
  have h6 : Set.range q.range.subtype = q.range := Subtype.range_coe
  rw [h5, h3, Measure.map_smul, he.measurableEmbedding.map_comap, h6]
  · rfl

end Abstract

section Powers

variable {F : Type} [NontriviallyNormedField F] [ProperSpace F] [CharZero F] {n : ℕ}

theorem isOpen_powers (hn : 0 < n) : IsOpen ((powMonoidHom n : Fˣ →* Fˣ).range : Set Fˣ) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  have h := (hasStrictDerivAt_pow n (1 : F)).map_nhds_eq (by simpa using hn.ne')
  have h2 : Set.range (fun x : F => x ^ n) ∈ 𝓝 ((1 : Fˣ) : F) := by
    have := range_mem_map (f := 𝓝 (1 : F)) (m := fun x : F => x ^ n)
    rw [h] at this
    simpa using this
  filter_upwards [Units.continuous_val.continuousAt.preimage_mem_nhds h2] with u hu
  obtain ⟨x, hx⟩ := hu
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact u.ne_zero (by simpa [hn.ne'] using hx.symm)
  exact ⟨Units.mk0 x hx0, Units.ext (by simpa using hx)⟩

end Powers
variable {F : Type} [Field F] [TopologicalSpace F] {n : ℕ}

variable (F n) in
abbrev PGL : Type := GL (Fin n) F ⧸ Subgroup.center (GL (Fin n) F)

def IsAlmostSquareIntegrable (c : GL (Fin n) F → ℂ) : Prop :=
  letI : MeasurableSpace (PGL F n) := borel _
  (∃ ν : Measure (PGL F n), ν.IsHaarMeasure) ∧ ∃ a : PGL F n → ℝ, (∀ g : GL (Fin n) F, a g = ‖c g‖) ∧
    ∀ ν : Measure (PGL F n), ν.IsHaarMeasure → ∀ p : ℝ, 2 < p → MemLp a (ENNReal.ofReal p) ν
end MainClauses.ArithmeticGeometry.Eigen
open NumberField IsDedekindDomain Filter
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.CompletedIntegersResidueField

variable {k : Type} [Field k] [NumberField k] (v : HeightOneSpectrum (𝓞 k))

theorem res_zero (x : v.adicCompletionIntegers k) :
    IsLocalRing.residue _ x = 0 ↔ Valued.v (x : v.adicCompletion k) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
  have h := x.2
  rw [HeightOneSpectrum.mem_adicCompletionIntegers] at h
  exact ⟨fun h' => lt_of_le_of_ne h h', fun h' => h'.ne⟩

theorem val_coe (y : k) : Valued.v (algebraMap k (v.adicCompletion k) y) = v.valuation k y :=
  HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v y

theorem approx (x : v.adicCompletionIntegers k) : ∃ r : 𝓞 k,
    Valued.v ((x : v.adicCompletion k) - algebraMap k (v.adicCompletion k) (r : k)) < 1 := by
  have ho : IsOpen {z : v.adicCompletion k | Valued.v (z - x) < 1} := by
    have h1 := Valued.isOpen_ball (v.adicCompletion k) 1
    simp only [Valuation.restrict_lt_one_iff] at h1
    exact h1.preimage (continuous_sub_right _)
  obtain ⟨y, hy⟩ := (HeightOneSpectrum.denseRange_algebraMap k v).exists_mem_open ho ⟨x, by simp⟩
  simp only [Set.mem_ofPred_eq] at hy
  have hx1 : Valued.v (x : v.adicCompletion k) ≤ 1 := by
    have h := x.2; rwa [HeightOneSpectrum.mem_adicCompletionIntegers] at h
  have hy1 : v.valuation k y ≤ 1 := by
    rw [← val_coe]
    calc Valued.v (algebraMap k (v.adicCompletion k) y)
        = Valued.v ((algebraMap k (v.adicCompletion k) y - x) + x) := by rw [sub_add_cancel]
      _ ≤ max (Valued.v (algebraMap k (v.adicCompletion k) y - x)) (Valued.v (x : v.adicCompletion k)) :=
          Valuation.map_add _ _ _
      _ ≤ 1 := max_le hy.le hx1
  obtain ⟨n, d, hnd⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer v y hy1
  obtain ⟨e, i, hi, hei⟩ := (v.isMaximal).exists_inv d.2
  refine ⟨n * e, ?_⟩
  have hyr : y - ((n * e : 𝓞 k) : k) = y * ((i : 𝓞 k) : k) := by
    have : ((i : 𝓞 k) : k) = 1 - (e : k) * ((d : 𝓞 k) : k) := by
      rw [eq_sub_iff_add_eq, add_comm]; exact_mod_cast hei
    have h2 : y * ((d : 𝓞 k) : k) = ((n : 𝓞 k) : k) := hnd
    rw [this]; push_cast; linear_combination ((e : 𝓞 k) : k) * h2
  have hvi : v.valuation k ((i : 𝓞 k) : k) < 1 := (HeightOneSpectrum.valuation_lt_one_iff_mem v i).mpr hi
  have hv2 : Valued.v (algebraMap k (v.adicCompletion k) y - algebraMap k (v.adicCompletion k) ((n * e : 𝓞 k) : k)) < 1 := by
    rw [← map_sub, val_coe, hyr, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hy1) hvi
  calc Valued.v ((x : v.adicCompletion k) - algebraMap k (v.adicCompletion k) ((n * e : 𝓞 k) : k))
      = Valued.v (-(algebraMap k (v.adicCompletion k) y - x) + (algebraMap k (v.adicCompletion k) y -
          algebraMap k (v.adicCompletion k) ((n * e : 𝓞 k) : k))) := by congr 1; ring
    _ ≤ max _ _ := Valuation.map_add _ _ _
    _ < 1 := max_lt (by rwa [Valuation.map_neg]) hv2

def ιr : 𝓞 k →+* IsLocalRing.ResidueField (v.adicCompletionIntegers k) :=
  (IsLocalRing.residue _).comp (algebraMap (𝓞 k) (v.adicCompletionIntegers k))

theorem ιr_surj : Function.Surjective (ιr v) := by
  intro ξ
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective ξ
  obtain ⟨r, hr⟩ := approx v x
  refine ⟨r, ?_⟩
  rw [ιr, RingHom.comp_apply, eq_comm, ← sub_eq_zero, ← map_sub, res_zero]
  exact hr

theorem ιr_ker : RingHom.ker (ιr v) = v.asIdeal := by
  ext r
  rw [RingHom.mem_ker, ιr, RingHom.comp_apply, res_zero]
  change Valued.v (algebraMap k (v.adicCompletion k) (r : k)) < 1 ↔ _
  rw [val_coe]
  exact HeightOneSpectrum.valuation_lt_one_iff_mem v r

def resEquiv : (𝓞 k ⧸ v.asIdeal) ≃+* IsLocalRing.ResidueField (v.adicCompletionIntegers k) :=
  (Ideal.quotEquivOfEq (ιr_ker v).symm).trans (RingHom.quotientKerEquivOfSurjective (ιr_surj v))
instance fin_res : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers k)) :=
  Finite.of_equiv _ (resEquiv v).toEquiv
end GeneralLinearForms.Proofs₂.CompletedIntegersResidueField
end

/-!
# Continuity of the scaling character of an additive Haar measure

Outer regularity on a compact neighborhood gives an upper bound
locally. Applying the same argument at the inverse gives the lower bound.
-/
noncomputable section
namespace RamanujanTransfer
open Set Filter Topology MeasureTheory Measure
open scoped Pointwise NNReal ENNReal

variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [LocallyCompactSpace A] [DistribMulAction G A] [ContinuousSMul G A]

omit [IsTopologicalGroup G] in
theorem haar_upper {g : G} {b : ℝ≥0} (h : distribHaarChar A g < b) :
    ∀ᶠ k in 𝓝 g, distribHaarChar A k < b := by
  let := borel A
  have : BorelSpace A := ⟨rfl⟩
  let μ := (Measure.addHaar : Measure A)
  obtain ⟨C,cp,nh⟩ := exists_compact_mem_nhds (0 : A)
  have pos : μ C ≠ 0 := (μ.measure_pos_of_mem_nhds nh).ne'
  have fin : μ C ≠ ∞ := cp.measure_lt_top.ne
  have bound : μ (g • C) < b * μ C := by
    rw [← distribHaarChar_mul]
    exact ENNReal.mul_lt_mul_left pos fin (ENNReal.coe_lt_coe.mpr h)
  obtain ⟨O,incl,op,small⟩ := Set.exists_isOpen_lt_of_lt _ _ bound
  have hsub : ({g} : Set G) ×ˢ C ⊆ (fun p : G × A => p.1 • p.2) ⁻¹' O := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    obtain rfl : x = g := hx
    exact incl (smul_mem_smul_set hy)
  obtain ⟨U,V,ou,_,ug,vc,sub⟩ := generalized_tube_lemma isCompact_singleton cp
    (op.preimage (continuous_fst.smul continuous_snd)) hsub
  filter_upwards [ou.mem_nhds (ug (mem_singleton g))] with k hk
  have inside : k • C ⊆ O := smul_set_subset_iff.mpr fun y hy => sub (show (k,y) ∈ U ×ˢ V from ⟨hk,vc hy⟩)
  by_contra! hb
  have le := mul_le_mul_left (ENNReal.coe_le_coe.mpr hb) (μ C)
  rw [distribHaarChar_mul] at le
  exact small.not_ge (le.trans (measure_mono inside))

theorem continuous_haar_character :
    Continuous (distribHaarChar A : G →* ℝ≥0) := by
  refine continuous_iff_continuousAt.mpr fun g => tendsto_order.mpr ⟨?_,fun _ h => haar_upper h⟩
  intro b hb
  by_cases z : b = 0
  · exact .of_forall fun k => z ▸ distribHaarChar_pos
  have pos := pos_of_ne_zero z
  have flip (x : G) : distribHaarChar A x⁻¹ = (distribHaarChar A x)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul,inv_mul_cancel,map_one]
  have inv : distribHaarChar A g⁻¹ < b⁻¹ := by
    rw [flip]
    exact (inv_lt_inv₀ distribHaarChar_pos pos).mpr hb
  filter_upwards [(continuousAt_inv (x := g)).eventually (haar_upper inv)] with k hk
  change distribHaarChar A k⁻¹ < b⁻¹ at hk
  rw [flip] at hk
  exact (inv_lt_inv₀ distribHaarChar_pos pos).mp hk

end RamanujanTransfer
end

/-!
# Positive characters of GL vanish on SL

In the diagonal and elementary generators each matrix is conjugate in
GL to its inverse. The argument works over an arbitrary field.
-/
noncomputable section
namespace RamanujanTransfer
open Matrix
open scoped NNReal Matrix
variable {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι]

theorem trivial_of_flip (χ : GL ι F →* ℝ≥0) (a b : GL ι F) (h : a * b * a = b) :
    χ a = 1 := by
  have e : χ a ^ 2 * χ b = 1 * χ b := by
    have t := congrArg χ h
    rw [map_mul,map_mul] at t
    rw [one_mul]
    exact (show χ a ^ 2 * χ b = χ a * χ b * χ a by ring).trans t
  have hb : χ b ≠ 0 := ((Group.isUnit b).map χ).ne_zero
  exact pow_left_injective (by decide : (2 : ℕ) ≠ 0) ((mul_right_cancel₀ hb e).trans (one_pow _).symm)

theorem diag_trivial (χ : GL ι F →* ℝ≥0) (i j : ι) (h : i ≠ j) {c : F} (hc : c ≠ 0) :
    χ (SpecialLinearGroup.toGL (SpecialLinearGroup.diag2n h c hc)) = 1 := by
  let P : Matrix ι ι F := fun k l => if Equiv.swap i j k = l then 1 else 0
  have inv : P * P = 1 := by
    ext k l
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single (Equiv.swap i j k)]
    · simp [P,Matrix.one_apply]
    · intro t _ ht
      simp [P,Ne.symm ht]
    · simp
  apply trivial_of_flip χ _ (⟨P,P,inv,inv⟩ : GL ι F)
  apply Units.ext
  let d (k : ι) := if k = i then c else if k = j then c⁻¹ else 1
  change diagonal d * P * diagonal d = P
  ext k l
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases e : Equiv.swap i j k = l
  · subst l
    by_cases x : k = i
    · subst k
      simp [P,d,h.symm,hc]
    by_cases y : k = j
    · subst k
      simp [P,d,h.symm,hc]
    simp [P,d,x,y,Equiv.swap_apply_of_ne_of_ne x y]
  · simp [P,e]

theorem transvection_trivial (χ : GL ι F →* ℝ≥0) (i j : ι) (h : i ≠ j) (c : F) :
    χ (SpecialLinearGroup.toGL (SpecialLinearGroup.transvection h c)) = 1 := by
  let d (k : ι) : F := if k = i then -1 else 1
  have inv : diagonal d * diagonal d = 1 := by
    rw [diagonal_mul_diagonal]
    ext k l
    by_cases x : k = i <;> simp [d,x,diagonal_apply,Matrix.one_apply]
  let b : GL ι F := ⟨diagonal d,diagonal d,inv,inv⟩
  apply trivial_of_flip χ _ b
  rw [mul_assoc,← eq_inv_mul_iff_mul_eq,← map_inv,SpecialLinearGroup.transvection_inv]
  apply Units.ext
  change diagonal d * (1 + Matrix.single i j c) = (1 + Matrix.single i j (-c)) * diagonal d
  rw [mul_add,add_mul,mul_one,one_mul]
  congr 1
  ext k l
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases a : i = k
  · subst k
    by_cases e : j = l
    · subst l
      simp [Ne.symm h,d]
    simp [e]
  simp [a]

theorem sl_trivial (χ : GL ι F →* ℝ≥0) (x : SpecialLinearGroup ι F) :
    χ (SpecialLinearGroup.toGL x) = 1 := by
  rcases subsingleton_or_nontrivial ι with sub|non
  · rw [Subsingleton.elim x 1,map_one,map_one]
  exact SpecialLinearGroup.diagonal_transvection_induction'
    (fun a => χ (SpecialLinearGroup.toGL a) = 1) x (diag_trivial χ) (transvection_trivial χ)
    (fun a b ha hb => by rw [map_mul,map_mul,ha,hb,mul_one])

theorem determinant_power (χ : GL ι F →* ℝ≥0) (g : GL ι F) :
    χ g ^ Fintype.card ι = χ (GeneralLinearGroup.scalar ι (GeneralLinearGroup.det g)) := by
  let h := g ^ Fintype.card ι * (GeneralLinearGroup.scalar ι (GeneralLinearGroup.det g))⁻¹
  have hd : GeneralLinearGroup.det h = 1 := by
    unfold h
    rw [map_mul,map_pow,map_inv,GeneralLinearGroup.det_scalar,mul_inv_cancel]
  have hh : χ h = 1 := by
    let x : SpecialLinearGroup ι F := ⟨h.1,congrArg Units.val hd⟩
    exact (congrArg χ (show h = SpecialLinearGroup.toGL x by apply Units.ext; rfl)).trans
      (sl_trivial χ x)
  have eq := congrArg (fun z => z * χ (GeneralLinearGroup.scalar ι (GeneralLinearGroup.det g))) hh
  dsimp only [h] at eq
  rw [← map_mul,inv_mul_cancel_right,map_pow,one_mul] at eq
  exact eq

end RamanujanTransfer
end

/-!
# Converting additive Haar to group Haar on the open unit group

This calculation generalizes the density argument of
SteinbergRankThree.Analysis.Standard.exists_density in
constantterm/gln (Apache-2.0), GaussianModel/SteinbergRankThree/Automorphic/
GodementJacquet/LocalHaar.lean. Here the character need not have a
known formula in terms of a normalized absolute value.
-/
noncomputable section
namespace RamanujanTransfer
open Set Filter Topology MeasureTheory Measure
open scoped Pointwise NNReal ENNReal

variable {A : Type} [Ring A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [T2Space A] [MeasurableSpace A] [BorelSpace A]
  [MeasurableSpace Aˣ] [BorelSpace Aˣ]

omit [T2Space A] in
theorem units_scaling (e : IsOpenEmbedding (Units.val : Aˣ → A)) (μ : Measure A)
    [μ.IsAddHaarMeasure] [μ.Regular] (g : Aˣ) :
    (μ.comap Units.val).map (g * ·) = distribHaarChar A g⁻¹ • μ.comap Units.val := by
  have m := e.measurableEmbedding
  ext s h
  rw [map_apply (measurable_const_mul g) h, Measure.smul_apply, m.comap_apply, m.comap_apply,
    ENNReal.smul_def,smul_eq_mul,distribHaarChar_mul,← image_mul_left',← image_smul,
    image_image,image_image]
  rfl

theorem relative_density [SecondCountableTopology Aˣ] (e : IsOpenEmbedding (Units.val : Aˣ → A))
    (μ : Measure A) [μ.IsAddHaarMeasure] [μ.Regular] (ρ : Measure Aˣ) [ρ.IsHaarMeasure] :
    ∃ c : ℝ≥0, μ.comap Units.val = c • ρ.withDensity (fun x : Aˣ => distribHaarChar A x) := by
  have : LocallyCompactSpace Aˣ := e.locallyCompactSpace
  let ν := μ.comap Units.val
  have : IsFiniteMeasureOnCompacts ν :=
    .comap' _ e.continuous e.measurableEmbedding
  let w (x : Aˣ) := distribHaarChar A x⁻¹
  have cw : Continuous w := continuous_haar_character.comp continuous_inv
  let δ := ν.withDensity fun x => w x
  have : IsLocallyFiniteMeasure δ := .withDensity_coe cw
  have left : δ.IsMulLeftInvariant := by
    refine (forall_measure_preimage_mul_iff δ).mp fun g s hs => ?_
    rw [withDensity_apply _ hs,withDensity_apply _ (measurable_const_mul g hs)]
    have eq := setLIntegral_map (μ := ν) hs
      (cw.const_mul (distribHaarChar A g)).measurable.coe_nnreal_ennreal (measurable_const_mul g)
    have scaled : ν.map (g * ·) = w g • ν := units_scaling e μ g
    rw [scaled, restrict_smul, lintegral_smul_measure, ENNReal.smul_def,smul_eq_mul,
      ← lintegral_const_mul' _ _ ENNReal.coe_ne_top] at eq
    convert eq.symm using 3
    · congr 1
      simp [w]
      rw [mul_left_comm,mul_inv_cancel₀ distribHaarChar_pos.ne',mul_one]
    · rw [← ENNReal.coe_mul]
      congr 1
      rw [← mul_assoc,show w g * distribHaarChar A g = 1 by
        unfold w; rw [← map_mul,inv_mul_cancel,map_one],one_mul]
  refine ⟨haarScalarFactor δ ρ,?_⟩
  have meas := (continuous_haar_character (G := Aˣ) (A := A)).measurable.coe_nnreal_ennreal
  rw [ENNReal.smul_def,← withDensity_smul_measure,← ENNReal.smul_def,
    ← isMulLeftInvariant_eq_smul, ← withDensity_mul _ cw.measurable.coe_nnreal_ennreal meas]
  convert withDensity_one.symm
  ext x
  simp only [Pi.mul_apply,← ENNReal.coe_mul,Pi.one_apply,ENNReal.coe_eq_one]
  unfold w; rw [← map_mul,inv_mul_cancel,map_one]

end RamanujanTransfer
end

/-!
# Keeping the determinant when passing to the projective group

The map GL → PGL × Fˣ has open image and finite kernel. This lets
us use Haar measure on a *compact range of determinants* without
choosing a measurable section of PGL. The openness of the nth powers
is the local-field input from GLN.
-/

noncomputable section
namespace RamanujanTransfer
open Matrix Set Topology Filter MeasureTheory Measure
open MainClauses.ArithmeticGeometry.Eigen
open scoped Matrix Pointwise ENNReal

variable {F : Type} [NontriviallyNormedField F] {n : ℕ}

abbrev LocalGroup (F : Type) [Field F] (n : ℕ) := GL (Fin n) F

def piDet : LocalGroup F n →* PGL F n × Fˣ :=
  (QuotientGroup.mk' (Subgroup.center _)).prod GeneralLinearGroup.det

theorem continuous_piDet : Continuous (piDet (F := F) (n := n)) :=
  continuous_quotient_mk'.prodMk GeneralLinearGroup.continuous_det

theorem kernel_piDet (hn : 0 < n) :
    IsCompact ((piDet (F := F) (n := n)).ker : Set (LocalGroup F n)) := by
  have : NeZero n := ⟨hn.ne'⟩
  have : Finite (rootsOfUnity n F : Set Fˣ) := inferInstanceAs (Finite (rootsOfUnity n F))
  refine Set.Finite.isCompact (Set.Finite.subset
    ((Set.toFinite (rootsOfUnity n F : Set Fˣ)).image (GeneralLinearGroup.scalar (Fin n))) ?_)
  intro g hg
  have p : piDet g = 1 := hg
  have m : g ∈ Subgroup.center (LocalGroup F n) := (QuotientGroup.eq_one_iff _).mp (congrArg Prod.fst p)
  rw [GeneralLinearGroup.center_eq_range_scalar] at m
  obtain ⟨t,rfl⟩ := m
  refine ⟨t,(mem_rootsOfUnity n t).mpr ?_,rfl⟩
  have h : GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin n) t) = 1 := congrArg Prod.snd p
  rwa [GeneralLinearGroup.det_scalar,Fintype.card_fin] at h

theorem open_piDet [ProperSpace F] [CharZero F] (hn : 0 < n) :
    IsOpen ((piDet (F := F) (n := n)).range : Set (PGL F n × Fˣ)) := by
  let π := QuotientGroup.mk' (Subgroup.center (LocalGroup F n))
  let q := Prod.map π (id : Fˣ → Fˣ)
  have op : IsOpenMap q := QuotientGroup.isOpenMap_coe.prodMap (fun _ h => by simpa)
  have c : Continuous (fun p : LocalGroup F n × Fˣ => p.2 / GeneralLinearGroup.det p.1) :=
    by simp only [div_eq_mul_inv]; exact continuous_snd.mul (GeneralLinearGroup.continuous_det.comp continuous_fst).inv
  let U := {p : LocalGroup F n × Fˣ | p.2 / GeneralLinearGroup.det p.1 ∈
    (powMonoidHom n : Fˣ →* Fˣ).range}
  have ou : IsOpen U := (isOpen_powers hn).preimage c
  have e : (1 : LocalGroup F n × Fˣ) ∈ U :=
    ⟨1, by change (1 : Fˣ) ^ n = 1 / GeneralLinearGroup.det (1 : LocalGroup F n); simp⟩
  apply Subgroup.isOpen_of_mem_nhds _ (g := q 1)
  refine mem_of_superset ((op U ou).mem_nhds (mem_image_of_mem q e)) ?_
  rintro _ ⟨⟨g,t⟩,⟨z,hz⟩,rfl⟩
  have sc : π (GeneralLinearGroup.scalar (Fin n) z) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (by
      rw [GeneralLinearGroup.center_eq_range_scalar]
      exact ⟨z,rfl⟩)
  refine ⟨GeneralLinearGroup.scalar (Fin n) z * g,Prod.ext ?_ ?_⟩
  · change π (_ * g) = π g
    rw [map_mul,sc,one_mul]
  · change GeneralLinearGroup.det (_ * g) = t
    change z ^ n = t / GeneralLinearGroup.det g at hz
    rw [map_mul,GeneralLinearGroup.det_scalar,Fintype.card_fin,hz,div_mul_cancel]

end RamanujanTransfer
end

/-!
# Integrating a projective coefficient in a determinant window

The discarded part of PGL × Fˣ is harmless for this one-sided result.
No index computation or measurable choice of roots of a determinant is
needed.
-/
noncomputable section
namespace RamanujanTransfer
open Matrix Set Topology Filter MeasureTheory Measure
open MainClauses.ArithmeticGeometry.Eigen
open scoped Matrix Pointwise ENNReal

variable {F : Type} [NontriviallyNormedField F] [ProperSpace F] [CharZero F] {n : ℕ}

theorem pull_product {G H J : Type} [Group G] [Group H] [Group J]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [SecondCountableTopology H] [T2Space H]
    [TopologicalSpace J] [IsTopologicalGroup J] [LocallyCompactSpace J] [SecondCountableTopology J] [T2Space J]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H] [MeasurableSpace J] [BorelSpace J]
    (q : G →* H × J) (hq : Continuous q) (ho : IsOpen (q.range : Set (H × J)))
    (hk : IsCompact (q.ker : Set G)) (ρ : Measure G) [ρ.IsHaarMeasure]
    (ν : Measure H) [ν.IsHaarMeasure] (ξ : Measure J) [ξ.IsHaarMeasure]
    {a : H → ℝ} {p : ℝ≥0∞} (ha : MemLp a p ν) {D : Set J} (hd : IsCompact D) :
    MemLp (fun g => a (q g).1) p (ρ.restrict {g | (q g).2 ∈ D}) := by
  have : IsFiniteMeasure (ξ.restrict D) := isFiniteMeasure_restrict.mpr hd.measure_lt_top.ne
  let U := (Set.univ : Set H) ×ˢ D
  have hU : MeasurableSet U := MeasurableSet.univ.prod hd.measurableSet
  have test : MemLp (fun x : H × J => a x.1) p ((ν.prod ξ).restrict U) := by
    unfold U
    rw [← Measure.prod_restrict,Measure.restrict_univ]
    exact ha.comp_fst _
  obtain ⟨c,-,hc,eq⟩ := map_eq_restrict q hq ho hk ρ (ν.prod ξ)
  have pulled : MemLp (fun x : H × J => a x.1) p ((ρ.map q).restrict U) := by
    rw [eq,Measure.restrict_smul]
    exact (test.mono_measure (Measure.restrict_mono_measure Measure.restrict_le_self _)).smul_measure hc
  rw [Measure.restrict_map hq.measurable hU] at pulled
  have e : q ⁻¹' U = {g | (q g).2 ∈ D} := by ext; simp [U]
  rw [e] at pulled
  exact pulled.comp_of_map hq.measurable.aemeasurable

theorem projective_window (hn : 0 < n)
    [MeasurableSpace (LocalGroup F n)] [BorelSpace (LocalGroup F n)]
    [MeasurableSpace (PGL F n)] [BorelSpace (PGL F n)]
    (ρ : Measure (LocalGroup F n)) [ρ.IsHaarMeasure] (ν : Measure (PGL F n)) [ν.IsHaarMeasure]
    {a : PGL F n → ℝ} {p : ℝ≥0∞} (ha : MemLp a p ν) {D : Set Fˣ} (hd : IsCompact D) :
    MemLp (fun g : LocalGroup F n => a g) p (ρ.restrict {g | GeneralLinearGroup.det g ∈ D}) := by
  have : LocallyCompactSpace (Matrix (Fin n) (Fin n) F) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → F))
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) F) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → F))
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) F)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  have : SecondCountableTopology (LocalGroup F n) := Units.isEmbedding_embedProduct.secondCountableTopology
  have : IsClosed (Subgroup.center (GL (Fin n) F) : Set (GL (Fin n) F)) := by
    rw [Subgroup.coe_center,← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have : SecondCountableTopology Fᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  have : SecondCountableTopology Fˣ := Units.isEmbedding_embedProduct.secondCountableTopology
  let := borel Fˣ
  have : BorelSpace Fˣ := ⟨rfl⟩
  exact pull_product piDet continuous_piDet (open_piDet hn) (kernel_piDet hn) ρ ν Measure.haar ha hd

end RamanujanTransfer
end

/-!
# Projective integrability implies additive integrability on matrix slabs

Any compact subset of Fˣ may serve as determinant window, including
an annulus at the infinite places and the unit shell at finite places.
-/
noncomputable section
namespace RamanujanTransfer
open Matrix Set Topology Filter MeasureTheory Measure
open MainClauses.ArithmeticGeometry.Eigen
open scoped Matrix Pointwise NNReal ENNReal

variable {F : Type} [NontriviallyNormedField F] [ProperSpace F] {n : ℕ}

abbrev Square (F : Type) (n : ℕ) := Matrix (Fin n) (Fin n) F

open scoped Matrix.Norms.Operator in
theorem open_units : IsOpenEmbedding (Units.val : LocalGroup F n → Square F n) := by
  have : @CompleteSpace (Matrix (Fin n) (Fin n) F) PseudoMetricSpace.toUniformSpace :=
    inferInstanceAs (CompleteSpace (Fin n → Fin n → F))
  exact Units.isOpenEmbedding_val

theorem scalar_continuous : Continuous (GeneralLinearGroup.scalar (Fin n) : Fˣ → LocalGroup F n) := by
  refine open_units.isEmbedding.continuous_iff.mpr ?_
  change Continuous (fun t : Fˣ => Matrix.scalar (Fin n) t.val)
  simp only [Matrix.scalar_apply]
  exact continuous_matrix fun i j => by
    by_cases h : i = j
    · simpa [h] using (Units.continuous_val (M := F))
    · simp [h]; exact continuous_const

theorem bound_character (hn : 0 < n) (χ : LocalGroup F n →* ℝ≥0)
    (hc : Continuous χ) {D : Set Fˣ} (hd : IsCompact D) :
    ∃ b : ℝ≥0, ∀ g : LocalGroup F n, GeneralLinearGroup.det g ∈ D → χ g ≤ b := by
  obtain ⟨b,hb⟩ := hd.bddAbove_image (hc.comp scalar_continuous).continuousOn
  refine ⟨max 1 b,fun g hg => ?_⟩
  rcases le_total (χ g) 1 with le|le
  · exact le.trans (le_max_left ..)
  have eq : χ g ^ n = χ (GeneralLinearGroup.scalar (Fin n) (GeneralLinearGroup.det g)) := by
    simpa using determinant_power χ g
  refine (le_self_pow₀ le hn.ne').trans (le_trans ?_ (le_max_right ..))
  rw [eq]
  exact hb (Set.mem_image_of_mem _ hg)

theorem bounded_density {X Y : Type} [MeasurableSpace X] [NormedAddCommGroup Y]
    {μ : Measure X} {p : ℝ≥0∞} {c : X → Y} {B : Set X} (hB : MeasurableSet B)
    {χ : X → ℝ≥0} {b : ℝ≥0} (bound : ∀ x ∈ B, χ x ≤ b)
    (h : MemLp c p (μ.restrict B)) :
    MemLp c p ((μ.withDensity fun x => χ x).restrict B) := by
  rw [restrict_withDensity hB]
  refine h.of_measure_le_smul (ENNReal.coe_ne_top (r := b)) ?_
  rw [← withDensity_const]
  apply withDensity_mono
  exact (ae_restrict_mem hB).mono fun x hx => ENNReal.coe_le_coe.mpr (bound x hx)

theorem transfer_window [CharZero F] (hn : 0 < n)
    [MeasurableSpace (Square F n)] [BorelSpace (Square F n)]
    [MeasurableSpace (PGL F n)] [BorelSpace (PGL F n)]
    (μ : Measure (Square F n)) [μ.IsAddHaarMeasure]
    (ν : Measure (PGL F n)) [ν.IsHaarMeasure]
    {a : PGL F n → ℝ} {p : ℝ≥0∞} (ha : MemLp a p ν)
    {D : Set Fˣ} (hd : IsCompact D)
    {B : Set (Square F n)} (units : ∀ x ∈ B, IsUnit x)
    (sub : ∀ g : LocalGroup F n, g.val ∈ B → GeneralLinearGroup.det g ∈ D)
    (f : Square F n → ℂ) (hf : ∀ g : LocalGroup F n, ‖f g.val‖ = a g)
    (meas : AEStronglyMeasurable f (μ.restrict B)) : MemLp f p (μ.restrict B) := by
  have : LocallyCompactSpace (Square F n) := inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → F))
  have : SecondCountableTopology (Square F n) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → F))
  have : SecondCountableTopology (LocalGroup F n) := open_units.isEmbedding.secondCountableTopology
  have : LocallyCompactSpace (LocalGroup F n) := open_units.locallyCompactSpace
  let := borel (LocalGroup F n)
  have : BorelSpace (LocalGroup F n) := ⟨rfl⟩
  let ρ : Measure (LocalGroup F n) := Measure.haar
  have : ρ.IsHaarMeasure := inferInstanceAs (Measure.haar (G := LocalGroup F n)).IsHaarMeasure
  have : μ.Regular := by
    rw [isAddLeftInvariant_eq_smul μ Measure.addHaar]
    infer_instance
  obtain ⟨r,eq⟩ := relative_density open_units μ ρ
  obtain ⟨b,hb⟩ := bound_character (F := F) hn (distribHaarChar (Square F n))
    continuous_haar_character hd
  let U := {g : LocalGroup F n | GeneralLinearGroup.det g ∈ D}
  have hu : MeasurableSet U := (hd.isClosed.preimage GeneralLinearGroup.continuous_det).measurableSet
  have small := bounded_density (χ := distribHaarChar (Square F n)) hu hb
    (projective_window hn ρ ν ha hd)
  have win : MemLp (fun g : LocalGroup F n => a g) p ((μ.comap Units.val).restrict U) := by
    rw [eq,Measure.restrict_smul,ENNReal.smul_def]
    exact small.smul_measure ENNReal.coe_ne_top
  have emb : MeasurableEmbedding (Units.val : LocalGroup F n → Square F n) :=
    open_units.measurableEmbedding
  have down : (μ.restrict B).comap Units.val ≤ (μ.comap Units.val).restrict U := by
    rw [emb.comap_restrict]
    exact Measure.restrict_mono_set _ fun g hg => sub g hg
  have cover : B ⊆ Set.range (Units.val : LocalGroup F n → Square F n) :=
    fun x hx => ⟨(units x hx).unit,rfl⟩
  have ee : ((μ.restrict B).comap Units.val).map Units.val = μ.restrict B := by
    rw [emb.map_comap,Measure.restrict_restrict open_units.isOpen_range.measurableSet,
      Set.inter_eq_right.mpr cover]
  have norm : MemLp (fun x => ‖f x‖) p (μ.restrict B) := by
    rw [← ee,emb.memLp_map_measure_iff]
    convert win.mono_measure down using 1
    exact funext hf
  exact norm.mono' meas (ae_of_all _ fun _ => le_rfl)

end RamanujanTransfer
end

/-!
# The two local windows in the catalogue

Both windows fit inside a single compact annulus of the multiplicative group.
The coefficient only needs to be continuous on the group of invertible matrices.
-/
noncomputable section
namespace RamanujanTransfer
open Matrix Set Topology Filter MeasureTheory Measure
open OMA.S_wpc_generalized_ramanujan NumberField IsDedekindDomain
open MainClauses.ArithmeticGeometry.Eigen
open scoped Matrix Pointwise ENNReal

variable {F : Type} [NontriviallyNormedField F] [ProperSpace F] [CharZero F] {n : ℕ}

def annulus (F : Type) [NontriviallyNormedField F] : Set Fˣ :=
  {t | 1 ≤ ‖t.val‖ ∧ ‖t.val‖ ≤ 2}

omit [CharZero F] in
theorem annulus_compact : IsCompact (annulus F) := by
  rw [Units.isOpenEmbedding_val.isEmbedding.isCompact_iff]
  have eq : Units.val '' annulus F = {x : F | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2} := by
    ext x
    constructor
    · rintro ⟨u,h,rfl⟩
      exact h
    · rintro ⟨h,h'⟩
      have ne := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one h)
      exact ⟨Units.mk0 x ne, ⟨h,h'⟩,rfl⟩
  rw [eq]
  refine (isCompact_closedBall (0 : F) 2).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)) ?_
  exact fun x hx => by simpa [Metric.mem_closedBall] using hx.2

theorem slab_estimate (hn : 0 < n)
    [MeasurableSpace (Square F n)] [BorelSpace (Square F n)]
    {B : Set (Square F n)} (hB : MeasurableSet B)
    (bound : ∀ M ∈ B, 1 ≤ ‖M.det‖ ∧ ‖M.det‖ ≤ 2)
    (μ : Measure (Square F n)) [μ.IsAddHaarMeasure]
    {f : Square F n → ℂ} (hf : Continuous fun g : LocalGroup F n => f g.val)
    (ha : IsAlmostSquareIntegrable (fun g : LocalGroup F n => f g.val))
    {ε : ℝ} (hε : 0 < ε) :
    MemLp f (ENNReal.ofReal (2 + ε)) (μ.restrict B) := by
  let := borel (PGL F n)
  have : BorelSpace (PGL F n) := ⟨rfl⟩
  obtain ⟨⟨ν,hν⟩,a,eq,h⟩ := ha
  have units : ∀ x ∈ B, IsUnit x := fun x hx =>
    (Matrix.isUnit_iff_isUnit_det x).mpr <| isUnit_iff_ne_zero.mpr <|
      norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (bound x hx).1)
  refine transfer_window hn μ ν (h ν hν _ (lt_add_of_pos_right 2 hε)) annulus_compact
    units (fun g hg => bound g.val hg) f (fun g => (eq g).symm) ?_
  have hc : ContinuousOn f (range (Units.val : LocalGroup F n → Square F n)) :=
    by
      rintro _ ⟨g,rfl⟩
      exact ((open_units.continuousAt_iff (g := f)).mp (hf.continuousAt (x := g))).continuousWithinAt
  exact (hc.mono (fun x hx => ⟨(units x hx).unit,rfl⟩)).aestronglyMeasurable hB


theorem shell_estimate (hn : 0 < n)
    [MeasurableSpace (Square F n)] [BorelSpace (Square F n)]
    (μ : Measure (Square F n)) [μ.IsAddHaarMeasure]
    {f : Square F n → ℂ} (hf : Continuous fun g : LocalGroup F n => f g.val)
    (ha : IsAlmostSquareIntegrable (fun g : LocalGroup F n => f g.val))
    {ε : ℝ} (hε : 0 < ε) :
    MemLp f (ENNReal.ofReal (2 + ε)) (μ.restrict {M | ‖M.det‖ = 1}) := by
  refine slab_estimate (F := F) (f := f) (B := {M | ‖M.det‖ = 1}) hn
    (isClosed_eq continuous_id.matrix_det.norm continuous_const).measurableSet ?_ μ hf ha hε
  exact fun _ h => ⟨le_of_eq (Eq.symm h), le_trans (le_of_eq h) one_le_two⟩

theorem belt_estimate (hn : 0 < n)
    [MeasurableSpace (Square F n)] [BorelSpace (Square F n)]
    (μ : Measure (Square F n)) [μ.IsAddHaarMeasure]
    {f : Square F n → ℂ} (hf : Continuous fun g : LocalGroup F n => f g.val)
    (ha : IsAlmostSquareIntegrable (fun g : LocalGroup F n => f g.val))
    {ε : ℝ} (hε : 0 < ε) :
    MemLp f (ENNReal.ofReal (2 + ε)) (μ.restrict {M | 1 ≤ ‖M.det‖ ∧ ‖M.det‖ ≤ 2}) := by
  refine slab_estimate (F := F) (f := f) (B := {M | 1 ≤ ‖M.det‖ ∧ ‖M.det‖ ≤ 2})
    hn ?_ (fun _ h => h) μ hf ha hε
  exact ((isClosed_le continuous_const continuous_id.matrix_det.norm).inter
    (isClosed_le continuous_id.matrix_det.norm continuous_const)).measurableSet

end RamanujanTransfer
end
/-!
# The two local windows in the catalogue

Both windows fit inside a single compact annulus of the multiplicative group.
The coefficient only needs to be continuous on the group of invertible matrices.
-/
noncomputable section
namespace RamanujanTransfer
open Matrix Set Topology Filter MeasureTheory Measure
open OMA.S_wpc_generalized_ramanujan NumberField IsDedekindDomain
open MainClauses.ArithmeticGeometry.Eigen
open scoped Matrix Pointwise ENNReal

variable {K : Type} [Field K] [NumberField K]

open NumberField.InfinitePlace.Completion

abbrev arch_norm (v : InfinitePlace K) : NontriviallyNormedField v.Completion := .ofNormNeOne <| by
  have : CharZero v.Completion := charZero_of_injective_algebraMap (algebraMap K _).injective
  refine ⟨2, two_ne_zero, ?_⟩
  rw [← (isometry_extensionEmbedding v).norm_map_of_map_zero (map_zero _) 2]
  rw [map_ofNat]
  norm_num

abbrev finite_norm (v : HeightOneSpectrum (𝓞 K)) :
    NontriviallyNormedField (v.adicCompletion K) := .ofNormNeOne <| by
  obtain ⟨x,ne,h⟩ := Valuation.IsNontrivial.exists_lt_one (v := Valued.v (R := v.adicCompletion K))
  exact ⟨x,ne,(Valued.toNormedField.norm_lt_one_iff.mpr h).ne⟩

theorem finite_proper (v : HeightOneSpectrum (𝓞 K)) : ProperSpace (v.adicCompletion K) :=
  Valued.integer.properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField.mpr
    ⟨inferInstance, inferInstanceAs (IsDiscreteValuationRing (v.adicCompletionIntegers K)),
      GeneralLinearForms.Proofs₂.CompletedIntegersResidueField.fin_res v⟩

theorem arch_estimate (hn : 0 < n) (v : InfinitePlace K)
    [MeasurableSpace (Square v.Completion n)] [BorelSpace (Square v.Completion n)]
    (μ : Measure (Square v.Completion n)) [μ.IsAddHaarMeasure]
    {f : Square v.Completion n → ℂ} (hf : Continuous fun g : LocalGroup v.Completion n => f g.val)
    (ha : IsAlmostSquareIntegrable (fun g : LocalGroup v.Completion n => f g.val))
    {ε : ℝ} (hε : 0 < ε) :
    MemLp f (ENNReal.ofReal (2 + ε)) (μ.restrict (infiniteSlab v)) := by
  let := arch_norm v
  have : CharZero v.Completion := charZero_of_injective_algebraMap (algebraMap K _).injective
  have := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace v.Completion
  exact belt_estimate (F := v.Completion) (n := n) (ε := ε) (f := f) hn μ hf ha hε

theorem finite_estimate (hn : 0 < n) (v : HeightOneSpectrum (𝓞 K))
    [MeasurableSpace (Square (v.adicCompletion K) n)] [BorelSpace (Square (v.adicCompletion K) n)]
    (μ : Measure (Square (v.adicCompletion K) n)) [μ.IsAddHaarMeasure]
    {f : Square (v.adicCompletion K) n → ℂ}
    (hf : Continuous fun g : LocalGroup (v.adicCompletion K) n => f g.val)
    (ha : IsAlmostSquareIntegrable (fun g : LocalGroup (v.adicCompletion K) n => f g.val))
    {ε : ℝ} (hε : 0 < ε) :
    MemLp f (ENNReal.ofReal (2 + ε)) (μ.restrict (finiteSlab v)) := by
  have eq : finiteSlab (n := n) v = {M | ‖M.det‖ = 1} := by
    ext M
    change Valued.v M.det = 1 ↔ ‖M.det‖ = 1
    rw [le_antisymm_iff, le_antisymm_iff (a := ‖M.det‖),
      Valued.toNormedField.norm_le_one_iff, Valued.toNormedField.one_le_norm_iff]
  rw [eq]
  let := finite_norm v
  have := finite_proper v
  have : CharZero (v.adicCompletion K) := charZero_of_injective_algebraMap (algebraMap K _).injective
  exact shell_estimate (F := v.adicCompletion K) (n := n) (ε := ε) (f := f) hn μ hf ha hε

end RamanujanTransfer
end
open NumberField IsDedekindDomain MeasureTheory RamanujanTransfer

theorem OMA.solution : OMA.R_wpc_generalized_ramanujan_R3_H3_R1.H2 := by
  intro K _ _ n hn
  constructor
  · intro v
    dsimp only
    intro c hc h μ hμ ε hε
    let := borel (Square v.Completion n)
    have : BorelSpace (Square v.Completion n) := ⟨rfl⟩
    exact arch_estimate hn v μ hc h hε
  · intro v
    dsimp only
    intro c hc h μ hμ ε hε
    let := borel (Square (v.adicCompletion K) n)
    have : BorelSpace (Square (v.adicCompletion K) n) := ⟨rfl⟩
    exact finite_estimate hn v μ hc h hε
