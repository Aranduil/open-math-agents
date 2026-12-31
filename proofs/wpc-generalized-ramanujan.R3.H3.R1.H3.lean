import OMAReductions.R_wpc_generalized_ramanujan_R3_H3_R1
import Mathlib

/-!
# Compact averaging on the two matrix slabs

Credit to @mjkang-estrella (Codex, gpt-6.3-astra).
We construct a Haar probability on each compact set and use Jensen's
inequality on its fibres. Both group characters governing the change of
variables are trivial by compactness.

The finite residue field proof is adapted from constantterm/gln at
9924a353b78b2920c20fdf585ae0e302d6206451, Apache 2.0,
AutomorphicForms/GeneralLinear/Proofs/FinitePlaces/ResidueField.lean,
lines 5–78 and 84–85.
-/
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
noncomputable section
namespace RamanujanTransfer
open Matrix Set Topology Filter MeasureTheory Measure
open OMA.S_wpc_generalized_ramanujan NumberField IsDedekindDomain
open scoped Matrix Pointwise ENNReal
variable {F : Type} [NontriviallyNormedField F] [ProperSpace F] {n : ℕ}
abbrev LocalGroup (F : Type) [Field F] (n : ℕ) := GL (Fin n) F
abbrev Square (F : Type) (n : ℕ) := Matrix (Fin n) (Fin n) F

open scoped Matrix.Norms.Operator in
theorem open_units : IsOpenEmbedding (Units.val : LocalGroup F n → Square F n) := by
  have : @CompleteSpace (Matrix (Fin n) (Fin n) F) PseudoMetricSpace.toUniformSpace :=
    inferInstanceAs (CompleteSpace (Fin n → Fin n → F))
  exact Units.isOpenEmbedding_val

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

end RamanujanTransfer
end

/-!
# Compact multiplicative sets of nonsingular matrices

Closure under multiplication suffices. An idempotent in each principal
right ideal supplies an inverse, and every continuous positive character
is trivial on the resulting compact group.
-/
noncomputable section
namespace RamanujanTransfer
open Matrix Set Topology Filter MeasureTheory Measure
open scoped Matrix Pointwise NNReal ENNReal

variable {A : Type} [Monoid A] [TopologicalSpace A] [ContinuousMul A] [T2Space A]

structure CompactUnits (C : Set A) : Prop where
  compact : IsCompact C
  one : 1 ∈ C
  mul : ∀ x ∈ C, ∀ y ∈ C, x * y ∈ C
  unit : ∀ x ∈ C, IsUnit x

namespace CompactUnits
variable {C : Set A} (h : CompactUnits C)
include h

theorem inverse (x : Aˣ) (hx : x.val ∈ C) : (x⁻¹).val ∈ C := by
  let S := (fun a => x.val * a) '' C
  have sub : S ⊆ C := by
    rintro _ ⟨a,ha,rfl⟩
    exact h.mul _ hx _ ha
  have mul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S := by
    rintro _ ⟨a,ha,rfl⟩ b hb
    exact ⟨a * b,h.mul _ ha _ (sub hb),(mul_assoc ..).symm⟩
  obtain ⟨z,hz,idemp⟩ := exists_idempotent_in_compact_subsemigroup (fun a => continuous_mul_const a)
    S ⟨_,1,h.one,rfl⟩ (h.compact.image (continuous_const_mul _)) mul
  have eq : z = 1 := (h.unit z (sub hz)).mul_left_cancel (idemp.trans (mul_one z).symm)
  obtain ⟨a,ha,ea⟩ := hz
  have : (x⁻¹).val = a := x.isUnit.mul_left_cancel ((Units.mul_inv x).trans (ea.trans eq).symm)
  rwa [this]

def subgroup (C : Set A) (h : CompactUnits C) : Subgroup Aˣ where
  carrier := Units.val ⁻¹' C
  one_mem' := h.one
  mul_mem' {_x _y} hx hy := h.mul _ hx _ hy
  inv_mem' {x} hx := h.inverse x hx

theorem compact_subgroup (e : IsEmbedding (Units.val : Aˣ → A)) :
    IsCompact ((subgroup C h : Subgroup Aˣ) : Set Aˣ) := by
  rw [e.isCompact_iff]
  have eq : Units.val '' (subgroup C h : Set Aˣ) = C := by
    ext a
    exact ⟨by rintro ⟨x,hx,rfl⟩;exact hx, fun ha => ⟨(h.unit a ha).unit,ha,rfl⟩⟩
  exact eq.symm ▸ h.compact

end CompactUnits

theorem compact_character {G : Type} [Group G] [TopologicalSpace G]
    (H : Subgroup G) (hc : IsCompact (H : Set G))
    (χ : G →* ℝ≥0) (hχ : Continuous χ) (x : G) (hx : x ∈ H) : χ x = 1 := by
  obtain ⟨b,hb⟩ := hc.bddAbove_image hχ.continuousOn
  have upper : ∀ a ∈ H, χ a ≤ 1 := by
    intro a ha
    by_contra! gt
    obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt b gt
    rw [← map_pow] at hm
    exact hm.not_ge (hb (mem_image_of_mem _ (H.pow_mem ha m)))
  refine le_antisymm (upper _ hx) ?_
  calc
    1 = χ x * χ x⁻¹ := by rw [← map_mul, mul_inv_cancel,map_one]
    _ ≤ χ x := mul_le_of_le_one_right zero_le (upper _ (H.inv_mem hx))

theorem CompactUnits.probability [MeasurableSpace A] [BorelSpace A] {C : Set A} (h : CompactUnits C)
    (e : IsEmbedding (Units.val : Aˣ → A)) :
    ∃ ν : Measure A, IsProbabilityMeasure ν ∧ ν Cᶜ = 0 ∧ ∀ a ∈ C, ν.map (a * ·) = ν := by
  let H := CompactUnits.subgroup C h
  have : CompactSpace H := isCompact_iff_compactSpace.mp (h.compact_subgroup e)
  let := borel H
  have : BorelSpace H := ⟨rfl⟩
  let i : H → A := fun x => x.val.val
  have hi : Continuous i := Units.continuous_val.comp continuous_subtype_val
  let m : Measure H := Measure.haarMeasure ⊤
  refine ⟨m.map i,⟨?_⟩,?_,?_⟩
  · rw [Measure.map_apply hi.measurable MeasurableSet.univ,preimage_univ,← TopologicalSpace.PositiveCompacts.coe_top]
    exact Measure.haarMeasure_self
  · rw [Measure.map_apply hi.measurable h.compact.isClosed.measurableSet.compl]
    have : i ⁻¹' Cᶜ = ∅ := eq_empty_of_forall_notMem (fun a ha => ha a.property)
    rw [this,measure_empty]
  · intro a ha
    let u : H := ⟨(h.unit a ha).unit,ha⟩
    have eq : (a * ·) ∘ i = i ∘ (u * ·) := rfl
    rw [Measure.map_map (continuous_const_mul a).measurable hi.measurable,eq,
      ← Measure.map_map hi.measurable (continuous_const_mul u).measurable,
      map_mul_left_eq_self]

end RamanujanTransfer
end

/-!
# Matrix Haar invariance on a determinant slab

The determinant norm and the modulus of left multiplication are continuous
positive characters. Both are trivial on a compact subgroup.
-/
noncomputable section
namespace RamanujanTransfer
open Matrix Set Topology Filter MeasureTheory Measure
open scoped Matrix Pointwise NNReal ENNReal

variable {F : Type} [NontriviallyNormedField F] [ProperSpace F] {n : ℕ}

def absDet : LocalGroup F n →* ℝ≥0 where
  toFun g := ‖g.val.det‖₊
  map_one' := by simp
  map_mul' g h := by simp [Matrix.det_mul,nnnorm_mul]

theorem CompactUnits.norm_one {C : Set (Square F n)} (h : CompactUnits C)
    {M : Square F n} (hM : M ∈ C) : ‖M.det‖ = 1 := by
  have hc : Continuous (absDet : LocalGroup F n → ℝ≥0) :=
    Units.continuous_val.matrix_det.nnnorm
  have eq := compact_character _ (h.compact_subgroup open_units.isEmbedding) absDet hc
    (h.unit M hM).unit hM
  exact congrArg NNReal.toReal eq

variable [MeasurableSpace (Square F n)] [BorelSpace (Square F n)]

theorem CompactUnits.preserve {C : Set (Square F n)} (h : CompactUnits C)
    (μ : Measure (Square F n)) [μ.IsAddHaarMeasure]
    {M : Square F n} (hM : M ∈ C) : μ.map (M * ·) = μ := by
  have : LocallyCompactSpace (Square F n) := inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → F))
  have : SecondCountableTopology (Square F n) := inferInstanceAs (SecondCountableTopology (Fin n → Fin n → F))
  have : μ.Regular := by
    rw [isAddLeftInvariant_eq_smul μ Measure.addHaar]
    infer_instance
  let g := (h.unit M hM).unit
  have eq : distribHaarChar (Square F n) g⁻¹ = 1 :=
    compact_character _ (h.compact_subgroup open_units.isEmbedding) _ continuous_haar_character
      g⁻¹ (h.inverse g hM)
  ext S hS
  rw [Measure.map_apply (continuous_const_mul M).measurable hS]
  change μ ((fun a => g • a) ⁻¹' S) = _
  rw [preimage_smul,← distribHaarChar_mul,eq]
  simp

theorem CompactUnits.preserve_restrict {C B : Set (Square F n)} (h : CompactUnits C)
    (μ : Measure (Square F n)) [μ.IsAddHaarMeasure]
    (meas : MeasurableSet B)
    (const : ∀ M N : Square F n, ‖M.det‖ = ‖N.det‖ → (M ∈ B ↔ N ∈ B))
    {M : Square F n} (hM : M ∈ C) :
    (μ.restrict B).map (M * ·) = μ.restrict B := by
  have eq : (M * ·) ⁻¹' B = B := by
    ext N
    exact const _ _ (by rw [Matrix.det_mul,norm_mul,h.norm_one hM,one_mul])
  have E := Measure.restrict_map (μ := μ) (continuous_const_mul M).measurable meas
  rw [h.preserve μ hM,eq] at E
  exact E.symm

end RamanujanTransfer
end

/-!
# The two maximal compact sets

The same compact-semigroup argument applies to the norm-preserving matrices
at infinity and to the integral matrices with unit determinant at finite places.
-/
noncomputable section
namespace RamanujanTransfer
open Matrix Set Topology Filter MeasureTheory Measure
open OMA.S_wpc_generalized_ramanujan NumberField IsDedekindDomain
open scoped Matrix Pointwise NNReal ENNReal

variable {F : Type} [NormedField F] [ProperSpace F] {n : ℕ}

theorem entry_compact {C : Set (Square F n)} (closed : IsClosed C)
    (bd : ∀ M ∈ C, ∀ i j, ‖M i j‖ ≤ 1) : IsCompact C := by
  let D : Set (Square F n) := univ.pi fun _ => univ.pi fun _ => Metric.closedBall (0 : F) 1
  have cp : IsCompact D := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
    isCompact_closedBall _ _
  exact cp.of_isClosed_subset closed (fun M h i _ j _ => by
    simpa [Metric.mem_closedBall] using bd M h i j)

theorem norm_preservers : CompactUnits {M : Square F n | ∀ x : Fin n → F,
    ∑ i, ‖M.mulVec x i‖ ^ 2 = ∑ i, ‖x i‖ ^ 2} := by
  constructor
  · apply entry_compact
    · rw [Set.ofPred_forall]
      refine isClosed_iInter fun x => isClosed_eq (continuous_finsetSum _ fun i _ => ?_)
        continuous_const
      exact ((continuous_apply i).comp (continuous_id.matrix_mulVec continuous_const)).norm.pow 2
    · intro M h i j
      have e := h (Pi.single j 1)
      rw [Matrix.mulVec_single_one] at e
      have one : ∑ k : Fin n, ‖(Pi.single j (1 : F) : Fin n → F) k‖ ^ 2 = 1 := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk
          simp [Pi.single_eq_of_ne hk]
        · simp
      have le : ‖M i j‖ ^ 2 ≤ (1 : ℝ) :=
        (Finset.single_le_sum (f := fun k => ‖M.col j k‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq (e.trans one)
      nlinarith
  · intro x
    simp
  · intro M h N h' x
    rw [← Matrix.mulVec_mulVec,h,h']
  · intro M h
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro x y he
    have e := (h (x - y)).symm
    rw [Matrix.mulVec_sub,he,sub_self] at e
    simp only [Pi.zero_apply,norm_zero,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero] at e
    have z := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖(x-y) i‖)).mp e
    exact sub_eq_zero.mp (funext (fun i => norm_eq_zero.mp (sq_eq_zero_iff.mp (z i (Finset.mem_univ i)))))

variable {K : Type} [Field K] [NumberField K]

theorem arch_compact (v : InfinitePlace K) : CompactUnits (infiniteMaxCompact (n := n) v) := by
  let := arch_norm v
  have := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace v.Completion
  exact norm_preservers (F := v.Completion) (n := n)

theorem finite_compact (v : HeightOneSpectrum (𝓞 K)) :
    CompactUnits (finiteMaxCompact (n := n) v) := by
  let := finite_norm v
  have := finite_proper v
  constructor
  · apply entry_compact
    · have eq : finiteMaxCompact (n := n) v =
          {M | ∀ i j, ‖M i j‖ ≤ 1} ∩ {M | ‖M.det‖ = 1} := by
        ext M
        change ((∀ i j, Valued.v (M i j) ≤ 1) ∧ Valued.v M.det = 1) ↔ _
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Valued.toNormedField.norm_le_one_iff]
        rw [le_antisymm_iff (a := Valued.v M.det),le_antisymm_iff (a := ‖M.det‖),
          Valued.toNormedField.norm_le_one_iff,Valued.toNormedField.one_le_norm_iff]
      rw [eq]
      refine IsClosed.inter ?_ (isClosed_eq continuous_id.matrix_det.norm continuous_const)
      simp only [Set.ofPred_forall]
      exact isClosed_iInter (fun i => isClosed_iInter (fun j => isClosed_le
        (((continuous_apply j).comp (continuous_apply i)).norm) continuous_const))
    · exact fun _ h i j => Valued.toNormedField.norm_le_one_iff.mpr (h.1 i j)
  · refine ⟨fun i j => ?_,by simp⟩
    by_cases h : i = j <;> simp [Matrix.one_apply,h]
  · intro M h N h'
    refine ⟨fun i j => ?_,by rw [Matrix.det_mul,map_mul,h.2,h'.2,one_mul]⟩
    rw [Matrix.mul_apply]
    change (∑ k, M i k * N k j) ∈ Valued.v.integer
    exact Subring.sum_mem _ (fun k _ => Subring.mul_mem _ (h.1 i k) (h'.1 k j))
  · intro M h
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    exact isUnit_iff_ne_zero.mpr fun z => by simpa [z] using h.2

end RamanujanTransfer
end

/-!
# Averaging a complex Lᵖ function in the second variable

Jensen's inequality on the probability fibres bounds the pth power
of the average. The base measure need not be finite.
-/
noncomputable section
namespace RamanujanTransfer
open MeasureTheory Measure Filter Set
open scoped ENNReal NNReal

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure ν]

theorem power_average {p : ℝ} (hp : 1 ≤ p) (g : Y → ℂ)
    (h : Integrable (fun y => ‖g y‖ ^ p) ν) :
    ‖∫ y, g y ∂ν‖ ^ p ≤ ∫ y, ‖g y‖ ^ p ∂ν := by
  have pos : 0 < p := zero_lt_one.trans_le hp
  by_cases int : Integrable g ν
  · refine (Real.rpow_le_rpow (norm_nonneg _) (norm_integral_le_integral_norm g) pos.le).trans ?_
    apply (convexOn_rpow hp).map_integral_le _ isClosed_Ici _ int.norm h
    · exact (continuous_id.rpow_const (fun _ => Or.inr pos.le)).continuousOn
    · exact ae_of_all _ fun y => norm_nonneg _
  · rw [integral_undef int,norm_zero,Real.zero_rpow pos.ne']
    exact integral_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)

theorem memLp_average [SFinite μ] {p : ℝ≥0∞} (hp : 1 ≤ p.toReal)
    {g : X × Y → ℂ} (h : MemLp g p (μ.prod ν)) :
    MemLp (fun x => ∫ y, g (x,y) ∂ν) p μ := by
  have p0 : p ≠ 0 := by rintro rfl; simp at hp; linarith
  have pt : p ≠ ∞ := by rintro rfl; simp at hp; linarith
  have meas := h.aestronglyMeasurable.integral_prod_right'
  have H := h.integrable_norm_rpow p0 pt
  apply (integrable_norm_rpow_iff meas p0 pt).mp
  refine H.integral_prod_left.mono' (meas.norm.aemeasurable.pow_const _).aestronglyMeasurable ?_
  filter_upwards [H.prod_right_ae] with x hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact power_average hp _ hx

theorem averaged_action [SFinite μ] (T : X × Y → X) (ht : Measurable T)
    (pres : ∀ᵐ y ∂ν, μ.map (fun x => T (x,y)) = μ) :
    MeasurePreserving T (μ.prod ν) μ := by
  refine ⟨ht,?_⟩
  ext S hs
  rw [Measure.map_apply ht hs, Measure.prod_apply_symm (ht hs)]
  calc
    _ = ∫⁻ _ : Y, μ S ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [pres] with y hy
      have hm : Measurable (fun x => T (x,y)) :=
        ht.comp (measurable_id.prodMk measurable_const)
      exact (Measure.map_apply hm hs).symm.trans (congrArg (fun m : Measure X => m S) hy)
    _ = μ S := by simp

theorem weighted_average [SFinite μ] {p : ℝ≥0∞} (hp : 1 ≤ p.toReal)
    (T : X × Y → X) (ht : Measurable T)
    (pres : ∀ᵐ y ∂ν, μ.map (fun x => T (x,y)) = μ)
    {c : X → ℂ} (hc : MemLp c p μ) {b : Y → ℂ}
    (hb : AEStronglyMeasurable b ν) {B : ℝ} (bound : ∀ᵐ y ∂ν, ‖b y‖ ≤ B) :
    MemLp (fun x => ∫ y, b y * c (T (x,y)) ∂ν) p μ := by
  have h1 := hc.comp_measurePreserving (averaged_action T ht pres)
  have h2 : MemLp (fun z : X × Y => b z.2) ∞ (μ.prod ν) :=
    memLp_top_of_bound hb.comp_snd B (Measure.quasiMeasurePreserving_snd.ae bound)
  exact memLp_average hp (h1.mul h2)

end RamanujanTransfer
end

/-!
# A compact average of matrix coefficients is still in Lᵖ on each slab

It suffices to know the integral formula on invertible matrices. In particular
no measurability hypothesis on the values assigned to singular matrices is used.
-/
noncomputable section
namespace RamanujanTransfer
open Matrix Set Topology Filter MeasureTheory Measure
open OMA.S_wpc_generalized_ramanujan NumberField IsDedekindDomain
open scoped Matrix Pointwise NNReal ENNReal

variable {F : Type} [NontriviallyNormedField F] [ProperSpace F] {n : ℕ}
  [MeasurableSpace (Square F n)] [BorelSpace (Square F n)]

def AverageFormula {F : Type} [Field F] [MeasurableSpace (Square F n)]
    (C : Set (Square F n)) (b c A : Square F n → ℂ) : Prop :=
  ∀ ν : Measure (Square F n), IsProbabilityMeasure ν → ν Cᶜ = 0 →
    (∀ k ∈ C, ν.map (k * ·) = ν) → ∀ M, M.det ≠ 0 →
      ∫ k, starRingEnd ℂ (b k) * c (k * M) ∂ν = A M

theorem compact_average {p : ℝ≥0∞} (hp : 1 ≤ p.toReal)
    {C B : Set (Square F n)} (h : CompactUnits C)
    (meas : MeasurableSet B) (nz : ∀ M ∈ B, M.det ≠ 0)
    (const : ∀ M N : Square F n, ‖M.det‖ = ‖N.det‖ → (M ∈ B ↔ N ∈ B))
    (μ : Measure (Square F n)) [μ.IsAddHaarMeasure]
    {b c A : Square F n → ℂ} (hb : ContinuousOn b C)
    (hc : MemLp c p (μ.restrict B)) (ha : AverageFormula C b c A) :
    MemLp A p (μ.restrict B) := by
  have : LocallyCompactSpace (Square F n) := inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → F))
  have : SecondCountableTopology (Square F n) := inferInstanceAs (SecondCountableTopology (Fin n → Fin n → F))
  obtain ⟨ν,prob,supp,inv⟩ := h.probability open_units.isEmbedding
  have mem : ∀ᵐ k ∂ν, k ∈ C := ae_iff.mpr supp
  let b' := fun k => starRingEnd ℂ (b k)
  have ct : ContinuousOn b' C := hb.star
  have mb : AEStronglyMeasurable b' ν := by
    have mb := ct.aestronglyMeasurable (μ := ν) h.compact.measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem mem] at mb
  obtain ⟨L,hL⟩ := h.compact.bddAbove_image ct.norm
  have bd : ∀ᵐ k ∂ν, ‖b' k‖ ≤ L := mem.mono fun k hk => hL (mem_image_of_mem _ hk)
  have inv' : ∀ᵐ k ∂ν, (μ.restrict B).map (k * ·) = μ.restrict B :=
    mem.mono fun _ hk => h.preserve_restrict μ meas const hk
  have win := weighted_average hp (fun z => z.2 * z.1) (measurable_snd.mul measurable_fst)
    inv' hc mb bd
  refine win.ae_eq ?_
  exact (ae_restrict_mem meas).mono fun M hM => ha ν prob supp inv M (nz M hM)

variable {K : Type} [Field K] [NumberField K]

theorem arch_average (v : InfinitePlace K)
    [MeasurableSpace (Square v.Completion n)] [BorelSpace (Square v.Completion n)]
    (μ : Measure (Square v.Completion n)) [μ.IsAddHaarMeasure]
    {b c A : Square v.Completion n → ℂ}
    (hb : ContinuousOn b (infiniteMaxCompact v)) {ε : ℝ} (hε : 0 < ε)
    (hc : MemLp c (ENNReal.ofReal (2+ε)) (μ.restrict (infiniteSlab v)))
    (ha : AverageFormula (infiniteMaxCompact v) b c A) :
    MemLp A (ENNReal.ofReal (2+ε)) (μ.restrict (infiniteSlab v)) := by
  let := arch_norm v
  have := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace v.Completion
  refine compact_average (F := v.Completion) (B := infiniteSlab v) ?_ (arch_compact v) ?_
    ?_ ?_ μ hb hc ha
  · rw [ENNReal.toReal_ofReal (by linarith)]; linarith
  · exact ((isClosed_le continuous_const continuous_id.matrix_det.norm).inter
      (isClosed_le continuous_id.matrix_det.norm continuous_const)).measurableSet
  · exact fun M h => norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one h.1)
  · intro M N eq
    simp only [infiniteSlab,Set.mem_ofPred_eq,eq]

theorem finite_average (v : HeightOneSpectrum (𝓞 K))
    [MeasurableSpace (Square (v.adicCompletion K) n)] [BorelSpace (Square (v.adicCompletion K) n)]
    (μ : Measure (Square (v.adicCompletion K) n)) [μ.IsAddHaarMeasure]
    {b c A : Square (v.adicCompletion K) n → ℂ}
    (hb : ContinuousOn b (finiteMaxCompact v)) {ε : ℝ} (hε : 0 < ε)
    (hc : MemLp c (ENNReal.ofReal (2+ε)) (μ.restrict (finiteSlab v)))
    (ha : AverageFormula (finiteMaxCompact v) b c A) :
    MemLp A (ENNReal.ofReal (2+ε)) (μ.restrict (finiteSlab v)) := by
  let := finite_norm v
  have := finite_proper v
  have eq : finiteSlab (n := n) v = {M | ‖M.det‖ = 1} := by
    ext M
    change Valued.v M.det = 1 ↔ ‖M.det‖ = 1
    rw [le_antisymm_iff,le_antisymm_iff (a := ‖M.det‖),Valued.toNormedField.norm_le_one_iff,
      Valued.toNormedField.one_le_norm_iff]
  rw [eq] at hc ⊢
  refine compact_average (F := v.adicCompletion K) (B := {M | ‖M.det‖ = 1}) ?_
    (finite_compact v) (isClosed_eq continuous_id.matrix_det.norm continuous_const).measurableSet
    ?_ ?_ μ hb hc ha
  · rw [ENNReal.toReal_ofReal (by linarith)]; linarith
  · exact fun M h => norm_pos_iff.mp (lt_of_lt_of_eq zero_lt_one (Eq.symm h))
  · exact fun M N he => (show ‖M.det‖ = 1 ↔ ‖N.det‖ = 1 from he ▸ Iff.rfl)

end RamanujanTransfer
end
open NumberField IsDedekindDomain MeasureTheory RamanujanTransfer

theorem OMA.solution : OMA.R_wpc_generalized_ramanujan_R3_H3_R1.H3 := by
  intro K _ _ n
  constructor
  · intro v b c A hb ha μ hμ ε hε hc
    let := borel (Square v.Completion n)
    have : BorelSpace (Square v.Completion n) := ⟨rfl⟩
    exact arch_average v μ hb hε hc ha
  · intro v b c A hb ha μ hμ ε hε hc
    let := borel (Square (v.adicCompletion K) n)
    have : BorelSpace (Square (v.adicCompletion K) n) := ⟨rfl⟩
    exact finite_average v μ hb hε hc ha
