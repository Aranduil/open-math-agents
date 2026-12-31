import OMAStatements.S_arxiv_2512_17524
-- Credit: @Qwert-ly
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Nat.Dist
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Module

/-!
# Tightness of the normalized Berry nodal-length process

We work with one smooth, unit-frequency Gaussian law on continuous fields.
Hausdorff length on compact sets is measurable by a countable covering argument.
No expected length or regularity theorem about nodal lines is assumed.

The probabilistic estimate used by the chaining argument is a fourth moment
bound on rectangular blocks. We subtract a multiple of the boundary flux
before estimating four-point correlations. Reflection controls the flux on
each side, and summation over cells cancels all interior edges. For the
remaining statistic a finite-dimensional Gaussian splitting gives fourth-order
cancellation at each of four separated points. A symmetric polynomial identity
absorbs repeated cells, so the splitting only needs well-separated sites.

To pass from smooth test functions to length we use one-dimensional change of
variables and projections on small rectangles. Rolle's theorem on a chord
relates the projection factor to the gradient at an intermediate point. A
critical-point count along lines gives a common integrable bound for fourth
powers. This permits passage to signed products by dominated convergence.

The last step combines compactness on the space of continuous paths with the
uniform block estimates, and pulls the construction back to the original law.
-/

namespace OMA.BerryTightness

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace OMA.S_arxiv_2512_17524
open scoped Topology ENNReal NNReal BigOperators

noncomputable section

local instance : MeasurableSpace NodalPath := borel NodalPath
local instance : BorelSpace NodalPath := ⟨rfl⟩
local instance : MeasurableSpace C(Plane, ℝ) := borel C(Plane, ℝ)
local instance : BorelSpace C(Plane, ℝ) := ⟨rfl⟩


section

/-! The unit-frequency law. Countably many coordinates suffice, including on
an uncompleted probability space. The smooth subtype carries the trace Borel space. -/

abbrev Wave := {u : C(Plane, ℝ) // ∀ k : ℕ, ContDiff ℝ k u}

def readWave (x : Plane) (u : Wave) := u.val x

def IsWaveLaw (μ : Measure Wave) : Prop :=
  IsGaussianProcess readWave μ ∧ (∀ x, (∫ u, readWave x u ∂μ) = 0) ∧
    ∀ x y, covariance (readWave x) (readWave y) μ = besselZero (dist x y)

lemma read_meas (x : Plane) : Measurable (readWave x) :=
  (continuous_eval_const x : Continuous (fun f : C(Plane, ℝ) => f x)).measurable.comp
    measurable_subtype_coe

lemma seq_embed {T : Type*} [TopologicalSpace T] [Nonempty T] [SeparableSpace T]
    [PolishSpace C(T, ℝ)] [MeasurableSpace C(T, ℝ)] [BorelSpace C(T, ℝ)] :
    MeasurableEmbedding (fun (f : C(T, ℝ)) (i : ℕ) => f (denseSeq T i)) := by
  refine Continuous.measurableEmbedding
    (continuous_pi fun i => continuous_eval_const _) ?_
  intro f g h
  exact DFunLike.coe_injective ((denseRange_denseSeq T).equalizer f.continuous g.continuous h)

lemma ae_meas_paths {T Ω : Type*} [TopologicalSpace T] [Nonempty T] [SeparableSpace T]
    [PolishSpace C(T, ℝ)] [MeasurableSpace C(T, ℝ)] [BorelSpace C(T, ℝ)]
    [MeasurableSpace Ω] {P : Measure Ω} (f : Ω → C(T, ℝ))
    (h : ∀ t, AEMeasurable (fun ω => f ω t) P) : AEMeasurable f P := by
  exact (seq_embed (T := T)).aemeasurable_comp_iff.mp (aemeasurable_pi_lambda _ fun i => h _)

lemma dual_expansion {ι : Type} [Fintype ι] [DecidableEq ι]
    (L : StrongDual ℝ (ι → ℝ)) :
    L = ∑ i, L (Pi.single i 1) • (ContinuousLinearMap.proj i : StrongDual ℝ (ι → ℝ)) := by
  ext x
  simp only [sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  calc
    L x = L (∑ i, x i • Pi.single i (1 : ℝ)) := by
      congr 1
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    _ = _ := by simp [map_sum, mul_comm]

lemma gaussian_coords_unique {ι : Type} [Fintype ι] (μ ν : Measure (ι → ℝ))
    [IsGaussian μ] [IsGaussian ν]
    (hm : ∀ i, (∫ x, x i ∂μ) = ∫ x, x i ∂ν)
    (hc : ∀ i j, covariance (fun x => x i) (fun x => x j) μ =
      covariance (fun x => x i) (fun x => x j) ν) : μ = ν := by
  classical
  apply IsGaussian.ext_covarianceBilinDual
  · ext i
    rw [eval_integral (μ := μ) (f := id) (Integrable.eval IsGaussian.integrable_id),
        eval_integral (μ := ν) (f := id) (Integrable.eval IsGaussian.integrable_id)]
    exact hm i
  · let p : ι → StrongDual ℝ (ι → ℝ) := fun i => ContinuousLinearMap.proj i
    have hp : ∀ i j, covarianceBilinDual μ (p i) (p j) =
        covarianceBilinDual ν (p i) (p j) := by
      intro i j
      rw [covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id,
        covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id]
      exact hc i j
    ext L K
    rw [dual_expansion L, dual_expansion K]
    simp only [map_sum, map_smul, sum_apply, smul_apply]
    simp only [p] at hp
    simp_rw [hp]

lemma wave_law_unique {μ ν : Measure Wave} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : IsWaveLaw μ) (hn : IsWaveLaw ν) : μ = ν := by
  let d : ℕ → Plane := denseSeq Plane
  let r : Wave → ℕ → ℝ := fun u i => readWave (d i) u
  have hr : Measurable r := measurable_pi_lambda _ fun i => read_meas _
  have hr_eq : μ.map r = ν.map r := by
    apply (isProjectiveLimit_map (X := readWave ∘ d) (P := μ) hr.aemeasurable).unique
    intro I
    rw [AEMeasurable.map_map_of_aemeasurable
      (Finset.measurable_restrict _).aemeasurable hr.aemeasurable]
    let g : Wave → (I → ℝ) := fun u => I.restrict (r u)
    have hg : Measurable g := (Finset.measurable_restrict _).comp hr
    have : IsGaussian (μ.map g) := ((hm.1.comp_right d).hasGaussianLaw I).isGaussian_map
    have : IsGaussian (ν.map g) := ((hn.1.comp_right d).hasGaussianLaw I).isGaussian_map
    apply gaussian_coords_unique (ν.map g) (μ.map g)
    · intro i
      rw [integral_map hg.aemeasurable (measurable_pi_apply _).aestronglyMeasurable,
          integral_map hg.aemeasurable (measurable_pi_apply _).aestronglyMeasurable]
      exact (hn.2.1 (d i)).trans (hm.2.1 (d i)).symm
    · intro i j
      rw [covariance_map (measurable_pi_apply _).aestronglyMeasurable
            (measurable_pi_apply _).aestronglyMeasurable hg.aemeasurable,
          covariance_map (measurable_pi_apply _).aestronglyMeasurable
            (measurable_pi_apply _).aestronglyMeasurable hg.aemeasurable]
      exact (hn.2.2 (d i) (d j)).trans (hm.2.2 (d i) (d j)).symm
  have hv : μ.map (fun u : Wave => u.val) = ν.map (fun u : Wave => u.val) := by
    have he := seq_embed (T := Plane)
    apply he.map_injective
    rw [Measure.map_map he.measurable measurable_subtype_coe,
        Measure.map_map he.measurable measurable_subtype_coe]
    exact hr_eq
  ext s hs
  obtain ⟨t, ht, rfl⟩ := hs
  exact (Measure.map_apply measurable_subtype_coe ht).symm.trans
    ((congrArg (fun m => m t) hv).trans (Measure.map_apply measurable_subtype_coe ht))

lemma push_wave {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Plane → Ω → ℝ) (hg : IsGaussianProcess F P)
    (hm : ∀ x, (∫ ω, F x ω ∂P) = 0)
    (hc : ∀ x y, covariance (F x) (F y) P = besselZero (dist x y))
    (hs : ∀ᵐ ω ∂P, ∀ k : ℕ, ContDiff ℝ k (fun x => F x ω)) :
    ∃ f : Ω → Wave, Measurable f ∧ (∀ᵐ ω ∂P, ∀ x, readWave x (f ω) = F x ω) ∧
      IsWaveLaw (P.map f) := by
  classical
  let u : Ω → Wave := fun ω =>
    if h : ∀ k : ℕ, ContDiff ℝ k (fun x => F x ω) then
      ⟨⟨fun x => F x ω, (h 0).continuous⟩, h⟩ else ⟨0, fun _ => contDiff_const⟩
  have hu : ∀ᵐ ω ∂P, ∀ x, readWave x (u ω) = F x ω := by
    filter_upwards [hs] with ω h x
    simp [u, h, readWave]
  have hum : AEMeasurable u P := by
    have hv : AEMeasurable (fun ω => (u ω).val) P := by
      apply ae_meas_paths
      intro x
      exact (hg.aemeasurable x).congr (hu.mono fun ω h => (h x).symm)
    exact hv.subtype_mk
  let f := hum.mk u
  have hf : Measurable f := hum.measurable_mk
  have hfe : ∀ᵐ ω ∂P, ∀ x, readWave x (f ω) = F x ω := by
    filter_upwards [hum.ae_eq_mk, hu] with ω h h' x
    exact (congrArg (readWave x) h.symm).trans (h' x)
  have he : ∀ x, readWave x ∘ f =ᵐ[P] F x := fun x => hfe.mono fun ω h => h x
  refine ⟨f, hf, hfe, ?_, ?_, ?_⟩
  · constructor
    intro I
    constructor
    have hi : Measurable (fun u => I.restrict (readWave · u)) :=
      measurable_pi_lambda _ fun i => read_meas i
    rw [Measure.map_map hi hf]
    have he' : (fun u => I.restrict (readWave · u)) ∘ f =ᵐ[P]
        (fun ω => I.restrict (F · ω)) := by
      filter_upwards [hfe] with ω h
      exact funext fun i => h i
    rw [Measure.map_congr he']
    exact (hg.hasGaussianLaw I).isGaussian_map
  · intro x
    rw [integral_map hf.aemeasurable (read_meas x).aestronglyMeasurable]
    exact (integral_congr_ae (he x)).trans (hm x)
  · intro x y
    rw [covariance_map (read_meas x).aestronglyMeasurable
      (read_meas y).aestronglyMeasurable hf.aemeasurable]
    refine Eq.trans ?_ (hc x y)
    unfold covariance
    rw [integral_congr_ae (he x), integral_congr_ae (he y)]
    apply integral_congr_ae
    filter_upwards [he x, he y] with ω hx hy
    rw [hx, hy]

/-! Borel measurability of length, including the event that some member
of a compact family of sections carries positive length. -/

open Metric

def meshCost (n : ℕ) (A : Set Plane) : ℝ≥0∞ :=
  ⨅ (U : ℕ → Set Plane) (_ : A ⊆ ⋃ i, U i) (_ : ∀ i, IsOpen (U i))
    (_ : ∀ i, ediam (U i) ≤ (n : ℝ≥0∞)⁻¹), ∑' i, ediam (U i)

lemma cost_le_length (A : Set Plane) (n : ℕ) : meshCost n A ≤ μH[1] A := by
  let r := (n : ℝ≥0∞)⁻¹
  have hr : 0 < r / 2 := ENNReal.half_pos (by simp [r])
  rw [Measure.hausdorffMeasure_apply]
  refine le_iSup₂_of_le (r / 2) hr ?_
  refine le_iInf fun U => le_iInf fun hU => le_iInf fun hd => ?_
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have he : 0 < min (r / 2) (ε : ℝ≥0∞) := lt_min hr (ENNReal.coe_pos.mpr hε)
  obtain ⟨δ, hδ, hs⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable he.ne'
    (fun _ : ℕ => 2) (by simp)
  let V (i : ℕ) := thickening (δ i) (U i)
  have hv : A ⊆ ⋃ i, V i :=
    hU.trans (iUnion_mono fun i => self_subset_thickening (by exact_mod_cast hδ i) _)
  have hdv : ∀ i, ediam (V i) ≤ r := by
    intro i
    have hi : 2 * (δ i : ℝ≥0∞) ≤ r / 2 :=
      (show 2 * (δ i : ℝ≥0∞) ≤ ∑' j, 2 * (δ j : ℝ≥0∞) from ENNReal.le_tsum i).trans (lt_min_iff.mp hs).1.le
    exact (ediam_thickening_le (δ i)).trans
      ((add_le_add (hd i) hi).trans_eq (ENNReal.add_halves _))
  unfold meshCost
  refine iInf_le_of_le V (iInf_le_of_le hv (iInf_le_of_le
    (fun _ => isOpen_thickening) (iInf_le_of_le hdv ?_)))
  refine (ENNReal.tsum_le_tsum (g := fun i => ediam (U i) + 2 * (δ i : ℝ≥0∞))
    (fun i => ediam_thickening_le (δ i))).trans ?_
  rw [ENNReal.tsum_add]
  refine add_le_add (ENNReal.tsum_le_tsum fun i => ?_) (lt_min_iff.mp hs).2.le
  rcases (U i).eq_empty_or_nonempty with hi | hi
  · simp [hi]
  · exact le_iSup_of_le hi (by simp)

lemma length_eq_cost (A : Set Plane) : μH[1] A = ⨆ n, meshCost n A := by
  refine le_antisymm ?_ (iSup_le (cost_le_length A))
  rw [Measure.hausdorffMeasure_apply]
  refine iSup_le fun r => iSup_le fun hr => ?_
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hr.ne'
  refine le_iSup_of_le n ?_
  unfold meshCost
  refine le_iInf fun U => le_iInf fun hu => le_iInf fun _ => le_iInf fun hd => ?_
  refine iInf_le_of_le U (iInf_le_of_le hu
    (iInf_le_of_le (fun i => (hd i).trans hn.le) ?_))
  exact ENNReal.tsum_le_tsum fun _ => iSup_le fun _ => by simp

lemma open_cover_parameter {T : Type*} [TopologicalSpace T]
    {K : Set Plane} (hK : IsCompact K) {A : T → Set Plane}
    (ha : ∀ t, A t ⊆ K) (hc : IsClosed {p : T × Plane | p.2 ∈ A p.1})
    {V : Set Plane} (hv : IsOpen V) : IsOpen {t | A t ⊆ V} := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let M := {q : T × K | q.2.val ∈ A q.1 ∧ q.2.val ∉ V}
  have hM : IsClosed M := by
    have h : Continuous (fun q : T × K => (q.1, q.2.val)) :=
      continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
    exact (hc.preimage h).inter (hv.isClosed_compl.preimage
      (continuous_subtype_val.comp continuous_snd))
  have he : {t | A t ⊆ V} = (Prod.fst '' M)ᶜ := by
    ext t
    constructor
    · rintro ht ⟨⟨s, x⟩, ⟨h1,h2⟩, rfl⟩
      exact h2 (ht h1)
    · intro ht x hx
      by_contra hn
      exact ht ⟨(t, ⟨x, ha t hx⟩), ⟨hx, hn⟩, rfl⟩
  rw [he]
  exact (isClosedMap_fst_of_compactSpace _ hM).isOpen_compl

lemma mesh_closed {T : Type*} [TopologicalSpace T]
    {K : Set Plane} (hK : IsCompact K) {A : T → Set Plane}
    (ha : ∀ t, A t ⊆ K) (hc : IsClosed {p : T × Plane | p.2 ∈ A p.1})
    (n : ℕ) (b : ℝ≥0∞) : IsClosed {t | b ≤ meshCost n (A t)} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro t ht
  have h : meshCost n (A t) < b := lt_of_not_ge ht
  simp only [meshCost, iInf_lt_iff] at h
  obtain ⟨U, hU, ho, hd, hs⟩ := h
  refine Filter.mem_of_superset ((open_cover_parameter hK ha hc (isOpen_iUnion ho)).mem_nhds hU) ?_
  intro s h'
  change ¬ b ≤ meshCost n (A s)
  apply not_le.mpr
  simp only [meshCost, iInf_lt_iff]
  exact ⟨U, h', ho, hd, hs⟩

lemma measurable_length {T : Type*} [TopologicalSpace T] [MeasurableSpace T]
    [OpensMeasurableSpace T] {K : Set Plane} (hK : IsCompact K) {A : T → Set Plane}
    (ha : ∀ t, A t ⊆ K) (hc : IsClosed {p : T × Plane | p.2 ∈ A p.1}) :
    Measurable (fun t => μH[1] (A t)) := by
  simp_rw [length_eq_cost]
  exact Measurable.iSup fun n => measurable_of_Ici fun b =>
    (mesh_closed hK ha hc n b).measurableSet

lemma measurable_some_length {T S : Type*} [TopologicalSpace T] [MeasurableSpace T]
    [OpensMeasurableSpace T] [TopologicalSpace S] [CompactSpace S]
    {K : Set Plane} (hK : IsCompact K) {A : T × S → Set Plane}
    (ha : ∀ t, A t ⊆ K) (hc : IsClosed {p : (T × S) × Plane | p.2 ∈ A p.1})
    (b : ℝ≥0∞) : MeasurableSet {t | ∃ s, b < μH[1] (A (t, s))} := by
  let D := fun n : ℕ => {q : T × S | b < meshCost n (A q)}
  have hD : ∀ n, MeasurableSet (Prod.fst '' D n) := by
    intro n
    have he : D n = ⋃ r : {r : ℚ // b < ENNReal.ofReal r},
        {q | ENNReal.ofReal r.val ≤ meshCost n (A q)} := by
      ext q
      rw [mem_iUnion]
      constructor
      · intro hq
        obtain ⟨r, _, h1, h2⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hq
        exact ⟨⟨r, h1⟩, h2.le⟩
      · rintro ⟨r,hr⟩
        exact r.property.trans_le hr
    rw [he, image_iUnion]
    exact MeasurableSet.iUnion fun r =>
      (isClosedMap_fst_of_compactSpace _ (mesh_closed hK ha hc n _)).measurableSet
  have he : {t | ∃ s, b < μH[1] (A (t, s))} = ⋃ n, Prod.fst '' D n := by
    ext t
    simp only [mem_ofPred_eq, length_eq_cost, lt_iSup_iff, mem_iUnion]
    constructor
    · rintro ⟨s,n,h⟩
      exact ⟨n, (t,s), h, rfl⟩
    · rintro ⟨n, ⟨s,v⟩, h, rfl⟩
      exact ⟨v, n, h⟩
  rw [he]
  exact MeasurableSet.iUnion hD

/-! Local intensity and simultaneous continuity sets. -/

open Metric

def roots (u : Wave) (K : Set Plane) := K ∩ {x | readWave x u = 0}

def mass (u : Wave) (K : Set Plane) := μH[1] (roots u K)

lemma compact_roots (u : Wave) {K : Set Plane} (hK : IsCompact K) :
    IsCompact (roots u K) :=
  hK.inter_right (isClosed_eq u.val.continuous continuous_const)

lemma measurable_mass {K : Set Plane} (hK : IsCompact K) :
    Measurable (fun u : Wave => mass u K) := by
  apply measurable_length hK (fun _ => inter_subset_left)
  exact (hK.isClosed.preimage continuous_snd).inter
    (isClosed_eq ((continuous_subtype_val.comp continuous_fst).eval continuous_snd) continuous_const)

lemma mass_mono (u : Wave) {A B : Set Plane} (h : A ⊆ B) : mass u A ≤ mass u B :=
  measure_mono (inter_subset_inter_left _ h)

lemma wave_invariant {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    (f : Plane → Plane) (hi : Isometry f) (hs : ∀ k : ℕ, ContDiff ℝ k f) :
    ∃ T : Wave → Wave, MeasurePreserving T μ μ ∧
      (∀ᵐ u ∂μ, ∀ x, readWave x (T u) = readWave (f x) u) := by
  obtain ⟨T, ht, he, hw'⟩ := push_wave μ (readWave ∘ f) (hw.1.comp_right f)
    (fun x => hw.2.1 _) (fun x y => (hw.2.2 (f x) (f y)).trans (congrArg _ (hi.dist_eq x y)))
    (Eventually.of_forall fun u k => (u.property k).comp (hs k))
  have : IsProbabilityMeasure (μ.map T) := Measure.isProbabilityMeasure_map ht.aemeasurable
  exact ⟨T, ⟨ht, wave_law_unique hw' hw⟩, he⟩

def spin (n : ℕ) (x : Plane) : Plane :=
  let d := Real.sqrt (1 + (n : ℝ) ^ 2)
  WithLp.toLp 2 ![(x 0 - n * x 1) / d, (x 1 + n * x 0) / d]

lemma spin_smooth (n k : ℕ) : ContDiff ℝ k (spin n) := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i
  · change ContDiff ℝ k (fun x : Plane => (x 0 - n * x 1) / Real.sqrt (1 + (n : ℝ) ^ 2))
    simp only [div_eq_mul_inv]
    fun_prop
  · change ContDiff ℝ k (fun x : Plane => (x 1 + n * x 0) / Real.sqrt (1 + (n : ℝ) ^ 2))
    simp only [div_eq_mul_inv]
    fun_prop

lemma spin_dist (n : ℕ) : Isometry (spin n) := by
  apply Isometry.of_dist_eq
  intro x y
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  let d := Real.sqrt (1 + (n : ℝ) ^ 2)
  have hd : 0 < d := by dsimp [d]; positivity
  have hd2 : d ^ 2 = 1 + (n : ℝ) ^ 2 := Real.sq_sqrt (by positivity)
  simp only [Real.dist_eq, sq_abs]
  change ((x 0 - n * x 1) / d - (y 0 - n * y 1) / d) ^ 2 +
    ((x 1 + n * x 0) / d - (y 1 + n * y 0) / d) ^ 2 = _
  field_simp
  rw [hd2]
  ring

lemma spin_ball (n : ℕ) {R : ℝ} {x : Plane} (hx : x ∈ closedBall (0 : Plane) R) :
    spin n x ∈ closedBall (0 : Plane) R := by
  have hz : spin n 0 = 0 := by ext i; fin_cases i <;> simp [spin]
  rw [mem_closedBall, ← hz, (spin_dist n).dist_eq]
  exact hx

def axisForm (i : Fin 2) (n : ℕ) (x : Plane) : ℝ :=
  if i = 0 then x 0 + n * x 1 else x 1 - n * x 0

lemma spin_axis {i : Fin 2} {x y : Plane} (n : ℕ) (h : x i = y i) :
    axisForm i n (spin n x) = axisForm i n (spin n y) := by
  fin_cases i
  · change x 0 = y 0 at h
    simp [axisForm, spin, h, div_eq_mul_inv]
    ring
  · change x 1 = y 1 at h
    simp [axisForm, spin, h, div_eq_mul_inv]
    ring

lemma axis_ext {i : Fin 2} {m n : ℕ} {x y : Plane} (hmn : m ≠ n)
    (hm : axisForm i m x = axisForm i m y) (hn : axisForm i n x = axisForm i n y) :
    x = y := by
  have h0 : (m : ℝ) - n ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hmn)
  by_cases hi : i = 0
  · simp only [axisForm, if_pos hi] at hm hn
    have h1 : x 1 = y 1 := sub_eq_zero.mp ((mul_eq_zero.mp
      (show ((m : ℝ) - n) * (x 1 - y 1) = 0 by linarith)).resolve_left h0)
    rw [h1] at hm
    ext j
    fin_cases j
    · exact add_right_cancel hm
    · exact h1
  · simp only [axisForm, if_neg hi] at hm hn
    have h1 : x 0 = y 0 := sub_eq_zero.mp ((mul_eq_zero.mp
      (show ((m : ℝ) - n) * (x 0 - y 0) = 0 by linarith)).resolve_left h0)
    rw [h1] at hm
    ext j
    fin_cases j
    · exact h1
    · exact sub_left_inj.mp hm

def fiberMass (u : Wave) (K : Set Plane) (i : Fin 2) (t : ℝ) : ℝ≥0∞ :=
  mass u (K ∩ {x | x i = t})

lemma has_fiber_meas {K : Set Plane} (hK : IsCompact K) (i : Fin 2) (b : ℝ≥0∞) :
    MeasurableSet {u : Wave | ∃ a : K, b < fiberMass u K i (a.val i)} := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let A (q : Wave × K) := roots q.1 (K ∩ {x | x i = q.2.val i})
  refine measurable_some_length (A := A) hK (fun _ x hx => hx.1.1) ?_ b
  have h1 : Continuous (fun p : (Wave × K) × Plane => p.2 i) := by fun_prop
  have h2 : Continuous (fun p : (Wave × K) × Plane => p.1.2.val i) := by fun_prop
  have h3 : Continuous (fun p : (Wave × K) × Plane => readWave p.2 p.1.1) :=
    (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).eval continuous_snd
  exact ((hK.isClosed.preimage continuous_snd).inter (isClosed_eq h1 h2)).inter
    (isClosed_eq h3 continuous_const)

lemma equal_events_null {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {A : ℕ → Set Ω} {p : ℝ≥0∞} (hm : ∀ n, MeasurableSet (A n)) (he : ∀ n, P (A n) = p)
    (ha : ∀ᵐ u ∂P, ∀ᶠ n in atTop, u ∉ A n) : p = 0 := by
  let V (n : ℕ) := ⋃ k ≥ n, A k
  have hv : Antitone V := by
    intro n m h u hu
    obtain ⟨k, hk, hu⟩ := mem_iUnion₂.1 hu
    exact mem_iUnion₂.2 ⟨k, h.trans hk, hu⟩
  have hm' (n : ℕ) : MeasurableSet (V n) :=
    MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => hm k
  have hzero : P (⋂ n, V n) = 0 := by
    apply measure_mono_null _ (ae_iff.mp ha)
    intro u hu h
    obtain ⟨N, hN⟩ := eventually_atTop.1 h
    obtain ⟨k,hk,hu'⟩ := mem_iUnion₂.1 (mem_iInter.mp hu N)
    exact hN k hk hu'
  have ht := tendsto_measure_iInter_atTop (μ := P)
    (fun n => (hm' n).nullMeasurableSet) hv ⟨0, measure_ne_top _ _⟩
  rw [hzero] at ht
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto ht (Eventually.of_forall fun n =>
    (he n).symm.trans_le (measure_mono (subset_iUnion₂_of_subset n le_rfl Subset.rfl))))

lemma fiber_decay (R : ℝ) (i : Fin 2) (u : Wave) (a : ℕ → ℝ)
    (hu : mass u (closedBall 0 R) ≠ ∞) :
    Tendsto (fun n => mass u (closedBall 0 R ∩ {x | axisForm i n x = a n}))
      atTop (𝓝 0) := by
  let S (n : ℕ) := roots u (closedBall 0 R ∩ {x | axisForm i n x = a n})
  have hm (n) : MeasurableSet (S n) := by
    have hc : Continuous (axisForm i n) := by
      unfold axisForm
      by_cases hi : i = 0 <;> simp only [hi, ↓reduceIte] <;> fun_prop
    exact (compact_roots u ((isCompact_closedBall _ _).inter_right
      (isClosed_eq hc continuous_const))).measurableSet
  have hd {m n : ℕ} (h : m ≠ n) : AEDisjoint μH[1] (S m) (S n) := by
    have hs : (S m ∩ S n).Subsingleton := by
      intro x hx y hy
      have h1 : axisForm i m x = a m := hx.1.1.2
      have h2 : axisForm i n x = a n := hx.2.1.2
      exact axis_ext h (h1.trans (Eq.symm hy.1.1.2)) (h2.trans (Eq.symm hy.2.1.2))
    let : NullSingletonClass (μH[1] : Measure Plane) :=
      Measure.nullSingletonClass_hausdorff Plane zero_lt_one
    exact hs.measure_zero _
  have hs : (⋃ n, S n) ⊆ roots u (closedBall 0 R) :=
    iUnion_subset fun _ _ hx => ⟨hx.1.1, hx.2⟩
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top (ne_top_of_le_ne_top hu
    ((tsum_meas_le_meas_iUnion_of_disjoint₀ μH[1]
      (fun n => (hm n).nullMeasurableSet) (fun _ _ h => hd h)).trans (measure_mono hs)))

lemma spin_fiber_le {u v : Wave} (R : ℝ) (i : Fin 2) (n : ℕ) (a : Plane)
    (h : ∀ x, readWave x v = readWave (spin n x) u) :
    fiberMass v (closedBall 0 R) i (a i) ≤ mass u
      (closedBall 0 R ∩ {x | axisForm i n x = axisForm i n (spin n a)}) := by
  unfold fiberMass mass
  rw [← (spin_dist n).hausdorffMeasure_image (Or.inl zero_le_one)]
  apply measure_mono
  rintro _ ⟨x, ⟨⟨hx, he⟩, hz⟩, rfl⟩
  exact ⟨⟨spin_ball n hx, spin_axis n he⟩, (h x).symm.trans hz⟩

lemma no_large_fiber {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ᵐ u ∂μ, mass u (closedBall 0 R) ≠ ∞)
    (i : Fin 2) {b : ℝ≥0∞} (hb : 0 < b) :
    μ {u : Wave | ∃ x : closedBall (0 : Plane) R, b < fiberMass u (closedBall 0 R) i (x.val i)} = 0 := by
  classical
  let K := closedBall (0 : Plane) R
  let A := {u : Wave | ∃ x : K, b < fiberMass u K i (x.val i)}
  have hm : MeasurableSet A := has_fiber_meas (isCompact_closedBall _ _) i b
  choose T hp he using fun n => wave_invariant hw (spin n) (spin_dist n) (spin_smooth n)
  apply equal_events_null (A := fun n => T n ⁻¹' A) (P := μ)
    (fun n => hm.preimage (hp n).measurable) (fun n => (hp n).measure_preimage hm.nullMeasurableSet)
  filter_upwards [hf, ae_all_iff.mpr he] with u hu hT
  have ha : ∀ n, ∃ x : K, T n u ∈ A → b < fiberMass (T n u) K i (x.val i) := by
    intro n
    by_cases hn : T n u ∈ A
    · obtain ⟨x,hx⟩ := hn
      exact ⟨x, fun _ => hx⟩
    · exact ⟨⟨0, mem_closedBall_self hR⟩, fun h => (hn h).elim⟩
  choose a ha using ha
  have ht := fiber_decay R i u (fun n => axisForm i n (spin n (a n).val)) hu
  filter_upwards [ht.eventually (gt_mem_nhds hb)] with n hn he'
  exact not_lt_of_ge (spin_fiber_le R i n (a n).val (hT n)) (hn.trans (ha n he'))

lemma no_fiber {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ᵐ u ∂μ, mass u (closedBall 0 R) ≠ ∞) :
    ∀ᵐ u ∂μ, ∀ (i : Fin 2) (t : ℝ), fiberMass u (closedBall 0 R) i t = 0 := by
  let K := closedBall (0 : Plane) R
  have ha : ∀ᵐ u ∂μ, ∀ (i : Fin 2) (n : ℕ),
      ¬ ∃ x : K, (n : ℝ≥0∞)⁻¹ < fiberMass u K i (x.val i) := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun n => ?_
    simp only [ae_iff, not_not]
    exact no_large_fiber hw hR hf i (by simp)
  filter_upwards [ha] with u hu i t
  by_contra hn
  obtain ⟨n,hn'⟩ := ENNReal.exists_inv_nat_lt hn
  have hne : (K ∩ {x | x i = t}).Nonempty := by
    by_contra he
    apply hn
    change μH[1] ((K ∩ {x | x i = t}) ∩ _) = 0
    rw [not_nonempty_iff_eq_empty.mp he, empty_inter, measure_empty]
  obtain ⟨x,hx,ht⟩ := hne
  exact hu i n ⟨⟨x,hx⟩, by change (n : ℝ≥0∞)⁻¹ < fiberMass u K i (x i); rw [show x i = t from ht]; exact hn'⟩

/-! Continuous anchored length and additivity on the integer grid. -/

open Metric

def LocalMean (μ : Measure Wave) : Prop :=
  ∀ K : Set Plane, IsCompact K → (∫⁻ u, mass u K ∂μ) ≠ ∞

def RegularLength (u : Wave) : Prop :=
  (∀ K : Set Plane, IsCompact K → mass u K ≠ ∞) ∧
    ∀ (i : Fin 2) (t : ℝ), mass u {x | x i = t} = 0

/-- For each sample, lines with positive nodal length in a compact ball
have summable masses in any finite collection of different directions.
Rotate the wave through a countable set of directions and use invariance
of the law. This controls all offsets of an axis at once. -/
lemma regular_length_ae {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    (hl : LocalMean μ) : ∀ᵐ u ∂μ, RegularLength u := by
  have hf (n : ℕ) : ∀ᵐ u ∂μ, mass u (closedBall 0 n) ≠ ∞ :=
    (ae_lt_top (measurable_mass (isCompact_closedBall _ _))
      (hl _ (isCompact_closedBall _ _))).mono fun _ h => h.ne
  have ha := fun n : ℕ => no_fiber hw (Nat.cast_nonneg n) (hf n)
  filter_upwards [ae_all_iff.mpr hf, ae_all_iff.mpr ha] with u hu hv
  constructor
  · intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Plane)
    obtain ⟨n, hn⟩ := exists_nat_ge R
    exact ne_top_of_le_ne_top (hu n) (mass_mono u (hR.trans (closedBall_subset_closedBall hn)))
  · intro i t
    let s (n : ℕ) := roots u (closedBall 0 n ∩ {x | x i = t})
    have hs : ∀ n, μH[1] (s n) = 0 := fun n => hv n i t
    apply measure_mono_null _ (measure_iUnion_null hs)
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_ge (dist x 0)
    exact mem_iUnion.mpr ⟨n, ⟨mem_closedBall.mpr hn, hx.1⟩, hx.2⟩

def box (a b c d : ℝ) : Set Plane := {x | x 0 ∈ Icc a c ∧ x 1 ∈ Icc b d}

def countBox (u : Wave) (a b c d : ℝ) := (mass u (box a b c d)).toReal

def tally (u : Wave) (x y : ℝ) := countBox u 0 0 x y

def avgBox (μ : Measure Wave) (x y : ℝ) := ∫ u, tally u x y ∂μ

def center (μ : Measure Wave) (u : Wave) (x y : ℝ) := tally u x y - avgBox μ x y

lemma compact_box (a b c d : ℝ) : IsCompact (box a b c d) := by
  let f (p : ℝ × ℝ) : Plane := WithLp.toLp 2 ![p.1, p.2]
  have hc : Continuous f := by
    have h : Continuous (WithLp.toLp 2 : (Fin 2 → ℝ) → Plane) := by fun_prop
    refine h.comp (continuous_pi (f := fun p : ℝ × ℝ => ![p.1, p.2]) ?_)
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  have he : box a b c d = f '' (Icc a c ×ˢ Icc b d) := by
    ext x
    constructor
    · intro hx
      refine ⟨(x 0, x 1), ⟨hx.1, hx.2⟩, ?_⟩
      ext i
      fin_cases i <;> rfl
    · rintro ⟨p,hp,rfl⟩
      exact ⟨hp.1, hp.2⟩
  rw [he]
  exact (isCompact_Icc.prod isCompact_Icc).image hc

lemma meas_count (a b c d : ℝ) : Measurable (fun u => countBox u a b c d) :=
  (measurable_mass (compact_box _ _ _ _)).ennreal_toReal

lemma int_count {μ : Measure Wave} (hl : LocalMean μ) (a b c d : ℝ) :
    Integrable (fun u => countBox u a b c d) μ :=
  integrable_toReal_of_lintegral_ne_top (measurable_mass (compact_box _ _ _ _)).aemeasurable
    (hl _ (compact_box _ _ _ _))

lemma box_mono {a b c d : ℝ} (hac : a ≤ c) (hbd : b ≤ d) :
    box 0 0 a b ⊆ box 0 0 c d :=
  fun _ hx => ⟨⟨hx.1.1, hx.1.2.trans hac⟩, ⟨hx.2.1, hx.2.2.trans hbd⟩⟩

lemma tally_mono {u : Wave} (hu : RegularLength u) {a b c d : ℝ}
    (hac : a ≤ c) (hbd : b ≤ d) : tally u a b ≤ tally u c d :=
  ENNReal.toReal_mono (hu.1 _ (compact_box _ _ _ _)) (mass_mono u (box_mono hac hbd))

lemma avg_mono {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    (hl : LocalMean μ) {a b c d : ℝ} (hac : a ≤ c) (hbd : b ≤ d) :
    avgBox μ a b ≤ avgBox μ c d :=
  integral_mono_ae (int_count hl _ _ _ _) (int_count hl _ _ _ _)
    ((regular_length_ae hw hl).mono fun _ hu => tally_mono hu hac hbd)

lemma le_stable {T : Type*} [TopologicalSpace T] (f : T → ℝ) (hf : Continuous f)
    (p : T) (x : ℝ) (hx : x ≠ f p) : ∀ᶠ q in 𝓝 p, x ≤ f q ↔ x ≤ f p := by
  rcases hx.lt_or_gt with h | h
  · filter_upwards [(hf.tendsto p).eventually (lt_mem_nhds h)] with q hq
    exact iff_of_true hq.le h.le
  · filter_upwards [(hf.tendsto p).eventually (gt_mem_nhds h)] with q hq
    exact iff_of_false hq.not_ge h.not_ge

lemma tally_continuous {u : Wave} (hu : RegularLength u) (R : ℝ) (hR : 0 ≤ R) :
    Continuous (fun t : Square => tally u (R * t.1) (R * t.2)) := by
  let c (t : Square) : ℝ := R * t.1
  let d (t : Square) : ℝ := R * t.2
  let A (t : Square) := roots u (box 0 0 (c t) (d t))
  let K := roots u (box 0 0 R R)
  have hA (t : Square) : MeasurableSet (A t) :=
    (compact_roots u (compact_box _ _ _ _)).measurableSet
  have hs (t : Square) : A t ⊆ K :=
    inter_subset_inter_left _ (box_mono (mul_le_of_le_one_right hR t.1.property.2)
      (mul_le_of_le_one_right hR t.2.property.2))
  apply continuous_iff_continuousAt.mpr
  intro t
  have hlim : ∀ᵐ x ∂μH[1], ∀ᶠ s in 𝓝 t, x ∈ A s ↔ x ∈ A t := by
    have hn (i : Fin 2) (v : ℝ) :
        ∀ᵐ x ∂μH[1], x ∉ roots u {z | z i = v} :=
      ae_iff.mpr (by simp only [not_not]; exact hu.2 i v)
    filter_upwards [hn 0 (c t), hn 1 (d t)] with x h0 h1
    by_cases hz : readWave x u = 0
    · filter_upwards [le_stable c (by unfold c; fun_prop) t (x 0) (fun h => h0 ⟨h,hz⟩),
        le_stable d (by unfold d; fun_prop) t (x 1) (fun h => h1 ⟨h,hz⟩)] with s e0 e1
      simp only [A, roots, box, mem_inter_iff, mem_ofPred_eq, mem_Icc, e0, e1]
    · exact Eventually.of_forall fun s => by simp [A, roots, hz]
  have ht := tendsto_measure_of_ae_tendsto_indicator (μ := μH[1]) (𝓝 t)
    (hA t) hA (compact_roots u (compact_box 0 0 R R)).measurableSet
    (hu.1 _ (compact_box _ _ _ _)) (Eventually.of_forall hs) hlim
  exact (ENNReal.tendsto_toReal (hu.1 _ (compact_box _ _ _ _))).comp ht

lemma center_continuous {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    (hl : LocalMean μ) (R : ℝ) (hR : 0 ≤ R) {u : Wave} (hu : RegularLength u) :
    Continuous (fun t : Square => center μ u (R * t.1) (R * t.2)) := by
  refine (tally_continuous hu R hR).sub ?_
  apply continuous_of_dominated (F := fun (t : Square) (v : Wave) => tally v (R * t.1) (R * t.2))
    (bound := fun v => tally v R R) (fun _ => (meas_count _ _ _ _).aestronglyMeasurable)
    _ (int_count hl _ _ _ _)
  · exact (regular_length_ae hw hl).mono fun v hv => tally_continuous hv R hR
  · intro t
    filter_upwards [regular_length_ae hw hl] with v hv
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ tally v _ _ from ENNReal.toReal_nonneg)]
    exact tally_mono hv (mul_le_of_le_one_right hR t.1.property.2)
      (mul_le_of_le_one_right hR t.2.property.2)

end

section

/-! Additive grid coordinates. -/

def cell (p : ℕ × ℕ) (u : Wave) :=
  countBox u p.1 p.2 (p.1 + 1 : ℝ) (p.2 + 1 : ℝ)

def intensity (μ : Measure Wave) := ∫ u, cell (0,0) u ∂μ

def atom (μ : Measure Wave) (p : ℕ × ℕ) (u : Wave) := cell p u - intensity μ

lemma mass_on_fiber {u : Wave} (hu : RegularLength u) {A : Set Plane}
    (i : Fin 2) (t : ℝ) (h : ∀ x ∈ A, x i = t) : mass u A = 0 :=
  measure_mono_null (inter_subset_inter_left _ (show A ⊆ {x | x i = t} from h)) (hu.2 i t)

lemma count_add {u : Wave} (hu : RegularLength u) {A B : Set Plane}
    (ha : IsCompact A) (hb : IsCompact B) (i : Fin 2) (t : ℝ)
    (h : ∀ x ∈ A ∩ B, x i = t) :
    (mass u (A ∪ B)).toReal = (mass u A).toReal + (mass u B).toReal := by
  have hd : AEDisjoint μH[1] (roots u A) (roots u B) :=
    measure_mono_null (show roots u A ∩ roots u B ⊆ roots u (A ∩ B) from
      fun _ hx => ⟨⟨hx.1.1, hx.2.1⟩, hx.1.2⟩) (mass_on_fiber hu i t h)
  have e : roots u (A ∪ B) = roots u A ∪ roots u B := union_inter_distrib_right _ _ _
  unfold mass
  rw [e, measure_union₀ (compact_roots u hb).measurableSet.nullMeasurableSet hd]
  exact ENNReal.toReal_add (hu.1 _ ha) (hu.1 _ hb)

lemma horizontal_cut {u : Wave} (hu : RegularLength u) {a c d : ℝ} (hac : a ≤ c)
    (hcd : c ≤ d) (b e : ℝ) :
    countBox u a b d e = countBox u a b c e + countBox u c b d e := by
  have he : box a b d e = box a b c e ∪ box c b d e := by
    ext x
    constructor
    · intro hx
      rcases le_total (x 0) c with h|h
      · exact Or.inl ⟨⟨hx.1.1,h⟩,hx.2⟩
      · exact Or.inr ⟨⟨h,hx.1.2⟩,hx.2⟩
    · rintro (hx|hx)
      · exact ⟨⟨hx.1.1,hx.1.2.trans hcd⟩,hx.2⟩
      · exact ⟨⟨hac.trans hx.1.1,hx.1.2⟩,hx.2⟩
  unfold countBox
  rw [he]
  exact count_add hu (compact_box _ _ _ _) (compact_box _ _ _ _) 0 c
    (fun _ hx => le_antisymm hx.1.1.2 hx.2.1.1)

lemma vertical_cut {u : Wave} (hu : RegularLength u) {b c d : ℝ} (hbc : b ≤ c)
    (hcd : c ≤ d) (a e : ℝ) :
    countBox u a b e d = countBox u a b e c + countBox u a c e d := by
  have he : box a b e d = box a b e c ∪ box a c e d := by
    ext x
    constructor
    · intro hx
      rcases le_total (x 1) c with h|h
      · exact Or.inl ⟨hx.1,⟨hx.2.1,h⟩⟩
      · exact Or.inr ⟨hx.1,⟨h,hx.2.2⟩⟩
    · rintro (hx|hx)
      · exact ⟨hx.1,⟨hx.2.1,hx.2.2.trans hcd⟩⟩
      · exact ⟨hx.1,⟨hbc.trans hx.2.1,hx.2.2⟩⟩
  unfold countBox
  rw [he]
  exact count_add hu (compact_box _ _ _ _) (compact_box _ _ _ _) 1 c
    (fun _ hx => le_antisymm hx.1.2.2 hx.2.2.1)

lemma cell_sum {u : Wave} (hu : RegularLength u) (n m : ℕ) :
    tally u n m = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m, cell (i,j) u := by
  have hs (i : ℕ) (k : ℕ) :
      countBox u i 0 (i + 1 : ℝ) k = ∑ j ∈ Finset.range k, cell (i,j) u := by
    induction k with
    | zero =>
      rw [Nat.cast_zero, Finset.range_zero, Finset.sum_empty]
      unfold countBox
      rw [mass_on_fiber hu 1 0 (fun _ hx => le_antisymm hx.2.2 hx.2.1), ENNReal.toReal_zero]
    | succ k ih =>
      rw [Nat.cast_succ, Finset.sum_range_succ, ← ih,
        vertical_cut hu (Nat.cast_nonneg k) (le_add_of_nonneg_right zero_le_one)]
      rfl
  induction n with
  | zero =>
    rw [Nat.cast_zero, Finset.range_zero, Finset.sum_empty]
    unfold tally countBox
    rw [mass_on_fiber hu 0 0 (fun _ hx => le_antisymm hx.1.2 hx.1.1), ENNReal.toReal_zero]
  | succ n ih =>
    rw [Nat.cast_succ, Finset.sum_range_succ, ← ih, ← hs]
    exact horizontal_cut hu (Nat.cast_nonneg n) (le_add_of_nonneg_right zero_le_one) 0 m

lemma translate_cells {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    (p : ℕ × ℕ) : ∃ T : Wave → Wave, MeasurePreserving T μ μ ∧
      cell p =ᵐ[μ] (cell (0,0) ∘ T) := by
  let v : Plane := WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)]
  let f : Plane → Plane := fun x => x + v
  have hi : Isometry f := Isometry.of_dist_eq fun _ _ => dist_add_right _ _ _
  obtain ⟨T,hT,he⟩ := wave_invariant hw f hi (fun _ => contDiff_id.add contDiff_const)
  refine ⟨T,hT,?_⟩
  filter_upwards [he] with u hu
  have hv0 : v 0 = p.1 := rfl
  have hv1 : v 1 = p.2 := rfl
  have he' : f '' roots (T u) (box 0 0 1 1) =
      roots u (box p.1 p.2 (p.1 + 1 : ℝ) (p.2 + 1 : ℝ)) := by
    ext x
    constructor
    · rintro ⟨y, ⟨hy,hz⟩,rfl⟩
      refine ⟨?_, (hu y).symm.trans hz⟩
      simp only [box, mem_ofPred_eq, mem_Icc, f, PiLp.add_apply, hv0, hv1] at hy ⊢
      rcases hy with ⟨⟨h0,h1⟩,h2,h3⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rintro ⟨hx,hz⟩
      have hfx : f (x - v) = x := sub_add_cancel x v
      refine ⟨x-v, ⟨?_, (hu _).trans (by rw [hfx]; exact hz)⟩, hfx⟩
      simp only [box, mem_ofPred_eq, mem_Icc, PiLp.sub_apply, hv0, hv1] at hx ⊢
      rcases hx with ⟨⟨h0,h1⟩,h2,h3⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hm := hi.hausdorffMeasure_image (d := 1) (Or.inl zero_le_one)
    (roots (T u) (box 0 0 1 1))
  rw [he'] at hm
  simpa only [Function.comp_apply, cell, countBox, mass, Nat.cast_zero, zero_add] using
    congrArg ENNReal.toReal hm

lemma cell_intensity {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    (p : ℕ × ℕ) : (∫ u, cell p u ∂μ) = intensity μ := by
  obtain ⟨T,hT,he⟩ := translate_cells hw p
  have h : Measurable (cell (0,0)) := meas_count _ _ _ _
  rw [integral_congr_ae he]
  exact (integral_map hT.measurable.aemeasurable h.aestronglyMeasurable).symm.trans
    (by rw [hT.map_eq]; rfl)

lemma grid_mean {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    (hl : LocalMean μ) (n m : ℕ) : avgBox μ n m = n * m * intensity μ := by
  have hi (p : ℕ × ℕ) : Integrable (cell p) μ := int_count hl _ _ _ _
  have he : (fun u => tally u n m) =ᵐ[μ]
      (fun u => ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m, cell (i,j) u) :=
    (regular_length_ae hw hl).mono fun _ hu => cell_sum hu n m
  unfold avgBox
  rw [integral_congr_ae he, integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ fun j _ => hi (i,j))]
  have hrow (i : ℕ) : (∫ u, ∑ j ∈ Finset.range m, cell (i,j) u ∂μ) =
      ∑ _j ∈ Finset.range m, intensity μ := by
    rw [integral_finsetSum _ (fun j _ => hi (i,j))]
    exact Finset.sum_congr rfl fun j _ => cell_intensity hw (i,j)
  simp_rw [hrow]
  simp [mul_assoc]

lemma center_grid {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    (hl : LocalMean μ) {u : Wave} (hu : RegularLength u) (n m : ℕ) :
    center μ u n m = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m, atom μ (i,j) u := by
  rw [center, cell_sum hu, grid_mean hw hl]
  simp [atom, Finset.sum_sub_distrib, mul_assoc]

/-! Two-parameter chaining using just dyadic rectangles.
Rounding both endpoints down at each step costs two increments. -/

def ratio : ℝ := 9 / 10

lemma ratio_pos : 0 < ratio := by norm_num [ratio]

lemma ratio_small : ratio < 1 := by norm_num [ratio]

def Steps (f : ℕ → ℝ) (n : ℕ) (A : ℝ) : Prop :=
  ∀ j ≤ n, ∀ i < 2 ^ j,
    |f ((i + 1) * 2 ^ (n - j)) - f (i * 2 ^ (n - j))| ≤ A * ratio ^ j

lemma steps_last {f : ℕ → ℝ} {n i : ℕ} {A : ℝ} (h : Steps f n A) (hi : i < 2^n) :
    |f (i+1) - f i| ≤ A * ratio^n := by
  simpa using h n le_rfl i hi

lemma steps_half {f : ℕ → ℝ} {n : ℕ} {A : ℝ} (h : Steps f (n+1) A) :
    Steps (fun i => f (i*2)) n A := by
  intro j hj i hi
  have hl := h j (by omega) i hi
  rw [Nat.succ_sub hj, pow_succ, ← mul_assoc, ← mul_assoc] at hl
  exact hl

lemma step_round {f : ℕ → ℝ} {n : ℕ} {A : ℝ} (h : Steps f (n+1) A) (ha : 0 ≤ A)
    {i : ℕ} (hi : i ≤ 2^(n+1)) : |f i - f (i/2*2)| ≤ A * ratio^(n+1) := by
  by_cases he : i = i/2*2
  · rw [← he, sub_self, abs_zero]
    exact mul_nonneg ha (pow_nonneg ratio_pos.le _)
  have hl := steps_last h (i := i/2*2) (by omega)
  rw [show i/2*2 + 1 = i by omega] at hl
  exact hl

lemma steps_chain_precise {j n : ℕ} (hj : j ≤ n) {f : ℕ → ℝ} {A : ℝ}
    (ha : 0 ≤ A) (h : Steps f n A) {i k : ℕ} (hi : i ≤ 2^n) (hk : k ≤ 2^n)
    (h1 : i ≤ k + 2^(n-j)) (h2 : k ≤ i + 2^(n-j)) :
    |f i - f k| ≤ 20 * A * ratio^j - 18 * A * ratio^n := by
  induction n, hj using Nat.le_induction generalizing f i k with
  | base =>
    simp only [Nat.sub_self, pow_zero] at h1 h2
    have h0 := mul_nonneg ha (pow_nonneg ratio_pos.le j)
    have he : i = k ∨ i = k + 1 ∨ k = i + 1 := by omega
    rcases he with h'|h'|h'
    · rw [h', sub_self, abs_zero]
      linarith
    · rw [h']
      linarith [steps_last h (i := k) (by omega)]
    · rw [h', abs_sub_comm]
      linarith [steps_last h (i := i) (by omega)]
  | succ n hj ih =>
    rw [pow_succ] at hi hk
    rw [Nat.succ_sub hj, pow_succ] at h1 h2
    have hm : |f (i/2*2) - f (k/2*2)| ≤ 20 * A * ratio^j - 18 * A * ratio^n :=
      ih (steps_half h) (i := i/2) (k := k/2) (by omega) (by omega) (by omega) (by omega)
    have hfi := step_round h ha (i := i) (by rwa [pow_succ])
    have hfk := step_round h ha (i := k) (by rwa [pow_succ])
    rw [abs_le] at hfi hfk hm ⊢
    rw [pow_succ] at hfi hfk ⊢
    have hr : ratio = 9 / 10 := rfl
    have heq : A * (ratio ^ n * ratio) = A * ratio ^ n * (9/10) := by
      rw [mul_assoc, ← hr]
    constructor <;> linarith

lemma steps_chain {j n : ℕ} (hj : j ≤ n) {f : ℕ → ℝ} {A : ℝ}
    (ha : 0 ≤ A) (h : Steps f n A) {i k : ℕ} (hi : i ≤ 2^n) (hk : k ≤ 2^n)
    (h1 : i ≤ k + 2^(n-j)) (h2 : k ≤ i + 2^(n-j)) :
    |f i - f k| ≤ 20 * A * ratio^j :=
  (steps_chain_precise hj ha h hi hk h1 h2).trans <| sub_le_self _ <|
    mul_nonneg (mul_nonneg (by norm_num) ha) (pow_nonneg ratio_pos.le _)

lemma steps_from_zero {n : ℕ} {f : ℕ → ℝ} {A : ℝ} (ha : 0 ≤ A) (h : Steps f n A)
    (hz : f 0 = 0) {i : ℕ} (hi : i ≤ 2^n) : |f i| ≤ 20 * A := by
  simpa [hz] using steps_chain (Nat.zero_le n) ha h hi (Nat.zero_le (2^n))
    (by simpa using hi) (Nat.zero_le _)

def delta (f : ℕ → ℕ → ℝ) (a b c d : ℕ) : ℝ :=
  f c d - f a d - (f c b - f a b)

def Controls (f : ℕ → ℕ → ℝ) (n : ℕ) (A : ℝ) : Prop :=
  ∀ j ≤ n, ∀ k ≤ n, ∀ i < 2^j, ∀ l < 2^k,
    |delta f (i * 2^(n-j)) (l * 2^(n-k)) ((i+1) * 2^(n-j)) ((l+1) * 2^(n-k))| ≤
      A * ratio^(j+k)

lemma controls_flip {n : ℕ} {f : ℕ → ℕ → ℝ} {A : ℝ} (h : Controls f n A) :
    Controls (fun i j => f j i) n A := by
  intro j hj k hk i hi l hl
  have he := h k hk j hj l hl i hi
  rw [add_comm k j] at he
  refine le_trans (le_of_eq (congrArg abs ?_)) he
  unfold delta
  ring

lemma controls_row {n : ℕ} {f : ℕ → ℕ → ℝ} {A : ℝ} (ha : 0 ≤ A) (h : Controls f n A)
    (hz : ∀ i, f i 0 = 0) {l : ℕ} (hl : l ≤ 2^n) :
    Steps (fun i => f i l) n (20 * A) := by
  intro j hj i hi
  let g := fun t => f ((i+1) * 2^(n-j)) t - f (i * 2^(n-j)) t
  have hg : Steps g n (A * ratio^j) := by
    intro k hk m hm
    simpa only [g, delta, pow_add, mul_assoc] using h j hj k hk i hi m hm
  rw [mul_assoc]
  exact steps_from_zero (mul_nonneg ha (pow_nonneg ratio_pos.le _)) hg (by simp [g,hz]) hl

lemma controls_two {n j : ℕ} {f : ℕ → ℕ → ℝ} {A : ℝ} (ha : 0 ≤ A)
    (h : Controls f n A) (hx : ∀ i, f i 0 = 0) (hy : ∀ i, f 0 i = 0)
    (hj : j ≤ n) {a b c d : ℕ} (ha' : a ≤ 2^n) (hb : b ≤ 2^n)
    (hc : c ≤ 2^n) (hd : d ≤ 2^n) (h1 : a ≤ c + 2^(n-j)) (h2 : c ≤ a + 2^(n-j))
    (h3 : b ≤ d + 2^(n-j)) (h4 : d ≤ b + 2^(n-j)) :
    |f a b - f c d| ≤ 800 * A * ratio^j := by
  have h0 : 0 ≤ 20 * A := by positivity
  have h5 := steps_chain hj h0 (controls_row ha h hx hb) ha' hc h1 h2
  have h6 := steps_chain hj h0 (controls_row ha (controls_flip h) hy hc) hb hd h3 h4
  rw [abs_le] at h5 h6 ⊢
  constructor <;> linarith

/-! The only probability input needed for the chaining argument is a
fourth moment estimate for individual sums of centred cells. -/

def tile (a b w h : ℕ) : Finset (ℕ × ℕ) := Finset.Ico a (a+w) ×ˢ Finset.Ico b (b+h)

def fourth {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → ℝ) (M : ℝ) : Prop :=
  Integrable (fun u => (Z u)^4) P ∧ (∫ u, (Z u)^4 ∂P) ≤ M

def BlockMoments (μ : Measure Wave) (C : ℝ) : Prop :=
  ∀ n j k : ℕ, j ≤ n → k ≤ n → ∀ a b : ℕ,
    fourth μ (fun u => ∑ p ∈ tile a b (2^j) (2^k), atom μ p u)
      (C * ((n+1 : ℝ) * 2^j * 2^k)^2)

def lattice (μ : Measure Wave) (u : Wave) (a b : ℕ) : ℝ :=
  ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, atom μ (i,j) u

lemma lattice_delta (μ : Measure Wave) (u : Wave) (a b w h : ℕ) :
    delta (lattice μ u) a b (a+w) (b+h) =
      ∑ p ∈ tile a b w h, atom μ p u := by
  simp only [delta, lattice, tile, Finset.sum_product]
  rw [← Finset.sum_Ico_eq_sub _ (Nat.le_add_right a w),
      ← Finset.sum_Ico_eq_sub _ (Nat.le_add_right a w), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    (Finset.sum_Ico_eq_sub _ (Nat.le_add_right b h)).symm

def scale (n : ℕ) : ℝ := (2:ℝ)^n * Real.sqrt (n+1 : ℝ)

lemma scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

def onGrid (μ : Measure Wave) (n : ℕ) (u : Wave) (a b : ℕ) : ℝ :=
  lattice μ u a b / scale n

lemma onGrid_zero (μ : Measure Wave) (n : ℕ) (u : Wave) :
    (∀ i, onGrid μ n u i 0 = 0) ∧ ∀ i, onGrid μ n u 0 i = 0 := by
  simp [onGrid, lattice]

lemma grid_delta (μ : Measure Wave) (n : ℕ) (u : Wave) (i l w h : ℕ) :
    delta (onGrid μ n u) (i*w) (l*h) ((i+1)*w) ((l+1)*h) =
      (∑ p ∈ tile (i*w) (l*h) w h, atom μ p u) / scale n := by
  rw [← lattice_delta, add_mul, one_mul, add_mul, one_mul]
  simp only [delta, onGrid, sub_div]

/-! Uniform control of every dyadic rectangle by a single random constant. -/

def loss : ℝ := (2 * ratio^4)⁻¹

lemma loss_range : 0 ≤ loss ∧ loss < 1 := by norm_num [loss, ratio]

lemma scale_four (n : ℕ) :
    scale n ^ 4 = ((2 : ℝ)^n)^4 * ((n : ℝ)+1)^2 := by
  rw [scale, mul_pow]
  have h : 0 ≤ (n:ℝ)+1 := by positivity
  rw [show Real.sqrt ((n:ℝ)+1)^4 = ((n:ℝ)+1)^2 by
    rw [show (4:ℕ) = 2*2 by rfl, pow_mul (Real.sqrt _), Real.sq_sqrt h]]

lemma tail_factor {n j k : ℕ} (hj : j ≤ n) (hk : k ≤ n) (C : ℝ)
    {A : ℝ} (ha : 0 < A) :
    C * (((n:ℝ)+1) * 2^(n-j) * 2^(n-k))^2 / (A * ratio^(j+k) * scale n)^4 =
      (C / A^4 * loss^j * loss^k) / ((2:ℝ)^j * 2^k) := by
  have hr := ratio_pos
  rw [mul_pow _ (scale n), scale_four, pow_sub₀ _ (by norm_num : (2:ℝ) ≠ 0) hj,
      pow_sub₀ _ (by norm_num : (2:ℝ) ≠ 0) hk, pow_add]
  unfold loss
  rw [inv_pow, inv_pow, mul_pow 2, mul_pow 2, pow_right_comm ratio 4 j, pow_right_comm ratio 4 k]
  field_simp

lemma fourth_markov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {Z : Ω → ℝ} {M r : ℝ} (hf : fourth P Z M) (hr : 0 < r) :
    P.real {u | r < |Z u|} ≤ M / r^4 := by
  have h := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun u => Even.pow_nonneg (n := 4) ⟨2,rfl⟩ (Z u))
    hf.1 (r^4)
  have hs : {u | r < |Z u|} ⊆ {u | r^4 ≤ (Z u)^4} := by
    intro u hu
    exact (pow_le_pow_left₀ hr.le (le_of_lt hu) 4).trans_eq (Even.pow_abs (n := 4) ⟨2,rfl⟩ _)
  apply (le_div_iff₀ (by positivity : 0 < r^4)).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hs) (by positivity)).trans (h.trans hf.2)

lemma union_fails {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {Q : Ω → ℕ → Prop} (s : Finset ℕ) (B : ℕ → ℝ)
    (h : ∀ i ∈ s, P.real {u | ¬ Q u i} ≤ B i) :
    P.real {u | ¬ ∀ i ∈ s, Q u i} ≤ ∑ i ∈ s, B i := by
  have he : {u | ¬ ∀ i ∈ s, Q u i} = ⋃ i ∈ s, {u | ¬ Q u i} := by
    ext u
    simp
  rw [he]
  exact (measureReal_biUnion_finset_le s _).trans (Finset.sum_le_sum h)

def tests (μ : Measure Wave) (n : ℕ) (A : ℝ) (j k i l : ℕ) (u : Wave) : Prop :=
  |delta (onGrid μ n u) (i * 2^(n-j)) (l * 2^(n-k))
    ((i+1) * 2^(n-j)) ((l+1) * 2^(n-k))| ≤ A * ratio^(j+k)

lemma single_failure {μ : Measure Wave} [IsProbabilityMeasure μ] {C A : ℝ}
    (hm : BlockMoments μ C) (ha : 0 < A) (n j k : ℕ) (hj : j ≤ n) (hk : k ≤ n)
    (i l : ℕ) : μ.real {u | ¬ tests μ n A j k i l u} ≤
      (C / A^4 * loss^j * loss^k) / ((2:ℝ)^j * 2^k) := by
  have hf := hm n (n-j) (n-k) (Nat.sub_le _ _) (Nat.sub_le _ _)
    (i * 2^(n-j)) (l * 2^(n-k))
  have h0 := ratio_pos
  have hs := scale_pos n
  rw [← tail_factor hj hk _ ha]
  refine (measureReal_mono ?_).trans
    (fourth_markov hf (by positivity : 0 < A * ratio^(j+k) * scale n))
  intro u hu
  simpa only [tests, not_le, grid_delta, abs_div, abs_of_pos hs, lt_div_iff₀ hs] using hu

lemma double_failure {μ : Measure Wave} [IsProbabilityMeasure μ] {C A : ℝ}
    (hm : BlockMoments μ C) (ha : 0 < A) (n j k : ℕ) (hj : j ≤ n) (hk : k ≤ n) :
    μ.real {u | ¬ ∀ i < 2^j, ∀ l < 2^k, tests μ n A j k i l u} ≤
      C / A^4 * loss^j * loss^k := by
  let b := (C / A^4 * loss^j * loss^k) / ((2:ℝ)^j * 2^k)
  have h : μ.real {u | ¬ ∀ i ∈ Finset.range (2^j), ∀ l ∈ Finset.range (2^k),
      tests μ n A j k i l u} ≤ ∑ _i ∈ Finset.range (2^j), ∑ _l ∈ Finset.range (2^k), b :=
    union_fails _ _ fun i _ => union_fails _ _ fun l _ => single_failure hm ha n j k hj hk i l
  simp only [Finset.mem_range, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat] at h
  refine h.trans_eq ?_
  unfold b
  field_simp

lemma control_failure {μ : Measure Wave} [IsProbabilityMeasure μ] {C A : ℝ}
    (hm : BlockMoments μ C) (hc : 0 ≤ C) (ha : 0 < A) (n : ℕ) :
    μ.real {u | ¬ Controls (onGrid μ n u) n A} ≤ C / A^4 * ((1-loss)⁻¹)^2 := by
  have h : μ.real {u | ¬ ∀ j ∈ Finset.range (n+1), ∀ k ∈ Finset.range (n+1),
      ∀ i < 2^j, ∀ l < 2^k, tests μ n A j k i l u} ≤
      ∑ j ∈ Finset.range (n+1), ∑ k ∈ Finset.range (n+1), C / A^4 * loss^j * loss^k := by
    refine union_fails _ _ fun j hj => union_fails _ _ fun k hk => ?_
    exact double_failure hm ha n j k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  simp only [Finset.mem_range, Nat.lt_succ_iff] at h
  have hl := loss_range.1
  have hs : (∑ j ∈ Finset.range (n+1), loss^j) ≤ (1-loss)⁻¹ :=
    ((summable_geometric_of_lt_one hl loss_range.2).sum_le_tsum _
      (fun i _ => pow_nonneg hl i)).trans_eq (tsum_geometric_of_lt_one hl loss_range.2)
  refine h.trans ?_
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs _) (by positivity)

/-! Interpolate by monotonicity of the actual measures. The expected
increase over one mesh step becomes negligible after normalization. -/

def valAt (μ : Measure Wave) (n : ℕ) (u : Wave) (t : Square) : ℝ :=
  center μ u ((2:ℝ)^n * t.1) ((2:ℝ)^n * t.2) / scale n

def slack (μ : Measure Wave) (n : ℕ) : ℝ := 2 * intensity μ / Real.sqrt ((n:ℝ)+1)

lemma slack_zero (μ : Measure Wave) : Tendsto (slack μ) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
    (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop))

lemma intensity_nonneg (μ : Measure Wave) : 0 ≤ intensity μ :=
  integral_nonneg fun _ => ENNReal.toReal_nonneg

lemma slack_bound {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    (hl : LocalMean μ) {n i j : ℕ} (hi : i+1 ≤ 2^n) (hj : j+1 ≤ 2^n) :
    (avgBox μ (↑(i+1 : ℕ)) (↑(j+1 : ℕ)) - avgBox μ i j) / scale n ≤ slack μ n := by
  have hi' : (i:ℝ)+1 ≤ 2^n := by exact_mod_cast hi
  have hj' : (j:ℝ)+1 ≤ 2^n := by exact_mod_cast hj
  rw [grid_mean hw hl, grid_mean hw hl, Nat.cast_succ, Nat.cast_succ]
  have h : ((i:ℝ)+1)*((j:ℝ)+1) - i*j ≤ 2^n * 2 := by linarith
  unfold scale slack
  rw [← sub_mul]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h
    (intensity_nonneg μ)) (by positivity : (0:ℝ) ≤ 2^n * Real.sqrt (n+1 : ℝ))).trans_eq ?_
  rw [mul_assoc, mul_div_mul_left _ _ (by positivity)]

lemma between_indices (n : ℕ) (t : unitInterval) :
    ∃ i : ℕ, i+1 ≤ 2^n ∧ (i:ℝ) ≤ 2^n * (t:ℝ) ∧ 2^n * (t:ℝ) ≤ (i:ℝ)+1 := by
  have ht := mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ 2^n) t.property.2
  rcases ht.eq_or_lt with h|h
  · have hm : (0:ℕ) < 2^n := by positivity
    have he : (↑(2^n - 1 : ℕ) : ℝ) + 1 = 2^n := by
      exact_mod_cast Nat.sub_add_cancel hm
    exact ⟨2^n-1, by omega, by linarith, by linarith⟩
  · have hp := mul_nonneg (by positivity : (0:ℝ) ≤ 2^n) t.property.1
    refine ⟨⌊2^n * (t:ℝ)⌋₊, ?_, Nat.floor_le hp, (Nat.lt_floor_add_one _).le⟩
    apply (Nat.floor_lt hp).mpr
    simpa using h

def Near (n : ℕ) (s : unitInterval) (i : ℕ) : Prop :=
  i ≤ 2^n ∧ |(i:ℝ) - 2^n * (s:ℝ)| ≤ 1

lemma index_gap {n j : ℕ} (hj : j+2 ≤ n) {s t : unitInterval}
    (h : dist s t < 1 / (2 * 2^j : ℝ)) {i k : ℕ} (hi : Near n s i) (hk : Near n t k) :
    i ≤ k + 2^(n-j) ∧ k ≤ i + 2^(n-j) := by
  have hn : (2:ℝ)^n = 2^(n-j) * 2^j := by
    rw [← pow_add, Nat.sub_add_cancel (show j ≤ n by omega)]
  have hm : (4:ℝ) ≤ 2^(n-j) := by
    exact le_trans (by norm_num : (4:ℝ) ≤ 2^2)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega))
  have hr : (2:ℝ)^n * (1 / (2 * 2^j)) = 2^(n-j) / 2 := by
    rw [hn]
    field_simp
  change dist (s:ℝ) (t:ℝ) < _ at h
  rw [Real.dist_eq] at h
  have hh := (mul_le_mul_of_nonneg_left h.le (by positivity : (0:ℝ) ≤ 2^n)).trans_eq hr
  rw [← abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^n), ← abs_mul, abs_le] at hh
  have h1 := abs_le.mp hi.2
  have h2 := abs_le.mp hk.2
  constructor
  · exact_mod_cast (show (i:ℝ) ≤ k + 2^(n-j) by linarith)
  · exact_mod_cast (show (k:ℝ) ≤ i + 2^(n-j) by linarith)

lemma squeeze_grid {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    (hl : LocalMean μ) {u : Wave} (hu : RegularLength u) (n : ℕ) (t : Square) :
    (∃ i j, Near n t.1 i ∧ Near n t.2 j ∧ valAt μ n u t ≤ onGrid μ n u i j + slack μ n) ∧
    (∃ i j, Near n t.1 i ∧ Near n t.2 j ∧ onGrid μ n u i j - slack μ n ≤ valAt μ n u t) := by
  obtain ⟨i,hi,hi1,hi2⟩ := between_indices n t.1
  obtain ⟨j,hj,hj1,hj2⟩ := between_indices n t.2
  have hi' : 2^n * (t.1:ℝ) ≤ (↑(i+1 : ℕ) : ℝ) := by simpa using hi2
  have hj' : 2^n * (t.2:ℝ) ≤ (↑(j+1 : ℕ) : ℝ) := by simpa using hj2
  have hl1 := tally_mono hu hi1 hj1
  have hl2 := tally_mono hu hi' hj'
  have hm1 := avg_mono hw hl hi1 hj1
  have hm2 := avg_mono hw hl hi' hj'
  have hb := slack_bound hw hl hi hj
  have hs := scale_pos n
  have he (a b : ℕ) : onGrid μ n u a b = center μ u a b / scale n :=
    congrArg (· / scale n) (center_grid hw hl hu a b).symm
  constructor
  · refine ⟨i+1,j+1,⟨hi,?_⟩,⟨hj,?_⟩,?_⟩
    · rw [Nat.cast_succ, abs_le]; constructor <;> linarith
    · rw [Nat.cast_succ, abs_le]; constructor <;> linarith
    · rw [he, valAt]
      refine le_trans ?_ (add_le_add le_rfl hb)
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by unfold center; linarith) hs.le
  · refine ⟨i,j,⟨by omega,?_⟩,⟨by omega,?_⟩,?_⟩
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
    · rw [he, valAt]
      refine le_trans (sub_le_sub_left hb _) ?_
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (by unfold center; linarith) hs.le

lemma grid_upper {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    (hl : LocalMean μ) {u : Wave} (hu : RegularLength u) {n j : ℕ} {A : ℝ} (ha : 0 ≤ A)
    (hg : Controls (onGrid μ n u) n A) (hj : j+2 ≤ n) {s t : Square}
    (hst : dist s t < 1 / (2 * 2^j : ℝ)) :
    valAt μ n u s - valAt μ n u t ≤ 800 * A * ratio^j + 2 * slack μ n := by
  obtain ⟨a,b,h1,h2,he⟩ := (squeeze_grid hw hl hu n s).1
  obtain ⟨c,d,h3,h4,hf⟩ := (squeeze_grid hw hl hu n t).2
  rw [Prod.dist_eq, max_lt_iff] at hst
  obtain ⟨h5,h6⟩ := index_gap hj hst.1 h1 h3
  obtain ⟨h7,h8⟩ := index_gap hj hst.2 h2 h4
  have hz := onGrid_zero μ n u
  have h9 := (abs_le.mp (controls_two ha hg hz.1 hz.2 (j := j) (by omega)
    h1.1 h2.1 h3.1 h4.1 h5 h6 h7 h8)).2
  linarith

lemma grid_uniform_bound {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    (hl : LocalMean μ) {u : Wave} (hu : RegularLength u) {n : ℕ} {A : ℝ} (ha : 0 ≤ A)
    (hg : Controls (onGrid μ n u) n A) (s : Square) :
    |valAt μ n u s| ≤ 400 * A + 2 * intensity μ := by
  have hz := onGrid_zero μ n u
  have hh (a b : ℕ) (h1 : Near n s.1 a) (h2 : Near n s.2 b) :
      |onGrid μ n u a b| ≤ 400 * A := by
    have he := steps_from_zero (by positivity : 0 ≤ 20 * A)
      (controls_row ha hg hz.1 h2.1) (hz.2 b) h1.1
    linarith
  have hs : slack μ n ≤ 2 * intensity μ := by
    have hp := intensity_nonneg μ
    apply div_le_self (by positivity)
    exact Real.one_le_sqrt.mpr (by simp)
  obtain ⟨⟨a,b,h1,h2,he⟩,⟨c,d,h3,h4,hf⟩⟩ := squeeze_grid hw hl hu n s
  have h5 := abs_le.mp (hh a b h1 h2)
  have h6 := abs_le.mp (hh c d h3 h4)
  rw [abs_le]
  constructor <;> linarith

end

section

/-! Compact containment at the countable radii. For each threshold,
the finitely many coarser radii have their own compact containment. -/

def sheet (μ : Measure Wave) (n : ℕ) (u : Wave) : NodalPath :=
  ContinuousMap.mkD (valAt μ n u) 0

lemma sheet_eq {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    (hl : LocalMean μ) {u : Wave} (hu : RegularLength u) (n : ℕ) (t : Square) :
    sheet μ n u t = valAt μ n u t := by
  exact ContinuousMap.mkD_apply_of_continuous
    ((center_continuous hw hl (2^n) (by positivity) hu).div_const (scale n))

lemma sheet_meas {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    (hl : LocalMean μ) (n : ℕ) : AEMeasurable (sheet μ n) μ := by
  apply ae_meas_paths
  intro t
  have hm : Measurable (fun u => valAt μ n u t) :=
    ((meas_count _ _ _ _).sub_const _).div_const _
  exact hm.aemeasurable.congr ((regular_length_ae hw hl).mono
    fun u hu => (sheet_eq hw hl hu n t).symm)

lemma compact_modulus {K : Set NodalPath} (hK : IsCompact K) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ x y : Square, dist x y < δ → ∀ f ∈ K, dist (f x) (f y) < ε := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let ev : K × Square → ℝ := fun p => p.1.val p.2
  have hc : Continuous ev := (continuous_subtype_val.comp continuous_fst).eval continuous_snd
  obtain ⟨δ, hd, h⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hc) ε he
  refine ⟨δ,hd, fun x y hxy f hf => ?_⟩
  have he' : dist ((⟨f,hf⟩ : K), x) (⟨f,hf⟩, y) < δ := by simpa [Prod.dist_eq] using hxy
  exact h he'

lemma compact_closure {S : Set NodalPath} {B : ℝ}
    (hb : ∀ f ∈ S, ∀ t, |f t| ≤ B)
    (he : ∀ ε : ℝ, 0 < ε → ∃ δ > 0,
      ∀ s t : Square, dist s t < δ → ∀ f ∈ S, dist (f s) (f t) < ε) :
    IsCompact (closure S) := by
  have h : UniformEquicontinuous (fun (f : S) (t : Square) => f.val t) := by
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    obtain ⟨δ, hδ, he'⟩ := he ε hε
    exact ⟨δ, hδ, fun s t hst f => he' s t hst f.val f.property⟩
  have : T2Space (UniformOnFun Square ℝ {K | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering (eq_univ_of_forall fun x =>
      mem_sUnion.mpr ⟨univ, isCompact_univ, mem_univ x⟩)
  exact ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
    (F := (fun (f : NodalPath) (t : Square) => f t)) (𝔖 := {K | IsCompact K})
    (fun _ hK => hK) ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
    (fun K _ => h.equicontinuous.equicontinuousOn K)
    (fun _ _ t _ => ⟨Icc (-B) B, isCompact_Icc, fun f hf => abs_le.mp (hb f hf t)⟩)

def meshFamily (μ : Measure Wave) (A : ℝ) (K : ℕ → Set NodalPath) : Set NodalPath :=
  {f | ∃ n u, RegularLength u ∧ Controls (onGrid μ n u) n A ∧ f ∈ K n ∧ f = sheet μ n u}

lemma mesh_family_compact {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    (hl : LocalMean μ) {A : ℝ} (ha : 0 ≤ A) {K : ℕ → Set NodalPath}
    (hK : ∀ n, IsCompact (K n)) : IsCompact (closure (meshFamily μ A K)) := by
  apply compact_closure (B := 400 * A + 2 * intensity μ)
  · rintro f ⟨n,u,hu,hg,_,rfl⟩ t
    rw [sheet_eq hw hl hu]
    exact grid_uniform_bound hw hl hu ha hg t
  intro ε hε
  have hj0 : Tendsto (fun j : ℕ => 800 * A * ratio^j) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ratio_pos.le ratio_small).const_mul (800 * A)
  have hs0 : Tendsto (fun n => 2 * slack μ n) atTop (𝓝 0) := by
    simpa using (slack_zero μ).const_mul 2
  obtain ⟨j,hj⟩ := (hj0.eventually (gt_mem_nhds (half_pos hε))).exists
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hs0.eventually (gt_mem_nhds (half_pos hε)))
  let m := max N (j+2)
  have hL := (Finset.range m).isCompact_biUnion (f := K) fun i _ => hK i
  obtain ⟨δ,hδ,hsmall⟩ := compact_modulus hL hε
  refine ⟨min δ (1 / (2 * 2^j)), lt_min hδ (by positivity), ?_⟩
  rintro s t hst f ⟨n,u,hu,hg,hK',rfl⟩
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hst
  rcases lt_or_ge n m with hn|hn
  · exact hsmall s t h1 _ (mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr hn, hK'⟩)
  have hnj : j+2 ≤ n := (le_max_right _ _).trans hn
  have hnn := hN n ((le_max_left _ _).trans hn)
  have hsum : 800 * A * ratio^j + 2 * slack μ n < ε := (add_lt_add hj hnn).trans_eq (add_halves ε)
  rw [Real.dist_eq, sheet_eq hw hl hu, sheet_eq hw hl hu, abs_lt]
  have hts : dist t s < 1 / (2 * 2^j : ℝ) := by rwa [dist_comm]
  exact ⟨by linarith [grid_upper hw hl hu ha hg hnj hts],
    (grid_upper hw hl hu ha hg hnj h2).trans_lt hsum⟩

lemma one_compact {P : Measure Wave} [IsProbabilityMeasure P]
    {f : Wave → NodalPath} (hf : AEMeasurable f P)
    {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ K : Set NodalPath, IsCompact K ∧ P {u | f u ∉ K} ≤ ε := by
  obtain ⟨K, hK, h⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (isTightMeasureSet_singleton (μ := P.map f)) ε he
  have hl := h (P.map f) rfl
  rw [Measure.map_apply_of_aemeasurable hf hK.isClosed.measurableSet.compl] at hl
  exact ⟨K, hK, hl⟩

lemma choose_height {μ : Measure Wave} [IsProbabilityMeasure μ] {C : ℝ}
    (hc : 0 ≤ C) (hm : BlockMoments μ C) {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ A > 0, ∀ n, μ {u | ¬ Controls (onGrid μ n u) n A} ≤ ε := by
  obtain ⟨r, _, hr, hr'⟩ := ENNReal.lt_iff_exists_real_btwn.mp he
  have hp := ENNReal.ofReal_pos.mp hr
  have ht : Tendsto (fun A : ℝ => C / A^4 * ((1-loss)⁻¹)^2) atTop (𝓝 0) := by
    simpa only [zero_mul] using ((tendsto_const_nhds (x := C)).div_atTop
      (tendsto_pow_atTop (by decide : (4:ℕ) ≠ 0))).mul_const (((1-loss)⁻¹)^2)
  obtain ⟨A,ha,hA⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (ht.eventually (gt_mem_nhds hp))).exists
  refine ⟨A,ha,fun n => ?_⟩
  rw [← ofReal_measureReal]
  exact (ENNReal.ofReal_le_ofReal ((control_failure hm hc ha n).trans hA.le)).trans hr'.le

lemma mesh_tight {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    (hl : LocalMean μ) {C : ℝ} (hc : 0 ≤ C) (hm : BlockMoments μ C)
    {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ K : Set NodalPath, IsCompact K ∧ ∀ n, μ {u | sheet μ n u ∉ K} ≤ ε := by
  have hhalf := ENNReal.half_pos he.ne'
  obtain ⟨A,ha,hA⟩ := choose_height hc hm hhalf
  choose K hK hlow using fun n => one_compact (sheet_meas hw hl n) hhalf
  refine ⟨closure (meshFamily μ A K), mesh_family_compact hw hl ha.le hK, fun n => ?_⟩
  refine le_trans ?_ ((add_le_add (hA n) (hlow n)).trans_eq (ENNReal.add_halves ε))
  refine le_trans ?_ (measure_union_le _ _)
  apply measure_mono_ae
  filter_upwards [regular_length_ae hw hl] with u hu hn
  by_cases hg : Controls (onGrid μ n u) n A
  · exact Or.inr fun hk => hn (subset_closure ⟨n,u,hu,hg,hk,rfl⟩)
  · exact Or.inl hg

/-! Changing the radius and the underlying probability space. -/

def freq (E : ℝ) := 2 * Real.pi * Real.sqrt E

lemma freq_pos {E : ℝ} (he : 1 < E) : 0 < freq E := by
  have : 0 < E := by linarith
  unfold freq
  positivity

lemma freq_ge {E : ℝ} (he : 1 < E) : 1 ≤ freq E :=
  one_le_mul_of_one_le_of_one_le
    (by linarith [Real.pi_gt_three] : 1 ≤ 2 * Real.pi) (Real.one_le_sqrt.mpr he.le)

lemma dyadic_radius {E : ℝ} (he : 1 < E) : ∃ n : ℕ, freq E ≤ 2^n ∧ (2:ℝ)^n ≤ 2 * freq E := by
  obtain ⟨n,h1,h2⟩ := exists_nat_pow_near (freq_ge he) (by norm_num : (1:ℝ) < 2)
  refine ⟨n+1,h2.le,?_⟩
  rw [pow_succ, mul_comm]
  exact mul_le_mul_of_nonneg_left h1 (by norm_num)

def gain (E : ℝ) (n : ℕ) :=
  Real.sqrt (512 * Real.pi / Real.log E) * scale n / freq E

lemma gain_bound : ∃ D : ℝ, ∀ᶠ E in atTop,
    ∀ n : ℕ, (2:ℝ)^n ≤ 2 * freq E → gain E n ∈ Icc 0 D := by
  let L := (Real.log (4 * Real.pi) + 1 + Real.log 2) / Real.log 2
  refine ⟨2 * Real.sqrt (512 * Real.pi * L), ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with E he
  intro n hn
  have he1 : 1 < E := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le he
  have hlog : 1 ≤ Real.log E := by
    simpa using (Real.log_le_log (Real.exp_pos 1) he)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl4 : 0 < Real.log (4 * Real.pi) := Real.log_pos (by linarith [Real.pi_gt_three])
  have he0 : 0 < E := by linarith
  have he2 : Real.sqrt E ≤ E := by
    nlinarith [Real.sq_sqrt he0.le, Real.sqrt_nonneg E]
  have h' : (2:ℝ)^n ≤ 4 * Real.pi * E := by
    apply hn.trans
    unfold freq
    rw [← mul_assoc, ← mul_assoc]
    convert mul_le_mul_of_nonneg_left he2 (show 0 ≤ 4 * Real.pi by positivity) using 1
    ring
  have hnl := Real.log_le_log (by positivity) h'
  rw [Real.log_pow, Real.log_mul (by positivity) he0.ne'] at hnl
  have hl : 0 < Real.log E := Real.log_pos he1
  have hn' : ((n:ℝ)+1) / Real.log E ≤ L := by
    rw [div_le_div_iff₀ hl hl2]
    nlinarith [mul_le_mul_of_nonneg_left hlog hl4.le,
      mul_le_mul_of_nonneg_left hlog hl2.le]
  have hr := freq_pos he1
  have haux : Real.sqrt (512 * Real.pi / Real.log E) * Real.sqrt ((n:ℝ)+1) ≤
      Real.sqrt (512 * Real.pi * L) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hn' (by positivity)
  unfold gain scale
  refine ⟨by positivity, ?_⟩
  calc
    _ = ((2:ℝ)^n / freq E) *
        (Real.sqrt (512 * Real.pi / Real.log E) * Real.sqrt ((n:ℝ)+1)) := by ring
    _ ≤ _ := mul_le_mul ((div_le_iff₀ hr).mpr hn) haux (by positivity) (by norm_num)

def shrink (r : unitInterval) (t : Square) : Square := (r * t.1, r * t.2)

def transform (p : ℝ × unitInterval × NodalPath) : NodalPath :=
  ⟨fun t => p.1 * p.2.2 (shrink p.2.1 t),
    continuous_const.mul (p.2.2.continuous.comp (by unfold shrink; fun_prop))⟩

lemma transform_cont : Continuous transform := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (ℝ × unitInterval × NodalPath) × Square =>
    p.1.1 * p.1.2.2 (shrink p.1.2.1 p.2))
  exact (continuous_fst.comp continuous_fst).mul
    ((continuous_snd.comp (continuous_snd.comp continuous_fst)).eval (by unfold shrink; fun_prop))

lemma freq_push {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {E : ℝ} (he : 1 < E) (B : Plane → Ω → ℝ)
    (hg : IsGaussianProcess B P)
    (hm : ∀ x, (∫ ω, B x ω ∂P) = 0)
    (hc : ∀ x y, covariance (B x) (B y) P = berryCovariance E x y)
    (hs : ∀ᵐ ω ∂P, ∀ k : ℕ, ContDiff ℝ k (fun x => B x ω)) :
    ∃ f : Ω → Wave, Measurable f ∧ IsWaveLaw (P.map f) ∧
      (∀ᵐ ω ∂P, ∀ x, readWave (freq E • x) (f ω) = B x ω) := by
  let d : Plane → Plane := fun x => (freq E)⁻¹ • x
  have hr := freq_pos he
  have hd (x y : Plane) : covariance (B (d x)) (B (d y)) P = besselZero (dist x y) := by
    rw [hc]
    change besselZero (freq E * dist ((freq E)⁻¹ • x) ((freq E)⁻¹ • y)) = _
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), ← mul_assoc,
      mul_inv_cancel₀ hr.ne', one_mul]
  obtain ⟨f,hf,hfe,hw⟩ := push_wave P (B ∘ d) (hg.comp_right d) (fun x => hm _)
    hd (hs.mono fun ω h k => (h k).comp (show ContDiff ℝ k d by unfold d; fun_prop))
  refine ⟨f,hf,hw,?_⟩
  filter_upwards [hfe] with ω h x
  simpa only [Function.comp_apply,d,inv_smul_smul₀ hr.ne'] using h (freq E • x)

open scoped Pointwise in
lemma scale_length {R : ℝ} (hr : 0 < R) (u : Wave) (t : Square) :
    tally u (R * t.1) (R * t.2) = R * nodalLength (fun x => readWave (R • x) u) t := by
  let A := rectangle t ∩ {x | readWave (R • x) u = 0}
  have he : roots u (box 0 0 (R * t.1) (R * t.2)) = R • A := by
    rw [← Set.image_smul]
    ext x
    constructor
    · rintro ⟨⟨hx,hy⟩,hz⟩
      have he : R • R⁻¹ • x = x := smul_inv_smul₀ hr.ne' x
      refine ⟨R⁻¹ • x, ⟨?_, by change readWave (R • R⁻¹ • x) u = 0; rw [he]; exact hz⟩, he⟩
      change R⁻¹ * x 0 ∈ Icc 0 (t.1 : ℝ) ∧ R⁻¹ * x 1 ∈ Icc 0 (t.2 : ℝ)
      exact ⟨⟨mul_nonneg (inv_nonneg.mpr hr.le) hx.1, (inv_mul_le_iff₀ hr).mpr hx.2⟩,
        ⟨mul_nonneg (inv_nonneg.mpr hr.le) hy.1, (inv_mul_le_iff₀ hr).mpr hy.2⟩⟩
    · rintro ⟨y,⟨⟨hx,hy⟩,hz⟩,rfl⟩
      exact ⟨⟨⟨mul_nonneg hr.le hx.1, mul_le_mul_of_nonneg_left hx.2 hr.le⟩,
        ⟨mul_nonneg hr.le hy.1, mul_le_mul_of_nonneg_left hy.2 hr.le⟩⟩,hz⟩
  unfold tally countBox mass
  rw [he, Measure.hausdorffMeasure_smul₀ zero_le_one hr.ne', NNReal.rpow_one]
  change ((↑‖R‖₊ : ℝ≥0∞) * μH[1] A).toReal = _
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnnorm, Real.norm_eq_abs, abs_of_pos hr]
  rfl

lemma pulled_length {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {μ : Measure Wave} {f : Ω → Wave} (hf : MeasurePreserving f P μ)
    {E : ℝ} (he : 1 < E) {B : Plane → Ω → ℝ}
    (hb : ∀ᵐ ω ∂P, ∀ x, readWave (freq E • x) (f ω) = B x ω) :
    ∀ᵐ ω ∂P, ∀ t : Square, center μ (f ω) (freq E * t.1) (freq E * t.2) =
      freq E * (nodalLength (fun x => B x ω) t -
        ∫ η, nodalLength (fun x => B x η) t ∂P) := by
  have hr := freq_pos he
  have h : ∀ᵐ ω ∂P, ∀ t : Square, tally (f ω) (freq E * t.1) (freq E * t.2) =
      freq E * nodalLength (fun x => B x ω) t := by
    filter_upwards [hb] with ω hω t
    rw [scale_length hr]
    exact congrArg (fun g => freq E * nodalLength g t) (funext hω)
  filter_upwards [h] with ω hω t
  unfold center avgBox
  rw [hω, mul_sub, ← integral_const_mul, ← hf.map_eq]
  rw [integral_map hf.measurable.aemeasurable (show Measurable (fun u => tally u (freq E * t.1) (freq E * t.2)) from meas_count _ _ _ _).aestronglyMeasurable]
  exact congrArg (_ - ·) (integral_congr_ae (h.mono fun _ hu => hu t))

def dilate (E : ℝ) (n : ℕ) (h : freq E ≤ 2^n) (he : 1 < E) : unitInterval :=
  ⟨freq E / 2^n, div_nonneg (freq_pos he).le (by positivity),
    (div_le_one (by positivity : (0:ℝ) < 2^n)).mpr h⟩

lemma shrink_cancel {E : ℝ} {n : ℕ} (h : freq E ≤ 2^n) (he : 1 < E) (s : unitInterval) :
    (2:ℝ)^n * ((dilate E n h he * s : unitInterval) : ℝ) = freq E * s := by
  change (2:ℝ)^n * (freq E / 2^n * s) = _
  field_simp

lemma scaled_sheet {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ) (hl : LocalMean μ)
    {f : Ω → Wave} (hf : MeasurePreserving f P μ)
    {E : ℝ} (he : 1 < E) {B : Plane → Ω → ℝ}
    (hb : ∀ᵐ ω ∂P, ∀ x, readWave (freq E • x) (f ω) = B x ω)
    (n : ℕ) (hn : freq E ≤ 2^n) :
    ∀ᵐ ω ∂P, ∀ t : Square,
      transform (gain E n, dilate E n hn he, sheet μ n (f ω)) t =
        normalizedNodalLength P E B t ω := by
  have hr := freq_pos he
  have hs := scale_pos n
  have hfu : ∀ᵐ ω ∂P, RegularLength (f ω) :=
    ae_of_ae_map hf.measurable.aemeasurable (by rw [hf.map_eq]; exact regular_length_ae hw hl)
  filter_upwards [hfu, pulled_length P hf he hb] with ω hω hc t
  change gain E n * sheet μ n (f ω) (shrink (dilate E n hn he) t) = _
  rw [sheet_eq hw hl hω, valAt]
  simp only [shrink, shrink_cancel hn he, hc, normalizedNodalLength, gain]
  field_simp

def FieldData {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (E : ℝ)
    (B : Plane → Ω → ℝ) : Prop :=
  IsGaussianProcess B P ∧ (∀ x, (∫ ω, B x ω ∂P) = 0) ∧
    (∀ x y, covariance (B x) (B y) P = berryCovariance E x y) ∧
    (∀ᵐ ω ∂P, ∀ k : ℕ, ContDiff ℝ k (fun x => B x ω))

lemma unit_model {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {E : ℝ} (he : 1 < E) (B : Plane → Ω → ℝ) (hb : FieldData P E B) :
    ∃ μ : Measure Wave, IsProbabilityMeasure μ ∧ IsWaveLaw μ := by
  obtain ⟨f,hf,hw,_⟩ := freq_push P he B hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
  exact ⟨P.map f, Measure.isProbabilityMeasure_map hf.aemeasurable, hw⟩

lemma realize_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ) (hl : LocalMean μ)
    {E : ℝ} (he : 1 < E) (B : Plane → Ω → ℝ) (hb : FieldData P E B) :
    ∃ X : Ω → NodalPath, AEMeasurable X P ∧
      (∀ᵐ ω ∂P, ∀ t, X ω t = normalizedNodalLength P E B t ω) ∧
      ∃ (n : ℕ) (r : unitInterval) (f : Ω → Wave),
        (2:ℝ)^n ≤ 2 * freq E ∧ MeasurePreserving f P μ ∧
        ∀ ω, X ω = transform (gain E n, r, sheet μ n (f ω)) := by
  obtain ⟨f,hf,hw',he'⟩ := freq_push P he B hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
  have : IsProbabilityMeasure (P.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
  have hp : MeasurePreserving f P μ := ⟨hf, wave_law_unique hw' hw⟩
  obtain ⟨n,h1,h2⟩ := dyadic_radius he
  let r := dilate E n h1 he
  let X := fun ω => transform (gain E n, r, sheet μ n (f ω))
  refine ⟨X, ?_, scaled_sheet P hw hl hp he he' n h1, n,r,f,h2,hp,fun _ => rfl⟩
  have hs := (sheet_meas hw hl n).comp_quasiMeasurePreserving hp.quasiMeasurePreserving
  exact transform_cont.measurable.comp_aemeasurable
    (aemeasurable_const.prodMk (aemeasurable_const.prodMk hs))

/-- Use the wave at energy two to choose a single reference law. Every
energy is pulled back from this law. The compact sets for all dyadic radii
are enlarged by a compact family of restrictions and scalar multiples,
giving one compact set on an entire real tail. -/
lemma family_of_blocks
    (h : ∀ (μ : Measure Wave) [IsProbabilityMeasure μ], IsWaveLaw μ →
      LocalMean μ ∧ ∃ C : ℝ, 0 ≤ C ∧ BlockMoments μ C)
    {Ω : Type*} [MeasurableSpace Ω] (P : ℝ → Measure Ω) (B : ℝ → Plane → Ω → ℝ)
    (hb : ∀ E > 1, IsProbabilityMeasure (P E) ∧ FieldData (P E) E (B E)) :
    ∃ X : ℝ → Ω → NodalPath,
      (∀ E > 1, AEMeasurable (X E) (P E) ∧
        (∀ᵐ ω ∂P E, ∀ t, X E ω t = normalizedNodalLength (P E) E (B E) t ω)) ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set NodalPath, IsCompact K ∧
        ∀ᶠ E in atTop, P E {ω | X E ω ∉ K} ≤ ε := by
  have he2 : (1:ℝ) < 2 := by norm_num
  have : IsProbabilityMeasure (P 2) := (hb 2 he2).1
  obtain ⟨μ,hμ,hw⟩ := unit_model (P 2) he2 (B 2) (hb 2 he2).2
  obtain ⟨hl,C,hc,hm⟩ := h μ hw
  have hex := fun (E : ℝ) (he : 1 < E) => @realize_one Ω _ (P E) (hb E he).1 μ hμ hw hl
    E he (B E) (hb E he).2
  let X : ℝ → Ω → NodalPath := fun E => if he : 1 < E then (hex E he).choose else fun _ => 0
  have hx (E : ℝ) (he : 1 < E) : X E = (hex E he).choose := dif_pos he
  refine ⟨X,?_,?_⟩
  · intro E he
    rw [hx E he]
    exact ⟨(hex E he).choose_spec.1,(hex E he).choose_spec.2.1⟩
  intro ε hε
  obtain ⟨K,hK,hprob⟩ := mesh_tight hw hl hc hm hε
  obtain ⟨D,hD⟩ := gain_bound
  let S := Icc (0:ℝ) D ×ˢ (univ : Set unitInterval) ×ˢ K
  have hs : IsCompact S := isCompact_Icc.prod (isCompact_univ.prod hK)
  refine ⟨transform '' S,hs.image transform_cont,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),hD] with E he hd
  obtain ⟨n,r,f,hn,hf,hg⟩ := (hex E he).choose_spec.2.2
  rw [hx E he]
  refine le_trans (measure_mono ?_) ((hf.measure_preimage_le
    {u | sheet μ n u ∉ K}).trans (hprob n))
  intro ω hω hm'
  exact hω ⟨(gain E n,r,sheet μ n (f ω)),⟨hd n hn,mem_univ _,hm'⟩,(hg ω).symm⟩

/-! Finite expected length from first-order approximation and Gaussian
increments. For symmetric increments, independence from the central value
is exact at every mesh width. -/

lemma jzero : besselZero 0 = 1 := by
  have h : 2 * Real.pi ≠ 0 := by positivity
  simp [besselZero, h]

lemma jlower (r : ℝ) : 1 - r^2/2 ≤ besselZero r := by
  have hp : 0 < 2 * Real.pi := by positivity
  have hi : ∀ t : ℝ, 1 - r^2/2 ≤ Real.cos (r * Real.cos t) := by
    intro t
    refine le_trans ?_ Real.one_sub_sq_div_two_le_cos
    rw [mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left (show Real.cos t ^ 2 ≤ 1 from Real.cos_sq_le_one t) (sq_nonneg r)]
  unfold besselZero
  rw [le_div_iff₀ hp]
  have h := intervalIntegral.integral_mono_on (μ := volume) hp.le
    (intervalIntegrable_const (c := 1 - r^2/2))
    ((show Continuous (fun t => Real.cos (r * Real.cos t)) by fun_prop).intervalIntegrable _ _)
    (fun x _ => hi x)
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using h

lemma jlip (r s : ℝ) : |besselZero r - besselZero s| ≤ |r - s| := by
  have hp : 0 < 2 * Real.pi := by positivity
  have hi (x : ℝ) : IntervalIntegrable (fun t => Real.cos (x * Real.cos t))
      volume 0 (2 * Real.pi) := Continuous.intervalIntegrable (by fun_prop) _ _
  unfold besselZero
  rw [← sub_div, ← intervalIntegral.integral_sub (hi r) (hi s), abs_div, abs_of_pos hp,
    div_le_iff₀ hp, ← Real.norm_eq_abs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
    (b := 2*Real.pi) (C := |r - s|) (f := fun θ =>
      Real.cos (r * Real.cos θ) - Real.cos (s * Real.cos θ)) (by
        intro θ _
        rw [Real.norm_eq_abs]
        apply le_trans (Real.abs_cos_sub_cos_le _ _)
        rw [← sub_mul, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
  simpa only [sub_zero, abs_of_pos hp] using h

lemma read_var {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ) (x : Plane) :
    variance (readWave x) μ = 1 := by
  rw [← covariance_self (read_meas x).aemeasurable, hw.2.2, dist_self, jzero]

lemma read_std {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ) (x : Plane) :
    μ.map (readWave x) = gaussianReal 0 1 := by
  rw [(hw.1.hasGaussianLaw_eval x).map_eq_gaussianReal, hw.2.1, read_var hw]
  simp

lemma read_lp {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ) (x : Plane) :
    MemLp (readWave x) 2 μ := (hw.1.hasGaussianLaw_eval x).memLp (by norm_num)

lemma incr_var {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    (x y : Plane) :
    (∫ u, (readWave x u - readWave y u)^2 ∂μ) ≤ dist x y ^ 2 := by
  have hz : (∫ u, readWave x u - readWave y u ∂μ) = 0 := by
    rw [integral_sub (hw.1.hasGaussianLaw_eval x).integrable (hw.1.hasGaussianLaw_eval y).integrable,
      hw.2.1, hw.2.1, sub_zero]
  rw [← variance_of_integral_eq_zero (show AEMeasurable (fun u => readWave x u - readWave y u) μ from
      ((read_meas x).sub (read_meas y)).aemeasurable) hz,
    variance_fun_sub (read_lp hw x) (read_lp hw y), read_var hw, read_var hw, hw.2.2]
  linarith [jlower (dist x y)]

lemma incr_indep {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    (x y z : Plane) (h : dist x z = dist y z) :
    IndepFun (fun u => readWave x u - readWave y u) (readWave z) μ := by
  classical
  apply HasGaussianLaw.indepFun_of_covariance_eq_zero
  · let s : Finset Plane := {x,y,z}
    let L : (s → ℝ) →L[ℝ] ℝ × ℝ :=
      ((ContinuousLinearMap.proj (⟨x, by simp [s]⟩ : s) : (s → ℝ) →L[ℝ] ℝ) -
        ContinuousLinearMap.proj (⟨y, by simp [s]⟩ : s)).prod
          (ContinuousLinearMap.proj (⟨z, by simp [s]⟩ : s))
    exact (hw.1.hasGaussianLaw s).map L
  · rw [covariance_fun_sub_left (read_lp hw x) (read_lp hw y) (read_lp hw z),
      hw.2.2, hw.2.2, h, sub_self]

lemma std_interval {r : ℝ} (hr : 0 ≤ r) :
    (gaussianReal 0 1) {x : ℝ | |x| ≤ r} ≤ ENNReal.ofReal (2*r) := by
  have h1 : ∀ x, gaussianPDFReal 0 1 x ≤ 1 := by
    intro x
    have hp : 1 ≤ Real.sqrt (2 * Real.pi * ((1:ℝ≥0):ℝ)) :=
      Real.one_le_sqrt.mpr (by simp; linarith [Real.pi_gt_three])
    apply mul_le_one₀ (inv_le_one_of_one_le₀ hp) (Real.exp_nonneg _)
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity))
  have hs : {x : ℝ | |x| ≤ r} = Icc (-r) r := by ext x; exact abs_le (a := x) (b := r)
  rw [hs, gaussianReal_apply_eq_integral _ one_ne_zero]
  apply ENNReal.ofReal_le_ofReal
  have h := setIntegral_mono_on (μ := volume) (s := Icc (-r) r)
    (integrable_gaussianPDFReal 0 1).integrableOn (integrableOn_const measure_Icc_lt_top.ne (C := (1:ℝ)))
    measurableSet_Icc (fun x _ => h1 x)
  rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le (by linarith)] at h
  linarith

lemma indep_window {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hx : Measurable X) (hy : Measurable Y)
    (hst : P.map X = gaussianReal 0 1) (hi : IndepFun Y X P)
    (hy2 : MemLp Y 2 P) {r : ℝ} (hr : 0 < r)
    (hb : (∫ ω, (Y ω)^2 ∂P) ≤ (2*r)^2) :
    P {ω | |X ω| ≤ 3*r + |Y ω|} ≤ ENNReal.ofReal (10*r) := by
  let A := {p : ℝ × ℝ | |p.2| ≤ 3*r + |p.1|}
  have ha : MeasurableSet A :=
    measurableSet_le measurable_snd.abs (measurable_const.add measurable_fst.abs)
  have he : P {ω | |X ω| ≤ 3*r + |Y ω|} = ((P.map Y).prod (gaussianReal 0 1)) A := by
    rw [← hst, ← hi.map_prod_eq_prod_map_map hy.aemeasurable hx.aemeasurable,
      Measure.map_apply (hy.prodMk hx) ha]
    rfl
  have habs : (∫ ω, |Y ω| ∂P) ≤ 2*r := by
    have hm := (hy2.integrable (by norm_num)).abs
    have h : (∫ ω, 4*r * |Y ω| ∂P) ≤ ∫ ω, (Y ω)^2 + (2*r)^2 ∂P := by
      refine integral_mono (hm.const_mul _) (hy2.integrable_sq.add (integrable_const _)) ?_
      intro ω
      dsimp only
      nlinarith [sq_nonneg (|Y ω| - 2*r), sq_abs (Y ω)]
    rw [integral_const_mul, integral_add hy2.integrable_sq (integrable_const _),
      integral_const, probReal_univ, one_smul] at h
    nlinarith
  rw [he, Measure.prod_apply ha]
  refine le_trans (lintegral_mono (g := fun y : ℝ => ENNReal.ofReal (2*(3*r+|y|))) ?_) ?_
  · intro y
    exact std_interval (by positivity : 0 ≤ 3*r + |y|)
  rw [lintegral_map (by fun_prop) hy]
  have hm := (hy2.integrable (by norm_num)).abs
  have hm' : Integrable (fun ω => 2*(3*r+|Y ω|)) P :=
    ((integrable_const (3*r)).add hm).const_mul (2:ℝ)
  rw [← ofReal_integral_eq_lintegral_ofReal
    hm' (Eventually.of_forall fun _ => by positivity)]
  rw [integral_const_mul, integral_add (integrable_const _) hm, integral_const,
    probReal_univ, one_smul]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-! All derivative orders on a line have uniformly bounded first moments.
Use finite differences so that differentiating expectations is unnecessary. -/

def stepSize (n : ℕ) : ℝ := (1/2:ℝ)^n

lemma step_pos (n : ℕ) : 0 < stepSize n := by unfold stepSize; positivity

lemma step_zero : Tendsto stepSize atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

def slopeAt (h : ℝ) (f : ℝ → ℝ) (t : ℝ) := (f (t+h) - f t) / h

def diffN (h : ℝ) : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f => f
  | k+1, f => diffN h k (slopeAt h f)

def SmoothLine (f : ℝ → ℝ) : Prop := ∀ n : ℕ, ContDiff ℝ n f

lemma smooth_diff {f : ℝ → ℝ} (hf : SmoothLine f) (k : ℕ) :
    Differentiable ℝ (iteratedDeriv k f) := by
  apply ContDiff.differentiable_iteratedDeriv'
  simpa only [Nat.cast_add, Nat.cast_one] using hf (k+1)

lemma diffN_mvt {f : ℝ → ℝ} (hf : SmoothLine f) {h : ℝ} (hh : 0 < h) (t : ℝ) (k : ℕ) :
    ∃ z ∈ Icc t (t+k*h), diffN h k f t = iteratedDeriv k f z := by
  induction k generalizing f with
  | zero => exact ⟨t,by simp, by simp [diffN]⟩
  | succ k ih =>
    have hf' : SmoothLine (slopeAt h f) := by
      intro n
      have hd := hf n
      unfold slopeAt
      fun_prop
    obtain ⟨x,hx,he⟩ := ih hf'
    have hd := smooth_diff hf k
    obtain ⟨z,hz,hv⟩ := exists_deriv_eq_slope (iteratedDeriv k f)
      (show x < x+h by linarith) hd.continuous.continuousOn hd.differentiableOn
    have hc : ContDiff ℝ k (fun t => f (t+h)) := (hf k).comp (by fun_prop)
    refine ⟨z,⟨hx.1.trans hz.1.le,?_⟩,?_⟩
    · rw [Nat.cast_succ]
      linarith [hx.2,hz.2]
    rw [diffN, he, iteratedDeriv_succ, hv, add_sub_cancel_left]
    unfold slopeAt
    rw [iteratedDeriv_div_const, iteratedDeriv_fun_sub hc.contDiffAt (hf k).contDiffAt,
      iteratedDeriv_comp_add_const]

lemma diffN_tendsto {f : ℝ → ℝ} (hf : SmoothLine f) (k : ℕ) (t : ℝ) :
    Tendsto (fun n => diffN (stepSize n) k f t) atTop (𝓝 (iteratedDeriv k f t)) := by
  choose z hz he using fun n => diffN_mvt hf (step_pos n) t k
  have ha : Tendsto (fun n => t + k * stepSize n) atTop (𝓝 t) := by
    simpa using (step_zero.const_mul (k:ℝ)).const_add t
  have ht : Tendsto z atTop (𝓝 t) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds ha (fun n => (hz n).1) (fun n => (hz n).2)
  exact (((smooth_diff hf k).continuous.tendsto t).comp ht).congr
    (fun n => (he n).symm)

lemma diffN_meas {Ω : Type*} [MeasurableSpace Ω] {F : Ω → ℝ → ℝ}
    (hf : Measurable (Function.uncurry F)) (h : ℝ) (k : ℕ) :
    Measurable (fun p : Ω × ℝ => diffN h k (F p.1) p.2) := by
  induction k generalizing F with
  | zero => exact hf
  | succ k ih =>
    apply ih (F := fun u => slopeAt h (F u))
    exact ((hf.comp (measurable_fst.prodMk (measurable_snd.add_const h))).sub hf).div_const h

lemma der_joint {Ω : Type*} [MeasurableSpace Ω] {F : Ω → ℝ → ℝ}
    (hf : Measurable (Function.uncurry F)) (hs : ∀ u, SmoothLine (F u)) (k : ℕ) :
    Measurable (fun p : Ω × ℝ => iteratedDeriv k (F p.1) p.2) :=
  measurable_of_tendsto_metrizable (fun n => diffN_meas hf (stepSize n) k)
    (tendsto_pi_nhds.mpr fun p => diffN_tendsto (hs p.1) k p.2)

lemma fatou_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : ℕ → Ω → ℝ≥0∞} {L : Ω → ℝ≥0∞} {C : ℝ≥0∞}
    (hf : ∀ n, Measurable (F n))
    (ht : ∀ u, L u ≤ liminf (fun n => F n u) atTop)
    (hb : ∀ n, (∫⁻ u, F n u ∂P) ≤ C) :
    (∫⁻ u, L u ∂P) ≤ C := by
  refine (lintegral_mono ht).trans ((lintegral_liminf_le hf).trans ?_)
  exact liminf_le_of_frequently_le' (Eventually.of_forall hb).frequently

def rad (w : ℝ → ℝ) (s t θ : ℝ) := Real.cos ((s-t)*Real.cos θ) * w θ

def spectrum (w : ℝ → ℝ) (s t : ℝ) :=
  (∫ θ in (0:ℝ)..(2 * Real.pi), rad w s t θ) / (2*Real.pi)

def Spectral (μ : Measure Wave) (F : Wave → ℝ → ℝ) (w : ℝ → ℝ) : Prop :=
  Continuous w ∧ (∀ θ, w θ ∈ Icc (0:ℝ) 1) ∧
  (∀ s, MemLp (fun u => F u s) 2 μ) ∧
  ∀ s t, (∫ u, F u s * F u t ∂μ) = spectrum w s t

def tilt (h : ℝ) (w : ℝ → ℝ) (θ : ℝ) :=
  w θ * ((2 - 2 * Real.cos (h * Real.cos θ)) / h^2)

lemma tilt_unit {h : ℝ} (hh : 0 < h) {w : ℝ → ℝ} (hw : ∀ θ, w θ ∈ Icc (0:ℝ) 1)
    (θ : ℝ) : tilt h w θ ∈ Icc (0:ℝ) 1 := by
  have ha : 0 ≤ 2 - 2 * Real.cos (h * Real.cos θ) := by
    linarith [Real.cos_le_one (h * Real.cos θ)]
  have hb : 2 - 2 * Real.cos (h * Real.cos θ) ≤ h^2 := by
    have h1 : 1 - (h * Real.cos θ)^2/2 ≤ Real.cos (h * Real.cos θ) :=
      Real.one_sub_sq_div_two_le_cos
    rw [mul_pow] at h1
    linarith [mul_le_mul_of_nonneg_left
      (show Real.cos θ ^ 2 ≤ 1 from Real.cos_sq_le_one θ) (sq_nonneg h)]
  exact ⟨mul_nonneg (hw θ).1 (div_nonneg ha (sq_nonneg h)),
    mul_le_one₀ (hw θ).2 (div_nonneg ha (sq_nonneg h)) ((div_le_one (by positivity)).mpr hb)⟩

lemma tilt_rad (w : ℝ → ℝ) (s t h θ : ℝ) :
    (rad w (s+h) (t+h) θ - rad w (s+h) t θ -
      (rad w s (t+h) θ - rad w s t θ)) / h^2 = rad (tilt h w) s t θ := by
  unfold rad tilt
  rw [add_sub_add_right_eq_sub, show s+h-t = (s-t)+h by ring,
    show s-(t+h) = (s-t)-h by ring, add_mul, sub_mul (s-t),
    Real.cos_add, Real.cos_sub]
  ring

lemma tilt_spectrum {w : ℝ → ℝ} (hw : Continuous w) (s t h : ℝ) :
    (spectrum w (s+h) (t+h) - spectrum w (s+h) t -
      (spectrum w s (t+h) - spectrum w s t)) / h^2 = spectrum (tilt h w) s t := by
  have hi (x y : ℝ) : IntervalIntegrable (rad w x y) volume 0 (2*Real.pi) :=
    (show Continuous (rad w x y) by unfold rad; fun_prop).intervalIntegrable _ _
  unfold spectrum
  rw [← sub_div, ← sub_div, ← sub_div, div_right_comm,
    ← intervalIntegral.integral_sub (hi _ _) (hi _ _),
    ← intervalIntegral.integral_sub (hi _ _) (hi _ _),
    ← intervalIntegral.integral_sub ((hi _ _).sub (hi _ _)) ((hi _ _).sub (hi _ _)),
    ← intervalIntegral.integral_div]
  simp only [tilt_rad]

lemma spectral_step {μ : Measure Wave} {F : Wave → ℝ → ℝ} {w : ℝ → ℝ}
    (hf : Spectral μ F w) {h : ℝ} (hh : 0 < h) :
    Spectral μ (fun u => slopeAt h (F u)) (tilt h w) := by
  obtain ⟨hw,hr,h2,he⟩ := hf
  refine ⟨by unfold tilt; fun_prop, tilt_unit hh hr, fun s => ?_, fun s t => ?_⟩
  · simp only [slopeAt, div_eq_mul_inv]
    exact ((h2 (s+h)).sub (h2 s)).mul_const _
  have hi (s t : ℝ) : Integrable (fun u => F u s * F u t) μ :=
    (h2 s).integrable_mul (h2 t)
  have had (u : Wave) : slopeAt h (F u) s * slopeAt h (F u) t =
      (F u (s+h)*F u (t+h) - F u (s+h)*F u t -
        (F u s * F u (t+h) - F u s * F u t)) / h^2 := by unfold slopeAt; ring
  simp only [had]
  rw [integral_div, integral_sub ((hi _ _).sub' (hi _ _)) ((hi _ _).sub' (hi _ _)),
    integral_sub (hi _ _) (hi _ _), integral_sub (hi _ _) (hi _ _),
    he, he, he, he, tilt_spectrum hw]

lemma spectral_abs {μ : Measure Wave} [IsProbabilityMeasure μ]
    {F : Wave → ℝ → ℝ} {w : ℝ → ℝ} (hf : Spectral μ F w) (t : ℝ) :
    (∫⁻ u, ENNReal.ofReal |F u t| ∂μ) ≤ 1 := by
  obtain ⟨hw,hr,h2,he⟩ := hf
  have hp : 0 < 2*Real.pi := by positivity
  have hs : spectrum w t t ≤ 1 := by
    have hi := (show Continuous (rad w t t) by unfold rad; fun_prop).intervalIntegrable
      (0 : ℝ) (2*Real.pi) (μ := volume)
    have hu := intervalIntegral.integral_mono_on hp.le hi (intervalIntegrable_const (c := (1:ℝ)))
      (fun θ _ => by simpa [rad] using (hr θ).2)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hu
    exact (div_le_one hp).mpr hu
  have ha := ((h2 t).integrable (by norm_num)).abs
  have hq : Integrable (fun u => F u t * F u t) μ := (h2 t).integrable_mul (h2 t)
  have h : (∫ u, 2 * |F u t| ∂μ) ≤ (∫ u, F u t * F u t + 1 ∂μ) := by
    apply integral_mono (ha.const_mul _) (hq.add (integrable_const _))
    intro u
    dsimp
    nlinarith [sq_nonneg (|F u t|-1), sq_abs (F u t)]
  rw [integral_const_mul, integral_add hq (integrable_const _), he, integral_const,
    probReal_univ, one_smul] at h
  rw [← ofReal_integral_eq_lintegral_ofReal ha (Eventually.of_forall fun _ => abs_nonneg _)]
  exact ENNReal.ofReal_le_one.mpr (by linarith)

lemma spectral_iter {μ : Measure Wave} [IsProbabilityMeasure μ]
    {F : Wave → ℝ → ℝ} {w : ℝ → ℝ} (hf : Spectral μ F w) {h : ℝ} (hh : 0 < h)
    (k : ℕ) (t : ℝ) : (∫⁻ u, ENNReal.ofReal |diffN h k (F u) t| ∂μ) ≤ 1 := by
  induction k generalizing F w with
  | zero => exact spectral_abs hf _
  | succ k ih => exact ih (spectral_step hf hh)

def ray (γ : ℝ → Plane) (u : Wave) (s : ℝ) := readWave (γ s) u

lemma smooth_ray {γ : ℝ → Plane} (hg : ∀ k : ℕ, ContDiff ℝ k γ) (u : Wave) :
    SmoothLine (ray γ u) := fun k => (u.property k).comp (hg k)

lemma meas_ray {γ : ℝ → Plane} (hg : Continuous γ) :
    Measurable (Function.uncurry (ray γ)) := by
  have hc : Continuous (fun p : C(Plane, ℝ) × ℝ => p.1 (γ p.2)) :=
    continuous_fst.eval (hg.comp continuous_snd)
  exact hc.measurable.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)

lemma ray_spec {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    {γ : ℝ → Plane} (hd : Isometry γ) : Spectral μ (ray γ) (fun _ => 1) := by
  refine ⟨continuous_const, fun _ => ⟨zero_le_one, le_rfl⟩,
    fun t => read_lp hw _, fun s t => ?_⟩
  have he := hw.2.2 (γ s) (γ t)
  rw [covariance, hw.2.1, hw.2.1, hd.dist_eq, Real.dist_eq] at he
  simp only [sub_zero] at he
  rw [show (∫ u, ray γ u s * ray γ u t ∂μ) = _ from he]
  unfold besselZero spectrum rad
  rcases le_total t s with h|h
  · simp [abs_of_nonneg (sub_nonneg.mpr h)]
  · simp only [abs_of_nonpos (sub_nonpos.mpr h), neg_mul,Real.cos_neg,mul_one]

lemma ray_der_bound {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    {γ : ℝ → Plane} (hd : Isometry γ) (hg : ∀ k : ℕ, ContDiff ℝ k γ) (k : ℕ) (t : ℝ) :
    (∫⁻ u, ENNReal.ofReal |iteratedDeriv k (ray γ u) t| ∂μ) ≤ 1 := by
  refine fatou_bound (F := fun n u => ENNReal.ofReal |diffN (stepSize n) k (ray γ u) t|)
    (fun n => ?_) (fun u => ?_) (fun n => spectral_iter (ray_spec hw hd) (step_pos n) k t)
  · exact ((diffN_meas (meas_ray hd.continuous) (stepSize n) k).comp
      (measurable_id.prodMk measurable_const)).abs.ennreal_ofReal
  · exact (ENNReal.tendsto_ofReal ((diffN_tendsto (smooth_ray hg u) k t).abs)).liminf_eq.ge

/-! Many distinct zeros on a short interval force a small endpoint
or a large integral of a high derivative. -/

def HasRoots (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) : Prop :=
  ∃ T : Finset ℝ, n ≤ T.card ∧ ∀ t ∈ T, t ∈ Icc a b ∧ f t = 0

lemma roll_down {f : ℝ → ℝ} {a b : ℝ} {n : ℕ} (hf : Continuous f)
    (hz : HasRoots f a b (n+1)) : HasRoots (deriv f) a b n := by
  classical
  obtain ⟨T,ht,he⟩ := hz
  let A := (T ×ˢ T).filter fun p => p.1 < p.2
  have hw : ∀ p : ℝ × ℝ, ∃ z, p ∈ A → z ∈ Ioo p.1 p.2 ∧ deriv f z = 0 := by
    intro p
    by_cases hp : p ∈ A
    · obtain ⟨h,hlt⟩ := Finset.mem_filter.mp hp
      obtain ⟨h1,h2⟩ := Finset.mem_product.mp h
      obtain ⟨z,hz⟩ := exists_deriv_eq_zero hlt hf.continuousOn
        ((he _ h1).2.trans (he _ h2).2.symm)
      exact ⟨z,fun _ => hz⟩
    · exact ⟨0,fun h => (hp h).elim⟩
  choose z hz using hw
  refine ⟨A.image z,?_,?_⟩
  · have h : T.card ≤ (A.image z).card + 1 := by
      apply Finset.card_le_of_interleaved
      intro x hx y hy hxy _
      have hp : (x,y) ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hxy⟩
      exact ⟨z (x,y), Finset.mem_image_of_mem _ hp, (hz _ hp).1⟩
    exact Nat.le_of_succ_le_succ (ht.trans h)
  · intro t ht'
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht'
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    obtain ⟨⟨hl,hr⟩,hd⟩ := hz p hp
    exact ⟨⟨(he _ h1).1.1.trans hl.le, hr.le.trans (he _ h2).1.2⟩,hd⟩

lemma smooth_der {f : ℝ → ℝ} (hf : SmoothLine f) : SmoothLine (deriv f) := by
  intro n
  apply ContDiff.deriv'
  simpa only [Nat.cast_add, Nat.cast_one] using hf (n+1)

lemma smooth_d {f : ℝ → ℝ} (hf : SmoothLine f) : Differentiable ℝ f :=
  (hf 1).differentiable (by simp)

lemma root_bound {f : ℝ → ℝ} (hf : SmoothLine f) {a b : ℝ} {k : ℕ}
    (hz : HasRoots f a b (k+1)) {t : ℝ} (ht : t ∈ Icc a b) :
    |f t| ≤ (b-a)^k * ∫ x in Icc a b, |iteratedDeriv (k+1) f x| := by
  have hab := ht.1.trans ht.2
  induction k generalizing f t with
  | zero =>
    obtain ⟨T,hT,he⟩ := hz
    obtain ⟨s,hs⟩ := Finset.card_pos.mp hT
    obtain ⟨hs',hs0⟩ := he s hs
    have hc := (smooth_d (smooth_der hf)).continuous
    have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => (smooth_d hf x).hasDerivAt) (hc.intervalIntegrable s t)
    rw [hs0, sub_zero] at hft
    rw [pow_zero, one_mul, Nat.zero_add, iteratedDeriv_one, ← hft, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
    simp only [Real.norm_eq_abs]
    refine setIntegral_mono_set (hc.abs.integrableOn_Icc) (Eventually.of_forall fun _ =>
      abs_nonneg _) (Eventually.of_forall fun x hx => ?_)
    exact uIcc_subset_Icc hs' ht (uIoc_subset_uIcc hx)
  | succ k ih =>
    have hd := roll_down (smooth_d hf).continuous hz
    obtain ⟨T,hT,he⟩ := hz
    obtain ⟨s,hs⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    obtain ⟨hs',hs0⟩ := he s hs
    have hf' := smooth_der hf
    let C := (b-a)^k * ∫ x in Icc a b, |iteratedDeriv (k+1) (deriv f) x|
    have hu : ∀ x ∈ Icc a b, ‖deriv f x‖ ≤ C :=
      fun x hx => by rw [Real.norm_eq_abs]; exact ih hf' hd hx
    have hm := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun x _ => smooth_d hf x) hu (convex_Icc a b) hs' ht
    rw [hs0,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at hm
    have habs : |t-s| ≤ b-a := abs_le.mpr ⟨by linarith [ht.1,hs'.2],by linarith [ht.2,hs'.1]⟩
    refine hm.trans ((mul_le_mul_of_nonneg_left habs ((norm_nonneg _).trans (hu t ht))).trans_eq ?_)
    rw [iteratedDeriv_succ' (n := k+1),pow_succ]
    unfold C
    ring

lemma short_probability {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    {γ : ℝ → Plane} (hd : Isometry γ) (hg : ∀ k : ℕ, ContDiff ℝ k γ)
    (a : ℝ) {r : ℝ} (hr : 0 < r) :
    μ.real {u | HasRoots (ray γ u) a (a+r) 12} ≤ 3*r^6 := by
  let G := fun u t => ENNReal.ofReal |iteratedDeriv 12 (ray γ u) t|
  let Z := fun u => ∫⁻ t in Icc a (a+r), G u t
  have hm : Measurable (Function.uncurry G) :=
    (der_joint (meas_ray hd.continuous) (smooth_ray hg) 12).abs.ennreal_ofReal
  have hZ : Measurable Z := hm.lintegral_prod_right
  have he : (∫⁻ u, Z u ∂μ) ≤ ENNReal.ofReal r := by
    unfold Z
    rw [lintegral_lintegral_swap hm.aemeasurable]
    refine (lintegral_mono (g := fun _ => 1) (fun t => ray_der_bound hw hd hg 12 t)).trans ?_
    simp [Real.volume_Icc]
  let s := {u | |readWave (γ a) u| ≤ r^6}
  let t := {u | ENNReal.ofReal ((r^5)⁻¹) ≤ Z u}
  have hs : μ s ≤ ENNReal.ofReal (2*r^6) := by
    have h := std_interval (show 0 ≤ r^6 by positivity)
    rw [← read_std hw (γ a), Measure.map_apply (read_meas _) (show MeasurableSet {x : ℝ | |x| ≤ r^6} by
      exact measurableSet_le measurable_id.abs measurable_const)] at h
    exact h
  have ht : μ t ≤ ENNReal.ofReal (r^6) := by
    have hh : 0 < (r^5)⁻¹ := by positivity
    refine (meas_ge_le_lintegral_div hZ.aemeasurable (ENNReal.ofReal_pos.mpr hh).ne'
      ENNReal.ofReal_ne_top).trans ((ENNReal.div_le_div_right he _).trans ?_)
    rw [← ENNReal.ofReal_div_of_pos hh, div_inv_eq_mul, ← pow_succ']
  have hu : {u | HasRoots (ray γ u) a (a+r) 12} ⊆ s ∪ t := by
    intro u hu
    by_cases hx : u ∈ t
    · exact Or.inr hx
    left
    let D := fun x => |iteratedDeriv 12 (ray γ u) x|
    have hd' : IntegrableOn D (Icc a (a+r)) :=
      (smooth_diff (smooth_ray hg u) 12).continuous.abs.integrableOn_Icc
    have hz : Z u = ENNReal.ofReal (∫ x in Icc a (a+r), D x) :=
      (ofReal_integral_eq_lintegral_ofReal hd' (Eventually.of_forall fun _ => abs_nonneg _)).symm
    have hlt : Z u < ENNReal.ofReal ((r^5)⁻¹) := lt_of_not_ge hx
    rw [hz] at hlt
    have hlt' := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hlt
    have h := root_bound (smooth_ray hg u) (k := 11) hu
      (show a ∈ Icc a (a+r) from ⟨le_rfl,by linarith⟩)
    rw [add_sub_cancel_left] at h
    refine h.trans ((mul_le_mul_of_nonneg_left hlt'.le (by positivity)).trans_eq ?_)
    field_simp
  have h := (measure_mono hu).trans ((measure_union_le _ _).trans (add_le_add hs ht))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ofReal_measureReal] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h |>.trans_eq (by ring)

def cut (a L : ℝ) (n i : ℕ) := a + (i:ℝ)*(L/2^n)

lemma cover_cuts {a L : ℝ} (hl : 0 < L) (n : ℕ) {x : ℝ} (hx : x ∈ Icc a (a+L)) :
    ∃ i ∈ Finset.range (2^n), x ∈ Icc (cut a L n i) (cut a L n i + L/2^n) := by
  let t : unitInterval := ⟨(x-a)/L,div_nonneg (sub_nonneg.mpr hx.1) hl.le,
    (div_le_one hl).mpr (by linarith [hx.2])⟩
  obtain ⟨i,hi,h1,h2⟩ := between_indices n t
  have he : (2:ℝ)^n * (t:ℝ) * (L/2^n) = x-a := by
    change (2:ℝ)^n * ((x-a)/L) * (L/2^n) = _
    field_simp
  have hh : 0 < L / 2^n := by positivity
  have h3 := mul_le_mul_of_nonneg_right h1 hh.le
  have h4 := mul_le_mul_of_nonneg_right h2 hh.le
  rw [he] at h3 h4
  exact ⟨i,Finset.mem_range.mpr hi,by unfold cut; constructor <;> linarith⟩

lemma many_in_cut {a L : ℝ} (hl : 0 < L) (n : ℕ) {f : ℝ → ℝ}
    (hz : HasRoots f a (a+L) (12*2^n)) :
    ∃ i ∈ Finset.range (2^n), HasRoots f (cut a L n i) (cut a L n i+L/2^n) 12 := by
  classical
  obtain ⟨T,hT,ht⟩ := hz
  let S := fun i => T.filter (· ∈ Icc (cut a L n i) (cut a L n i+L/2^n))
  have hs : T ⊆ (Finset.range (2^n)).biUnion S := by
    intro x hx
    obtain ⟨i,hi,he⟩ := cover_cuts hl n (ht x hx).1
    exact Finset.mem_biUnion.mpr ⟨i,hi, Finset.mem_filter.mpr ⟨hx,he⟩⟩
  by_contra! hn
  have hu (i : ℕ) (hi : i ∈ Finset.range (2^n)) : (S i).card ≤ 11 := by
    by_contra! he
    refine hn i hi ⟨S i,he,fun x hx => ?_⟩
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hx
    exact ⟨h2,(ht x h1).2⟩
  have hb := hT.trans ((Finset.card_le_card hs).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum hu)))
  simp only [Finset.sum_const,Finset.card_range,smul_eq_mul] at hb
  have : 0 < (2:ℕ)^n := by positivity
  omega

lemma roots_tail {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    {γ : ℝ → Plane} (hd : Isometry γ) (hg : ∀ k : ℕ, ContDiff ℝ k γ)
    (a : ℝ) {L : ℝ} (hl : 0 < L) (n : ℕ) :
    μ.real {u | HasRoots (ray γ u) a (a+L) (12*2^n)} ≤
      3*L^6/(2:ℝ)^(5*n) := by
  let A := fun i => {u | HasRoots (ray γ u) (cut a L n i) (cut a L n i+L/2^n) 12}
  have hs : {u | HasRoots (ray γ u) a (a+L) (12*2^n)} ⊆ ⋃ i ∈ Finset.range (2^n), A i :=
    fun _ h => by
      obtain ⟨i,hi,hr⟩ := many_in_cut hl n h
      exact mem_iUnion₂.mpr ⟨i,hi,hr⟩
  refine (measureReal_mono hs (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum fun i _ => short_probability hw hd hg (cut a L n i)
      (by positivity : 0 < L/2^n)).trans_eq ?_))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
    mul_comm 5 n, pow_mul]
  field_simp

end

section

/-! Summing a dyadic tail for the number of crossing windows. -/

lemma fourth_dom {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F G : Ω → ℝ} {A : ℝ}
    (hf : AEStronglyMeasurable F μ) (hg : Integrable G μ)
    (he : ∀ᵐ u ∂μ, F u ^4 ≤ G u) (ha : (∫ u, G u ∂μ) ≤ A) : fourth μ F A := by
  have hi : Integrable (fun u => F u ^4) μ := by
    refine hg.mono' (hf.pow _) (he.mono fun u hu => ?_)
    simpa only [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ F u ^4)] using hu
  exact ⟨hi,(integral_mono_ae hi hg he).trans ha⟩

def price {Ω : Type*} (F : Ω → ℝ) (j : ℕ) :=
  {u | 108*2^j < F u}.indicator (fun _ => (216*2^j : ℝ)^4)

lemma tail_cost {Ω : Type*} (F : Ω → ℝ) (n : ℕ) (u : Ω)
    (h : 0 ≤ F u) (hb : F u ≤ 108 * (2:ℝ)^n) :
    F u ^4 ≤ 108^4 + ∑ j ∈ Finset.range n, price F j u := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero]
    rw [pow_zero,mul_one] at hb
    exact pow_le_pow_left₀ h hb _
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc]
    by_cases ht : F u ≤ 108 * (2:ℝ)^n
    · exact (ih ht).trans (le_add_of_nonneg_right
        (indicator_nonneg (fun _ _ => by positivity : ∀ _ ∈ {x | 108*2^n < F x},
          (0:ℝ) ≤ (216*2^n : ℝ)^4) _))
    have hn : 0 ≤ ∑ j ∈ Finset.range n, price F j u :=
      Finset.sum_nonneg fun j _ => indicator_nonneg (fun _ _ => by positivity) _
    refine le_add_of_nonneg_of_le (by positivity) ?_
    unfold price
    rw [indicator_of_mem (show u ∈ {x | 108*2^n < F x} from lt_of_not_ge ht)]
    refine pow_le_pow_left₀ h (hb.trans_eq ?_) _
    ring

def crossingBound (L : ℝ) := 108^4 + 216^4 * (3*L^6) * 2

lemma dyadic_fourth {μ : Measure Wave} [IsProbabilityMeasure μ] {F : Wave → ℝ}
    (hf : Measurable F) (hn : ∀ u, 0 ≤ F u) {n : ℕ} (hb : ∀ u, F u ≤ 108 * (2:ℝ)^n)
    (L : ℝ) (ht : ∀ j : ℕ, μ.real {u | 108*2^j < F u} ≤ 3*L^6/(2:ℝ)^(5*j)) :
    fourth μ F (crossingBound L) := by
  have hm (j : ℕ) : MeasurableSet {u | 108*2^j < F u} := measurableSet_lt measurable_const hf
  have hi (j : ℕ) : Integrable (price F j) μ := (integrable_const _).indicator (hm j)
  have hc (j : ℕ) : (∫ u, price F j u ∂μ) ≤ 216^4 * (3*L^6) * (1/2)^j := by
    unfold price
    rw [integral_indicator_const _ (hm j),smul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (ht j) (by positivity)).trans_eq ?_
    rw [mul_comm 5 j, pow_mul, div_pow,one_pow]
    field_simp
  have hs := integrable_finsetSum (Finset.range n) (fun j _ => hi j)
  refine fourth_dom hf.aestronglyMeasurable ((integrable_const ((108:ℝ)^4)).fun_add hs)
    (Eventually.of_forall fun u => tail_cost F n u (hn u) (hb u)) ?_
  rw [integral_add (integrable_const _) hs,integral_const,probReal_univ,one_smul,
    integral_finsetSum _ (fun j _ => hi j)]
  apply add_le_add le_rfl
  refine (Finset.sum_le_sum (fun j _ => hc j)).trans ?_
  rw [← Finset.mul_sum]
  have h : ∑ j ∈ Finset.range n, (1/2:ℝ)^j ≤ 2 := by
    refine ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).sum_le_tsum
      _ (fun j _ => by positivity)).trans_eq ?_
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  exact mul_le_mul_of_nonneg_left h (by positivity)

def Across (a b : ℝ) : Prop := (a ≤ 0 ∧ 0 ≤ b) ∨ (b ≤ 0 ∧ 0 ≤ a)

lemma across_root {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b)
    (h : Across (f a) (f b)) : ∃ z ∈ Icc a b, f z = 0 := by
  rcases h with h|h
  · exact intermediate_value_Icc hab hf.continuousOn h
  · exact intermediate_value_Icc' hab hf.continuousOn h

def pitch (M : ℝ) (n : ℕ) := 2*M / 2^n

lemma pitch_pos {M : ℝ} (h : 0 < M) (n : ℕ) : 0 < pitch M n := by
  unfold pitch
  positivity

lemma pitch_zero (M : ℝ) : Tendsto (pitch M) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

lemma pitch_mul (M : ℝ) (n : ℕ) : (2:ℝ)^n * pitch M n = 2*M := by
  unfold pitch
  field_simp

def gridPt (M : ℝ) (n i : ℕ) := -M + i * pitch M n

lemma grid_bounds {M : ℝ} (hm : 0 < M) {n i : ℕ} (hi : i ∈ Finset.range (2^n)) :
    gridPt M n i ∈ Icc (-M) M := by
  have h : (i:ℝ) ≤ 2^n := by exact_mod_cast (Finset.mem_range.mp hi).le
  have hp := pitch_pos hm n
  have hh := mul_le_mul_of_nonneg_right h hp.le
  rw [pitch_mul] at hh
  exact ⟨le_add_of_nonneg_right (by positivity), by unfold gridPt; linarith⟩

def crossAt (M : ℝ) (n : ℕ) (γ : ℝ → Plane) (i : ℕ) : Set Wave :=
  {u | Across (ray γ u (gridPt M n i - 4*pitch M n)) (ray γ u (gridPt M n i + 4*pitch M n))}

lemma cross_meas (M : ℝ) (n : ℕ) (γ : ℝ → Plane) (i : ℕ) :
    MeasurableSet (crossAt M n γ i) := by
  have h (t : ℝ) : Measurable (fun u => ray γ u t) := read_meas _
  exact ((measurableSet_le (h _) measurable_const).inter
    (measurableSet_le measurable_const (h _))).union
      ((measurableSet_le (h _) measurable_const).inter (measurableSet_le measurable_const (h _)))

def crosses (M : ℝ) (n : ℕ) (γ : ℝ → Plane) (u : Wave) : ℝ :=
  ∑ i ∈ Finset.range (2^n), (crossAt M n γ i).indicator (fun _ => (1:ℝ)) u

lemma crosses_meas (M : ℝ) (n : ℕ) (γ : ℝ → Plane) : Measurable (crosses M n γ) :=
  Finset.measurable_fun_sum _ fun i _ => measurable_const.indicator (cross_meas _ _ _ i)

lemma crosses_nonneg (M : ℝ) (n : ℕ) (γ : ℝ → Plane) (u : Wave) : 0 ≤ crosses M n γ u :=
  Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _

lemma window_card {M : ℝ} (hm : 0 < M) (n : ℕ) (z : ℝ) {S : Finset ℕ}
    (hs : ∀ i ∈ S, z ∈ Icc (gridPt M n i - 4*pitch M n) (gridPt M n i + 4*pitch M n)) :
    S.card ≤ 9 := by
  rcases S.eq_empty_or_nonempty with rfl|hne
  · simp
  let j := S.min' hne
  have hj := hs j (S.min'_mem hne)
  have hp := pitch_pos hm n
  have hsub : S ⊆ Finset.Icc j (j+8) := by
    intro i hi
    refine Finset.mem_Icc.mpr ⟨S.min'_le _ hi,?_⟩
    have hh : (i:ℝ) ≤ j+8 := by
      apply le_of_mul_le_mul_right _ hp
      have hb := (hs i hi).1.trans hj.2
      unfold gridPt at hb
      linarith
    exact_mod_cast hh
  exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)

lemma crosses_many {M : ℝ} (hm : 0 < M) (n : ℕ) {γ : ℝ → Plane} (hc : Continuous γ)
    (u : Wave) (k : ℕ) (hk : 108 * (2:ℝ)^k < crosses M n γ u) :
    HasRoots (ray γ u) (-9*M) (-9*M + 18*M) (12*2^k) := by
  classical
  let S := (Finset.range (2^n)).filter fun i => u ∈ crossAt M n γ i
  have he : crosses M n γ u = S.card := by
    simp [crosses,S,Set.indicator]
  have hp := pitch_pos hm n
  have hex (i : ℕ) : ∃ z, i ∈ S →
      z ∈ Icc (gridPt M n i - 4*pitch M n) (gridPt M n i + 4*pitch M n) ∧ ray γ u z = 0 := by
    by_cases h : i ∈ S
    · obtain ⟨z,hz⟩ := across_root (f := ray γ u) (u.val.continuous.comp hc)
        (by linarith : gridPt M n i - 4*pitch M n ≤ gridPt M n i + 4*pitch M n)
        (Finset.mem_filter.mp h).2
      exact ⟨z,fun _ => hz⟩
    · exact ⟨0,fun hi => (h hi).elim⟩
  choose z hz using hex
  have hn : S.card ≤ 9 * (S.image z).card := by
    apply Finset.card_le_mul_card_image
    intro y _
    refine window_card hm n y fun i hi => ?_
    obtain ⟨hi2,hi3⟩ := Finset.mem_filter.mp hi
    rw [← hi3]
    exact (hz i hi2).1
  rw [he] at hk
  have hk' : 108 * (2:ℕ)^k < S.card := by exact_mod_cast hk
  refine ⟨S.image z,by omega,?_⟩
  rintro t ht
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨h1,h2⟩ := hz i hi
  have hi' := grid_bounds hm (Finset.mem_filter.mp hi).1
  have hr : pitch M n ≤ 2*M := div_le_self (by positivity) (one_le_pow₀ (by norm_num))
  exact ⟨⟨by linarith [h1.1,hi'.1],by linarith [h1.2,hi'.2]⟩,h2⟩

lemma cross_fourth {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    {M : ℝ} (hm : 0 < M) (n : ℕ) {γ : ℝ → Plane}
    (hd : Isometry γ) (hg : ∀ k : ℕ, ContDiff ℝ k γ) :
    fourth μ (crosses M n γ) (crossingBound (18*M)) := by
  apply dyadic_fourth (crosses_meas _ _ _) (crosses_nonneg _ _ _) (n := n)
  · intro u
    have h : crosses M n γ u ≤ ∑ _i ∈ Finset.range (2^n), (1:ℝ) :=
      Finset.sum_le_sum fun _ _ => indicator_le_self' (fun _ _ => zero_le_one) _
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
      mul_one] at h
    linarith [show (0:ℝ) < 2^n by positivity]
  · intro j
    refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
      (roots_tail hw hd hg (-9*M) (by positivity : 0 < 18*M) j)
    exact fun u hu => crosses_many hm n hd.continuous u j hu

/-! Grid geometry. If a zero lies in the mesh square at c, either
the field at c is small, or the field crosses on a coordinate line. -/

open Metric

def xy (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]

lemma dist_sq (p q : Plane) :
    dist p q ^ 2 = (p 0 - q 0)^2 + (p 1 - q 1)^2 := by
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two]
  simp only [Real.dist_eq,sq_abs]

lemma xy_dist_sq (x y z w : ℝ) :
    dist (xy x y) (xy z w)^2 = (x-z)^2 + (y-w)^2 := dist_sq _ _

lemma xy_smooth {k : ℕ} {f g : ℝ → ℝ} (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) :
    ContDiff ℝ k (fun t => xy (f t) (g t)) := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i
  · exact hf
  · exact hg

def row (y x : ℝ) := xy x y

def col (x y : ℝ) := xy x y

lemma row_iso (y : ℝ) : Isometry (row y) := by
  apply Isometry.of_dist_eq
  intro x z
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp [row,xy_dist_sq,Real.dist_eq]

lemma col_iso (x : ℝ) : Isometry (col x) := by
  apply Isometry.of_dist_eq
  intro y z
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp [col,xy_dist_sq,Real.dist_eq]

lemma row_smooth (y : ℝ) (k : ℕ) : ContDiff ℝ k (row y) :=
  xy_smooth contDiff_id contDiff_const

lemma col_smooth (x : ℝ) (k : ℕ) : ContDiff ℝ k (col x) :=
  xy_smooth contDiff_const contDiff_id

lemma dist_xy_le {z : Plane} {x y r : ℝ} (hx : |z 0-x| ≤ r) (hy : |z 1-y| ≤ r) :
    dist z (xy x y) ≤ 2*r := by
  have hr := (abs_nonneg _).trans hx
  apply (sq_le_sq₀ dist_nonneg (by positivity : 0 ≤ 2*r)).mp
  rw [dist_sq]
  change (z 0-x)^2 + (z 1-y)^2 ≤ _
  nlinarith [sq_le_sq.mpr (hx.trans (le_abs_self _)),sq_le_sq.mpr (hy.trans (le_abs_self _))]

lemma coord_le {M : ℝ} {z : Plane} (hz : z ∈ closedBall (0:Plane) M) :
    |z 0| ≤ M ∧ |z 1| ≤ M := by
  have hb := mem_closedBall.mp hz
  have hm := dist_nonneg.trans hb
  have h := pow_le_pow_left₀ dist_nonneg hb 2
  rw [dist_sq] at h
  change (z 0-0)^2+(z 1-0)^2 ≤ _ at h
  simp only [sub_zero] at h
  constructor <;> apply (sq_le_sq₀ (abs_nonneg _) hm).mp <;> rw [sq_abs] <;>
    nlinarith [sq_nonneg (z 0),sq_nonneg (z 1)]

lemma linear_xy (L : Plane →L[ℝ] ℝ) (z : Plane) (x y : ℝ) :
    L (z - xy x y) = (z 0-x)*L (xy 1 0) + (z 1-y)*L (xy 0 1) := by
  have he : z - xy x y = (z 0-x) • xy 1 0 + (z 1-y) • xy 0 1 := by
    ext i
    fin_cases i <;> simp [xy]
  rw [he,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

lemma sign_flip {a b c d e : ℝ} (ha : |a-c+d| ≤ e) (hb : |b-c-d| ≤ e)
    (h : |c| + e ≤ |d|) : Across a b := by
  rcases abs_le.mp ha with ⟨ha1,ha2⟩
  rcases abs_le.mp hb with ⟨hb1,hb2⟩
  rcases le_total 0 d with hd|hd
  · rw [abs_of_nonneg hd] at h
    exact Or.inl ⟨by linarith [le_abs_self c],by linarith [neg_le_abs c]⟩
  · rw [abs_of_nonpos hd] at h
    exact Or.inr ⟨by linarith [le_abs_self c],by linarith [neg_le_abs c]⟩

def Approx (u : Wave) (p : Plane) (r e : ℝ) : Prop :=
  ∃ L : Plane →L[ℝ] ℝ, ∀ z : Plane, dist z p ≤ 4*r →
    |u.val z - u.val p - L (z-p)| ≤ e*r

lemma approx_eventually (u : Wave) (M : ℝ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ p : Plane, dist p 0 ≤ 2*M → Approx u p (pitch M n) e := by
  let K := closedBall (0:Plane) (2*M+1)
  have hk : IsCompact K := isCompact_closedBall _ _
  have hc := (u.property 1).continuous_fderiv (by simp)
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hk.uniformContinuousOn_of_continuous hc.continuousOn) (e/4) (by positivity)
  have hr : Tendsto (fun n => 4 * pitch M n) atTop (𝓝 0) := by
    simpa using (pitch_zero M).const_mul 4
  filter_upwards [hr.eventually (gt_mem_nhds (lt_min hδ zero_lt_one))] with n hn p hp
  let S := closedBall p (4*pitch M n)
  have hb : ∀ z ∈ S, ‖fderiv ℝ u.val z - fderiv ℝ u.val p‖ ≤ e/4 := by
    intro z hz
    have h := (mem_closedBall.mp hz).trans_lt hn
    have h1 : dist z p < δ := h.trans_le (min_le_left _ _)
    have h2 : dist z p < 1 := h.trans_le (min_le_right _ _)
    have hz' : z ∈ K := mem_closedBall.mpr ((dist_triangle z p 0).trans (by linarith))
    have hp' : p ∈ K := mem_closedBall.mpr (by linarith)
    rw [← dist_eq_norm]
    exact (hu z hz' p hp' h1).le
  refine ⟨fderiv ℝ u.val p,fun z hz => ?_⟩
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le'
    (fun x _ => (u.property 1).differentiable (by simp) x) hb
      (convex_closedBall _ _) (mem_closedBall_self (dist_nonneg.trans hz)) (mem_closedBall.mpr hz)
  rw [Real.norm_eq_abs, ← dist_eq_norm] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ e/4)).trans_eq (by ring))

lemma detect {u : Wave} {x y r e : ℝ} (hr : 0 < r) (h : Approx u (xy x y) r e)
    {z : Plane} (hx : |z 0-x| ≤ r) (hy : |z 1-y| ≤ r) (hz : u.val z = 0) :
    |u.val (xy x y)| ≤ 3*e*r ∨
    Across (u.val (xy (x-4*r) y)) (u.val (xy (x+4*r) y)) ∨
    Across (u.val (xy x (y-4*r))) (u.val (xy x (y+4*r))) := by
  obtain ⟨L,hL⟩ := h
  have h0 := hL z ((dist_xy_le hx hy).trans (by linarith))
  rw [hz,zero_sub,linear_xy] at h0
  have hu : |u.val (xy x y)| ≤ e*r + (r*|L (xy 1 0)| + r*|L (xy 0 1)|) := by
    rw [← abs_neg]
    refine (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans h0)).trans ?_
    exact add_le_add le_rfl ((abs_add_le _ _).trans (by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hx (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hy (abs_nonneg _))))
  by_cases hs : |u.val (xy x y)| ≤ 3*e*r
  · exact Or.inl hs
  right
  rcases le_total |L (xy 0 1)| |L (xy 1 0)| with hd|hd
  · left
    have hh (s : ℝ) (hel : |s| ≤ 4*r) :
        |u.val (xy (x+s) y) - u.val (xy x y) - s * L (xy 1 0)| ≤ e*r := by
      have hd' : dist (xy (x+s) y) (xy x y) ≤ 4*r := by
        exact ((row_iso y).dist_eq (x+s) x).trans_le (by simpa [Real.dist_eq] using hel)
      have hv := hL (xy (x+s) y) hd'
      rw [linear_xy] at hv
      simpa [xy] using hv
    have hm := hh (-(4*r)) (by rw [abs_neg,abs_of_pos (by positivity)])
    rw [← sub_eq_add_neg,neg_mul,sub_neg_eq_add] at hm
    refine sign_flip hm (hh _ (by rw [abs_of_pos (by positivity)])) ?_
    rw [abs_mul,abs_of_pos (by positivity : 0 < 4*r)]
    linarith [mul_le_mul_of_nonneg_left hd hr.le]
  · right
    have hh (s : ℝ) (hel : |s| ≤ 4*r) :
        |u.val (xy x (y+s)) - u.val (xy x y) - s * L (xy 0 1)| ≤ e*r := by
      have hd' : dist (xy x (y+s)) (xy x y) ≤ 4*r := by
        exact ((col_iso x).dist_eq (y+s) y).trans_le (by simpa [Real.dist_eq] using hel)
      have hv := hL (xy x (y+s)) hd'
      rw [linear_xy] at hv
      simpa [xy] using hv
    have hm := hh (-(4*r)) (by rw [abs_neg,abs_of_pos (by positivity)])
    rw [← sub_eq_add_neg,neg_mul,sub_neg_eq_add] at hm
    refine sign_flip hm (hh _ (by rw [abs_of_pos (by positivity)])) ?_
    rw [abs_mul,abs_of_pos (by positivity : 0 < 4*r)]
    linarith [mul_le_mul_of_nonneg_left hd hr.le]

end

section

/-! Elementary fourth moment bookkeeping, including signed sums. -/

section
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {F G : Ω → ℝ} {A B : ℝ}

lemma sum_pow4 (S : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ S, f i)^4 ≤ (S.card:ℝ)^3 * ∑ i ∈ S, (f i)^4 := by
  have h := pow_le_pow_left₀ (sq_nonneg _) (sq_sum_le_card_mul_sum_sq (s := S) (f := f)) 2
  rw [← pow_mul,mul_pow] at h
  refine h.trans ((mul_le_mul_of_nonneg_left
    (sq_sum_le_card_mul_sum_sq (s := S) (f := fun i => (f i)^2)) (sq_nonneg _)).trans_eq ?_)
  simp only [← pow_mul]
  rw [← mul_assoc, ← pow_succ]

lemma add_pow4 (x y : ℝ) : (x+y)^4 ≤ 8*(x^4+y^4) := by
  have h1 : (x+y)^2 ≤ 2*(x^2+y^2) := by nlinarith [sq_nonneg (x-y)]
  have h2 : (x^2+y^2)^2 ≤ 2*(x^4+y^4) := by nlinarith [sq_nonneg (x^2-y^2)]
  nlinarith only [pow_le_pow_left₀ (sq_nonneg _) h1 2,h2]

lemma fourth_mono (h : fourth μ F A) (hb : A ≤ B) : fourth μ F B := ⟨h.1,h.2.trans hb⟩

lemma fourth_sum {S : Finset ι} {X : ι → Ω → ℝ}
    (hm : ∀ i ∈ S, AEStronglyMeasurable (X i) μ)
    (hb : ∀ i ∈ S, fourth μ (X i) A) :
    fourth μ (fun u => ∑ i ∈ S, X i u) ((S.card:ℝ)^4*A) := by
  have hi := integrable_finsetSum S (fun i h => (hb i h).1)
  refine fourth_dom (S.aestronglyMeasurable_fun_sum hm)
    (hi.const_mul ((S.card:ℝ)^3))
    (Eventually.of_forall fun u => sum_pow4 S (fun i => X i u)) ?_
  rw [integral_const_mul, integral_finsetSum _ (fun i h => (hb i h).1)]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i h => (hb i h).2))
    (by positivity : 0 ≤ (S.card:ℝ)^3)).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  ring

lemma fourth_add (hf : AEStronglyMeasurable F μ) (hg : AEStronglyMeasurable G μ)
    (ha : fourth μ F A) (hb : fourth μ G B) :
    fourth μ (fun u => F u + G u) (8*(A+B)) := by
  refine fourth_dom (hf.add hg) ((ha.1.fun_add hb.1).const_mul 8)
    (Eventually.of_forall fun u => add_pow4 _ _) ?_
  rw [integral_const_mul,integral_add ha.1 hb.1]
  exact mul_le_mul_of_nonneg_left (add_le_add ha.2 hb.2) (by norm_num)

lemma fourth_sub (hf : AEStronglyMeasurable F μ) (hg : AEStronglyMeasurable G μ)
    (ha : fourth μ F A) (hb : fourth μ G B) :
    fourth μ (fun u => F u - G u) (8*(A+B)) := by
  have h : fourth μ (fun u => -G u) B := by
    have he (x : ℝ) : (-x)^4 = x^4 := by ring
    simpa only [fourth,he] using hb
  simpa only [sub_eq_add_neg,Pi.neg_apply] using fourth_add hf hg.neg ha h

lemma fourth_mul (c : ℝ) (h : fourth μ F A) :
    fourth μ (fun u => c*F u) (c^4*A) := by
  simp only [fourth,mul_pow]
  exact ⟨h.1.const_mul _, by rw [integral_const_mul]; gcongr; exact h.2⟩

lemma fourth_en (h : fourth μ F A) :
    (∫⁻ u, ENNReal.ofReal ((F u)^4) ∂μ) ≤ ENNReal.ofReal A := by
  rw [← ofReal_integral_eq_lintegral_ofReal h.1 (Eventually.of_forall fun _ => by positivity)]
  exact ENNReal.ofReal_le_ofReal h.2

end

open Metric

def smudge (M e : ℝ) (n i j : ℕ) : Set Wave :=
  {u | |readWave (xy (gridPt M n i) (gridPt M n j)) u| ≤ 3*e*pitch M n}

def marks (M e : ℝ) (n i j : ℕ) : Set Wave :=
  smudge M e n i j ∪ (crossAt M n (row (gridPt M n j)) i ∪ crossAt M n (col (gridPt M n i)) j)

def smudgeCost (M e : ℝ) (n : ℕ) (u : Wave) :=
  4*pitch M n * ∑ i ∈ Finset.range (2^n), ∑ j ∈ Finset.range (2^n),
    (smudge M e n i j).indicator (fun _ => (1:ℝ)) u

def crossCost (M : ℝ) (n : ℕ) (u : Wave) :=
  4*pitch M n * ((∑ j ∈ Finset.range (2^n), crosses M n (row (gridPt M n j)) u) +
    ∑ i ∈ Finset.range (2^n), crosses M n (col (gridPt M n i)) u)

lemma smudge_nonneg (M e : ℝ) (n : ℕ) (u : Wave) (h : 0 < M) :
    0 ≤ smudgeCost M e n u :=
  mul_nonneg (mul_nonneg (by norm_num) (pitch_pos h n).le) (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _)

lemma smudge_mean {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    {M e : ℝ} (hm : 0 < M) (he : 0 < e) (n : ℕ) :
    Integrable (smudgeCost M e n) μ ∧
      (∫ u, smudgeCost M e n u ∂μ) ≤ 96 * M^2 * e := by
  have hp := pitch_pos hm n
  have hs (i j : ℕ) : MeasurableSet (smudge M e n i j) :=
    measurableSet_le (read_meas _).abs measurable_const
  have hb (i j : ℕ) : μ.real (smudge M e n i j) ≤ 2*(3*e*pitch M n) := by
    have h := std_interval (by positivity : 0 ≤ 3*e*pitch M n)
    rw [← read_std hw (xy (gridPt M n i) (gridPt M n j)), Measure.map_apply (read_meas _)
      (show MeasurableSet {x : ℝ | |x| ≤ 3*e*pitch M n} by
        exact measurableSet_le measurable_id.abs measurable_const)] at h
    rw [measureReal_def]
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr h |>.trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hi (i j : ℕ) := (integrable_const (μ := μ) (1:ℝ)).indicator (hs i j)
  have hj (i : ℕ) := integrable_finsetSum (Finset.range (2^n)) (fun j _ => hi i j)
  refine ⟨(integrable_finsetSum _ (fun i _ => hj i)).const_mul _,?_⟩
  unfold smudgeCost
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hj i)]
  have ha (i : ℕ) :
      (∫ u, ∑ j ∈ Finset.range (2^n), (smudge M e n i j).indicator (fun _ => (1:ℝ)) u ∂μ)
        ≤ ∑ _j ∈ Finset.range (2^n), 2*(3*e*pitch M n) := by
    rw [integral_finsetSum _ (fun j _ => hi i j)]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [integral_indicator_const _ (hs i j),smul_eq_mul,mul_one]
    exact hb i j
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => ha i))
    (by positivity : 0 ≤ 4*pitch M n)).trans_eq ?_
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_range,Nat.cast_pow,Nat.cast_ofNat,pitch]
  field_simp
  ring

def crossBudget (M : ℝ) := 16*(8*M)^4 * crossingBound (18*M)

lemma cross_measurable (M : ℝ) (n : ℕ) : Measurable (crossCost M n) :=
  measurable_const.mul ((Finset.measurable_fun_sum _ fun _ _ => crosses_meas _ _ _).add
    (Finset.measurable_fun_sum _ fun _ _ => crosses_meas _ _ _))

lemma cross_fourth_grid {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    {M : ℝ} (hm : 0 < M) (n : ℕ) : fourth μ (crossCost M n) (crossBudget M) := by
  let S := Finset.range (2^n)
  let X := fun j => crosses M n (row (gridPt M n j))
  let Y := fun i => crosses M n (col (gridPt M n i))
  have hx (j : ℕ) : Measurable (X j) := crosses_meas _ _ _
  have hy (i : ℕ) : Measurable (Y i) := crosses_meas _ _ _
  have h1 := fourth_sum (S := S) (fun j _ => (hx j).aestronglyMeasurable)
    (fun j _ => cross_fourth hw hm n (row_iso _) (row_smooth _))
  have h2 := fourth_sum (S := S) (fun i _ => (hy i).aestronglyMeasurable)
    (fun i _ => cross_fourth hw hm n (col_iso _) (col_smooth _))
  have ha := (Finset.measurable_fun_sum S (fun j _ => hx j)).aestronglyMeasurable (μ := μ)
  have hb := (Finset.measurable_fun_sum S (fun j _ => hy j)).aestronglyMeasurable (μ := μ)
  refine fourth_mono (fourth_mul _ (fourth_add ha hb h1 h2)) (le_of_eq ?_)
  simp only [S,Finset.card_range,Nat.cast_pow,Nat.cast_ofNat,crossBudget,pitch]
  field_simp
  ring

def meshSet (n : ℕ) := (Finset.range (2^n)) ×ˢ (Finset.range (2^n))

open Classical in
def patch (M e : ℝ) (n : ℕ) (u : Wave) (p : ℕ × ℕ) : Set Plane :=
  if u ∈ marks M e n p.1 p.2 then
    closedBall (xy (gridPt M n p.1) (gridPt M n p.2)) (2*pitch M n)
  else ∅

lemma patch_bound (M e : ℝ) (n : ℕ) (u : Wave) (p : ℕ × ℕ) :
    ediam (patch M e n u p) ≤ ENNReal.ofReal (4*pitch M n) := by
  unfold patch
  split
  · apply ediam_le_iff.mpr
    intro x hx y hy
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := mem_closedBall.mp hx
    have h2 := mem_closedBall.mp hy
    linarith [dist_triangle_right x y (xy (gridPt M n p.1) (gridPt M n p.2))]
  · simp

lemma mesh_covered {K : Set Plane} {M e : ℝ} (hm : 0 < M) (he : 0 < e)
    (hk : K ⊆ closedBall (0:Plane) M) (u : Wave) :
    ∀ᶠ n in atTop, roots u K ⊆ ⋃ p : meshSet n, patch M e n u p.val := by
  classical
  filter_upwards [approx_eventually u M he] with n hn
  intro z hz
  obtain ⟨hx,hy⟩ := coord_le (hk hz.1)
  have ha {x : ℝ} (h : |x| ≤ M) :
      ∃ i ∈ Finset.range (2^n), |x-gridPt M n i| ≤ pitch M n := by
    obtain ⟨h1,h2⟩ := abs_le.mp h
    obtain ⟨i,hi,h3,h4⟩ := cover_cuts (a := -M) (by positivity : 0 < 2*M) n
      (show x ∈ Icc (-M) (-M+2*M) from ⟨h1,by linarith⟩)
    change gridPt M n i ≤ x at h3
    change x ≤ gridPt M n i + pitch M n at h4
    exact ⟨i,hi,by rw [abs_of_nonneg (sub_nonneg.mpr h3)]; linarith⟩
  obtain ⟨i,hi,h1⟩ := ha hx
  obtain ⟨j,hj,h2⟩ := ha hy
  have hd : dist (xy (gridPt M n i) (gridPt M n j)) 0 ≤ 2*M := by
    rw [dist_comm]
    apply dist_xy_le
    · change |(0:ℝ) - _| ≤ _
      rw [zero_sub,abs_neg]
      exact abs_le.mpr (grid_bounds hm hi)
    · change |(0:ℝ) - _| ≤ _
      rw [zero_sub,abs_neg]
      exact abs_le.mpr (grid_bounds hm hj)
  have hu : u ∈ marks M e n i j := detect (pitch_pos hm n) (hn _ hd) h1 h2 hz.2
  refine mem_iUnion.mpr ⟨⟨(i,j),Finset.mem_product.mpr ⟨hi,hj⟩⟩,?_⟩
  change z ∈ patch M e n u (i,j)
  rw [patch,if_pos hu]
  exact mem_closedBall.mpr (dist_xy_le h1 h2)

lemma indicator_three {Ω : Type*} (s t w : Set Ω) (x : Ω) (h : x ∈ s ∪ (t ∪ w)) :
    1 ≤ s.indicator (fun _ => (1:ℝ)) x + (t.indicator (fun _ => (1:ℝ)) x +
      w.indicator (fun _ => (1:ℝ)) x) := by
  have hn (a : Set Ω) : 0 ≤ a.indicator (fun _ => (1:ℝ)) x :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  rcases h with h|h|h
  · rw [indicator_of_mem h]
    exact le_add_of_nonneg_right (add_nonneg (hn _) (hn _))
  · rw [indicator_of_mem h]
    linarith [hn s,hn w]
  · rw [indicator_of_mem h]
    linarith [hn s,hn t]

lemma mesh_price {M : ℝ} (hm : 0 < M) (e : ℝ) (n : ℕ) (u : Wave) :
    (∑ p : meshSet n, ediam (patch M e n u p.val) ^ (1:ℝ)) ≤
      ENNReal.ofReal (smudgeCost M e n u + crossCost M n u) := by
  classical
  let S := Finset.range (2^n)
  let F := fun i j => (smudge M e n i j).indicator (fun _ => (1:ℝ)) u
  let G := fun i j => (crossAt M n (row (gridPt M n j)) i).indicator (fun _ => (1:ℝ)) u
  let H := fun i j => (crossAt M n (col (gridPt M n i)) j).indicator (fun _ => (1:ℝ)) u
  let cost := fun p : ℕ × ℕ => 4*pitch M n * (F p.1 p.2 + (G p.1 p.2 + H p.1 p.2))
  have hp := pitch_pos hm n
  have he : smudgeCost M e n u + crossCost M n u = ∑ p ∈ meshSet n, cost p := by
    change 4*pitch M n * (∑ i ∈ S, ∑ j ∈ S, F i j) + 4*pitch M n *
      ((∑ j ∈ S, ∑ i ∈ S, G i j) + ∑ i ∈ S, ∑ j ∈ S, H i j) = _
    rw [Finset.sum_comm (s := S) (t := S) (f := fun j i => G i j)]
    unfold meshSet cost
    rw [Finset.sum_product]
    simp only [S,Finset.sum_add_distrib,← Finset.mul_sum,mul_add]
  have hn (p : ℕ × ℕ) : 0 ≤ cost p :=
    mul_nonneg (by positivity) (add_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
      (add_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
        (indicator_nonneg (fun _ _ => zero_le_one) _)))
  rw [he,ENNReal.ofReal_sum_of_nonneg (fun p _ => hn p)]
  refine le_trans (b := ∑ p : meshSet n, ENNReal.ofReal (cost p.val)) ?_
    (Finset.sum_finset_coe (fun p => ENNReal.ofReal (cost p)) _).le
  refine Finset.sum_le_sum fun p _ => ?_
  rw [ENNReal.rpow_one]
  by_cases hu : u ∈ marks M e n p.val.1 p.val.2
  · exact (patch_bound M e n u _).trans (ENNReal.ofReal_le_ofReal
      (le_mul_of_one_le_right (by positivity) (indicator_three _ _ _ u hu)))
  · rw [patch, if_neg hu, ediam_empty]
    exact bot_le

lemma grid_liminf {K : Set Plane} {M e : ℝ} (hm : 0 < M) (he : 0 < e)
    (hk : K ⊆ closedBall (0:Plane) M) (u : Wave) :
    mass u K ≤ liminf (fun n => ENNReal.ofReal (smudgeCost M e n u + crossCost M n u)) atTop := by
  have ht : Tendsto (fun n => ENNReal.ofReal (4*pitch M n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ((pitch_zero M).const_mul 4)
  refine (Measure.hausdorffMeasure_le_liminf_sum 1 _ _ ht
    (fun n (p : meshSet n) => patch M e n u p.val)
    (Eventually.of_forall fun n p => patch_bound M e n u p.val)
    (mesh_covered hm he hk u)).trans ?_
  exact liminf_le_liminf (Eventually.of_forall fun n => mesh_price hm e n u)

/-! Truncate the total cost before letting the mesh go to zero. The
small-value contribution has arbitrarily small first moment. -/

lemma trunc_bound {B x y : ℝ} (hb : 0 < B) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (min (x+y) B)^4 ≤ 8*(B^3*x+y^4) := by
  have h : min (x+y) B ≤ min x B + y := by
    rcases le_total x B with h|h
    · rw [min_eq_left h]
      exact min_le_left _ _
    rw [min_eq_right h]
    exact (min_le_right _ _).trans (le_add_of_nonneg_right hy)
  have h1 : min x B ^4 ≤ B^3*x := by
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ (le_min hx hb.le) (min_le_right _ _) _)
      (min_le_left _ _) (le_min hx hb.le) (by positivity)
  refine (pow_le_pow_left₀ (le_min (add_nonneg hx hy) hb.le) h 4).trans
    ((add_pow4 _ _).trans ?_)
  exact mul_le_mul_of_nonneg_left (add_le_add h1 le_rfl) (by norm_num)

lemma cross_nonneg {M : ℝ} (hm : 0 < M) (n : ℕ) (u : Wave) : 0 ≤ crossCost M n u :=
  mul_nonneg (mul_nonneg (by norm_num) (pitch_pos hm n).le)
    (add_nonneg (Finset.sum_nonneg fun _ _ => crosses_nonneg _ _ _ _)
      (Finset.sum_nonneg fun _ _ => crosses_nonneg _ _ _ _))

lemma smudge_meas (M e : ℝ) (n : ℕ) : Measurable (smudgeCost M e n) := by
  have hs (i j : ℕ) : MeasurableSet (smudge M e n i j) :=
    measurableSet_le (read_meas _).abs measurable_const
  exact measurable_const.mul (Finset.measurable_fun_sum _ fun i _ =>
    Finset.measurable_fun_sum _ fun j _ => measurable_const.indicator (hs i j))

def capBudget (M : ℝ) := 8*(96*M^2 + crossBudget M)

lemma capped_price {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    {M B : ℝ} (hm : 0 < M) (hb : 0 < B) (n : ℕ) :
    fourth μ (fun u => min (smudgeCost M (B^3)⁻¹ n u + crossCost M n u) B) (capBudget M) := by
  have he : 0 < (B^3)⁻¹ := by positivity
  obtain ⟨hi,hl⟩ := smudge_mean hw hm he n
  obtain ⟨hj,hc⟩ := cross_fourth_grid hw hm n
  have ha : Measurable (fun u => min (smudgeCost M (B^3)⁻¹ n u + crossCost M n u) B) :=
    ((smudge_meas M (B^3)⁻¹ n).add (cross_measurable M n)).min measurable_const
  refine fourth_dom ha.aestronglyMeasurable (((hi.const_mul (B^3)).fun_add hj).const_mul 8)
    (Eventually.of_forall fun u => trunc_bound hb (smudge_nonneg _ _ _ _ hm)
      (cross_nonneg hm n u)) ?_
  rw [integral_const_mul,integral_add (hi.const_mul _) hj,integral_const_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ hc) (by norm_num)
  exact (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ B^3)).trans_eq (by field_simp)

lemma capped_mass {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    {M B : ℝ} (hm : 0 < M) (hb : 0 < B)
    {K : Set Plane} (hk : K ⊆ closedBall (0:Plane) M) :
    (∫⁻ u, min (mass u K) (ENNReal.ofReal B) ^4 ∂μ) ≤ ENNReal.ofReal (capBudget M) := by
  let e := (B^3)⁻¹
  let F := fun n u => smudgeCost M e n u + crossCost M n u
  let g := fun x : ℝ≥0∞ => min x (ENNReal.ofReal B) ^4
  have hg : Monotone g := fun _ _ h => pow_le_pow_left' (min_le_min h le_rfl) _
  have hc : Continuous g := (ENNReal.continuous_pow 4).comp (continuous_id.min continuous_const)
  refine fatou_bound (F := fun n u => ENNReal.ofReal ((min (F n u) B)^4))
    (fun n => ?_) (fun u => ?_) (fun n => fourth_en (capped_price hw hm hb n))
  · have hF : Measurable (F n) := (smudge_meas _ _ _).add (cross_measurable _ _)
    exact ((hF.min measurable_const).pow_const _).ennreal_ofReal
  · have hh := hg (grid_liminf hm (by unfold e; positivity : 0 < e) hk u)
    rw [hg.map_liminf_of_continuousAt _ hc.continuousAt] at hh
    refine hh.trans (liminf_le_liminf (Eventually.of_forall fun n => ?_))
    have hn : 0 ≤ F n u := add_nonneg (smudge_nonneg _ _ _ _ hm) (cross_nonneg hm _ _)
    rw [ENNReal.ofReal_pow (le_min hn hb.le),ENNReal.ofReal_min]
    exact le_rfl

lemma local_fourth_hausdorff {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    {K : Set Plane} (hk : IsCompact K) :
    (∫⁻ u, mass u K ^4 ∂μ) ≠ ∞ := by
  obtain ⟨R,hr⟩ := hk.isBounded.subset_closedBall (0:Plane)
  let M := max R 1
  have hm : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  have hs : K ⊆ closedBall (0:Plane) M := hr.trans
    (closedBall_subset_closedBall (le_max_left _ _))
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal ((n:ℝ)+1)) atTop (𝓝 ∞) :=
    ENNReal.tendsto_ofReal_atTop.comp (tendsto_atTop_add_const_right atTop 1
      tendsto_natCast_atTop_atTop)
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (fatou_bound (F := fun (n : ℕ) u => min (mass u K) (ENNReal.ofReal ((n:ℝ)+1)) ^4)
      (fun n => ((measurable_mass hk).min measurable_const).pow_const _)
      (fun u => ?_) (fun n => capped_mass hw hm (by positivity) hs))
  have h := ENNReal.Tendsto.pow (n := 4) ((tendsto_const_nhds (x := mass u K)).min ht)
  simpa only [min_eq_left le_top] using h.liminf_eq.ge

lemma local_mean_wave {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ) :
    LocalMean μ := by
  intro K hk
  have hf := local_fourth_hausdorff hw hk
  have h : ∀ u, mass u K ≤ 1 + mass u K ^4 := by
    intro u
    rcases le_total (mass u K) 1 with h|h
    · exact h.trans (le_add_of_nonneg_right bot_le)
    exact (le_self_pow₀ h (by norm_num : (4:ℕ) ≠ 0)).trans (le_add_of_nonneg_left bot_le)
  refine ne_top_of_le_ne_top ?_ (lintegral_mono h)
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,hf⟩

lemma fixed_energy_realization {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (E : ℝ) (he : 1 < E) (B : Plane → Ω → ℝ)
    (hg : IsGaussianProcess B P) (hm : ∀ x, (∫ ω, B x ω ∂P) = 0)
    (hc : ∀ x y, covariance (B x) (B y) P = berryCovariance E x y)
    (hs : ∀ᵐ ω ∂P, ∀ k : ℕ, ContDiff ℝ k (fun x => B x ω)) :
    ∃ X : Ω → NodalPath, AEMeasurable X P ∧
      ∀ᵐ ω ∂P, ∀ t, X ω t = normalizedNodalLength P E B t ω := by
  have hb : FieldData P E B := ⟨hg,hm,hc,hs⟩
  obtain ⟨μ,hμ,hw⟩ := unit_model P he B hb
  obtain ⟨X,hX,hb',_⟩ := realize_one P hw (local_mean_wave hw) he B hb
  exact ⟨X,hX,hb'⟩

lemma cell_fourth {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, fourth μ (cell p) C := by
  have hi (p : ℕ × ℕ) : Integrable (fun u => cell p u ^4) μ := by
    have h := local_fourth_hausdorff hw (compact_box p.1 p.2 (p.1+1:ℝ) (p.2+1:ℝ))
    have hf := (measurable_mass (compact_box p.1 p.2 (p.1+1:ℝ) (p.2+1:ℝ))).pow_const 4
    simp only [cell,countBox,← ENNReal.toReal_pow]
    exact integrable_toReal_of_lintegral_ne_top hf.aemeasurable h
  refine ⟨∫ u, cell (0,0) u ^4 ∂μ,integral_nonneg (fun _ => by positivity : ∀ u, 0 ≤ cell (0,0) u ^4),
    fun p => ⟨hi p,le_of_eq ?_⟩⟩
  obtain ⟨T,hT,he⟩ := translate_cells hw p
  have hm : Measurable (cell (0,0)) := meas_count _ _ _ _
  refine (integral_congr_ae (f := fun u => cell p u ^4)
    (g := fun u => cell (0,0) (T u) ^4) (he.mono fun _ h => congrArg (· ^ (4:ℕ)) h)).trans ?_
  exact (integral_map hT.measurable.aemeasurable (hm.pow_const (4:ℕ)).aestronglyMeasurable).symm.trans
    (by rw [hT.map_eq])

/-! Separate collisions algebraically. Fourth moments of single variables
control every repeated index. No covariance estimate at collisions is used. -/

section
variable {ι : Type*} [DecidableEq ι]

def orderedFour (s : Finset ι) (f : ι → ℝ) :=
  ∑ i ∈ s, f i * ∑ j ∈ s.erase i, f j *
    ∑ k ∈ (s.erase i).erase j, f k * ∑ l ∈ ((s.erase i).erase j).erase k, f l

lemma two_distinct (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i * ∑ j ∈ s.erase i, f j) =
    (∑ i ∈ s, f i)^2 - ∑ i ∈ s, (f i)^2 := by
  rw [sq,Finset.sum_mul,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_erase_eq_sub hi]
  ring

lemma three_distinct (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i * ∑ j ∈ s.erase i, f j * ∑ k ∈ (s.erase i).erase j, f k) =
    (∑ i ∈ s, f i)^3 - 3*(∑ i ∈ s, f i)*(∑ i ∈ s, f i ^2) + 2*(∑ i ∈ s, f i ^3) := by
  let x := ∑ i ∈ s, f i
  let y := ∑ i ∈ s, f i ^2
  calc
    _ = ∑ i ∈ s, ((x^2-y)*f i - (2*x)*f i ^2 + 2*f i ^3) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [two_distinct,Finset.sum_erase_eq_sub hi,Finset.sum_erase_eq_sub hi]
      unfold x y
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
        ← Finset.mul_sum]
      unfold x y
      ring

lemma four_distinct (s : Finset ι) (f : ι → ℝ) :
    orderedFour s f =
      (∑ i ∈ s, f i)^4 - 6*(∑ i ∈ s, f i)^2*(∑ i ∈ s, f i ^2) +
      3*(∑ i ∈ s, f i ^2)^2 + 8*(∑ i ∈ s, f i)*(∑ i ∈ s, f i ^3) -
      6*(∑ i ∈ s, f i ^4) := by
  let x := ∑ i ∈ s, f i
  let y := ∑ i ∈ s, f i ^2
  let z := ∑ i ∈ s, f i ^3
  calc
    _ = ∑ i ∈ s, ((x^3-3*x*y+2*z)*f i + (-3*x^2+3*y)*f i ^2 + (6*x)*f i ^3 - 6*f i ^4) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [three_distinct,Finset.sum_erase_eq_sub hi,Finset.sum_erase_eq_sub hi,
        Finset.sum_erase_eq_sub hi]
      unfold x y z
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
        ← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum]
      unfold x y z
      ring

/-- The equality above is a Newton identity for the ordered sum over
distinct indices. Bounding its error in terms of single-site fourth powers
allows signed summands and keeps the cost quadratic in the number of sites. -/
lemma remove_collisions (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i)^4 ≤ 2*orderedFour s f + 114*s.card*(∑ i ∈ s, f i ^4) := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simp [orderedFour]
  let x := ∑ i ∈ s, f i
  let y := ∑ i ∈ s, f i ^2
  let z := ∑ i ∈ s, f i ^3
  let t := ∑ i ∈ s, f i ^4
  have hu : y^2 ≤ s.card*t := by
    have h := sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => f i ^2)
    simp only [← pow_mul] at h
    exact h
  have ht : t ≤ s.card*t :=
    le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ => by positivity)
      (by exact_mod_cast hs.card_pos)
  have hv : 0 ≤ x^2*y + 2*x*z + t := by
    unfold y z t
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_nonneg fun i _ => by nlinarith only [sq_nonneg (x*f i + f i ^2)]
  rw [four_distinct]
  change x^4 ≤ 2*(x^4 - 6*x^2*y + 3*y^2 + 8*x*z - 6*t) + 114*s.card*t
  nlinarith only [hu,ht,hv,sq_nonneg (x^2-10*y)]

end

end

section

/-! A uniform summation lemma for four-point bounds with nearest-neighbour
decay. Squaring the kernel of a closest pair leaves two summable factors. -/

def peak (x y z : ℝ) := max x (max y z)

lemma peak_sq (x y z : ℝ) : (peak x y z)^2 ≤ x^2+y^2+z^2 := by
  unfold peak
  rcases max_choice x (max y z) with h|h
  · rw [h]
    linarith [sq_nonneg y,sq_nonneg z]
  rw [h]
  rcases max_choice y z with e|e
  · rw [e]
    linarith [sq_nonneg x,sq_nonneg z]
  · rw [e]
    linarith [sq_nonneg x,sq_nonneg y]

lemma peak_edge {a b c d m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h1 : a ≤ m) (h2 : b ≤ m) :
    a*b*c*d ≤ m^2 * (c^2+d^2) := by
  rw [mul_assoc (a*b)]
  exact mul_le_mul (by rw [sq]; exact mul_le_mul h1 h2 hb (ha.trans h1))
    (by nlinarith [sq_nonneg (c-d),sq_nonneg c,sq_nonneg d]) (mul_nonneg hc hd) (sq_nonneg _)

def chargePair {ι : Type*} (K : ι → ι → ℝ) (a b c d : ι) :=
  K a b ^2 * ((K c a ^2 + K c b ^2 + K c d ^2) + (K d a ^2 + K d b ^2 + K d c ^2))

def chargeAll {ι : Type*} (K : ι → ι → ℝ) (a b c d : ι) :=
  chargePair K a b c d + chargePair K a c b d + chargePair K a d b c +
  chargePair K b c a d + chargePair K b d a c + chargePair K c d a b

def nearest4 {ι : Type*} (K : ι → ι → ℝ) (a b c d : ι) :=
  peak (K a b) (K a c) (K a d) * peak (K b a) (K b c) (K b d) *
    peak (K c a) (K c b) (K c d) * peak (K d a) (K d b) (K d c)

lemma charge_nn {ι : Type*} (K : ι → ι → ℝ) (a b c d : ι) :
    0 ≤ chargeAll K a b c d := by unfold chargeAll chargePair; positivity

lemma nearest_le {ι : Type*} (K : ι → ι → ℝ) (hK : ∀ i j, 0 ≤ K i j)
    (hs : ∀ i j, K i j = K j i) (a b c d : ι) :
    nearest4 K a b c d ≤ chargeAll K a b c d := by
  let m := (max (K a b) (max (K a c) (max (K a d) (max (K b c) (max (K b d) (K c d))))))
  let A := peak (K a b) (K a c) (K a d)
  have ha : 0 ≤ A := (hK _ _).trans (le_max_left _ _)
  have ua : A ≤ m := by
    unfold A peak m
    refine max_le ?_ (max_le ?_ ?_) <;> simp
  let B := peak (K b a) (K b c) (K b d)
  have hb : 0 ≤ B := (hK _ _).trans (le_max_left _ _)
  have ub : B ≤ m := by
    unfold B peak m
    rw [hs b a]
    refine max_le ?_ (max_le ?_ ?_) <;> simp
  let C := peak (K c a) (K c b) (K c d)
  have hc : 0 ≤ C := (hK _ _).trans (le_max_left _ _)
  have uc : C ≤ m := by
    unfold C peak m
    rw [hs c a, hs c b]
    refine max_le ?_ (max_le ?_ ?_) <;> simp
  let D := peak (K d a) (K d b) (K d c)
  have hd : 0 ≤ D := (hK _ _).trans (le_max_left _ _)
  have ud : D ≤ m := by
    unfold D peak m
    rw [hs d a, hs d b, hs d c]
    refine max_le ?_ (max_le ?_ ?_) <;> simp
  have he : m = K a b ∨ m = K a c ∨ m = K a d ∨ m = K b c ∨ m = K b d ∨ m = K c d := by
    unfold m
    rcases max_choice (K a b) (max (K a c) (max (K a d) (max (K b c) (max (K b d) (K c d))))) with h0|h0
    · rw [h0]; exact Or.inl rfl
    rcases max_choice (K a c) (max (K a d) (max (K b c) (max (K b d) (K c d)))) with h1|h1
    · rw [h0,h1]; simp
    rcases max_choice (K a d) (max (K b c) (max (K b d) (K c d))) with h2|h2
    · rw [h0,h1,h2]; simp
    rcases max_choice (K b c) (max (K b d) (K c d)) with h3|h3
    · rw [h0,h1,h2,h3]; simp
    rcases max_choice (K b d) (K c d) with h4|h4
    · rw [h0,h1,h2,h3,h4]; simp
    rw [h0,h1,h2,h3,h4]
    simp
  have hn (i j k l : ι) : 0 ≤ chargePair K i j k l := by unfold chargePair; positivity
  change A*B*C*D ≤ _
  unfold chargeAll
  rcases he with h|h|h|h|h|h
  · refine (peak_edge ha hb hc hd ua ub).trans ?_
    rw [h]
    refine le_trans (b := chargePair K a b c d) ?_ ?_
    · unfold chargePair C D
      have h1 := peak_sq (K c a) (K c b) (K c d)
      have h2 := peak_sq (K d a) (K d b) (K d c)
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      linarith only [h1,h2]
    · linarith only [hn a c b d, hn a d b c, hn b c a d, hn b d a c, hn c d a b]
  · rw [show A*B*C*D = A*C*B*D by ring]
    refine (peak_edge ha hc hb hd ua uc).trans ?_
    rw [h]
    refine le_trans (b := chargePair K a c b d) ?_ ?_
    · unfold chargePair B D
      have h1 := peak_sq (K b a) (K b c) (K b d)
      have h2 := peak_sq (K d a) (K d b) (K d c)
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      linarith only [h1,h2]
    · linarith only [hn a b c d, hn a d b c, hn b c a d, hn b d a c, hn c d a b]
  · rw [show A*B*C*D = A*D*B*C by ring]
    refine (peak_edge ha hd hb hc ua ud).trans ?_
    rw [h]
    refine le_trans (b := chargePair K a d b c) ?_ ?_
    · unfold chargePair B C
      have h1 := peak_sq (K b a) (K b c) (K b d)
      have h2 := peak_sq (K c a) (K c b) (K c d)
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      linarith only [h1,h2]
    · linarith only [hn a b c d, hn a c b d, hn b c a d, hn b d a c, hn c d a b]
  · rw [show A*B*C*D = B*C*A*D by ring]
    refine (peak_edge hb hc ha hd ub uc).trans ?_
    rw [h]
    refine le_trans (b := chargePair K b c a d) ?_ ?_
    · unfold chargePair A D
      have h1 := peak_sq (K a b) (K a c) (K a d)
      have h2 := peak_sq (K d a) (K d b) (K d c)
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      linarith only [h1,h2]
    · linarith only [hn a b c d, hn a c b d, hn a d b c, hn b d a c, hn c d a b]
  · rw [show A*B*C*D = B*D*A*C by ring]
    refine (peak_edge hb hd ha hc ub ud).trans ?_
    rw [h]
    refine le_trans (b := chargePair K b d a c) ?_ ?_
    · unfold chargePair A C
      have h1 := peak_sq (K a b) (K a c) (K a d)
      have h2 := peak_sq (K c a) (K c b) (K c d)
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      linarith only [h1,h2]
    · linarith only [hn a b c d, hn a c b d, hn a d b c, hn b c a d, hn c d a b]
  · rw [show A*B*C*D = C*D*A*B by ring]
    refine (peak_edge hc hd ha hb uc ud).trans ?_
    rw [h]
    refine le_trans (b := chargePair K c d a b) ?_ ?_
    · unfold chargePair A B
      have h1 := peak_sq (K a b) (K a c) (K a d)
      have h2 := peak_sq (K b a) (K b c) (K b d)
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      linarith only [h1,h2]
    · linarith only [hn a b c d, hn a c b d, hn a d b c, hn b c a d, hn b d a c]

section
variable {ι : Type*} (S : Finset ι)

def quad (F : ι → ι → ι → ι → ℝ) :=
  ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S, F a b c d

lemma quad_add (F G : ι → ι → ι → ι → ℝ) :
    quad S (fun a b c d => F a b c d + G a b c d) = quad S F + quad S G := by
  simp only [quad,Finset.sum_add_distrib]

lemma quad12 (F : ι → ι → ι → ι → ℝ) :
    quad S F = quad S (fun a b c d => F b a c d) :=
  Finset.sum_comm

lemma quad23 (F : ι → ι → ι → ι → ℝ) :
    quad S F = quad S (fun a b c d => F a c b d) :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma quad34 (F : ι → ι → ι → ι → ℝ) :
    quad S F = quad S (fun a b c d => F a b d c) :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma charge_total (K : ι → ι → ℝ) : quad S (chargeAll K) = 6*quad S (chargePair K) := by
  let P := chargePair K
  have h1 := quad23 S P
  have h2 := h1.trans (quad34 S _)
  have h3 := h1.trans (quad12 S _)
  have h4 := h3.trans (quad34 S _)
  have h5 := h4.trans (quad23 S _)
  change quad S (fun a b c d => P a b c d + P a c b d + P a d b c +
    P b c a d + P b d a c + P c d a b) = 6*quad S P
  rw [quad_add,quad_add,quad_add,quad_add,quad_add,← h5,← h4,← h3,← h2,← h1]
  ring

lemma charge_sum {K : ι → ι → ℝ} {B : ℝ} (hb : 0 ≤ B)
    (hr : ∀ a ∈ S, ∑ b ∈ S, K b a ^2 ≤ B) :
    quad S (chargeAll K) ≤ 36*((S.card:ℝ)*B)^2 := by
  let R := fun a b c d => K c a ^2 + K c b ^2 + K c d ^2
  have h1 (a b : ι) (ha : a ∈ S) (hb' : b ∈ S) :
      (∑ d ∈ S, ∑ c ∈ S, R a b c d) ≤ (S.card:ℝ)*(3*B) := by
    refine (Finset.sum_le_sum (g := fun _ => 3*B) (fun d hd => ?_)).trans_eq
      (by rw [Finset.sum_const,nsmul_eq_mul])
    unfold R
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
    linarith [hr a ha,hr b hb',hr d hd]
  have h2 (a b : ι) (ha : a ∈ S) (hb' : b ∈ S) :
      (∑ c ∈ S, ∑ d ∈ S, chargePair K a b c d) ≤ K a b ^2 * (6*S.card*B) := by
    change (∑ c ∈ S, ∑ d ∈ S, K a b ^2 * (R a b c d + R a b d c)) ≤ _
    simp only [← Finset.mul_sum,Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [Finset.sum_comm (f := fun c d => R a b c d)]
    linarith [h1 a b ha hb']
  rw [charge_total,quad]
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a ha =>
    Finset.sum_le_sum fun b hb' => h2 a b ha hb') (by norm_num : (0:ℝ) ≤ 6)) ?_
  simp only [← Finset.sum_mul]
  rw [Finset.sum_comm]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Finset.sum_le_sum hr) (by positivity : 0 ≤ (6:ℝ)*S.card*B)) (by norm_num : (0:ℝ) ≤ 6)).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  ring

end

section
variable {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω}

omit [DecidableEq ι] in
lemma four_integrable {X : ι → Ω → ℝ} (hm : ∀ i, AEStronglyMeasurable (X i) μ)
    {A : ℝ} (hx : ∀ i, fourth μ (X i) A) (a b c d : ι) :
    Integrable (fun u => X a u * X b u * X c u * X d u) μ := by
  refine (((hx a).1.add (hx b).1).add ((hx c).1.add (hx d).1)).mono'
    ((((hm a).mul (hm b)).mul (hm c)).mul (hm d)) (Eventually.of_forall fun u => ?_)
  simp only [Pi.add_apply,Real.norm_eq_abs,abs_mul]
  have h (x y : ℝ) : (|x| * |y|)^2 ≤ x^4 + y^4 := by
    rw [mul_pow,sq_abs,sq_abs]
    nlinarith only [sq_nonneg (x^2-y^2),sq_nonneg (x^2),sq_nonneg (y^2)]
  rw [mul_assoc (|X a u| * |X b u|)]
  nlinarith only [h (X a u) (X b u),h (X c u) (X d u),
    sq_nonneg (|X a u| * |X b u| - |X c u| * |X d u|),
    sq_nonneg (|X a u| * |X b u|),sq_nonneg (|X c u| * |X d u|)]

omit [DecidableEq ι] in
lemma subset_sum {S T : Finset ι} {f g : ι → ℝ} (h : T ⊆ S)
    (hb : ∀ i ∈ T, f i ≤ g i) (hn : ∀ i, 0 ≤ g i) : ∑ i ∈ T, f i ≤ ∑ i ∈ S, g i :=
  (Finset.sum_le_sum hb).trans (Finset.sum_le_sum_of_subset_of_nonneg h fun i _ _ => hn i)

def Distinct (a b c d : ι) : Prop :=
  b ≠ a ∧ c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c

lemma distinct_integral {S : Finset ι} {X : ι → Ω → ℝ} {F : ι → ι → ι → ι → ℝ}
    (hm : ∀ i, AEStronglyMeasurable (X i) μ)
    {A : ℝ} (hx : ∀ i, fourth μ (X i) A)
    (hn : ∀ a b c d, 0 ≤ F a b c d)
    (he : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, Distinct a b c d →
      (∫ u, X a u * X b u * X c u * X d u ∂μ) ≤ F a b c d) :
    Integrable (fun u => orderedFour S (fun i => X i u)) μ ∧
      (∫ u, orderedFour S (fun i => X i u) ∂μ) ≤ quad S F := by
  let T := fun a b => (S.erase a).erase b
  let U := fun a b c => (T a b).erase c
  have hi := four_integrable hm hx
  have h3 (a b c : ι) := integrable_finsetSum (U a b c) (fun d _ => hi a b c d)
  have h2 (a b : ι) := integrable_finsetSum (T a b) (fun c _ => h3 a b c)
  have h1 (a : ι) := integrable_finsetSum (S.erase a) (fun b _ => h2 a b)
  have eq (u : Ω) : orderedFour S (fun i => X i u) =
      ∑ a ∈ S, ∑ b ∈ S.erase a, ∑ c ∈ T a b, ∑ d ∈ U a b c,
        X a u * X b u * X c u * X d u := by
    simp only [orderedFour,T,U,Finset.mul_sum,mul_assoc]
  simp only [eq]
  refine ⟨integrable_finsetSum _ (fun a _ => h1 a),?_⟩
  rw [integral_finsetSum _ (fun a _ => h1 a)]
  unfold quad
  refine Finset.sum_le_sum fun a ha => ?_
  rw [integral_finsetSum _ (fun b _ => h2 a b)]
  refine subset_sum (Finset.erase_subset _ _) (fun b hb => ?_)
    (fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hn _ _ _ _)
  rw [integral_finsetSum _ (fun c _ => h3 a b c)]
  have hs : T a b ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  refine subset_sum hs (fun c hc => ?_) (fun _ => Finset.sum_nonneg fun _ _ => hn _ _ _ _)
  rw [integral_finsetSum _ (fun d _ => hi a b c d)]
  refine subset_sum ((Finset.erase_subset _ _).trans hs) (fun d hd => ?_) (hn _ _ _)
  obtain ⟨hba,hb⟩ := Finset.mem_erase.mp hb
  obtain ⟨hcb,hc'⟩ := Finset.mem_erase.mp hc
  obtain ⟨hca,hc⟩ := Finset.mem_erase.mp hc'
  obtain ⟨hdc,hd'⟩ := Finset.mem_erase.mp hd
  obtain ⟨hdb,hd''⟩ := Finset.mem_erase.mp hd'
  obtain ⟨hda,hd⟩ := Finset.mem_erase.mp hd''
  exact he _ ha _ hb _ hc _ hd ⟨hba,hca,hcb,hda,hdb,hdc⟩

/-- B bounds each row sum of squared weights. The nearest-neighbour
product contributes at most a constant times B squared per pair of free
sites. The collision estimate uses A alone. -/
lemma fourth_separated {S : Finset ι} {X : ι → Ω → ℝ} {K : ι → ι → ℝ}
    (hm : ∀ i, AEStronglyMeasurable (X i) μ)
    {A B C : ℝ} (hx : ∀ i, fourth μ (X i) A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hn : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i)
    (hr : ∀ a ∈ S, ∑ b ∈ S, K b a ^2 ≤ B)
    (he : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, Distinct a b c d →
      (∫ u, X a u * X b u * X c u * X d u ∂μ) ≤ C*nearest4 K a b c d) :
    fourth μ (fun u => ∑ a ∈ S, X a u) ((72*C*B^2+114*A)*S.card^2) := by
  have h := distinct_integral (S := S) (F := fun a b c d => C * chargeAll K a b c d) hm hx
    (fun _ _ _ _ => mul_nonneg hc (charge_nn _ _ _ _ _)) (fun a ha b hb' c hc' d hd h =>
      (he a ha b hb' c hc' d hd h).trans
        (mul_le_mul_of_nonneg_left (nearest_le _ hn hs _ _ _ _) hc))
  have hi := integrable_finsetSum S (fun i _ => (hx i).1)
  refine fourth_dom (S.aestronglyMeasurable_fun_sum (fun i _ => hm i))
    ((h.1.const_mul 2).fun_add (hi.const_mul (114*S.card)))
    (Eventually.of_forall fun u => remove_collisions S (fun i => X i u)) ?_
  rw [integral_add (h.1.const_mul _) (hi.const_mul _),integral_const_mul,integral_const_mul,
    integral_finsetSum _ (fun i _ => (hx i).1)]
  have hch := h.2
  simp only [quad,← Finset.mul_sum] at hch
  have hc' := hch.trans (mul_le_mul_of_nonneg_left (charge_sum S hb hr) hc)
  refine (add_le_add (mul_le_mul_of_nonneg_left hc' (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := S) (fun i _ => (hx i).2))
      (by positivity : (0:ℝ) ≤ 114*S.card))).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  ring

end

/-! Dyadic shells for the critical power of the distance. -/

lemma dyad_sum {ι : Type*} {g : ι → ℕ} {w : ι → ℝ} (d : ℕ)
    (hcount : ∀ (S : Finset ι) (r : ℕ), 0 < r → (∀ i ∈ S, g i < r) → S.card ≤ (2*r)^d)
    (hsmall : ∀ i, w i ≤ 1)
    (hdec : ∀ (r : ℕ), 0 < r → ∀ i, r ≤ g i → w i ≤ 1/(r:ℝ)^d)
    (S : Finset ι) (n : ℕ) (hs : ∀ i ∈ S, g i < 2^n) :
    ∑ i ∈ S, w i ≤ 4^d*((n:ℝ)+1) := by
  induction n generalizing S with
  | zero =>
    have hc := hcount S 1 one_pos (by simpa using hs)
    refine (Finset.sum_le_sum fun i (_ : i ∈ S) => hsmall i).trans ?_
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_zero,zero_add]
    exact_mod_cast hc.trans (Nat.pow_le_pow_left (by norm_num) _)
  | succ n ih =>
    let I := S.filter (fun i => g i < 2^n)
    let J := S.filter (fun i => ¬g i < 2^n)
    have hu := ih I (fun _ h => (Finset.mem_filter.mp h).2)
    have hc := hcount J (2^(n+1)) (by positivity)
      (fun i h => hs i (Finset.mem_filter.mp h).1)
    have hj : ∑ i ∈ J, w i ≤ 4^d := by
      have h (i : ι) (hi : i ∈ J) : w i ≤ 1/(↑((2:ℕ)^n):ℝ)^d :=
        hdec _ (by positivity) i (le_of_not_gt (Finset.mem_filter.mp hi).2)
      refine (Finset.sum_le_sum h).trans ?_
      rw [Finset.sum_const,nsmul_eq_mul]
      have hc' : (J.card:ℝ) ≤ (4*(↑((2:ℕ)^n):ℝ))^d := by
        exact_mod_cast hc.trans_eq (by rw [pow_succ]; ring)
      refine (mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ 1/(↑((2:ℕ)^n):ℝ)^d)).trans_eq ?_
      rw [mul_pow]
      field_simp
    rw [← Finset.sum_filter_add_sum_filter_not S (fun i => g i < 2^n)]
    rw [Nat.cast_succ]
    exact (add_le_add hu hj).trans_eq (by ring)

abbrev Site := ℕ × ℕ

def gap (p q : Site) : ℕ := max (Nat.dist p.1 q.1) (Nat.dist p.2 q.2)

def decay (p q : Site) : ℝ := 1/(1+(gap p q:ℝ))

lemma gap_comm (p q : Site) : gap p q = gap q p := by
  unfold gap
  rw [Nat.dist_comm p.1,Nat.dist_comm p.2]

lemma decay_comm (p q : Site) : decay p q = decay q p := by unfold decay; rw [gap_comm]

lemma decay_nn (p q : Site) : 0 ≤ decay p q := by unfold decay; positivity

def axisRange (a r : ℕ) := Finset.Ico (a-r) (a+r)

lemma mem_axisRange {a r b : ℕ} (h : Nat.dist b a < r) : b ∈ axisRange a r := by
  unfold Nat.dist at h
  rw [axisRange,Finset.mem_Ico]
  omega

lemma card_axisRange (a r : ℕ) : (axisRange a r).card ≤ 2*r := by
  rw [axisRange,Nat.card_Ico]
  omega

lemma gap_count (p : Site) (S : Finset Site) (r : ℕ) (_hr : 0 < r)
    (hs : ∀ q ∈ S, gap q p < r) : S.card ≤ (2*r)^2 := by
  have h : S ⊆ axisRange p.1 r ×ˢ axisRange p.2 r := by
    intro q hq
    have he := max_lt_iff.mp (hs q hq)
    exact Finset.mem_product.mpr ⟨mem_axisRange he.1,mem_axisRange he.2⟩
  refine (Finset.card_le_card h).trans ?_
  rw [Finset.card_product,sq]
  exact Nat.mul_le_mul (card_axisRange _ _) (card_axisRange _ _)

lemma tile_gap {a b j k n : ℕ} (hj : j ≤ n) (hk : k ≤ n)
    {p q : Site} (hp : p ∈ tile a b (2^j) (2^k)) (hq : q ∈ tile a b (2^j) (2^k)) :
    gap q p < 2^n := by
  simp only [tile, Finset.mem_product, Finset.mem_Ico] at hp hq
  have h1 : 2^j ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) hj
  have h2 : 2^k ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) hk
  unfold gap Nat.dist
  omega

lemma decay_row {S : Finset Site} {n : ℕ} (p : Site) (hg : ∀ q ∈ S, gap q p < 2^n) :
    ∑ q ∈ S, (decay q p)^2 ≤ 16*((n:ℝ)+1) := by
  rw [show (16:ℝ) = 4^2 by norm_num]
  refine dyad_sum (g := fun q => gap q p) (w := fun q => (decay q p)^2) 2
    (gap_count p) (fun q => ?_) (fun r hr q hq => ?_) S n hg
  · exact pow_le_one₀ (decay_nn _ _) (div_le_self zero_le_one
      (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  · unfold decay
    rw [div_pow,one_pow]
    have h : (r:ℝ) ≤ (gap q p:ℝ) := by exact_mod_cast hq
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀
      (by positivity) (h.trans (le_add_of_nonneg_left zero_le_one)) _)

/-! A finite colouring separates different cells. -/

def Spaced (D : ℕ) (a b c d : Site) : Prop :=
  D ≤ gap a b ∧ D ≤ gap a c ∧ D ≤ gap b c ∧ D ≤ gap a d ∧ D ≤ gap b d ∧ D ≤ gap c d

def colour (D : ℕ) (p : Site) := (p.1 % D,p.2 % D)

lemma mod_separation {x y D : ℕ} (he : x % D = y % D) (hl : Nat.dist x y < D) :
    x = y := by
  have hd : D * Nat.dist (x / D) (y / D) = Nat.dist x y := by
    rw [← Nat.dist_mul_left,← Nat.dist_add_add_left (x % D)]
    rw [Nat.mod_add_div,he,Nat.mod_add_div]
  have h : x/D = y/D := by
    by_contra h
    have h' := Nat.mul_le_mul_left D (Nat.dist_pos_of_ne h)
    omega
  have hx := Nat.mod_add_div x D
  rw [he,h,Nat.mod_add_div] at hx
  exact hx.symm

lemma colour_gap {D : ℕ} {p q : Site} (he : colour D p = colour D q) (hne : q ≠ p) :
    D ≤ gap p q := by
  by_contra! h
  obtain ⟨h1,h2⟩ := max_lt_iff.mp h
  exact hne (Prod.ext (mod_separation (congrArg Prod.fst he) h1)
    (mod_separation (congrArg Prod.snd he) h2)).symm

def SparseEstimate (μ : Measure Wave) (X : Site → Wave → ℝ) (D : ℕ) (C : ℝ) : Prop :=
  ∀ a b c d : Site, Spaced D a b c d →
    (∫ u, X a u * X b u * X c u * X d u ∂μ) ≤ C * nearest4 decay a b c d

def Blocks (μ : Measure Wave) (X : Site → Wave → ℝ) (C : ℝ) : Prop :=
  ∀ n j k : ℕ, j ≤ n → k ≤ n → ∀ a b : ℕ,
    fourth μ (fun u => ∑ p ∈ tile a b (2^j) (2^k), X p u)
      (C * ((n+1 : ℝ) * 2^j * 2^k)^2)

lemma one_colour {μ : Measure Wave} {X : Site → Wave → ℝ}
    (hm : ∀ p, AEStronglyMeasurable (X p) μ)
    {A C : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ C) (hx : ∀ p, fourth μ (X p) A)
    {D : ℕ} (he : SparseEstimate μ X D C)
    {n j k a b : ℕ} (hj : j ≤ n) (hk : k ≤ n)
    {S : Finset Site} (ht : S ⊆ tile a b (2^j) (2^k))
    (hs : ∀ p ∈ S, ∀ q ∈ S, colour D p = colour D q) :
    fourth μ (fun u => ∑ p ∈ S, X p u) ((72*C*16^2 + 114*A) * (((n:ℝ)+1)*2^j*2^k)^2) := by
  have hs' (p : Site) (hp : p ∈ S) (q : Site) (hq : q ∈ S) := colour_gap (hs p hp q hq)
  have hr := fun p (hp : p ∈ S) => decay_row (S := S) (n := n) p
    (fun q hq => tile_gap hj hk (ht hp) (ht hq))
  refine fourth_mono (fourth_separated hm hx (by positivity) hc decay_nn decay_comm hr ?_) ?_
  · intro p hp q hq r hq' t ht' h
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h
    exact he p q r t ⟨hs' p hp q hq h1,hs' p hp r hq' h2,hs' q hq r hq' h3,
      hs' p hp t ht' h4,hs' q hq t ht' h5,hs' r hq' t ht' h6⟩
  · have hm' : (S.card:ℝ) ≤ 2^j*2^k := by
      have h' := Finset.card_le_card ht
      simp only [tile,Finset.card_product,Nat.card_Ico,Nat.add_sub_cancel_left] at h'
      exact_mod_cast h'
    have ha' : 114*A ≤ 114*A*((n:ℝ)+1)^2 :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp))
    refine (mul_le_mul (add_le_add le_rfl ha') (pow_le_pow_left₀ (by positivity) hm' 2)
      (by positivity) (by positivity)).trans_eq ?_
    ring

lemma sparse_blocks {μ : Measure Wave} {X : Site → Wave → ℝ}
    (hm : ∀ p, AEStronglyMeasurable (X p) μ)
    {A C : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ C) (hx : ∀ p, fourth μ (X p) A)
    {D : ℕ} (hd : 0 < D) (he : SparseEstimate μ X D C) :
    ∃ L : ℝ, 0 ≤ L ∧ Blocks μ X L := by
  let T := Finset.range D ×ˢ Finset.range D
  refine ⟨(T.card:ℝ)^4*(72*C*16^2 + 114*A),by positivity,?_⟩
  intro n j k hj hk a b
  let R := tile a b (2^j) (2^k)
  let S := fun t => R.filter fun p => colour D p = t
  let Y := fun t u => ∑ p ∈ S t, X p u
  have hm' (t : Site) : AEStronglyMeasurable (Y t) μ :=
    (S t).aestronglyMeasurable_fun_sum fun p _ => hm p
  have h (t : Site) := one_colour hm ha hc hx he hj hk (a := a) (b := b) (S := S t)
    (Finset.filter_subset _ _) (fun _ hp _ hq =>
      (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)
  have hT : ∀ p ∈ R, colour D p ∈ T := fun _ _ => Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.mod_lt _ hd),Finset.mem_range.mpr (Nat.mod_lt _ hd)⟩
  have heq : (fun u => ∑ p ∈ R, X p u) = fun u => ∑ t ∈ T, Y t u := by
    funext u
    exact (Finset.sum_fiberwise_of_maps_to hT (fun p => X p u)).symm
  rw [heq, mul_assoc ((T.card:ℝ)^4)]
  exact fourth_sum (fun t _ => hm' t) (fun t _ => h t)

end

section

/-! Fourth moment estimates for sums of products on boundary segments. -/

def std4 := ∫ x, x^4 ∂gaussianReal 0 1

lemma std4_nn : 0 ≤ std4 := integral_nonneg fun _ => by positivity

section
variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}

lemma fourth_of_en {X : Ω → ℝ} {B : ℝ} (hx : AEStronglyMeasurable X P) (hb : 0 ≤ B)
    (h : (∫⁻ u, ENNReal.ofReal ((X u)^4) ∂P) ≤ ENNReal.ofReal B) :
    fourth P X B := by
  have hp : ∀ u, (0:ℝ) ≤ X u ^4 := fun _ => by positivity
  have hi : Integrable (fun u => X u ^4) P :=
    ⟨hx.pow _, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hp)).mpr
      (h.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hp)] at h
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff hb).mp h⟩

lemma gaussian_fourth {Y : Ω → ℝ} (hy : HasGaussianLaw Y P) (hz : (∫ u, Y u ∂P) = 0) :
    fourth P Y (std4 * variance Y P ^2) := by
  have hi : MemLp Y (↑(4:ℕ)) P := hy.memLp (by simp)
  have hh := hi.integrable_norm_pow (by decide : (4:ℕ) ≠ 0)
  have e (x : ℝ) : |x|^4 = x^4 := by rw [show 4 = (2:ℕ)*2 by rfl,pow_mul,sq_abs,pow_mul]
  refine ⟨by simpa only [Real.norm_eq_abs,e] using hh,le_of_eq ?_⟩
  let s := Real.sqrt (variance Y P)
  have hs : s^2 = variance Y P := Real.sq_sqrt (variance_nonneg _ _)
  have he : P.map Y = (gaussianReal 0 1).map (s * ·) := by
    rw [hy.map_eq_gaussianReal,hz,gaussianReal_map_const_mul,mul_zero,mul_one]
    congr 1
    ext
    simp only [Real.coe_toNNReal _ (variance_nonneg _ _),hs]
    rfl
  have hm : Measurable (fun x : ℝ => x^4) := by fun_prop
  rw [← integral_map hy.aemeasurable hm.aestronglyMeasurable, he,integral_map
    (by fun_prop : AEMeasurable (s * ·) (gaussianReal 0 1)) hm.aestronglyMeasurable]
  simp only [mul_pow,integral_const_mul]
  unfold std4
  rw [← hs]
  ring

lemma gaussian_linear [Fintype ι] {Y : ι → Ω → ℝ}
    (hy : HasGaussianLaw (fun u i => Y i u) P) (c : ι → ℝ) :
    HasGaussianLaw (fun u => ∑ i, c i * Y i u) P := by
  let L : (ι → ℝ) →L[ℝ] ℝ := ∑ i, c i • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)
  convert! hy.map_fun L using 1
  ext
  simp [L]

lemma row_quadratic [Fintype ι] (M : ι → ι → ℝ) (c : ι → ℝ) {B : ℝ}
    (hs : ∀ i j, M i j = M j i) (hr : ∀ i, ∑ j, |M i j| ≤ B) :
    ∑ i, ∑ j, c j*(c i*M i j) ≤ B * ∑ i, (c i)^2 := by
  let U := fun i j => c i ^2 * |M i j|
  have h (i j : ι) : c j*(c i*M i j) ≤ (1/2)*(U i j+U j i) := by
    unfold U
    rw [hs j i]
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul]
    have h' : 2 * |c i| * |c j| ≤ c i ^2 + c j ^2 := by
      nlinarith [sq_nonneg (|c i| - |c j|),sq_abs (c i),sq_abs (c j)]
    linarith only [mul_le_mul_of_nonneg_right h' (abs_nonneg (M i j))]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j).trans ?_
  simp only [← Finset.mul_sum,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => U j i)]
  have hb : (∑ i, ∑ j, U i j) ≤ B * ∑ i, (c i)^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold U
    rw [← Finset.mul_sum,mul_comm B]
    exact mul_le_mul_of_nonneg_left (hr i) (sq_nonneg _)
  linarith

lemma weighted_fourth [Fintype ι] {Y : ι → Ω → ℝ}
    (hy : HasGaussianLaw (fun u i => Y i u) P) (hz : ∀ i, (∫ u, Y i u ∂P) = 0)
    {B : ℝ} (hr : ∀ i, ∑ j, |covariance (Y i) (Y j) P| ≤ B) (c : ι → ℝ) :
    fourth P (fun u => ∑ i, c i * Y i u)
      (std4 * B^2 * Fintype.card ι * (∑ i, (c i)^4)) := by
  have := hy.isProbabilityMeasure
  have hl (i : ι) : MemLp (fun u => c i * Y i u) 2 P :=
    (hy.eval i).memLp_two.const_mul _
  have he : (∫ u, ∑ i, c i * Y i u ∂P) = 0 := by
    rw [integral_finsetSum _ fun i _ => (hl i).integrable (by norm_num)]
    simp [integral_const_mul,hz]
  have hv : variance (fun u => ∑ i, c i * Y i u) P ≤ B * ∑ i, c i ^2 := by
    rw [variance_fun_sum hl]
    simp only [covariance_const_mul_left,covariance_const_mul_right]
    exact row_quadratic _ c (fun _ _ => covariance_comm _ _) hr
  have hc : (∑ i, c i ^2)^2 ≤ (Fintype.card ι:ℝ) * ∑ i, c i ^4 := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => c i ^2)
    simp only [← pow_mul,Finset.card_univ] at h
    exact h
  refine fourth_mono (gaussian_fourth (gaussian_linear hy c) he) ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (variance_nonneg _ _) hv 2) std4_nn).trans ?_
  rw [mul_pow,← mul_assoc, mul_assoc _ (Fintype.card ι:ℝ)]
  exact mul_le_mul_of_nonneg_left hc (mul_nonneg std4_nn (sq_nonneg _))
end

lemma independent_fourth {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] {X Y : ι → Ω → ℝ}
    (mx : ∀ i, Measurable (X i)) (my : ∀ i, Measurable (Y i))
    (gx : ∀ i, fourth P (X i) std4)
    (hy : HasGaussianLaw (fun u i => Y i u) P) (hz : ∀ i, (∫ u, Y i u ∂P) = 0)
    (hi : IndepFun (fun u i => X i u) (fun u i => Y i u) P)
    {B : ℝ} (hr : ∀ i, ∑ j, |covariance (Y i) (Y j) P| ≤ B) :
    fourth P (fun u => ∑ i, X i u * Y i u) ((std4 * B * Fintype.card ι)^2) := by
  let x := fun u i => X i u
  let y := fun u i => Y i u
  have hx : Measurable x := measurable_pi_lambda _ mx
  have hy' : Measurable y := measurable_pi_lambda _ my
  let G := fun p : (ι → ℝ) × (ι → ℝ) => ENNReal.ofReal ((∑ i, p.1 i * p.2 i)^4)
  let H := fun c : ι → ℝ => ENNReal.ofReal (std4 * B^2 * Fintype.card ι * ∑ i, c i ^4)
  have hm : Measurable G := by unfold G; fun_prop
  have hn : Measurable H := by unfold H; fun_prop
  have hs : Measurable (fun u => ∑ i, X i u * Y i u) :=
    Finset.measurable_fun_sum _ fun i _ => (mx i).mul (my i)
  refine fourth_of_en hs.aestronglyMeasurable (sq_nonneg _) ?_
  change (∫⁻ u, G (x u,y u) ∂P) ≤ _
  rw [← lintegral_map hm (hx.prodMk hy'),
    hi.map_prod_eq_prod_map_map hx.aemeasurable hy'.aemeasurable, lintegral_prod _ hm.aemeasurable]
  refine (lintegral_mono (g := H) fun c => ?_).trans ?_
  · rw [lintegral_map (show Measurable (fun y => G (c,y)) from hm.comp (measurable_const.prodMk measurable_id)) hy']
    exact fourth_en (weighted_fourth hy hz hr c)
  rw [lintegral_map hn hx]
  let k := std4 * B^2 * Fintype.card ι
  have hk : 0 ≤ k := mul_nonneg (mul_nonneg std4_nn (sq_nonneg _)) (by positivity)
  have hq := integrable_finsetSum Finset.univ (fun i _ => (gx i).1)
  change (∫⁻ u, ENNReal.ofReal (k * (∑ i, X i u ^4)) ∂P) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal (hq.const_mul k)
    (Eventually.of_forall fun _ => mul_nonneg hk (Finset.sum_nonneg fun _ _ => by positivity)),
    integral_const_mul,integral_finsetSum _ (fun i _ => (gx i).1)]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (gx i).2) hk).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
  unfold k
  ring

lemma read_fourth {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ) (x : Plane) :
    fourth μ (readWave x) std4 := by
  simpa only [read_var hw,one_pow,mul_one] using
    gaussian_fourth (hw.1.hasGaussianLaw_eval x) (hw.2.1 x)

def Frame (φ : ℝ → ℝ → Plane) : Prop :=
  ∀ a b s t, dist (φ a s) (φ b t)^2 = (a-b)^2 + (s-t)^2

def normalDiff (φ : ℝ → ℝ → Plane) (x h t : ℝ) (u : Wave) :=
  (readWave (φ (x+h) t) u - readWave (φ (x-h) t) u)/(2*h)

lemma normal_meas (φ : ℝ → ℝ → Plane) (x h t : ℝ) : Measurable (normalDiff φ x h t) :=
  ((read_meas _).sub (read_meas _)).div_const _

lemma joint_normal {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    {ι : Type} [Fintype ι] (φ : ℝ → ℝ → Plane) (x h : ℝ) (t : ι → ℝ) :
    HasGaussianLaw (fun u => (fun i => readWave (φ x (t i)) u,
      fun i => normalDiff φ x h (t i) u)) μ := by
  classical
  let S := (Finset.univ.image fun i => φ x (t i)) ∪
    ((Finset.univ.image fun i => φ (x+h) (t i)) ∪
    (Finset.univ.image fun i => φ (x-h) (t i)))
  have h0 (i : ι) : φ x (t i) ∈ S := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hp (i : ι) : φ (x+h) (t i) ∈ S := Finset.mem_union_right _
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hm (i : ι) : φ (x-h) (t i) ∈ S := Finset.mem_union_right _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  let L : (S → ℝ) →L[ℝ] (ι → ℝ) × (ι → ℝ) :=
    (ContinuousLinearMap.pi fun i =>
      (ContinuousLinearMap.proj (⟨_,h0 i⟩ : S) : (S → ℝ) →L[ℝ] ℝ)).prod
    (ContinuousLinearMap.pi fun i => (2*h)⁻¹ •
      ((ContinuousLinearMap.proj (⟨_,hp i⟩ : S) : (S → ℝ) →L[ℝ] ℝ) -
        ContinuousLinearMap.proj (⟨_,hm i⟩ : S)))
  simp only [normalDiff,← inv_mul_eq_div]
  exact (hw.1.hasGaussianLaw S).map L

lemma cross_cov_zero {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    {φ : ℝ → ℝ → Plane} (hf : Frame φ) (x h s t : ℝ) :
    covariance (readWave (φ x s)) (normalDiff φ x h t) μ = 0 := by
  have hd : dist (φ x s) (φ (x+h) t) = dist (φ x s) (φ (x-h) t) := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [hf,hf]
    ring
  unfold normalDiff
  rw [covariance_fun_div_right,covariance_fun_sub_right (read_lp hw _) (read_lp hw _)
    (read_lp hw _),hw.2.2,hw.2.2,hd,sub_self,zero_div]

lemma jupper (r : ℝ) : besselZero r ≤ 1 := by
  have hp : 0 < 2*Real.pi := by positivity
  have hi := (show Continuous (fun t => Real.cos (r*Real.cos t)) by fun_prop).intervalIntegrable
    (0:ℝ) (2*Real.pi) (μ := volume)
  have h := intervalIntegral.integral_mono_on hp.le hi (intervalIntegrable_const (c := (1:ℝ)))
    (fun _ _ => Real.cos_le_one _)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] at h
  exact (div_le_one hp).mpr h

lemma normal_cov {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    {φ : ℝ → ℝ → Plane} (hf : Frame φ) (x : ℝ) {h : ℝ} (hh : 0 < h) (s t : ℝ) :
    (s = t → |covariance (normalDiff φ x h s) (normalDiff φ x h t) μ| ≤ 1) ∧
    |s-t| * |covariance (normalDiff φ x h s) (normalDiff φ x h t) μ| ≤ 1 := by
  let z := dist (φ (x+h) s) (φ (x-h) t)
  have hz : 0 ≤ z := dist_nonneg
  have he : z^2 = 4*h^2+(s-t)^2 := by unfold z; rw [hf]; ring
  have h1 : dist (φ (x-h) s) (φ (x+h) t) = z := by
    apply (sq_eq_sq₀ dist_nonneg hz).mp
    rw [hf,he]
    ring
  have h2 (a : ℝ) : dist (φ a s) (φ a t) = |s-t| := by
    apply (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp
    rw [hf,sub_self,sq_abs]
    ring
  have hev : covariance (normalDiff φ x h s) (normalDiff φ x h t) μ =
      (besselZero |s-t| - besselZero z)/(2*h^2) := by
    unfold normalDiff
    rw [covariance_fun_div_left,covariance_fun_div_right,
      covariance_fun_sub_left (read_lp hw _) (read_lp hw _) (show MemLp (fun u => readWave (φ (x+h) t) u - readWave (φ (x-h) t) u) 2 μ from (read_lp hw _).sub (read_lp hw _)),
      covariance_fun_sub_right (read_lp hw _) (read_lp hw _) (read_lp hw _),
      covariance_fun_sub_right (read_lp hw _) (read_lp hw _) (read_lp hw _),
      hw.2.2,hw.2.2,hw.2.2,hw.2.2,h1,h2,h2]
    unfold z
    ring
  have hsub : |s-t| ≤ z := (sq_le_sq₀ (abs_nonneg _) hz).mp (by rw [sq_abs,he]; nlinarith)
  have hd := jlip |s-t| z
  rw [abs_of_nonpos (sub_nonpos.mpr hsub)] at hd
  rw [hev,abs_div,abs_of_pos (by positivity : 0 < 2*h^2),div_le_one (by positivity),
    ← mul_div_assoc, div_le_one (by positivity)]
  constructor
  · intro hst
    subst t
    simp only [sub_self,abs_zero,jzero] at he ⊢
    exact abs_le.mpr ⟨by linarith [sq_nonneg h,jupper z],by linarith [jlower z]⟩
  · refine (mul_le_mul_of_nonneg_left hd (abs_nonneg _)).trans ?_
    nlinarith [sq_abs (s-t),sq_nonneg (z-|s-t|)]

lemma nat_abs (x y : ℕ) : |(x:ℝ) - y| = Nat.dist x y := by
  rcases le_total x y with h|h
  · rw [Nat.dist_eq_sub_of_le h,Nat.cast_sub h,abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    ring
  · rw [Nat.dist_eq_sub_of_le_right h,Nat.cast_sub h,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

lemma linear_row {N n : ℕ} (hn : N ≤ 2^n) {w : Fin N → ℝ}
    (i : Fin N) (h0 : w i ≤ 1)
    (hw : ∀ j, (Nat.dist i.val j.val:ℝ) * w j ≤ 1) :
    ∑ j, w j ≤ 4*((n:ℝ)+1) := by
  let g := fun j : Fin N => Nat.dist i.val j.val
  have h (r : ℕ) (hr : 0 < r) (j : Fin N) (hj : r ≤ g j) : w j ≤ 1/(r:ℝ)^1 := by
    rw [pow_one]
    have ht : (r:ℝ) ≤ (g j:ℝ) := by exact_mod_cast hj
    have hp : 0 < (r:ℝ) := by exact_mod_cast hr
    exact ((le_div_iff₀ (hp.trans_le ht)).mpr ((mul_comm _ _).trans_le (hw j))).trans
      (one_div_le_one_div_of_le hp ht)
  rw [show (4:ℝ) = 4^1 by rw [pow_one]]
  refine dyad_sum (g := g) 1 ?_ ?_ h Finset.univ n ?_
  · intro S r _ hs
    have hl : S.image Fin.val ⊆ axisRange i.val r := by
      intro a ha
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
      apply mem_axisRange
      rw [Nat.dist_comm]
      exact hs _ hj
    rw [pow_one,← Finset.card_image_of_injective S Fin.val_injective]
    exact (Finset.card_le_card hl).trans (card_axisRange _ _)
  · intro j
    by_cases he : i = j
    · exact he ▸ h0
    simpa using h 1 one_pos j (Nat.dist_pos_of_ne (mt Fin.ext he))
  · intro j _
    have h1 := i.isLt
    have h2 := j.isLt
    unfold g Nat.dist
    omega

lemma normal_sum {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    {φ : ℝ → ℝ → Plane} (hf : Frame φ) (x : ℝ) {h : ℝ} (hh : 0 < h)
    {N n : ℕ} (hn : N ≤ 2^n) (s : ℝ) :
    fourth μ (fun u => ∑ i ∈ Finset.range N, readWave (φ x (s+i)) u *
      normalDiff φ x h (s+i) u) ((std4 * (4*((n:ℝ)+1)) * N)^2) := by
  let t := fun i : Fin N => s+i.val
  let X := fun i => readWave (φ x (t i))
  let Y := fun i => normalDiff φ x h (t i)
  have hxy : HasGaussianLaw (fun u => (fun i => X i u,fun i => Y i u)) μ :=
    joint_normal hw φ x h t
  have hind := HasGaussianLaw.indepFun_of_covariance_eval hxy
    (fun i j => cross_cov_zero hw hf x h (t i) (t j))
  have hz (i : Fin N) : (∫ u, Y i u ∂μ) = 0 := by
    unfold Y normalDiff
    rw [integral_div,integral_sub (hw.1.hasGaussianLaw_eval _).integrable
      (hw.1.hasGaussianLaw_eval _).integrable,hw.2.1,hw.2.1,sub_zero,zero_div]
  have hr (i : Fin N) : ∑ j, |covariance (Y i) (Y j) μ| ≤ 4*((n:ℝ)+1) := by
    refine linear_row (w := fun j => |covariance (Y i) (Y j) μ|) hn i ((normal_cov hw hf x hh _ _).1 rfl) (fun j => ?_)
    have he : |t i - t j| = Nat.dist i.val j.val := by
      unfold t
      rw [add_sub_add_left_eq_sub,nat_abs]
    rw [← he]
    exact (normal_cov hw hf x hh _ _).2
  have hs := independent_fourth (X := X) (Y := Y) (fun _ => read_meas _)
    (fun _ => normal_meas _ _ _ _) (fun _ => read_fourth hw _) hxy.snd hz hind hr
  rw [Fintype.card_fin] at hs
  simp only [← Fin.sum_univ_eq_sum_range]
  exact hs

lemma fourth_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : ℕ → Ω → ℝ} {G : Ω → ℝ} {M : ℝ} (hm : 0 ≤ M)
    (hf : ∀ n, Measurable (F n))
    (ht : ∀ u, Tendsto (fun n => F n u) atTop (𝓝 (G u))) (hb : ∀ n, fourth P (F n) M) :
    fourth P G M := by
  refine fourth_of_en (measurable_of_tendsto_metrizable hf (tendsto_pi_nhds.mpr ht)).aestronglyMeasurable
    hm (fatou_bound (F := fun n u => ENNReal.ofReal ((F n u)^4))
      (fun n => ((hf n).pow_const _).ennreal_ofReal) (fun u => ?_) (fun n => fourth_en (hb n)))
  exact (ENNReal.tendsto_ofReal ((ht u).pow 4)).liminf_eq.ge

lemma fourth_average {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure T} [IsProbabilityMeasure ν]
    {F : Ω → T → ℝ} (hf : Measurable (Function.uncurry F))
    (hi : ∀ u, Integrable (F u) ν) (hi' : ∀ u, Integrable (fun t => F u t ^4) ν)
    {M : ℝ} (hm : 0 ≤ M) (hb : ∀ t, fourth P (fun u => F u t) M) :
    fourth P (fun u => ∫ t, F u t ∂ν) M := by
  have hc : ConvexOn ℝ univ (fun x : ℝ => x^4) :=
    Even.convexOn_pow (by exact ⟨2,rfl⟩ : Even (4:ℕ))
  have h (u : Ω) : ENNReal.ofReal ((∫ t, F u t ∂ν)^4) ≤
      ∫⁻ t, ENNReal.ofReal (F u t ^4) ∂ν := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hi' u) (Eventually.of_forall fun _ => by positivity)]
    exact ENNReal.ofReal_le_ofReal (hc.map_integral_le (by fun_prop) isClosed_univ
      (Eventually.of_forall fun _ => mem_univ _) (hi u) (hi' u))
  refine fourth_of_en hf.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
    hm ((lintegral_mono h).trans ?_)
  have hm' : Measurable (Function.uncurry fun u t => ENNReal.ofReal (F u t ^4)) :=
    (hf.pow_const _).ennreal_ofReal
  rw [lintegral_lintegral_swap hm'.aemeasurable]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal M)
    (fun t => fourth_en (hb t))).trans ?_
  rw [lintegral_const,measure_univ,mul_one]

lemma unit_integral_shift {f : ℝ → ℝ} (hf : Continuous f) (a : ℝ) (N : ℕ) :
    (∫ t in a..a+N, f t) =
      ∫ s in Icc (0:ℝ) 1, ∑ i ∈ Finset.range N, f (a+s+i) := by
  have h : ∀ i : ℕ, IntervalIntegrable f volume (a+i) (a+↑(i+1 : ℕ)) :=
    fun _ => hf.intervalIntegrable _ _
  have he := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun i : ℕ => a+i) (n := N) (fun i _ => h i)
  rw [Nat.cast_zero,add_zero] at he
  rw [← he,integral_finsetSum (Finset.range N) (f := fun i (s : ℝ) => f (a+s+i))
    (μ := volume.restrict (Icc 0 1)) (fun i _ =>
    (show Continuous (fun s => f (a+s+i)) by fun_prop).integrableOn_Icc)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [show ∀ s : ℝ, a+s+i = a+i+s from fun _ => by ring]
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_add_left,add_zero,Nat.cast_succ, add_assoc]

lemma unit_fourth {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Ω → ℝ → ℝ} (hf : Measurable (Function.uncurry F))
    (hc : ∀ u, Continuous (F u)) {a : ℝ} {N : ℕ} {M : ℝ} (hm : 0 ≤ M)
    (hb : ∀ s : ℝ, fourth P (fun u => ∑ i ∈ Finset.range N, F u (s+i)) M) :
    fourth P (fun u => ∫ t in a..a+N, F u t) M := by
  let ν := volume.restrict (Icc (0:ℝ) 1)
  have : IsProbabilityMeasure ν := ⟨by simp [ν,Real.volume_Icc]⟩
  let G := fun u s => ∑ i ∈ Finset.range N, F u (a+s+i)
  have hg : Measurable (Function.uncurry G) :=
    Finset.measurable_fun_sum _ fun _ _ =>
      hf.comp (measurable_fst.prodMk ((measurable_const.add measurable_snd).add_const _))
  have hgc (u : Ω) : Continuous (G u) :=
    continuous_finsetSum _ fun _ _ => (hc u).comp (by fun_prop)
  simp_rw [fun u => unit_integral_shift (hc u) a N]
  exact fourth_average (ν := ν) hg (fun u => (hgc u).integrableOn_Icc)
    (fun u => ((hgc u).pow 4).integrableOn_Icc) hm (fun s => hb (a+s))

lemma central_quotient {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    Tendsto (fun n => (f (x+stepSize n) - f (x-stepSize n))/(2*stepSize n))
      atTop (𝓝 (deriv f x)) := by
  have hp := hf.hasDerivAt.tendsto_slope_zero_right.comp
    (tendsto_nhdsWithin_iff.mpr ⟨step_zero,Eventually.of_forall step_pos⟩)
  have hn : Tendsto (fun n => -stepSize n) atTop (𝓝[<] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using step_zero.neg,
      Eventually.of_forall fun n => neg_lt_zero.mpr (step_pos n)⟩
  have hm := hf.hasDerivAt.tendsto_slope_zero_left.comp hn
  have hl := (hp.add hm).div_const 2
  rw [show (deriv f x + deriv f x)/2 = deriv f x by ring] at hl
  refine hl.congr fun n => ?_
  simp only [Function.comp_apply,smul_eq_mul,sub_eq_add_neg]
  ring

def normal (φ : ℝ → ℝ → Plane) (x t : ℝ) (u : Wave) :=
  deriv (fun r => readWave (φ r t) u) x

def edgeValue (φ : ℝ → ℝ → Plane) (x : ℝ) (u : Wave) (t : ℝ) :=
  readWave (φ x t) u * normal φ x t u

def side (φ : ℝ → ℝ → Plane) (x a b : ℝ) (u : Wave) :=
  ∫ t in a..b, edgeValue φ x u t

section
variable {φ : ℝ → ℝ → Plane}

lemma frame_field (hc : ContDiff ℝ 1 (Function.uncurry φ)) (u : Wave) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ => readWave (φ p.1 p.2) u) := by
  simpa only [Nat.cast_one,Function.comp_def,Function.uncurry,readWave] using ((u.property 1).comp
    (show ContDiff ℝ (↑(1:ℕ)) (Function.uncurry φ) by simpa))

lemma normal_tendsto (hc : ContDiff ℝ 1 (Function.uncurry φ)) (x t : ℝ) (u : Wave) :
    Tendsto (fun n => normalDiff φ x (stepSize n) t u) atTop (𝓝 (normal φ x t u)) := by
  have hd : Differentiable ℝ (fun r => readWave (φ r t) u) :=
    (frame_field hc u).differentiable one_ne_zero |>.comp (differentiable_id.prodMk (differentiable_const t))
  exact central_quotient (hd x)

lemma normal_eq (hc : ContDiff ℝ 1 (Function.uncurry φ)) (x t : ℝ) (u : Wave) :
    normal φ x t u = fderiv ℝ (fun p : ℝ × ℝ => readWave (φ p.1 p.2) u) (x,t) (1,0) := by
  have hd := (frame_field hc u).differentiable one_ne_zero
  exact ((hd (x,t)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id' x).prodMk (hasDerivAt_const x t))).deriv

lemma edge_cont (hc : ContDiff ℝ 1 (Function.uncurry φ)) (x : ℝ) (u : Wave) :
    Continuous (edgeValue φ x u) := by
  have h := frame_field hc u
  have h1 : Continuous (fun t : ℝ => (x,t)) := continuous_const.prodMk continuous_id
  unfold edgeValue
  simp_rw [normal_eq hc]
  exact (h.continuous.comp h1).mul (((h.continuous_fderiv one_ne_zero).comp h1).clm_apply
    continuous_const)

lemma edge_meas (hc : ContDiff ℝ 1 (Function.uncurry φ)) (x : ℝ) :
    Measurable (Function.uncurry (edgeValue φ x)) := by
  have hm (a : ℝ) : Measurable (fun p : Wave × ℝ => readWave (φ a p.2) p.1) :=
    meas_ray (γ := φ a) (hc.continuous.comp (continuous_const.prodMk continuous_id))
  have hd (n : ℕ) : Measurable (fun p : Wave × ℝ => normalDiff φ x (stepSize n) p.2 p.1) :=
    ((hm _).sub (hm _)).div_const _
  have hv := measurable_of_tendsto_metrizable hd
    (tendsto_pi_nhds.mpr fun p => normal_tendsto hc x p.2 p.1)
  exact (hm x).mul hv

lemma side_meas (hc : ContDiff ℝ 1 (Function.uncurry φ)) (x a b : ℝ) :
    Measurable (side φ x a b) := by
  have hm (I : Set ℝ) : Measurable (fun u => ∫ t in I, edgeValue φ x u t) :=
    (edge_meas hc x).stronglyMeasurable.integral_prod_right.measurable
  exact (hm _).sub (hm _)

/-- Center the transverse differences on the line. Reflection makes their
covariance with all sampled values on the line zero. Gaussian independence
and a row sum bound control the fourth moment before taking a derivative
limit. -/
lemma side_fourth {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    (hf : Frame φ) (hc : ContDiff ℝ 1 (Function.uncurry φ))
    (x a : ℝ) {N n : ℕ} (hn : N ≤ 2^n) :
    fourth μ (side φ x a (a+N)) ((std4 * (4*((n:ℝ)+1)) * N)^2) := by
  refine unit_fourth (edge_meas hc x) (edge_cont hc x) (sq_nonneg _) ?_
  intro s
  refine fourth_limit (sq_nonneg _)
    (fun j => ?_) (fun u => ?_) (fun j => normal_sum hw hf x (step_pos j) hn s)
  · exact Finset.measurable_fun_sum _ fun _ _ => (read_meas _).mul (normal_meas _ _ _ _)
  · exact tendsto_finsetSum _ fun _ _ => (normal_tendsto hc _ _ u).const_mul _

end

/-! Discrete telescoping of the normal flux. -/

def yx (y x : ℝ) := xy x y

lemma xy_frame : Frame xy := by
  intro a b s t
  exact xy_dist_sq _ _ _ _

lemma yx_frame : Frame yx := by
  intro a b s t
  unfold yx
  rw [xy_dist_sq,add_comm]

lemma xy_cd : ContDiff ℝ 1 (Function.uncurry xy) := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i
  · exact contDiff_fst
  · exact contDiff_snd

lemma yx_cd : ContDiff ℝ 1 (Function.uncurry yx) := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i
  · exact contDiff_snd
  · exact contDiff_fst

def outflow (φ : ℝ → ℝ → Plane) (a b c d : ℝ) (u : Wave) :=
  side φ c b d u - side φ a b d u

def flow (p : Site) (u : Wave) :=
  outflow xy p.1 p.2 (p.1+1) (p.2+1) u + outflow yx p.2 p.1 (p.2+1) (p.1+1) u

lemma flow_meas (p : Site) : Measurable (flow p) :=
  ((side_meas xy_cd _ _ _).sub (side_meas xy_cd _ _ _)).add
    ((side_meas yx_cd _ _ _).sub (side_meas yx_cd _ _ _))

lemma telescope (f : ℕ → ℝ) (a b : ℕ) (h : a ≤ b) :
    (∑ i ∈ Finset.Ico a b, (f (i+1)-f i)) = f b - f a := by
  rw [Finset.sum_Ico_eq_sub _ h,Finset.sum_range_sub,Finset.sum_range_sub]
  ring

lemma sum_outflow {φ : ℝ → ℝ → Plane} (hc : ContDiff ℝ 1 (Function.uncurry φ))
    (a b w h : ℕ) (u : Wave) :
    (∑ i ∈ Finset.Ico a (a+w), ∑ j ∈ Finset.Ico b (b+h),
      outflow φ i j (i+1) (j+1) u) = outflow φ a b (a+w) (b+h) u := by
  have h1 (x : ℝ) : (∑ j ∈ Finset.Ico b (b+h), side φ x j (j+1) u) =
      side φ x b (b+h) u := by
    have he := intervalIntegral.sum_integral_adjacent_intervals_Ico
      (a := fun j => (j:ℝ)) (Nat.le_add_right b h)
      (fun _ _ => (edge_cont hc x u).intervalIntegrable _ _ (μ := volume))
    simpa only [side,Nat.cast_add,Nat.cast_one] using he
  unfold outflow
  simp_rw [Finset.sum_sub_distrib (s := Finset.Ico b (b+h)), h1]
  simpa only [Nat.cast_add,Nat.cast_one] using telescope
    (fun i => side φ i b (b+h) u) a (a+w) (Nat.le_add_right _ _)

lemma sum_flow (a b w h : ℕ) (u : Wave) :
    (∑ p ∈ tile a b w h, flow p u) =
      outflow xy a b (a+w) (b+h) u + outflow yx b a (b+h) (a+w) u := by
  unfold tile flow
  rw [Finset.sum_add_distrib,Finset.sum_product,Finset.sum_product,sum_outflow xy_cd]
  congr 1
  rw [Finset.sum_comm]
  exact sum_outflow yx_cd _ _ _ _ _

lemma outflow_est {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    {φ : ℝ → ℝ → Plane} (hf : Frame φ) (hc : ContDiff ℝ 1 (Function.uncurry φ))
    (a b c : ℝ) {N n : ℕ} (hn : N ≤ 2^n) :
    fourth μ (outflow φ a b c (b+N)) (16*((std4 * (4*((n:ℝ)+1)) * N)^2)) := by
  refine fourth_mono (fourth_sub (side_meas hc _ _ _).aestronglyMeasurable
    (side_meas hc _ _ _).aestronglyMeasurable (side_fourth hw hf hc c b hn)
    (side_fourth hw hf hc a b hn)) (le_of_eq ?_)
  ring

lemma flow_blocks {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ) :
    Blocks μ flow (4096*std4^2) := by
  intro n j k hj hk a b
  have h1 := outflow_est hw xy_frame xy_cd a b ((a:ℝ)+(2^j:ℕ)) (Nat.pow_le_pow_right
    (by decide : 0 < (2:ℕ)) hk)
  have h2 := outflow_est hw yx_frame yx_cd b a ((b:ℝ)+(2^k:ℕ)) (Nat.pow_le_pow_right
    (by decide : 0 < (2:ℕ)) hj)
  simp_rw [sum_flow]
  refine fourth_mono (fourth_add
    ((side_meas xy_cd _ _ _).sub (side_meas xy_cd _ _ _)).aestronglyMeasurable
    ((side_meas yx_cd _ _ _).sub (side_meas yx_cd _ _ _)).aestronglyMeasurable h1 h2) ?_
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  have h (r s : ℕ) : (std4 * (4*((n:ℝ)+1)) * 2^r)^2 ≤
      16*std4^2 * (((n:ℝ)+1)*2^r*2^s)^2 := by
    refine (le_mul_of_one_le_right (sq_nonneg _)
      (one_le_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := s)) (n := 2))).trans_eq ?_
    ring
  linarith only [h j k,h k j]

def residual (μ : Measure Wave) (c : ℝ) (p : Site) (u : Wave) :=
  atom μ p u - c * flow p u

lemma flow_single {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ) (p : Site) :
    fourth μ (flow p) (4096*std4^2) := by
  have h := flow_blocks hw 0 0 0 le_rfl le_rfl p.1 p.2
  simpa [tile] using h

lemma residual_meas (μ : Measure Wave) (c : ℝ) (p : Site) : Measurable (residual μ c p) :=
  ((meas_count _ _ _ _).sub_const _).sub (measurable_const.mul (flow_meas p))

lemma residual_fourth {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ) (c : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ p, fourth μ (residual μ c p) A := by
  obtain ⟨A,hA,hc⟩ := cell_fourth hw
  have hm : fourth μ (fun _ => intensity μ) (intensity μ ^4) :=
    ⟨integrable_const _,by rw [integral_const,probReal_univ,one_smul]⟩
  refine ⟨8*(8*(A+intensity μ ^4)+c^4*(4096*std4^2)),by positivity,fun p => ?_⟩
  have ha := fourth_sub (meas_count _ _ _ _).aestronglyMeasurable
    aestronglyMeasurable_const (hc p) hm
  exact fourth_sub ((meas_count _ _ _ _).sub_const _).aestronglyMeasurable
    (measurable_const.mul (flow_meas p)).aestronglyMeasurable ha (fourth_mul c (flow_single hw p))

def Correlation (μ : Measure Wave) : Prop :=
  ∃ (c C : ℝ) (D : ℕ), 0 ≤ C ∧ 0 < D ∧ SparseEstimate μ (residual μ c) D C

lemma blocks_from_sparse {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    (h : Correlation μ) : ∃ C : ℝ, 0 ≤ C ∧ BlockMoments μ C := by
  obtain ⟨c,C,D,hc,hd,he⟩ := h
  obtain ⟨A,ha,hx⟩ := residual_fourth hw c
  obtain ⟨L,hl,hb⟩ := sparse_blocks (fun p => (residual_meas μ c p).aestronglyMeasurable)
    ha hc hx hd he
  refine ⟨8*(L+c^4*(4096*std4^2)),by positivity,?_⟩
  intro n j k hj hk a b
  let S := tile a b (2^j) (2^k)
  have hs : (fun u => ∑ p ∈ S, atom μ p u) =
      fun u => (∑ p ∈ S, residual μ c p u) + c * ∑ p ∈ S, flow p u := by
    funext u
    simp only [residual,Finset.sum_sub_distrib,Finset.mul_sum,sub_add_cancel]
  rw [hs]
  have hm : Measurable (fun u => ∑ p ∈ S, residual μ c p u) :=
    S.measurable_fun_sum fun p _ => residual_meas _ _ p
  have hm' : Measurable (fun u => c * ∑ p ∈ S, flow p u) :=
    measurable_const.mul (S.measurable_fun_sum fun p _ => flow_meas p)
  refine fourth_mono (fourth_add hm.aestronglyMeasurable hm'.aestronglyMeasurable
    (hb n j k hj hk a b) (fourth_mul c (flow_blocks hw n j k hj hk a b))) (le_of_eq ?_)
  ring

lemma tail_from_sparse
    (h : ∀ (μ : Measure Wave) [IsProbabilityMeasure μ], IsWaveLaw μ → Correlation μ)
    {Ω : Type*} [MeasurableSpace Ω] (P : ℝ → Measure Ω) (B : ℝ → Plane → Ω → ℝ)
    (X : ℝ → Ω → NodalPath)
    (hb : ∀ E > 1, IsProbabilityMeasure (P E) ∧ FieldData (P E) E (B E))
    (hx : ∀ E > 1, ∀ᵐ ω ∂P E, ∀ t, X E ω t = normalizedNodalLength (P E) E (B E) t ω) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set NodalPath, IsCompact K ∧
      ∀ᶠ E in atTop, P E {ω | X E ω ∉ K} ≤ ε := by
  obtain ⟨Y,hy,ht⟩ := family_of_blocks
    (fun μ _ hw => ⟨local_mean_wave hw,blocks_from_sparse hw (h μ hw)⟩) P B hb
  intro ε he
  obtain ⟨K,hK,hp⟩ := ht ε he
  refine ⟨K,hK,?_⟩
  filter_upwards [hp,eventually_gt_atTop (1:ℝ)] with E hE h1
  refine le_trans (measure_mono_ae ?_) hE
  filter_upwards [hx E h1,(hy E h1).2] with ω hω hω'
  have hxy : X E ω = Y E ω := ContinuousMap.ext fun t => (hω t).trans (hω' t).symm
  exact fun (hn : X E ω ∉ K) => show Y E ω ∉ K from hxy ▸ hn

/-! Closure of finite Gaussian laws under pointwise limits with convergent
covariances. The limiting second moments are identified from the laws. -/

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma continuous_test (f : BoundedContinuousFunction ℝ ℝ) {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (hm : ∀ n, Measurable (X n))
    (ht : ∀ u, Tendsto (fun n => X n u) atTop (𝓝 (Y u))) :
    Tendsto (fun n => ∫ t, f t ∂P.map (X n)) atTop (𝓝 (∫ t, f t ∂P.map Y)) := by
  have hy := measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.mpr ht)
  have hf := f.continuous.measurable
  have e (x : Ω → ℝ) (h : Measurable x) :
      (∫ t, f t ∂P.map x) = ∫ u, f (x u) ∂P :=
    integral_map h.aemeasurable hf.aestronglyMeasurable
  rw [e _ hy,show (fun n => ∫ t, f t ∂P.map (X n)) = fun n => ∫ u, f (X n u) ∂P
    from funext fun n => e _ (hm n)]
  exact tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    (fun n => (hf.comp (hm n)).aestronglyMeasurable) (integrable_const _)
    (fun _ => Eventually.of_forall fun _ => f.norm_coe_le_norm _)
    (Eventually.of_forall fun u => (f.continuous.tendsto _).comp (ht u))

lemma scaled_standard {v : ℝ} (h : 0 ≤ v) :
    (gaussianReal 0 1).map (Real.sqrt v * ·) = gaussianReal 0 v.toNNReal := by
  rw [gaussianReal_map_const_mul,mul_zero,mul_one]
  congr 1
  ext
  change Real.sqrt v ^2 = (v.toNNReal:ℝ)
  rw [Real.sq_sqrt h,Real.coe_toNNReal _ h]

lemma scalar_gaussian_limit {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (hg : ∀ n, HasGaussianLaw (X n) P) (hm : ∀ n, Measurable (X n))
    (hz : ∀ n, (∫ u, X n u ∂P) = 0) (ht : ∀ u, Tendsto (fun n => X n u) atTop (𝓝 (Y u)))
    {v : ℝ} (hv : Tendsto (fun n => variance (X n) P) atTop (𝓝 v)) :
    P.map Y = gaussianReal 0 v.toNNReal := by
  have hy := measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.mpr ht)
  have : IsProbabilityMeasure (P.map Y) := Measure.isProbabilityMeasure_map hy.aemeasurable
  have hp : 0 ≤ v := ge_of_tendsto hv (Eventually.of_forall fun _ => variance_nonneg _ _)
  rw [← scaled_standard hp]
  have : IsProbabilityMeasure ((gaussianReal 0 1).map (Real.sqrt v * ·)) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have h := continuous_test f (P := P) hm ht
  have h' := continuous_test f (P := gaussianReal 0 1)
    (X := fun n t => Real.sqrt (variance (X n) P)*t) (Y := fun t => Real.sqrt v*t)
    (fun _ => by fun_prop) (fun t => hv.sqrt.mul_const t)
  simp_rw [fun n => (hg n).map_eq_gaussianReal, hz] at h
  simp_rw [fun n => scaled_standard (variance_nonneg (X n) P)] at h'
  exact tendsto_nhds_unique h h'

omit [IsProbabilityMeasure P] in
lemma scalar_moments {Y : Ω → ℝ} (_hm : Measurable Y) {v : ℝ} (hv : 0 ≤ v)
    (he : P.map Y = gaussianReal 0 v.toNNReal) :
    (∫ u, Y u ∂P) = 0 ∧ variance Y P = v := by
  have hg : HasGaussianLaw Y P := ⟨by rw [he]; infer_instance⟩
  have h := gaussianReal_ext_iff.mp (hg.map_eq_gaussianReal.symm.trans he)
  refine ⟨h.1,?_⟩
  simpa only [Real.coe_toNNReal _ (variance_nonneg _ _),Real.coe_toNNReal _ hv] using
    congrArg NNReal.toReal h.2

lemma finite_gaussian_limit {ι : Type} [Fintype ι] {X : ℕ → ι → Ω → ℝ} {Y : ι → Ω → ℝ}
    (hg : ∀ n, HasGaussianLaw (fun u i => X n i u) P)
    (hm : ∀ n i, Measurable (X n i)) (hz : ∀ n i, (∫ u, X n i u ∂P) = 0)
    (ht : ∀ i u, Tendsto (fun n => X n i u) atTop (𝓝 (Y i u)))
    {M : ι → ι → ℝ}
    (hv : ∀ i j, Tendsto (fun n => covariance (X n i) (X n j) P) atTop (𝓝 (M i j))) :
    HasGaussianLaw (fun u i => Y i u) P ∧ (∀ i, (∫ u, Y i u ∂P) = 0) ∧
      ∀ i j, covariance (Y i) (Y j) P = M i j := by
  classical
  have hy (i : ι) := measurable_of_tendsto_metrizable (fun n => hm n i)
    (tendsto_pi_nhds.mpr (ht i))
  have h1 : HasGaussianLaw (fun u i => Y i u) P := by
    constructor
    apply isGaussian_of_map_eq_gaussianReal
    intro L
    let c := fun i => L (Pi.single i 1)
    have hL (x : ι → ℝ) : L x = ∑ i, c i * x i := by
      conv_lhs => rw [dual_expansion L]
      simp [c]
    rw [Measure.map_map L.continuous.measurable (measurable_pi_lambda _ hy)]
    let F := fun n u => ∑ i, c i * X n i u
    refine ⟨0,(∑ i, ∑ j, c j * (c i * M i j)).toNNReal,
      scalar_gaussian_limit (X := F) (fun n => gaussian_linear (hg n) c)
        (fun n => Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (hm n i))
        ?_ ?_ ?_⟩
    · intro n
      unfold F
      rw [integral_finsetSum _ fun i _ => ((hg n).eval i).integrable.const_mul _]
      simp [integral_const_mul,hz]
    · intro u
      rw [Function.comp_apply,hL]
      exact tendsto_finsetSum _ fun i _ => (ht i u).const_mul _
    · have e (n : ℕ) : variance (F n) P = ∑ i, ∑ j, c j*(c i*covariance (X n i) (X n j) P) := by
        unfold F
        rw [variance_fun_sum (X := fun i u => c i * X n i u)
          (fun i => ((hg n).eval i).memLp_two.const_mul _)]
        simp only [covariance_const_mul_left,covariance_const_mul_right]
      simp_rw [e]
      exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
        ((hv i j).const_mul _).const_mul _
  have h2 (i : ι) : Tendsto (fun n => variance (X n i) P) atTop (𝓝 (M i i)) := by
    simp_rw [← fun n => covariance_self (μ := P) (hm n i).aemeasurable]
    exact hv i i
  have h3 (i : ι) := scalar_moments (hy i)
    (ge_of_tendsto (h2 i) (Eventually.of_forall fun _ => variance_nonneg _ _))
    (scalar_gaussian_limit (fun n => (hg n).eval i) (fun n => hm n i)
      (fun n => hz n i) (ht i) (h2 i))
  refine ⟨h1,fun i => (h3 i).1,fun i j => ?_⟩
  let F := fun n u => X n i u + X n j u
  have h4 : Tendsto (fun n => variance (F n) P) atTop (𝓝 (M i i + M j j + 2*M i j)) := by
    have he (n : ℕ) := variance_fun_add ((hg n).eval i).memLp_two ((hg n).eval j).memLp_two
    unfold F
    simp_rw [he]
    rw [add_right_comm (M i i)]
    exact ((h2 i).add ((hv i j).const_mul _)).add (h2 j)
  have h5 (n : ℕ) : (∫ u, F n u ∂P) = 0 := by
    unfold F
    rw [integral_add ((hg n).eval i).integrable ((hg n).eval j).integrable,hz,hz,add_zero]
  have h6 := scalar_gaussian_limit (X := F) (Y := fun u => Y i u + Y j u)
    (fun n => ((hg n).prodMk i j).fun_add) (fun n => (hm n i).add (hm n j))
    h5 (fun u => (ht i u).add (ht j u)) h4
  have h7 := (scalar_moments (show Measurable (fun u => Y i u + Y j u) from (hy i).add (hy j))
    (ge_of_tendsto h4 (Eventually.of_forall fun _ => variance_nonneg _ _)) h6).2
  rw [variance_fun_add (h1.eval i).memLp_two (h1.eval j).memLp_two,(h3 i).2,(h3 j).2] at h7
  linarith
end

/-! Circle averages and plane waves. -/

def uniformAngle : Measure ℝ :=
  (ENNReal.ofReal (2*Real.pi))⁻¹ • volume.restrict (Ioc (0:ℝ) (2*Real.pi))

local instance angle_prob : IsProbabilityMeasure uniformAngle := by
  have hp : 0 < 2*Real.pi := by positivity
  constructor
  rw [uniformAngle,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,Real.volume_Ioc,
    sub_zero,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top]

lemma angle_int {f : ℝ → ℝ} (h : Continuous f) : Integrable f uniformAngle :=
  (h.integrableOn_Icc.mono_set Ioc_subset_Icc_self).smul_measure
    (ENNReal.inv_ne_top.mpr (by positivity))

lemma angle_eq (f : ℝ → ℝ) :
    (∫ t, f t ∂uniformAngle) = (∫ t in (0:ℝ)..2*Real.pi, f t)/(2*Real.pi) := by
  have hp : 0 < 2*Real.pi := by positivity
  rw [uniformAngle,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal hp.le,
    smul_eq_mul,intervalIntegral.integral_of_le hp.le,inv_mul_eq_div]

lemma circle_shift {f : ℝ → ℝ} (h : Function.Periodic f (2*Real.pi)) (s : ℝ) :
    (∫ t, f (t-s) ∂uniformAngle) = ∫ t, f t ∂uniformAngle := by
  rw [angle_eq,angle_eq,intervalIntegral.integral_comp_sub_right,
    show 2*Real.pi-s = (0-s)+2*Real.pi by ring,h.intervalIntegral_add_eq _ 0,zero_add]

def dotAngle (x : Plane) (t : ℝ) := x 0 * Real.cos t + x 1 * Real.sin t

lemma dot_cont (x : Plane) : Continuous (dotAngle x) := by unfold dotAngle; fun_prop

lemma dot_sub (x y : Plane) (t : ℝ) :
    dotAngle (x-y) t = dotAngle x t - dotAngle y t := by
  simp only [dotAngle,PiLp.sub_apply]
  ring

lemma dot_add_smul (x v : Plane) (r t : ℝ) :
    dotAngle (x+r • v) t = dotAngle x t + r * dotAngle v t := by
  simp only [dotAngle,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

lemma polar_dot (x : Plane) :
    ∃ a : ℝ, ∀ t, dotAngle x t = ‖x‖ * Real.cos (t-a) := by
  let z := Complex.mk (x 0) (x 1)
  have hn : ‖z‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← Complex.normSq_eq_norm_sq,← dist_zero_right x,dist_sq]
    change x 0*x 0 + x 1*x 1 = (x 0-0)^2+(x 1-0)^2
    ring
  have h0 : ‖z‖ * Real.cos (Complex.arg z) = x 0 := Complex.norm_mul_cos_arg z
  have h1 : ‖z‖ * Real.sin (Complex.arg z) = x 1 := Complex.norm_mul_sin_arg z
  refine ⟨Complex.arg z,fun t => ?_⟩
  rw [Real.cos_sub,← hn,dotAngle,← h0,← h1]
  ring

lemma dot_bound (x : Plane) (t : ℝ) : |dotAngle x t| ≤ ‖x‖ := by
  obtain ⟨a,h⟩ := polar_dot x
  rw [h,abs_mul,abs_norm]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)

lemma circle_cos2 : (∫ t, Real.cos t ^2 ∂uniformAngle) = 1/2 := by
  rw [angle_eq,integral_cos_sq]
  simp only [Real.sin_two_pi,Real.sin_zero,mul_zero,sub_zero,zero_add]
  field_simp

lemma dot_sq (x : Plane) : (∫ t, dotAngle x t ^2 ∂uniformAngle) = ‖x‖^2/2 := by
  obtain ⟨a,h⟩ := polar_dot x
  have hp : Function.Periodic (fun t => Real.cos t ^2) (2*Real.pi) :=
    fun t => by simp only [Real.cos_add_two_pi]
  simp_rw [h,mul_pow]
  rw [integral_const_mul,circle_shift hp,circle_cos2]
  ring

def avgCos := ∫ t, |Real.cos t| ∂uniformAngle

lemma avgCos_pos : 0 < avgCos := by
  have h : (∫ t, Real.cos t ^2 ∂uniformAngle) ≤ avgCos := by
    refine integral_mono (angle_int (Real.continuous_cos.pow 2))
      (angle_int Real.continuous_cos.abs) (fun t => ?_)
    rw [← sq_abs,sq]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  rw [circle_cos2] at h
  linarith

lemma dot_abs (x : Plane) : (∫ t, |dotAngle x t| ∂uniformAngle) = ‖x‖*avgCos := by
  obtain ⟨a,h⟩ := polar_dot x
  have hp : Function.Periodic (fun t => |Real.cos t|) (2*Real.pi) :=
    fun t => by simp only [Real.cos_add_two_pi]
  simp_rw [h,abs_mul,abs_norm]
  rw [integral_const_mul,circle_shift hp]
  rfl

lemma bessel_circle (x y : Plane) :
    besselZero (dist x y) = ∫ t, Real.cos (dotAngle x t - dotAngle y t) ∂uniformAngle := by
  obtain ⟨a,h⟩ := polar_dot (x-y)
  have hp : Function.Periodic (fun t => Real.cos (‖x-y‖ * Real.cos t)) (2*Real.pi) :=
    fun t => by simp only [Real.cos_add_two_pi]
  simp_rw [← dot_sub,h]
  rw [circle_shift hp,angle_eq,dist_eq_norm,besselZero]

/-! Linear probes are finite linear combinations of evaluations. -/

abbrev Functional := (Plane → ℝ) → ℝ

def Probe (F : Functional) : Prop :=
  ∃ s : Finset Plane, ∀ t : Finset Plane, s ⊆ t →
    ∃ L : (t → ℝ) →L[ℝ] ℝ, ∀ f : Plane → ℝ, F f = L (t.restrict f)

def sample (F : Functional) (u : Wave) := F u.val

def feature (F : Functional) (g : ℝ → ℝ) (t : ℝ) := F (fun x => g (dotAngle x t))

lemma probe_eval (x : Plane) : Probe (fun f => f x) := by
  classical
  exact ⟨{x},fun t ht => ⟨ContinuousLinearMap.proj (⟨x,ht (by simp)⟩ : t),fun _ => rfl⟩⟩

lemma probe_sub {F G : Functional} (hf : Probe F) (hg : Probe G) :
    Probe (fun f => F f - G f) := by
  classical
  obtain ⟨s,hs⟩ := hf
  obtain ⟨t,ht⟩ := hg
  refine ⟨s ∪ t,fun u hu => ?_⟩
  obtain ⟨L,hL⟩ := hs u ((Finset.subset_union_left).trans hu)
  obtain ⟨K,hK⟩ := ht u ((Finset.subset_union_right).trans hu)
  exact ⟨L-K,fun f => congrArg₂ (· - ·) (hL f) (hK f)⟩

lemma probe_mul {F : Functional} (hf : Probe F) (a : ℝ) : Probe (fun f => a * F f) := by
  obtain ⟨s,hs⟩ := hf
  refine ⟨s,fun u hu => ?_⟩
  obtain ⟨L,hL⟩ := hs u hu
  exact ⟨a • L,fun f => congrArg (a * ·) (hL f)⟩

lemma probe_add {F G : Functional} (hf : Probe F) (hg : Probe G) :
    Probe (fun f => F f + G f) := by
  simpa only [neg_one_mul,sub_neg_eq_add] using probe_sub hf (probe_mul hg (-1))

lemma probe_expand {F : Functional} (hf : Probe F) :
    ∃ (s : Finset Plane) (c : s → ℝ), ∀ f, F f = ∑ i : s, c i * f i := by
  classical
  obtain ⟨s,hs⟩ := hf
  obtain ⟨L,hL⟩ := hs s (Finset.Subset.refl _)
  refine ⟨s,fun i => L (Pi.single i 1),fun f => ?_⟩
  rw [hL]
  conv_lhs => rw [dual_expansion L]
  simp [Finset.restrict_def]

lemma feature_cont {F : Functional} (hf : Probe F) {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (feature F g) := by
  obtain ⟨s,c,hc⟩ := probe_expand hf
  unfold feature
  simp_rw [hc]
  exact continuous_finsetSum _ fun _ _ => continuous_const.mul (hg.comp (dot_cont _))

lemma probe_meas {F : Functional} (hf : Probe F) : Measurable (sample F) := by
  obtain ⟨s,c,hc⟩ := probe_expand hf
  unfold sample
  simp_rw [hc]
  exact Finset.measurable_fun_sum _ fun _ _ => measurable_const.mul (read_meas _)

section
variable {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
include hw

omit [IsProbabilityMeasure μ] in
lemma probe_joint {ι : Type} [Fintype ι] {F : ι → Functional} (hf : ∀ i, Probe (F i)) :
    HasGaussianLaw (fun u i => sample (F i) u) μ := by
  classical
  choose S hS using hf
  let T := Finset.univ.biUnion S
  choose L hL using fun i => hS i T (Finset.subset_biUnion_of_mem S (Finset.mem_univ i))
  have he : (fun u i => sample (F i) u) =
      fun u => (ContinuousLinearMap.pi L) (T.restrict (fun x => readWave x u)) := by
    funext u i
    exact hL i u.val
  rw [he]
  exact (hw.1.hasGaussianLaw T).map_fun _

omit [IsProbabilityMeasure μ] in
lemma probe_zero {F : Functional} (hf : Probe F) : (∫ u, sample F u ∂μ) = 0 := by
  obtain ⟨s,c,hc⟩ := probe_expand hf
  have e (u : Wave) : sample F u = ∑ i : s, c i * readWave i u := hc u.val
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => (hw.1.hasGaussianLaw_eval i.val).integrable.const_mul (c i)]
  simp [integral_const_mul,hw.2.1]

lemma probe_cov {F G : Functional} (hf : Probe F) (hg : Probe G) :
    covariance (sample F) (sample G) μ =
      ∫ t, feature F Real.cos t * feature G Real.cos t +
        feature F Real.sin t * feature G Real.sin t ∂uniformAngle := by
  obtain ⟨s,c,hc⟩ := probe_expand hf
  obtain ⟨t,d,hd⟩ := probe_expand hg
  have ef : sample F = fun u => ∑ i : s, c i * readWave i u := funext fun u => hc u.val
  have eg : sample G = fun u => ∑ j : t, d j * readWave j u := funext fun u => hd u.val
  let A := fun (i : s) (j : t) r => (c i * (d j * Real.cos (dotAngle i r - dotAngle j r)))
  have hi (i : s) (j : t) : Integrable (A i j) uniformAngle :=
    angle_int (continuous_const.mul (continuous_const.mul
      (Real.continuous_cos.comp ((dot_cont _).sub (dot_cont _)))))
  have he (r : ℝ) : feature F Real.cos r * feature G Real.cos r +
      feature F Real.sin r * feature G Real.sin r = ∑ i, ∑ j, A i j r := by
    unfold feature
    rw [hc,hd,hc,hd,Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold A
    rw [Real.cos_sub]
    ring
  have hi' (i : s) := integrable_finsetSum Finset.univ (fun j _ => hi i j)
  simp_rw [he]
  rw [ef,eg,integral_finsetSum _ (fun i _ => hi' i)]
  have h1 (i : s) : MemLp (fun u => c i * readWave i u) 2 μ := (read_lp hw _).const_mul _
  have h2 (j : t) : MemLp (fun u => d j * readWave j u) 2 μ := (read_lp hw _).const_mul _
  rw [covariance_fun_sum_fun_sum h1 h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold A
  rw [covariance_const_mul_left,covariance_const_mul_right,hw.2.2,bessel_circle,
    integral_const_mul,integral_const_mul]

end

def Rep (X : Wave → ℝ) (p q : ℝ → ℝ) : Prop :=
  ∃ (F : ℕ → Functional) (B : ℝ), (∀ n, Probe (F n)) ∧
    (∀ u, Tendsto (fun n => sample (F n) u) atTop (𝓝 (X u))) ∧
    (∀ t, Tendsto (fun n => feature (F n) Real.cos t) atTop (𝓝 (p t))) ∧
    (∀ t, Tendsto (fun n => feature (F n) Real.sin t) atTop (𝓝 (q t))) ∧
    ∀ n t, |feature (F n) Real.cos t| ≤ B ∧ |feature (F n) Real.sin t| ≤ B

lemma rep_sum {X Y : Wave → ℝ} {p q r s : ℝ → ℝ}
    (hx : Rep X p q) (hy : Rep Y r s) :
    Rep (fun u => X u + Y u) (fun t => p t+r t) (fun t => q t+s t) := by
  obtain ⟨F,A,hf,h1,h2,h3,h4⟩ := hx
  obtain ⟨G,B,hg,g1,g2,g3,g4⟩ := hy
  exact ⟨fun n f => F n f + G n f,A+B,fun n => probe_add (hf n) (hg n),
    fun u => (h1 u).add (g1 u),fun t => (h2 t).add (g2 t),fun t => (h3 t).add (g3 t),
    fun n t => ⟨(abs_add_le _ _).trans (add_le_add (h4 n t).1 (g4 n t).1),
      (abs_add_le _ _).trans (add_le_add (h4 n t).2 (g4 n t).2)⟩⟩

lemma rep_scale {X : Wave → ℝ} {p q : ℝ → ℝ} (h : Rep X p q) (a : ℝ) :
    Rep (fun u => a * X u) (fun t => a * p t) (fun t => a * q t) := by
  obtain ⟨F,B,hf,h1,h2,h3,h4⟩ := h
  refine ⟨fun n f => a * F n f,|a| * B,fun n => probe_mul (hf n) a,
    fun u => (h1 u).const_mul a,fun t => (h2 t).const_mul a,fun t => (h3 t).const_mul a,?_⟩
  intro n t
  exact ⟨(abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (h4 n t).1 (abs_nonneg _)),
    (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (h4 n t).2 (abs_nonneg _))⟩

lemma rep_eval (x : Plane) : Rep (readWave x) (fun t => Real.cos (dotAngle x t))
    (fun t => Real.sin (dotAngle x t)) :=
  ⟨fun _ f => f x,1,fun _ => probe_eval x,fun _ => tendsto_const_nhds,fun _ => tendsto_const_nhds,
    fun _ => tendsto_const_nhds, fun _ _ => ⟨Real.abs_cos_le_one _,Real.abs_sin_le_one _⟩⟩

lemma spectral_family {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    {ι : Type} [Fintype ι] {X : ι → Wave → ℝ} {p q : ι → ℝ → ℝ}
    (h : ∀ i, Rep (X i) (p i) (q i)) :
    HasGaussianLaw (fun u i => X i u) μ ∧ (∀ i, (∫ u, X i u ∂μ) = 0) ∧
      ∀ i j, covariance (X i) (X j) μ =
        ∫ t, p i t * p j t + q i t * q j t ∂uniformAngle := by
  choose F B hf hx hc hs hb using h
  refine finite_gaussian_limit (X := fun n i => sample (F i n))
    (fun n => probe_joint hw (fun i => hf i n)) (fun n i => probe_meas (hf i n))
    (fun n i => probe_zero hw (hf i n)) hx ?_
  intro i j
  simp_rw [fun n => probe_cov hw (hf i n) (hf j n)]
  have hm (i n) := (feature_cont (hf i n) Real.continuous_cos)
  have hn (i n) := (feature_cont (hf i n) Real.continuous_sin)
  refine tendsto_integral_of_dominated_convergence (fun _ => B i * B j + B i * B j)
    (fun n => (((hm i n).mul (hm j n)).add ((hn i n).mul (hn j n))).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun t => ?_)
    (Eventually.of_forall fun t => ((hc i t).mul (hc j t)).add ((hs i t).mul (hs j t)))
  have h1 := hb i n t
  have h2 := hb j n t
  have hi := (abs_nonneg _).trans h1.1
  rw [Real.norm_eq_abs]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul h1.1 h2.1 (abs_nonneg _) hi
  · rw [abs_mul]
    exact mul_le_mul h1.2 h2.2 (abs_nonneg _) hi

lemma spectral_one {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    {X : Wave → ℝ} {p q : ℝ → ℝ} (h : Rep X p q) :
    HasGaussianLaw X μ ∧ (∫ u, X u ∂μ) = 0 ∧
      variance X μ = ∫ t, p t * p t + q t * q t ∂uniformAngle := by
  have hl := spectral_family hw (X := fun _ : Unit => X) (p := fun _ => p)
    (q := fun _ => q) (fun _ => h)
  have hg := hl.1.eval ()
  exact ⟨hg,hl.2.1 (), (covariance_self hg.aemeasurable).symm.trans (hl.2.2 () ())⟩

def axial (x v : Plane) (f : Plane → ℝ) (s : ℝ) := f (x+s • v)

def jet (k : ℕ) (x v : Plane) (u : Wave) := iteratedDeriv k (axial x v u.val) 0

def mode (x v : Plane) (t : ℝ) (g : ℝ → ℝ) (s : ℝ) := g (dotAngle x t + s*dotAngle v t)

lemma probe_diffN {F : ℝ → Functional} (h : ∀ s, Probe (F s)) (r : ℝ) (k : ℕ) (t : ℝ) :
    Probe (fun f => diffN r k (fun s => F s f) t) := by
  induction k generalizing F with
  | zero => exact h t
  | succ k ih =>
    exact ih (F := fun s f => (F (s+r) f - F s f)/r)
      (fun s => by simpa only [inv_mul_eq_div] using probe_mul (probe_sub (h (s+r)) (h s)) r⁻¹)

lemma axial_smooth (x v : Plane) (u : Wave) : SmoothLine (axial x v u.val) :=
  fun k => (u.property k).comp (show ContDiff ℝ k (fun s : ℝ => x+s • v) by fun_prop)

lemma mode_cos (x v : Plane) (t : ℝ) :
    SmoothLine (mode x v t Real.cos) := by intro k; unfold mode; fun_prop

lemma mode_sin (x v : Plane) (t : ℝ) :
    SmoothLine (mode x v t Real.sin) := by intro k; unfold mode; fun_prop

lemma jet_rep (x v : Plane) (k : ℕ) (B : ℝ)
    (h : ∀ t s, |iteratedDeriv k (mode x v t Real.cos) s| ≤ B ∧
      |iteratedDeriv k (mode x v t Real.sin) s| ≤ B) :
    Rep (jet k x v) (fun t => iteratedDeriv k (mode x v t Real.cos) 0)
      (fun t => iteratedDeriv k (mode x v t Real.sin) 0) := by
  let F := fun n f => diffN (stepSize n) k (axial x v f) 0
  have e (n : ℕ) (g : ℝ → ℝ) (t : ℝ) :
      feature (F n) g t = diffN (stepSize n) k (mode x v t g) 0 := by
    unfold feature F axial mode
    simp only [dot_add_smul]
  refine ⟨F,B,fun n => probe_diffN (F := fun s f => f (x+s • v)) (fun s => probe_eval _)
      _ _ _,fun u => diffN_tendsto (axial_smooth _ _ u) _ _,?_,?_,?_⟩
  · intro t
    simp_rw [e]
    exact diffN_tendsto (mode_cos _ _ _) k 0
  · intro t
    simp_rw [e]
    exact diffN_tendsto (mode_sin _ _ _) k 0
  · intro n t
    obtain ⟨a,_,ha⟩ := diffN_mvt (mode_cos x v t) (step_pos n) 0 k
    obtain ⟨b,_,hb⟩ := diffN_mvt (mode_sin x v t) (step_pos n) 0 k
    rw [e,e,ha,hb]
    exact ⟨(h t a).1,(h t b).2⟩

lemma mode_der (x v : Plane) (t : ℝ) :
    deriv (mode x v t Real.cos) = fun s => -Real.sin (dotAngle x t+s*dotAngle v t)*dotAngle v t := by
  funext s
  unfold mode
  simpa only [one_mul] using
    ((((hasDerivAt_id' s).mul_const (dotAngle v t)).const_add (dotAngle x t)).cos).deriv

lemma mode_der' (x v : Plane) (t : ℝ) :
    deriv (mode x v t Real.sin) = fun s => Real.cos (dotAngle x t+s*dotAngle v t)*dotAngle v t := by
  funext s
  unfold mode
  simpa only [one_mul] using
    ((((hasDerivAt_id' s).mul_const (dotAngle v t)).const_add (dotAngle x t)).sin).deriv

lemma first_rep (x v : Plane) : Rep (jet 1 x v)
    (fun t => -Real.sin (dotAngle x t)*dotAngle v t)
    (fun t => Real.cos (dotAngle x t)*dotAngle v t) := by
  have h (t s : ℝ) : |iteratedDeriv 1 (mode x v t Real.cos) s| ≤ ‖v‖ ∧
      |iteratedDeriv 1 (mode x v t Real.sin) s| ≤ ‖v‖ := by
    simp only [iteratedDeriv_one,mode_der,mode_der',abs_mul,abs_neg]
    exact ⟨(mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans (dot_bound _ _),
      (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans (dot_bound _ _)⟩
  simpa only [iteratedDeriv_one,mode_der,mode_der',zero_mul,add_zero] using jet_rep x v 1 ‖v‖ h

lemma iter2 (f : ℝ → ℝ) : iteratedDeriv 2 f = deriv (deriv f) := by
  change iteratedDeriv (1+1) f = _
  rw [iteratedDeriv_succ,iteratedDeriv_one]

lemma mode_second (x v : Plane) (t s : ℝ) :
    iteratedDeriv 2 (mode x v t Real.cos) s =
      -Real.cos (dotAngle x t+s*dotAngle v t) * dotAngle v t^2 ∧
    iteratedDeriv 2 (mode x v t Real.sin) s =
      -Real.sin (dotAngle x t+s*dotAngle v t) * dotAngle v t^2 := by
  have h := ((hasDerivAt_id' s).mul_const (dotAngle v t)).const_add (dotAngle x t)
  rw [iter2,iter2,mode_der,mode_der']
  have hn : HasDerivAt (fun r => -Real.sin (dotAngle x t+r*dotAngle v t))
      (-(Real.cos (dotAngle x t+s*dotAngle v t)*(1*dotAngle v t))) s := h.sin.neg
  rw [(hn.mul_const (dotAngle v t)).deriv,(h.cos.mul_const (dotAngle v t)).deriv]
  constructor <;> ring

lemma second_rep (x v : Plane) : Rep (jet 2 x v)
    (fun t => -Real.cos (dotAngle x t)*dotAngle v t^2)
    (fun t => -Real.sin (dotAngle x t)*dotAngle v t^2) := by
  have h (t s : ℝ) : |iteratedDeriv 2 (mode x v t Real.cos) s| ≤ ‖v‖^2 ∧
      |iteratedDeriv 2 (mode x v t Real.sin) s| ≤ ‖v‖^2 := by
    rw [(mode_second _ _ _ _).1,(mode_second _ _ _ _).2]
    simp only [abs_mul,abs_neg,abs_pow]
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (dot_bound v t) 2
    exact ⟨(mul_le_of_le_one_left (sq_nonneg _) (Real.abs_cos_le_one _)).trans h1,
      (mul_le_of_le_one_left (sq_nonneg _) (Real.abs_sin_le_one _)).trans h1⟩
  have h0 (t : ℝ) := mode_second x v t 0
  simpa only [fun t => (h0 t).1,fun t => (h0 t).2,zero_mul,add_zero] using jet_rep x v 2 (‖v‖^2) h

def ex := xy 1 0
def ey := xy 0 1

def part (u : Wave) (v x : Plane) := fderiv ℝ u.val x v

def grad (u : Wave) (x : Plane) := xy (part u ex x) (part u ey x)

lemma part_smooth (u : Wave) (v : Plane) (k : ℕ) : ContDiff ℝ k (part u v) := by
  have h : ContDiff ℝ k (fderiv ℝ u.val) :=
    (u.property (k+1)).fderiv_right (by simp)
  exact h.clm_apply contDiff_const

lemma wave_diff (u : Wave) : Differentiable ℝ u.val := (u.property 1).differentiable (by simp)

lemma axial_deriv {f : Plane → ℝ} (hf : Differentiable ℝ f) (x v : Plane) :
    deriv (axial x v f) = fun s => fderiv ℝ f (x+s • v) v := by
  funext s
  have ha : HasDerivAt (fun r : ℝ => x + r • v) v s := by
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const v).const_add x
  exact ((hf _).hasFDerivAt.comp_hasDerivAt s ha).deriv

lemma jet_one (u : Wave) (x v : Plane) : jet 1 x v u = part u v x := by
  simp only [jet,iteratedDeriv_one,axial_deriv (wave_diff u),zero_smul,add_zero,part]

lemma jet_two (u : Wave) (x v : Plane) :
    jet 2 x v u = fderiv ℝ (part u v) x v := by
  have h : deriv (axial x v u.val) = axial x v (part u v) := axial_deriv (wave_diff u) _ _
  simp only [jet,iter2,h,
    axial_deriv ((part_smooth u v 1).differentiable (by simp)),zero_smul,add_zero]

lemma continuous_jet_two (u : Wave) (v : Plane) : Continuous (fun x => jet 2 x v u) := by
  simp_rw [jet_two]
  exact ((part_smooth u v 1).continuous_fderiv (by simp)).clm_apply continuous_const

def Helmholtz (u : Wave) : Prop :=
  ∀ x, jet 2 x ex u + jet 2 x ey u + readWave x u = 0

lemma helmholtz_at {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ) (x : Plane) :
    ∀ᵐ u ∂μ, jet 2 x ex u + jet 2 x ey u + readWave x u = 0 := by
  have h := rep_sum (rep_sum (second_rep x ex) (second_rep x ey)) (rep_eval x)
  obtain ⟨hg,hz,hv⟩ := spectral_one hw h
  have he (a t : ℝ) : -a * dotAngle ex t ^2 + -a * dotAngle ey t ^2 + a = 0 := by
    simp only [dotAngle,ex,ey]
    change -a * (1 * Real.cos t + 0 * Real.sin t)^2 +
      -a * (0 * Real.cos t + 1 * Real.sin t)^2 + a = 0
    linarith only [congrArg (a * ·) (Real.sin_sq_add_cos_sq t)]
  simp only [he,zero_mul,add_zero,integral_zero] at hv
  exact (ae_eq_integral_of_variance_eq_zero hg.memLp_two hv).mono fun _ hu => hu.trans hz

lemma helmholtz_ae {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ) :
    ∀ᵐ u ∂μ, Helmholtz u := by
  filter_upwards [ae_all_iff.mpr fun n => helmholtz_at hw (denseSeq Plane n)] with u hu
  have hc : Continuous (fun x => jet 2 x ex u + jet 2 x ey u + readWave x u) :=
    ((continuous_jet_two u ex).add (continuous_jet_two u ey)).add u.val.continuous
  exact congrFun ((denseRange_denseSeq Plane).equalizer hc (continuous_const (y := (0:ℝ)))
    (funext hu))

/-! Stationary phase estimate with a bounded differentiable amplitude.
Subtracting a cotangent term makes an antiderivative monotone. -/

def Amp (g : ℝ → ℝ) (M : ℝ) : Prop :=
  Differentiable ℝ g ∧ ∀ t, |g t| ≤ M ∧ |deriv g t| ≤ M

lemma amp_neg {g : ℝ → ℝ} {M : ℝ} (h : Amp g M) : Amp (fun t => -g t) M :=
  ⟨h.1.neg,fun t => by simpa only [abs_neg,deriv.fun_neg] using h.2 t⟩

lemma amp_shift {g : ℝ → ℝ} {M : ℝ} (h : Amp g M) (s : ℝ) :
    Amp (fun t => g (s+t)) M ∧ Amp (fun t => g (s-t)) M := by
  constructor
  · exact ⟨h.1.comp ((differentiable_const s).add differentiable_id),
      fun t => by rw [deriv_comp_const_add]; exact h.2 _⟩
  · refine ⟨h.1.comp ((differentiable_const s).sub differentiable_id),fun t => ?_⟩
    have hd := (h.1 (s-t)).hasDerivAt.comp t ((hasDerivAt_id' t).const_sub s)
    rw [show (fun t => g (s-t)) = g ∘ (fun t => s-t) by rfl,hd.deriv]
    simpa using h.2 (s-t)

lemma band_sign {g f F : ℝ → ℝ} {M : ℝ} (hg : Amp g M)
    (hf : ∀ t, HasDerivAt f (F t) t) (hc : Continuous F) (hb : ∀ t, |f t| ≤ 1)
    (r a b : ℝ) (hab : a ≤ b) (hs : ∀ t ∈ Icc a b, 0 < Real.sin t) :
    -(3*M/Real.sin b) - 3*M/Real.sin a ≤
      r * ∫ t in a..b, g t * F (r*Real.cos t) := by
  let p := fun t => g t * F (r*Real.cos t)
  let Q := fun t => (g t * f (r*Real.cos t) - 2*M*Real.cos t)/Real.sin t
  let J := fun t => Q t + r * ∫ x in a..t, p x
  have hm : 0 ≤ M := (abs_nonneg _).trans (hg.2 0).1
  have hp : Continuous p := hg.1.continuous.mul (hc.comp (continuous_const.mul Real.continuous_cos))
  have hq (t : ℝ) (ht : t ∈ Icc a b) : |Q t| ≤ 3*M/Real.sin t := by
    unfold Q
    rw [abs_div,abs_of_pos (hs t ht)]
    refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) (hs t ht).le
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*M)]
    linarith only [mul_le_mul (hg.2 t).1 (hb (r*Real.cos t)) (abs_nonneg _) hm,
      mul_le_mul_of_nonneg_left (Real.abs_cos_le_one t) (by positivity : 0 ≤ 2*M)]
  have hd (t : ℝ) (ht : t ∈ Icc a b) : DifferentiableAt ℝ J t ∧ 0 ≤ deriv J t := by
    have hs' := hs t ht
    have h0 := intervalIntegral.integral_hasDerivAt_right (hp.intervalIntegrable a t)
      (hp.stronglyMeasurableAtFilter _ _) hp.continuousAt
    have h1 := (hf _).comp t ((Real.hasDerivAt_cos t).const_mul r)
    have h2 := (((hg.1 t).hasDerivAt.mul h1).sub
      ((Real.hasDerivAt_cos t).const_mul (2*M))).div (Real.hasDerivAt_sin t) hs'.ne'
    have h3 := h2.add (h0.const_mul r)
    refine ⟨h3.differentiableAt,?_⟩
    rw [show deriv J t = _ from h3.deriv]
    simp only [p,Pi.sub_apply,Pi.mul_apply,Function.comp_apply]
    have ha : |deriv g t * f (r*Real.cos t) * Real.sin t| ≤ M := by
      rw [abs_mul,abs_mul]
      exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans
        ((mul_le_of_le_one_right (abs_nonneg _) (hb _)).trans (hg.2 t).2)
    have hb' : |g t * f (r*Real.cos t) * Real.cos t| ≤ M := by
      rw [abs_mul,abs_mul]
      exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
        ((mul_le_of_le_one_right (abs_nonneg _) (hb _)).trans (hg.2 t).1)
    field_simp
    linarith only [(abs_le.mp ha).1,(abs_le.mp hb').2,
      congrArg (fun x => 2*M*x) (Real.sin_sq_add_cos_sq t)]
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (f := J) (fun t ht => (hd t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).1.differentiableWithinAt)
    (fun t ht => (hd t (interior_subset ht)).2)
  have h := hmono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  simp only [J,intervalIntegral.integral_same,mul_zero,add_zero,p] at h
  linarith only [h,(abs_le.mp (hq a (left_mem_Icc.mpr hab))).1,
    (abs_le.mp (hq b (right_mem_Icc.mpr hab))).2]

lemma half_arc {g f F : ℝ → ℝ} {M : ℝ} (hg : Amp g M)
    (hf : ∀ t, HasDerivAt f (F t) t) (hc : Continuous F) (hb : ∀ t, |f t| ≤ 1)
    (hF : ∀ t, |F t| ≤ 1) {r : ℝ} (hr : 1 ≤ r) :
    |∫ t in (0:ℝ)..Real.pi, g t * F (r*Real.cos t)| ≤ 14*M/Real.sqrt r := by
  let a := (Real.sqrt r)⁻¹
  have hr' := zero_lt_one.trans_le hr
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hr)
  have hab : a ≤ Real.pi - a := by linarith [Real.pi_gt_three]
  have hs : ∀ t ∈ Icc a (Real.pi-a), 0 < Real.sin t := fun t ht =>
    Real.sin_pos_of_pos_of_lt_pi (ha.trans_le ht.1) (by linarith [ht.2])
  have hn := hs a (left_mem_Icc.mpr hab)
  have hm : 0 ≤ M := (abs_nonneg _).trans (hg.2 0).1
  have hsin : a/2 ≤ Real.sin a := by
    refine le_trans ?_ (Real.mul_le_sin ha.le (by linarith [Real.pi_gt_three]))
    field_simp
    linarith [Real.pi_lt_four]
  let p := fun t => g t * F (r*Real.cos t)
  have hp : Continuous p := hg.1.continuous.mul (hc.comp (continuous_const.mul Real.continuous_cos))
  have ht (x y : ℝ) : |∫ t in x..y, p t| ≤ M*|y-x| := by
    rw [← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => by
      unfold p
      rw [Real.norm_eq_abs,abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hF _)).trans (hg.2 t).1
  have h0 := band_sign hg hf hc hb r a (Real.pi-a) hab hs
  have h1 := band_sign (amp_neg hg) hf hc hb r a (Real.pi-a) hab hs
  simp only [neg_mul,intervalIntegral.integral_neg,Real.sin_pi_sub] at h0 h1
  have hx : 3*M/Real.sin a ≤ 6*M*Real.sqrt r := by
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hsin).trans_eq ?_
    unfold a
    field_simp
    ring
  have h2 : |∫ t in a..Real.pi-a, p t| ≤ 12*M*a := by
    apply (mul_le_mul_iff_right₀ hr').mp
    have he : r*(12*M*a) = 12*M*Real.sqrt r := by
      unfold a
      field_simp
      rw [Real.sq_sqrt hr'.le,mul_comm]
    rw [he,← abs_of_pos hr',← abs_mul,abs_le,abs_of_pos hr']
    unfold p
    constructor <;> linarith
  have h3 := ht 0 a
  have h4 := ht (Real.pi-a) Real.pi
  rw [sub_zero,abs_of_pos ha] at h3
  rw [sub_sub_cancel,abs_of_pos ha] at h4
  have hi (x y : ℝ) := hp.intervalIntegrable x y (μ := volume)
  change |∫ t in (0:ℝ)..Real.pi, p t| ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a _),
    ← intervalIntegral.integral_add_adjacent_intervals (hi a (Real.pi-a)) (hi (Real.pi-a) _)]
  exact ((abs_add_le _ _).trans (add_le_add h3
    ((abs_add_le _ _).trans (add_le_add h2 h4)))).trans_eq (by unfold a; ring)

lemma oscillation {g f F : ℝ → ℝ} {M : ℝ} (hg : Amp g M)
    (hp : Function.Periodic g (2*Real.pi)) (hf : ∀ t, HasDerivAt f (F t) t)
    (hc : Continuous F) (hb : ∀ t, |f t| ≤ 1) (hF : ∀ t, |F t| ≤ 1)
    {x : Plane} (hx : 1 ≤ ‖x‖) :
    |∫ t, g t * F (dotAngle x t) ∂uniformAngle| ≤ 28*M / Real.sqrt ‖x‖ := by
  obtain ⟨s,hs⟩ := polar_dot x
  let p := fun t => g t * F (dotAngle x t)
  have hp' : Function.Periodic p (2*Real.pi) := by
    intro t
    unfold p dotAngle
    rw [hp t,Real.cos_add_two_pi,Real.sin_add_two_pi]
  have hi (a b : ℝ) : IntervalIntegrable p volume a b :=
    (hg.1.continuous.mul (hc.comp (dot_cont x))).intervalIntegrable _ _
  have h1 := half_arc (amp_shift hg s).1 hf hc hb hF hx
  have h2 := half_arc (amp_shift hg s).2 hf hc hb hF hx
  have he : (∫ t in (0:ℝ)..2*Real.pi, p t) = (∫ t in (0:ℝ)..Real.pi, p (s-t)) +
      ∫ t in (0:ℝ)..Real.pi, p (s+t) := by
    rw [intervalIntegral.integral_comp_sub_left,intervalIntegral.integral_comp_add_left,
      sub_zero,add_zero,intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]
    simpa only [zero_add,show s-Real.pi+2*Real.pi = s+Real.pi by ring] using
      hp'.intervalIntegral_add_eq 0 (s-Real.pi)
  rw [angle_eq,abs_div,abs_of_pos (by positivity : 0 < 2*Real.pi)]
  refine (div_le_self (abs_nonneg _) (by linarith [Real.pi_gt_three] : 1 ≤ 2*Real.pi)).trans ?_
  change |∫ t in (0:ℝ)..2*Real.pi, p t| ≤ _
  rw [he]
  simp only [p,hs,add_sub_cancel_left,show ∀ t, s-t-s = -t from fun _ => by ring,Real.cos_neg]
  exact ((abs_add_le _ _).trans (add_le_add h2 h1)).trans_eq (by ring)

lemma oscillation_cos {g : ℝ → ℝ} {M : ℝ} (hg : Amp g M)
    (hp : Function.Periodic g (2*Real.pi)) {x : Plane} (hx : 1 ≤ ‖x‖) :
    |∫ t, g t * Real.cos (dotAngle x t) ∂uniformAngle| ≤ 28*M / Real.sqrt ‖x‖ :=
  oscillation hg hp Real.hasDerivAt_sin Real.continuous_cos Real.abs_sin_le_one
    Real.abs_cos_le_one hx

lemma oscillation_sin {g : ℝ → ℝ} {M : ℝ} (hg : Amp g M)
    (hp : Function.Periodic g (2*Real.pi)) {x : Plane} (hx : 1 ≤ ‖x‖) :
    |∫ t, g t * Real.sin (dotAngle x t) ∂uniformAngle| ≤ 28*M / Real.sqrt ‖x‖ :=
  oscillation (f := fun r => -Real.cos r) hg hp (fun t => by
    have h := (Real.hasDerivAt_cos t).neg
    rw [neg_neg] at h
    exact h) Real.continuous_sin
    (fun t => by rw [abs_neg]; exact Real.abs_cos_le_one t) Real.abs_sin_le_one hx

lemma amp_dot {v : Plane} (hv : ‖v‖ ≤ 2) : Amp (dotAngle v) 2 := by
  obtain ⟨a,h⟩ := polar_dot v
  have hd (t : ℝ) : HasDerivAt (dotAngle v) (‖v‖*(-Real.sin (t-a))) t := by
    rw [funext h]
    simpa using (((hasDerivAt_id' t).sub_const a).cos.const_mul ‖v‖)
  refine ⟨fun t => (hd t).differentiableAt,fun t => ⟨(dot_bound v t).trans hv,?_⟩⟩
  rw [(hd t).deriv,abs_mul,abs_norm,abs_neg]
  exact (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _)).trans hv

lemma dot_period (v : Plane) : Function.Periodic (dotAngle v) (2*Real.pi) := by
  intro t
  unfold dotAngle
  rw [Real.cos_add_two_pi,Real.sin_add_two_pi]

lemma amp_pair {v w : Plane} (hv : ‖v‖ ≤ 2) (hw : ‖w‖ ≤ 2) :
    Amp (fun t => dotAngle v t * dotAngle w t) 8 := by
  obtain ⟨hv',h1⟩ := amp_dot hv
  obtain ⟨hw',h2⟩ := amp_dot hw
  have h (a b : ℝ) (ha : |a| ≤ 2) (hb : |b| ≤ 2) : |a*b| ≤ 4 := by
    rw [abs_mul]
    exact (mul_le_mul ha hb (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  refine ⟨hv'.mul hw',fun t => ⟨(h _ _ (h1 t).1 (h2 t).1).trans (by norm_num),?_⟩⟩
  rw [deriv_fun_mul (hv' t) (hw' t)]
  exact ((abs_add_le _ _).trans (add_le_add (h _ _ (h1 t).2 (h2 t).1)
    (h _ _ (h1 t).1 (h2 t).2))).trans_eq (by norm_num)

def jetVar (x v : Plane) (i : Fin 2) : Wave → ℝ :=
  if i = 0 then readWave x else jet 1 x v

def jetCos (x v : Plane) (i : Fin 2) :=
  if i = 0 then fun t => Real.cos (dotAngle x t)
  else fun t => -Real.sin (dotAngle x t) * dotAngle v t

def jetSin (x v : Plane) (i : Fin 2) :=
  if i = 0 then fun t => Real.sin (dotAngle x t)
  else fun t => Real.cos (dotAngle x t) * dotAngle v t

lemma rep_pair (x v : Plane) (i : Fin 2) :
    Rep (jetVar x v i) (jetCos x v i) (jetSin x v i) := by
  fin_cases i
  · exact rep_eval _
  · exact first_rep _ _

lemma spectral_two {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    {X Y : Wave → ℝ} {p q r s : ℝ → ℝ} (hx : Rep X p q) (hy : Rep Y r s) :
    covariance X Y μ = ∫ t, p t * r t + q t * s t ∂uniformAngle := by
  let A := fun b : Bool => if b then X else Y
  have h (b : Bool) : Rep (A b) (if b then p else r) (if b then q else s) := by
    cases b
    · exact hy
    · exact hx
  exact (spectral_family hw h).2.2 true false

lemma mixed_jet {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    (x y v : Plane) :
    covariance (jet 1 x v) (readWave y) μ =
      ∫ t, -dotAngle v t * Real.sin (dotAngle (x-y) t) ∂uniformAngle := by
  rw [spectral_two hw (first_rep _ _) (rep_eval _)]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by simp only [dot_sub,Real.sin_sub]; ring

lemma pair_jet {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    (x y v w : Plane) :
    covariance (jet 1 x v) (jet 1 y w) μ =
      ∫ t, dotAngle v t * dotAngle w t * Real.cos (dotAngle (x-y) t) ∂uniformAngle := by
  rw [spectral_two hw (first_rep _ _) (first_rep _ _)]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by simp only [dot_sub,Real.cos_sub]; ring

lemma jet_identity {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    (x : Plane) {v : Plane} (hv : ‖v‖^2 = 2) (i j : Fin 2) :
    covariance (jetVar x v i) (jetVar x v j) μ = if i = j then 1 else 0 := by
  have hm : covariance (jet 1 x v) (readWave x) μ = 0 := by
    rw [mixed_jet hw]
    simp [dotAngle]
  fin_cases i <;> fin_cases j
  · exact (hw.2.2 x x).trans (by rw [dist_self,jzero];rfl)
  · exact (covariance_comm _ _).trans hm
  · exact hm
  · change covariance (jet 1 x v) (jet 1 x v) μ = 1
    rw [pair_jet hw]
    simp only [sub_self,show ∀ t, dotAngle 0 t = 0 from fun t => by simp [dotAngle],Real.cos_zero,mul_one,← sq,dot_sq,hv]
    norm_num

lemma jet_decay {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    {x y v w : Plane} (hv : ‖v‖^2 = 2) (hw' : ‖w‖^2 = 2) (i j : Fin 2)
    (h : 1 ≤ dist x y) :
    |covariance (jetVar x v i) (jetVar y w j) μ| ≤ 224 / Real.sqrt (dist x y) := by
  have hd : 1 ≤ ‖x-y‖ := by rwa [dist_eq_norm] at h
  have hv' : ‖v‖ ≤ 2 := by nlinarith
  have hu : ‖w‖ ≤ 2 := by nlinarith
  have hm (a b c : Plane) (h1 : ‖c‖ ≤ 2) (h2 : 1 ≤ dist a b) :
      |covariance (jet 1 a c) (readWave b) μ| ≤ 224 / Real.sqrt (dist a b) := by
    rw [dist_eq_norm] at h2
    rw [mixed_jet hw,dist_eq_norm]
    exact (oscillation_sin (amp_neg (amp_dot h1))
      (fun t => by rw [dot_period c t]) h2).trans
        (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  fin_cases i <;> fin_cases j
  · change |covariance (readWave x) (readWave y) μ| ≤ _
    rw [hw.2.2,bessel_circle]
    have h1 : Amp (fun _ => 1) 1 := ⟨differentiable_const 1,fun _ => by simp⟩
    have h2 := oscillation_cos h1 (fun _ => rfl) hd
    simp only [one_mul,dot_sub,← dist_eq_norm] at h2
    exact h2.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  · rw [covariance_comm,dist_comm]
    exact hm y x w hu (by rwa [dist_comm])
  · exact hm x y v hv' h
  · change |covariance (jet 1 x v) (jet 1 y w) μ| ≤ _
    rw [pair_jet hw,dist_eq_norm]
    exact (oscillation_cos (amp_pair hv' hu)
      (fun t => by rw [dot_period v t,dot_period w t]) hd).trans
        (div_le_div_of_nonneg_right (by norm_num) (by positivity))

/-! Gaussian splitting for four pairs of normal variables. A diagonal
dominance estimate gives an independent component at each vertex. -/

abbrev Slot := Fin 4 × Fin 2
abbrev Eight := EuclideanSpace ℝ Slot
abbrev standard := gaussianReal 0 1
abbrev vectorLaw (M : Matrix Slot Slot ℝ) := multivariateGaussian 0 M

def sigmaN (l : ℝ) := Real.sqrt (1-l^2)
def mix (l x z : ℝ) := l*x + sigmaN l*z

def splitMatrix (R : Slot → Slot → ℝ) (l : Fin 4 → ℝ) : Matrix Slot Slot ℝ :=
  Matrix.of fun i j => if i = j then 1 else R i j / (l i.1 * l j.1)

lemma split_psd {R : Slot → Slot → ℝ} {l : Fin 4 → ℝ}
    (hs : ∀ i j, R i j = R j i) (hp : ∀ i, 0 < l i)
    (hr : ∀ i j : Slot, i ≠ j → |R i j| ≤ l i.1 * l j.1 / 8) :
    (splitMatrix R l).PosSemidef := by
  let M := splitMatrix R l
  let N : Matrix Slot Slot ℝ := 1-M
  have h (i j : Slot) : M i j = M j i := by
    simp only [M,splitMatrix,Matrix.of_apply,hs i j,mul_comm (l i.1),eq_comm (a := i) (b := j)]
  have hn (i j : Slot) : N i j = N j i := by
    simp only [N,Matrix.sub_apply,Matrix.one_apply,h i j,eq_comm (a := i) (b := j)]
  have hb (i : Slot) : ∑ j, |N i j| ≤ 1 := by
    refine (Finset.sum_le_sum (g := fun _ => (1:ℝ)/8) fun j _ => ?_).trans_eq ?_
    · by_cases hij : i = j
      · subst j
        simp [N,M,splitMatrix]
      simp only [N,M,splitMatrix,Matrix.sub_apply,Matrix.one_apply,Matrix.of_apply,
        if_neg hij,zero_sub,abs_neg,abs_div,abs_of_pos (mul_pos (hp _) (hp _))]
      rw [div_le_iff₀ (mul_pos (hp _) (hp _))]
      linarith only [hr i j hij]
    · norm_num [Slot,Finset.sum_const]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_,?_⟩
  · change M.conjTranspose = M
    ext i j
    simpa only [Matrix.conjTranspose_apply,star_trivial] using h j i
  intro c
  have he : dotProduct c (N.mulVec c) ≤ dotProduct c c := by
    simpa only [dotProduct,Matrix.mulVec,Finset.mul_sum,one_mul,mul_one,sq,
      mul_comm,mul_left_comm,mul_assoc] using row_quadratic N c hn hb
  rw [show N = 1-M by rfl,Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub] at he
  rw [star_trivial]
  change 0 ≤ dotProduct c (M.mulVec c)
  linarith

lemma eval_law {M : Matrix Slot Slot ℝ} (h : M.PosSemidef) {i : Slot} (hd : M i i = 1) :
    (vectorLaw M).map (fun z : Eight => z i) = standard := by
  simpa [hd,standard,vectorLaw] using
    (measurePreserving_eval_multivariateGaussian (μ := (0 : Eight)) (i := i) h).map_eq

lemma eval_zero (M : Matrix Slot Slot ℝ) (i : Slot) :
    (∫ z : Eight, z i ∂vectorLaw M) = 0 := by
  have h := (EuclideanSpace.proj i (𝕜 := ℝ)).integral_comp_id_comm
    (μ := vectorLaw M) IsGaussian.integrable_id
  simpa only [vectorLaw,integral_id_multivariateGaussian,map_zero] using! h

lemma eval_lp (M : Matrix Slot Slot ℝ) (i : Slot) :
    MemLp (fun z : Eight => z i) 2 (vectorLaw M) :=
  (IsGaussian.hasGaussianLaw_id.map_fun (EuclideanSpace.proj i)).memLp_two

def mixedSample (l : Fin 4 → ℝ) (p : Eight × Eight) (i : Slot) :=
  mix (l i.1) (p.1 i) (p.2 i)

lemma mix_gaussian (M : Matrix Slot Slot ℝ) (l : Fin 4 → ℝ) :
    HasGaussianLaw (mixedSample l) ((vectorLaw M).prod (vectorLaw 1)) := by
  let A : Eight × Eight →L[ℝ] (Slot → ℝ) := ContinuousLinearMap.pi fun i =>
    l i.1 • (EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ Eight Eight) +
      sigmaN (l i.1) • (EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ Eight Eight)
  exact IsGaussian.hasGaussianLaw_id.map_fun A

lemma mix_zero (M : Matrix Slot Slot ℝ) (l : Fin 4 → ℝ) (i : Slot) :
    (∫ p, mixedSample l p i ∂(vectorLaw M).prod (vectorLaw 1)) = 0 := by
  unfold mixedSample mix
  rw [integral_add (((eval_lp M i).comp_fst (vectorLaw 1)).integrable (by simp) |>.const_mul _)
    (((eval_lp 1 i).comp_snd (vectorLaw M)).integrable (by simp) |>.const_mul _),
    integral_const_mul,integral_const_mul,integral_fun_fst (fun z : Eight => z i),
    integral_fun_snd (fun z : Eight => z i),eval_zero,eval_zero]
  simp

lemma mix_cov {M : Matrix Slot Slot ℝ} (hm : M.PosSemidef) (l : Fin 4 → ℝ)
    (i j : Slot) :
    covariance (fun p => mixedSample l p i) (fun p => mixedSample l p j)
      ((vectorLaw M).prod (vectorLaw 1)) =
    l i.1 * (l j.1 * M i j) + sigmaN (l i.1) * (sigmaN (l j.1) * if i = j then 1 else 0) := by
  let P := (vectorLaw M).prod (vectorLaw 1)
  let X := fun i (p : Eight × Eight) => p.1 i
  let Z := fun i (p : Eight × Eight) => p.2 i
  have hx (i j : Slot) : covariance (X i) (X j) P = M i j := by
    have h := covariance_map_fun (μ := P) (X := fun w : Eight => w i)
      (Y := fun w : Eight => w j) (by fun_prop) (by fun_prop) measurable_fst.aemeasurable
    rw [show P.map Prod.fst = vectorLaw M by simp [P],
      covariance_eval_multivariateGaussian hm] at h
    exact h.symm
  have hz (i j : Slot) : covariance (Z i) (Z j) P = if i = j then 1 else 0 := by
    have h := covariance_map_fun (μ := P) (X := fun w : Eight => w i)
      (Y := fun w : Eight => w j) (by fun_prop) (by fun_prop) measurable_snd.aemeasurable
    rw [show P.map Prod.snd = vectorLaw 1 by simp [P],
      covariance_eval_multivariateGaussian Matrix.PosSemidef.one,Matrix.one_apply] at h
    exact h.symm
  have h0 (i j : Slot) : covariance (X i) (Z j) P = 0 :=
    covariance_fst_snd_prod (eval_lp M i) (eval_lp 1 j)
  have hu (i : Slot) : MemLp (l i.1 • X i) 2 P :=
    ((eval_lp M i).comp_fst (vectorLaw 1)).const_smul _
  have hv (i : Slot) : MemLp (sigmaN (l i.1) • Z i) 2 P :=
    ((eval_lp 1 i).comp_snd (vectorLaw M)).const_smul _
  change covariance (l i.1 • X i + sigmaN (l i.1) • Z i)
    (l j.1 • X j + sigmaN (l j.1) • Z j) P = _
  rw [covariance_add_left (hu i) (hv i) ((hu j).add (hv j)),
    covariance_add_right (hu i) (hu j) (hv j),covariance_add_right (hv i) (hu j) (hv j)]
  simp only [covariance_smul_left,covariance_smul_right,hx,hz,h0,
    covariance_comm (Z i) (X j),mul_zero,add_zero,zero_add]
  ring

lemma mix_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Slot → Ω → ℝ} (hg : HasGaussianLaw (fun u i => X i u) P)
    (hz : ∀ i, (∫ u, X i u ∂P) = 0) (hv : ∀ i, covariance (X i) (X i) P = 1)
    {l : Fin 4 → ℝ} (hp : ∀ i, 0 < l i) (hl : ∀ i, l i ^2 ≤ 1)
    (hr : ∀ i j, i ≠ j → |covariance (X i) (X j) P| ≤ l i.1 * l j.1 / 8) :
    ∃ M : Matrix Slot Slot ℝ, M.PosSemidef ∧ (∀ i, M i i = 1) ∧
      P.map (fun u i => X i u) = ((vectorLaw M).prod (vectorLaw 1)).map (mixedSample l) := by
  let R := fun i j => covariance (X i) (X j) P
  let M := splitMatrix R l
  have hm : M.PosSemidef := split_psd (fun _ _ => covariance_comm _ _) hp hr
  have hd (i : Slot) : M i i = 1 := by simp [M,splitMatrix]
  refine ⟨M,hm,hd,?_⟩
  have := hg.isGaussian_map
  have := (mix_gaussian M l).isGaussian_map
  have meas (i : Slot) {ν : Measure (Slot → ℝ)} :
      AEStronglyMeasurable (fun x => x i) ν := (measurable_pi_apply i).aestronglyMeasurable
  refine gaussian_coords_unique _ _ (fun i => ?_) (fun i j => ?_)
  · rw [integral_map hg.aemeasurable (meas i),
      integral_map (mix_gaussian M l).aemeasurable (meas i),hz,mix_zero]
  rw [covariance_map_fun (meas i) (meas j) hg.aemeasurable,
    covariance_map_fun (meas i) (meas j) (mix_gaussian M l).aemeasurable,mix_cov hm]
  by_cases h : i = j
  · subst j
    rw [if_pos rfl,hd,hv,mul_one,mul_one,← sq,← sq,sigmaN,
      Real.sq_sqrt (sub_nonneg.mpr (hl _))]
    ring
  rw [if_neg h,mul_zero,mul_zero,add_zero]
  change R i j = l i.1 * (l j.1 * (if i = j then 1 else R i j / (l i.1 * l j.1)))
  rw [if_neg h,← mul_assoc,mul_div_cancel₀ _ (mul_pos (hp _) (hp _)).ne']

lemma noise_indep : iIndepFun (fun (i : Fin 4) (z : Eight) (j : Fin 2) => z (i,j))
    (vectorLaw 1) := by
  let A : Eight →L[ℝ] Fin 4 → Fin 2 → ℝ := ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.pi fun j => EuclideanSpace.proj (i,j)
  have hg : HasGaussianLaw (fun (z : Eight) i j => z (i,j)) (vectorLaw 1) :=
    IsGaussian.hasGaussianLaw_id.map_fun A
  refine HasGaussianLaw.iIndepFun_of_covariance_eval (κ := fun _ : Fin 4 => Fin 2)
    (X := fun i j (z : Eight) => z (i,j)) hg ?_
  intro i j hij k l
  rw [covariance_eval_multivariateGaussian Matrix.PosSemidef.one,Matrix.one_apply,
    if_neg (mt (congrArg Prod.fst) hij)]

lemma noise_pair (i : Fin 4) :
    (vectorLaw 1).map (fun z : Eight => (z (i,0),z (i,1))) = standard.prod standard := by
  let A : Eight →L[ℝ] Fin 2 → ℝ := ContinuousLinearMap.pi fun j => EuclideanSpace.proj (i,j)
  have hg : HasGaussianLaw (fun (z : Eight) j => z (i,j)) (vectorLaw 1) :=
    IsGaussian.hasGaussianLaw_id.map_fun A
  have hi : iIndepFun (fun j (z : Eight) => z (i,j)) (vectorLaw 1) := by
    refine hg.iIndepFun_of_covariance_eq_zero fun j k hjk => ?_
    rw [covariance_eval_multivariateGaussian Matrix.PosSemidef.one,Matrix.one_apply,
      if_neg (mt (congrArg Prod.snd) hjk)]
  rw [(hi.indepFun (by decide : (0:Fin 2) ≠ 1)).map_prod_eq_prod_map_map
    (by fun_prop) (by fun_prop),eval_law Matrix.PosSemidef.one (by simp),
    eval_law Matrix.PosSemidef.one (by simp)]

def poly4 (x : ℝ) := max 1 (|x|^4)
lemma poly4_one (x : ℝ) : 1 ≤ poly4 x := le_max_left _ _
lemma poly4_pos (x : ℝ) : 0 < poly4 x := one_pos.trans_le (poly4_one x)
lemma poly4_integrable : Integrable (fun x => poly4 x ^8) standard := by
  have h : MemLp id (↑(32:ℕ)) standard := IsGaussian.hasGaussianLaw_id.memLp (by simp)
  refine ((integrable_const 1).add h.integrable_norm_pow').mono' (by unfold poly4; fun_prop)
    (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply,Real.norm_eq_abs,id_eq,poly4,abs_of_nonneg (by positivity :
    0 ≤ (max 1 (|x|^4))^8)]
  rcases max_choice 1 (|x|^4) with e|e
  · rw [e,one_pow]
    exact le_add_of_nonneg_right (by positivity)
  rw [e,← pow_mul]
  exact le_add_of_nonneg_left (by norm_num)

def polyCost := 8 * ∫ x, poly4 x ^8 ∂standard

lemma polyCost_nn : 0 ≤ polyCost :=
  mul_nonneg (by norm_num) (integral_nonneg fun _ => by positivity)

def pairMean (f : ℝ → ℝ → ℝ) (l x y : ℝ) :=
  ∫ z : ℝ × ℝ, f (mix l x z.1) (mix l y z.2) ∂standard.prod standard

def pairProduct (f : ℝ → ℝ → ℝ) (v : Slot → ℝ) :=
  ∏ i : Fin 4, f (v (i,0)) (v (i,1))

lemma pair_factors {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    (l : Fin 4 → ℝ) (w : Eight) :
    (∫ z, pairProduct f (mixedSample l (w,z)) ∂vectorLaw 1) =
      ∏ i, pairMean f (l i) (w (i,0)) (w (i,1)) := by
  let F := fun (i : Fin 4) (v : Fin 2 → ℝ) =>
    f (mix (l i) (w (i,0)) (v 0)) (mix (l i) (w (i,1)) (v 1))
  have hm (i : Fin 4) : Continuous (F i) :=
    hf.comp (show Continuous (fun v : Fin 2 → ℝ =>
      (mix (l i) (w (i,0)) (v 0),mix (l i) (w (i,1)) (v 1))) by unfold mix; fun_prop)
  refine (noise_indep.integral_fun_prod_comp (f := F) (by fun_prop)
    (fun i => (hm i).aestronglyMeasurable)).trans ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold pairMean
  rw [← noise_pair i,integral_map (by fun_prop)]
  exact (hf.comp (show Continuous (fun z : ℝ × ℝ =>
    (mix (l i) (w (i,0)) z.1,mix (l i) (w (i,1)) z.2)) by
      unfold mix; fun_prop)).aestronglyMeasurable

lemma vector_cost {M : Matrix Slot Slot ℝ} (hm : M.PosSemidef) (hd : ∀ i, M i i = 1) :
    Integrable (fun w : Eight => ∑ j, poly4 (w j)^8) (vectorLaw M) ∧
    (∫ w : Eight, ∑ j, poly4 (w j)^8 ∂vectorLaw M) = polyCost := by
  have h (j : Slot) : Integrable (fun w : Eight => poly4 (w j)^8) (vectorLaw M) :=
    (show Integrable (fun x => poly4 x ^8) ((vectorLaw M).map (fun w : Eight => w j))
      by rw [eval_law hm (hd _)]; exact poly4_integrable).comp_measurable (by fun_prop)
  refine ⟨integrable_finsetSum _ (fun i _ => h i),?_⟩
  rw [integral_finsetSum _ (fun i _ => h i)]
  have he (i : Slot) : (∫ w : Eight, poly4 (w i)^8 ∂vectorLaw M) =
      ∫ x, poly4 x ^8 ∂standard := by
    rw [← eval_law hm (hd i),integral_map (by fun_prop) (by unfold poly4; fun_prop)]
  simp only [he,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,polyCost]
  norm_num [Slot]

lemma four_noise_bound {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    {l b : Fin 4 → ℝ} (hb : ∀ i, 0 ≤ b i)
    (ht : ∀ i x y, |pairMean f (l i) x y| ≤ b i * (poly4 x * poly4 y))
    {M : Matrix Slot Slot ℝ} (hm : M.PosSemidef) (hd : ∀ i, M i i = 1) :
    |∫ p, pairProduct f (mixedSample l p) ∂(vectorLaw M).prod (vectorLaw 1)| ≤
      (∏ i, b i) * polyCost := by
  have hb' := Finset.prod_nonneg (s := Finset.univ) (fun i _ => hb i)
  by_cases hi : Integrable (fun p => pairProduct f (mixedSample l p))
      ((vectorLaw M).prod (vectorLaw 1))
  · rw [integral_prod _ hi]
    obtain ⟨hi',he⟩ := vector_cost hm hd
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← he,← integral_const_mul]
    refine integral_mono hi.integral_prod_left.norm (hi'.const_mul _) fun w => ?_
    rw [Real.norm_eq_abs,pair_factors hf,Finset.abs_prod]
    obtain ⟨j,hj,hu⟩ := Finset.exists_max_image Finset.univ (fun i => poly4 (w i))
      Finset.univ_nonempty
    refine (Finset.prod_le_prod (fun _ _ => abs_nonneg _)
      (g := fun i => b i * poly4 (w j)^2) fun i _ => (ht i _ _).trans ?_).trans ?_
    · rw [sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hu _ (Finset.mem_univ _))
        (hu _ (Finset.mem_univ _)) (poly4_pos _).le (poly4_pos _).le) (hb i)
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,← pow_mul]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i => poly4 (w i)^8)
      (fun _ _ => by positivity) hj) hb'
  rw [integral_undef hi,abs_zero]
  exact mul_nonneg hb' polyCost_nn

lemma four_point_estimate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Slot → Ω → ℝ} (hg : HasGaussianLaw (fun u i => X i u) P)
    (hz : ∀ i, (∫ u, X i u ∂P) = 0) (hv : ∀ i, covariance (X i) (X i) P = 1)
    {l b : Fin 4 → ℝ} (hp : ∀ i, 0 < l i) (hl : ∀ i, l i ^2 ≤ 1)
    (hr : ∀ i j, i ≠ j → |covariance (X i) (X j) P| ≤ l i.1 * l j.1 / 8)
    {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) (hb : ∀ i, 0 ≤ b i)
    (ht : ∀ i x y, |pairMean f (l i) x y| ≤ b i * (poly4 x * poly4 y)) :
    |∫ u, ∏ i : Fin 4, f (X (i,0) u) (X (i,1) u) ∂P| ≤ (∏ i, b i) * polyCost := by
  obtain ⟨M,hm,hd,he⟩ := mix_law hg hz hv hp hl hr
  have hc : Continuous (pairProduct f) := continuous_finsetProd _ fun i _ =>
    hf.comp (show Continuous (fun x : Slot → ℝ => (x (i,0),x (i,1))) by fun_prop)
  change |∫ u, pairProduct f (fun i => X i u) ∂P| ≤ _
  rw [← integral_map hg.aemeasurable hc.aestronglyMeasurable,he,
    integral_map (mix_gaussian M l).aemeasurable hc.aestronglyMeasurable]
  exact four_noise_bound hf hb ht hm hd

/-! A compactly supported approximate identity. -/

def tent (e x : ℝ) := max (e-|x|) 0
def moll (e x : ℝ) := tent e x / e^2

lemma tent_cont (e : ℝ) : Continuous (tent e) := by unfold tent; fun_prop
lemma moll_cont (e : ℝ) : Continuous (moll e) := (tent_cont e).div_const _
lemma tent_nn (e x : ℝ) : 0 ≤ tent e x := le_max_right _ _
lemma moll_nn (e x : ℝ) : 0 ≤ moll e x := div_nonneg (tent_nn _ _) (sq_nonneg _)

lemma tent_out {e x : ℝ} (h : e ≤ |x|) : tent e x = 0 := max_eq_right (sub_nonpos.mpr h)
lemma moll_out {e x : ℝ} (h : e ≤ |x|) : moll e x = 0 := by rw [moll,tent_out h,zero_div]

lemma moll_le {e : ℝ} (he : 0 < e) (x : ℝ) : moll e x ≤ 1/e := by
  rw [moll,div_le_div_iff₀ (by positivity) he,one_mul,sq]
  exact mul_le_mul_of_nonneg_right (max_le (sub_le_self _ (abs_nonneg _)) he.le) he.le

lemma tent_integral {e : ℝ} (he : 0 ≤ e) : (∫ x, tent e x) = e^2 := by
  rw [show tent e = (fun x => max (e-|x|) 0) by rfl,
    integral_comp_abs (f := fun x => max (e-x) 0),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (show Ioc (0:ℝ) e ⊆ Ioi 0 from Ioc_subset_Ioi_self)]
  · have h : (∫ x in Ioc 0 e, max (e-x) 0) = ∫ x in (0:ℝ)..e, e-x := by
      rw [intervalIntegral.integral_of_le he]
      exact setIntegral_congr_fun measurableSet_Ioc fun x hx => max_eq_left (sub_nonneg.mpr hx.2)
    rw [h,intervalIntegral.integral_sub intervalIntegrable_const
      ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _),
      intervalIntegral.integral_const,integral_id,smul_eq_mul]
    ring
  · intro x hx
    exact max_eq_right (sub_nonpos.mpr (le_of_not_ge fun h => hx.2 ⟨hx.1,h⟩))

lemma moll_integral {e : ℝ} (he : 0 < e) : (∫ x, moll e x) = 1 := by
  unfold moll
  rw [integral_div,tent_integral he.le,div_self (by positivity)]

lemma weighted_eq (e : ℝ) (f : ℝ → ℝ) :
    (∫ x, f x * tent e x) = ∫ x in Icc (-e) e, f x * tent e x := by
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [tent_out (le_of_not_ge (fun h => hx (abs_le.mp h))),mul_zero]

lemma weighted_le {e : ℝ} (he : 0 ≤ e) {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (h : ∀ x, |x| ≤ e → a ≤ f x ∧ f x ≤ b) :
    a*e^2 ≤ (∫ x, f x * tent e x) ∧ (∫ x, f x * tent e x) ≤ b*e^2 := by
  have hc (r : ℝ) : (∫ x in Icc (-e) e, r * tent e x) = r * e^2 := by
    rw [← weighted_eq e (fun _ => r),integral_const_mul,tent_integral he]
  rw [weighted_eq,← hc a,← hc b]
  have hi := (hf.mul (tent_cont e)).integrableOn_Icc (a := -e) (b := e) (μ := volume)
  refine ⟨setIntegral_mono_on ((tent_cont e).integrableOn_Icc.const_mul _) hi measurableSet_Icc
    fun t ht => mul_le_mul_of_nonneg_right (h t (abs_le.mpr ht)).1 (tent_nn e t),
    setIntegral_mono_on hi ((tent_cont e).integrableOn_Icc.const_mul _) measurableSet_Icc
    fun t ht => mul_le_mul_of_nonneg_right (h t (abs_le.mpr ht)).2 (tent_nn e t)⟩

def pZero := 1 / Real.sqrt (2*Real.pi)
lemma pZero_pos : 0 < pZero := by unfold pZero; positivity

lemma standard_abs : (∫ z, |z| ∂standard) = 2*pZero := by
  have h : (∫ t : ℝ in Ioi 0, t * Real.exp (-(1/2) * t^2)) = 1 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    simp only [Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_div,
      Complex.ofReal_one,Complex.ofReal_ofNat,Complex.ofReal_pow]
    rw [integral_mul_cexp_neg_mul_sq (by norm_num : 0 < ((1:ℂ)/2).re)]
    norm_num
  rw [standard,integral_gaussianReal_eq_integral_smul one_ne_zero]
  have he (t : ℝ) : gaussianPDFReal 0 1 t • |t| =
      pZero * (|t| * Real.exp (-(1/2)*|t|^2)) := by
    simp only [gaussianPDFReal,smul_eq_mul,NNReal.coe_one,sub_zero,mul_one,sq_abs,pZero]
    ring_nf
  simp_rw [he]
  rw [integral_const_mul,integral_comp_abs (f := fun t => t * Real.exp (-(1/2)*t^2)),h]
  ring

def bell (q a t : ℝ) := Real.exp (-((t-a)^2/(2*q)))
def massBell (q a e : ℝ) := ∫ t, bell q a t * tent e t
def spread (l : ℝ) := 1-l^2

lemma bell_cont (q a : ℝ) : Continuous (bell q a) := by unfold bell; fun_prop
lemma sigma_sq {l : ℝ} (h : l^2 ≤ 1/2) : sigmaN l ^2 = spread l :=
  Real.sq_sqrt (by linarith)
lemma sigma_pos {l : ℝ} (h : l^2 ≤ 1/2) : 0 < sigmaN l :=
  Real.sqrt_pos.mpr (by linarith)

lemma gaussian_tent {l : ℝ} (hl : l^2 ≤ 1/2) (a e : ℝ) :
    (∫ z, tent e (a + sigmaN l*z) ∂standard) =
      (pZero / sigmaN l) * massBell (spread l) a e := by
  have hs := sigma_pos hl
  let v : ℝ≥0 := ⟨sigmaN l^2,sq_nonneg _⟩
  have hv : v ≠ 0 := by exact_mod_cast (show (v:ℝ) ≠ 0 from (pow_pos hs 2).ne')
  have hm : standard.map (fun z => a+sigmaN l*z) = gaussianReal a v := by
    change standard.map ((a + ·) ∘ (sigmaN l * ·)) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop),standard,gaussianReal_map_const_mul,
      gaussianReal_map_const_add,mul_zero,zero_add,mul_one]
    rfl
  have he (t : ℝ) : gaussianPDFReal a v t = (pZero / sigmaN l) * bell (spread l) a t := by
    rw [gaussianPDFReal,show (v:ℝ) = sigmaN l ^2 by rfl,Real.sqrt_mul (by positivity),
      Real.sqrt_sq hs.le,sigma_sq hl,pZero,bell,div_div,neg_div,one_div]
  rw [← integral_map (show AEMeasurable (fun z => a+sigmaN l*z) standard by fun_prop)
    (tent_cont e).aestronglyMeasurable,hm,integral_gaussianReal_eq_integral_smul hv]
  simp only [smul_eq_mul,he,mul_assoc,integral_const_mul,massBell]

lemma tent_abs (a t : ℝ) : (|a+t|+|a+ -t|)/2 = |t| + tent |a| t := by
  unfold tent
  rcases le_total |a| |t| with h|h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    rcases ((le_total 0 t).imp abs_of_nonneg abs_of_nonpos) with ht|ht <;> rw [ht] at h ⊢ <;>
      obtain ⟨h1,h2⟩ := abs_le.mp h
    · rw [abs_of_nonneg (show 0 ≤ a+t by linarith),abs_of_nonpos (show a+ -t ≤ 0 by linarith)]
      ring
    · rw [abs_of_nonpos (show a+t ≤ 0 by linarith),abs_of_nonneg (show 0 ≤ a+ -t by linarith)]
      ring
  rw [max_eq_left (sub_nonneg.mpr h)]
  rcases ((le_total 0 a).imp abs_of_nonneg abs_of_nonpos) with ha|ha <;> rw [ha] at h ⊢ <;>
    obtain ⟨h1,h2⟩ := abs_le.mp h
  · rw [abs_of_nonneg (show 0 ≤ a+t by linarith),abs_of_nonneg (show 0 ≤ a+ -t by linarith)]
    ring
  · rw [abs_of_nonpos (show a+t ≤ 0 by linarith),abs_of_nonpos (show a+ -t ≤ 0 by linarith)]
    ring

lemma mix_lp (l x : ℝ) : MemLp (mix l x) 2 standard :=
  (memLp_const (μ := standard) (l*x)).add ((IsGaussian.memLp_two_id (μ := standard)).const_mul (sigmaN l))

lemma mix_sq (l x : ℝ) :
    (∫ z, mix l x z ^2 ∂standard) = sigmaN l^2 + (l*x)^2 := by
  have hv := variance_eq_sub (mix_lp l x)
  have hi : Integrable (fun z : ℝ => sigmaN l * z) standard :=
    IsGaussian.integrable_id.const_mul _
  simp only [Pi.pow_apply] at hv
  have hm : (∫ z, mix l x z ∂standard) = l*x := by
    unfold mix
    rw [integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul,integral_const_mul]
    simp [standard]
  rw [hm] at hv
  have he : variance (mix l x) standard = sigmaN l^2 := by
    unfold mix
    rw [variance_const_add hi.aestronglyMeasurable,variance_const_mul]
    simp [standard]
  rw [he] at hv
  exact (sub_eq_iff_eq_add.mp hv.symm)

lemma mix_abs {l : ℝ} (hl : l^2 ≤ 1/2) (y : ℝ) :
    (∫ z, |mix l y z| ∂standard) =
      sigmaN l * (2*pZero) + (pZero / sigmaN l) * massBell (spread l) 0 |l*y| := by
  let a := l*y
  let s := sigmaN l
  have hi (a s : ℝ) : Integrable (fun z : ℝ => |a+s*z|) standard :=
    ((integrable_const a).add (IsGaussian.integrable_id.const_mul s)).abs
  have hi' : Integrable (fun z : ℝ => |a+ -(s*z)|) standard := by
    simpa only [neg_mul] using hi a (-s)
  have he : (∫ z : ℝ, |a+ -(s*z)| ∂standard) = ∫ z : ℝ, |a+s*z| ∂standard := by
    have hm : standard.map (fun z => -z) = standard := by rw [standard,gaussianReal_map_neg,neg_zero]
    calc
      _ = ∫ z : ℝ, |a+s*z| ∂standard.map (fun z => -z) := by
        rw [integral_map (by fun_prop) (by fun_prop)]
        simp only [mul_neg]
      _ = _ := by rw [hm]
  have ht : Integrable (fun z : ℝ => tent |a| (s*z)) standard := by
    refine (integrable_const |a|).mono' (by unfold tent; fun_prop) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (tent_nn _ _)]
    exact max_le (sub_le_self _ (abs_nonneg _)) (abs_nonneg _)
  have hc : Integrable (fun z : ℝ => |s*z|) standard :=
    (IsGaussian.integrable_id.const_mul _).abs
  have h := congrArg (fun f : ℝ → ℝ => ∫ z, f z ∂standard)
    (show (fun z => (|a+s*z|+|a+ -(s*z)|)/2) = fun z => |s*z| + tent |a| (s*z)
      from funext fun z => tent_abs a (s*z))
  rw [integral_div,integral_add (hi a s) hi',he,add_self_div_two,integral_add hc ht] at h
  have hg := gaussian_tent hl 0 |a|
  simp only [zero_add] at hg
  change (∫ z, |a+s*z| ∂standard) = _
  rw [h,show (∫ z, |s*z| ∂standard) = sigmaN l * (2*pZero) by
    simp only [abs_mul,integral_const_mul,standard_abs,s,abs_of_pos (sigma_pos hl)]]
  exact congrArg _ hg

def localTest (e x y : ℝ) :=
  moll e x * |y| - 2*pZero^2 - pZero^2 * (y^2-x^2)

lemma test_cont (e : ℝ) : Continuous (Function.uncurry (localTest e)) := by
  unfold Function.uncurry localTest moll tent
  fun_prop

lemma mix_moll {e : ℝ} (he : 0 < e) (l x : ℝ) :
    Integrable (fun z => moll e (mix l x z)) standard := by
  refine (integrable_const (1/e)).mono' (by unfold moll tent mix; fun_prop)
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (moll_nn _ _)]
  exact moll_le he _

lemma pairMean_eq {l e : ℝ} (hl : l^2 ≤ 1/2) (he : 0 < e) (x y : ℝ) :
    pairMean (localTest e) l x y =
      pZero^2 * ((massBell (spread l) (l*x) e / e^2) *
        (2 + massBell (spread l) 0 |l*y| / spread l) - 2 - ((l*y)^2 - (l*x)^2)) := by
  let A := fun z => moll e (mix l x z)
  let B := fun z => |mix l y z|
  have hi : Integrable (fun z : ℝ × ℝ => A z.1 * B z.2) (standard.prod standard) :=
    (mix_moll he l x).mul_prod ((mix_lp l y).integrable (by simp)).abs
  have hj := ((mix_lp l y).integrable_sq.comp_snd standard)
  have hk := ((mix_lp l x).integrable_sq.comp_fst standard)
  change (∫ z : ℝ × ℝ, A z.1 * B z.2 - 2*pZero^2 - pZero^2 * (mix l y z.2 ^2 -
    mix l x z.1 ^2) ∂standard.prod standard) = _
  rw [integral_sub (hi.sub' (integrable_const _)) ((hj.sub' hk).const_mul _),
    integral_sub hi (integrable_const _),integral_prod_mul A B,integral_const_mul (pZero^2),
    integral_sub hj hk,integral_fun_snd (fun t => mix l y t ^2),
    integral_fun_fst (fun t => mix l x t ^2),mix_sq,mix_sq]
  have ha : (∫ z, A z ∂standard) = pZero / sigmaN l * massBell (spread l) (l*x) e / e^2 := by
    unfold A moll mix
    rw [integral_div,gaussian_tent hl]
  have hb := mix_abs hl y
  unfold B
  rw [ha,hb,integral_const]
  simp only [probReal_univ,one_smul]
  have hs := sigma_pos hl
  generalize massBell (spread l) (l*x) e = u
  generalize massBell (spread l) 0 |l*y| = v
  rw [← sigma_sq hl]
  field_simp
  ring

lemma exp_lip_neg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x-y| := by
  have h (a b : ℝ) (ha : 0 ≤ a) :
      Real.exp (-a) - Real.exp (-b) ≤ |a-b| := by
    have he : Real.exp (-b) = Real.exp (-a) * Real.exp (a-b) := by
      rw [← Real.exp_add,show -a+(a-b) = -b by ring]
    rw [he,← mul_one (Real.exp (-a)),mul_assoc,one_mul,← mul_sub]
    exact (mul_le_mul_of_nonneg_left
      (show 1-Real.exp (a-b) ≤ |a-b| by linarith [Real.add_one_le_exp (a-b),neg_le_abs (a-b)])
      (Real.exp_pos _).le).trans
        (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)))
  exact abs_sub_le_iff.mpr ⟨h x y hx,(h y x hy).trans_eq (abs_sub_comm y x)⟩

lemma exp_neg_quadratic {t : ℝ} (ht : 0 ≤ t) :
    |Real.exp (-t) - (1-t)| ≤ t^2 := by
  rcases le_total t 1 with h|h
  · have he := Real.abs_exp_sub_one_sub_id_le
      (show |-t| ≤ 1 by rw [abs_neg,abs_of_nonneg ht]; exact h)
    rw [show Real.exp (-t) - (1-t) = Real.exp (-t) - 1 - -t by ring,← neg_sq t]
    exact he
  exact abs_le.mpr ⟨by nlinarith [Real.exp_pos (-t)],
    by nlinarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)]⟩

lemma poly4_caps (x : ℝ) : |x| ≤ poly4 x ∧ x^2 ≤ poly4 x ∧ x^4 ≤ poly4 x := by
  have h1 := poly4_one x
  have h2 : x^4 ≤ poly4 x := by
    have h : |x|^4 = x^4 := by rw [show 4 = (2:ℕ)*2 by rfl,pow_mul,sq_abs,pow_mul]
    exact h.symm.trans_le (le_max_right _ _)
  have h3 : x^2 ≤ poly4 x := by nlinarith [sq_nonneg (x^2-1)]
  exact ⟨by nlinarith [sq_abs x,sq_nonneg (|x|-1)],h3,h2⟩

lemma drift_bound {e a t p : ℝ} (ht : |t| ≤ e) (he : e ≤ 1) (ha : |a| ≤ p)
    (hp : 1 ≤ p) : |(t-a)^2-a^2| ≤ 3*e*p := by
  rw [show (t-a)^2-a^2 = t*(t-2*a) by ring,abs_mul]
  have h := abs_sub t (2*a)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  exact (mul_le_mul ht (show |t-2*a| ≤ 3*p by linarith) (abs_nonneg _)
    ((abs_nonneg _).trans ht)).trans_eq (by ring)

lemma bell_error {l e t : ℝ} (hl : l^2 ≤ 1/2) (he : e ≤ l^4) (ht : |t| ≤ e)
    (x : ℝ) : |bell (spread l) (l*x) t - (1-(l*x)^2/2)| ≤ 5*l^4*poly4 x := by
  let q := spread l
  let a := l*x
  let p := poly4 x
  have hq : 1 ≤ 2*q := by unfold q spread; linarith
  have hq' := zero_lt_one.trans_le hq
  have hqp : 0 < q := by linarith
  have ht' : |(t-a)^2/(2*q) - a^2/(2*q)| ≤ 3*l^4*p := by
    rw [← sub_div,abs_div,abs_of_pos hq']
    have hl' : |l| ≤ 1 := by nlinarith [sq_abs l]
    have ha : |a| ≤ p := by
      rw [show a = l*x from rfl,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hl').trans (poly4_caps x).1
    exact (div_le_self (abs_nonneg _) hq).trans (drift_bound (ht.trans he)
      (by nlinarith [sq_nonneg l]) ha (poly4_one x))
  have hu : 0 ≤ a^2/(2*q) := div_nonneg (sq_nonneg _) hq'.le
  have hv : a^2/(2*q) ≤ a^2 := div_le_self (sq_nonneg _) hq
  have h1 : |Real.exp (-(a^2/(2*q))) - (1-a^2/(2*q))| ≤ l^4*p := by
    refine (exp_neg_quadratic hu).trans ((pow_le_pow_left₀ hu hv 2).trans ?_)
    rw [← pow_mul,show a = l*x from rfl,mul_pow]
    exact mul_le_mul_of_nonneg_left (poly4_caps x).2.2 (by positivity : 0 ≤ l^4)
  have h2 : |(1-a^2/(2*q)) - (1-a^2/2)| ≤ l^4*p := by
    rw [show (1-a^2/(2*q)) - (1-a^2/2) = -(l^2*(a^2/(2*q))) by
      field_simp
      unfold q spread
      ring,abs_neg,abs_of_nonneg (mul_nonneg (sq_nonneg l) hu)]
    refine (mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans ?_
    unfold a
    rw [mul_pow,← mul_assoc,← pow_add]
    exact mul_le_mul_of_nonneg_left (poly4_caps x).2.1 (by positivity : 0 ≤ l^4)
  have h0 := (exp_lip_neg (div_nonneg (sq_nonneg (t-a)) hq'.le) hu).trans ht'
  change |Real.exp (-((t-a)^2/(2*q))) - (1-a^2/2)| ≤ 5*l^4*p
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h0).1,(abs_le.mp h1).1,(abs_le.mp h2).1],
    by linarith [(abs_le.mp h0).2,(abs_le.mp h1).2,(abs_le.mp h2).2]⟩

lemma bell_first {l e : ℝ} (hl : l^2 ≤ 1/2) (he : 0 < e) (he' : e ≤ l^4)
    (x : ℝ) :
    let w := massBell (spread l) (l*x) e / e^2
    |w| ≤ 1 ∧ |w - (1-(l*x)^2/2)| ≤ 5*l^4*poly4 x ∧ |w-1| ≤ 6*l^2*poly4 x := by
  have hq : 0 < spread l := by unfold spread; linarith
  have hp : 0 < e^2 := by positivity
  have h0 := weighted_le he.le (bell_cont (spread l) (l*x)) (a := 0) (b := 1)
    fun t _ => ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))⟩
  let w := massBell (spread l) (l*x) e/e^2
  have hw : 0 ≤ w := div_nonneg (by unfold massBell; simpa using h0.1) hp.le
  have hw' : w ≤ 1 := (div_le_iff₀ hp).mpr h0.2
  let r := 5*l^4*poly4 x
  let a := 1-(l*x)^2/2
  have h := weighted_le he.le (bell_cont (spread l) (l*x)) (a := a-r) (b := a+r)
    fun t ht => by
      obtain ⟨h1,h2⟩ := abs_le.mp (bell_error hl he' ht x)
      unfold a r
      exact ⟨by linarith,by linarith⟩
  have h1 : a-r ≤ w := (le_div_iff₀ hp).mpr h.1
  have h2 : w ≤ a+r := (div_le_iff₀ hp).mpr h.2
  refine ⟨(abs_of_nonneg hw).trans_le hw',abs_le.mpr ⟨?_,?_⟩,?_⟩
  · change -r ≤ w-a
    linarith
  · change w-a ≤ r
    linarith
  change |w-1| ≤ _
  rw [abs_of_nonpos (sub_nonpos.mpr hw')]
  have hx := (poly4_pos x).le
  unfold a r at h1
  nlinarith only [h1,mul_le_mul_of_nonneg_right (show l^4 ≤ l^2 by nlinarith [sq_nonneg l]) hx,
    mul_le_mul_of_nonneg_left (poly4_caps x).2.1 (sq_nonneg l),mul_nonneg (sq_nonneg l) hx]

lemma bell_second {l : ℝ} (hl : l^2 ≤ 1/2) (y : ℝ) :
    |massBell (spread l) 0 |l*y| / spread l - (l*y)^2| ≤ 4*l^4*poly4 y := by
  let q := spread l
  let a := l*y
  have hq : 1 ≤ 2*q := by unfold q spread; linarith
  have hq' : 0 < q := by linarith
  have hm := weighted_le (abs_nonneg a) (bell_cont q 0) (a := 1-a^2) (b := 1) fun t ht => by
    unfold bell
    rw [sub_zero]
    have h : t^2/(2*q) ≤ a^2 := (div_le_self (sq_nonneg t) hq).trans (sq_le_sq.mpr ht)
    exact ⟨by linarith [Real.add_one_le_exp (-(t^2/(2*q)))],
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))⟩
  rw [sq_abs] at hm
  have h1 : a^4 ≤ l^4 * poly4 y := by
    unfold a
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (poly4_caps y).2.2 (by positivity)
  have h2 : l^2 * a^2 ≤ l^4 * poly4 y := by
    unfold a
    rw [mul_pow,← mul_assoc,← pow_add]
    exact mul_le_mul_of_nonneg_left (poly4_caps y).2.1 (by positivity : 0 ≤ l^4)
  have h3 : 2*(l^4 * poly4 y) ≤ 4*l^4*poly4 y*q := by
    have h := mul_le_mul_of_nonneg_right hq (mul_nonneg (show 0 ≤ l^4 by positivity)
      (poly4_pos y).le)
    linarith
  change |massBell q 0 |a| / q - a^2| ≤ 4*l^4*poly4 y
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hq',div_le_iff₀ hq']
  unfold massBell
  have h4 : a^2*q = a^2 - l^2*a^2 := by unfold q spread; ring
  have h5 : 0 ≤ l^2*a^2 := by positivity
  constructor <;> linarith only [hm.1,hm.2,h1,h2,h3,h4,h5]

lemma cancellation {l w v x y : ℝ}
    (h : |w| ≤ 1 ∧ |w - (1-(l*x)^2/2)| ≤ 5*l^4*poly4 x ∧ |w-1| ≤ 6*l^2*poly4 x)
    (hv : |v - (l*y)^2| ≤ 4*l^4*poly4 y) :
    |w * (2+v) - 2 - ((l*y)^2 - (l*x)^2)| ≤ 20*l^4*(poly4 x * poly4 y) := by
  let a := l^4*(poly4 x * poly4 y)
  have h1 : |2*(w-(1-(l*x)^2/2))| ≤ 10*a := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have hx := poly4_pos x
    exact (mul_le_mul_of_nonneg_left h.2.1 (by norm_num : (0:ℝ) ≤ 2)).trans
      ((le_mul_of_one_le_right (by positivity) (poly4_one y)).trans_eq (by unfold a; ring))
  have h2 : |w*(v-(l*y)^2)| ≤ 4*a := by
    rw [abs_mul]
    have hy := poly4_pos y
    exact ((mul_le_of_le_one_left (abs_nonneg _) h.1).trans hv).trans
      ((le_mul_of_one_le_left (by positivity) (poly4_one x)).trans_eq (by unfold a; ring))
  have h3 : |(w-1)*(l*y)^2| ≤ 6*a := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg (l*y)),mul_pow]
    have hx := poly4_pos x
    exact (mul_le_mul h.2.2 (mul_le_mul_of_nonneg_left (poly4_caps y).2.1 (sq_nonneg l))
      (by positivity) (by positivity)).trans_eq (by unfold a; ring)
  rw [mul_assoc 20]
  change _ ≤ 20*a
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h1).1,(abs_le.mp h2).1,(abs_le.mp h3).1],
    by linarith only [(abs_le.mp h1).2,(abs_le.mp h2).2,(abs_le.mp h3).2]⟩

/-- Average the local test over the independent Gaussian noise. The
constant and quadratic terms cancel up to the mollification error.
The width can be chosen after fixing the four sites. -/
lemma rank_four {l e : ℝ} (hl : l^2 ≤ 1/2) (he : 0 < e) (he' : e ≤ l^4)
    (x y : ℝ) :
    |pairMean (localTest e) l x y| ≤ (20*pZero^2*l^4) * (poly4 x * poly4 y) := by
  rw [pairMean_eq hl he,abs_mul,abs_of_nonneg (sq_nonneg pZero)]
  exact (mul_le_mul_of_nonneg_left
    (cancellation (bell_first hl he he' x) (bell_second hl y)) (sq_nonneg pZero)).trans_eq
      (by ring)

lemma mean_test_tendsto :
    Tendsto (fun n => pairMean (localTest (stepSize n)) 0 0 0) atTop (𝓝 0) := by
  have he (n : ℕ) : |pairMean (localTest (stepSize n)) 0 0 0| ≤
      2*pZero^2*(stepSize n)^2 := by
    let e := stepSize n
    have h := step_pos n
    have hb := weighted_le h.le (bell_cont 1 0) (a := 1-e^2) (b := 1) fun t ht => by
      have h1 : t^2 ≤ e^2 := sq_le_sq.mpr (ht.trans (le_abs_self _))
      simp only [bell,sub_zero,mul_one]
      exact ⟨by linarith [sq_nonneg t,Real.add_one_le_exp (-(t^2/2))],
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))⟩
    have h0 : massBell 1 0 0 = 0 := by
      unfold massBell
      simp only [fun t => tent_out (abs_nonneg t),mul_zero,integral_zero]
    rw [pairMean_eq (by norm_num : (0:ℝ)^2 ≤ 1/2) h]
    simp only [spread,zero_mul,abs_zero,show (0:ℝ)^2 = 0 by norm_num,sub_zero,
      h0,zero_div,add_zero]
    have hw : massBell 1 0 e / e^2 ≤ 1 := (div_le_iff₀ (pow_pos h _)).mpr hb.2
    have hu : 1-e^2 ≤ massBell 1 0 e / e^2 := (le_div_iff₀ (pow_pos h _)).mpr hb.1
    change |pZero^2*(massBell 1 0 e/e^2*2 - 2)| ≤ 2*pZero^2*e^2
    rw [abs_mul,abs_of_nonneg (sq_nonneg pZero)]
    exact (mul_le_mul_of_nonneg_left (show |massBell 1 0 e/e^2*2-2| ≤ 2*e^2
      from abs_le.mpr ⟨by linarith,by linarith [sq_nonneg e]⟩) (sq_nonneg _)).trans_eq (by ring)
  exact squeeze_zero_norm (fun n => (Real.norm_eq_abs _).trans_le (he n))
    (by simpa using (step_zero.pow 2).const_mul (2*pZero^2))

/-! Choice of the splitting coefficients from the nearest distances. -/

def squareAt (p : Site) := box p.1 p.2 (p.1+1) (p.2+1)

lemma gap_bound {p q : Site} {x y : Plane} (hx : x ∈ squareAt p) (hy : y ∈ squareAt q) :
    (gap p q : ℝ) ≤ dist x y + 1 := by
  have hd := dist_sq x y
  have hr := dist_nonneg (x := x) (y := y)
  have h {a b : ℕ} {u v : ℝ} (hu : u ∈ Icc (a:ℝ) (a+1)) (hv : v ∈ Icc (b:ℝ) (b+1))
      (h : (u-v)^2 ≤ dist x y ^2) : (Nat.dist a b:ℝ) ≤ dist x y + 1 := by
    rw [← nat_abs]
    have h1 := abs_le.mp (show |u-v| ≤ dist x y from (sq_le_sq₀ (abs_nonneg _) hr).mp
      ((sq_abs _).trans_le h))
    exact abs_le.mpr ⟨by linarith [hu.2,hv.1,h1.1],by linarith [hu.1,hv.2,h1.2]⟩
  rw [gap,Nat.cast_max]
  exact max_le (h hx.1 hy.1 (by linarith [sq_nonneg (x 1 - y 1)]))
    (h hx.2 hy.2 (by linarith [sq_nonneg (x 0 - y 0)]))

def wide : ℕ := 67108864

lemma wide_cov {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    {p q : Site} {x y v w : Plane} (hx : x ∈ squareAt p) (hy : y ∈ squareAt q)
    (hv : ‖v‖^2 = 2) (hw' : ‖w‖^2 = 2) (hg : wide ≤ gap p q) (i j : Fin 2) :
    |covariance (jetVar x v i) (jetVar y w j) μ| ≤ 512 * Real.sqrt (decay p q) := by
  have h0 : (2:ℝ) ≤ gap p q := by exact_mod_cast (show 2 ≤ gap p q from le_trans (by decide) hg)
  have h := gap_bound hx hy
  have h1 : 1 ≤ dist x y := by linarith
  refine (jet_decay hw hv hw' i j h1).trans ?_
  have h2 : 1+(gap p q:ℝ) ≤ 4*dist x y := by linarith
  have hd : 0 < dist x y := by linarith
  have h3 : Real.sqrt (1+(gap p q:ℝ)) ≤ 2*Real.sqrt (dist x y) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt hd.le]
    linarith
  rw [decay,Real.sqrt_div (by norm_num),Real.sqrt_one,← mul_div_assoc,mul_one,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [Real.sqrt_nonneg (dist x y)]

def peaks (a b c d : Site) : Fin 4 → ℝ :=
  ![peak (decay a b) (decay a c) (decay a d),
    peak (decay b a) (decay b c) (decay b d),
    peak (decay c a) (decay c b) (decay c d),
    peak (decay d a) (decay d b) (decay d c)]

lemma peaks_ge (a b c d : Site) (i j : Fin 4) (h : i ≠ j) :
    decay (![a,b,c,d] i) (![a,b,c,d] j) ≤ peaks a b c d i := by
  fin_cases i <;> fin_cases j <;> simp_all [peaks,peak]

lemma wide_pairs {a b c d : Site} (h : Spaced wide a b c d)
    (i j : Fin 4) (hij : i ≠ j) : wide ≤ gap (![a,b,c,d] i) (![a,b,c,d] j) := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h
  fin_cases i <;> fin_cases j <;> simp_all [gap_comm b a,gap_comm c a,gap_comm d a,
    gap_comm c b,gap_comm d b,gap_comm d c]

lemma peaks_size {a b c d : Site} (h : Spaced wide a b c d) (i : Fin 4) :
    0 < peaks a b c d i ∧ peaks a b c d i ≤ 1/67108864 := by
  have small (i j : Fin 4) (hij : i ≠ j) :
      decay (![a,b,c,d] i) (![a,b,c,d] j) ≤ 1/67108864 := by
    have he := wide_pairs h i j hij
    have hg : (67108864:ℝ) ≤ gap (![a,b,c,d] i) (![a,b,c,d] j) := by
      unfold wide at he
      exact_mod_cast he
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  constructor
  · have he : ∃ j, i ≠ j := exists_ne i |>.imp fun _ h => h.symm
    obtain ⟨j,hj⟩ := he
    exact lt_of_lt_of_le (by unfold decay; positivity) (peaks_ge a b c d i j hj)
  · fin_cases i
    · exact max_le (small 0 1 (by decide)) (max_le (small 0 2 (by decide)) (small 0 3 (by decide)))
    · exact max_le (small 1 0 (by decide)) (max_le (small 1 2 (by decide)) (small 1 3 (by decide)))
    · exact max_le (small 2 0 (by decide)) (max_le (small 2 1 (by decide)) (small 2 3 (by decide)))
    · exact max_le (small 3 0 (by decide)) (max_le (small 3 1 (by decide)) (small 3 2 (by decide)))

def scalePeak (r : ℝ) := Real.sqrt (4096 * Real.sqrt r)

lemma scalePeak_sq (r : ℝ) : scalePeak r ^2 = 4096 * Real.sqrt r :=
  Real.sq_sqrt (by positivity)

lemma scalePeak_four {r : ℝ} (h : 0 ≤ r) : scalePeak r ^4 = 4096^2 * r := by
  rw [show 4 = (2:ℕ)*2 by rfl,pow_mul,scalePeak_sq,mul_pow,Real.sq_sqrt h]

def pointCost := (20*pZero^2 * 4096^2)^4 * polyCost
lemma pointCost_nn : 0 ≤ pointCost := mul_nonneg (by positivity) polyCost_nn

lemma split_ready {a b c d : Site} (h : Spaced wide a b c d) :
    ∃ l : Fin 4 → ℝ, (∀ i, 0 < l i) ∧ (∀ i, l i ^2 ≤ 1/2) ∧
      (∀ i j, i ≠ j → 512 * Real.sqrt (decay (![a,b,c,d] i) (![a,b,c,d] j)) ≤
        l i*l j/8) ∧
      (∏ i, 20*pZero^2*l i ^4)*polyCost = pointCost * nearest4 decay a b c d := by
  let l := fun i => scalePeak (peaks a b c d i)
  have hp (i : Fin 4) : 0 < l i := by
    have := (peaks_size h i).1
    unfold l scalePeak
    positivity
  have h2 (i : Fin 4) : l i^2 ≤ 1/2 := by
    unfold l
    rw [scalePeak_sq]
    apply (sq_le_sq₀ (by positivity) (by norm_num)).mp
    rw [mul_pow,Real.sq_sqrt (peaks_size h i).1.le]
    linarith [(peaks_size h i).2]
  refine ⟨l,hp,h2,?_,?_⟩
  · have hu (i j : Fin 4) (hij : i ≠ j) :
        4096 * Real.sqrt (decay (![a,b,c,d] i) (![a,b,c,d] j)) ≤ l i^2 := by
      unfold l
      rw [scalePeak_sq]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (peaks_ge _ _ _ _ i j hij)) (by norm_num)
    intro i j hij
    have h1 := hu i j hij
    have h3 := hu j i hij.symm
    rw [decay_comm] at h3
    rcases le_total (l i) (l j) with hl|hl
    · nlinarith only [h1,mul_le_mul_of_nonneg_left hl (hp i).le]
    · nlinarith only [h3,mul_le_mul_of_nonneg_right hl (hp j).le]
  have he (i : Fin 4) : 20*pZero^2*l i^4 = 20*pZero^2 * 4096^2 * peaks a b c d i := by
    unfold l
    rw [scalePeak_four (peaks_size h i).1.le,mul_assoc (20*pZero^2)]
  simp_rw [he]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Fin.prod_univ_four]
  change ((20*pZero^2*4096^2)^4 * nearest4 decay a b c d)*polyCost = _
  unfold pointCost
  ring

def atJet (e : ℝ) (x v : Plane) (u : Wave) := localTest e (readWave x u) (jet 1 x v u)

/-- All positions inside the four cells and all directions use the
same splitting scales. The fourth power of the scale at a site is
proportional to its largest incident inverse-distance weight. -/
lemma four_jets {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    {a b c d : Site} (h : Spaced wide a b c d) :
    ∀ᶠ n in atTop, ∀ x v : Fin 4 → Plane,
      (∀ i, x i ∈ squareAt (![a,b,c,d] i)) → (∀ i, ‖v i‖^2 = 2) →
      |∫ u, ∏ i, atJet (stepSize n) (x i) (v i) u ∂μ| ≤
        pointCost * nearest4 decay a b c d := by
  obtain ⟨l,hp,hl,hs,he⟩ := split_ready h
  have ht : ∀ᶠ n in atTop, ∀ i, stepSize n ≤ l i ^4 :=
    eventually_all.mpr fun i => step_zero.eventually (ge_mem_nhds (pow_pos (hp i) 4))
  filter_upwards [ht] with n hn
  intro x v hx hv
  let X := fun i : Slot => jetVar (x i.1) (v i.1) i.2
  have hrep := spectral_family hw (X := X)
    (fun i => rep_pair (x i.1) (v i.1) i.2)
  have hdiag (i : Slot) : covariance (X i) (X i) μ = 1 :=
    (jet_identity hw _ (hv i.1) i.2 i.2).trans (if_pos rfl)
  have hcross (i j : Slot) (hij : i ≠ j) : |covariance (X i) (X j) μ| ≤ l i.1*l j.1/8 := by
    by_cases hs' : i.1 = j.1
    · have h' : i.2 ≠ j.2 := fun e => hij (Prod.ext hs' e)
      unfold X
      rw [hs',jet_identity hw _ (hv j.1),if_neg h',abs_zero]
      exact div_nonneg (mul_nonneg (hp _).le (hp _).le) (by norm_num)
    exact (wide_cov hw (hx i.1) (hx j.1) (hv i.1) (hv j.1) (wide_pairs h _ _ hs') _ _).trans
      (hs _ _ hs')
  rw [← he]
  exact four_point_estimate hrep.1 hrep.2.1 hdiag hp (fun i => (hl i).trans (by norm_num))
    hcross (test_cont _) (fun _ => by positivity) (fun i => rank_four (hl i) (step_pos n) (hn i))

/-! Pointwise laws and joint measurability. -/

lemma read_joint : Measurable (fun p : Wave × Plane => readWave p.2 p.1) := by
  have hc : Continuous (fun p : C(Plane, ℝ) × Plane => p.1 p.2) :=
    continuous_fst.eval continuous_snd
  exact hc.measurable.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)

lemma der_at_zero {Ω : Type*} [MeasurableSpace Ω] {F : Ω → ℝ → ℝ}
    (hf : Measurable (Function.uncurry F)) (hs : ∀ u, SmoothLine (F u)) (k : ℕ) :
    Measurable (fun u => iteratedDeriv k (F u) 0) :=
  (der_joint hf hs k).fun_comp (show Measurable (fun u : Ω => (u, (0:ℝ))) from
    measurable_id.prodMk measurable_const)

lemma jet_joint : Measurable (fun p : Wave × Plane × Plane => jet 1 p.2.1 p.2.2 p.1) := by
  let F := fun (p : Wave × Plane × Plane) => axial p.2.1 p.2.2 p.1.val
  have h : Measurable (Function.uncurry F) := by
    unfold Function.uncurry F axial
    exact read_joint.comp (show Measurable (fun p : (Wave × Plane × Plane) × ℝ =>
        (p.1.1,p.1.2.1+p.2 • p.1.2.2)) by fun_prop)
  unfold jet
  exact der_at_zero h (fun p => axial_smooth _ _ p.1) 1

lemma fix_parameters {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    {J : A → B → C → ℝ}
    (h : Measurable (fun p : C × A × B => J p.2.1 p.2.2 p.1)) (x : A) (v : B) :
    Measurable (J x v) :=
  h.fun_comp (show Measurable (fun u : C => (u,x,v)) from measurable_id.prodMk measurable_const)

lemma jet_meas (x v : Plane) : Measurable (jet 1 x v) :=
  fix_parameters (J := jet 1) jet_joint x v

lemma jet_comp {T : Type*} [MeasurableSpace T] {J : Plane → Plane → Wave → ℝ}
    (h : Measurable (fun p : Wave × Plane × Plane => J p.2.1 p.2.2 p.1))
    {U : T → Wave} {X V : T → Plane} (hu : Measurable U) (hx : Measurable X)
    (hv : Measurable V) : Measurable (fun p => J (X p) (V p) (U p)) :=
  h.fun_comp (hu.prodMk (hx.prodMk hv))

lemma jet_std {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    (x : Plane) {v : Plane} (h : ‖v‖^2 = 2) :
    μ.map (jet 1 x v) = standard := by
  have hv := jet_identity hw x h 1 1
  change covariance (jet 1 x v) (jet 1 x v) μ = 1 at hv
  rw [covariance_self (jet_meas _ _).aemeasurable] at hv
  obtain ⟨hg,hz,_⟩ := spectral_one hw (first_rep x v)
  rw [hg.map_eq_gaussianReal,hz,hv,Real.toNNReal_one]

lemma value_jet {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    (x : Plane) {v : Plane} (h : ‖v‖^2 = 2) :
    μ.map (fun u => (readWave x u,jet 1 x v u)) = standard.prod standard := by
  have hg := (spectral_family hw (rep_pair x v)).1
  have hi : IndepFun (readWave x) (jet 1 x v) μ :=
    (hg.iIndepFun_of_covariance_eq_zero (X := jetVar x v)
      (fun i j hij => (jet_identity hw x h i j).trans (if_neg hij))).indepFun
        (by decide : (0:Fin 2) ≠ 1)
  rw [hi.map_prod_eq_prod_map_map (read_meas _).aemeasurable (jet_meas _ _).aemeasurable,
    read_std hw,jet_std hw _ h]

lemma double_unit {v : Plane} (hv : ‖v‖^2 = 1) : ‖Real.sqrt 2 • v‖^2 = 2 := by
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,Real.sq_sqrt (by norm_num),hv,mul_one]

lemma jet_scaled (u : Wave) (x v : Plane) (s : ℝ) :
    jet 1 x (s • v) u = s * part u v x := by rw [jet_one,part,map_smul,smul_eq_mul]; rfl

lemma partial_small {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    (x : Plane) {v : Plane} (h : ‖v‖^2 = 1) {r : ℝ} (hr : 0 ≤ r) :
    μ {u | |part u v x| ≤ r} ≤ ENNReal.ofReal (4*r) := by
  have h1 := std_interval (show 0 ≤ 2*r by positivity)
  change standard _ ≤ _ at h1
  rw [← jet_std hw x (double_unit h),Measure.map_apply (jet_meas _ _)
    (show MeasurableSet {x : ℝ | |x| ≤ 2*r} from
      measurableSet_le measurable_id.abs measurable_const)] at h1
  refine (measure_mono (fun u hu => ?_)).trans (h1.trans_eq (by ring_nf))
  change |jet 1 x (Real.sqrt 2 • v) u| ≤ 2*r
  rw [jet_scaled,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul (by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]) hu
    (abs_nonneg _) (by norm_num)

lemma slope_short {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    {γ : ℝ → Plane} (hd : Isometry γ) (hg : ∀ k : ℕ, ContDiff ℝ k γ)
    {v : Plane} (hv : ‖v‖^2 = 1)
    (hc : ∀ u a, deriv (ray γ u) a = part u v (γ a))
    (a : ℝ) {r : ℝ} (hr : 0 < r) :
    μ.real {u | HasRoots (deriv (ray γ u)) a (a+r) 12} ≤ 5*r^6 := by
  let G := fun u t => ENNReal.ofReal |iteratedDeriv 13 (ray γ u) t|
  let Z := fun u => ∫⁻ t in Icc a (a+r), G u t
  have hm : Measurable (Function.uncurry G) :=
    (der_joint (meas_ray hd.continuous) (smooth_ray hg) 13).abs.ennreal_ofReal
  have hZ : Measurable Z := hm.lintegral_prod_right
  have he : (∫⁻ u, Z u ∂μ) ≤ ENNReal.ofReal r := by
    unfold Z
    rw [lintegral_lintegral_swap hm.aemeasurable]
    refine (lintegral_mono (g := fun _ => 1) (fun t => ray_der_bound hw hd hg 13 t)).trans ?_
    simp [Real.volume_Icc]
  let s := {u | |part u v (γ a)| ≤ r^6}
  let t := {u | ENNReal.ofReal ((r^5)⁻¹) ≤ Z u}
  have hs : μ s ≤ ENNReal.ofReal (4*r^6) := partial_small hw _ hv (by positivity)
  have ht : μ t ≤ ENNReal.ofReal (r^6) := by
    have hh : 0 < (r^5)⁻¹ := by positivity
    refine (meas_ge_le_lintegral_div hZ.aemeasurable (ENNReal.ofReal_pos.mpr hh).ne'
      ENNReal.ofReal_ne_top).trans ((ENNReal.div_le_div_right he _).trans ?_)
    rw [← ENNReal.ofReal_div_of_pos hh, div_inv_eq_mul, ← pow_succ']
  have hu : {u | HasRoots (deriv (ray γ u)) a (a+r) 12} ⊆ s ∪ t := by
    intro u hu
    by_cases hx : u ∈ t
    · exact Or.inr hx
    left
    let D := fun x => |iteratedDeriv 13 (ray γ u) x|
    have hd' : IntegrableOn D (Icc a (a+r)) :=
      (smooth_diff (smooth_ray hg u) 13).continuous.abs.integrableOn_Icc
    have hz : Z u = ENNReal.ofReal (∫ x in Icc a (a+r), D x) :=
      (ofReal_integral_eq_lintegral_ofReal hd' (Eventually.of_forall fun _ => abs_nonneg _)).symm
    have hlt : Z u < ENNReal.ofReal ((r^5)⁻¹) := lt_of_not_ge hx
    rw [hz] at hlt
    have hlt' := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hlt
    have h := root_bound (smooth_der (smooth_ray hg u)) (k := 11) hu
      (show a ∈ Icc a (a+r) from ⟨le_rfl,by linarith⟩)
    rw [add_sub_cancel_left,hc,← iteratedDeriv_succ'] at h
    refine h.trans ((mul_le_mul_of_nonneg_left hlt'.le (by positivity)).trans_eq ?_)
    field_simp
  have h := (measure_mono hu).trans ((measure_union_le _ _).trans (add_le_add hs ht))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ofReal_measureReal] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h |>.trans_eq (by ring)

lemma slope_tail {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    {γ : ℝ → Plane} (hd : Isometry γ) (hg : ∀ k : ℕ, ContDiff ℝ k γ)
    {v : Plane} (hv : ‖v‖^2 = 1)
    (hc : ∀ u a, deriv (ray γ u) a = part u v (γ a))
    (a : ℝ) {L : ℝ} (hl : 0 < L) (n : ℕ) :
    μ.real {u | HasRoots (deriv (ray γ u)) a (a+L) (12*2^n)} ≤
      5*L^6/(2:ℝ)^(5*n) := by
  let A := fun i => {u | HasRoots (deriv (ray γ u)) (cut a L n i) (cut a L n i+L/2^n) 12}
  have hs : {u | HasRoots (deriv (ray γ u)) a (a+L) (12*2^n)} ⊆ ⋃ i ∈ Finset.range (2^n), A i :=
    fun _ h => by
      obtain ⟨i,hi,hr⟩ := many_in_cut hl n h
      exact mem_iUnion₂.mpr ⟨i,hi,hr⟩
  refine (measureReal_mono hs (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum fun i _ => slope_short hw hd hg hv hc (cut a L n i)
      (by positivity : 0 < L/2^n)).trans_eq ?_))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
    mul_comm 5 n, pow_mul]
  field_simp

/-! The variation of a smoothed indicator on a line is controlled by
the number of critical points, uniformly over the whole sequence. -/

def strip (f : ℝ → ℝ) (e a b : ℝ) :=
  ∫ t in Icc a b, moll e (f t) * |deriv f t|

lemma strip_nn (f : ℝ → ℝ) (e a b : ℝ) : 0 ≤ strip f e a b :=
  integral_nonneg fun _ => mul_nonneg (moll_nn _ _) (abs_nonneg _)

lemma strip_eq {f : ℝ → ℝ} (_hf : SmoothLine f) (e : ℝ) {a b : ℝ} (hab : a ≤ b) :
    strip f e a b = ∫ t in a..b, moll e (f t) * |deriv f t| := by
  rw [strip,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le hab]

lemma strip_cont {f : ℝ → ℝ} (hf : SmoothLine f) (e : ℝ) :
    Continuous (fun t => moll e (f t) * |deriv f t|) :=
  ((moll_cont e).comp (smooth_d hf).continuous).mul (smooth_d (smooth_der hf)).continuous.abs

lemma sign_ioc {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ}
    (h : ∀ t ∈ Ioc a b, g t ≠ 0) :
    (∀ t ∈ Ioc a b, 0 ≤ g t) ∨ (∀ t ∈ Ioc a b, g t ≤ 0) := by
  have hh (t : ℝ) (ht : t ∈ Ioc a b) (ha : Across (g t) (g b)) : False := by
    obtain ⟨s,hs,hz⟩ := across_root hg ht.2 ha
    exact h s ⟨ht.1.trans_le hs.1,hs.2⟩ hz
  rcases le_total 0 (g b) with hb|hb
  · exact Or.inl fun t ht => le_of_not_ge fun h' => hh t ht (.inl ⟨h',hb⟩)
  exact Or.inr fun t ht => le_of_not_ge fun h' => hh t ht (.inr ⟨hb,h'⟩)

lemma strip_monotone {f : ℝ → ℝ} (hf : SmoothLine f) (e : ℝ) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Ioc a b, deriv f t ≠ 0) :
    strip f e a b = |∫ t in f a..f b, moll e t| := by
  have hd := (smooth_d (smooth_der hf)).continuous
  have he := intervalIntegral.integral_comp_mul_deriv (a := a) (b := b)
    (fun t _ => (smooth_d hf t).hasDerivAt) hd.continuousOn (moll_cont e)
  have hn := strip_nn f e a b
  rw [← he,intervalIntegral.integral_of_le hab]
  rw [strip,integral_Icc_eq_integral_Ioc] at hn ⊢
  rcases sign_ioc hd h with hp|hp
  · have hr : (∫ t in Ioc a b, (moll e ∘ f) t * deriv f t) =
        ∫ t in Ioc a b, moll e (f t)*|deriv f t| :=
      setIntegral_congr_fun measurableSet_Ioc fun t ht => by
        simp only [Function.comp_apply,abs_of_nonneg (hp t ht)]
    rw [hr,abs_of_nonneg hn]
  have hr : (∫ t in Ioc a b, (moll e ∘ f) t * deriv f t) =
      ∫ t in Ioc a b, -(moll e (f t)*|deriv f t|) :=
    setIntegral_congr_fun measurableSet_Ioc fun t ht => by
      simp only [Function.comp_apply,abs_of_nonpos (hp t ht),mul_neg,neg_neg]
  rw [hr,integral_neg,abs_neg,abs_of_nonneg hn]

lemma moll_range {e : ℝ} (he : 0 < e) (x y : ℝ) : |∫ t in x..y, moll e t| ≤ 1 := by
  have hi : Integrable (moll e) := by
    refine (integrableOn_iff_integrable_of_support_subset
      (s := Icc (-e) e) ?_).mp ((moll_cont e).integrableOn_Icc)
    exact fun t ht => abs_le.mp (le_of_not_ge fun h => ht (moll_out h))
  rw [← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
  simp only [Real.norm_eq_abs,abs_of_nonneg (moll_nn _ _)]
  exact (setIntegral_le_integral hi (Eventually.of_forall (moll_nn e))).trans_eq (moll_integral he)

lemma strip_many {f : ℝ → ℝ} (hf : SmoothLine f) {e : ℝ} (he : 0 < e)
    {a b : ℝ} (hab : a ≤ b) {k : ℕ} (h : k < strip f e a b) :
    HasRoots (deriv f) a b k := by
  classical
  suffices ∃ T : Finset ℝ, k ≤ T.card ∧ ∀ x ∈ T, x ∈ Ioc a b ∧ deriv f x = 0 by
    obtain ⟨T,hT,ht⟩ := this
    exact ⟨T,hT,fun t ht' => ⟨Ioc_subset_Icc_self (ht t ht').1,(ht t ht').2⟩⟩
  induction k generalizing a with
  | zero => exact ⟨∅,Nat.zero_le _,by simp⟩
  | succ k ih =>
    let p := fun t => moll e (f t) * |deriv f t|
    have hc : Continuous p := strip_cont hf e
    let F := fun c => ∫ t in a..c, p t
    have hc' : Continuous F :=
      (intervalIntegral.differentiable_integral_of_continuous hc).continuous
    rw [strip_eq hf e hab,Nat.cast_succ] at h
    change (k:ℝ)+1 < F b at h
    obtain ⟨r,hr,hr'⟩ := exists_between (show 1 < F b-k by linarith)
    obtain ⟨c,hc'',hc0⟩ := intermediate_value_Icc hab hc'.continuousOn
      (show r ∈ Icc (F a) (F b) from ⟨by simp only [F,intervalIntegral.integral_same]; linarith,
        by linarith [Nat.cast_nonneg (α := ℝ) k]⟩)
    have h1 : 1 < strip f e a c := by rw [strip_eq hf e hc''.1]; exact hr.trans_eq hc0.symm
    have h2 : (k:ℝ) < strip f e c b := by
      have h' : F c + (∫ t in c..b, p t) = F b :=
        intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
          (hc.intervalIntegrable _ _)
      rw [strip_eq hf e hc''.2]
      change (k:ℝ) < ∫ t in c..b, p t
      linarith
    obtain ⟨T,hT,ht⟩ := ih hc''.2 h2
    have hz : ∃ t ∈ Ioc a c, deriv f t = 0 := by
      by_contra! hn
      rw [strip_monotone hf e hc''.1 hn] at h1
      exact h1.not_ge (moll_range he _ _)
    obtain ⟨t,hac,ht0⟩ := hz
    have hn : t ∉ T := fun h' => (ht t h').1.1.not_ge hac.2
    refine ⟨insert t T,by rw [Finset.card_insert_of_notMem hn]; omega,fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact ⟨⟨hac.1,hac.2.trans hc''.2⟩,ht0⟩
    exact ⟨⟨hc''.1.trans_lt (ht x hx).1.1,(ht x hx).1.2⟩,(ht x hx).2⟩

def envelope {Ω : Type*} (F : ℕ → Ω → ℝ) (u : Ω) :=
  ⨆ n, ENNReal.ofReal (F n u ^4)

lemma envelope_meas {Ω : Type*} [MeasurableSpace Ω] {F : ℕ → Ω → ℝ}
    (hm : ∀ n, Measurable (F n)) : Measurable (envelope F) :=
  Measurable.iSup fun n => ((hm n).pow_const _).ennreal_ofReal

/-- Take finite maxima over widths and truncate before applying the
tail estimate. This supplies a fourth moment for the supremum over the
whole sequence, which will dominate products of signed variables. -/
lemma strip_fourth {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    {γ : ℝ → Plane} (hd : Isometry γ) (hg : ∀ k : ℕ, ContDiff ℝ k γ)
    {v : Plane} (hv : ‖v‖^2 = 1)
    (hc : ∀ u a, deriv (ray γ u) a = part u v (γ a))
    (a : ℝ) :
    (∫⁻ u, envelope (fun n u => strip (ray γ u) (stepSize n) a (a+1)) u ∂μ) ≤
      ENNReal.ofReal (crossingBound 2) := by
  let F := fun n u => strip (ray γ u) (stepSize n) a (a+1)
  let X := fun n u => min (108*2^n)
    ((Finset.range (n+1)).sup' Finset.nonempty_range_add_one (fun k => F k u))
  have hm (n : ℕ) : Measurable (F n) := by
    have hr := meas_ray hd.continuous
    have hh := der_joint hr (smooth_ray hg) 1
    simp only [iteratedDeriv_one] at hh
    exact (((moll_cont _).measurable.comp hr).mul hh.abs).stronglyMeasurable.integral_prod_right.measurable
  have mx (n : ℕ) : Measurable (X n) :=
    measurable_const.min (Finset.measurable_range_sup'' fun i _ => hm i)
  have hn (n : ℕ) (u : Wave) : 0 ≤ X n u :=
    le_min (by positivity) ((strip_nn _ _ _ _).trans (Finset.le_sup'
      (fun k => F k u) (Finset.mem_range.mpr (Nat.succ_pos n))))
  have hp (n j : ℕ) : μ.real {u | 108*2^j < X n u} ≤ 3*2^6/(2:ℝ)^(5*j) := by
    refine le_trans (measureReal_mono (s₂ := {u | HasRoots (deriv (ray γ u)) a (a+1)
      (12*2^j)}) ?_ (measure_ne_top _ _))
      ((slope_tail hw hd hg hv hc a one_pos j).trans
        (div_le_div_of_nonneg_right (by norm_num) (by positivity)))
    intro u hu
    change 108*2^j < X n u at hu
    unfold X at hu
    have hhu := lt_of_lt_of_le hu (min_le_right _ _)
    rw [Finset.lt_sup'_iff] at hhu
    obtain ⟨k,_,hk⟩ := hhu
    change HasRoots (deriv (ray γ u)) a (a+1) (12*2^j)
    change 108*2^j < strip (ray γ u) (stepSize k) a (a+1) at hk
    refine strip_many (smooth_ray hg u) (step_pos k) (by linarith) (lt_of_le_of_lt ?_ hk)
    push_cast
    linarith [show (0:ℝ) ≤ 2^j by positivity]
  have hb (n : ℕ) := dyadic_fourth (mx n) (hn n) (n := n) (fun _ => min_le_left _ _) 2 (hp n)
  refine fatou_bound (F := fun n u => ENNReal.ofReal (X n u ^4))
    (fun n => ((mx n).pow_const _).ennreal_ofReal) (fun u => iSup_le fun k => ?_)
    (fun n => fourth_en (hb n))
  refine le_liminf_of_le (by isBoundedDefault) ?_
  have ht : Tendsto (fun n : ℕ => 108*(2:ℝ)^n) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_mul_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop k,ht.eventually (eventually_ge_atTop (F k u))] with n hj hh
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (strip_nn _ _ _ _)
    (le_min hh (Finset.le_sup' (fun k => F k u) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))) 4)

lemma average_envelope {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure T} [IsProbabilityMeasure ν]
    {F : ℕ → Ω → T → ℝ} (hf : ∀ n, Measurable (Function.uncurry (F n)))
    (hi : ∀ n u, Integrable (F n u) ν) (hi' : ∀ n u, Integrable (fun t => F n u t ^4) ν)
    {M : ℝ≥0∞} (hb : ∀ t, (∫⁻ u, envelope (fun n u => F n u t) u ∂P) ≤ M) :
    (∫⁻ u, envelope (fun n u => ∫ t, F n u t ∂ν) u ∂P) ≤ M := by
  let G := envelope (fun n => Function.uncurry (F n))
  have hc : ConvexOn ℝ univ (fun x : ℝ => x^4) :=
    Even.convexOn_pow (by exact ⟨2,rfl⟩ : Even (4:ℕ))
  have h (u : Ω) : envelope (fun n u => ∫ t, F n u t ∂ν) u ≤ ∫⁻ t, G (u,t) ∂ν := by
    refine iSup_le fun n => ?_
    refine le_trans (b := ∫⁻ t, ENNReal.ofReal ((F n u t)^4) ∂ν) ?_
      (lintegral_mono fun t => le_iSup (fun n => ENNReal.ofReal ((F n u t)^4)) n)
    rw [← ofReal_integral_eq_lintegral_ofReal (hi' n u) (Eventually.of_forall fun _ => by positivity)]
    exact ENNReal.ofReal_le_ofReal (hc.map_integral_le (by fun_prop) isClosed_univ
      (Eventually.of_forall fun _ => mem_univ _) (hi n u) (hi' n u))
  refine (lintegral_mono h).trans ?_
  have hm : Measurable G := envelope_meas hf
  rw [lintegral_lintegral_swap (f := fun u t => G (u,t)) hm.aemeasurable]
  exact (lintegral_mono (g := fun _ => M) hb).trans_eq (by rw [lintegral_const,measure_univ,mul_one])

def Dominated4 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (F : ℕ → Ω → ℝ) :=
  ∃ g : Ω → ℝ, Integrable g P ∧ ∀ᵐ u ∂P, ∀ n, F n u ^4 ≤ g u

lemma dominated4_of_envelope {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F : ℕ → Ω → ℝ}
    (hm : ∀ n, Measurable (F n)) (hb : (∫⁻ u, envelope F u ∂P) ≠ ∞) :
    Dominated4 P F := by
  have hx := envelope_meas hm
  refine ⟨fun u => (envelope F u).toReal,integrable_toReal_of_lintegral_ne_top hx.aemeasurable hb,?_⟩
  filter_upwards [ae_lt_top hx hb] with u hu
  intro n
  have h : ENNReal.ofReal (F n u ^4) ≤ envelope F u :=
    le_iSup (fun k => ENNReal.ofReal (F k u ^4)) n
  simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ F n u ^4)] using
    ENNReal.toReal_mono hu.ne h

/-! Integrals on rectangles and the unit square. -/

def windowLaw (a : ℝ) := (volume : Measure ℝ).restrict (Icc a (a+1))
local instance window_prob (a : ℝ) : IsProbabilityMeasure (windowLaw a) :=
  ⟨by simp [windowLaw,Real.volume_Icc]⟩

def areaLaw (p : Site) := (windowLaw p.1).prod (windowLaw p.2)
local instance area_prob (p : Site) : IsProbabilityMeasure (areaLaw p) := by
  unfold areaLaw
  infer_instance

def area (a b c d : ℝ) (f : Plane → ℝ) :=
  ∫ s in Icc a c, ∫ t in Icc b d, f (xy s t)

lemma rectangle_integrable {F : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry F))
    (a b c d : ℝ) :
    Integrable (Function.uncurry F)
      ((volume.restrict (Icc a c)).prod (volume.restrict (Icc b d))) := by
  rw [Measure.prod_restrict]
  exact hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

lemma param_cont {F : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry F)) (a b : ℝ) :
    Continuous (fun t => ∫ s in Icc a b, F t s) := by
  exact continuous_parametric_integral_of_continuous (μ := volume) hf isCompact_Icc

lemma area_cont {f : Plane → ℝ} (hf : Continuous f) (b d : ℝ) :
    Continuous (fun s => ∫ t in Icc b d, f (xy s t)) :=
  param_cont (F := fun s t => f (xy s t)) (hf.comp xy_cd.continuous) _ _

lemma area_swap {f : Plane → ℝ} (hf : Continuous f) (a b c d : ℝ) :
    area a b c d f = ∫ t in Icc b d, ∫ s in Icc a c, f (xy s t) :=
  integral_integral_swap (f := fun s t => f (xy s t))
    (rectangle_integrable (F := fun s t => f (xy s t)) (hf.comp xy_cd.continuous) _ _ _ _)

lemma area_measure {f : Plane → ℝ} (hf : Continuous f) (p : Site) :
    area p.1 p.2 (p.1+1) (p.2+1) f =
      ∫ t : ℝ × ℝ, f (xy t.1 t.2) ∂areaLaw p :=
  (integral_prod _ (rectangle_integrable (F := fun s t => f (xy s t))
    (hf.comp xy_cd.continuous) _ _ _ _)).symm

lemma area_integrable {f : Plane → ℝ} (hf : Continuous f) (p : Site) :
    Integrable (fun t : ℝ × ℝ => f (xy t.1 t.2)) (areaLaw p) :=
  rectangle_integrable (F := fun s t => f (xy s t)) (hf.comp xy_cd.continuous) _ _ _ _

lemma area_hcut {f : Plane → ℝ} (hf : Continuous f) {a m c : ℝ}
    (ha : a ≤ m) (hc : m ≤ c) (b d : ℝ) :
    area a b c d f = area a b m d f + area m b c d f := by
  simp only [area,integral_Icc_eq_integral_Ioc]
  have h := area_cont hf b d
  simp only [integral_Icc_eq_integral_Ioc] at h
  rw [← intervalIntegral.integral_of_le ha,← intervalIntegral.integral_of_le hc,
    ← intervalIntegral.integral_of_le (ha.trans hc)]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable _ _) (h.intervalIntegrable _ _)).symm

lemma area_vcut {f : Plane → ℝ} (hf : Continuous f) {b m d : ℝ}
    (hb : b ≤ m) (hd : m ≤ d) (a c : ℝ) :
    area a b c d f = area a b c m f + area a m c d f := by
  rw [area_swap hf,area_swap hf,area_swap hf]
  have h := param_cont (F := fun t s => f (xy s t)) (hf.comp yx_cd.continuous) a c
  rw [integral_Icc_eq_integral_Ioc (x := b) (y := d),
    integral_Icc_eq_integral_Ioc (x := b) (y := m),
    integral_Icc_eq_integral_Ioc (x := m) (y := d),
    ← intervalIntegral.integral_of_le hb,← intervalIntegral.integral_of_le hd,
    ← intervalIntegral.integral_of_le (hb.trans hd)]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable _ _) (h.intervalIntegrable _ _)).symm

lemma area_mono {f g : Plane → ℝ} (hf : Continuous f) (hg : Continuous g)
    {a b c d : ℝ} (h : ∀ x ∈ box a b c d, f x ≤ g x) :
    area a b c d f ≤ area a b c d g := by
  refine setIntegral_mono_on (area_cont hf b d).integrableOn_Icc
    (area_cont hg b d).integrableOn_Icc measurableSet_Icc fun s hs => ?_
  have hc : Continuous (fun t => xy s t) := (col_iso s).continuous
  exact setIntegral_mono_on (hf.comp hc).integrableOn_Icc (hg.comp hc).integrableOn_Icc
    measurableSet_Icc fun t ht => h _ ⟨hs,ht⟩

lemma area_add {f g : Plane → ℝ} (hf : Continuous f) (hg : Continuous g) (a b c d : ℝ) :
    area a b c d (fun x => f x + g x) = area a b c d f + area a b c d g := by
  have h (s : ℝ) : (∫ t in Icc b d, f (xy s t) + g (xy s t)) =
      (∫ t in Icc b d, f (xy s t)) + ∫ t in Icc b d, g (xy s t) :=
    integral_add (hf.comp (col_iso s).continuous).integrableOn_Icc
      (hg.comp (col_iso s).continuous).integrableOn_Icc
  simp only [area,h]
  exact integral_add (area_cont hf b d).integrableOn_Icc (area_cont hg b d).integrableOn_Icc

lemma area_const (f : Plane → ℝ) (a b c d r : ℝ) :
    area a b c d (fun x => r * f x) = r * area a b c d f := by
  simp only [area,integral_const_mul]

lemma xy_norm (s t : ℝ) : ‖xy s t‖^2 = s^2+t^2 := by
  rw [← dist_zero_right,dist_sq]
  change (s-0)^2+(t-0)^2 = _
  simp

lemma norm_ex : ‖ex‖^2 = 1 := by simp [ex,xy_norm]
lemma norm_ey : ‖ey‖^2 = 1 := by simp [ey,xy_norm]

lemma part_cont (u : Wave) (v : Plane) : Continuous (part u v) :=
  (part_smooth u v 0).continuous

lemma grad_cont (u : Wave) : Continuous (grad u) :=
  xy_cd.continuous.comp ((part_cont u ex).prodMk (part_cont u ey))

lemma grad_sq (u : Wave) (x : Plane) : ‖grad u x‖^2 = (part u ex x)^2 + (part u ey x)^2 :=
  xy_norm _ _

lemma grad_le (u : Wave) (x : Plane) : ‖grad u x‖ ≤ |part u ex x| + |part u ey x| := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [grad_sq]
  nlinarith [sq_abs (part u ex x),sq_abs (part u ey x),
    mul_nonneg (abs_nonneg (part u ex x)) (abs_nonneg (part u ey x))]

def Axis (φ : ℝ → ℝ → Plane) (v : Plane) : Prop :=
  (φ = xy ∧ v = ex) ∨ (φ = yx ∧ v = ey)

lemma axis_x : Axis xy ex := .inl ⟨rfl,rfl⟩
lemma axis_y : Axis yx ey := .inr ⟨rfl,rfl⟩

def track (φ : ℝ → ℝ → Plane) (t : ℝ) (s : ℝ) := φ s t

section
variable {φ : ℝ → ℝ → Plane} {v : Plane}

lemma Axis.unit (h : Axis φ v) : ‖v‖^2 = 1 := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact norm_ex
  · exact norm_ey

lemma Axis.frame (h : Axis φ v) : Frame φ := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact xy_frame
  · exact yx_frame

lemma Axis.cont (h : Axis φ v) : Continuous (Function.uncurry φ) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact xy_cd.continuous
  · exact yx_cd.continuous

lemma Axis.iso (h : Axis φ v) (t : ℝ) : Isometry (track φ t) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact row_iso t
  · exact col_iso t

lemma Axis.smooth (h : Axis φ v) (t : ℝ) (k : ℕ) : ContDiff ℝ k (track φ t) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact row_smooth _ _
  · exact col_smooth _ _

lemma Axis.track_der (h : Axis φ v) (t s : ℝ) : HasDerivAt (track φ t) v s := by
  have he : track φ t = fun r => φ 0 t + r • v := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> funext r <;> ext i <;> fin_cases i <;>
      simp [track,yx,xy,ex,ey]
  rw [he]
  simpa only [one_smul] using ((hasDerivAt_id' s).smul_const v).const_add (φ 0 t)

lemma Axis.diff (h : Axis φ v) {f : Plane → ℝ} (hf : Differentiable ℝ f) (t s : ℝ) :
    HasDerivAt (fun r => f (φ r t)) (fderiv ℝ f (φ s t) v) s :=
  (hf _).hasFDerivAt.comp_hasDerivAt s (h.track_der t s)

lemma Axis.onLine (h : Axis φ v) (t : ℝ) (u : Wave) (s : ℝ) :
    deriv (ray (track φ t) u) s = part u v (φ s t) :=
  (h.diff (wave_diff u) t s).deriv

lemma Axis.edge (h : Axis φ v) (u : Wave) (s t : ℝ) :
    edgeValue φ s u t = readWave (φ s t) u * part u v (φ s t) :=
  congrArg (readWave (φ s t) u * ·) (h.onLine t u s)

end

def sectionMass (e : ℝ) (v : Plane) (u : Wave) (x : Plane) :=
  moll e (readWave x u) * |part u v x|

def slab (e : ℝ) (u : Wave) (x : Plane) := moll e (readWave x u) * ‖grad u x‖

lemma section_cont (e : ℝ) (v : Plane) (u : Wave) : Continuous (sectionMass e v u) :=
  ((moll_cont e).comp u.val.continuous).mul (part_cont u v).abs

lemma section_meas (e : ℝ) (v : Plane) :
    Measurable (fun p : Wave × Plane => sectionMass e v p.1 p.2) := by
  have h : Measurable (fun p : Wave × Plane => part p.1 v p.2) := by
    simp_rw [← jet_one]
    exact jet_comp (J := jet 1) jet_joint (U := fun p : Wave × Plane => p.1)
      (X := fun p => p.2) (V := fun _ => v) measurable_fst measurable_snd measurable_const
  unfold sectionMass
  exact ((moll_cont e).measurable.fun_comp read_joint).mul h.abs

lemma section_integral_meas {φ : ℝ → ℝ → Plane} (h : Continuous (Function.uncurry φ))
    {f : Wave → Plane → ℝ} (hf : Measurable (fun p : Wave × Plane => f p.1 p.2))
    (a : ℝ) : Measurable (Function.uncurry
      (fun u t => ∫ s in Icc a (a+1), f u (φ s t))) := by
  let G := fun (p : Wave × ℝ) s => f p.1 (φ s p.2)
  have hg : Measurable (Function.uncurry G) :=
    hf.fun_comp (show Measurable (fun p : (Wave × ℝ) × ℝ => (p.1.1,φ p.2 p.1.2)) from
      (measurable_fst.comp measurable_fst).prodMk
        (h.measurable.fun_comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
  exact hg.stronglyMeasurable.integral_prod_right.measurable

lemma slab_cont (e : ℝ) (u : Wave) : Continuous (slab e u) :=
  ((moll_cont e).comp u.val.continuous).mul (grad_cont u).norm

def axisArea (φ : ℝ → ℝ → Plane) (a b c d : ℝ) (F : Plane → ℝ) :=
  ∫ t in Icc b d, ∫ s in Icc a c, F (φ s t)

lemma axis_horizontal {F : Plane → ℝ} (h : Continuous F) (a b c d : ℝ) :
    axisArea xy a b c d F = area a b c d F := (area_swap h _ _ _ _).symm
lemma axis_vertical (F : Plane → ℝ) (a b c d : ℝ) :
    axisArea yx b a d c F = area a b c d F := rfl

lemma section_line {φ : ℝ → ℝ → Plane} {v : Plane} (h : Axis φ v)
    (u : Wave) (a c e t : ℝ) :
    (∫ s in Icc a c, sectionMass e v u (φ s t)) =
      strip (ray (track φ t) u) e a c := by
  simp only [strip,h.onLine t,sectionMass]
  rfl

lemma section_dominated {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    {φ : ℝ → ℝ → Plane} {v : Plane} (h : Axis φ v) (a b : ℝ) :
    Dominated4 μ (fun n u => axisArea φ a b (a+1) (b+1) (sectionMass (stepSize n) v u)) := by
  let F := fun n u t => ∫ s in Icc a (a+1), sectionMass (stepSize n) v u (φ s t)
  have hf (n : ℕ) : Measurable (Function.uncurry (F n)) :=
    section_integral_meas h.cont (f := sectionMass (stepSize n) v) (section_meas _ _) a
  have hc (n : ℕ) (u : Wave) : Continuous (F n u) :=
    param_cont (F := fun t s => sectionMass (stepSize n) v u (φ s t))
      ((section_cont _ _ u).comp (h.cont.comp continuous_swap)) _ _
  have hb (t : ℝ) : (∫⁻ u, envelope (fun n u => F n u t) u ∂μ) ≤
      ENNReal.ofReal (crossingBound 2) := by
    simp only [F,section_line h]
    exact strip_fourth hw (h.iso t) (h.smooth t) h.unit (h.onLine t) a
  refine dominated4_of_envelope (fun n =>
    (hf n).stronglyMeasurable.integral_prod_right.measurable) ?_
  exact ((average_envelope (ν := windowLaw b) hf
    (fun n u => (hc n u).integrableOn_Icc) (fun n u => ((hc n u).pow 4).integrableOn_Icc) hb).trans_lt
      ENNReal.ofReal_lt_top).ne

def workTerm (u : Wave) (v x : Plane) :=
  part u v x ^2 + readWave x u * jet 2 x v u

lemma work_cont (u : Wave) (v : Plane) : Continuous (workTerm u v) :=
  ((part_cont u v).pow 2).add (u.val.continuous.mul (continuous_jet_two u v))

lemma edge_cont' {φ : ℝ → ℝ → Plane} {v : Plane} (h : Axis φ v)
    (s : ℝ) (u : Wave) : Continuous (edgeValue φ s u) := by
  have hp : Continuous (fun t => φ s t) := h.cont.comp (continuous_const.prodMk continuous_id)
  change Continuous (fun t => edgeValue φ s u t)
  simp_rw [h.edge]
  exact (u.val.continuous.comp hp).mul ((part_cont u v).comp hp)

lemma axis_green {φ : ℝ → ℝ → Plane} {v : Plane} (h : Axis φ v)
    (u : Wave) {a b c d : ℝ} (ha : a ≤ c) (hb : b ≤ d) :
    axisArea φ a b c d (workTerm u v) = outflow φ a b c d u := by
  have he (t : ℝ) : (∫ s in Icc a c, workTerm u v (φ s t)) =
      edgeValue φ c u t - edgeValue φ a u t := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ha]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => edgeValue φ s u t) (fun s _ => ?_)
      (((work_cont u v).comp (h.iso t).continuous).intervalIntegrable _ _)
    have hf := h.diff (wave_diff u) t s
    have hg := h.diff ((part_smooth u v 1).differentiable (by simp)) t s
    simp only [h.edge,workTerm,jet_two,sq]
    exact hf.mul hg
  unfold axisArea outflow side
  simp_rw [he]
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hb,
    intervalIntegral.integral_sub ((edge_cont' h c u).intervalIntegrable _ _)
      ((edge_cont' h a u).intervalIntegrable _ _)]

def energy (u : Wave) (x : Plane) := ‖grad u x‖^2 - readWave x u ^2

lemma energy_cont (u : Wave) : Continuous (energy u) :=
  ((grad_cont u).norm.pow 2).sub (u.val.continuous.pow 2)

/-- After averaging over direction, the quadratic subtraction is the
divergence of the field times its gradient. Integrating in each axis
separately identifies it with the same flux used in the block estimate. -/
lemma cell_green {u : Wave} (hu : Helmholtz u) (p : Site) :
    area p.1 p.2 (p.1+1) (p.2+1) (energy u) = flow p u := by
  have he : energy u = fun x => workTerm u ex x + workTerm u ey x := by
    funext x
    rw [energy,grad_sq,workTerm,workTerm]
    linarith only [congrArg (readWave x u * ·) (hu x)]
  rw [he,area_add (work_cont u ex) (work_cont u ey),
    ← axis_horizontal (work_cont u ex),← axis_vertical (workTerm u ey),
    axis_green axis_x u (by linarith) (by linarith),axis_green axis_y u (by linarith) (by linarith)]
  rfl

def slabCell (p : Site) (n : ℕ) (u : Wave) :=
  area p.1 p.2 (p.1+1) (p.2+1) (slab (stepSize n) u)

lemma slab_dominated {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ) (p : Site) :
    Dominated4 μ (slabCell p) := by
  obtain ⟨A,hA,ha⟩ := section_dominated hw axis_x p.1 p.2
  obtain ⟨B,hB,hb⟩ := section_dominated hw axis_y p.2 p.1
  refine ⟨fun u => 8 * (A u + B u),(hA.add hB).const_mul _,?_⟩
  filter_upwards [ha,hb] with u hu hv
  intro n
  have hs := hu n
  have ht := hv n
  rw [axis_horizontal (section_cont _ _ _)] at hs
  rw [axis_vertical] at ht
  have hn : 0 ≤ slabCell p n u := integral_nonneg fun _ => integral_nonneg fun _ =>
    mul_nonneg (moll_nn _ _) (norm_nonneg _)
  have h := area_mono (slab_cont (stepSize n) u)
    ((section_cont (stepSize n) ex u).add (section_cont (stepSize n) ey u))
    (a := p.1) (b := p.2) (c := p.1+1) (d := p.2+1) (fun x _ => by
      simp only [Pi.add_apply,sectionMass,slab,← mul_add]
      exact mul_le_mul_of_nonneg_left (grad_le u x) (moll_nn _ _))
  change slabCell p n u ≤ area _ _ _ _ (fun x => sectionMass _ ex u x + sectionMass _ ey u x) at h
  rw [area_add (section_cont _ _ _) (section_cont _ _ _)] at h
  exact (pow_le_pow_left₀ hn h 4).trans ((add_pow4 _ _).trans
    (mul_le_mul_of_nonneg_left (add_le_add hs ht) (by norm_num)))

/-! Integrate the pair test over a cell and an independent direction. -/

abbrev SamplePt := (ℝ × ℝ) × ℝ

def position (z : SamplePt) := xy z.1.1 z.1.2
def direction (t : ℝ) := Real.sqrt 2 • xy (Real.cos t) (Real.sin t)
def sampleLaw (p : Site) := (areaLaw p).prod uniformAngle

local instance sample_prob (p : Site) : IsProbabilityMeasure (sampleLaw p) := by
  unfold sampleLaw
  infer_instance

lemma position_cont : Continuous position := xy_cd.continuous.comp continuous_fst
lemma direction_cont : Continuous direction :=
  (continuous_const (y := Real.sqrt 2)).fun_smul
    (xy_cd.continuous.comp (Real.continuous_cos.prodMk Real.continuous_sin))

lemma norm_dir (t : ℝ) : ‖direction t‖^2 = 2 := by
  exact double_unit (by rw [xy_norm,add_comm,Real.sin_sq_add_cos_sq])

lemma dir_jet (u : Wave) (x : Plane) (t : ℝ) :
    jet 1 x (direction t) u = Real.sqrt 2 * dotAngle (grad u x) t := by
  rw [direction,jet_scaled]
  congr 1
  have he : xy (Real.cos t) (Real.sin t) = Real.cos t • ex + Real.sin t • ey := by
    ext i
    fin_cases i <;> simp [xy,ex,ey]
  rw [he,part,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  change Real.cos t * part u ex x + Real.sin t * part u ey x =
    part u ex x * Real.cos t + part u ey x * Real.sin t
  ring

def dirConstant := Real.sqrt 2 * avgCos
lemma dir_pos : 0 < dirConstant := mul_pos (by positivity) avgCos_pos

lemma jet_angle (u : Wave) (x : Plane) :
    (∫ t, |jet 1 x (direction t) u| ∂uniformAngle) = dirConstant * ‖grad u x‖ ∧
    (∫ t, jet 1 x (direction t) u ^2 ∂uniformAngle) = ‖grad u x‖^2 := by
  simp only [dir_jet,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt
    (show (0:ℝ) ≤ 2 by norm_num),integral_const_mul,dot_abs,dot_sq,dirConstant]
  constructor <;> ring

lemma angle_test (e : ℝ) (u : Wave) (x : Plane) :
    (∫ t, atJet e x (direction t) u ∂uniformAngle) =
      dirConstant * slab e u x - 2*pZero^2 - pZero^2 * energy u x := by
  have hc : Continuous (fun t => jet 1 x (direction t) u) := by
    simp_rw [dir_jet]
    exact continuous_const.mul (dot_cont _)
  have h1 := (angle_int hc.abs).const_mul (moll e (readWave x u))
  have h2 := (angle_int (hc.fun_pow 2)).sub' (integrable_const (readWave x u ^2))
  unfold atJet localTest
  rw [integral_sub (h1.sub' (integrable_const _)) (h2.const_mul _),
    integral_sub h1 (integrable_const _),integral_const_mul (moll e (readWave x u)),
    integral_const_mul (pZero^2),integral_sub (angle_int (hc.fun_pow 2)) (integrable_const _),integral_const,integral_const,
    probReal_univ,one_smul,one_smul,(jet_angle u x).1,(jet_angle u x).2]
  unfold slab energy
  ring

def rawPoint (n : ℕ) (u : Wave) (z : SamplePt) :=
  atJet (stepSize n) (position z) (direction z.2) u

def raw (p : Site) (n : ℕ) (u : Wave) := ∫ z, rawPoint n u z ∂sampleLaw p

lemma value_pair_meas : Measurable (fun p : Wave × SamplePt =>
    (readWave (position p.2) p.1, jet 1 (position p.2) (direction p.2.2) p.1)) :=
  (read_joint.fun_comp (measurable_fst.prodMk (position_cont.measurable.fun_comp measurable_snd))).prodMk
    (jet_comp (J := jet 1) jet_joint (U := fun p : Wave × SamplePt => p.1)
      (X := fun p => position p.2) (V := fun p => direction p.2.2) measurable_fst
      (position_cont.measurable.fun_comp measurable_snd)
      (direction_cont.measurable.fun_comp (measurable_snd.comp measurable_snd)))

lemma point_meas {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {f g : A → B → ℝ} {H : ℝ → ℝ → ℝ} (hc : Continuous (Function.uncurry H))
    (h : Measurable (fun p : A × B => (f p.1 p.2, g p.1 p.2))) :
    Measurable (Function.uncurry (fun u z => H (f u z) (g u z))) :=
  hc.measurable.fun_comp h

lemma rawPoint_meas (n : ℕ) : Measurable (Function.uncurry (rawPoint n)) := by
  unfold rawPoint atJet
  exact point_meas (f := fun u z => readWave (position z) u)
    (g := fun u z => jet 1 (position z) (direction z.2) u) (test_cont _) value_pair_meas

lemma raw_meas (p : Site) (n : ℕ) : Measurable (raw p n) :=
  (rawPoint_meas n).stronglyMeasurable.integral_prod_right.measurable

lemma rawPoint_cont (n : ℕ) (u : Wave) : Continuous (rawPoint n u) := by
  have hp : Continuous (fun z : SamplePt => jet 1 (position z) (direction z.2) u) := by
    simp_rw [dir_jet]
    have hg := (grad_cont u).comp position_cont
    have hc (i : Fin 2) : Continuous (fun z => grad u (position z) i) :=
      (PiLp.continuous_apply 2 _ i).comp hg
    unfold dotAngle
    exact continuous_const.mul (((hc 0).mul (Real.continuous_cos.comp continuous_snd)).add
      ((hc 1).mul (Real.continuous_sin.comp continuous_snd)))
  exact (test_cont _).comp ((u.val.continuous.comp position_cont).prodMk hp)

lemma sample_integrable {F : SamplePt → ℝ} (hf : Continuous F) (p : Site) :
    Integrable F (sampleLaw p) := by
  unfold sampleLaw areaLaw windowLaw uniformAngle
  rw [Measure.prod_restrict,Measure.prod_smul_right,Measure.prod_restrict]
  exact ((hf.continuousOn.integrableOn_compact ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)).mono_set
    (prod_mono (Subset.rfl) Ioc_subset_Icc_self)).smul_measure
      (ENNReal.inv_ne_top.mpr (by positivity))

lemma raw_eq {u : Wave} (h : Helmholtz u) (p : Site) (n : ℕ) :
    raw p n u = dirConstant * slabCell p n u - 2*pZero^2 - pZero^2 * flow p u := by
  rw [raw,sampleLaw,integral_prod _ (sample_integrable (rawPoint_cont _ _) p)]
  change (∫ z : ℝ × ℝ, ∫ t, atJet (stepSize n) (xy z.1 z.2) (direction t) u
    ∂uniformAngle ∂areaLaw p) = _
  have hi := area_integrable (slab_cont (stepSize n) u) p
  have hj := area_integrable (energy_cont u) p
  simp_rw [angle_test]
  rw [integral_sub ((hi.const_mul _).sub' (integrable_const _)) (hj.const_mul _),
    integral_sub (hi.const_mul _) (integrable_const _),integral_const_mul dirConstant,
    integral_const_mul (pZero^2),integral_const,probReal_univ,one_smul,← area_measure (slab_cont (stepSize n) u),
    ← area_measure (energy_cont u),cell_green h]
  rfl

lemma sample_good (p : Site) : ∀ᵐ z ∂sampleLaw p, position z ∈ squareAt p := by
  have h (a : ℝ) : ∀ᵐ t ∂windowLaw a, t ∈ Icc a (a+1) := ae_restrict_mem measurableSet_Icc
  have h1 : ∀ᵐ z ∂areaLaw p, z.1 ∈ Icc (p.1:ℝ) (p.1+1) :=
    Measure.quasiMeasurePreserving_fst.ae (h p.1)
  have h2 : ∀ᵐ z ∂areaLaw p, z.2 ∈ Icc (p.2:ℝ) (p.2+1) :=
    Measure.quasiMeasurePreserving_snd.ae (h p.2)
  exact Measure.quasiMeasurePreserving_fst.ae (h1.and h2)

lemma transport_pair {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    {T : Type*} [MeasurableSpace T] (ν : Measure T) [IsProbabilityMeasure ν]
    {z : T → SamplePt} (hz : Measurable z) :
    (μ.prod ν).map (fun p => (readWave (position (z p.2)) p.1,
      jet 1 (position (z p.2)) (direction (z p.2).2) p.1)) = standard.prod standard := by
  let g := fun t u => (readWave (position (z t)) u,jet 1 (position (z t)) (direction (z t).2) u)
  have hm : Measurable (fun p : Wave × T => g p.2 p.1) :=
    value_pair_meas.fun_comp (measurable_fst.prodMk (hz.fun_comp measurable_snd))
  ext s hs
  rw [Measure.map_apply hm hs,Measure.prod_apply_symm (hm hs)]
  have h (t : T) : μ ((g t) ⁻¹' s) = (standard.prod standard) s := by
    have h' := value_jet hw (position (z t)) (norm_dir (z t).2)
    rw [← h',Measure.map_apply ((read_meas _).prodMk (jet_meas _ _)) hs]
  change (∫⁻ t, μ (g t ⁻¹' s) ∂ν) = _
  simp only [h,lintegral_const,measure_univ,mul_one]

lemma std_moment (k : ℕ) : Integrable (fun z : ℝ => |z|^k) standard := by
  have h : MemLp id (↑k) standard := IsGaussian.hasGaussianLaw_id.memLp (by simp)
  simpa only [id_eq,Real.norm_eq_abs] using h.integrable_norm_pow'

lemma sub_four_int {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {f g : Ω → ℝ}
    (hm : Measurable f) (hn : Measurable g) (hf : Integrable (fun z => f z ^4) ν)
    (hg : Integrable (fun z => g z ^4) ν) :
    Integrable (fun z => (f z - g z)^4) ν :=
  (fourth_sub (μ := ν) hm.aestronglyMeasurable hn.aestronglyMeasurable
    ⟨hf,le_rfl⟩ ⟨hg,le_rfl⟩).1

lemma moll_four_int {e : ℝ} (he : 0 < e) :
    Integrable (fun z : ℝ × ℝ => (moll e z.1 * |z.2|)^4) (standard.prod standard) := by
  have hm : Measurable (fun z : ℝ × ℝ => moll e z.1 * |z.2|) :=
    ((moll_cont e).measurable.fun_comp measurable_fst).mul measurable_snd.abs
  refine (((std_moment 4).comp_snd standard).const_mul ((1/e)^4)).mono'
    (hm.pow_const (4:ℕ)).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  change ‖(moll e z.1 * |z.2|)^4‖ ≤ (1/e)^4 * |z.2|^4
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (moll e z.1 * |z.2|)^4),mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (moll_nn _ _) (moll_le he _) 4)
    (by positivity)

lemma std_square_four : Integrable (fun z : ℝ => (z^2)^4) standard := by
  refine (std_moment 8).congr (Eventually.of_forall fun t => ?_)
  change |t|^8 = (t^2)^4
  rw [show (8:ℕ) = 2*4 by rfl,pow_mul,sq_abs]

lemma coord_square_meas (c : ℝ) :
    Measurable (fun z : ℝ × ℝ => c * (z.2^2-z.1^2)) :=
  measurable_const.mul ((measurable_snd.pow_const (2:ℕ)).sub (measurable_fst.pow_const (2:ℕ)))

lemma scale_four_integrable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {X : Ω → ℝ} (c : ℝ) (h : Integrable (fun z => X z ^4) ν) :
    Integrable (fun z => (c * X z)^4) ν := by
  simp only [mul_pow]
  exact h.const_mul (c^4)

lemma tilt_four_aux {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : Integrable (fun z : ℝ => (z^2)^4) ν) (c : ℝ) :
    Integrable (fun z : ℝ × ℝ => (c * (z.2^2-z.1^2))^4) (ν.prod ν) := by
  have hs : Measurable (fun z : ℝ × ℝ => z.2^2) := measurable_snd.pow_const (2:ℕ)
  have ht : Measurable (fun z : ℝ × ℝ => z.1^2) := measurable_fst.pow_const (2:ℕ)
  have hi := sub_four_int (ν := ν.prod ν) hs ht (h.comp_snd ν) (h.comp_fst ν)
  exact scale_four_integrable (X := fun z : ℝ × ℝ => z.2^2-z.1^2) c hi

lemma pair_four_int {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {X Y : Ω → ℝ} (c : ℝ) (mx : Measurable X) (my : Measurable Y)
    (hx : Integrable (fun z => X z ^4) ν) (hy : Integrable (fun z => Y z ^4) ν) :
    Integrable (fun z => (X z - c - Y z)^4) ν := by
  have h1 := sub_four_int mx (measurable_const (a := c)) hx (integrable_const _)
  exact sub_four_int (mx.sub measurable_const) my h1 hy

lemma pair_test_int {e : ℝ} (he : 0 < e) (c : ℝ) :
    Integrable (fun z : ℝ × ℝ => (moll e z.1 * |z.2| - 2*c - c*(z.2^2-z.1^2))^4)
      (standard.prod standard) := by
  have hm : Measurable (fun z : ℝ × ℝ => moll e z.1 * |z.2|) :=
    ((moll_cont e).measurable.fun_comp measurable_fst).mul measurable_snd.abs
  exact pair_four_int (ν := standard.prod standard) (2*c) hm (coord_square_meas c)
    (moll_four_int he) (tilt_four_aux std_square_four c)

lemma pair_integrable {e : ℝ} (he : 0 < e) :
    Integrable (fun z : ℝ × ℝ => localTest e z.1 z.2 ^4) (standard.prod standard) :=
  pair_test_int he (pZero^2)

lemma raw_fourth {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    {T : Type*} [MeasurableSpace T] (ν : Measure T) [IsProbabilityMeasure ν]
    {z : T → SamplePt} (hz : Measurable z) (n : ℕ) :
    fourth (μ.prod ν) (fun p => rawPoint n p.1 (z p.2))
      (∫ z : ℝ × ℝ, localTest (stepSize n) z.1 z.2 ^4 ∂standard.prod standard) := by
  let G := fun p : Wave × T => (readWave (position (z p.2)) p.1,
      jet 1 (position (z p.2)) (direction (z p.2).2) p.1)
  have hm : Measurable G :=
    value_pair_meas.fun_comp (measurable_fst.prodMk (hz.fun_comp measurable_snd))
  have he : (μ.prod ν).map G = standard.prod standard := transport_pair hw ν hz
  rw [← he]
  have hi : Integrable (fun r : ℝ × ℝ => localTest (stepSize n) r.1 r.2 ^4)
      ((μ.prod ν).map G) := by rw [he]; exact pair_integrable (step_pos n)
  exact ⟨hi.comp_measurable hm,(integral_map hm.aemeasurable hi.aestronglyMeasurable).symm.le⟩

lemma power_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hm : Measurable X) (hi : Integrable (fun ω => X ω ^4) P) :
    Integrable X P := by
  refine ((integrable_const 1).add hi).mono' hm.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs]
  change |X u| ≤ 1+X u^4
  nlinarith [sq_abs (X u),sq_nonneg (|X u|-1),sq_nonneg ((X u)^2-1)]

def pairAt (u : Wave) (z : SamplePt) :=
  (readWave (position z) u,jet 1 (position z) (direction z.2) u)

lemma sample_mean {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    (p : Site) {f : ℝ × ℝ → ℝ} (hi : Integrable f (standard.prod standard)) :
    (∫ u, ∫ z, f (pairAt u z) ∂sampleLaw p ∂μ) = ∫ r, f r ∂standard.prod standard := by
  have he : (μ.prod (sampleLaw p)).map (Function.uncurry pairAt) = standard.prod standard :=
    transport_pair hw _ measurable_id
  rw [← he] at hi ⊢
  have hm : Measurable (Function.uncurry pairAt) := value_pair_meas
  rw [integral_map hm.aemeasurable hi.aestronglyMeasurable]
  exact (integral_prod _ (hi.comp_measurable hm)).symm

lemma raw_mean {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    (p : Site) (n : ℕ) :
    (∫ u, raw p n u ∂μ) = pairMean (localTest (stepSize n)) 0 0 0 := by
  have he : ∀ z, mix 0 0 z = z := by simp [mix,sigmaN]
  simp only [pairMean,he]
  exact sample_mean hw p (f := Function.uncurry (localTest (stepSize n)))
    (power_integrable (test_cont _).measurable (pair_integrable (step_pos n)))

lemma flow_mean {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ) (p : Site) :
    (∫ u, flow p u ∂μ) = 0 := by
  let f := fun r : ℝ × ℝ => r.2^2-r.1^2
  have hi : Integrable (fun x : ℝ => x^2) standard :=
    IsGaussian.memLp_two_id.integrable_sq
  have he := sample_mean hw p (f := f) ((hi.comp_snd standard).sub (hi.comp_fst standard))
  have hz : (∫ r, f r ∂standard.prod standard) = 0 := by
    unfold f
    rw [integral_sub (hi.comp_snd standard) (hi.comp_fst standard),
      integral_fun_snd (fun t : ℝ => t^2),integral_fun_fst (fun t : ℝ => t^2),sub_self]
  refine Eq.trans (integral_congr_ae ?_) (he.trans hz)
  filter_upwards [helmholtz_ae hw] with u hu
  have hc : Continuous (fun z => jet 1 (position z) (direction z.2) u) := by
    simp_rw [dir_jet]
    have hg := (grad_cont u).comp position_cont
    have h (i : Fin 2) : Continuous (fun z => grad u (position z) i) :=
      (PiLp.continuous_apply 2 _ i).comp hg
    unfold dotAngle
    exact continuous_const.mul (((h 0).mul (Real.continuous_cos.comp continuous_snd)).add
      ((h 1).mul (Real.continuous_sin.comp continuous_snd)))
  have hint : Integrable (fun z => f (pairAt u z)) (sampleLaw p) :=
    sample_integrable ((hc.pow 2).sub ((u.val.continuous.comp position_cont).pow 2)) _
  rw [← cell_green hu,area_measure (energy_cont u),sampleLaw,integral_prod _ hint]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  let x := xy z.1 z.2
  change energy u x = ∫ t, jet 1 x (direction t) u ^2 - readWave x u ^2 ∂uniformAngle
  have h : Continuous (fun t => jet 1 x (direction t) u) := by
    simp_rw [dir_jet]
    exact continuous_const.mul (dot_cont _)
  rw [integral_sub (angle_int (h.fun_pow 2)) (integrable_const _),
    (jet_angle u x).2,integral_const,probReal_univ,one_smul]
  rfl

lemma independent_four {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ν : Fin 4 → Measure T)
    [∀ i, IsProbabilityMeasure (ν i)] {G : Ω → T → ℝ}
    (hm : Measurable (Function.uncurry G)) {A B : ℝ}
    (hi : ∀ i : Fin 4, fourth (μ.prod (Measure.pi ν)) (fun w => G w.1 (w.2 i)) A)
    (hb : ∀ᵐ z ∂Measure.pi ν, (∫ u, ∏ i, G u (z i) ∂μ) ≤ B) :
    (∫ u, ∏ i, ∫ t, G u t ∂ν i ∂μ) ≤ B := by
  let Q := Measure.pi ν
  let X := fun i (w : Ω × (Fin 4 → T)) => G w.1 (w.2 i)
  let F := fun (u : Ω) (z : Fin 4 → T) => ∏ i, G u (z i)
  have hX (i : Fin 4) : Measurable (X i) :=
    hm.fun_comp (measurable_fst.prodMk ((measurable_pi_apply i).fun_comp measurable_snd))
  have hf : Integrable (Function.uncurry F) (μ.prod Q) := by
    simp only [F,Fin.prod_univ_four]
    exact four_integrable (X := X) (fun i => (hX i).aestronglyMeasurable) hi 0 1 2 3
  have he (u : Ω) : (∫ z, F u z ∂Q) = ∏ i, ∫ t, G u t ∂ν i :=
    integral_fintype_prod_eq_prod (μ := ν) (fun _ => G u)
  simp_rw [← he]
  rw [integral_integral_swap hf]
  exact (integral_mono_ae hf.integral_prod_right (integrable_const B) hb).trans_eq (by
    rw [integral_const,probReal_univ,one_smul])

lemma raw_four_bound {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    {a b c d : Site} (h : Spaced wide a b c d) :
    ∀ᶠ n in atTop, (∫ u, raw a n u * raw b n u * raw c n u * raw d n u ∂μ) ≤
      pointCost * nearest4 decay a b c d := by
  let p := ![a,b,c,d]
  let ν := fun i => sampleLaw (p i)
  let Q := Measure.pi ν
  have hQ : IsProbabilityMeasure Q := by unfold Q ν; infer_instance
  have hs : ∀ᵐ z ∂Q, ∀ i, position (z i) ∈ squareAt (p i) :=
    ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval ν i).ae (sample_good (p i))
  filter_upwards [four_jets hw h] with n hn
  have hb : ∀ᵐ z ∂Q, (∫ u, ∏ i, rawPoint n u (z i) ∂μ) ≤
      pointCost * nearest4 decay a b c d := by
    filter_upwards [hs] with z hz
    exact (le_abs_self _).trans (hn (fun i => position (z i))
      (fun i => direction (z i).2) hz (fun i => norm_dir _))
  have hp := independent_four (μ := μ) ν (rawPoint_meas n)
    (fun i => raw_fourth hw Q (measurable_pi_apply i) n) hb
  simp only [Fin.prod_univ_four] at hp
  exact hp

/-! Pass to the nodal measure under a fourth-power envelope. -/

def slabLimit (μ : Measure Wave) : Prop :=
  ∀ p : Site, ∀ᵐ u ∂μ, Tendsto (fun n => slabCell p n u) atTop (𝓝 (cell p u))

def limitValue (p : Site) (u : Wave) :=
  dirConstant * cell p u - 2*pZero^2 - pZero^2 * flow p u

lemma raw_limit {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    (hl : slabLimit μ) (p : Site) :
    ∀ᵐ u ∂μ, Tendsto (fun n => raw p n u) atTop (𝓝 (limitValue p u)) := by
  filter_upwards [helmholtz_ae hw,hl p] with u hu ht
  simp_rw [raw_eq hu]
  exact ((ht.const_mul _).sub_const _).sub_const _

lemma raw_dominated {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ) (p : Site) :
    Dominated4 μ (raw p) := by
  obtain ⟨G,hG,h⟩ := slab_dominated hw p
  let V := fun u => -2*pZero^2 - pZero^2 * flow p u
  have hv : Integrable (fun u => V u ^4) μ :=
    (fourth_sub aestronglyMeasurable_const (measurable_const.mul (flow_meas p)).aestronglyMeasurable
      (show fourth μ (fun _ => -2*pZero^2) _ from ⟨integrable_const _,le_rfl⟩)
      (fourth_mul (pZero^2) (flow_single hw p))).1
  refine ⟨fun u => 8 * (dirConstant^4*G u + V u ^4),((hG.const_mul _).add hv).const_mul _,?_⟩
  filter_upwards [h,helmholtz_ae hw] with u hu he
  intro n
  rw [raw_eq he,show dirConstant * slabCell p n u - 2*pZero^2 - pZero^2 * flow p u =
    dirConstant * slabCell p n u + V u by unfold V; ring]
  exact (add_pow4 _ _).trans (mul_le_mul_of_nonneg_left (add_le_add_left
    (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left (hu n) (by positivity)) _) (by norm_num))

lemma intensity_exact {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    (hl : slabLimit μ) : dirConstant * intensity μ = 2*pZero^2 := by
  let p : Site := (0,0)
  obtain ⟨G,hG,h⟩ := raw_dominated hw p
  have ht := tendsto_integral_of_dominated_convergence (fun u => 1+G u)
    (fun n => (raw_meas p n).aestronglyMeasurable) ((integrable_const _).add hG)
    (fun n => h.mono fun u hu => show ‖raw p n u‖ ≤ 1+G u by
      rw [Real.norm_eq_abs]
      nlinarith [hu n,sq_abs (raw p n u),sq_nonneg (|raw p n u|-1),sq_nonneg ((raw p n u)^2-1)])
    (raw_limit hw hl p)
  simp_rw [raw_mean hw] at ht
  have he := tendsto_nhds_unique ht mean_test_tendsto
  have hi : Integrable (cell p) μ := int_count (local_mean_wave hw) _ _ _ _
  have hj := power_integrable (flow_meas p) (flow_single hw p).1
  unfold limitValue at he
  rw [integral_sub ((hi.const_mul _).sub' (integrable_const _)) (hj.const_mul _),
    integral_sub (hi.const_mul _) (integrable_const _),integral_const_mul dirConstant,
    integral_const_mul (pZero^2),cell_intensity hw,flow_mean hw,integral_const,probReal_univ,one_smul,mul_zero,sub_zero,
    sub_eq_zero] at he
  exact he

lemma four_abs (x y z t : ℝ) :
    ‖x*y*z*t‖ ≤ x^4+y^4+(z^4+t^4) := by
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_mul]
  have h (a b : ℝ) : (|a| * |b|)^2 ≤ a^4 + b^4 := by
    rw [mul_pow,sq_abs,sq_abs]
    nlinarith only [sq_nonneg (a^2-b^2),sq_nonneg (a^2),sq_nonneg (b^2)]
  rw [mul_assoc (|x| * |y|)]
  nlinarith only [h x y,h z t,sq_nonneg (|x| * |y| - |z| * |t|),sq_nonneg (|x| * |y|),
    sq_nonneg (|z| * |t|)]

/-- Use an integrable sum of fourth-power envelopes for the four cells.
The signed four-point estimate survives the limit by dominated convergence. -/
lemma four_limit {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    (hl : slabLimit μ) {a b c d : Site} (hs : Spaced wide a b c d) :
    (∫ u, limitValue a u * limitValue b u * limitValue c u * limitValue d u ∂μ) ≤
      pointCost * nearest4 decay a b c d := by
  obtain ⟨A,hA,ha⟩ := raw_dominated hw a
  obtain ⟨B,hB,hb⟩ := raw_dominated hw b
  obtain ⟨C,hC,hc⟩ := raw_dominated hw c
  obtain ⟨D,hD,hd⟩ := raw_dominated hw d
  refine le_of_tendsto (tendsto_integral_of_dominated_convergence
    (fun u => A u + B u + (C u + D u))
    (fun n => ((((raw_meas a n).mul (raw_meas b n)).mul (raw_meas c n)).mul
      (raw_meas d n)).aestronglyMeasurable) ((hA.add hB).add (hC.add hD)) ?_ ?_)
    (raw_four_bound hw hs)
  · intro n
    filter_upwards [ha,hb,hc,hd] with u hu hv hw' hz
    exact (four_abs _ _ _ _).trans (add_le_add (add_le_add (hu n) (hv n))
      (add_le_add (hw' n) (hz n)))
  filter_upwards [raw_limit hw hl a,raw_limit hw hl b,raw_limit hw hl c,raw_limit hw hl d]
    with u hu hv hw' hz
  exact ((hu.mul hv).mul hw').mul hz

lemma correlation_of_slab {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    (hl : slabLimit μ) : Correlation μ := by
  have ht := intensity_exact hw hl
  have hp := dir_pos
  refine ⟨pZero^2/dirConstant,pointCost/dirConstant^4,wide,
    div_nonneg pointCost_nn (by positivity),by decide,?_⟩
  have h (p : Site) (u : Wave) :
      limitValue p u = dirConstant * residual μ (pZero^2/dirConstant) p u := by
    rw [limitValue,← ht,residual,atom]
    field_simp
  intro a b c d hs
  have hi := four_limit hw hl hs
  have he (u : Wave) : limitValue a u * limitValue b u * limitValue c u * limitValue d u =
      dirConstant^4 * (residual μ (pZero^2/dirConstant) a u * residual μ (pZero^2/dirConstant) b u *
      residual μ (pZero^2/dirConstant) c u * residual μ (pZero^2/dirConstant) d u) := by
    rw [h,h,h,h]
    ring
  simp_rw [he,integral_const_mul] at hi
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  exact hi

end

section

/-! Exclusion of critical zeros. On a mesh near a critical zero the
value is quadratically small and one independent derivative is small. -/

open Metric

def Clean (u : Wave) : Prop := ∀ z, readWave z u = 0 → 0 < ‖grad u z‖

def smallPair (x : Plane) (a b : ℝ) : Set Wave :=
  {u | |readWave x u| ≤ a ∧ |jet 1 x (Real.sqrt 2 • ex) u| ≤ b}

lemma smallPair_prob {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    (x : Plane) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    μ.real (smallPair x a b) ≤ 4*a*b := by
  let S := {x : ℝ | |x| ≤ a}
  let T := {x : ℝ | |x| ≤ b}
  have hm : MeasurableSet (S ×ˢ T) :=
    (measurableSet_le measurable_id.abs measurable_const).prod
      (measurableSet_le measurable_id.abs measurable_const)
  have he : μ (smallPair x a b) = (standard.prod standard) (S ×ˢ T) := by
    rw [← value_jet hw x (double_unit norm_ex),
      Measure.map_apply ((read_meas _).prodMk (jet_meas _ _)) hm]
    rfl
  rw [measureReal_def,he,Measure.prod_prod]
  have h := mul_le_mul' (std_interval ha) (std_interval hb)
  refine ((ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    h).trans_eq ?_)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity)]
  ring

def gridBad (M k : ℝ) (n : ℕ) :=
  ⋃ p ∈ meshSet n, smallPair (xy (gridPt M n p.1) (gridPt M n p.2))
    (4*k*pitch M n ^2) (4*k*pitch M n)

lemma bad_bound {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    {M k : ℝ} (hm : 0 < M) (hk : 0 ≤ k) (n : ℕ) :
    μ.real (gridBad M k n) ≤ 256*k^2*M^2*pitch M n := by
  have hp := pitch_pos hm n
  unfold gridBad
  refine (measureReal_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum fun p _ => smallPair_prob hw (xy (gridPt M n p.1) (gridPt M n p.2))
      (by positivity : 0 ≤ 4*k*pitch M n ^2) (by positivity : 0 ≤ 4*k*pitch M n)).trans_eq ?_)
  simp only [Finset.sum_const,nsmul_eq_mul,meshSet,Finset.card_product,Finset.card_range,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  calc
    _ = 64*k^2*((2:ℝ)^n * pitch M n)^2*pitch M n := by ring
    _ = _ := by rw [pitch_mul]; ring

lemma avoid_bad {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ)
    {M k : ℝ} (hm : 0 < M) (hk : 0 ≤ k) :
    ∀ᵐ u ∂μ, ¬∀ n, u ∈ gridBad M k n := by
  have ht : Tendsto (fun n => 256*k^2*M^2*pitch M n) atTop (𝓝 0) := by
    simpa using (pitch_zero M).const_mul (256*k^2*M^2)
  rw [ae_iff]
  simp only [not_not]
  refine (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    (le_antisymm (ge_of_tendsto ht ?_) measureReal_nonneg)
  exact Eventually.of_forall fun n =>
    (measureReal_mono (μ := μ) (s₁ := {u | ∀ m, u ∈ gridBad M k m})
      (s₂ := gridBad M k n) (fun u hu => hu n) (measure_ne_top _ _)).trans (bad_bound hw hm hk n)

lemma flat_of_grad_zero {u : Wave} {z : Plane} (h : ‖grad u z‖ ≤ 0) :
    fderiv ℝ u.val z = 0 := by
  have he := norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
  have hx : part u ex z = 0 := congrArg (fun x : Plane => x 0) he
  have hy : part u ey z = 0 := congrArg (fun x : Plane => x 1) he
  have hz : xy 0 0 = 0 := by ext i; fin_cases i <;> rfl
  ext t
  have ha := linear_xy (fderiv ℝ u.val z) t 0 0
  change fderiv ℝ u.val z (t-xy 0 0) = (t 0-0)*part u ex z + (t 1-0)*part u ey z at ha
  change fderiv ℝ u.val z t = 0
  simpa only [hz,sub_zero,hx,hy,mul_zero,add_zero] using ha

lemma near_grid {M : ℝ} (hm : 0 < M) {z : Plane} (hz : z ∈ closedBall (0:Plane) M) (n : ℕ) :
    ∃ p ∈ meshSet n, dist (xy (gridPt M n p.1) (gridPt M n p.2)) z ≤ 2*pitch M n := by
  obtain ⟨hx,hy⟩ := coord_le hz
  have ha {x : ℝ} (h : |x| ≤ M) :
      ∃ i ∈ Finset.range (2^n), |x-gridPt M n i| ≤ pitch M n := by
    obtain ⟨h1,h2⟩ := abs_le.mp h
    obtain ⟨i,hi,h3,h4⟩ := cover_cuts (a := -M) (by positivity : 0 < 2*M) n
      (show x ∈ Icc (-M) (-M+2*M) from ⟨h1,by linarith⟩)
    change gridPt M n i ≤ x at h3
    change x ≤ gridPt M n i + pitch M n at h4
    exact ⟨i,hi,by rw [abs_of_nonneg (sub_nonneg.mpr h3)]; linarith⟩
  obtain ⟨i,hi,h1⟩ := ha hx
  obtain ⟨j,hj,h2⟩ := ha hy
  exact ⟨(i,j),Finset.mem_product.mpr ⟨hi,hj⟩,(dist_comm _ _).trans_le (dist_xy_le h1 h2)⟩

lemma critical_mark {u : Wave} {z : Plane} (hz : readWave z u = 0)
    {M k : ℝ} (hm : 0 < M) (hk : 0 ≤ k)
    (hM : z ∈ closedBall (0:Plane) M)
    (hl : ∀ y ∈ closedBall (0:Plane) (5*M), ‖fderiv ℝ u.val y‖ ≤ k * dist y z)
    (n : ℕ) : u ∈ gridBad M k n := by
  obtain ⟨p,hp,hp'⟩ := near_grid hm hM n
  let x := xy (gridPt M n p.1) (gridPt M n p.2)
  let r := pitch M n
  have hr : 0 < r := pitch_pos hm n
  have hb : r ≤ 2*M := div_le_self (by positivity) (one_le_pow₀ (by norm_num))
  let B := closedBall z (2*r)
  have h1 (y : Plane) (hy : y ∈ B) : ‖fderiv ℝ u.val y‖ ≤ k*(2*r) := by
    have he : dist y z ≤ 2*r := mem_closedBall.mp hy
    have ht : y ∈ closedBall (0:Plane) (5*M) := mem_closedBall.mpr
      ((dist_triangle y z _).trans (by linarith [mem_closedBall.mp hM]))
    exact (hl y ht).trans (mul_le_mul_of_nonneg_left he hk)
  have hx : x ∈ B := mem_closedBall.mpr hp'
  refine mem_iUnion₂.mpr ⟨p,hp,?_⟩
  constructor
  · have h := Convex.norm_image_sub_le_of_norm_fderiv_le (fun y _ => wave_diff u y)
      h1 (convex_closedBall _ _) (mem_closedBall_self (by positivity)) hx
    change u.val z = 0 at hz
    rw [hz,sub_zero,Real.norm_eq_abs,← dist_eq_norm] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hp' (by positivity)).trans_eq (by unfold r; ring))
  · change |jet 1 x (Real.sqrt 2 • ex) u| ≤ 4*k*r
    rw [jet_one,part,← Real.norm_eq_abs]
    have ht : ‖Real.sqrt 2 • ex‖ ≤ 2 := by nlinarith [double_unit norm_ex]
    exact ((fderiv ℝ u.val x).le_opNorm _).trans
      ((mul_le_mul (h1 x hx) ht (norm_nonneg _) (by positivity)).trans_eq (by ring))

lemma clean_ae {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ) :
    ∀ᵐ u ∂μ, Clean u := by
  have ht (m k : ℕ) := avoid_bad hw (show 0 < (m:ℝ)+1 by positivity)
    (Nat.cast_nonneg (α := ℝ) k)
  filter_upwards [ae_all_iff.mpr fun m => ae_all_iff.mpr (ht m)] with u hu
  intro z hz
  by_contra! h
  have hd := flat_of_grad_zero h
  obtain ⟨m,hm⟩ := exists_nat_gt (dist z 0)
  let M : ℝ := m+1
  have hp : 0 < M := by unfold M; positivity
  have hM : z ∈ closedBall (0:Plane) M := mem_closedBall.mpr (by unfold M; linarith)
  have hc : ContDiff ℝ 1 (fderiv ℝ u.val) :=
    (u.property 2).fderiv_right (by norm_num)
  obtain ⟨K,hK⟩ := hc.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0:Plane) (5*M)) (isCompact_closedBall _ _)
  obtain ⟨k,hk⟩ := exists_nat_gt (K:ℝ)
  refine hu m k (critical_mark hz hp (Nat.cast_nonneg _) hM ?_)
  intro y hy
  have h1 := hK.dist_le_mul y hy z (mem_closedBall.mpr (by linarith [mem_closedBall.mp hM]))
  rw [hd,dist_zero_right] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right hk.le dist_nonneg)

/-! The Hausdorff length can be read from projections on sufficiently
small rectangles. The estimate for chords uses Rolle's theorem on
the segment between their endpoints. -/

def coord (i : Fin 2) (x : Plane) := x i

lemma coord_cont (i : Fin 2) : Continuous (coord i) := PiLp.continuous_apply _ _ _

lemma coord_lip (i : Fin 2) : LipschitzWith 1 (coord i) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one,one_mul,Real.dist_eq]
  apply (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp
  rw [sq_abs,dist_sq]
  fin_cases i
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

lemma projection_null {u : Wave} (hu : RegularLength u) (i j : Fin 2) (a : ℝ) :
    volume (coord i '' roots u {x | x j = a}) = 0 := by
  have h := (coord_lip i).hausdorffMeasure_image_le (show (0:ℝ) ≤ 1 by norm_num)
    (roots u {x | x j = a})
  rw [hausdorffMeasure_real,show μH[1] (roots u {x | x j = a}) = 0 from hu.2 j a,
    mul_zero] at h
  exact nonpos_iff_eq_zero.mp h

lemma lip_mass {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {s : Set X} {f : X → Y} {r : ℝ}
    (hr : 0 ≤ r) (hs : μH[1] s ≠ ∞)
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ r * dist x y) :
    (μH[1] (f '' s)).toReal ≤ r * (μH[1] s).toReal := by
  have hh : LipschitzOnWith (NNReal.mk r hr) f s := LipschitzOnWith.of_dist_le_mul h
  have he := hh.hausdorffMeasure_image_le (show (0:ℝ) ≤ 1 by norm_num)
  rw [ENNReal.rpow_one] at he
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hs) he).trans_eq
    (by rw [ENNReal.toReal_mul]; rfl)

lemma proj_distortion {s : Set Plane} {i : Fin 2} {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hs : IsCompact s) (hf : μH[1] s ≠ ∞)
    (hd : ∀ x ∈ s, ∀ y ∈ s, a * dist x y ≤ dist (coord i x) (coord i y) ∧
      dist (coord i x) (coord i y) ≤ b * dist x y) :
    a * (μH[1] s).toReal ≤ volume.real (coord i '' s) ∧
      volume.real (coord i '' s) ≤ b * (μH[1] s).toReal := by
  let f := coord i
  have hinj : InjOn f s := by
    intro x hx y hy e
    have he := (hd x hx y hy).1
    change a * dist x y ≤ dist (f x) (f y) at he
    rw [e,dist_self] at he
    exact dist_le_zero.mp (nonpos_of_mul_nonpos_right he ha)
  let g := Function.invFunOn f s
  have hm : μH[1] (f '' s) ≠ ∞ := by
    rw [hausdorffMeasure_real]
    exact (hs.image (coord_cont i)).measure_ne_top
  have hv (x : ℝ) (hx : x ∈ f '' s) (y : ℝ) (hy : y ∈ f '' s) :
      dist (g x) (g y) ≤ a⁻¹ * dist x y := by
    have he : a * dist (g x) (g y) ≤ dist (f (g x)) (f (g y)) :=
      (hd _ (Function.invFunOn_mem hx) _ (Function.invFunOn_mem hy)).1
    rw [show f (g x) = x from Function.invFunOn_eq hx,
      show f (g y) = y from Function.invFunOn_eq hy] at he
    exact (le_inv_mul_iff₀ ha).mpr he
  have h1 := lip_mass (inv_pos.mpr ha).le hm hv
  have h2 := lip_mass hb hf (f := f) (fun x hx y hy => (hd x hx y hy).2)
  rw [show g '' f '' s = s from hinj.invFunOn_image (Subset.rfl),le_inv_mul_iff₀ ha,
    hausdorffMeasure_real] at h1
  rw [hausdorffMeasure_real] at h2
  exact ⟨h1,h2⟩

def Oriented (u : Wave) (v : Plane) (l r : ℝ) (K : Set Plane) : Prop :=
  ∀ z ∈ K, 0 < ‖grad u z‖ ∧ l*‖grad u z‖ ≤ |part u v z| ∧ |part u v z| ≤ r*‖grad u z‖

lemma chord_zero {u : Wave} {K : Set Plane} (hk : Convex ℝ K)
    {x y : Plane} (hx : x ∈ roots u K) (hy : y ∈ roots u K) :
    ∃ z ∈ K, fderiv ℝ u.val z (x-y) = 0 := by
  let g := fun t : ℝ => y+t • (x-y)
  let f := fun t => u.val (g t)
  have hc : Continuous f := u.val.continuous.comp (by unfold g; fun_prop)
  have he : f 0 = f 1 := by
    simp only [f,g,zero_smul,add_zero,one_smul,show y+(x-y) = x by abel]
    exact hy.2.trans hx.2.symm
  obtain ⟨t,ht,hd⟩ := exists_deriv_eq_zero zero_lt_one hc.continuousOn he
  have hz : g t ∈ K := by
    rw [show g t = t • x + (1-t) • y by unfold g; module]
    exact hk hx.1 hy.1 ht.1.le (sub_nonneg.mpr ht.2.le) (by ring)
  refine ⟨g t,hz,?_⟩
  change deriv (axial y (x-y) u.val) t = 0 at hd
  rw [axial_deriv (wave_diff u)] at hd
  exact hd

lemma part_linear (u : Wave) (x y z : Plane) :
    fderiv ℝ u.val z (x-y) =
      (x 0-y 0)*part u ex z + (x 1-y 1)*part u ey z := by
  have h : xy (y 0) (y 1) = y := by ext i; fin_cases i <;> rfl
  have he := linear_xy (fderiv ℝ u.val z) x (y 0) (y 1)
  rw [h] at he
  exact he

/-- At the point given by Rolle, the chord is orthogonal to the
gradient. In the plane this gives an exact relation between the
transverse projection of the chord and the directional derivative. -/
lemma chord_ratio {x y z : Plane} {u : Wave} (h : fderiv ℝ u.val z (x-y) = 0)
    {v : Plane} {i : Fin 2} (hi : v = ex ∧ i = 1 ∨ v = ey ∧ i = 0) :
    |part u v z| * dist x y = ‖grad u z‖ * dist (coord i x) (coord i y) := by
  rw [part_linear] at h
  have he := congrArg (fun t : ℝ => t^2)
    (show (x 0-y 0)*part u ex z = -((x 1-y 1)*part u ey z) by linarith)
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,sq_abs,dist_sq,grad_sq,Real.dist_eq,sq_abs]
  rcases hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold coord <;> linarith only [he]

lemma projected_mass {u : Wave} (hu : RegularLength u) {K : Set Plane}
    (hk : IsCompact K) (hv : Convex ℝ K) {v : Plane} {i : Fin 2}
    (hi : v = ex ∧ i = 1 ∨ v = ey ∧ i = 0) {l r : ℝ} (hl : 0 < l) (hr : 0 ≤ r)
    (h : Oriented u v l r K) :
    l * (mass u K).toReal ≤ volume.real (coord i '' roots u K) ∧
      volume.real (coord i '' roots u K) ≤ r * (mass u K).toReal := by
  refine proj_distortion hl hr (compact_roots u hk) (hu.1 K hk) (fun x hx y hy => ?_)
  obtain ⟨z,hz,he⟩ := chord_zero hv hx hy
  obtain ⟨hp,h1,h2⟩ := h z hz
  have he' := chord_ratio he hi
  constructor <;> apply (mul_le_mul_iff_right₀ hp).mp
  · linarith only [he',mul_le_mul_of_nonneg_right h1 (dist_nonneg (x := x) (y := y))]
  · linarith only [he',mul_le_mul_of_nonneg_right h2 (dist_nonneg (x := x) (y := y))]

lemma away_zero {X : Type*} [TopologicalSpace X] {K : Set X} (hk : IsCompact K)
    {f : X → ℝ} (hf : Continuous f) (hz : ∀ x ∈ K, f x ≠ 0) :
    ∀ᶠ n in atTop, ∀ x ∈ K, moll (stepSize n) (f x) = 0 := by
  have h : (0:ℝ) ∈ (f '' K)ᶜ := fun ⟨x,hx,he⟩ => hz x hx he
  obtain ⟨r,hr,ht⟩ := Metric.isOpen_iff.mp (hk.image hf).isClosed.isOpen_compl 0 h
  filter_upwards [step_zero.eventually (gt_mem_nhds hr)] with n hn x hx
  refine moll_out (le_of_not_gt fun h' => ?_)
  exact ht (mem_ball.mpr (by rw [dist_zero_right,Real.norm_eq_abs]; exact h'.trans hn))
    (mem_image_of_mem _ hx)

lemma interval_moll {x y : ℝ} (hx : x < 0) (hy : 0 < y) :
    ∀ᶠ n in atTop, (∫ t in x..y, moll (stepSize n) t) = 1 := by
  filter_upwards [step_zero.eventually (gt_mem_nhds (lt_min (neg_pos.mpr hx) hy))] with n hn
  rw [intervalIntegral.integral_of_le (hx.trans hy).le]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => ?_)).trans
    (moll_integral (step_pos n))
  refine moll_out (le_of_not_gt fun he => ht ?_)
  obtain ⟨h1,h2⟩ := abs_lt.mp (he.trans hn)
  exact ⟨by linarith [min_le_left (-x) y],(h2.trans_le (min_le_right _ _)).le⟩

lemma strip_hit {f : ℝ → ℝ} (hf : SmoothLine f) {a b : ℝ}
    (hab : a ≤ b) (hd : ∀ t ∈ Ioc a b, deriv f t ≠ 0) (ha : f a ≠ 0) (hb : f b ≠ 0)
    {z : ℝ} (hz : z ∈ Icc a b) (h0 : f z = 0) :
    ∀ᶠ n in atTop, strip f (stepSize n) a b = 1 := by
  have he : Across (f a) (f b) := by
    have hs : interior (Icc a b) ⊆ Ioc a b := by rw [interior_Icc]; exact Ioo_subset_Ioc_self
    rcases sign_ioc (smooth_d (smooth_der hf)).continuous hd with hp|hp
    · have h := monotoneOn_of_deriv_nonneg (convex_Icc a b) (smooth_d hf).continuous.continuousOn
        (smooth_d hf).differentiableOn (fun t ht => hp t (hs ht))
      exact Or.inl ⟨(h (left_mem_Icc.mpr hab) hz hz.1).trans_eq h0,
        h0.symm.trans_le (h hz (right_mem_Icc.mpr hab) hz.2)⟩
    have h := antitoneOn_of_deriv_nonpos (convex_Icc a b) (smooth_d hf).continuous.continuousOn
      (smooth_d hf).differentiableOn (fun t ht => hp t (hs ht))
    exact Or.inr ⟨(h hz (right_mem_Icc.mpr hab) hz.2).trans_eq h0,
      h0.symm.trans_le (h (left_mem_Icc.mpr hab) hz hz.1)⟩
  rcases he with h|h
  · filter_upwards [interval_moll (lt_of_le_of_ne h.1 ha) (lt_of_le_of_ne h.2 hb.symm)] with n hn
    rw [strip_monotone hf _ hab hd,hn,abs_one]
  filter_upwards [interval_moll (lt_of_le_of_ne h.1 hb) (lt_of_le_of_ne h.2 ha.symm)] with n hn
  rw [strip_monotone hf _ hab hd,intervalIntegral.integral_symm,hn,abs_neg,abs_one]

lemma strip_miss {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hz : ∀ t ∈ Icc a b, f t ≠ 0) :
    ∀ᶠ n in atTop, strip f (stepSize n) a b = 0 := by
  filter_upwards [away_zero isCompact_Icc hf hz] with n hn
  exact setIntegral_eq_zero_of_forall_eq_zero fun t ht => by rw [hn t ht,zero_mul]

def Fits (φ : ℝ → ℝ → Plane) (a b c d : ℝ) (K : Set Plane) :=
  ∀ x, x ∈ K ↔ ∃ s ∈ Icc a c, ∃ t ∈ Icc b d, φ s t = x

lemma fits_xy (a b c d : ℝ) : Fits xy a b c d (box a b c d) := by
  intro x
  constructor
  · exact fun h => ⟨x 0,h.1,x 1,h.2,by ext i; fin_cases i <;> rfl⟩
  rintro ⟨s,hs,t,ht,rfl⟩
  exact ⟨hs,ht⟩

lemma fits_yx (a b c d : ℝ) : Fits yx b a d c (box a b c d) := by
  intro x
  constructor
  · exact fun h => ⟨x 1,h.2,x 0,h.1,by ext i; fin_cases i <;> rfl⟩
  rintro ⟨s,hs,t,ht,rfl⟩
  exact ⟨ht,hs⟩

lemma projected_area {u : Wave} (hu : RegularLength u) {K : Set Plane} (hk : IsCompact K)
    {a b c d : ℝ} (hac : a ≤ c) {φ : ℝ → ℝ → Plane} {v : Plane} (h : Axis φ v)
    {i j : Fin 2} (hi : ∀ s t, φ s t i = t) (hj : ∀ s t, φ s t j = s)
    (hfit : Fits φ a b c d K) (hn : ∀ x ∈ K, part u v x ≠ 0) :
    Tendsto (fun n => axisArea φ a b c d (sectionMass (stepSize n) v u))
      atTop (𝓝 (volume.real (coord i '' roots u K))) := by
  let S : Set ℝ := coord i '' roots u K
  have hs : MeasurableSet S := ((compact_roots u hk).image (coord_cont i)).measurableSet
  have hsub : S ⊆ Icc b d := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨s,_,t,ht,rfl⟩ := (hfit x).mp hx.1
    rw [coord,hi]
    exact ht
  have he (s : ℝ) : ∀ᵐ t ∂volume.restrict (Icc b d), readWave (φ s t) u ≠ 0 := by
    refine ae_restrict_of_ae ?_
    rw [ae_iff]
    refine measure_mono_null (t := coord i '' roots u {x | x j = s}) ?_ (projection_null hu _ _ _)
    exact fun t ht => ⟨φ s t,⟨hj s t,not_ne_iff.mp ht⟩,hi s t⟩
  let F := fun n t => ∫ s in Icc a c, sectionMass (stepSize n) v u (φ s t)
  have hc (n : ℕ) : Continuous (F n) :=
    param_cont (F := fun t s => sectionMass (stepSize n) v u (φ s t))
      ((section_cont _ _ u).comp (h.cont.comp continuous_swap)) _ _
  have hd (t : ℝ) (ht : t ∈ Icc b d) (s : ℝ) (hs : s ∈ Ioc a c) :
      deriv (ray (track φ t) u) s ≠ 0 := by
    rw [h.onLine]
    exact hn _ ((hfit _).mpr ⟨s,Ioc_subset_Icc_self hs,t,ht,rfl⟩)
  have hr (t : ℝ) := smooth_ray (h.smooth t) u
  have hb (n : ℕ) : ∀ᵐ t ∂volume.restrict (Icc b d), ‖F n t‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs,show F n t = _ from section_line h _ _ _ _ _,abs_of_nonneg (strip_nn _ _ _ _),
      strip_monotone (hr t) _ hac (hd t ht)]
    exact moll_range (step_pos _) _ _
  have ht : ∀ᵐ t ∂volume.restrict (Icc b d),
      Tendsto (fun n => F n t) atTop (𝓝 (S.indicator (1 : ℝ → ℝ) t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,he a,he c] with t ht ha hc'
    apply tendsto_nhds_of_eventually_eq
    by_cases hs' : t ∈ S
    · obtain ⟨x,hx,hxt⟩ := hs'
      have hmem : t ∈ S := ⟨x,hx,hxt⟩
      obtain ⟨s,hsa,r,_,rfl⟩ := (hfit x).mp hx.1
      have hrt : r = t := (hi s r).symm.trans hxt
      subst r
      filter_upwards [strip_hit (hr t) hac (hd t ht) ha hc' hsa hx.2] with n hn
      rw [indicator_of_mem hmem]
      exact (section_line h u a c _ t).trans hn
    have hmiss : ∀ s ∈ Icc a c, ray (track φ t) u s ≠ 0 := fun s hs h0 =>
      hs' ⟨φ s t,⟨(hfit _).mpr ⟨s,hs,t,ht,rfl⟩,h0⟩,hi s t⟩
    filter_upwards [strip_miss (smooth_d (hr t)).continuous hmiss] with n hn
    rw [indicator_of_notMem hs']
    exact (section_line h u a c _ t).trans hn
  have hi' : Integrable (fun _ => (1:ℝ)) (volume.restrict (Icc b d)) :=
    integrableOn_const measure_Icc_lt_top.ne
  have hl := tendsto_integral_of_dominated_convergence _ (fun n => (hc n).aestronglyMeasurable)
    hi' hb ht
  rw [integral_indicator_one hs,measureReal_def,Measure.restrict_apply hs,
    inter_eq_self_of_subset_left hsub] at hl
  exact hl

/-! A relative approximation on rectangles, with an arbitrarily small
additive error, is stable under finite subdivision. -/

def ApproxLength (e : ℝ) (F : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ η > 0, ∀ᶠ n in atTop, |F n - L| ≤ e*L+η

lemma ApproxLength.add {e L M : ℝ} {F G : ℕ → ℝ}
    (hf : ApproxLength e F L) (hg : ApproxLength e G M) :
    ApproxLength e (fun n => F n+G n) (L+M) := by
  intro η hη
  filter_upwards [hf (η/2) (by positivity),hg (η/2) (by positivity)] with n hn hm
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add hn hm).trans_eq (by ring))

lemma approx_converges {L : ℝ} {F : ℕ → ℝ} (hl : 0 ≤ L)
    (h : ∀ e > 0, ApproxLength e F L) : Tendsto F atTop (𝓝 L) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  let e := δ/(2*(L+1))
  have he : 0 < e := by unfold e; positivity
  have h0 : e*(L+1) = δ/2 := by unfold e; field_simp
  filter_upwards [h e he (δ/2) (by positivity)] with n hn
  rw [Real.dist_eq]
  linarith

lemma projected_approx {F G : ℕ → ℝ} {L P e l r : ℝ}
    (he : 0 < e) (hl : 0 < l) (hL : 0 ≤ L) (hr : r ≤ (1+e)*l)
    (hf : ∀ n, 0 ≤ F n) (ht : Tendsto G atTop (𝓝 P)) (hp : l*L ≤ P ∧ P ≤ r*L)
    (hg : ∀ n, l*F n ≤ G n ∧ G n ≤ r*F n) :
    ApproxLength e F L := by
  intro η hη
  filter_upwards [Metric.tendsto_nhds.mp ht (l*η) (by positivity)] with n hn
  rw [Real.dist_eq,abs_lt] at hn
  have h1 := mul_le_mul_of_nonneg_right hr hL
  rcases le_total (F n) L with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    apply (mul_le_mul_iff_right₀ hl).mp
    linarith only [hp.1,hn.1,(hg n).2,mul_le_mul_of_nonneg_right hr (hf n),
      mul_le_mul_of_nonneg_left h (mul_nonneg he.le hl.le)]
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  apply (mul_le_mul_iff_right₀ hl).mp
  linarith only [(hg n).1,hn.2,hp.2,h1]

def GoodBox (u : Wave) (e a b c d : ℝ) :=
  ApproxLength e (fun n => area a b c d (slab (stepSize n) u)) (countBox u a b c d)

lemma area_slab_nn (a b c d e : ℝ) (u : Wave) : 0 ≤ area a b c d (slab e u) :=
  integral_nonneg fun _ => integral_nonneg fun _ => mul_nonneg (moll_nn _ _) (norm_nonneg _)

lemma box_convex (a b c d : ℝ) : Convex ℝ (box a b c d) := by
  intro x hx y hy s t hs ht he
  have h (i : Fin 2) (r q : ℝ) (h1 : x i ∈ Icc r q) (h2 : y i ∈ Icc r q) :
      (s • x+t • y) i ∈ Icc r q := by
    simp only [PiLp.add_apply,PiLp.smul_apply]
    exact convex_Icc r q h1 h2 hs ht he
  exact ⟨h 0 _ _ hx.1 hy.1,h 1 _ _ hx.2 hy.2⟩

lemma oriented_box {u : Wave} (hu : RegularLength u)
    {a b c d e l r : ℝ} (he : 0 < e) (hl : 0 < l) (hr : r ≤ (1+e)*l) (hr' : 0 ≤ r)
    {v : Plane} {i : Fin 2} (hi : v = ex ∧ i = 1 ∨ v = ey ∧ i = 0)
    (h : Oriented u v l r (box a b c d))
    (ht : Tendsto (fun n => area a b c d (sectionMass (stepSize n) v u))
      atTop (𝓝 (volume.real (coord i '' roots u (box a b c d))))) :
    GoodBox u e a b c d := by
  have hm := projected_mass hu (compact_box a b c d) (box_convex _ _ _ _) hi hl hr' h
  refine projected_approx he hl ENNReal.toReal_nonneg hr (fun n => area_slab_nn a b c d (stepSize n) u)
    ht hm (fun n => ?_)
  have h1 := slab_cont (stepSize n) u
  have h2 := section_cont (stepSize n) v u
  rw [← area_const,← area_const]
  constructor
  · apply area_mono (continuous_const.fun_mul h1) h2
    intro z hz
    simp only [sectionMass,slab]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h z hz).2.1 (moll_nn _ _)
  apply area_mono h2 (continuous_const.fun_mul h1)
  intro z hz
  simp only [sectionMass,slab]
  rw [mul_left_comm r]
  exact mul_le_mul_of_nonneg_left (h z hz).2.2 (moll_nn _ _)

def Nice (u : Wave) (e : ℝ) (K : Set Plane) : Prop :=
  (∀ z ∈ K, readWave z u ≠ 0) ∨
    ∃ l r : ℝ, 0 < l ∧ 0 ≤ r ∧ r ≤ (1+e)*l ∧
      (Oriented u ex l r K ∨ Oriented u ey l r K)

lemma Nice.sub {u : Wave} {e : ℝ} {K L : Set Plane} (h : Nice u e K) (hs : L ⊆ K) :
    Nice u e L := by
  rcases h with h|⟨l,r,hl,hr,hr',h⟩
  · exact .inl fun x hx => h x (hs hx)
  refine .inr ⟨l,r,hl,hr,hr',?_⟩
  exact h.imp (fun h x hx => h x (hs hx)) (fun h x hx => h x (hs hx))

lemma nice_at {u : Wave} (h : Clean u) {e : ℝ} (he : 0 < e) (x : Plane) :
    ∃ U : Set Plane, IsOpen U ∧ x ∈ U ∧ Nice u e U := by
  by_cases hx : readWave x u = 0
  case neg =>
    exact ⟨{z | readWave z u ≠ 0},isOpen_ne_fun u.val.continuous continuous_const,hx,
      Or.inl fun _ hz => hz⟩
  have hg := h _ hx
  have hv : ∃ v, (v = ex ∨ v = ey) ∧ 0 < |part u v x| := by
    by_cases h1 : part u ex x = 0
    · refine ⟨ey,Or.inr rfl,abs_pos.mpr fun h2 => ?_⟩
      have ha := grad_sq u x
      rw [h1,h2] at ha
      nlinarith
    exact ⟨ex,Or.inl rfl,abs_pos.mpr h1⟩
  obtain ⟨v,hv,hp⟩ := hv
  let l := |part u v x| / ((1+e/2)*‖grad u x‖)
  let r := (1+e)*l
  have hl : 0 < l := by unfold l; positivity
  have hr : 0 < r := by unfold r; positivity
  have h1 : l*‖grad u x‖ < |part u v x| := by
    unfold l
    field_simp
    linarith
  have h2 : |part u v x| < r*‖grad u x‖ := by
    unfold r l
    field_simp
    linarith
  let U := {z | 0 < ‖grad u z‖} ∩ {z | l*‖grad u z‖ < |part u v z|} ∩
    {z | |part u v z| < r*‖grad u z‖}
  have h3 : IsOpen U :=
    ((isOpen_lt continuous_const (grad_cont u).norm).inter
      (isOpen_lt (continuous_const.mul (grad_cont u).norm) (part_cont u v).abs)).inter
        (isOpen_lt (part_cont u v).abs (continuous_const.mul (grad_cont u).norm))
  have h4 : Oriented u v l r U := fun _ hz => ⟨hz.1.1,hz.1.2.le,hz.2.le⟩
  refine ⟨U,h3,⟨⟨hg,h1⟩,h2⟩,.inr ⟨l,r,hl,hr.le,le_rfl,?_⟩⟩
  rcases hv with rfl|rfl
  · exact .inl h4
  · exact .inr h4

lemma nice_box {u : Wave} (hu : RegularLength u) {a b c d e : ℝ} (he : 0 < e)
    (hac : a ≤ c) (hbd : b ≤ d) (h : Nice u e (box a b c d)) : GoodBox u e a b c d := by
  have hk := compact_box a b c d
  rcases h with h|⟨l,r,hl,hr,hr',h|h⟩
  · have hs : roots u (box a b c d) = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun x hx => h _ hx.1 hx.2)
    have hz : countBox u a b c d = 0 := by simp [countBox,mass,hs]
    intro η hη
    filter_upwards [away_zero hk u.val.continuous h] with n hn
    have he' : area a b c d (slab (stepSize n) u) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs =>
        setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
      exact mul_eq_zero_of_left (hn (xy s t) ⟨hs,ht⟩) _
    simpa only [hz,he',sub_zero,abs_zero,mul_zero,zero_add] using hη.le
  · refine oriented_box hu he hl hr' hr (i := 1) (.inl ⟨rfl,rfl⟩) h ?_
    have ht := projected_area hu hk hac axis_x (i := 1) (j := 0) (fun _ _ => rfl)
      (fun _ _ => rfl) (fits_xy a b c d) (fun x hx => abs_pos.mp
        ((mul_pos hl (h x hx).1).trans_le (h x hx).2.1))
    simp_rw [axis_horizontal (section_cont _ _ _)] at ht
    exact ht
  · refine oriented_box hu he hl hr' hr (i := 0) (.inr ⟨rfl,rfl⟩) h ?_
    exact projected_area hu hk hbd axis_y (i := 0) (j := 1) (fun _ _ => rfl)
      (fun _ _ => rfl) (fits_yx a b c d) (fun x hx => abs_pos.mp
        ((mul_pos hl (h x hx).1).trans_le (h x hx).2.1))

lemma GoodBox.hjoin {u : Wave} (hu : RegularLength u) {a b c d m e : ℝ} (ha : a ≤ m)
    (hc : m ≤ c) (h1 : GoodBox u e a b m d) (h2 : GoodBox u e m b c d) :
    GoodBox u e a b c d := by
  unfold GoodBox at *
  simp_rw [area_hcut (slab_cont _ _) ha hc,horizontal_cut hu ha hc]
  exact h1.add h2

lemma GoodBox.vjoin {u : Wave} (hu : RegularLength u) {a b c d m e : ℝ} (hb : b ≤ m)
    (hd : m ≤ d) (h1 : GoodBox u e a b c m) (h2 : GoodBox u e a m c d) :
    GoodBox u e a b c d := by
  unfold GoodBox at *
  simp_rw [area_vcut (slab_cont _ _) hb hd,vertical_cut hu hb hd]
  exact h1.add h2

lemma subdivide {u : Wave} (hu : RegularLength u) {e : ℝ} {K : Set Plane} {r : ℝ}
    (h : ∀ a b c d : ℝ, box a b c d ⊆ K → a ≤ c → b ≤ d → c-a ≤ r → d-b ≤ r →
      GoodBox u e a b c d) (n : ℕ) {a b c d : ℝ} (hk : box a b c d ⊆ K)
    (hac : a ≤ c) (hbd : b ≤ d) (h1 : c-a ≤ 2^n*r) (h2 : d-b ≤ 2^n*r) :
    GoodBox u e a b c d := by
  induction n generalizing a b c d with
  | zero => exact h _ _ _ _ hk hac hbd (by simpa using h1) (by simpa using h2)
  | succ n ih =>
    let m := (a+c)/2
    let s := (b+d)/2
    have ha : a ≤ m := by unfold m; linarith
    have hc : m ≤ c := by unfold m; linarith
    have hb : b ≤ s := by unfold s; linarith
    have hd : s ≤ d := by unfold s; linarith
    rw [pow_succ] at h1 h2
    have h3 : m-a ≤ 2^n*r := by unfold m; linarith
    have h4 : c-m ≤ 2^n*r := by unfold m; linarith
    have h5 : s-b ≤ 2^n*r := by unfold s; linarith
    have h6 : d-s ≤ 2^n*r := by unfold s; linarith
    refine GoodBox.hjoin hu ha hc (GoodBox.vjoin hu hb hd ?_ ?_)
      (GoodBox.vjoin hu hb hd ?_ ?_)
    · exact ih (fun x hx => hk ⟨⟨hx.1.1,hx.1.2.trans hc⟩,⟨hx.2.1,hx.2.2.trans hd⟩⟩)
        ha hb h3 h5
    · exact ih (fun x hx => hk ⟨⟨hx.1.1,hx.1.2.trans hc⟩,⟨hb.trans hx.2.1,hx.2.2⟩⟩)
        ha hd h3 h6
    · exact ih (fun x hx => hk ⟨⟨ha.trans hx.1.1,hx.1.2⟩,⟨hx.2.1,hx.2.2.trans hd⟩⟩)
        hc hb h4 h5
    · exact ih (fun x hx => hk ⟨⟨ha.trans hx.1.1,hx.1.2⟩,⟨hb.trans hx.2.1,hx.2.2⟩⟩)
        hc hd h4 h6

/-- A Lebesgue number for the local comparisons determines a common
depth of subdivision. All cuts are along axes, so their nodal lengths
vanish on the same full-measure event. -/
lemma good_rectangle {u : Wave} (hu : RegularLength u) (h : Clean u)
    {a b c d e : ℝ} (hac : a ≤ c) (hbd : b ≤ d) (he : 0 < e) : GoodBox u e a b c d := by
  choose U ho hx hn using nice_at h he
  let K := box a b c d
  obtain ⟨δ,hδ,hi⟩ := lebesgue_number_lemma_of_metric (compact_box a b c d)
    ho (fun x _ => mem_iUnion.mpr ⟨x,hx x⟩)
  let r := δ/4
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨n,hN⟩ := pow_unbounded_of_one_lt (max (c-a) (d-b) / r) (by norm_num : (1:ℝ) < 2)
  have hN' := (div_lt_iff₀ hr).mp hN
  refine subdivide hu (K := K) (r := r) ?_ n (Subset.rfl) hac hbd
    ((le_max_left _ _).trans hN'.le) ((le_max_right _ _).trans hN'.le)
  intro x y z w hK h1 h2 h3 h4
  obtain ⟨i,hi'⟩ := hi (xy x y) (hK ⟨⟨le_rfl,h1⟩,⟨le_rfl,h2⟩⟩)
  refine nice_box hu he h1 h2 ((hn i).sub (fun t ht => hi' (mem_ball.mpr ?_)))
  have ht' : |t 0 - x| ≤ r := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1.1)]
    linarith [ht.1.2]
  have ht'' : |t 1 - y| ≤ r := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht.2.1)]
    linarith [ht.2.2]
  exact (dist_xy_le ht' ht'').trans_lt (by unfold r; linarith)

lemma slab_converges {u : Wave} (hu : RegularLength u) (h : Clean u)
    {a b c d : ℝ} (hac : a ≤ c) (hbd : b ≤ d) :
    Tendsto (fun n => area a b c d (slab (stepSize n) u)) atTop (𝓝 (countBox u a b c d)) :=
  approx_converges ENNReal.toReal_nonneg (fun _ he => good_rectangle hu h hac hbd he)

lemma slab_limit_wave {μ : Measure Wave} [IsProbabilityMeasure μ] (hw : IsWaveLaw μ) :
    slabLimit μ := by
  intro p
  filter_upwards [regular_length_ae hw (local_mean_wave hw),clean_ae hw] with u hu h
  exact slab_converges hu h (le_add_of_nonneg_right zero_le_one) (le_add_of_nonneg_right zero_le_one)

lemma block_estimates (μ : Measure Wave) [IsProbabilityMeasure μ] (hw : IsWaveLaw μ) :
    LocalMean μ ∧ ∃ C : ℝ, 0 ≤ C ∧ BlockMoments μ C :=
  ⟨local_mean_wave hw,blocks_from_sparse hw (correlation_of_slab hw (slab_limit_wave hw))⟩

/-- Tightness for any family of continuous versions, with a separate measure
for each energy. This is H2 of the first reduction. -/
theorem varying_measure_tightness :
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : ℝ → Measure Ω)
    (B : ℝ → Plane → Ω → ℝ) (X : ℝ → Ω → NodalPath),
    (∀ E > 1, IsProbabilityMeasure (μ E) ∧
      IsGaussianProcess (B E) (μ E) ∧
      (∀ x, (∫ ω, B E x ω ∂(μ E)) = 0) ∧
      (∀ x y, covariance (B E x) (B E y) (μ E) = berryCovariance E x y) ∧
      (∀ᵐ ω ∂(μ E), ∀ k : ℕ, ContDiff ℝ k (fun x => B E x ω))) →
    (∀ E > 1, AEMeasurable (X E) (μ E) ∧
      (∀ᵐ ω ∂(μ E), ∀ t, X E ω t = normalizedNodalLength (μ E) E (B E) t ω)) →
    ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ K : Set NodalPath, IsCompact K ∧
        ∀ᶠ E in atTop, μ E {ω | X E ω ∉ K} ≤ ε := by
  intro Ω m μ B X hB hX
  exact tail_from_sparse (fun _ _ hw => correlation_of_slab hw (slab_limit_wave hw))
    μ B X hB (fun E he => (hX E he).2)

end

end

end OMA.BerryTightness

open OMA.BerryTightness in
theorem OMA.solution : type_of% @OMA.S_arxiv_2512_17524.main := by
  intro Ω m P hp B hB
  exact family_of_blocks block_estimates (fun _ => P) B (fun E he => ⟨hp,hB E he⟩)
