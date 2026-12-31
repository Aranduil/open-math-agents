import OMAStatements.S_translation_invariant_l1_isomorphs_complemented_p_0100
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology
import Mathlib.Analysis.Normed.Module.Complemented
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Abel
import Mathlib.Tactic.ApplyFun
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Cases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Measurability
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Peel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.PontryaginDual
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Complementation of translation-invariant copies of complex L¹

Credit for the proof: @Polymath45. The statement is by @SkylerIreland (#350341).
Source: J. Bourgain, A counterexample to a complementation problem, Problem 5, p. 142.
Related results include the quasi-Cohen criterion of Lefèvre and Li (2001, Thm. 2.1),
the semigroup criterion of Host and Parreau (Host, Méla and Parreau, Ch. IV, Sect. 7.2),
and the quotient obstructions of Kalton and Pełczyński (1997, Thm. 3.1, Cor. 4.4).

We prove the affirmative answer to Bourgain's Problem 5.
A trace estimate produces a separated Hilbert space coefficient.
If the spectrum is not a finite Boolean combination of cosets,
a weak operator limit gives dissociated sets with a prescribed signed product pattern.
Finite Riesz products and a logarithmic trace obstruction rule these out.
The theorem works without a countability condition and without normalizing Haar measure.
-/

/-! ## Basic definitions -/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate Classical
namespace Bourg

abbrev Signs (ι : Type) := ι → Bool
def sgn (b : Bool) : ℝ := if b then 1 else -1
def av {ι : Type} [Fintype ι] (a : ι → ℝ) : ℝ := (Fintype.card ι : ℝ)⁻¹ * ∑ i, a i

variable {G : Type} [TopologicalSpace G] [AddCommGroup G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G]

abbrev Dual (G : Type) [TopologicalSpace G] [AddCommGroup G] :=
  PontryaginDual (Multiplicative G)

def ch (γ : Dual G) : C(G, ℂ) :=
  ⟨fun x => (γ (Multiplicative.ofAdd x) : ℂ),
    (continuous_subtype_val.comp (map_continuous γ)).comp continuous_ofAdd⟩

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure]
abbrev L (μ : Measure G) := Lp ℂ 1 μ
abbrev inc : C(G, ℂ) →L[ℂ] L μ := ContinuousMap.toLp 1 μ ℂ
def mass : ℝ := μ.real Set.univ
def size (f : C(G, ℂ)) : ℝ := ∫ x, ‖f x‖ ∂μ
def cf (γ : Dual G) (f : C(G, ℂ)) : ℂ := ∫ x, f x * conj (ch γ x) ∂μ
def freq (E : Submodule ℂ (L μ)) : Set (Dual G) := {γ | inc μ (ch γ) ∈ E}

def TraceOK (E : Submodule ℂ (L μ)) (D : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (U : ι → C(G, ℂ) →ₗ[ℂ] ℂ) (M : ℝ), 0 ≤ M →
    (∀ f : C(G, ℂ), inc μ f ∈ E → ∑ i, ‖U i f‖^2 ≤ (M * size μ f)^2) →
    ∀ a : ι → C(G, ℂ), (∀ i, inc μ (a i) ∈ E) →
      ‖∑ i, U i (a i)‖ ≤ D * M * av (fun s : Signs ι =>
        size μ (∑ i, (sgn (s i) : ℂ) • a i))

def Lifts (E : Submodule ℂ (L μ)) (n : ℕ) : Prop :=
  ∃ γ : Signs (Fin n) → Dual G,
    (∀ s f, inc μ f ∈ E → cf μ (γ s) f = 0) ∧
    ∀ b : Signs (Fin n) → ℝ, (∀ s, |b s| ≤ 1) →
      ∃ F : C(G, ℂ), size μ F ≤ 2 * mass μ ∧
        inc μ (F - ∑ s, (b s : ℂ) • ch (γ s)) ∈ E ∧
        ∀ s, cf μ (γ s) F = (mass μ : ℂ) * (b s : ℂ)

end Bourg
end

/-! ## Harmonic analysis on compact abelian groups -/

/- We first find a joint eigenvector on any nonzero finite-dimensional invariant
subspace. On a minimal such subspace both symmetric parts of every operator
are scalar, by the finite-dimensional spectral theorem. -/
noncomputable section
open MeasureTheory
open scoped ComplexConjugate Classical InnerProductSpace
namespace Bourg

open Module.End

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {D : Type} (U : D → H →ₗᵢ[ℂ] H)

def ghStable (W : Submodule ℂ H) : Prop :=
  ∀ d : D, ∀ w ∈ W, U d w ∈ W

omit [CompleteSpace H] in
theorem gh_min_sub (W : Submodule ℂ H) [FiniteDimensional ℂ W] (hw : W ≠ ⊥)
    (hs : ghStable U W) :
    ∃ F : Submodule ℂ H, F ≤ W ∧ F ≠ ⊥ ∧ ghStable U F ∧
      ∀ V : Submodule ℂ H, V ≤ F → V ≠ ⊥ → ghStable U V → V = F := by
  have he : ∃ n : ℕ, ∃ V : Submodule ℂ H,
      V ≤ W ∧ V ≠ ⊥ ∧ ghStable U V ∧ Module.finrank ℂ V = n :=
    ⟨_, W, le_rfl, hw, hs, rfl⟩
  obtain ⟨F, hF, hF0, hFs, hn⟩ := Nat.find_spec he
  refine ⟨F, hF, hF0, hFs, ?_⟩
  intro V hV hV0 hVs
  have : FiniteDimensional ℂ F := Submodule.finiteDimensional_of_le hF
  have hm := Nat.find_min' he ⟨V, hV.trans hF, hV0, hVs, rfl⟩
  by_contra hne
  exact (not_lt.mpr (hn.le.trans hm)) (Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_of_ne hV hne))

omit [CompleteSpace H] in
theorem gh_scalar_symm (F : Submodule ℂ H) [FiniteDimensional ℂ F] (hf : F ≠ ⊥)
    (hs : ghStable U F)
    (hm : ∀ V : Submodule ℂ H, V ≤ F → V ≠ ⊥ → ghStable U V → V = F)
    (T : H →ₗ[ℂ] H) (ht : T.IsSymmetric) (hT : ∀ w ∈ F, T w ∈ F)
    (htc : ∀ d w, T (U d w) = U d (T w)) :
    ∃ c : ℂ, ∀ w ∈ F, T w = c • w := by
  have : Nontrivial F := Submodule.nontrivial_iff_ne_bot.mpr hf
  let A : F →ₗ[ℂ] F := T.restrict hT
  have ha : A.IsSymmetric := fun v w => ht v w
  have he : ∃ c : ℂ, eigenspace A c ≠ ⊥ := by
    by_contra! he
    simpa [he] using ha.orthogonalComplement_iSup_eigenspaces_eq_bot
  obtain ⟨c, hc⟩ := he
  have heq : F ⊓ eigenspace T c = F := by
    apply hm _ inf_le_left
    · obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc
      have hx : T v = c • (v : H) :=
        congrArg (fun w : F => (w : H)) (mem_eigenspace_iff.mp hv)
      have hy : (v : H) ∈ F ⊓ eigenspace T c :=
        ⟨v.property, mem_eigenspace_iff.mpr hx⟩
      intro e
      rw [e, Submodule.mem_bot] at hy
      exact hv0 (Subtype.ext hy)
    · intro d w hw
      refine ⟨?_, mem_eigenspace_iff.mpr ?_⟩
      · exact hs d w hw.1
      · rw [htc, mem_eigenspace_iff.mp hw.2, map_smul]
  refine ⟨c, ?_⟩
  intro w hw
  have h : w ∈ F ⊓ eigenspace T c := heq.symm ▸ hw
  exact mem_eigenspace_iff.mp h.2

variable [AddCommGroup D]
    (hu : ∀ a b x, U (a + b) x = U a (U b x))
    (hz : ∀ x, U 0 x = x)

include hu hz in
omit [CompleteSpace H] in
theorem gh_common (W : Submodule ℂ H) [FiniteDimensional ℂ W] (hw : W ≠ ⊥)
    (hs : ghStable U W) :
    ∃ w ∈ W, w ≠ 0 ∧ ∀ d, ∃ c : ℂ, U d w = c • w := by
  obtain ⟨F, hF, hF0, hFs, hm⟩ := gh_min_sub U W hw hs
  have : FiniteDimensional ℂ F := Submodule.finiteDimensional_of_le hF
  obtain ⟨w, hwF, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hF0
  refine ⟨w, hF hwF, hw0, ?_⟩
  intro d
  have hneg (d : D) (x y : H) : ⟪U d x, y⟫_ℂ = ⟪x, U (-d) y⟫_ℂ := by
    simpa only [← hu, add_neg_cancel, hz] using (U d).inner_map_map x (U (-d) y)
  have hp (a : ℂ) : ∃ c : ℂ, a • U d w + conj a • U (-d) w = c • w := by
    let T := a • (U d).toLinearMap + conj a • (U (-d)).toLinearMap
    have ht (x : H) : T x = a • U d x + conj a • U (-d) x := rfl
    have ht1 : T.IsSymmetric := by
      intro x y
      rw [ht, ht, inner_add_left, inner_add_right, inner_smul_left, inner_smul_left,
        inner_smul_right, inner_smul_right, hneg, hneg, neg_neg, starRingEnd_self_apply,
        add_comm]
    have ht2 : ∀ v ∈ F, T v ∈ F := fun v hv =>
      F.add_mem (F.smul_mem _ (hFs d v hv)) (F.smul_mem _ (hFs (-d) v hv))
    have ht3 (g : D) (v : H) : T (U g v) = U g (T v) := by
      rw [ht, ht, map_add, map_smul, map_smul, ← hu, ← hu, ← hu, ← hu, add_comm g d,
        add_comm g (-d)]
    obtain ⟨c, hc⟩ := gh_scalar_symm U F hF0 hFs hm T ht1 ht2 ht3
    exact ⟨c, hc _ hwF⟩
  obtain ⟨a, ha⟩ := hp 1
  obtain ⟨b, hb⟩ := hp Complex.I
  refine ⟨(a - Complex.I * b) / 2, ?_⟩
  rw [map_one, one_smul, one_smul] at ha
  rw [Complex.conj_I] at hb
  rw [div_eq_inv_mul, mul_smul, sub_smul, mul_smul, ← ha, ← hb, smul_add, smul_smul,
    smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, neg_one_smul]
  module

end Bourg
end

/- A continuous orbit in a Hilbert space defines a compact operator by
averaging the rank-one operators associated with the orbit vectors. -/
noncomputable section
open MeasureTheory
open scoped ComplexConjugate Classical InnerProductSpace
namespace Bourg

open ContinuousLinearMap Module.End InnerProductSpace

variable {G : Type} [TopologicalSpace G] [AddCommGroup G]
    [CompactSpace G]
variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem gh_int_mem {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] (W : Submodule ℂ V) (hw : IsClosed (W : Set V))
    {v : G → V} (hv : Continuous v) (h : ∀ g, v g ∈ W) :
    (∫ g, v g ∂μ) ∈ W := by
  let : IsClosed (W : Set V) := hw
  let : CompleteSpace W := IsClosed.completeSpace_coe
  let w : G → W := fun g => ⟨_, h g⟩
  have cw : Continuous w := hv.subtype_mk h
  have hi := W.subtypeL.integral_comp_comm
    (cw.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _))
  change (∫ g, v g ∂μ) = _ at hi
  rw [hi]
  exact Subtype.property _

theorem gh_orbit_symm (v : G → H) (hv : Continuous v) :
    ∃ A : H →L[ℂ] H, IsCompactOperator A ∧ A.toLinearMap.IsSymmetric ∧
      ∀ w, A w = ∫ g, ⟪v g,w⟫_ℂ • v g ∂μ := by
  let R : G → H →L[ℂ] H := fun g => rankOne ℂ (v g) (v g)
  have cr : Continuous R :=
    ((toSpanSingletonLIE ℂ H).continuous.comp hv).clm_comp ((toDual ℂ H).continuous.comp hv)
  have hi : Integrable R μ := cr.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  refine ⟨∫ g, R g ∂μ, ?_, ?_, fun w => ContinuousLinearMap.integral_apply hi w⟩
  · apply gh_int_mem μ (compactOperator (RingHom.id ℂ) H H)
      isClosed_setOfPred_isCompactOperator cr
    intro g
    exact (isCompactOperator_of_locallyCompactSpace_dom (toDual ℂ H (v g))).clm_comp
      (toSpanSingleton ℂ (v g))
  · intro x y
    change ⟪(∫ g, R g ∂μ) x, y⟫_ℂ = ⟪x, (∫ g, R g ∂μ) y⟫_ℂ
    have hr (w : H) : Integrable (fun g => R g w) μ :=
      (cr.clm_apply continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [ContinuousLinearMap.integral_apply hi x, ContinuousLinearMap.integral_apply hi y,
      ← inner_conj_symm, ← integral_inner (hr x), ← integral_conj,
      ← integral_inner (hr y)]
    apply integral_congr_ae
    filter_upwards with g
    rw [inner_conj_symm]
    exact isSymmetric_rankOne_self (v g) x y

theorem gh_orbit_ne (v : G → H) (hv : Continuous v) (h0 : v 0 ≠ 0)
    (A : H →L[ℂ] H) (hA : ∀ w, A w = ∫ g, ⟪v g,w⟫_ℂ • v g ∂μ) : A ≠ 0 := by
  let w := v 0
  have hw : w ≠ 0 := h0
  have hc : Continuous (fun g => ‖⟪v g,w⟫_ℂ‖ ^ 2) :=
    (hv.inner continuous_const).norm.pow 2
  have hp : 0 < ∫ g, ‖⟪v g,w⟫_ℂ‖ ^ 2 ∂μ :=
    hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _)
      (fun _ => sq_nonneg _) (x := 0)
      (pow_ne_zero _ (norm_ne_zero_iff.mpr (fun e => hw (inner_self_eq_zero.mp e))))
  have hE : ⟪w,A w⟫_ℂ = ((∫ g, ‖⟪v g,w⟫_ℂ‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    have hint : Integrable (fun g => ⟪v g,w⟫_ℂ • v g) μ :=
      ((hv.inner continuous_const).smul hv).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hA, ← integral_inner hint, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with g
    rw [inner_smul_right, ← inner_conj_symm (𝕜 := ℂ) w (v g), Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  intro e
  rw [e, zero_apply, inner_zero_right] at hE
  exact (Complex.ofReal_ne_zero.mpr hp.ne') hE.symm

end Bourg
end

/- For a vector separating x and y, average the rank-one operators for the
orbit of the difference of its two translates. Every nonzero eigenvalue
gives a finite-dimensional invariant space disjoint from the subspace
where the translations by x and y agree. -/
noncomputable section
open MeasureTheory
open scoped ComplexConjugate Classical InnerProductSpace
namespace Bourg

open ContinuousLinearMap Module.End InnerProductSpace

variable {G : Type} [TopologicalSpace G] [AddCommGroup G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G]
variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (U : G → H →ₗᵢ[ℂ] H)
    (hu : ∀ a b x, U (a + b) x = U a (U b x))
    (hz : ∀ x, U 0 x = x)

include μ hu hz in
omit [T2Space G] in
theorem gh_eigen_sep {x y : G} {v : H} (hv : Continuous fun g => U g v)
    (hne : U x v ≠ U y v) :
    ∃ w : H, w ≠ 0 ∧ U x w ≠ U y w ∧
      (∀ d, ∃ c : ℂ, U d w = c • w) ∧ ∃ z : H,
        Continuous (fun g => U g z) ∧ ⟪z,w⟫_ℂ ≠ 0 := by
  let V := U x v - U y v
  let r := fun g => U g V
  have hr (g : G) : r g = U (g+x) v - U (g+y) v := by
    simp only [r, V, map_sub, hu]
  have cr : Continuous r := by
    simp_rw [funext hr]
    exact (hv.comp (continuous_id.add continuous_const)).sub
      (hv.comp (continuous_id.add continuous_const))
  have h0 : r 0 ≠ 0 := by simpa [hr] using sub_ne_zero.mpr hne
  obtain ⟨A, hc, hs, hA⟩ := gh_orbit_symm μ r cr
  have hh := mt (eq_zero_of_forall_hasEigenvalue_eq_zero hc hs).mp
    (gh_orbit_ne μ r cr h0 A hA)
  push Not at hh
  obtain ⟨c, he, hc0⟩ := hh
  let W := eigenspace A.toLinearMap c
  have : FiniteDimensional ℂ W := finite_dimensional_eigenspace hc c hc0
  have hcom (g : G) (w : H) : A (U g w) = U g (A w) := by
    rw [hA, hA, ← LinearIsometry.integral_comp_comm]
    rw [← integral_add_left_eq_self (fun d => ⟪r d,U g w⟫_ℂ • r d) g]
    apply integral_congr_ae
    filter_upwards with d
    simp only [r, hu, LinearIsometry.inner_map_map, map_smul]
  have hw : ghStable U W := by
    intro g w hw
    apply mem_eigenspace_iff.mpr
    change A (U g w) = _
    rw [hcom, show A w = c • w from mem_eigenspace_iff.mp hw, map_smul]
  obtain ⟨w, hw, hw0, hchar⟩ := gh_common U hu hz W (hasEigenvalue_iff.mp he) hw
  have hex : ∃ d, ⟪r d,w⟫_ℂ ≠ 0 := by
    by_contra! h
    have hw' : A w = c • w := mem_eigenspace_iff.mp hw
    rw [hA] at hw'
    simp only [h, zero_smul, integral_zero] at hw'
    exact smul_ne_zero hc0 hw0 hw'.symm
  obtain ⟨d, hd⟩ := hex
  refine ⟨w, hw0, ?_, hchar, r d, ?_, hd⟩
  · intro h
    have h1 (x : G) : ⟪U (d+x) v,w⟫_ℂ = ⟪U d v, U (-x) w⟫_ℂ := by
      simpa only [← hu, add_neg_cancel, hz, add_comm x d] using
        (U x).inner_map_map (U d v) (U (-x) w)
    have h2 : U (-x) w = U (-y) w := by
      apply (U (x + y)).injective
      rw [← hu, ← hu, add_neg_cancel_right, add_comm x y, add_neg_cancel_right, h]
    exact hd (by rw [hr, inner_sub_left, h1, h1, h2, sub_self])
  · change Continuous (fun g => U g (U d V))
    simp_rw [← hu]
    exact cr.comp (continuous_id.add continuous_const)

end Bourg
end

/- Apply this construction in L². A nonzero matrix coefficient against a
continuous orbit makes the resulting eigencharacter continuous. -/
noncomputable section
open MeasureTheory
open scoped ComplexConjugate Classical InnerProductSpace
namespace Bourg

open ContinuousLinearMap Module.End InnerProductSpace

variable {G : Type} [TopologicalSpace G] [AddCommGroup G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G]
variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompactSpace G] [T2Space G] [CompleteSpace H] [MeasurableSpace G] [BorelSpace G] in
theorem gh_eigen_char (U : G → H →ₗᵢ[ℂ] H)
    (hu : ∀ a b x, U (a + b) x = U a (U b x)) (hz : ∀ x, U 0 x = x)
    (w : H) (hw : w ≠ 0) (he : ∀ d, ∃ c : ℂ, U d w = c • w)
    (z : H) (hz' : Continuous fun g => U g z) (hne : ⟪z,w⟫_ℂ ≠ 0) :
    ∃ γ : Dual G, ∀ d, U d w = ch γ d • w := by
  choose a ha using he
  have hnorm (d : G) : ‖a d‖ = 1 := by
    apply mul_right_cancel₀ (norm_ne_zero_iff.mpr hw)
    rw [one_mul, ← norm_smul, ← ha, LinearIsometry.norm_map]
  have hcont : Continuous a := by
    have eq : a = fun d => ⟪U (-d) z,w⟫_ℂ / ⟪z,w⟫_ℂ := by
      funext d
      rw [eq_div_iff hne, ← inner_smul_right, ← ha, ← (U d).inner_map_map (U (-d) z) w,
        ← hu, add_neg_cancel, hz]
    rw [eq]
    exact ((hz'.comp continuous_neg).inner continuous_const).div_const _
  let c : Multiplicative G → Circle := fun d =>
    ⟨a d.toAdd, mem_sphere_zero_iff_norm.mpr (hnorm _)⟩
  let γ : Multiplicative G →ₜ* Circle :=
    { toFun := c
      map_one' := by
        apply Circle.ext
        change a 0 = 1
        apply smul_left_injective ℂ hw
        simpa using (ha 0).symm.trans (hz w)
      map_mul' := by
        intro d e
        apply Circle.ext
        change a (d.toAdd + e.toAdd) = a d.toAdd * a e.toAdd
        apply smul_left_injective ℂ hw
        change a (d.toAdd + e.toAdd) • w = (a d.toAdd * a e.toAdd) • w
        rw [← ha, hu, ha e.toAdd, map_smul, ha d.toAdd, mul_smul, smul_comm]
      continuous_toFun := (hcont.comp continuous_toAdd).subtype_mk _ }
  exact ⟨γ, ha⟩

def ghTrans (p : ENNReal) [Fact (1 ≤ p)] (g : G) : Lp ℂ p μ →ₗᵢ[ℂ] Lp ℂ p μ :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x => g + x) (measurePreserving_add_left μ g)

def ghShift (v : C(G, ℂ)) : C(G, C(G, ℂ)) :=
  ContinuousMap.curry ⟨fun p => v (p.1 + p.2), v.continuous.comp continuous_add⟩

omit [CompactSpace G] [T2Space G] in
theorem ghTrans_add (p : ENNReal) [Fact (1 ≤ p)] (a b : G) (v : Lp ℂ p μ) :
    ghTrans μ p (a+b) v = ghTrans μ p a (ghTrans μ p b v) := by
  have eq : (fun x => a + b + x) = (fun x => b + x) ∘ (fun x => a + x) := by
    funext x
    exact (congrArg (· + x) (add_comm a b)).trans (add_assoc b a x)
  change Lp.compMeasurePreserving (fun x => a + b + x) _ v = _
  simp only [eq]
  exact Lp.compMeasurePreserving_comp_apply v (measurePreserving_add_left μ b)
    (measurePreserving_add_left μ a)

omit [CompactSpace G] [T2Space G] in
theorem ghTrans_zero (p : ENNReal) [Fact (1 ≤ p)] (v : Lp ℂ p μ) :
    ghTrans μ p 0 v = v := by
  apply (ghTrans μ p 0).injective
  rw [← ghTrans_add, zero_add]

omit [T2Space G] in
theorem ghTrans_inc (p : ENNReal) [Fact (1 ≤ p)] (v : C(G, ℂ)) (g : G) :
    ghTrans μ p g (ContinuousMap.toLp p μ ℂ v) =
      ContinuousMap.toLp p μ ℂ (ghShift v g) := by
  rfl

include μ in
theorem gh_sep {x y : G} (h : x ≠ y) : ∃ γ : Dual G, ch γ x ≠ ch γ y := by
  obtain ⟨f, hx, hy, _⟩ := exists_continuous_zero_one_of_isClosed
    isClosed_singleton isClosed_singleton (Set.disjoint_singleton.mpr h)
  let v : C(G, ℂ) := ⟨fun x => f x, Complex.continuous_ofReal.comp f.continuous⟩
  let I : C(G, ℂ) →L[ℂ] Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ
  have hv : Continuous fun g => ghTrans μ 2 g (I v) :=
    I.continuous.comp (ghShift v).continuous
  have hne : ghTrans μ 2 x (I v) ≠ ghTrans μ 2 y (I v) := by
    intro e
    have ee : ghShift v x = ghShift v y := ContinuousMap.toLp_injective μ
      (p := 2) (𝕜 := ℂ) e
    have eh : f (x + 0) = f (y + 0) :=
      Complex.ofReal_injective (congrArg (fun a : C(G, ℂ) => a 0) ee)
    have hx' : f x = 0 := hx (Set.mem_singleton x)
    have hy' : f y = 1 := hy (Set.mem_singleton y)
    simp [hx', hy'] at eh
  obtain ⟨w, hw, hxy, hchar, z, hz, hzw⟩ :=
    gh_eigen_sep μ (ghTrans μ 2) (ghTrans_add μ 2) (ghTrans_zero μ 2) hv hne
  obtain ⟨γ, hγ⟩ :=
    gh_eigen_char (ghTrans μ 2) (ghTrans_add μ 2) (ghTrans_zero μ 2) w hw hchar z hz hzw
  exact ⟨γ, fun e => hxy (by rw [hγ, hγ, e])⟩

end Bourg
end

/- The linear span of any subgroup of the dual is a star subalgebra.
Point separation gives uniform density for the whole dual. -/
noncomputable section
open MeasureTheory
open scoped ComplexConjugate Classical InnerProductSpace
namespace Bourg

variable {G : Type} [TopologicalSpace G] [AddCommGroup G]

theorem gh_ch_add (γ : Dual G) (g x : G) : ch γ (g + x) = ch γ g * ch γ x := by
  change (γ (Multiplicative.ofAdd g * Multiplicative.ofAdd x) : ℂ) = _
  rw [map_mul, Circle.coe_mul]
  rfl

theorem gh_ch_mul (γ δ : Dual G) : ch (γ * δ) = ch γ * ch δ := rfl

theorem gh_ch_inv (γ : Dual G) : ch γ⁻¹ = star (ch γ) := by
  ext x
  exact Circle.coe_inv_eq_conj (γ (Multiplicative.ofAdd x))

theorem gh_ch_one : ch (1 : Dual G) = 1 := rfl

theorem gh_ch_cancel (γ : Dual G) (x : G) : ch γ x * conj (ch γ x) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h : ‖ch γ x‖ = 1 := Circle.norm_coe _
  simp [h]

def ghPoly (S : Set (Dual G)) : Submodule ℂ C(G, ℂ) := Submodule.span ℂ (ch '' S)

theorem gh_mul (H : Subgroup (Dual G)) {f g : C(G, ℂ)}
    (hf : f ∈ ghPoly (H : Set (Dual G))) (hg : g ∈ ghPoly (H : Set (Dual G))) :
    f * g ∈ ghPoly (H : Set (Dual G)) := by
  let W := ghPoly (H : Set (Dual G))
  induction hf using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨γ,hγ,rfl⟩ := hx
    induction hg using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨δ,hδ,rfl⟩ := hy
      exact Submodule.subset_span ⟨γ * δ, H.mul_mem hγ hδ, rfl⟩
    | zero => rw [mul_zero]; exact W.zero_mem
    | add u v _ _ hu hv => rw [mul_add]; exact W.add_mem hu hv
    | smul c u _ hu => rw [mul_smul_comm]; exact W.smul_mem _ hu
  | zero => rw [zero_mul]; exact W.zero_mem
  | add u v _ _ hu hv => rw [add_mul]; exact W.add_mem hu hv
  | smul c u _ hu => rw [smul_mul_assoc]; exact W.smul_mem _ hu

def ghAlg (H : Subgroup (Dual G)) : StarSubalgebra ℂ C(G, ℂ) where
  carrier := ghPoly (H : Set (Dual G))
  mul_mem' := gh_mul H
  one_mem' := Submodule.subset_span ⟨1, H.one_mem, gh_ch_one⟩
  add_mem' := (ghPoly (H : Set (Dual G))).add_mem
  zero_mem' := (ghPoly (H : Set (Dual G))).zero_mem
  algebraMap_mem' := by
    intro c
    rw [Algebra.algebraMap_eq_smul_one]
    exact (ghPoly (H : Set (Dual G))).smul_mem c
      (Submodule.subset_span ⟨1, H.one_mem, gh_ch_one⟩)
  star_mem' := by
    intro f hf
    let W := ghPoly (H : Set (Dual G))
    change f ∈ W at hf
    change star f ∈ W
    induction hf using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨γ,hγ,rfl⟩ := hx
      exact Submodule.subset_span ⟨γ⁻¹, H.inv_mem hγ, gh_ch_inv γ⟩
    | zero => rw [star_zero]; exact W.zero_mem
    | add u v _ _ hu hv => rw [star_add]; exact W.add_mem hu hv
    | smul c u _ hu => rw [star_smul]; exact W.smul_mem _ hu

variable [CompactSpace G]

omit [AddCommGroup G] in
theorem gh_star_dense {A : StarSubalgebra ℂ C(G, ℂ)} (h : A.SeparatesPoints) :
    Dense (A : Set C(G, ℂ)) := by
  have ha := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A h
  intro f
  exact StarSubalgebra.eq_top_iff.mp ha f

theorem gh_poly_dense_of_sep (h : ∀ {x y : G}, x ≠ y → ∃ γ : Dual G, ch γ x ≠ ch γ y) :
    Dense (ghPoly (Set.univ : Set (Dual G)) : Set C(G, ℂ)) := by
  let A := ghAlg (⊤ : Subgroup (Dual G))
  have hs : A.SeparatesPoints := by
    intro x y hne
    obtain ⟨γ, hγ⟩ := h hne
    have hm : ch γ ∈ A := by
      change ch γ ∈ ghPoly ((⊤ : Subgroup (Dual G)) : Set (Dual G))
      exact Submodule.subset_span ⟨γ, Subgroup.mem_top γ, rfl⟩
    exact ⟨_, ⟨ch γ, hm, rfl⟩, hγ⟩
  exact gh_star_dense hs

end Bourg
end

noncomputable section
open MeasureTheory
open scoped ComplexConjugate Classical InnerProductSpace
namespace Bourg

variable {G : Type} [TopologicalSpace G] [AddCommGroup G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G]
variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure]

omit [CompactSpace G] [T2Space G] in
theorem cf_ch (γ δ : Dual G) :
    cf μ γ (ch δ) = if γ = δ then (mass μ : ℂ) else 0 := by
  split
  · next e =>
      subst δ
      simp only [cf, gh_ch_cancel, integral_const, mass, Complex.real_smul, mul_one]
  · next h =>
      have hn : ∃ x, ch γ x ≠ ch δ x := by
        by_contra! he
        exact h (PontryaginDual.ext fun x => Circle.ext (he x.toAdd))
      obtain ⟨x, hx⟩ := hn
      have he : ch δ x * conj (ch γ x) * cf μ γ (ch δ) = cf μ γ (ch δ) := by
        unfold cf
        rw [← integral_const_mul, ← integral_add_left_eq_self
          (fun y => ch δ y * conj (ch γ y)) x]
        apply integral_congr_ae
        filter_upwards with y
        rw [gh_ch_add, gh_ch_add, map_mul]
        ring
      by_contra h0
      apply hx
      have e := mul_right_cancel₀ h0 (he.trans (one_mul _).symm)
      calc
        ch γ x = (ch δ x * conj (ch γ x)) * ch γ x := by rw [e, one_mul]
        _ = ch δ x * (ch γ x * conj (ch γ x)) := by ring
        _ = ch δ x := by rw [gh_ch_cancel, mul_one]

end Bourg
end

/- Character averages of translated functions lie on the corresponding
one-dimensional lines and preserve closed invariant subspaces. -/
noncomputable section
open MeasureTheory
open scoped ComplexConjugate Classical InnerProductSpace
namespace Bourg

variable {G : Type} [TopologicalSpace G] [AddCommGroup G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G]
variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure]

theorem gh_inc_dense : DenseRange (inc μ) :=
  ContinuousMap.toLp_denseRange ℂ μ ℂ (by simp)

theorem gh_orbit_cont (v : L μ) : Continuous (fun g => ghTrans μ 1 g v) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  obtain ⟨f, hf⟩ := (gh_inc_dense μ).exists_dist_lt v (show 0 < ε / 3 by positivity)
  have h : Continuous (fun g => ghTrans μ 1 g (inc μ f)) :=
    (inc μ).continuous.comp (ghShift f).continuous
  filter_upwards [Metric.continuousAt_iff'.mp (h.continuousAt (x := x)) (ε / 3)
    (by positivity)] with g hg
  have h1 := dist_triangle (ghTrans μ 1 g v) (ghTrans μ 1 g (inc μ f)) (ghTrans μ 1 x v)
  have h2 := dist_triangle (ghTrans μ 1 g (inc μ f))
    (ghTrans μ 1 x (inc μ f)) (ghTrans μ 1 x v)
  rw [(ghTrans μ 1 g).isometry.dist_eq] at h1
  rw [(ghTrans μ 1 x).isometry.dist_eq, dist_comm (inc μ f) v] at h2
  linarith

def ghAvg (γ : Dual G) (v : L μ) : L μ :=
  ∫ g, conj (ch γ g) • ghTrans μ 1 g v ∂μ

theorem gh_avg_cont (γ : Dual G) : Continuous (ghAvg μ γ) := by
  have hi (v : L μ) : Integrable (fun g => conj (ch γ g) • ghTrans μ 1 g v) μ :=
    (((ch γ).continuous.star).smul (gh_orbit_cont μ v)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  apply Metric.continuous_iff.mpr
  intro x ε hε
  have hp : 0 < mass μ := by
    unfold mass
    exact measureReal_univ_pos
  refine ⟨ε / mass μ, div_pos hε hp, ?_⟩
  intro y hy
  have hb : ∀ᵐ g ∂μ,
      ‖conj (ch γ g) • ghTrans μ 1 g y - conj (ch γ g) • ghTrans μ 1 g x‖ ≤ dist y x := by
    filter_upwards with g
    rw [← smul_sub, ← map_sub, norm_smul, LinearIsometry.norm_map, RCLike.norm_conj,
      show ‖ch γ g‖ = 1 from Circle.norm_coe _, one_mul, dist_eq_norm_sub]
  rw [dist_eq_norm_sub, ghAvg, ghAvg, ← integral_sub (hi y) (hi x)]
  exact lt_of_le_of_lt (norm_integral_le_of_norm_le_const hb) ((lt_div_iff₀ hp).mp hy)

omit [T2Space G] in
theorem gh_avg_inc (γ : Dual G) (f : C(G, ℂ)) :
    ghAvg μ γ (inc μ f) = cf μ γ f • inc μ (ch γ) := by
  let V : G → C(G, ℂ) := fun g => conj (ch γ g) • ghShift f g
  have hc : Continuous V := (ch γ).continuous.star.smul (ghShift f).continuous
  have hi := hc.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have he : (∫ g, V g ∂μ) = cf μ γ f • ch γ := by
    ext x
    rw [ContinuousMap.integral_apply hi, ContinuousMap.smul_apply, smul_eq_mul, cf,
      ← integral_mul_const, ← integral_add_left_eq_self (fun y => f y * conj (ch γ y) * ch γ x) x]
    apply integral_congr_ae
    filter_upwards with g
    change conj (ch γ g) * f (g + x) = _
    rw [gh_ch_add, map_mul, add_comm x g]
    calc
      _ = conj (ch γ g) * f (g + x) * (ch γ x * conj (ch γ x)) := by
        rw [gh_ch_cancel, mul_one]
      _ = _ := by ring
  rw [← map_smul, ← he, ← (inc μ).integral_comp_comm hi, ghAvg]
  apply integral_congr_ae
  filter_upwards with g
  exact (map_smul (inc μ) (conj (ch γ g)) (ghShift f g)).symm

theorem gh_avg_line (γ : Dual G) (v : L μ) :
    ghAvg μ γ v ∈ ℂ ∙ inc μ (ch γ) := by
  let W := ℂ ∙ inc μ (ch γ)
  exact (gh_inc_dense μ).induction_on (p := fun v => ghAvg μ γ v ∈ W) v
    (W.closed_of_finiteDimensional.preimage (gh_avg_cont μ γ))
    (fun f => by rw [gh_avg_inc]; exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩)

theorem gh_avg_in (E : Submodule ℂ (L μ)) (hc : IsClosed (E : Set (L μ)))
    (hi : ∀ (g : G), ∀ f ∈ E, Lp.compMeasurePreserving (fun x => g + x)
      (measurePreserving_add_left μ g) f ∈ E)
    (γ : Dual G) (v : L μ) (hv : v ∈ E) :
    ghAvg μ γ v ∈ E := by
  exact gh_int_mem μ E hc ((ch γ).continuous.star.smul (gh_orbit_cont μ v))
    (fun g => E.smul_mem _ (hi g v hv))

end Bourg
end

noncomputable section
open MeasureTheory
open scoped ComplexConjugate Classical InnerProductSpace
namespace Bourg

variable {G : Type} [TopologicalSpace G] [AddCommGroup G]
    [CompactSpace G]
variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure]

def ghInt : C(G, ℂ) →L[ℂ] ℂ := by
  have hi (f : C(G, ℂ)) : Integrable f μ :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let A : C(G, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ x, f x ∂μ
      map_add' := fun f g => integral_add (hi f) (hi g)
      map_smul' := fun c f => integral_const_mul c f }
  refine A.mkContinuous (mass μ) ?_
  intro f
  rw [mul_comm]
  exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall f.norm_coe_le_norm)

theorem ghInt_apply (f : C(G, ℂ)) : ghInt μ f = ∫ x, f x ∂μ := rfl

theorem gh_cf_unique (hd : Dense (ghPoly (Set.univ : Set (Dual G)) : Set C(G, ℂ)))
    (f : C(G, ℂ)) (h : ∀ γ, cf μ γ f = 0) : f 0 = 0 := by
  have hcl : IsClosed {g : C(G, ℂ) | ghInt μ (f * g) = 0} :=
    isClosed_eq ((ghInt μ).continuous.comp (continuous_const.mul continuous_id)) continuous_const
  have hzero : ghInt μ (f * star f) = 0 := by
    apply closure_minimal _ hcl (hd (star f))
    intro g hg
    change ghInt μ (f * g) = 0
    change g ∈ ghPoly (Set.univ : Set (Dual G)) at hg
    induction hg using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨γ, _, rfl⟩ := hx
      rw [← inv_inv γ, gh_ch_inv (γ⁻¹)]
      exact h γ⁻¹
    | zero => rw [mul_zero, map_zero]
    | add a b _ _ ha hb => rw [mul_add, map_add, ha, hb, zero_add]
    | smul c a _ ha => rw [mul_smul_comm, map_smul, ha, smul_zero]
  have hh : ghInt μ (f * star f) = ((∫ x, ‖f x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [ghInt_apply, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with x
    change f x * conj (f x) = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  by_contra hn
  have hp : 0 < ∫ x, ‖f x‖ ^ 2 ∂μ :=
    (f.continuous.norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _) (fun _ => sq_nonneg _) (x := 0)
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))
  exact (Complex.ofReal_ne_zero.mpr hp.ne') (hh.symm.trans hzero)

end Bourg
end

/- Separate a vector from the proposed closed span by a functional. Its
translation coefficients form a continuous function with zero Fourier
coefficients, so the functional vanishes on that vector. -/
noncomputable section
open MeasureTheory
open scoped ComplexConjugate Classical InnerProductSpace
namespace Bourg

variable {G : Type} [TopologicalSpace G] [AddCommGroup G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G]
variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure]

theorem gh_from_avg (hd : Dense (ghPoly (Set.univ : Set (Dual G)) : Set C(G, ℂ)))
    (W : Submodule ℂ (L μ)) (hw : IsClosed (W : Set (L μ))) (v : L μ)
    (h : ∀ γ, ghAvg μ γ v ∈ W) : v ∈ W := by
  by_contra hv
  have : IsClosed (W : Set (L μ)) := hw
  have hn : W.mkQL v ≠ 0 := fun e => hv ((Submodule.Quotient.mk_eq_zero W).mp e)
  obtain ⟨φ, _, hφ⟩ := exists_dual_vector ℂ (W.mkQL v) (norm_ne_zero_iff.mpr hn)
  let A := φ.comp W.mkQL
  let f : C(G, ℂ) := ⟨fun g => A (ghTrans μ 1 g v),
    A.continuous.comp (gh_orbit_cont μ v)⟩
  have hcf (γ : Dual G) : cf μ γ f = 0 := by
    have hi : Integrable (fun g => conj (ch γ g) • ghTrans μ 1 g v) μ :=
      ((ch γ).continuous.star.smul (gh_orbit_cont μ v)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    calc
      _ = A (ghAvg μ γ v) := by
        rw [cf, ghAvg, ← A.integral_comp_comm hi]
        apply integral_congr_ae
        filter_upwards with g
        rw [map_smul, smul_eq_mul, mul_comm]
        rfl
      _ = φ (W.mkQL (ghAvg μ γ v)) := rfl
      _ = 0 := by
        have hz : W.mkQL (ghAvg μ γ v) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr (h γ)
        rw [hz, map_zero]
  have hz := gh_cf_unique μ hd f hcf
  change φ (W.mkQL (ghTrans μ 1 0 v)) = 0 at hz
  rw [ghTrans_zero, hφ] at hz
  exact (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn)) hz

theorem harmonic (E : Submodule ℂ (L μ)) (hc : IsClosed (E : Set (L μ)))
    (hi : ∀ (g : G), ∀ f ∈ E, Lp.compMeasurePreserving (fun x => g + x)
      (measurePreserving_add_left μ g) f ∈ E) :
    E = (Submodule.span ℂ ((fun γ => inc μ (ch γ)) '' freq μ E)).topologicalClosure ∧
      ∀ γ ∉ freq μ E, ∀ f, inc μ f ∈ E → cf μ γ f = 0 := by
  let W := Submodule.span ℂ ((fun γ => inc μ (ch γ)) '' freq μ E)
  have mem (γ : Dual G) (c : ℂ) (h : c • inc μ (ch γ) ∈ E) (hc : c ≠ 0) :
      γ ∈ freq μ E := by
    change inc μ (ch γ) ∈ E
    simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using E.smul_mem c⁻¹ h
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · intro v hv
    apply gh_from_avg μ (gh_poly_dense_of_sep (gh_sep μ)) W.topologicalClosure
      W.isClosed_topologicalClosure v
    intro γ
    obtain ⟨c, he⟩ := Submodule.mem_span_singleton.mp (gh_avg_line μ γ v)
    have hA := gh_avg_in μ E hc hi γ v hv
    rw [← he] at hA ⊢
    apply W.le_topologicalClosure
    by_cases h0 : c = 0
    · rw [h0, zero_smul]
      exact W.zero_mem
    exact W.smul_mem c (Submodule.subset_span ⟨γ, mem γ c hA h0, rfl⟩)
  · have hwe : W ≤ E := by
      apply Submodule.span_le.mpr
      rintro _ ⟨γ, hγ, rfl⟩
      exact hγ
    exact closure_minimal hwe hc
  · intro γ hγ f hf
    have hh := gh_avg_in μ E hc hi γ _ hf
    rw [gh_avg_inc] at hh
    exact Classical.byContradiction (fun hn => hγ (mem γ _ hh hn))

theorem gh_span_dense :
    (Submodule.span ℂ (Set.range fun γ : Dual G => inc μ (ch γ))).topologicalClosure = ⊤ := by
  have h := (harmonic μ ⊤ isClosed_univ
    (fun _ _ _ => Submodule.mem_top)).1.symm
  have htop : freq μ ⊤ = Set.univ := rfl
  rw [htop, Set.image_univ] at h
  exact h

end Bourg
end

/- Continuous functions of a member of a star subalgebra belong to its
uniform closure. Apply this to a regularized conjugate sign. -/
noncomputable section
open MeasureTheory
open scoped ComplexConjugate Classical InnerProductSpace
namespace Bourg

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

theorem gh_comp_in_closure (A : StarSubalgebra ℂ C(X, ℂ)) {g : C(X, ℂ)} (hg : g ∈ A)
    (φ : C(ℂ, ℂ)) : φ.comp g ∈ A.topologicalClosure := by
  let s := Set.range g
  have : CompactSpace s := isCompact_iff_compactSpace.mp (isCompact_range g.continuous)
  let v : C(X, s) := ⟨Set.rangeFactorization g, g.continuous.rangeFactorization⟩
  let B := A.topologicalClosure
  have hm : g ∈ B := A.le_topologicalClosure hg
  have ind (u : C(s, ℂ)) : u.comp v ∈ B := by
    induction u using ContinuousMap.induction_on_of_compact with
    | const r => exact B.algebraMap_mem r
    | id => exact hm
    | star_id => exact star_mem hm
    | add f h hf hh => exact B.add_mem hf hh
    | mul f h hf hh => exact B.mul_mem hf hh
    | frequently u hu =>
      have hc : Continuous (fun f : C(s, ℂ) => f.comp v) := by
        apply ContinuousMap.continuous_of_continuous_uncurry
        exact continuous_fst.eval (v.continuous.comp continuous_snd)
      have hcl : IsClosed {f : C(s, ℂ) | f.comp v ∈ B} :=
        A.isClosed_topologicalClosure.preimage hc
      exact hcl.closure_subset (mem_closure_iff_frequently.mpr hu)
  exact ind (φ.restrict s)

def ghSign {t : ℝ} (ht : 0 < t) : C(ℂ, ℂ) :=
  ⟨fun z => conj z / ((‖z‖ + t : ℝ) : ℂ), by
    refine continuous_star.div (Complex.continuous_ofReal.comp
      (continuous_norm.add continuous_const)) ?_
    intro z
    exact Complex.ofReal_ne_zero.mpr (add_pos_of_nonneg_of_pos (norm_nonneg _) ht).ne'⟩

theorem gh_sign_norm {t : ℝ} (ht : 0 < t) (z : ℂ) : ‖ghSign ht z‖ ≤ 1 := by
  change ‖conj z / ((‖z‖ + t : ℝ) : ℂ)‖ ≤ 1
  have h : 0 < ‖z‖ + t := add_pos_of_nonneg_of_pos (norm_nonneg _) ht
  rw [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h,
    div_le_one h]
  exact le_add_of_nonneg_right ht.le

theorem gh_sign_re {t : ℝ} (ht : 0 < t) (z : ℂ) :
    ‖z‖ ≤ (z * ghSign ht z).re + t := by
  change ‖z‖ ≤ (z * (conj z / ((‖z‖ + t : ℝ) : ℂ))).re + t
  have hp : 0 < ‖z‖ + t := add_pos_of_nonneg_of_pos (norm_nonneg _) ht
  rw [← mul_div_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_div, Complex.ofReal_re, ← sub_le_iff_le_add, le_div_iff₀ hp]
  nlinarith [sq_nonneg t]

end Bourg
end

/- Testing against the regularized sign shows that adding an orthogonal
polynomial cannot decrease the L¹ norm of a subgroup polynomial. -/
noncomputable section
open MeasureTheory
open scoped ComplexConjugate Classical InnerProductSpace
namespace Bourg

variable {G : Type} [TopologicalSpace G] [AddCommGroup G]
    [CompactSpace G]
variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure]

theorem gh_inc_norm (f : C(G, ℂ)) : ‖inc μ f‖ = size μ f := by
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp μ f (p := 1) (𝕜 := ℂ)] with x hx
  exact congrArg norm hx

theorem gh_norm_test {t : ℝ} (ht : 0 < t) (f : C(G, ℂ)) :
    size μ f ≤ ‖ghInt μ (f * (ghSign ht).comp f)‖ + t * mass μ := by
  let g := f * (ghSign ht).comp f
  have hi : Integrable g μ := g.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hf : Integrable (fun x => ‖f x‖) μ := f.continuous.norm.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hr : Integrable (fun x => (g x).re) μ :=
    (Complex.continuous_re.comp g.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    size μ f ≤ ∫ x, (g x).re + t ∂μ :=
      integral_mono hf (hr.add (integrable_const t)) (fun x => gh_sign_re ht (f x))
    _ = (ghInt μ g).re + t * mass μ := by
      rw [integral_add hr (integrable_const t), integral_const, ghInt_apply, smul_eq_mul,
        mass, mul_comm t]
      exact congrArg (fun r : ℝ => r + μ.real Set.univ * t) (integral_re hi)
    _ ≤ ‖ghInt μ g‖ + t * mass μ := add_le_add_left (Complex.re_le_norm _) _

theorem gh_norm_dom (g h : C(G, ℂ)) (A : StarSubalgebra ℂ C(G, ℂ)) (hg : g ∈ A)
    (hh : ∀ f ∈ A, ghInt μ (h * f) = 0) : ‖inc μ g‖ ≤ ‖inc μ (g + h)‖ := by
  rw [gh_inc_norm, gh_inc_norm]
  apply le_of_forall_pos_le_add
  intro ε hε
  have hp : 0 < mass μ := measureReal_univ_pos
  let t := ε / mass μ
  have ht : 0 < t := div_pos hε hp
  let u := (ghSign ht).comp g
  have hu : ghInt μ (h * u) = 0 := by
    have hcl : IsClosed {f : C(G, ℂ) | ghInt μ (h * f) = 0} :=
      isClosed_eq ((ghInt μ).continuous.comp (continuous_const.mul continuous_id)) continuous_const
    exact closure_minimal (fun f hf => hh f hf) hcl (gh_comp_in_closure A hg (ghSign ht))
  have hb : ‖ghInt μ (g * u)‖ ≤ size μ (g + h) := by
    have he : ghInt μ ((g + h) * u) = ghInt μ (g * u) := by
      rw [add_mul, map_add, hu, add_zero]
    rw [← he, ghInt_apply]
    apply norm_integral_le_of_norm_le ((g+h).continuous.norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    filter_upwards with x
    rw [ContinuousMap.mul_apply, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (gh_sign_norm ht (g x))
  exact (gh_norm_test μ ht g).trans (add_le_add hb (div_mul_cancel₀ ε hp.ne').le)

end Bourg
end

noncomputable section
open MeasureTheory
open scoped ComplexConjugate Classical InnerProductSpace
namespace Bourg

variable {G : Type} [TopologicalSpace G] [AddCommGroup G] [IsTopologicalAddGroup G]
    [CompactSpace G]
variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure]

theorem gh_orth_char (H : Subgroup (Dual G)) {δ γ : Dual G}
    (hδ : δ ∉ H) (hγ : γ ∈ H) :
    ghInt μ (ch δ * ch γ) = 0 := by
  have hn : γ⁻¹ ≠ δ := fun e => hδ (e ▸ H.inv_mem hγ)
  have hh := cf_ch μ γ⁻¹ δ
  rw [if_neg hn] at hh
  have he : ch γ = star (ch γ⁻¹) := by rw [← gh_ch_inv, inv_inv]
  rw [he]
  exact hh

theorem gh_orth (H : Subgroup (Dual G)) (h : C(G, ℂ))
    (hh : h ∈ ghPoly (H : Set (Dual G))ᶜ) :
    ∀ f ∈ ghAlg H, ghInt μ (h * f) = 0 := by
  intro f hf
  change f ∈ ghPoly (H : Set (Dual G)) at hf
  induction hh using Submodule.span_induction with
  | mem _ hδ =>
    obtain ⟨δ, hδ, rfl⟩ := hδ
    induction hf using Submodule.span_induction with
    | mem _ hγ =>
      obtain ⟨γ, hγ, rfl⟩ := hγ
      exact gh_orth_char μ H hδ hγ
    | zero => rw [mul_zero, map_zero]
    | add x y _ _ hx hy => rw [mul_add, map_add, hx, hy, zero_add]
    | smul c x _ hx => rw [mul_smul_comm, map_smul, hx, smul_zero]
  | zero => rw [zero_mul, map_zero]
  | add x y _ _ hx hy => rw [add_mul, map_add, hx, hy, zero_add]
  | smul c x _ hx => rw [smul_mul_assoc, map_smul, hx, smul_zero]

end Bourg
end

/- The sum of two polynomials supported inside and outside a subgroup gives
a dense linear parametrization. Modulate both terms by the same character
and extend the projection onto the first term using the norm estimate. -/
noncomputable section
open MeasureTheory
open scoped ComplexConjugate Classical InnerProductSpace
namespace Bourg

variable {G : Type} [TopologicalSpace G] [AddCommGroup G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G]
variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure]

omit [T2Space G] [IsTopologicalAddGroup G] in
theorem gh_dense_range {V : Type} [AddCommGroup V] [Module ℂ V] (e : V →ₗ[ℂ] L μ)
    (hd : Dense (ghPoly (Set.univ : Set (Dual G)) : Set C(G, ℂ)))
    (hi : DenseRange (inc μ)) (he : ∀ γ, inc μ (ch γ) ∈ LinearMap.range e) :
    DenseRange e := by
  intro v
  have hcl := isClosed_closure (s := Set.range e)
  apply hi.induction_on (p := fun v => v ∈ closure (Set.range e)) v hcl
  intro f
  apply closure_minimal _ (hcl.preimage (inc μ).continuous) (hd f)
  intro g hg
  apply subset_closure
  have h : ghPoly (Set.univ : Set (Dual G)) ≤
      (LinearMap.range e).comap (inc μ).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨γ, _, rfl⟩
    exact he γ
  exact h hg

omit [T2Space G] [IsTopologicalAddGroup G] in
theorem gh_proj (H : Subgroup (Dual G)) (a : Dual G)
    (hd : Dense (ghPoly (Set.univ : Set (Dual G)) : Set C(G, ℂ)))
    (hi : DenseRange (inc μ))
    (hn : ∀ g ∈ ghPoly (H : Set (Dual G)), ∀ h ∈ ghPoly (H : Set (Dual G))ᶜ,
      ‖inc μ (ch a * g)‖ ≤ ‖inc μ (ch a * (g + h))‖) :
    ∃ P : L μ →L[ℂ] L μ, ‖P‖ ≤ 1 ∧ ∀ γ, P (inc μ (ch γ)) =
      if a⁻¹ * γ ∈ H then inc μ (ch γ) else 0 := by
  let A := ghPoly (H : Set (Dual G))
  let B := ghPoly (H : Set (Dual G))ᶜ
  let Q : C(G, ℂ) →ₗ[ℂ] L μ :=
    { toFun := fun f => inc μ (ch a * f)
      map_add' := by intro f g; rw [mul_add, map_add]
      map_smul' := by intro c f; rw [mul_smul_comm, map_smul]; rfl }
  let T : A × B →ₗ[ℂ] C(G, ℂ) := A.subtype.comp (LinearMap.fst ℂ A B)
  let S : A × B →ₗ[ℂ] C(G, ℂ) := B.subtype.comp (LinearMap.snd ℂ A B)
  let p := Q.comp T
  let e := Q.comp (T + S)
  have eqe (u : A × B) : e u = inc μ (ch a * ((u.1 : C(G, ℂ)) + (u.2 : C(G, ℂ)))) := rfl
  have eqp (u : A × B) : p u = inc μ (ch a * (u.1 : C(G, ℂ))) := rfl
  have bound : ∀ u, ‖p u‖ ≤ 1 * ‖e u‖ := by
    intro u
    rw [one_mul]
    exact hn u.1 u.1.property u.2 u.2.property
  have ex (γ : Dual G) : ∃ u, e u = inc μ (ch γ) ∧
      p u = if a⁻¹ * γ ∈ H then inc μ (ch γ) else 0 := by
    by_cases h : a⁻¹ * γ ∈ H
    · let u : A := ⟨_, Submodule.subset_span ⟨_, h, rfl⟩⟩
      refine ⟨(u,0), ?_⟩
      rw [if_pos h, eqe, eqp]
      change inc μ (ch a * (ch (a⁻¹ * γ) + 0)) = inc μ (ch γ) ∧
        inc μ (ch a * ch (a⁻¹ * γ)) = inc μ (ch γ)
      rw [add_zero, ← gh_ch_mul, mul_inv_cancel_left]
      exact ⟨rfl, rfl⟩
    · let u : B := ⟨_, Submodule.subset_span ⟨_, h, rfl⟩⟩
      refine ⟨(0,u), ?_⟩
      rw [if_neg h, eqe, eqp]
      change inc μ (ch a * (0 + ch (a⁻¹ * γ))) = inc μ (ch γ) ∧
        inc μ (ch a * 0) = 0
      rw [zero_add, ← gh_ch_mul, mul_inv_cancel_left, mul_zero, map_zero]
      exact ⟨rfl, rfl⟩
  have hdense : DenseRange e := by
    apply gh_dense_range μ e hd hi
    intro γ
    obtain ⟨u, hu, _⟩ := ex γ
    exact ⟨u, hu⟩
  refine ⟨p.extendOfNorm e, LinearMap.opNorm_extendOfNorm_le hdense zero_le_one bound,
    fun γ => ?_⟩
  obtain ⟨u, hu, hp⟩ := ex γ
  exact (congrArg (p.extendOfNorm e) hu.symm).trans
    ((LinearMap.extendOfNorm_eq (f := p) hdense ⟨1, bound⟩ u).trans hp)

omit [T2Space G] [IsTopologicalAddGroup G] in
theorem gh_mod_norm (a : Dual G) (g : C(G, ℂ)) :
    ‖inc μ (ch a * g)‖ = ‖inc μ g‖ := by
  rw [gh_inc_norm, gh_inc_norm, size, size]
  apply integral_congr_ae
  filter_upwards with x
  rw [ContinuousMap.mul_apply, norm_mul, show ‖ch a x‖ = 1 from Circle.norm_coe _, one_mul]

theorem gh_coset_contraction (H : Subgroup (Dual G)) (a : Dual G) :
    ∃ P : L μ →L[ℂ] L μ, ‖P‖ ≤ 1 ∧ ∀ γ, P (inc μ (ch γ)) =
      if a⁻¹ * γ ∈ H then inc μ (ch γ) else 0 := by
  apply gh_proj μ H a (gh_poly_dense_of_sep (gh_sep μ)) (gh_inc_dense μ)
  intro g hg h hh
  rw [gh_mod_norm, gh_mod_norm]
  exact gh_norm_dom μ g h (ghAlg H) hg (gh_orth μ H h hh)

theorem coset_proj (H : Subgroup (Dual G)) (a : Dual G) :
    ∃ P : L μ →L[ℂ] L μ, ∀ γ, P (inc μ (ch γ)) =
      if a⁻¹ * γ ∈ H then inc μ (ch γ) else 0 := by
  obtain ⟨P, _, hp⟩ := gh_coset_contraction μ H a
  exact ⟨P, hp⟩

end Bourg
end

/-! ## The finite coset criterion -/

noncomputable section
open MeasureTheory
open scoped Classical
namespace Bourg

variable {G : Type} [TopologicalSpace G] [AddCommGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure]

theorem gE_multiplier
    (hp : ∀ (H : Subgroup (Dual G)) (a : Dual G), ∃ P : L μ →L[ℂ] L μ,
      ∀ γ, P (inc μ (ch γ)) = if a⁻¹ * γ ∈ H then inc μ (ch γ) else 0)
    (S : Set (Dual G)) (s : Finset (Subgroup (Dual G) × Dual G)) (T : Set (Dual G))
    (hd : ∀ γ ∈ T, ∀ δ ∈ T, (∀ i ∈ s, i.2⁻¹ * γ ∈ i.1 ↔ i.2⁻¹ * δ ∈ i.1) →
      (γ ∈ S ↔ δ ∈ S)) :
    ∃ P : L μ →L[ℂ] L μ, ∀ γ ∈ T, P (inc μ (ch γ)) = if γ ∈ S then inc μ (ch γ) else 0 := by
  induction s using Finset.induction_on generalizing T with
  | empty =>
    by_cases h : ∃ γ ∈ T, γ ∈ S
    · obtain ⟨γ,hγ,hs⟩ := h
      refine ⟨ContinuousLinearMap.id ℂ _,fun δ hδ => ?_⟩
      rw [if_pos ((hd γ hγ δ hδ (by simp)).mp hs)]
      rfl
    refine ⟨0,fun γ hγ => ?_⟩
    rw [if_neg (fun hs => h ⟨γ,hγ,hs⟩)]
    rfl
  | @insert i s _ ih =>
    obtain ⟨Q,hQ⟩ := hp i.1 i.2
    have h₁ : ∀ γ ∈ {γ ∈ T | i.2⁻¹ * γ ∈ i.1}, ∀ δ ∈ {δ ∈ T | i.2⁻¹ * δ ∈ i.1},
        (∀ j ∈ s, j.2⁻¹ * γ ∈ j.1 ↔ j.2⁻¹ * δ ∈ j.1) → (γ ∈ S ↔ δ ∈ S) := by
      intro γ hγ δ hδ hs
      apply hd γ hγ.1 δ hδ.1
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact iff_of_true hγ.2 hδ.2
      exact hs _ h
    have h₂ : ∀ γ ∈ {γ ∈ T | i.2⁻¹ * γ ∉ i.1}, ∀ δ ∈ {δ ∈ T | i.2⁻¹ * δ ∉ i.1},
        (∀ j ∈ s, j.2⁻¹ * γ ∈ j.1 ↔ j.2⁻¹ * δ ∈ j.1) → (γ ∈ S ↔ δ ∈ S) := by
      intro γ hγ δ hδ hs
      apply hd γ hγ.1 δ hδ.1
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact iff_of_false hγ.2 hδ.2
      exact hs _ h
    obtain ⟨U,hU⟩ := ih _ h₁
    obtain ⟨V,hV⟩ := ih _ h₂
    refine ⟨U.comp Q + V.comp (ContinuousLinearMap.id ℂ _ - Q),fun γ hγ => ?_⟩
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      sub_apply, ContinuousLinearMap.id_apply, hQ]
    by_cases h : i.2⁻¹ * γ ∈ i.1
    · rw [if_pos h, sub_self, map_zero, add_zero]
      exact hU _ ⟨hγ,h⟩
    rw [if_neg h, sub_zero, map_zero, zero_add]
    exact hV _ ⟨hγ,h⟩

theorem gE_closed (E : Submodule ℂ (L μ))
    (he : E = (Submodule.span ℂ ((fun γ => inc μ (ch γ)) '' freq μ E)).topologicalClosure)
    (hall : (⊤ : Submodule ℂ (L μ)) =
      (Submodule.span ℂ ((fun γ => inc μ (ch γ)) '' freq μ ⊤)).topologicalClosure)
    (hp : ∀ (H : Subgroup (Dual G)) (a : Dual G), ∃ P : L μ →L[ℂ] L μ,
      ∀ γ, P (inc μ (ch γ)) = if a⁻¹ * γ ∈ H then inc μ (ch γ) else 0)
    (hd : ∃ s : Finset (Subgroup (Dual G) × Dual G), ∀ γ δ : Dual G,
      (∀ i ∈ s, i.2⁻¹ * γ ∈ i.1 ↔ i.2⁻¹ * δ ∈ i.1) →
        (γ ∈ freq μ E ↔ δ ∈ freq μ E)) :
    E.ClosedComplemented := by
  obtain ⟨s,hs⟩ := hd
  obtain ⟨P,hP⟩ := gE_multiplier μ hp (freq μ E) s Set.univ (fun γ _ δ _ => hs γ δ)
  have hc : IsClosed (E : Set (L μ)) := by
    rw [he]
    exact Submodule.isClosed_topologicalClosure _
  have hr : ⊤ ≤ E.comap P.toLinearMap := by
    rw [hall]
    refine closure_minimal ?_ (hc.preimage P.continuous)
    change Submodule.span ℂ _ ≤ E.comap P.toLinearMap
    apply Submodule.span_le.mpr
    rintro _ ⟨γ,_,rfl⟩
    change P (inc μ (ch γ)) ∈ E
    rw [hP γ (Set.mem_univ γ)]
    split
    · assumption
    exact E.zero_mem
  let K := P - ContinuousLinearMap.id ℂ (L μ)
  have hf : E ≤ K.ker := by
    rw [he]
    refine closure_minimal ?_ K.isClosed_ker
    change Submodule.span ℂ _ ≤ K.ker
    apply Submodule.span_le.mpr
    rintro _ ⟨γ,hγ,rfl⟩
    change P (inc μ (ch γ)) - inc μ (ch γ) = 0
    rw [hP γ (Set.mem_univ γ), if_pos hγ, sub_self]
  refine ⟨P.codRestrict E (fun x => hr (show x ∈ (⊤ : Submodule ℂ (L μ)) from Submodule.mem_top)),fun x => ?_⟩
  apply Subtype.ext
  exact sub_eq_zero.mp (show P x.val - x.val = 0 from hf x.property)

theorem gE_density (E : Submodule ℂ (L μ))
    (he : E = (Submodule.span ℂ ((fun γ => inc μ (ch γ)) '' freq μ E)).topologicalClosure) :
    ∀ f ∈ E, f ∈ closure (Set.range (inc μ) ∩ (E : Set (L μ))) := by
  let W := Submodule.span ℂ ((fun γ => inc μ (ch γ)) '' freq μ E)
  have hr : W ≤ (inc μ).toLinearMap.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨γ,_,rfl⟩
    exact ⟨ch γ,rfl⟩
  have hw : W ≤ E := W.le_topologicalClosure.trans_eq he.symm
  intro f hf
  rw [he] at hf
  have hs : (W : Set (L μ)) ⊆ Set.range (inc μ) ∩ (E : Set (L μ)) := fun _ h => ⟨hr h, hw h⟩
  exact closure_mono hs hf

end Bourg
end

/-! ## Random sign estimates -/

noncomputable section
namespace Bourg
open scoped Classical

theorem gK_pair (x y : ℂ) :
    ‖x+y‖^2 + ‖x-y‖^2 = 2 * (‖x‖^2 + ‖y‖^2) ∧
    ‖x+y‖^4 + ‖x-y‖^4 ≤ 2 * (‖x‖^4 + 6*‖y‖^2*‖x‖^2 + ‖y‖^4) := by
  constructor
  · rw [norm_add_sq_real, norm_sub_sq_real]
    ring
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x y) 2
  rw [sq_abs, mul_pow] at h
  rw [pow_mul ‖x+y‖ 2 2, pow_mul ‖x-y‖ 2 2, norm_add_sq_real, norm_sub_sq_real]
  nlinarith only [h]

theorem gK_const {ι : Type} [Fintype ι] [Nonempty ι] (r : ℝ) : av (fun _ : ι => r) = r := by
  have ht : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  simp [av, ht]

theorem gK_add {ι : Type} [Fintype ι] (f g : ι → ℝ) :
    av (fun i => f i + g i) = av f + av g := by
  simp only [av, Finset.sum_add_distrib, mul_add]

theorem gK_mul {ι : Type} [Fintype ι] (r : ℝ) (f : ι → ℝ) :
    av (fun i => r * f i) = r * av f := by
  simp only [av, ← Finset.mul_sum]
  ring

theorem gK_mono {ι : Type} [Fintype ι] {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) : av f ≤ av g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => h i)) (by positivity)

theorem gK_flip {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) (f : Signs ι → ℝ) :
    av (fun s : Signs ι => f (fun j => if j = i then !(s j) else s j)) = av f := by
  let p : Signs ι → Signs ι := fun s j => if j = i then !(s j) else s j
  have hp : Function.Involutive p := by
    intro s
    ext j
    by_cases h : j = i <;> simp [p,h]
  unfold av
  rw [show (∑ s : Signs ι, f (fun j => if j = i then !(s j) else s j)) = ∑ s, f s from
    (Equiv.sum_comp (⟨p,p,hp,hp⟩ : Signs ι ≃ Signs ι) f)]

def gK_sum {ι : Type} (z : ι → ℂ) (t : Finset ι) (s : Signs ι) : ℂ :=
  ∑ i ∈ t, (sgn (s i) : ℂ) * z i

theorem gK_split {ι : Type} [Fintype ι] [DecidableEq ι] (z : ι → ℂ)
    (i : ι) (t : Finset ι) (hi : i ∉ t) (k : ℕ) :
    2 * av (fun s => ‖gK_sum z (insert i t) s‖^k) =
    av (fun s => ‖gK_sum z t s + z i‖^k + ‖gK_sum z t s - z i‖^k) := by
  rw [two_mul]
  let f : Signs ι → ℝ := fun s => ‖gK_sum z (insert i t) s‖^k
  change av f + av f = _
  calc
    _ = av f + av (fun s : Signs ι => f (fun j => if j = i then !(s j) else s j)) := by rw [gK_flip]
    _ = _ := by
      rw [← gK_add]
      congr 1
      ext s
      have h : gK_sum z t (fun j => if j = i then !(s j) else s j) = gK_sum z t s := by
        apply Finset.sum_congr rfl
        intro j hj
        have e : j ≠ i := fun he => hi (he ▸ hj)
        simp [e]
      simp only [f, gK_sum, Finset.sum_insert hi] at h ⊢
      rw [h]
      cases hs : s i <;> simp [sgn, sub_eq_add_neg, add_comm]

theorem gK_moments {ι : Type} [Fintype ι] (z : ι → ℂ) (t : Finset ι) :
    av (fun s => ‖gK_sum z t s‖^2) = ∑ i ∈ t, ‖z i‖^2 ∧
    av (fun s => ‖gK_sum z t s‖^4) ≤ 3 * (∑ i ∈ t, ‖z i‖^2)^2 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [gK_sum, av]
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    constructor
    · have he := gK_split z i t hi 2
      simp_rw [fun x => (gK_pair x (z i)).1] at he
      rw [gK_mul, gK_add, gK_const, ih.1] at he
      linarith
    have hl := (gK_split z i t hi 4).trans_le
      (gK_mono fun s => (gK_pair (gK_sum z t s) (z i)).2)
    rw [gK_mul, gK_add, gK_const, gK_add, gK_mul, ih.1] at hl
    nlinarith only [hl, ih.2, pow_nonneg (norm_nonneg (z i)) 4]

theorem kh_lower (ι : Type) [Fintype ι] (z : ι → ℂ) :
    Real.sqrt (∑ i, ‖z i‖^2) ≤ 2 * av (fun s : Signs ι => ‖∑ i, (sgn (s i) : ℂ) * z i‖) := by
  let r := Real.sqrt (∑ i, ‖z i‖^2)
  let Y : Signs ι → ℝ := fun s => ‖gK_sum z Finset.univ s‖
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have he : r^2 = ∑ i, ‖z i‖^2 := Real.sq_sqrt (by positivity)
  obtain ⟨h₂,h₄⟩ := gK_moments z Finset.univ
  rw [← he] at h₂ h₄
  change r ≤ 2 * av Y
  rcases hr.eq_or_lt with hz | hp
  · rw [← hz]
    unfold av Y
    positivity
  have hl : av (fun s => 12*r^2*(Y s)^2) ≤
      av (fun s => (Y s)^4 + 16*r^3*Y s) := by
    apply gK_mono
    intro s
    have hy : 0 ≤ Y s := norm_nonneg _
    nlinarith only [show 0 ≤ (Y s - 2*r)^2*((Y s)^2 + 4*r*Y s) by positivity]
  change av (fun s => (Y s)^2) = r^2 at h₂
  change av (fun s => (Y s)^4) ≤ 3*(r^2)^2 at h₄
  rw [gK_mul, gK_add, gK_mul, h₂] at hl
  apply le_of_mul_le_mul_left _ (show 0 < 8*r^3 by positivity)
  nlinarith only [hl,h₄,pow_nonneg hr 4]

theorem kh_upper (ι : Type) [Fintype ι] (z : ι → ℂ) :
    av (fun s : Signs ι => ‖∑ i, (sgn (s i) : ℂ) * z i‖) ≤ Real.sqrt (∑ i, ‖z i‖^2) := by
  let Y : Signs ι → ℝ := fun s => ‖gK_sum z Finset.univ s‖
  have h₂ : av (fun s => (Y s)^2) = ∑ i, ‖z i‖^2 := (gK_moments z Finset.univ).1
  have hl : av (fun s => 2*av Y*Y s) ≤ av (fun s => (Y s)^2 + (av Y)^2) :=
    gK_mono fun s => by nlinarith only [sq_nonneg (Y s - av Y)]
  rw [gK_mul, gK_add, gK_const, h₂] at hl
  apply Real.le_sqrt_of_sq_le
  change (av Y)^2 ≤ _
  nlinarith only [hl]

end Bourg
end

/-! ## The trace estimate -/

noncomputable section
namespace Bourg
open MeasureTheory Filter
open scoped Classical

variable {A ι : Type} [MeasurableSpace A] [Fintype ι] (ν : Measure A)

def gT_coord (i : ι) : Lp (ι → ℂ) 1 ν →L[ℂ] L ν :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i).compLpL 1 ν

theorem gT_coord_ae (i : ι) (u : Lp (ι → ℂ) 1 ν) :
    ⇑(gT_coord ν i u) =ᵐ[ν] fun x => u x i :=
  ContinuousLinearMap.coeFn_compLpL (ContinuousLinearMap.proj (R := ℂ)
    (φ := fun _ : ι => ℂ) i) u

theorem gT_assemble (a : ι → L ν) :
    ∃ u : Lp (ι → ℂ) 1 ν, ∀ i, gT_coord ν i u = a i := by
  let S (i : ι) := ContinuousLinearMap.single ℂ (fun _ : ι => ℂ) i
  let b (i : ι) := (S i).compLpL 1 ν (a i)
  refine ⟨∑ i, b i, fun i => ?_⟩
  rw [map_sum, Finset.sum_eq_single i]
  · apply Lp.ext
    filter_upwards [gT_coord_ae ν i (b i), (S i).coeFn_compLpL (a i)] with x h h'
    rw [h, show b i x = S i (a i x) from h']
    change (Pi.single i (a i x) : ι → ℂ) i = _
    simp
  · intro j _ hj
    apply Lp.ext
    filter_upwards [gT_coord_ae ν i (b j), (S j).coeFn_compLpL (a j), Lp.coeFn_zero ℂ 1 ν]
      with x h h' h₀
    rw [h, show b j x = S j (a j x) from h', h₀]
    change (Pi.single j (a j x) : ι → ℂ) i = 0
    simp [hj.symm]
  · simp

theorem gT_indicator {B : Set A} (hB : MeasurableSet B) (hν : ν B ≠ ⊤)
    (z : ι → ℂ) (i : ι) :
    gT_coord ν i (indicatorConstLp 1 hB hν z) =
    z i • indicatorConstLp 1 hB hν (1 : ℂ) := by
  apply Lp.ext
  filter_upwards [gT_coord_ae ν i (indicatorConstLp 1 hB hν z),
    indicatorConstLp_coeFn (p := 1) (hs := hB) (hμs := hν) (c := z),
    Lp.coeFn_smul (z i) (indicatorConstLp 1 hB hν (1 : ℂ)),
    indicatorConstLp_coeFn (p := 1) (hs := hB) (hμs := hν) (c := (1 : ℂ))] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, Pi.smul_apply, h₄]
  by_cases hx : x ∈ B <;> simp [hx]

theorem gT_ae (r : ι → ℂ) (u : Lp (ι → ℂ) 1 ν) :
    ⇑(∑ i, r i • gT_coord ν i u) =ᵐ[ν] fun x => ∑ i, r i * u x i := by
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => r i • gT_coord ν i u),
    eventually_all.mpr (fun i => Lp.coeFn_smul (r i) (gT_coord ν i u)),
    eventually_all.mpr (fun i => gT_coord_ae ν i u)] with x h hs he
  rw [h, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [hs i, Pi.smul_apply, he i, smul_eq_mul]

theorem gT_disjoint (r : ι → ℂ) {f g : A → (ι → ℂ)} (hf : MemLp f 1 ν) (hg : MemLp g 1 ν)
    (hd : Disjoint (Function.support f) (Function.support g)) :
    ‖∑ i, r i • gT_coord ν i (hf.toLp f + hg.toLp g)‖ =
      ‖∑ i, r i • gT_coord ν i (hf.toLp f)‖ + ‖∑ i, r i • gT_coord ν i (hg.toLp g)‖ := by
  let F (u : Lp (ι → ℂ) 1 ν) := ∑ i, r i • gT_coord ν i u
  have ha : F (hf.toLp f + hg.toLp g) = F (hf.toLp f) + F (hg.toLp g) := by
    simp only [F, map_add, smul_add, Finset.sum_add_distrib]
  let p := F (hf.toLp f)
  let q := F (hg.toLp g)
  change ‖F (hf.toLp f + hg.toLp g)‖ = ‖p‖ + ‖q‖
  rw [ha, L1.norm_eq_integral_norm, L1.norm_eq_integral_norm, L1.norm_eq_integral_norm,
    ← integral_add (L1.integrable_coeFn p).norm (L1.integrable_coeFn q).norm]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add p q, gT_ae ν r (hf.toLp f), gT_ae ν r (hg.toLp g),
    hf.coeFn_toLp, hg.coeFn_toLp] with x hx hp hq h₁ h₂
  rw [hx, Pi.add_apply]
  by_cases hf' : f x = 0
  · have he : p x = 0 := by simpa [p,F,h₁,hf'] using hp
    simp [he]
  have hg' : g x = 0 := by
    by_contra hn
    exact Set.disjoint_left.mp hd (show x ∈ Function.support f from hf') hn
  have he : q x = 0 := by simpa [q,F,h₂,hg'] using hq
  simp [he]

end Bourg
end

noncomputable section
namespace Bourg
open MeasureTheory
open scoped Classical

variable {A ι : Type} [MeasurableSpace A] [Fintype ι] (ν : Measure A)
    (V : ι → L ν →L[ℂ] ℂ) (K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ x : L ν, ∑ i, ‖V i x‖^2 ≤ (K * ‖x‖)^2)

include hK hb in
theorem gT_scalar (z : ι → ℂ) (x : L ν) :
    ‖∑ i, V i (z i • x)‖ ≤
      2 * K * av (fun s : Signs ι => ‖∑ i, (sgn (s i) : ℂ) • (z i • x)‖) := by
  calc
    _ ≤ ∑ i, ‖V i (z i • x)‖ := norm_sum_le _ _
    _ = ∑ i, ‖z i‖ * ‖V i x‖ := by simp only [map_smul, norm_smul]
    _ ≤ Real.sqrt (∑ i, ‖z i‖^2) * Real.sqrt (∑ i, ‖V i x‖^2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ (2 * av (fun s : Signs ι => ‖∑ i, (sgn (s i) : ℂ) * z i‖)) * (K * ‖x‖) := by
      refine mul_le_mul (kh_lower ι z) ?_ (Real.sqrt_nonneg _) ?_
      · exact (Real.sqrt_le_iff.mpr ⟨by positivity,hb x⟩)
      · exact (Real.sqrt_nonneg _).trans (kh_lower ι z)
    _ = _ := by
      simp only [smul_smul, ← Finset.sum_smul, norm_smul, av, ← Finset.sum_mul]
      ring

include hK hb in
theorem gT_trace (a : ι → L ν) :
    ‖∑ i, V i (a i)‖ ≤
      2 * K * av (fun s : Signs ι => ‖∑ i, (sgn (s i) : ℂ) • a i‖) := by
  obtain ⟨u,hu⟩ := gT_assemble ν a
  simp_rw [← hu]
  refine Lp.induction (μ := ν) (E := ι → ℂ) (p := 1) (by simp)
    (fun x => ‖∑ i, V i (gT_coord ν i x)‖ ≤
      2 * K * av (fun s : Signs ι => ‖∑ i, (sgn (s i) : ℂ) • gT_coord ν i x‖)) ?_ ?_ ?_ u
  · intro z B hB hν
    simp only [Lp.simpleFunc.coe_indicatorConst, gT_indicator]
    exact gT_scalar ν V K hK hb _ _
  · intro f g hf hg hd ihf ihg
    simp only [fun s : Signs ι =>
      gT_disjoint ν (fun i => (sgn (s i) : ℂ)) hf hg hd]
    rw [gK_add, mul_add]
    simp only [map_add, Finset.sum_add_distrib]
    exact (norm_add_le _ _).trans (add_le_add ihf ihg)
  · apply isClosed_le
    · fun_prop
    unfold av
    fun_prop

end Bourg
end

noncomputable section
namespace Bourg
open MeasureTheory
open scoped Classical

variable {G : Type} [TopologicalSpace G] [AddCommGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsAddHaarMeasure]

theorem gT_size (a : C(G, ℂ)) : size μ a = ‖inc μ a‖ := by
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) μ a] with x h
  exact congrArg norm h.symm

theorem gT_extend (E : Submodule ℂ (L μ))
    (hd : ∀ f ∈ E, f ∈ closure (Set.range (inc μ) ∩ (E : Set (L μ))))
    {ι : Type} [Fintype ι] (U : ι → C(G, ℂ) →ₗ[ℂ] ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ f : C(G, ℂ), inc μ f ∈ E → ∑ i, ‖U i f‖^2 ≤ (M * size μ f)^2) :
    ∃ V : ι → E →L[ℂ] ℂ,
      (∀ f : E, ∑ i, ‖V i f‖^2 ≤ (M * ‖f‖)^2) ∧
      ∀ i (f : C(G, ℂ)) (hf : inc μ f ∈ E), V i ⟨inc μ f,hf⟩ = U i f := by
  let j := (inc μ).toLinearMap
  have hj : Function.Injective j := ContinuousMap.toLp_injective μ
  let R := LinearEquiv.ofInjective j hj
  let A := j.range.comap E.subtype
  have ha : DenseRange A.subtypeL := by
    intro x
    rw [E.isEmbedding_subtype.isInducing.closure_eq_preimage_closure_image]
    refine closure_mono ?_ (hd x.val x.property)
    rintro y ⟨⟨f,hf⟩,hy⟩
    have hy' : (⟨y,hy⟩ : E) ∈ A := LinearMap.mem_range.mpr ⟨f,hf⟩
    exact ⟨⟨y,hy⟩,⟨⟨⟨y,hy⟩,hy'⟩,rfl⟩,rfl⟩
  have hi : IsUniformInducing A.subtypeL := isometry_subtype_coe.isUniformInducing
  let k : A →ₗ[ℂ] j.range :=
    (E.subtype.comp A.subtype).codRestrict j.range (fun x => x.property)
  let F : A →ₗ[ℂ] C(G, ℂ) := R.symm.toLinearMap.comp k
  have hF (x : A) : inc μ (F x) = x.val.val := LinearEquiv.ofInjective_symm_apply j (h := hj) (k x)
  have hU (x : A) : ∑ i, ‖U i (F x)‖^2 ≤ (M * ‖x‖)^2 := by
    have h := hb _ (show inc μ (F x) ∈ E from (hF x).symm ▸ x.val.property)
    rw [gT_size, hF] at h
    exact h
  have hV (i : ι) (x : A) : ‖(U i).comp F x‖ ≤ M * ‖x‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    exact (Finset.single_le_sum (f := fun j => ‖U j (F x)‖^2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)).trans (hU x)
  let W (i : ι) := ((U i).comp F).mkContinuous M (hV i)
  let V (i : ι) := (W i).extend A.subtypeL
  have he (i : ι) (x : A) : V i (A.subtypeL x) = U i (F x) :=
    (W i).extend_eq ha hi x
  refine ⟨V,fun x => ?_,fun i f hf => ?_⟩
  · refine ha.induction_on (p := fun y => ∑ i, ‖V i y‖^2 ≤ (M * ‖y‖)^2)
      x (isClosed_le (by fun_prop) (by fun_prop)) fun y => ?_
    simp only [he]
    exact hU y
  let x : A := ⟨⟨inc μ f,hf⟩,LinearMap.mem_range.mpr ⟨f,rfl⟩⟩
  have heq : F x = f := hj (hF x)
  exact (he i x).trans (congrArg (U i) heq)

end Bourg
end

noncomputable section
namespace Bourg
open MeasureTheory
open scoped Classical

variable {G : Type} [TopologicalSpace G] [AddCommGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsAddHaarMeasure]

theorem trace_exists (E : Submodule ℂ (L μ)) (e : E ≃L[ℂ] L μ)
    (hd : ∀ f ∈ E, f ∈ closure (Set.range (inc μ) ∩ (E : Set (L μ)))) :
    ∃ D : ℝ, 0 < D ∧ TraceOK μ E D := by
  let P := e.toContinuousLinearMap
  let Q := e.symm.toContinuousLinearMap
  refine ⟨2 * ‖Q‖ * ‖P‖ + 1, by positivity, ?_⟩
  intro ι hi U M hM hb a ha
  obtain ⟨V,hV,hVU⟩ := gT_extend μ E hd U M hM hb
  let W (i : ι) := (V i).comp Q
  have hw (x : L μ) : ∑ i, ‖W i x‖^2 ≤ (M * ‖Q‖ * ‖x‖)^2 := by
    rw [mul_assoc M]
    refine (hV (Q x)).trans ?_
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (Q.le_opNorm x) hM) _
  let b (i : ι) : E := ⟨inc μ (a i),ha i⟩
  have he (i : ι) : W i (P (b i)) = U i (a i) := by
    change V i (e.symm (e (b i))) = _
    rw [e.symm_apply_apply]
    exact hVU i _ (ha i)
  have htrace := gT_trace μ W (M * ‖Q‖) (by positivity) hw (fun i => P (b i))
  simp only [he] at htrace
  have hs (s : Signs ι) :
      ‖∑ i, (sgn (s i) : ℂ) • P (b i)‖ ≤
      ‖P‖ * size μ (∑ i, (sgn (s i) : ℂ) • a i) := by
    have hx := P.le_opNorm (∑ i, (sgn (s i) : ℂ) • b i)
    have hsum : inc μ (∑ i, (sgn (s i) : ℂ) • a i) =
        E.subtype (∑ i, (sgn (s i) : ℂ) • b i) := by
      simp only [map_sum, map_smul]
      rfl
    rw [gT_size, hsum]
    simp only [map_sum, map_smul] at hx
    exact hx
  refine htrace.trans ((mul_le_mul_of_nonneg_left (gK_mono hs) (by positivity)).trans ?_)
  rw [gK_mul]
  have hpos : 0 ≤ av (fun s : Signs ι => size μ (∑ i, (sgn (s i) : ℂ) • a i)) := by
    simp only [gT_size, av]
    positivity
  linarith only [mul_nonneg hM hpos]

end Bourg
end

/-! ## Separation by a positive measure on an auxiliary space -/

noncomputable section
open MeasureTheory Filter Set
open scoped ComplexConjugate Classical Topology InnerProductSpace
namespace Bourg

theorem bg_mini (ι : Type) [Fintype ι] (s : Set (ι → ℝ)) (c : ℝ)
    (hs : Convex ℝ s) (hcomp : IsCompact s) (hne : s.Nonempty)
    (h : ∀ p : ι → ℝ, (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → ∃ x ∈ s, c ≤ ∑ i, p i * x i) :
    ∃ x ∈ s, ∀ i, c ≤ x i := by
  let y : ι → ℝ := fun _ => c
  by_contra hn
  have hdis : Disjoint s (Ici y) := Set.disjoint_left.mpr fun x hx he => hn ⟨x,hx,he⟩
  obtain ⟨f,u,v,hu,huv,hv⟩ :=
    geometric_hahn_banach_compact_closed hs hcomp (convex_Ici y) isClosed_Ici hdis
  have hfy := hv y (mem_Ici.mpr le_rfl)
  have hneg (z : ι → ℝ) (hz : 0 ≤ z) : 0 ≤ f z := by
    by_contra! hlt
    let t := (f y - v) / (- f z)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hfy.le) (neg_nonneg.mpr hlt.le)
    have hb := hv (y + t • z) (mem_Ici.mpr (le_add_of_nonneg_right (smul_nonneg ht hz)))
    rw [map_add,map_smul,smul_eq_mul] at hb
    have he : t * (-f z) = f y - v := div_mul_cancel₀ _ (by linarith)
    linarith
  let w : ι → ℝ := fun i => f (Pi.single i 1)
  have hw (i : ι) : 0 ≤ w i := hneg _ (by intro j; simp [Pi.single_apply]; split <;> simp)
  have hf (x : ι → ℝ) : f x = ∑ i, w i * x i := by
    calc
      _ = f (∑ i, Pi.single i (x i)) := by rw [Finset.univ_sum_single]
      _ = _ := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        have he : Pi.single i (x i) = x i • (Pi.single i (1 : ℝ) : ι → ℝ) := by
          ext j
          simp [Pi.single_apply, mul_ite]
        rw [he,map_smul,smul_eq_mul,mul_comm]
  let r := ∑ i, w i
  have hr : 0 < r := by
    by_contra! hle
    have hzero (i : ι) : w i = 0 := le_antisymm
      ((Finset.single_le_sum (f := w) (fun j _ => hw j) (Finset.mem_univ i)).trans hle) (hw i)
    obtain ⟨x,hx⟩ := hne
    have hcontr := (hu x hx).trans (huv.trans hfy)
    simp [hf,hzero] at hcontr
  obtain ⟨x,hx,hc⟩ := h (fun i => w i / r) (fun i => div_nonneg (hw i) hr.le)
    (by rw [← Finset.sum_div]; exact div_self hr.ne')
  have hfg := (hu x hx).trans (huv.trans hfy)
  rw [hf, hf y] at hfg
  simp only [y, ← Finset.sum_mul] at hfg
  simp only [div_mul_eq_mul_div, ← Finset.sum_div] at hc
  exact hfg.not_ge ((mul_comm r c).trans_le ((le_div_iff₀ hr).mp hc))

theorem bg_uniform (A I : Type) (s : Set (A → ℝ)) (u : I → A) (c : ℝ)
    (hs : Convex ℝ s) (hcomp : IsCompact s) (hne : s.Nonempty)
    (h : ∀ (ι : Type) [Fintype ι] (γ : ι → I) (p : ι → ℝ), (∀ i, 0 ≤ p i) →
      ∑ i, p i = 1 → ∃ x ∈ s, c ≤ ∑ i, p i * x (u (γ i))) :
    ∃ x ∈ s, ∀ i, c ≤ x (u i) := by
  let Y : I → Set (A → ℝ) := fun i => {x | c ≤ x (u i)}
  have hc (i : I) : IsClosed (Y i) := isClosed_le continuous_const (continuous_apply (u i))
  suffices (s ∩ ⋂ i, Y i).Nonempty by
    obtain ⟨x,hx,hx'⟩ := this
    exact ⟨x,hx,mem_iInter.mp hx'⟩
  refine hcomp.inter_iInter_nonempty Y hc ?_
  intro F
  let L : (A → ℝ) →L[ℝ] (F → ℝ) := ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.proj (u i)
  have hw (p : F → ℝ) (hp : ∀ i, 0 ≤ p i) (h' : ∑ i, p i = 1) :
      ∃ y ∈ L '' s, c ≤ ∑ i, p i * y i := by
    obtain ⟨x,hx,hx'⟩ := h F Subtype.val p hp h'
    exact ⟨L x, ⟨x,hx,rfl⟩,hx'⟩
  obtain ⟨_, ⟨x,hx,rfl⟩,hb⟩ := bg_mini F (L '' s) c (hs.linear_image L.toLinearMap)
    (hcomp.image L.continuous) (hne.image L) hw
  exact ⟨x,hx,mem_iInter₂.mpr fun i hi => hb ⟨i,hi⟩⟩

section CompactStates
variable {X : Type} [TopologicalSpace X] [CompactSpace X]

def states (u : Set C(X,ℝ)) (M : ℝ) : Set (C(X,ℝ) → ℝ) :=
  {P | (∀ f, |P f| ≤ M * ‖f‖) ∧ (∀ f, 0 ≤ f → 0 ≤ P f) ∧
    (∀ f g, P (f + g) = P f + P g) ∧ (∀ (t : ℝ) f, P (t • f) = t * P f) ∧
    ∀ f ∈ u, P f = 0}

theorem states_compact (u : Set C(X,ℝ)) (M : ℝ) : IsCompact (states u M) := by
  let U := fun f : C(X,ℝ) => Icc (-(M * ‖f‖)) (M * ‖f‖)
  refine (isCompact_univ_pi (s := U) fun _ => isCompact_Icc).of_isClosed_subset ?_ ?_
  · unfold states
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun f => isClosed_le (continuous_apply f).abs continuous_const).inter
      ((isClosed_iInter fun f => isClosed_iInter fun _ =>
        isClosed_le continuous_const (continuous_apply f)).inter
      ((isClosed_iInter fun f => isClosed_iInter fun g =>
        isClosed_eq (continuous_apply (f + g)) ((continuous_apply f).add (continuous_apply g))).inter
      ((isClosed_iInter fun t => isClosed_iInter fun f =>
        isClosed_eq (continuous_apply (t • f)) (continuous_const.mul (continuous_apply f))).inter
      (isClosed_iInter fun f => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply f) continuous_const))))
  · exact fun P hP f _ => abs_le.mp (hP.1 f)

theorem states_nonempty (u : Set C(X,ℝ)) (M : ℝ) (hM : 0 ≤ M) : (states u M).Nonempty :=
  ⟨fun _ => 0, fun _ => by simp [mul_nonneg hM (norm_nonneg _)],fun _ _ => le_rfl,
    fun _ _ => (add_zero 0).symm,fun _ _ => (mul_zero _).symm,fun _ _ => rfl⟩

theorem states_convex (u : Set C(X,ℝ)) (M : ℝ) : Convex ℝ (states u M) := by
  rintro P ⟨hP,hP',hP₁,hP₂,hP₃⟩ Q ⟨hQ,hQ',hQ₁,hQ₂,hQ₃⟩ a b ha hb he
  refine ⟨fun f => ?_, fun f h => ?_,fun f g => ?_,fun t f => ?_,fun f hf => ?_⟩
  · change |a * P f + b * Q f| ≤ M * ‖f‖
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
    apply (add_le_add (mul_le_mul_of_nonneg_left (hP f) ha)
      (mul_le_mul_of_nonneg_left (hQ f) hb)).trans
    rw [← add_mul,he,one_mul]
  · exact add_nonneg (mul_nonneg ha (hP' f h)) (mul_nonneg hb (hQ' f h))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,hP₁,hQ₁]; ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,hP₂,hQ₂]; ring
  · simp [hP₃ f hf,hQ₃ f hf]

theorem state_measure [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {u : Set C(X,ℝ)} {M : ℝ} {P : C(X,ℝ) → ℝ} (hP : P ∈ states u M) :
    ∃ ν : Measure X, IsFiniteMeasure ν ∧ ∀ f : C(X,ℝ), (∫ x, f x ∂ν) = P f := by
  let L : CompactlySupportedContinuousMap X ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun f => P f.toContinuousMap
      map_add' := fun f g => hP.2.2.1 _ _
      map_smul' := fun a f => hP.2.2.2.1 a f.toContinuousMap }
  let F := PositiveLinearMap.mk₀ L (fun f hf => hP.2.1 f.toContinuousMap hf)
  refine ⟨RealRMK.rieszMeasure F, inferInstance, fun f => ?_⟩
  exact RealRMK.integral_rieszMeasure F ⟨f,HasCompactSupport.of_compactSpace _⟩

end CompactStates

variable {G : Type} [TopologicalSpace G] [AddCommGroup G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsAddHaarMeasure]

theorem bg_int {V : Type} [NormedAddCommGroup V] {f : G → V}
    (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem bg_mass_pos : 0 < mass μ := by
  unfold mass
  rw [Measure.real_def]
  exact ENNReal.toReal_pos (NeZero.ne _) (measure_ne_top _ _)

theorem bg_ch_norm (γ : Dual G) (x : G) : ‖ch γ x‖ = 1 := by
  exact Circle.norm_coe _

def bcoef (γ : Dual G) : C(G,ℂ) →ₗ[ℂ] ℂ where
  toFun := cf μ γ
  map_add' f g := by
    simp only [cf, ContinuousMap.add_apply, add_mul]
    exact integral_add (bg_int μ (by fun_prop)) (bg_int μ (by fun_prop))
  map_smul' a f := by
    simp only [cf, ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]
    exact integral_const_mul _ _

theorem bg_size_smul (a : ℂ) (f : C(G,ℂ)) :
    size μ (a • f) = ‖a‖ * size μ f := by
  simp only [size, ContinuousMap.smul_apply, norm_smul, integral_const_mul]

section
variable (kh_upper : ∀ (ι : Type) [Fintype ι] (z : ι → ℂ),
    av (fun s : Signs ι => ‖∑ i, (sgn (s i) : ℂ) * z i‖) ≤ Real.sqrt (∑ i, ‖z i‖^2))
include kh_upper

theorem bg_av_unit (ι : Type) [Fintype ι] (γ : ι → Dual G)
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hp' : ∑ i, p i = 1) :
    av (fun s : Signs ι => size μ (∑ i,
      (sgn (s i) : ℂ) • ((Real.sqrt (p i) : ℂ) • ch (γ i)))) ≤ mass μ := by
  let a (s : Signs ι) : C(G,ℂ) := ∑ i, (sgn (s i) : ℂ) • ((Real.sqrt (p i) : ℂ) • ch (γ i))
  change (Fintype.card (Signs ι) : ℝ)⁻¹ * (∑ s, ∫ x, ‖a s x‖ ∂μ) ≤ mass μ
  rw [← integral_finsetSum _ (fun s _ => bg_int μ (by fun_prop)), ← integral_const_mul]
  calc
    _ ≤ ∫ _x, (1 : ℝ) ∂μ := by
      apply integral_mono (bg_int μ (by fun_prop)) (integrable_const _)
      intro x
      let z (i : ι) := (Real.sqrt (p i) : ℂ) * ch (γ i) x
      have hz : ∑ i, ‖z i‖^2 = 1 := by
        simpa only [z, norm_mul, bg_ch_norm, mul_one, Complex.norm_real,
          Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hp _)] using hp'
      have h := kh_upper ι z
      rw [hz, Real.sqrt_one] at h
      simpa only [av,a,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,z] using h
    _ = mass μ := by simp [integral_const, mass]
end

theorem bg_bound_cf (γ : Dual G) (f : C(G,ℂ)) : ‖cf μ γ f‖ ≤ size μ f := by
  apply norm_integral_le_of_norm_le (bg_int μ f.continuous.norm)
  exact Eventually.of_forall fun x => by simp [bg_ch_norm]

theorem bg_scale (E : Submodule ℂ (L μ)) (ι : Type) [Fintype ι] (γ : ι → Dual G)
    (p : ι → ℝ) (k : ℝ)
    (h : ∀ f : C(G,ℂ), inc μ f ∈ E → size μ f ≤ 1 → ∑ i, p i * ‖cf μ (γ i) f‖^2 ≤ k^2)
    (f : C(G,ℂ)) (hf : inc μ f ∈ E) : ∑ i, p i * ‖cf μ (γ i) f‖^2 ≤ (k * size μ f)^2 := by
  by_cases h0 : size μ f ≤ 0
  · have hc (i : ι) : ‖cf μ (γ i) f‖ = 0 := le_antisymm ((bg_bound_cf μ _ f).trans h0) (norm_nonneg _)
    simp [hc, sq_nonneg]
  have hpos := lt_of_not_ge h0
  let a := ((size μ f : ℂ))⁻¹
  have ha : ‖a‖ = (size μ f)⁻¹ := by simp [a, abs_of_pos hpos]
  have h' := h (a • f) (by rw [map_smul]; exact E.smul_mem _ hf)
    (by rw [bg_size_smul,ha, inv_mul_cancel₀ hpos.ne'])
  have he (i : ι) : cf μ (γ i) (a • f) = a * cf μ (γ i) f :=
    (bcoef μ _).map_smul a f
  rw [mul_pow, ← div_le_iff₀ (sq_pos_of_pos hpos), Finset.sum_div]
  convert! h' using 1
  apply Finset.sum_congr rfl
  intro i _
  rw [he, norm_mul, ha, mul_pow,inv_pow,div_eq_mul_inv]
  ring

theorem bg_weighted (kh : ∀ (ι : Type) [Fintype ι] (z : ι → ℂ),
    av (fun s : Signs ι => ‖∑ i, (sgn (s i) : ℂ) * z i‖) ≤ Real.sqrt (∑ i, ‖z i‖^2))
    (hcf : ∀ γ : Dual G, cf μ γ (ch γ) = (mass μ : ℂ))
    (E : Submodule ℂ (L μ)) (D : ℝ) (hD : 0 < D) (ht : TraceOK μ E D)
    (ι : Type) [Fintype ι] (γ : ι → Dual G) (hγ : ∀ i, γ i ∈ freq μ E)
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hp' : ∑ i, p i = 1) :
    ∃ f : C(G,ℂ), inc μ f ∈ E ∧ size μ f ≤ 1 ∧
      ((2*D)⁻¹)^2 ≤ ∑ i, p i * ‖cf μ (γ i) f‖^2 := by
  by_contra! h
  let k := (2*D)⁻¹
  let U : ι → C(G,ℂ) →ₗ[ℂ] ℂ := fun i => (Real.sqrt (p i) : ℂ) • bcoef μ (γ i)
  let a (i : ι) := (Real.sqrt (p i) : ℂ) • ch (γ i)
  have hk : 0 < k := by unfold k; positivity
  have hu (f : C(G,ℂ)) (hf : inc μ f ∈ E) : ∑ i, ‖U i f‖^2 ≤ (k * size μ f)^2 := by
    have u := bg_scale μ E ι γ p k (fun f hf hf' => (h f hf hf').le) f hf
    simpa only [U, LinearMap.smul_apply, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Real.sq_sqrt (hp _)] using! u
  have htr := ht ι U k hk.le hu a (fun i => by
    dsimp only [a]
    rw [map_smul]
    exact E.smul_mem _ (hγ i))
  have he (i : ι) : U i (a i) = (p i : ℂ) * (mass μ : ℂ) := by
    simp only [U,a,LinearMap.smul_apply,map_smul,smul_eq_mul,← mul_assoc,← sq]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (hp i)]
    exact congrArg ((p i : ℂ) * ·) (hcf _)
  have hpos := bg_mass_pos μ
  simp only [he, ← Finset.sum_mul, ← Complex.ofReal_sum, hp', Complex.ofReal_one,one_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos] at htr
  have h1 := htr.trans (mul_le_mul_of_nonneg_left (bg_av_unit μ kh ι γ p hp hp') (by positivity))
  rw [show D * k = 1/2 by unfold k; field_simp] at h1
  linarith

abbrev Disk := Metric.closedBall (0 : ℂ) 1
abbrev Phase (G : Type) := G × Disk

def observe (γ : Dual G) : C(Phase G,ℝ) :=
  ⟨fun q => ((q.2 : ℂ) * ch γ q.1).re, by fun_prop⟩

def cushion (f : C(G,ℂ)) (x : G) : ℝ := 1 + ‖f x‖
theorem cushion_pos (f : C(G,ℂ)) (x : G) : 0 < cushion f x := by
  unfold cushion; positivity

theorem cont_cushion (f : C(G,ℂ)) : Continuous (cushion f) :=
  continuous_const.add f.continuous.norm

def unitphase (f : C(G,ℂ)) (x y : G) : Disk :=
  ⟨(f x * conj (f y)) / ((cushion f x : ℂ) * (cushion f y : ℂ)), by
    rw [Metric.mem_closedBall, dist_zero_right, norm_div, norm_mul, norm_mul, Complex.norm_conj,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (cushion_pos f x), abs_of_pos (cushion_pos f y)]
    apply div_le_one_of_le₀ _ (mul_pos (cushion_pos f x) (cushion_pos f y)).le
    exact mul_le_mul (by unfold cushion; linarith) (by unfold cushion; linarith)
      (norm_nonneg _) (cushion_pos f x).le⟩

def pushKernel (f : C(G,ℂ)) (a : C(Phase G,ℝ)) : C(G × G,ℝ) :=
  ⟨fun t => cushion f t.1 * cushion f t.2 * a (t.2 - t.1, unitphase f t.1 t.2), by
    have hw := cont_cushion f
    have hu : Continuous fun t : G × G => unitphase f t.1 t.2 := by
      unfold unitphase
      apply Continuous.subtype_mk
      refine Continuous.div (by fun_prop) (by fun_prop) ?_
      intro t
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (cushion_pos _ _).ne')
        (Complex.ofReal_ne_zero.mpr (cushion_pos _ _).ne')
    fun_prop⟩

def pushed (f : C(G,ℂ)) (a : C(Phase G,ℝ)) : ℝ :=
  ∫ x, ∫ y, pushKernel f a (x,y) ∂μ ∂μ

theorem kernel_int (k : C(G × G,ℝ)) (x : G) :
    Integrable (fun y => k (x,y)) μ :=
  (show Continuous (fun y => k (x,y)) by fun_prop).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem kernel_int₂ (k : C(G × G,ℝ)) :
    Integrable (fun x => ∫ y, k (x,y) ∂μ) μ := by
  let V := fun x => ContinuousMap.toLp 1 μ ℝ (k.curry x)
  have hV : Continuous V := (ContinuousMap.toLp 1 μ ℝ).continuous.comp k.curry.continuous
  have he : (fun x => ∫ y, k (x,y) ∂μ) = (fun x => ∫ y, V x y ∂μ) := by
    ext x
    exact integral_congr_ae (ContinuousMap.coeFn_toLp μ (k.curry x)).symm
  rw [he]
  exact (continuous_integral.comp hV).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem bg_ch_sub (γ : Dual G) (x y : G) : ch γ (y - x) = conj (ch γ x) * ch γ y := by
  change (γ (Multiplicative.ofAdd (y-x)) : ℂ) =
    conj (γ (Multiplicative.ofAdd x) : ℂ) * (γ (Multiplicative.ofAdd y) : ℂ)
  rw [sub_eq_add_neg, add_comm]
  change (γ ((Multiplicative.ofAdd x)⁻¹ * Multiplicative.ofAdd y) : ℂ) = _
  rw [map_mul, map_inv, Circle.coe_mul, Circle.coe_inv_eq_conj]

theorem pushKernel_observe (γ : Dual G) (f : C(G,ℂ)) (x y : G) :
    pushKernel f (observe γ) (x,y) =
    ((f x * conj (ch γ x)) * conj (f y * conj (ch γ y))).re := by
  change cushion f x * cushion f y *
    ((unitphase f x y : ℂ) * ch γ (y - x)).re = _
  rw [← Complex.re_ofReal_mul, Complex.ofReal_mul,bg_ch_sub]
  apply congrArg Complex.re
  rw [← mul_assoc]
  unfold unitphase
  dsimp only
  rw [mul_div_cancel₀ _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr (cushion_pos _ _).ne')
    (Complex.ofReal_ne_zero.mpr (cushion_pos _ _).ne')),map_mul,starRingEnd_self_apply]
  ring

theorem pushed_observe (γ : Dual G) (f : C(G,ℂ)) :
    pushed μ f (observe γ) = ‖cf μ γ f‖^2 := by
  let z := fun x => f x * conj (ch γ x)
  have hz : Continuous z := by unfold z; fun_prop
  have hre (w : G → ℂ) (hw : Continuous w) : (∫ x, (w x).re ∂μ) = (∫ x, w x ∂μ).re :=
    Complex.reCLM.integral_comp_comm (hw.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  have hinner (x : G) : (∫ y, pushKernel f (observe γ) (x,y) ∂μ) =
      (z x * conj (cf μ γ f)).re := by
    simp_rw [pushKernel_observe]
    rw [hre (fun y => z x * conj (z y)) (by fun_prop), integral_const_mul, integral_conj]
    rfl
  unfold pushed
  simp_rw [hinner]
  rw [hre _ (by fun_prop), integral_mul_const]
  change (cf μ γ f * conj (cf μ γ f)).re = _
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem pushed_bound (f : C(G,ℂ)) (hf : size μ f ≤ 1) (a : C(Phase G,ℝ)) :
    |pushed μ f a| ≤ (mass μ + 1)^2 * ‖a‖ := by
  have hw : Integrable (cushion f) μ := bg_int μ (cont_cushion f)
  let d := ∫ x, cushion f x ∂μ
  have h0 : 0 ≤ d := integral_nonneg (fun x => (cushion_pos f x).le)
  have hd : d ≤ mass μ + 1 := by
    unfold d cushion
    rw [integral_add (integrable_const _) (bg_int μ f.continuous.norm), integral_const,
      smul_eq_mul,mul_one]
    exact add_le_add le_rfl hf
  have h1 (x : G) : ‖∫ y, pushKernel f a (x,y) ∂μ‖ ≤ cushion f x * d * ‖a‖ := by
    have hb : ‖∫ y, pushKernel f a (x,y) ∂μ‖ ≤
        ∫ y, cushion f x * cushion f y * ‖a‖ ∂μ := by
      apply norm_integral_le_of_norm_le ((hw.const_mul _).mul_const _)
      filter_upwards with y
      change ‖cushion f x * cushion f y * a (y-x,unitphase f x y)‖ ≤ _
      rw [norm_mul,Real.norm_eq_abs,abs_of_pos (mul_pos (cushion_pos _ _) (cushion_pos _ _))]
      exact mul_le_mul_of_nonneg_left (a.norm_coe_le_norm _) (mul_pos (cushion_pos _ _) (cushion_pos _ _)).le
    rwa [integral_mul_const,integral_const_mul] at hb
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((hw.mul_const d).mul_const ‖a‖)
    (Eventually.of_forall h1)).trans ?_
  rw [integral_mul_const,integral_mul_const]
  exact mul_le_mul_of_nonneg_right (by rw [sq]; exact mul_self_le_mul_self h0 hd) (norm_nonneg _)

theorem pushed_state (E : Submodule ℂ (L μ))
    (hv : ∀ γ ∉ freq μ E, ∀ f, inc μ f ∈ E → cf μ γ f = 0)
    (f : C(G,ℂ)) (hf : inc μ f ∈ E) (hb : size μ f ≤ 1) :
    pushed μ f ∈ states (observe '' (freq μ E)ᶜ) ((mass μ + 1)^2) := by
  refine ⟨pushed_bound μ f hb,?_,?_,?_,?_⟩
  · intro a ha
    apply integral_nonneg
    intro x
    apply integral_nonneg
    intro y
    exact mul_nonneg (mul_pos (cushion_pos f x) (cushion_pos f y)).le (ha _)
  · intro a b
    have h (x y : G) : pushKernel f (a + b) (x,y) =
        pushKernel f a (x,y) + pushKernel f b (x,y) :=
      mul_add _ (a (y-x,unitphase f x y)) (b (y-x,unitphase f x y))
    unfold pushed
    simp_rw [h, integral_add (kernel_int μ (pushKernel f a) _) (kernel_int μ (pushKernel f b) _)]
    exact integral_add (kernel_int₂ μ _) (kernel_int₂ μ _)
  · intro t a
    have h (x y : G) : pushKernel f (t • a) (x,y) = t * pushKernel f a (x,y) :=
      mul_left_comm _ t (a (y-x,unitphase f x y))
    unfold pushed
    simp_rw [h, integral_const_mul]
  · rintro _ ⟨γ,hγ,rfl⟩
    rw [pushed_observe,hv γ hγ f hf]
    simp

theorem separate (kh : ∀ (ι : Type) [Fintype ι] (z : ι → ℂ),
    av (fun s : Signs ι => ‖∑ i, (sgn (s i) : ℂ) * z i‖) ≤ Real.sqrt (∑ i, ‖z i‖^2))
    (hcf : ∀ γ : Dual G, cf μ γ (ch γ) = (mass μ : ℂ))
    (E : Submodule ℂ (L μ)) (D : ℝ) (hD : 0 < D) (ht : TraceOK μ E D)
    (hv : ∀ γ ∉ freq μ E, ∀ f, inc μ f ∈ E → cf μ γ f = 0) :
    ∃ (ν : Measure (Phase G)) (c : ℝ), IsFiniteMeasure ν ∧ 0 < c ∧
      (∀ γ ∈ freq μ E, c ≤ ∫ x, observe γ x ∂ν) ∧
      ∀ γ ∉ freq μ E, (∫ x, observe γ x ∂ν) = 0 := by
  let u := observe '' (freq μ E)ᶜ
  let M := (mass μ + 1)^2
  let c := ((2*D)⁻¹)^2
  have he : ∃ P ∈ states u M, ∀ i : freq μ E, c ≤ P (observe i.val) := by
    refine bg_uniform _ (freq μ E) (states u M) (fun i => observe i.val) c
      (states_convex _ _) (states_compact _ _) (states_nonempty _ _ (sq_nonneg _)) ?_
    intro ι _ γ p hp hp'
    obtain ⟨f,hf,hb,h⟩ := bg_weighted μ kh hcf E D hD ht ι (fun i => (γ i).val)
      (fun i => (γ i).property) p hp hp'
    refine ⟨pushed μ f, pushed_state μ E hv f hf hb, ?_⟩
    simpa only [pushed_observe] using h
  obtain ⟨P,hP,h⟩ := he
  obtain ⟨ν,hν,h'⟩ := state_measure hP
  refine ⟨ν,c,hν,by unfold c; positivity,fun γ hγ => ?_,fun γ hγ => ?_⟩
  · rw [h']
    exact h ⟨γ,hγ⟩
  · rw [h']
    exact hP.2.2.2.2 _ ⟨γ,hγ,rfl⟩

end Bourg
end

/-! ## Hilbert space representation -/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate Classical InnerProductSpace
namespace Bourg

variable {G : Type} [TopologicalSpace G] [AddCommGroup G] [MeasurableSpace G]
    [BorelSpace G] (ν : Measure (Phase G))

abbrev Hil (ν : Measure (Phase G)) := Lp ℂ 2 ν

omit [MeasurableSpace G] [BorelSpace G] in
theorem gP_norm (γ : Dual G) (x : G) : ‖ch γ x‖ = 1 := Circle.norm_coe _

theorem gP_mem (γ : Dual G) (f : Hil ν) :
    MemLp (fun q => ch γ q.1 * f q) 2 ν := by
  refine (Lp.memLp f).mono ?_ (Filter.Eventually.of_forall fun q => ?_)
  · exact ((ch γ).continuous.comp continuous_fst).aestronglyMeasurable.mul
      (Lp.memLp f).aestronglyMeasurable
  simp only [norm_mul, gP_norm, one_mul, le_refl]

def gP_value (γ : Dual G) (f : Hil ν) : Hil ν := (gP_mem ν γ f).toLp _

theorem gP_ae (γ : Dual G) (f : Hil ν) :
    ⇑(gP_value ν γ f) =ᵐ[ν] fun q => ch γ q.1 * f q :=
  (gP_mem ν γ f).coeFn_toLp

def gP_lin (γ : Dual G) : Hil ν →ₗ[ℂ] Hil ν where
  toFun := gP_value ν γ
  map_add' f g := by
    apply Lp.ext
    filter_upwards [gP_ae ν γ (f+g), Lp.coeFn_add (gP_value ν γ f) (gP_value ν γ g),
      Lp.coeFn_add f g, gP_ae ν γ f, gP_ae ν γ g] with x h h' he hf hg
    rw [h, h', he, Pi.add_apply, Pi.add_apply, hf, hg, mul_add]
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [gP_ae ν γ (a • f), Lp.coeFn_smul a (gP_value ν γ f),
      Lp.coeFn_smul a f, gP_ae ν γ f] with x h h' he hf
    rw [RingHom.id_apply,h,h',he,Pi.smul_apply,Pi.smul_apply,hf,smul_eq_mul,smul_eq_mul,
      mul_left_comm]

theorem gP_estimate (γ : Dual G) (f : Hil ν) : ‖gP_lin ν γ f‖ ≤ 1 * ‖f‖ := by
  rw [one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [gP_ae ν γ f] with x h
  change ‖gP_value ν γ f x‖ ≤ _
  rw [h, norm_mul, gP_norm, one_mul]

def rep (ν : Measure (Phase G)) : Dual G →* (Hil ν →L[ℂ] Hil ν) where
  toFun γ := (gP_lin ν γ).mkContinuous 1 (gP_estimate ν γ)
  map_one' := by
    apply ContinuousLinearMap.ext
    intro f
    change gP_value ν 1 f = f
    apply Lp.ext
    filter_upwards [gP_ae ν 1 f] with x h
    rw [h, show ch (1 : Dual G) x.1 = 1 from rfl, one_mul]
  map_mul' γ δ := by
    apply ContinuousLinearMap.ext
    intro f
    change gP_value ν (γ*δ) f = gP_value ν γ (gP_value ν δ f)
    apply Lp.ext
    filter_upwards [gP_ae ν (γ*δ) f, gP_ae ν γ (gP_value ν δ f), gP_ae ν δ f]
      with x h h' he
    rw [h,h',he,show ch (γ*δ) x.1 = ch γ x.1 * ch δ x.1 from rfl, mul_assoc]

theorem gP_rep (γ : Dual G) (f : Hil ν) :
    ⇑(rep ν γ f) =ᵐ[ν] fun q => ch γ q.1 * f q := gP_ae ν γ f

theorem rep_bound (γ : Dual G) : ‖rep ν γ‖ ≤ 1 :=
  (rep ν γ).opNorm_le_bound (by norm_num) (gP_estimate ν γ)

theorem rep_star (γ : Dual G) : rep ν γ⁻¹ = star (rep ν γ) := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℂ
  intro g
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [gP_rep ν γ⁻¹ f, gP_rep ν γ g] with q hf hg
  have he : ch γ⁻¹ q.1 = conj (ch γ q.1) :=
    Circle.coe_inv_eq_conj (γ (Multiplicative.ofAdd q.1))
  rw [hf,hg,he,RCLike.inner_apply',RCLike.inner_apply']
  rw [map_mul]
  ring

variable [CompactSpace G] [IsFiniteMeasure ν]

theorem rep_coef : ∃ v w : Hil ν, ∀ γ : Dual G,
    (⟪w, rep ν γ v⟫_ℂ).re = ∫ q, observe γ q ∂ν := by
  let A : C(Phase G, ℂ) := 1
  let B : C(Phase G, ℂ) := ⟨fun q => conj (q.2 : ℂ), by fun_prop⟩
  let v := ContinuousMap.toLp 2 ν ℂ A
  let w := ContinuousMap.toLp 2 ν ℂ B
  refine ⟨v,w,fun γ => ?_⟩
  rw [L2.inner_def]
  change RCLike.re (∫ q, ⟪w q, rep ν γ v q⟫_ℂ ∂ν) = _
  rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) w (rep ν γ v))]
  apply integral_congr_ae
  filter_upwards [gP_rep ν γ v, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) ν A,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) ν B] with q h hv hw
  change v q = 1 at hv
  change w q = conj (q.2 : ℂ) at hw
  rw [h, hv, hw, mul_one, RCLike.inner_apply']
  rw [starRingEnd_self_apply]
  rfl

end Bourg
end

/-! ## Extraction of dissociated configurations -/

noncomputable section
namespace Bourg
open Filter ContinuousLinearMapWOT
open scoped Classical Topology

variable {Γ M I : Type} [CommGroup Γ]
variable [Monoid M] [Star M] [TopologicalSpace M] [T2Space M]
    [SeparatelyContinuousMul M] [ContinuousStar M]

abbrev gEX (W : Γ →* M) := closure (Set.range W)

def gEW (γ : I → Γ) (A B : Finset I) : Γ :=
  (∏ i ∈ A, γ i) * (∏ i ∈ B, γ i)⁻¹

def gET (W : Γ →* M) (x : M) (g : Γ) (p q : ℕ) : M :=
  W g * (x ^ p * (star x) ^ q)

omit [Star M] [T2Space M] [SeparatelyContinuousMul M] [ContinuousStar M] in
theorem gEX_mem (W : Γ →* M) (g : Γ) : W g ∈ gEX W :=
  subset_closure (Set.mem_range_self _)

omit [T2Space M] [SeparatelyContinuousMul M] in
theorem gEX_star (W : Γ →* M) (hs : ∀ g, W g⁻¹ = star (W g)) (x : M) (hx : x ∈ gEX W) :
    star x ∈ gEX W := by
  have hm : Set.MapsTo star (Set.range W) (Set.range W) := by
    rintro _ ⟨g, rfl⟩
    exact ⟨g⁻¹, hs g⟩
  exact hm.closure continuous_star hx

omit [Star M] [ContinuousStar M] in
theorem gEX_comm (W : Γ →* M) (x y : M) (hx : x ∈ gEX W) (hy : y ∈ gEX W) :
    Commute x y := by
  have h : ∀ a ∈ Set.range W, ∀ b ∈ Set.range W, a * b = b * a := by
    rintro _ ⟨g, rfl⟩ _ ⟨k, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm g k]
  change x * y = y * x
  refine eqOn_closure₂' h ?_ ?_ ?_ ?_ x hx y hy
  all_goals fun_prop

omit [T2Space M] in
theorem gET_mem (W : Γ →* M) (hs : ∀ g, W g⁻¹ = star (W g)) (x : M) (hx : x ∈ gEX W)
    (g : Γ) (p q : ℕ) : gET W x g p q ∈ gEX W :=
  (MonoidHom.mrange W).topologicalClosure.mul_mem (gEX_mem W g)
    ((MonoidHom.mrange W).topologicalClosure.mul_mem
      ((MonoidHom.mrange W).topologicalClosure.pow_mem hx p)
      ((MonoidHom.mrange W).topologicalClosure.pow_mem (gEX_star W hs x hx) q))

theorem gET_stable (W : Γ →* M) (hs : ∀ g, W g⁻¹ = star (W g))
    (d : M → Prop) (hd : ∀ a ∈ gEX W, ∀ᶠ b in 𝓝[gEX W] a, d b ↔ d a)
    (x : M) (hx : x ∈ gEX W) (g : Γ) (p q : ℕ) :
    ∀ᶠ b in comap W (𝓝 x),
      (d (gET W x g (p+1) q) → d (gET W x (g*b) p q)) ∧
      (d (gET W x g p (q+1)) → d (gET W x (g*b⁻¹) p q)) := by
  have ht : Tendsto W (comap W (𝓝 x)) (𝓝 x) := tendsto_comap
  have ht₁ : Tendsto (fun b => gET W x (g*b) p q)
      (comap W (𝓝 x)) (𝓝[gEX W] (gET W x g (p+1) q)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨?_, Eventually.of_forall fun _ => gET_mem W hs x hx _ _ _⟩
    simp only [gET, map_mul, mul_assoc, pow_succ' x p]
    exact (ht.mul_const _).const_mul _
  have ht₂ : Tendsto (fun b => gET W x (g*b⁻¹) p q)
      (comap W (𝓝 x)) (𝓝[gEX W] (gET W x g p (q+1))) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨?_, Eventually.of_forall fun _ => gET_mem W hs x hx _ _ _⟩
    have hc := (gEX_comm W x (star x) hx (gEX_star W hs x hx)).pow_left p
    simp only [gET, map_mul, hs, mul_assoc, pow_succ' (star x) q]
    rw [← mul_assoc (x^p), hc.eq, mul_assoc (star x)]
    exact (ht.star.mul_const _).const_mul _
  exact ((ht₁.eventually (hd _ (gET_mem W hs x hx _ _ _))).and
    (ht₂.eventually (hd _ (gET_mem W hs x hx _ _ _)))).mono
      fun _ h => ⟨h.1.mpr, h.2.mpr⟩

theorem gE_step [Fintype I] (W : Γ →* M) (hs : ∀ g, W g⁻¹ = star (W g))
    (d : M → Prop) (hd : ∀ a ∈ gEX W, ∀ᶠ b in 𝓝[gEX W] a, d b ↔ d a)
    (x : M) (hx : x ∈ gEX W) (h0 : ¬ d x) (h1 : d (x * (star x * x)))
    (γ : I → Γ) (N : ℕ) :
    ∃ b : Γ, ¬ d (W b) ∧ ∀ A B : Finset I,
      gEW γ A B * b ≠ 1 ∧ gEW γ A B * b⁻¹ ≠ 1 ∧
      ∀ p ≤ N, ∀ q ≤ N,
        (d (gET W x (gEW γ A B) (p+1) q) → d (gET W x (gEW γ A B * b) p q)) ∧
        (d (gET W x (gEW γ A B) p (q+1)) → d (gET W x (gEW γ A B * b⁻¹) p q)) := by
  have hne (g : Γ) : x ≠ W g := by
    intro he
    have ho : star x * x = 1 := by rw [he, ← hs, ← map_mul, inv_mul_cancel, map_one]
    rw [ho, mul_one] at h1
    exact h0 h1
  let l := comap W (𝓝 x)
  have hl : l.NeBot := comap_neBot_iff_frequently.mpr (mem_closure_iff_frequently.mp hx)
  have ht : Tendsto W l (𝓝 x) := tendsto_comap
  have havoid (g : Γ) : ∀ᶠ b in l, b ≠ g :=
    (ht.eventually (eventually_ne_nhds (hne g))).mono fun _ h => fun he => h (congrArg W he)
  have ht' : Tendsto W l (𝓝[gEX W] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall (gEX_mem W)⟩
  apply Eventually.exists (f := l)
  refine (Eventually.mono (ht'.eventually (hd x hx)) fun _ h => mt h.mp h0).and ?_
  refine eventually_all.mpr fun A => eventually_all.mpr fun B => ?_
  refine ((havoid (gEW γ A B)⁻¹).mono fun b h (he : gEW γ A B * b = 1) => h (eq_inv_of_mul_eq_one_left
    (by rw [mul_comm]; exact he))).and ?_
  refine ((havoid (gEW γ A B)).mono fun b h (he : gEW γ A B * b⁻¹ = 1) => h (mul_inv_eq_one.mp he).symm).and ?_
  refine (eventually_all_finite (Set.finite_Iic N)).mpr fun p _ => ?_
  refine (eventually_all_finite (Set.finite_Iic N)).mpr fun q _ => ?_
  exact gET_stable W hs d hd x hx _ p q

def gEset (γ : I → Γ) (i : I) (b : Γ) (j : I) : Γ := if j = i then b else γ j

theorem gEprod (γ : I → Γ) (i : I) (b : Γ) (A : Finset I) (hi : i ∉ A) :
    ∏ j ∈ A, gEset γ i b j = ∏ j ∈ A, γ j :=
  Finset.prod_congr rfl fun _ hj => if_neg (ne_of_mem_of_not_mem hj hi)

theorem gEW_pos (γ : I → Γ) (i : I) (b : Γ) (A B : Finset I)
    (ha : i ∈ A) (hb : i ∉ B) :
    gEW (gEset γ i b) A B = gEW γ (A.erase i) B * b := by
  unfold gEW
  rw [← Finset.prod_erase_mul _ _ ha, gEprod _ _ _ _ (Finset.notMem_erase _ _),
    gEprod _ _ _ _ hb, show gEset γ i b i = b from if_pos rfl, mul_right_comm]

theorem gEW_neg (γ : I → Γ) (i : I) (b : Γ) (A B : Finset I)
    (ha : i ∉ A) (hb : i ∈ B) :
    gEW (gEset γ i b) A B = gEW γ A (B.erase i) * b⁻¹ := by
  unfold gEW
  rw [← Finset.mul_prod_erase _ _ hb, gEprod _ _ _ _ (Finset.notMem_erase _ _),
    gEprod _ _ _ _ ha, show gEset γ i b i = b from if_pos rfl, mul_inv_rev, mul_assoc]

/- The unused positions are represented by p positive and q negative copies of x.
   Keeping all tests up to the available budget lets us replace one copy at a time. -/
theorem gE_fill [Fintype I] (W : Γ →* M) (hs : ∀ g, W g⁻¹ = star (W g))
    (d : M → Prop) (hd : ∀ a ∈ gEX W, ∀ᶠ b in 𝓝[gEX W] a, d b ↔ d a)
    (x : M) (hx : x ∈ gEX W) (h0 : ¬ d x)
    (hp : ∀ j : ℕ, 0 < j → d (x * (star x * x)^j)) (S : Finset I) :
    ∃ γ : I → Γ, (∀ i ∈ S, ¬ d (W (γ i))) ∧
      ∀ A B : Finset I, A ⊆ S → B ⊆ S → Disjoint A B →
        (A.card + B.card ≠ 0 → gEW γ A B ≠ 1) ∧
        (∀ p q : ℕ, p + q + S.card ≤ Fintype.card I →
          A.card + p = B.card + q + 1 → 0 < B.card + q →
          d (gET W x (gEW γ A B) p q)) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1, by simp, ?_⟩
    intro A B hA hB _
    rw [Finset.subset_empty.mp hA, Finset.subset_empty.mp hB]
    simp only [Finset.card_empty, zero_add, ne_eq, not_true_eq_false, false_implies, true_and]
    intro p q _ he hq
    have hc := gEX_comm W (star x) x (gEX_star W hs x hx) hx
    have ht := hp q hq
    rw [hc.eq, hc.symm.mul_pow] at ht
    simp only [gET, gEW, Finset.prod_empty, inv_one, one_mul, map_one, he, pow_succ' x,
      mul_assoc]
    exact ht
  | @insert i S hi ih =>
    obtain ⟨γ, hγ, hprev⟩ := ih
    obtain ⟨b, hb, htests⟩ := gE_step W hs d hd x hx h0
      (by simpa only [pow_one] using hp 1 (by decide)) γ (Fintype.card I)
    refine ⟨gEset γ i b, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simpa [gEset] using hb
      · rw [gEset, if_neg (ne_of_mem_of_not_mem hj hi)]
        exact hγ j hj
    intro A B hA hB hdis
    rw [Finset.subset_insert_iff] at hA hB
    have hc := Finset.card_insert_of_notMem hi
    by_cases hia : i ∈ A
    · have hib : i ∉ B := Finset.disjoint_left.mp hdis hia
      rw [Finset.erase_eq_of_notMem hib] at hB
      rw [gEW_pos γ i b A B hia hib]
      refine ⟨fun _ => (htests _ _).1, ?_⟩
      intro p q ht he hq
      have hcard := Finset.card_erase_add_one hia
      apply (htests (A.erase i) B).2.2 p (by omega) q (by omega) |>.1
      exact (hprev _ _ hA hB (hdis.mono_left (Finset.erase_subset _ _))).2
        (p+1) q (by omega) (by omega) hq
    rw [Finset.erase_eq_of_notMem hia] at hA
    by_cases hib : i ∈ B
    · rw [gEW_neg γ i b A B hia hib]
      refine ⟨fun _ => (htests _ _).2.1, ?_⟩
      intro p q ht he hq
      have hcard := Finset.card_erase_add_one hib
      apply (htests A (B.erase i)).2.2 p (by omega) q (by omega) |>.2
      exact (hprev _ _ hA hB (hdis.mono_right (Finset.erase_subset _ _))).2
        p (q+1) (by omega) (by omega) (by omega)
    rw [Finset.erase_eq_of_notMem hib] at hB
    have hw : gEW (gEset γ i b) A B = gEW γ A B := by
      rw [gEW, gEprod _ _ _ A hia, gEprod _ _ _ B hib, gEW]
    rw [hw]
    exact ⟨(hprev A B hA hB hdis).1, fun p q ht =>
      (hprev A B hA hB hdis).2 p q (by omega)⟩

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

abbrev extractSet (U : Γ →* (H →L[ℂ] H)) : Set (H →WOT[ℂ] H) :=
  closure (Set.range fun g => ofCLM (U g))

theorem extract_exceptional (U : Γ →* (H →L[ℂ] H))
    (hstar : ∀ g, U g⁻¹ = star (U g))
    (d : (H →WOT[ℂ] H) → Prop)
    (hd : ∀ a ∈ extractSet U, ∀ᶠ b in 𝓝[extractSet U] a, d b ↔ d a)
    (x : H →WOT[ℂ] H) (hx : x ∈ extractSet U) (h0 : ¬ d x)
    (hp : ∀ j : ℕ, 0 < j → d (ofCLM (x.toCLM * (star x.toCLM * x.toCLM)^j)))
    (I : Type) [Fintype I] :
    ∃ γ : I → Γ,
      (∀ i, ¬ d (ofCLM (U (γ i)))) ∧
      (∀ A B : Finset I, Disjoint A B → A.card + B.card ≠ 0 →
        (∏ i ∈ A, γ i) * (∏ i ∈ B, γ i)⁻¹ ≠ 1) ∧
      (∀ A B : Finset I, Disjoint A B → A.card = B.card + 1 → 0 < B.card →
        d (ofCLM (U ((∏ i ∈ A, γ i) * (∏ i ∈ B, γ i)⁻¹)))) := by
  let W : Γ →* (H →WOT[ℂ] H) :=
    { toFun := fun g => ofCLM (U g)
      map_one' := by rw [map_one, ofCLM_one]
      map_mul' := fun a b => by rw [map_mul, ofCLM_mul] }
  have hs (g : Γ) : W g⁻¹ = star (W g) := congrArg ofCLM (hstar g)
  obtain ⟨γ, hγ, h⟩ := gE_fill W hs d hd x hx h0 hp (Finset.univ : Finset I)
  refine ⟨γ, fun i => hγ i (Finset.mem_univ _), ?_, ?_⟩
  · exact fun A B hAB => (h A B (Finset.subset_univ _) (Finset.subset_univ _) hAB).1
  · intro A B hAB he hB
    have hfinal := (h A B (Finset.subset_univ _) (Finset.subset_univ _) hAB).2
      0 0 (by simp) (by simpa only [Nat.add_zero] using he) (by simpa using hB)
    simp only [gET, pow_zero, mul_one] at hfinal
    exact hfinal

end Bourg
end

/-! ## Lifting by finite Riesz products -/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate Classical
namespace Bourg

def gR_root (N : ℕ) : Circle := Circle.exp (2 * Real.pi / N)

theorem gR_root_pow (N : ℕ) (hN : 0 < N) : gR_root N ^ N = 1 := by
  have h : (N : ℝ) ≠ 0 := by positivity
  rw [gR_root, ← Circle.exp_natCast_mul, mul_div_cancel₀ _ h, Circle.exp_two_pi]

theorem gR_root_inj {N a b : ℕ} (ha : a < N) (hb : b < N)
    (he : gR_root N ^ a = gR_root N ^ b) : a = b := by
  rw [gR_root, ← Circle.exp_natCast_mul, ← Circle.exp_natCast_mul,
    Circle.exp_eq_exp] at he
  obtain ⟨m,hm⟩ := he
  have hN : 0 < (N : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt ha
  have ha' : (a : ℝ) < N := by exact_mod_cast ha
  have hb' : (b : ℝ) < N := by exact_mod_cast hb
  have hx : (a : ℝ) = b + (m : ℝ) * N := by
    apply mul_right_cancel₀ (show 2 * Real.pi / N ≠ 0 by positivity)
    rw [hm, add_mul, mul_assoc (m : ℝ), mul_div_cancel₀ _ hN.ne']
  have hlo : -1 < m := by
    by_contra! hn
    have h' : (m : ℝ) ≤ -1 := by exact_mod_cast hn
    linarith [mul_le_mul_of_nonneg_right h' hN.le, Nat.cast_nonneg (α := ℝ) a]
  have hhi : m < 1 := by
    by_contra! hn
    have h' : 1 ≤ (m : ℝ) := by exact_mod_cast hn
    linarith [mul_le_mul_of_nonneg_right h' hN.le, Nat.cast_nonneg (α := ℝ) b]
  have hzero : m = 0 := by omega
  simpa [hzero] using hx

def gR_phase (z : Circle) (a b : ℕ) : Circle := z ^ a * (z ^ b)⁻¹

theorem gR_geometric {N a b : ℕ} (ha : a < N) (hb : b < N) :
    (∑ j ∈ Finset.range N, (gR_phase (gR_root N ^ j) a b : ℂ)) =
      if a = b then (N : ℂ) else 0 := by
  by_cases he : a = b
  · simp [gR_phase,he]
  rw [if_neg he]
  let z := gR_phase (gR_root N) a b
  have hp (j : ℕ) : gR_phase (gR_root N ^ j) a b = z ^ j := by
    simp only [z,gR_phase,mul_pow,inv_pow,← pow_mul,Nat.mul_comm j]
  have hz : z ≠ 1 := fun h => he (gR_root_inj ha hb (mul_inv_eq_one.mp h))
  have hz' : (z : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr fun h => hz (Circle.ext h)
  have hn : (z : ℂ) ^ N = 1 := by
    rw [← Circle.coe_pow, ← hp, gR_root_pow N (Nat.zero_lt_of_lt ha)]
    simp [gR_phase]
  simp only [hp, Circle.coe_pow]
  exact (mul_eq_zero.mp ((geom_sum_mul (z : ℂ) N).trans (sub_eq_zero.mpr hn))).resolve_right hz'

theorem gR_phase_shift (z : Circle) (a b : ℕ) :
    conj (z : ℂ) * (gR_phase z a b : ℂ) = gR_phase z a (b + 1) := by
  rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul]
  congr 1
  simp only [gR_phase, pow_succ, mul_inv_rev]
  ac_rfl

end Bourg
end

noncomputable section
open MeasureTheory
open scoped ComplexConjugate Classical
namespace Bourg

variable {G : Type} [TopologicalSpace G] [AddCommGroup G]
    {ι : Type} [Fintype ι]

def gR_freq (γ : ι → Dual G) (A B : Finset ι) : Dual G :=
  (∏ i ∈ A, γ i) * (∏ i ∈ B, γ i)⁻¹

def gR_term (γ : ι → Dual G) (b : ι → ℝ) (A B : Finset ι) : C(G,ℂ) :=
  ((∏ i ∈ A, (b i : ℂ)/2) * ∏ i ∈ B, (b i : ℂ)/2) • ch (gR_freq γ A B)

def gR_poly (γ : ι → Dual G) (b : ι → ℝ) (z : Circle) : C(G,ℂ) :=
  ∑ A ∈ Finset.univ.powerset, ∑ B ∈ (Finset.univ \ A).powerset,
    (gR_phase z A.card B.card : ℂ) • gR_term γ b A B

def gR_slice (γ : ι → Dual G) (b : ι → ℝ) : C(G,ℂ) :=
  ∑ A ∈ Finset.univ.powerset, ∑ B ∈ (Finset.univ \ A).powerset,
    if A.card = B.card+1 then (2 : ℂ) • gR_term γ b A B else 0

omit [Fintype ι] in
theorem gR_prod (γ : ι → Dual G) (A : Finset ι) (x : G) :
    ch (∏ i ∈ A, γ i) x = ∏ i ∈ A, ch (γ i) x := by
  induction A using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; rfl
  | @insert i A hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, ← ih]
    rfl

omit [Fintype ι] in
theorem gR_freq_apply (γ : ι → Dual G) (A B : Finset ι) (x : G) :
    ch (gR_freq γ A B) x =
      (∏ i ∈ A, ch (γ i) x) * ∏ i ∈ B, conj (ch (γ i) x) := by
  rw [← map_prod, ← gR_prod, ← gR_prod]
  change (_ * (_ : Circle)⁻¹ : Circle).val = _
  rw [Circle.coe_mul, Circle.coe_inv_eq_conj]
  rfl

omit [Fintype ι] in
theorem gR_factor (γ : ι → Dual G) (b : ι → ℝ) (z : Circle) (x : G) (A B : Finset ι) :
    ((gR_phase z A.card B.card : ℂ) • gR_term γ b A B) x =
      (∏ i ∈ A, (z : ℂ) * (b i / 2 : ℂ) * ch (γ i) x) *
      ∏ i ∈ B, conj ((z : ℂ) * (b i / 2 : ℂ) * ch (γ i) x) := by
  simp only [gR_term, ContinuousMap.smul_apply, smul_eq_mul, gR_freq_apply,
    gR_phase, Circle.coe_mul, Circle.coe_inv_eq_conj, Circle.coe_pow,
    map_mul, map_div₀, map_ofNat, Complex.conj_ofReal, map_pow, Finset.prod_mul_distrib,
    Finset.prod_const]
  ring

theorem gR_expand (γ : ι → Dual G) (b : ι → ℝ) (z : Circle) (x : G) :
    gR_poly γ b z x =
      ∏ i, ((z : ℂ) * (b i / 2 : ℂ) * ch (γ i) x +
      (1 + conj ((z : ℂ) * (b i / 2 : ℂ) * ch (γ i) x))) := by
  rw [Finset.prod_add]
  simp only [gR_poly, ContinuousMap.sum_apply, gR_factor, Finset.prod_one_add, Finset.mul_sum]

theorem gR_pos_factor (y : ℂ) (hy : ‖y‖ ≤ 1 / 2) :
    (‖y + (1 + conj y)‖ : ℂ) = y + (1 + conj y) := by
  have he : y + (1 + conj y) = ↑(1 + 2 * y.re) := by
    rw [add_left_comm, Complex.add_conj, Complex.ofReal_add, Complex.ofReal_one]
  have hp : 0 ≤ 1 + 2 * y.re := by
    linarith [(abs_le.mp ((Complex.abs_re_le_norm y).trans hy)).1]
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp]

theorem gR_positive (γ : ι → Dual G) (b : ι → ℝ) (hb : ∀ i, |b i| ≤ 1)
    (z : Circle) (x : G) :
    (‖gR_poly γ b z x‖ : ℂ) = gR_poly γ b z x := by
  rw [gR_expand, norm_prod, Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  apply gR_pos_factor
  have hx : ‖ch (γ i) x‖ = 1 := Circle.norm_coe _
  rw [norm_mul, norm_mul, norm_div, Circle.norm_coe, hx, Complex.norm_real,
    Real.norm_eq_abs, one_mul, mul_one]
  norm_num
  linarith [hb i]

end Bourg
end

noncomputable section
open MeasureTheory
open scoped ComplexConjugate Classical
namespace Bourg

variable {G : Type} [TopologicalSpace G] [AddCommGroup G]

omit [AddCommGroup G] in
theorem gR_term_average {N a b : ℕ} (ha : a < N) (hb : b + 1 < N)
    (u : C(G,ℂ)) :
    (∑ j ∈ Finset.range N, (2 * conj ((gR_root N ^ j : Circle) : ℂ)) •
        ((gR_phase (gR_root N ^ j) a b : ℂ) • u)) =
      (N : ℂ) • (if a = b+1 then (2 : ℂ) • u else 0) := by
  simp only [smul_smul, mul_assoc, gR_phase_shift]
  rw [← Finset.sum_smul, ← Finset.mul_sum, gR_geometric ha hb]
  split
  · rw [mul_comm, mul_smul]
  · ext x
    simp [smul_eq_mul]

variable {ι : Type} [Fintype ι]

theorem gR_average (γ : ι → Dual G) (b : ι → ℝ) {N : ℕ} (hN : Fintype.card ι + 1 < N) :
    (∑ j ∈ Finset.range N, (2 * conj ((gR_root N ^ j : Circle) : ℂ)) •
        gR_poly γ b (gR_root N ^ j)) = (N : ℂ) • gR_slice γ b := by
  simp only [gR_poly, gR_slice, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro B _
  refine gR_term_average ?_ ?_ _
  · exact (Finset.card_le_univ A).trans_lt (lt_trans (Nat.lt_succ_self _) hN)
  · exact (Nat.succ_le_succ (Finset.card_le_univ B)).trans_lt hN

variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsAddHaarMeasure]

def gR_cf (δ : Dual G) : C(G,ℂ) →ₗ[ℂ] ℂ where
  toFun := cf μ δ
  map_add' f g := by
    simp only [cf, ContinuousMap.add_apply, add_mul]
    apply integral_add
    · exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
    · exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  map_smul' r f := by
    simp only [cf, ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]
    exact integral_const_mul _ _

theorem gR_B_disj (A B : Finset ι) (hB : B ∈ (Finset.univ \ A).powerset) : Disjoint A B :=
  Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hB)

theorem gR_mass (hcf : ∀ γ δ : Dual G, cf μ γ (ch δ) = if γ = δ then (mass μ : ℂ) else 0)
    (γ : ι → Dual G)
    (hd : ∀ A B : Finset ι, Disjoint A B → A.card + B.card ≠ 0 → gR_freq γ A B ≠ 1)
    (b : ι → ℝ) (hb : ∀ i, |b i| ≤ 1) (z : Circle) :
    size μ (gR_poly γ b z) = mass μ := by
  apply Complex.ofReal_injective
  have he : (size μ (gR_poly γ b z) : ℂ) = gR_cf μ 1 (gR_poly γ b z) := by
    rw [size, ← integral_complex_ofReal]
    change _ = ∫ x, gR_poly γ b z x * conj (1 : ℂ) ∂μ
    simp only [gR_positive γ b hb z, map_one, mul_one]
  rw [he]
  have hc (δ : Dual G) : gR_cf μ 1 (ch δ) = if (1 : Dual G) = δ then (mass μ : ℂ) else 0 :=
    hcf 1 δ
  simp only [gR_poly, gR_term, map_sum, map_smul, smul_eq_mul, hc]
  rw [Finset.sum_eq_single_of_mem ∅ (by simp)]
  · rw [Finset.sum_eq_single_of_mem ∅ (by simp)]
    · simp [gR_freq,gR_phase]
    intro B hB hn
    have hne := hd ∅ B (gR_B_disj _ _ hB) (by simpa using hn)
    simp [Ne.symm hne]
  intro A _ hn
  apply Finset.sum_eq_zero
  intro B hB
  have hne := hd A B (gR_B_disj _ _ hB) (by
    have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hn)
    omega)
  simp [Ne.symm hne]

theorem gR_size_norm (f : C(G,ℂ)) : size μ f = ‖inc μ f‖ := by
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) μ f] with x h
  exact congrArg norm h.symm

theorem gR_size_bound (hcf : ∀ γ δ : Dual G, cf μ γ (ch δ) = if γ = δ then (mass μ : ℂ) else 0)
    (γ : ι → Dual G)
    (hd : ∀ A B : Finset ι, Disjoint A B → A.card + B.card ≠ 0 → gR_freq γ A B ≠ 1)
    (b : ι → ℝ) (hb : ∀ i, |b i| ≤ 1) :
    size μ (gR_slice γ b) ≤ 2 * mass μ := by
  let N := Fintype.card ι + 2
  have hN : Fintype.card ι + 1 < N := Nat.lt_succ_self _
  have hN' : 0 < (N : ℝ) := by dsimp [N]; positivity
  apply le_of_mul_le_mul_left _ hN'
  have hnorm (z : Circle) : ‖inc μ ((2 * conj (z : ℂ)) • gR_poly γ b z)‖ = 2 * mass μ := by
    rw [map_smul, norm_smul, ← gR_size_norm, gR_mass μ hcf γ hd b hb]
    simp [Circle.norm_coe]
  rw [gR_size_norm]
  calc
    _ = ‖inc μ ((N : ℂ) • gR_slice γ b)‖ := by simp [norm_smul]
    _ ≤ ∑ j ∈ Finset.range N,
        ‖inc μ ((2 * conj ((gR_root N ^ j : Circle) : ℂ)) • gR_poly γ b (gR_root N ^ j))‖ := by
      rw [← gR_average γ b hN, map_sum]
      exact norm_sum_le _ _
    _ = _ := by simp only [hnorm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end Bourg
end

noncomputable section
open MeasureTheory
open scoped ComplexConjugate Classical
namespace Bourg

variable {G : Type} [TopologicalSpace G] [AddCommGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure]
    {ι : Type} [Fintype ι]

theorem gR_modulo (E : Submodule ℂ (L μ)) (γ : ι → Dual G)
    (hg : ∀ A B : Finset ι, Disjoint A B → A.card = B.card + 1 → 0 < B.card →
      gR_freq γ A B ∈ freq μ E)
    (b : ι → ℝ) :
    inc μ (gR_slice γ b - ∑ i, (b i : ℂ) • ch (γ i)) ∈ E := by
  let Q := E.mkQ.comp (inc μ).toLinearMap
  have hkill (A B : Finset ι) (hB : B ∈ (Finset.univ \ A).powerset)
      (hn : B ≠ ∅) :
      Q (if A.card = B.card+1 then (2 : ℂ) • gR_term γ b A B else 0) = 0 := by
    split
    · rename_i he
      have hh : inc μ (ch (gR_freq γ A B)) ∈ E :=
        hg A B (gR_B_disj A B hB) he (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hn))
      have hz : Q (ch (gR_freq γ A B)) = 0 := (Submodule.Quotient.mk_eq_zero E).mpr hh
      rw [gR_term, map_smul, map_smul, hz, smul_zero, smul_zero]
    · exact map_zero Q
  suffices hx : Q (gR_slice γ b) = Q (∑ i, (b i : ℂ) • ch (γ i)) by
    refine (Submodule.Quotient.mk_eq_zero E).mp ?_
    change Q _ = 0
    rw [map_sub, hx, sub_self]
  rw [gR_slice, map_sum, map_sum]
  calc
    _ = ∑ A ∈ (Finset.univ : Finset ι).powerset,
        if A.card = 1 then Q ((2 : ℂ) • gR_term γ b A ∅) else 0 := by
      apply Finset.sum_congr rfl
      intro A _
      rw [map_sum, Finset.sum_eq_single_of_mem ∅ (by simp) (hkill A)]
      simp only [Finset.card_empty, zero_add, apply_ite Q, map_zero]
    _ = _ := by
      rw [← Finset.sum_filter, ← Finset.powersetCard_eq_filter,
        Finset.powersetCard_one, Finset.sum_map]
      apply Finset.sum_congr rfl
      intro i _
      change Q ((2 : ℂ) • gR_term γ b {i} ∅) = _
      simp only [gR_term, gR_freq, Finset.prod_empty, Finset.prod_singleton, inv_one, mul_one,
        smul_smul, mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0)]

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [Fintype ι] in
theorem gR_inj (γ : ι → Dual G)
    (hd : ∀ A B : Finset ι, Disjoint A B → A.card + B.card ≠ 0 → gR_freq γ A B ≠ 1) :
    Function.Injective γ := by
  intro i j he
  by_contra hne
  apply hd {i} {j} (by simp [hne]) (by simp)
  simp [gR_freq,he]

theorem produce_lift (E : Submodule ℂ (L μ))
    (hcf : ∀ γ δ : Dual G, cf μ γ (ch δ) = if γ = δ then (mass μ : ℂ) else 0)
    (hvan : ∀ γ ∉ freq μ E, ∀ f, inc μ f ∈ E → cf μ γ f = 0)
    (n : ℕ) (γ : Signs (Fin n) → Dual G) (hout : ∀ i, γ i ∉ freq μ E)
    (hd : ∀ A B : Finset (Signs (Fin n)), Disjoint A B → A.card + B.card ≠ 0 →
      (∏ i ∈ A, γ i) * (∏ i ∈ B, γ i)⁻¹ ≠ 1)
    (hg : ∀ A B : Finset (Signs (Fin n)), Disjoint A B → A.card = B.card + 1 → 0 < B.card →
      (∏ i ∈ A, γ i) * (∏ i ∈ B, γ i)⁻¹ ∈ freq μ E) :
    Lifts μ E n := by
  refine ⟨γ,fun s => hvan _ (hout s),fun b hb => ?_⟩
  have hm := gR_modulo μ E γ hg b
  refine ⟨gR_slice γ b,gR_size_bound μ hcf γ hd b hb,hm,fun s => ?_⟩
  have he : gR_cf μ (γ s) (gR_slice γ b - ∑ i, (b i : ℂ) • ch (γ i)) = 0 :=
    hvan _ (hout s) _ hm
  have hc (i : Signs (Fin n)) :
      gR_cf μ (γ s) (ch (γ i)) = if s = i then (mass μ : ℂ) else 0 := by
    change cf μ (γ s) (ch (γ i)) = _
    rw [hcf, (gR_inj γ hd).eq_iff]
    by_cases hs : s = i <;> simp [hs]
  rw [map_sub, sub_eq_zero, map_sum] at he
  refine he.trans ?_
  simp only [map_smul, hc, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  exact mul_comm _ _

end Bourg
end

/-! ## The logarithmic obstruction -/

/- The logarithmic obstruction to uniformly bounded sign lifts.

For a sign cube of dimension n and t = √n, we build a trace witness using
one lift of each translate of majority, corrected by first-order lifts.
A clipped logarithm produces an operator bounded by 2 on the subspace,
while its trace on the witness contains a factor log t.
-/

noncomputable section
open MeasureTheory
open scoped Classical ComplexConjugate
namespace Bourg


/- The sum of the first Walsh coefficients of majority is large by Khintchine. -/
variable {ι : Type} [Fintype ι]

def gLmaj (r : Signs ι) : ℝ := if 0 ≤ ∑ i, sgn (r i) then 1 else -1

def gLflip (r s : Signs ι) : Signs ι := fun i => if r i then s i else !(s i)

def gLb (i : ι) : ℝ := ∑ r : Signs ι, sgn (r i) * gLmaj r

theorem gLsgn (b : Bool) : |sgn b| = 1 := by cases b <;> simp [sgn]

theorem gLmaj_abs (r : Signs ι) : |gLmaj r| = 1 := by
  unfold gLmaj
  split <;> simp

omit [Fintype ι] in
theorem gLflip_comm (r s : Signs ι) : gLflip r s = gLflip s r := by
  funext i
  unfold gLflip
  cases r i <;> cases s i <;> rfl

theorem gLflip_dot (r : Signs ι) (i : ι) :
    ∑ s : Signs ι, sgn (s i) * gLmaj (gLflip r s) = sgn (r i) * gLb i := by
  have inv : Function.Involutive (gLflip r) := by
    intro s
    funext j
    unfold gLflip
    cases r j <;> simp
  rw [gLb, Finset.mul_sum]
  refine Fintype.sum_equiv (inv.toPerm) _ _ fun s => ?_
  change _ = sgn (r i) * (sgn (gLflip r s i) * gLmaj (gLflip r s))
  rw [← mul_assoc]
  congr 1
  unfold gLflip
  cases r i <;> cases s i <;> norm_num [sgn]

theorem gLb_sum :
    ∑ i : ι, gLb i = ∑ r : Signs ι, |∑ i, sgn (r i)| := by
  unfold gLb
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_mul, gLmaj]
  split
  · rw [abs_of_nonneg ‹_›, mul_one]
  · rw [abs_of_neg (lt_of_not_ge ‹_›), mul_neg_one]

theorem gLcard : 0 < (Fintype.card (Signs ι) : ℝ) := by
  exact_mod_cast Fintype.card_pos

theorem gLsum_upper (a : ι → ℝ) (ha : ∀ i, |a i| = 1) :
    ∑ r : Signs ι, |∑ i, sgn (r i) * a i| ≤
      (Fintype.card (Signs ι) : ℝ) * Real.sqrt (Fintype.card ι) := by
  have h := kh_upper ι fun i => (a i : ℂ)
  simp only [av, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.norm_real,
    Real.norm_eq_abs, ha, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at h
  exact (inv_mul_le_iff₀ gLcard).mp h

theorem gLb_upper :
    ∑ i : ι, |gLb i| ≤ (Fintype.card (Signs ι) : ℝ) * Real.sqrt (Fintype.card ι) := by
  let a : ι → ℝ := fun i => if 0 ≤ gLb i then 1 else -1
  have ha (i : ι) : |a i| = 1 := by dsimp [a]; split <;> simp
  refine le_trans ?_ (gLsum_upper a ha)
  have hb (i : ι) : |gLb i| = gLb i * a i := by
    dsimp [a]
    split
    · rw [abs_of_nonneg ‹_›, mul_one]
    · rw [abs_of_neg (lt_of_not_ge ‹_›), mul_neg_one]
  simp_rw [hb]
  conv_lhs =>
    unfold gLb
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun r _ => ?_
  simp_rw [show ∀ i, sgn (r i) * gLmaj r * a i = sgn (r i) * a i * gLmaj r by
    intro i; ring]
  rw [← Finset.sum_mul]
  exact (le_abs_self _).trans_eq (by rw [abs_mul, gLmaj_abs, mul_one])

theorem gLb_lower :
    Real.sqrt (Fintype.card ι) ≤
      2 * ((Fintype.card (Signs ι) : ℝ)⁻¹ * ∑ i : ι, gLb i) := by
  rw [gLb_sum]
  simpa only [av, mul_one, norm_one, one_pow, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs] using
    kh_lower ι (fun _ => 1)

/- Projecting a unimodular family on the first Walsh level gives vectors in the unit ball. -/
theorem gLsq (v : ι → ℂ) (C : ℝ)
    (h : ∀ a : ι → ℂ, ∑ i, ‖a i‖^2 = 1 → ‖∑ i, a i * v i‖ ≤ C) :
    ∑ i, ‖v i‖^2 ≤ C^2 := by
  let r := Real.sqrt (∑ i, ‖v i‖^2)
  have hr : r^2 = ∑ i, ‖v i‖^2 := Real.sq_sqrt (by positivity)
  rw [← hr]
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  rcases hr0.eq_or_lt with h0|h0
  · rw [← h0]
    simp [sq_nonneg]
  let a := fun i => conj (v i) / (r : ℂ)
  have ha : ∑ i, ‖a i‖^2 = 1 := by
    simp only [a, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos h0, div_pow, ← Finset.sum_div, ← hr, div_self (by positivity : r^2 ≠ 0)]
  have hv : ∑ i, a i * v i = (r : ℂ) := by
    simp only [a, div_mul_eq_mul_div, mul_comm (conj _) _, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, ← Finset.sum_div, ← Complex.ofReal_sum, ← hr]
    rw [Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ (by exact_mod_cast h0.ne')]
  have hc := h a ha
  rw [hv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0] at hc
  exact pow_le_pow_left₀ h0.le hc 2

def gLproj (q : Signs ι → ℂ) (i : ι) : ℂ :=
  Complex.ofReal ((Fintype.card (Signs ι) : ℝ)⁻¹) * ∑ s, (sgn (s i) : ℂ) * q s

theorem gLproj_bound (q : Signs ι → ℂ) (hq : ∀ s, ‖q s‖ = 1) :
    ∑ i, ‖gLproj q i‖^2 ≤ 1 := by
  rw [← one_pow 2]
  apply gLsq
  intro a ha
  have he : ∑ i, a i * gLproj q i =
      Complex.ofReal ((Fintype.card (Signs ι) : ℝ)⁻¹) *
        ∑ s, (∑ i, (sgn (s i) : ℂ) * a i) * q s := by
    unfold gLproj
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr gLcard)]
  have hu := kh_upper ι a
  rw [ha, Real.sqrt_one] at hu
  refine le_trans ?_ hu
  unfold av
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr gLcard.le)
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, hq, mul_one, le_refl]

variable {G : Type} [TopologicalSpace G] [AddCommGroup G]

def gLz (γ : Signs ι → Dual G) (i : ι) (x : G) : ℂ :=
  gLproj (fun s => conj (ch (γ s) x)) i

theorem gLz_bound (γ : Signs ι → Dual G) (x : G) : ∑ i, ‖gLz γ i x‖^2 ≤ 1 := by
  apply gLproj_bound
  intro s
  rw [Complex.norm_conj]
  exact Circle.norm_coe _

theorem gLz_cont (γ : Signs ι → Dual G) (i : ι) : Continuous (gLz γ i) := by
  unfold gLz gLproj
  fun_prop

/- The clipped logarithm controls the coordinatewise pairing of two unit vectors. -/
def gLlog (t x : ℝ) : ℝ := -Real.log (max t⁻¹ x)

theorem gLlog_cont (t : ℝ) (ht : 0 < t) : Continuous (gLlog t) := by
  unfold gLlog
  refine Continuous.neg (Continuous.log (by fun_prop) fun x => ?_)
  exact ne_of_gt (lt_of_lt_of_le (inv_pos.mpr ht) (le_max_left _ _))

theorem gLlog_inv (t : ℝ) : gLlog t t⁻¹ = Real.log t := by
  simp [gLlog]

theorem gLlog_one (t : ℝ) (ht : 1 ≤ t) : gLlog t 1 = 0 := by
  simp [gLlog, max_eq_right (inv_le_one_of_one_le₀ ht)]

theorem gLlog_step (t x y : ℝ) (ht : 0 < t) (hx : 0 ≤ x) (hxy : x ≤ y) :
    x * |gLlog t x - gLlog t y| ≤ y := by
  have ha : 0 < max t⁻¹ x := lt_of_lt_of_le (inv_pos.mpr ht) (le_max_left _ _)
  unfold gLlog
  rcases le_total y t⁻¹ with h|h
  · rw [max_eq_left (hxy.trans h), max_eq_left h, sub_self, abs_zero, mul_zero]
    exact hx.trans hxy
  rw [max_eq_right h, neg_sub_neg, abs_of_nonneg (sub_nonneg.mpr
    (Real.log_le_log ha (max_le h hxy)))]
  have hy : 0 < y := (inv_pos.mpr ht).trans_le h
  rw [← Real.log_div hy.ne' ha.ne']
  calc
    _ ≤ x * (y / max t⁻¹ x) := mul_le_mul_of_nonneg_left
        ((Real.log_le_sub_one_of_pos (by positivity)).trans (sub_le_self _ zero_le_one)) hx
    _ ≤ max t⁻¹ x * (y / max t⁻¹ x) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    _ = y := mul_div_cancel₀ _ ha.ne'

theorem gLlog_mul (t x y : ℝ) (ht : 0 < t) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * y * |gLlog t x - gLlog t y| ≤ x^2 + y^2 := by
  rcases le_total x y with h|h
  · rw [mul_comm x, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (gLlog_step t x y ht hx h) hy).trans
      (by rw [← sq]; exact le_add_of_nonneg_left (sq_nonneg x))
  · rw [abs_sub_comm, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (gLlog_step t y x ht hy h) hx).trans
      (by rw [← sq]; exact le_add_of_nonneg_right (sq_nonneg y))

theorem gLlog_bound {ι : Type} [Fintype ι] (t : ℝ) (ht : 0 < t)
    (a z : ι → ℂ) (ha : ∑ i, ‖a i‖^2 = 1) (hz : ∑ i, ‖z i‖^2 ≤ 1) :
    ‖∑ i, a i * (z i * (gLlog t ‖z i‖ : ℂ) - (gLlog t ‖a i‖ : ℂ) * z i)‖ ≤ 2 := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, (‖a i‖^2 + ‖z i‖^2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_comm (z i), ← sub_mul, ← Complex.ofReal_sub, norm_mul, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, mul_comm |(_ : ℝ)|, ← mul_assoc,
          abs_sub_comm]
      exact gLlog_mul _ _ _ ht (norm_nonneg _) (norm_nonneg _)
    _ ≤ 2 := by rw [Finset.sum_add_distrib, ha]; linarith

/- Pair the input with logarithmically weighted Walsh projections of the characters. -/
variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure]

theorem gLint (f : C(G, ℂ)) : Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem gLint_mul (f q : C(G, ℂ)) : Integrable (fun x => f x * q x) μ :=
  gLint μ (f*q)

def gLp (q : C(G, ℂ)) : C(G, ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∫ x, f x * q x ∂μ
  map_add' f h := by
    simp only [ContinuousMap.add_apply, add_mul]
    exact integral_add (gLint_mul μ f q) (gLint_mul μ h q)
  map_smul' a f := by
    simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc]
    exact integral_const_mul _ _

def gLpFlip (f : C(G, ℂ)) : C(G, ℂ) →ₗ[ℂ] ℂ where
  toFun q := gLp μ q f
  map_add' q r := by
    change (∫ x, f x * (q x + r x) ∂μ) = _
    simp only [mul_add]
    exact integral_add (gLint_mul μ f q) (gLint_mul μ f r)
  map_smul' a q := by
    change (∫ x, f x * (a * q x) ∂μ) = a * (∫ x, f x * q x ∂μ)
    simp only [mul_left_comm (f _) a]
    exact integral_const_mul _ _

theorem gLp_bound (f q : C(G, ℂ)) (hq : ∀ x, ‖q x‖ ≤ 2) :
    ‖gLpFlip μ f q‖ ≤ 2 * size μ f := by
  unfold size
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le ((gLint μ f).norm.const_mul 2) ?_
  apply Filter.Eventually.of_forall
  intro x
  change ‖f x * q x‖ ≤ _
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hq x) (norm_nonneg _)

def gLZ (γ : Signs ι → Dual G) (i : ι) : C(G, ℂ) := ⟨gLz γ i, gLz_cont γ i⟩

def gLQ (γ : Signs ι → Dual G) (t : ℝ) (ht : 0 < t) (i : ι) : C(G, ℂ) :=
  ⟨fun x => gLz γ i x * (gLlog t ‖gLz γ i x‖ : ℂ),
   (gLz_cont γ i).mul (Complex.continuous_ofReal.comp
     ((gLlog_cont t ht).comp (gLz_cont γ i).norm))⟩

def gLU (γ : Signs ι → Dual G) (t : ℝ) (ht : 0 < t) (i : ι) :
    C(G, ℂ) →ₗ[ℂ] ℂ := gLp μ (gLQ γ t ht i)

theorem gLZ_cf (γ : Signs ι → Dual G) (f : C(G, ℂ)) (i : ι) :
    gLpFlip μ f (gLZ γ i) = gLproj (fun s => cf μ (γ s) f) i := by
  have he : gLZ γ i = Complex.ofReal ((Fintype.card (Signs ι) : ℝ)⁻¹) •
      ∑ s, (sgn (s i) : ℂ) • star (ch (γ s)) := by
    ext x
    simp only [ContinuousMap.smul_apply, ContinuousMap.sum_apply, ContinuousMap.star_apply,
      smul_eq_mul]
    rfl
  rw [he, map_smul, map_sum]
  simp only [map_smul, smul_eq_mul]
  rfl

theorem gLU_error (γ : Signs ι → Dual G) (t : ℝ) (ht : 0 < t)
    (f : C(G, ℂ)) (a : ι → ℂ) (ha : ∑ i, ‖a i‖^2 = 1) :
    ‖∑ i, a i * (gLU μ γ t ht i f -
      (gLlog t ‖a i‖ : ℂ) * gLproj (fun s => cf μ (γ s) f) i)‖ ≤ 2 * size μ f := by
  let q := ∑ i, a i • (gLQ γ t ht i - (gLlog t ‖a i‖ : ℂ) • gLZ γ i)
  have hq (x : G) : ‖q x‖ ≤ 2 := by
    simp only [q, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
      ContinuousMap.sub_apply, smul_eq_mul]
    exact gLlog_bound t ht a (fun i => gLz γ i x) ha (gLz_bound γ x)
  have hb := gLp_bound μ f q hq
  simp only [q, map_sum, map_smul, map_sub, gLZ_cf, smul_eq_mul] at hb
  exact hb

/- On the subspace all selected Fourier coefficients vanish. On a majority lift the sign pairing has a logarithmic main term. -/
theorem gLU_sq (γ : Signs ι → Dual G) (t : ℝ) (ht : 0 < t) (f : C(G, ℂ))
    (hz : ∀ s, cf μ (γ s) f = 0) :
    ∑ i, ‖gLU μ γ t ht i f‖^2 ≤ (2 * size μ f)^2 := by
  apply gLsq
  intro a ha
  simpa only [gLproj, hz, mul_zero, Finset.sum_const_zero, sub_zero] using
    gLU_error μ γ t ht f a ha

theorem gLU_single (γ : Signs ι → Dual G) (t : ℝ) (ht : 0 < t) (ht' : 1 ≤ t)
    (f : C(G, ℂ)) (i : ι) : ‖gLU μ γ t ht i f‖ ≤ 2 * size μ f := by
  let a : ι → ℂ := fun j => if j = i then 1 else 0
  have ha : ∑ j, ‖a j‖^2 = 1 := by simp [a, apply_ite]
  have h := gLU_error μ γ t ht f a ha
  simpa [a, ite_mul, gLlog_one t ht'] using h

omit [TopologicalSpace G] [AddCommGroup G] [CompactSpace G] [BorelSpace G] [μ.IsAddHaarMeasure] in
theorem gLproj_sign (r : Signs ι) (i : ι) :
    (sgn (r i) : ℂ) *
      gLproj (fun s => (mass μ : ℂ) * (gLmaj (gLflip r s) : ℂ)) i =
    Complex.ofReal ((Fintype.card (Signs ι) : ℝ)⁻¹ * mass μ * gLb i) := by
  have h := congrArg Complex.ofReal (gLflip_dot r i)
  simp only [Complex.ofReal_mul, Complex.ofReal_sum] at h
  have h0 : (sgn (r i) : ℂ)^2 = 1 := by cases r i <;> norm_num [sgn]
  simp only [gLproj, mul_left_comm (sgn _ : ℂ) (mass μ : ℂ), ← Finset.mul_sum, h,
    Complex.ofReal_mul]
  linear_combination
    (Complex.ofReal ((Fintype.card (Signs ι) : ℝ)⁻¹) * (mass μ : ℂ) * (gLb i : ℂ)) * h0

theorem gLU_sign (γ : Signs ι → Dual G) (t : ℝ) (ht : 0 < t)
    (ht' : t^2 = (Fintype.card ι : ℝ)) (f : C(G, ℂ)) (r : Signs ι)
    (hf : ∀ s, cf μ (γ s) f = (mass μ : ℂ) * (gLmaj (gLflip r s) : ℂ)) :
    ‖(∑ i, (sgn (r i) : ℂ) * gLU μ γ t ht i f) -
      Complex.ofReal (Real.log t * (Fintype.card (Signs ι) : ℝ)⁻¹ * mass μ * ∑ i : ι, gLb i)‖ ≤
      t * (2 * size μ f) := by
  let a := fun i => (sgn (r i) : ℂ) / (t : ℂ)
  have han (i : ι) : ‖a i‖ = t⁻¹ := by
    simp only [a, norm_div, gLsgn, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, one_div]
  have ha : ∑ i, ‖a i‖^2 = 1 := by
    simp only [han, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ht', inv_pow,
      mul_inv_cancel₀ (by positivity : t^2 ≠ 0)]
  have h := mul_le_mul_of_nonneg_left (gLU_error μ γ t ht f a ha) ht.le
  have hn : t = ‖(t : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  conv_lhs at h =>
    lhs
    rw [hn]
  rw [← norm_mul, Finset.mul_sum] at h
  refine le_trans (le_of_eq (congrArg norm ?_)) h
  simp only [Finset.mul_sum, Complex.ofReal_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hh := gLproj_sign μ r i
  rw [← mul_assoc (t : ℂ), show (t : ℂ) * a i = (sgn (r i) : ℂ) from
    mul_div_cancel₀ _ (by exact_mod_cast ht.ne'), han, gLlog_inv, mul_sub,
    mul_left_comm (sgn _ : ℂ) (Real.log t : ℂ)]
  simp only [hf, hh, Complex.ofReal_mul]
  ring

/- Subtract the first-order lifts so that the witness belongs to the subspace. -/
def gLa (P : Signs ι → C(G, ℂ)) (Q : ι → C(G, ℂ)) (i : ι) : C(G, ℂ) :=
  (∑ r, (sgn (r i) : ℂ) • P r) - (gLb i : ℂ) • Q i

def gLseries (γ : Signs ι → Dual G) (a : Signs ι → ℝ) : C(G, ℂ) :=
  ∑ s, (a s : ℂ) • ch (γ s)

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem gLseries_flip (γ : Signs ι → Dual G) (i : ι) :
    ∑ r : Signs ι, (sgn (r i) : ℂ) • gLseries γ (fun s => gLmaj (gLflip r s)) =
      (gLb i : ℂ) • gLseries γ (fun s => sgn (s i)) := by
  unfold gLseries
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_smul]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum]
  have h := gLflip_dot s i
  simp_rw [gLflip_comm s] at h
  rw [h, mul_comm]

theorem gLa_mem (E : Submodule ℂ (L μ)) (γ : Signs ι → Dual G)
    (P : Signs ι → C(G, ℂ)) (Q : ι → C(G, ℂ))
    (hP : ∀ r, inc μ (P r - gLseries γ (fun s => gLmaj (gLflip r s))) ∈ E)
    (hQ : ∀ i, inc μ (Q i - gLseries γ (fun s => sgn (s i))) ∈ E)
    (i : ι) : inc μ (gLa P Q i) ∈ E := by
  have he : gLa P Q i =
      (∑ r : Signs ι, (sgn (r i) : ℂ) •
        (P r - gLseries γ (fun s => gLmaj (gLflip r s)))) -
      (gLb i : ℂ) • (Q i - gLseries γ (fun s => sgn (s i))) := by
    simp only [smul_sub, Finset.sum_sub_distrib, gLseries_flip, gLa]
    abel
  rw [he, map_sub, map_sum, map_smul]
  refine E.sub_mem (E.sum_mem fun r _ => ?_) (E.smul_mem _ (hQ i))
  rw [map_smul]
  exact E.smul_mem _ (hP r)

theorem gLsize_sub (f g : C(G, ℂ)) :
    size μ (f-g) ≤ size μ f + size μ g := by
  unfold size
  rw [← integral_add (gLint μ f).norm (gLint μ g).norm]
  exact integral_mono (gLint μ (f-g)).norm ((gLint μ f).norm.add (gLint μ g).norm)
    (fun x => norm_sub_le (f x) (g x))

theorem gLsize_sum (a : ι → ℝ) (F : ι → C(G, ℂ)) (C : ℝ)
    (hf : ∀ i, size μ (F i) ≤ C) :
    size μ (∑ i, (a i : ℂ) • F i) ≤ (∑ i, |a i|) * C := by
  calc
    _ ≤ ∫ x, ∑ i, |a i| * ‖F i x‖ ∂μ := by
      refine integral_mono (gLint μ _).norm
        (integrable_finsetSum _ fun i _ => (gLint μ (F i)).norm.const_mul |a i|) ?_
      intro x
      simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, le_refl]
    _ ≤ _ := by
      rw [integral_finsetSum _ (fun i _ => (gLint μ (F i)).norm.const_mul |a i|),
        Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hf i) (abs_nonneg _)

/- The trace inequality gives a uniform upper bound after normalization. -/
theorem gLa_size (t : ℝ) (hts : Real.sqrt (Fintype.card ι) = t)
    (P : Signs ι → C(G, ℂ)) (Q : ι → C(G, ℂ))
    (hP : ∀ r, size μ (P r) ≤ 2 * mass μ)
    (hQ : ∀ i, size μ (Q i) ≤ 2 * mass μ) (s : Signs ι) :
    size μ (∑ i, (sgn (s i) : ℂ) • gLa P Q i) ≤
      4 * (mass μ * Fintype.card (Signs ι) * t) := by
  have hm : 0 ≤ 2 * mass μ := mul_nonneg (by norm_num) measureReal_nonneg
  have he : ∑ i, (sgn (s i) : ℂ) • gLa P Q i =
      (∑ r : Signs ι, ((∑ i, sgn (r i) * sgn (s i) : ℝ) : ℂ) • P r) -
      ∑ i, Complex.ofReal (sgn (s i) * gLb i) • Q i := by
    simp only [gLa, smul_sub, Finset.smul_sum, smul_smul, Finset.sum_sub_distrib,
      Complex.ofReal_mul, Complex.ofReal_sum, Finset.sum_smul]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
  rw [he]
  refine (gLsize_sub μ _ _).trans ?_
  have h₁ := gLsum_upper (fun i => sgn (s i)) (fun _ => gLsgn _)
  have h₂ := gLb_upper (ι := ι)
  rw [hts] at h₁ h₂
  calc
    _ ≤ (Fintype.card (Signs ι) : ℝ) * t * (2 * mass μ) +
        (Fintype.card (Signs ι) : ℝ) * t * (2 * mass μ) := by
      apply add_le_add
      · exact (gLsize_sum μ _ _ _ hP).trans (mul_le_mul_of_nonneg_right h₁ hm)
      · refine (gLsize_sum μ _ _ _ hQ).trans (mul_le_mul_of_nonneg_right ?_ hm)
        simpa only [abs_mul, gLsgn, one_mul] using h₂
    _ = _ := by ring

theorem gLa_av (t : ℝ) (hts : Real.sqrt (Fintype.card ι) = t)
    (P : Signs ι → C(G, ℂ)) (Q : ι → C(G, ℂ))
    (hP : ∀ r, size μ (P r) ≤ 2 * mass μ)
    (hQ : ∀ i, size μ (Q i) ≤ 2 * mass μ) :
    av (fun s : Signs ι => size μ (∑ i, (sgn (s i) : ℂ) • gLa P Q i)) ≤
      4 * (mass μ * Fintype.card (Signs ι) * t) := by
  unfold av
  rw [inv_mul_le_iff₀ gLcard]
  refine (Finset.sum_le_sum (s := Finset.univ)
    (fun s _ => gLa_size μ t hts P Q hP hQ s)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem gLU_trace_upper (E : Submodule ℂ (L μ)) (D : ℝ) (hD : 0 < D)
    (hT : TraceOK μ E D) (γ : Signs ι → Dual G)
    (t : ℝ) (ht : 0 < t) (hts : Real.sqrt (Fintype.card ι) = t)
    (hz : ∀ s f, inc μ f ∈ E → cf μ (γ s) f = 0)
    (P : Signs ι → C(G, ℂ)) (Q : ι → C(G, ℂ))
    (hP : ∀ r, size μ (P r) ≤ 2 * mass μ)
    (hQ : ∀ i, size μ (Q i) ≤ 2 * mass μ)
    (ha : ∀ i, inc μ (gLa P Q i) ∈ E) :
    ‖∑ i, gLU μ γ t ht i (gLa P Q i)‖ ≤
      8 * D * (mass μ * Fintype.card (Signs ι) * t) := by
  refine (hT ι (gLU μ γ t ht) 2 (by norm_num)
    (fun f hf => gLU_sq μ γ t ht f (fun s => hz s f hf)) _ ha).trans ?_
  exact (mul_le_mul_of_nonneg_left (gLa_av μ t hts P Q hP hQ)
    (show 0 ≤ D * 2 by positivity)).trans_eq (by ring)

/- Estimate the trace directly on majority lifts and control the correction terms. -/
theorem gLU_trace_P (γ : Signs ι → Dual G) (t : ℝ) (ht : 0 < t)
    (hts : Real.sqrt (Fintype.card ι) = t)
    (P : Signs ι → C(G, ℂ)) (hP : ∀ r, size μ (P r) ≤ 2 * mass μ)
    (hcf : ∀ r s, cf μ (γ s) (P r) = (mass μ : ℂ) * (gLmaj (gLflip r s) : ℂ)) :
    ‖(∑ r : Signs ι, ∑ i, (sgn (r i) : ℂ) * gLU μ γ t ht i (P r)) -
      Complex.ofReal (Real.log t * mass μ * ∑ i : ι, gLb i)‖ ≤
        4 * (mass μ * Fintype.card (Signs ι) * t) := by
  have hs : t^2 = (Fintype.card ι : ℝ) := by rw [← hts, Real.sq_sqrt (by positivity)]
  have he : Complex.ofReal (Real.log t * mass μ * ∑ i : ι, gLb i) =
      ∑ _ : Signs ι, Complex.ofReal
        (Real.log t * (Fintype.card (Signs ι) : ℝ)⁻¹ * mass μ * ∑ i : ι, gLb i) := by
    rw [← Complex.ofReal_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hN := gLcard (ι := ι)
    congr 1
    field_simp
  rw [he, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Signs ι, t * (2 * (2 * mass μ)) := by
      refine Finset.sum_le_sum fun r _ => ?_
      exact (gLU_sign μ γ t ht hs (P r) r (hcf r)).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hP r) (by norm_num)) ht.le)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem gLU_trace_Q (γ : Signs ι → Dual G) (t : ℝ) (ht : 0 < t)
    (ht' : 1 ≤ t) (hts : Real.sqrt (Fintype.card ι) = t)
    (Q : ι → C(G, ℂ)) (hQ : ∀ i, size μ (Q i) ≤ 2 * mass μ) :
    ‖∑ i, (gLb i : ℂ) * gLU μ γ t ht i (Q i)‖ ≤
      4 * (mass μ * Fintype.card (Signs ι) * t) := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i : ι, |gLb i| * (2 * (2 * mass μ)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        ((gLU_single μ γ t ht ht' (Q i) i).trans
          (mul_le_mul_of_nonneg_left (hQ i) (by norm_num))) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      have hb := gLb_upper (ι := ι)
      rw [hts] at hb
      have hm : 0 ≤ mass μ := measureReal_nonneg
      exact (mul_le_mul_of_nonneg_right hb (show 0 ≤ 2 * (2 * mass μ) by positivity)).trans_eq
        (by ring)

theorem gLU_trace_lower (γ : Signs ι → Dual G) (t : ℝ) (ht : 0 < t)
    (ht' : 1 ≤ t) (hts : Real.sqrt (Fintype.card ι) = t)
    (P : Signs ι → C(G, ℂ)) (Q : ι → C(G, ℂ))
    (hP : ∀ r, size μ (P r) ≤ 2 * mass μ)
    (hQ : ∀ i, size μ (Q i) ≤ 2 * mass μ)
    (hcf : ∀ r s, cf μ (γ s) (P r) = (mass μ : ℂ) * (gLmaj (gLflip r s) : ℂ)) :
    Real.log t * mass μ * (∑ i : ι, gLb i) ≤
      8 * (mass μ * Fintype.card (Signs ι) * t) + ‖∑ i, gLU μ γ t ht i (gLa P Q i)‖ := by
  let a := (∑ r : Signs ι, ∑ i, (sgn (r i) : ℂ) * gLU μ γ t ht i (P r))
  let b := (∑ i, (gLb i : ℂ) * gLU μ γ t ht i (Q i))
  let c := Complex.ofReal (Real.log t * mass μ * ∑ i : ι, gLb i)
  have he : (∑ i, gLU μ γ t ht i (gLa P Q i)) = a - b := by
    simp only [gLa, map_sum, map_smul, map_sub, smul_eq_mul, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
  have hc : Real.log t * mass μ * (∑ i : ι, gLb i) ≤ ‖c‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact le_abs_self _
  rw [he]
  refine hc.trans ((norm_le_norm_sub_add c (a - b)).trans (add_le_add_left ?_ _))
  rw [norm_sub_rev, show a - b - c = a - c - b by abel]
  exact (norm_sub_le _ _).trans ((add_le_add
    (gLU_trace_P μ γ t ht hts P hP hcf) (gLU_trace_Q μ γ t ht ht' hts Q hQ)).trans_eq
    (by ring))

/- Combining both estimates bounds log t independently of t. -/
theorem gL_growth (E : Submodule ℂ (L μ)) (D : ℝ) (hD : 0 < D)
    (ht : TraceOK μ E D) (n : ℕ) (hl : Lifts μ E n) (t : ℝ) (ht' : 1 ≤ t)
    (hts : Real.sqrt (Fintype.card (Fin n)) = t) :
    Real.log t ≤ 16 * D + 16 := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht'
  have hm : 0 < mass μ := measureReal_univ_pos
  have hN := gLcard (ι := Fin n)
  obtain ⟨γ, hz, hL⟩ := hl
  choose P hP hPE hPc using fun r : Signs (Fin n) =>
    hL (fun s => gLmaj (gLflip r s)) (fun s => (gLmaj_abs _).le)
  choose Q hQ hQE hQc using fun i : Fin n =>
    hL (fun s => sgn (s i)) (fun s => (gLsgn _).le)
  have heq : instDecidableEqFin n =
      (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  rw [heq] at hPE hQE
  let _ : DecidableEq (Fin n) := fun a b => Classical.propDecidable (a = b)
  have hu := gLU_trace_upper μ E D hD ht γ t ht0 hts hz P Q hP hQ
    (gLa_mem μ E γ P Q hPE hQE)
  have hb := (gLU_trace_lower μ γ t ht0 ht' hts P Q hP hQ hPc).trans
    (add_le_add_right hu _)
  have hg := gLb_lower (ι := Fin n)
  rw [hts, mul_left_comm, le_inv_mul_iff₀ hN] at hg
  have hp : 0 < mass μ * Fintype.card (Signs (Fin n)) * t := by positivity
  apply (mul_le_mul_iff_of_pos_right hp).mp
  calc
    _ = Real.log t * mass μ * ((Fintype.card (Signs (Fin n)) : ℝ) * t) := by ring
    _ ≤ Real.log t * mass μ * (2 * ∑ i : Fin n, gLb i) := by
      exact mul_le_mul_of_nonneg_left hg (mul_nonneg (Real.log_nonneg ht') hm.le)
    _ ≤ _ := by linarith only [hb]

theorem obstruction (E : Submodule ℂ (L μ)) (D : ℝ) (hD : 0 < D)
    (ht : TraceOK μ E D) (hl : ∀ n, Lifts μ E n) : False := by
  obtain ⟨k, hk⟩ := exists_nat_gt (Real.exp (16 * D + 16))
  have hk' : 1 ≤ (k : ℝ) := (Real.one_le_exp_iff.mpr (by positivity)).trans hk.le
  have hs : Real.sqrt (Fintype.card (Fin (k^2))) = (k : ℝ) := by
    rw [Fintype.card_fin, Nat.cast_pow, Real.sqrt_sq (by positivity)]
  have hg := gL_growth μ E D hD ht _ (hl (k^2)) k hk' hs
  have h := Real.log_lt_log (Real.exp_pos _) hk
  rw [Real.log_exp] at h
  exact (not_lt.mpr hg) h

end Bourg
end

/-! ## The compact semigroup and finite coset determination -/

noncomputable section
open MeasureTheory Filter Set
open scoped ComplexConjugate Classical Topology InnerProductSpace
namespace Bourg

open ContinuousLinearMapWOT
variable {Γ H : Type} [CommGroup Γ] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem bg_wot_compact (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : ℝ) : IsCompact {T : H →WOT[ℂ] H | ‖T.toCLM‖ ≤ M} := by
  rw [isCompact_iff_ultrafilter_le_nhds]
  intro u hu
  let l := (u : Filter (H →WOT[ℂ] H))
  have h : ∀ᶠ T in l, ‖T.toCLM‖ ≤ M := le_principal_iff.mp hu
  obtain ⟨T, hT⟩ := h.exists
  have hp := (norm_nonneg _).trans hT
  have he (x : H) : ∃ z : H, ‖z‖ ≤ M * ‖x‖ ∧ ∀ y : H,
      Tendsto (fun T : H →WOT[ℂ] H => ⟪y, T x⟫_ℂ) l (𝓝 ⟪y, z⟫_ℂ) := by
    let D := fun T : H →WOT[ℂ] H => StrongDual.toWeakDual (InnerProductSpace.toDual ℂ H (T x))
    have hm : (↑(Ultrafilter.map D u) : Filter (WeakDual ℂ H)) ≤
        𝓟 (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ H) (M * ‖x‖)) := by
      rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
      filter_upwards [h] with S hS
      change InnerProductSpace.toDual ℂ H (S x) ∈ Metric.closedBall _ _
      rw [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map]
      exact (S.toCLM.le_opNorm x).trans (mul_le_mul_of_nonneg_right hS (norm_nonneg _))
    obtain ⟨f,hf,hf'⟩ := (WeakDual.isCompact_closedBall _ _).ultrafilter_le_nhds _ hm
    rw [Ultrafilter.coe_map] at hf'
    refine ⟨(InnerProductSpace.toDual ℂ H).symm f.toStrongDual, ?_, ?_⟩
    · rw [LinearIsometryEquiv.norm_map]
      simpa only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] using hf
    intro y
    have hs : Tendsto (fun T : H →WOT[ℂ] H => ⟪T x, y⟫_ℂ) l
        (𝓝 ⟪(InnerProductSpace.toDual ℂ H).symm f.toStrongDual, y⟫_ℂ) := by
      rw [InnerProductSpace.toDual_symm_apply]
      exact ((WeakDual.eval_continuous y).tendsto f).comp (show Tendsto D l (𝓝 f) from hf')
    simpa only [Function.comp_def, inner_conj_symm] using (Complex.continuous_conj.tendsto _).comp hs
  choose A hA ha using he
  let B : H →ₗ[ℂ] H := {
    toFun := A
    map_add' := by
      intro x z
      apply ext_inner_left ℂ
      intro y
      rw [inner_add_right]
      apply tendsto_nhds_unique (ha (x + z) y)
      simpa only [map_add, inner_add_right] using (ha x y).add (ha z y)
    map_smul' := by
      intro c x
      apply ext_inner_left ℂ
      intro y
      rw [RingHom.id_apply, inner_smul_right]
      apply tendsto_nhds_unique (ha (c • x) y)
      simpa only [map_smul, inner_smul_right] using (ha x y).const_mul c }
  let C := B.mkContinuous M hA
  refine ⟨ofCLM C, C.opNorm_le_bound hp hA, ?_⟩
  simpa only [Filter.Tendsto, Filter.map_id] using (tendsto_iff_forall_inner_apply_tendsto.mpr ha :
    Tendsto id l (𝓝 (ofCLM C)))


def wu (U : Γ →* (H →L[ℂ] H)) : Γ →* (H →WOT[ℂ] H) where
  toFun γ := ofCLM (U γ)
  map_one' := by rw [map_one,ofCLM_one]
  map_mul' a b := by rw [map_mul,ofCLM_mul]

def orbit (U : Γ →* (H →L[ℂ] H)) := closure (Set.range (wu U))

variable (U : Γ →* (H →L[ℂ] H))
theorem orb_in (γ : Γ) : wu U γ ∈ orbit U := subset_closure (mem_range_self γ)
theorem orb_one : 1 ∈ orbit U := (map_one (wu U)) ▸ orb_in U 1

theorem orb_ind {P : (H →WOT[ℂ] H) → Prop} (hc : IsClosed {a | P a})
    (h : ∀ γ, P (wu U γ)) {x} (hx : x ∈ orbit U) : P x :=
  closure_minimal (by rintro _ ⟨γ,rfl⟩; exact h γ) hc hx

theorem orb_mul {x y} (hx : x ∈ orbit U) (hy : y ∈ orbit U) : x * y ∈ orbit U := by
  refine orb_ind U (P := fun a => a * y ∈ orbit U)
    (isClosed_closure.preimage (continuous_mul_const y)) (fun γ => ?_) hx
  refine orb_ind U (P := fun a => wu U γ * a ∈ orbit U)
    (isClosed_closure.preimage (continuous_const_mul _)) (fun δ => ?_) hy
  rw [← map_mul]
  exact orb_in _ _

theorem orb_comm {x y} (hx : x ∈ orbit U) (hy : y ∈ orbit U) : x * y = y * x := by
  refine orb_ind U (P := fun a => a * y = y * a)
    (isClosed_eq (continuous_mul_const y) (continuous_const_mul y)) (fun γ => ?_) hx
  refine orb_ind U (P := fun a => wu U γ * a = a * wu U γ)
    (isClosed_eq (continuous_const_mul _) (continuous_mul_const _)) (fun δ => ?_) hy
  rw [← map_mul,← map_mul,mul_comm γ]

theorem orb_pow {x} (hx : x ∈ orbit U) (n : ℕ) : x^n ∈ orbit U := by
  induction n with
  | zero => rw [pow_zero]; exact orb_one U
  | succ n ih => rw [pow_succ]; exact orb_mul U ih hx

theorem orb_star (hs : ∀ γ, U γ⁻¹ = star (U γ)) {x} (hx : x ∈ orbit U) :
    star x ∈ orbit U := by
  refine orb_ind U (P := fun a => star a ∈ orbit U)
    (isClosed_closure.preimage continuous_star) (fun γ => ?_) hx
  have h : wu U γ⁻¹ = star (wu U γ) := by
    change ofCLM (U γ⁻¹) = _
    rw [hs]
    rfl
  rw [← h]
  exact orb_in U _

theorem orb_bound (hb : ∀ γ, ‖U γ‖ ≤ 1) {x} (hx : x ∈ orbit U) :
    ‖x.toCLM‖ ≤ 1 :=
  orb_ind U (P := fun a => ‖a.toCLM‖ ≤ 1) (bg_wot_compact H 1).isClosed hb hx

theorem orb_compact (hb : ∀ γ, ‖U γ‖ ≤ 1) : IsCompact (orbit U) :=
  (bg_wot_compact H 1).of_isClosed_subset isClosed_closure (fun _ h => orb_bound U hb h)


theorem bg_apply_le (x : H →WOT[ℂ] H) (hx : ‖x.toCLM‖ ≤ 1) (v : H) :
    ‖x v‖ ≤ ‖v‖ := (x.toCLM.le_opNorm v).trans
    ((mul_le_mul_of_nonneg_right hx (norm_nonneg _)).trans_eq (one_mul _))

theorem bg_star_decr (x : H →WOT[ℂ] H) (hx : ‖x.toCLM‖ ≤ 1) (v : H) :
    ‖v - (star x * x) v‖^2 ≤ ‖v‖^2 - ‖(star x * x) v‖^2 := by
  have hs : ‖(star x).toCLM‖ ≤ 1 := by
    change ‖star x.toCLM‖ ≤ 1
    rwa [ContinuousLinearMap.star_eq_adjoint,LinearIsometryEquiv.norm_map]
  have hi : ⟪v, (star x * x) v⟫_ℂ = ⟪x v, x v⟫_ℂ := by
    rw [mul_apply,star_apply,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
    rfl
  rw [norm_sub_sq (𝕜 := ℂ),hi,inner_self_eq_norm_sq]
  have he : ‖(star x * x) v‖^2 ≤ ‖x v‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (bg_apply_le (star x) hs (x v)) _
  linarith

theorem bg_decay (x : H →WOT[ℂ] H) (hx : ‖x.toCLM‖ ≤ 1) (v : H) :
    Tendsto (fun n : ℕ => ((star x * x)^n) v - ((star x * x)^(n+1)) v)
      atTop (𝓝 0) := by
  let A := star x * x
  let a (n : ℕ) := ‖(A^n) v‖^2
  let b (n : ℕ) := (A^n) v - (A^(n+1)) v
  have h₁ (n : ℕ) : ‖b n‖^2 ≤ a n - a (n+1) := by
    unfold b a
    rw [pow_succ' A]
    exact bg_star_decr x hx ((A^n) v)
  have ha : Antitone a := antitone_nat_of_succ_le fun n =>
    sub_nonneg.mp ((sq_nonneg _).trans (h₁ n))
  have h := tendsto_atTop_ciInf ha ⟨0,by rintro _ ⟨n,rfl⟩; exact sq_nonneg _⟩
  have h₂ : Tendsto (fun n => a n - a (n+1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,sub_self] using h.sub (h.comp (tendsto_add_atTop_nat 1))
  have h₃ : Tendsto (fun n => ‖b n‖^2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂ (fun n => sq_nonneg _) h₁
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h₃.sqrt

theorem bg_const_tail {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P n ↔ P (n+1)) :
    (∀ᶠ n in atTop, P n) ∨ (∀ᶠ n in atTop, ¬ P n) := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 h
  have he (n : ℕ) (hn : k ≤ n) : P k ↔ P n := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact ih.trans (hk n hn)
  by_cases h' : P k
  · exact .inl (eventually_atTop.2 ⟨k,fun n hn => (he n hn).mp h'⟩)
  · exact .inr (eventually_atTop.2 ⟨k,fun n hn => mt (he n hn).mpr h'⟩)

theorem bg_last_zero {P : ℕ → Prop} (h0 : ¬ P 0) (h : ∀ᶠ n in atTop, P n) :
    ∃ k : ℕ, ¬ P k ∧ ∀ n > k, P n := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 h
  let s := (Finset.range (k+1)).filter (fun i => ¬ P i)
  have hn : s.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨by simp,h0⟩⟩
  refine ⟨s.max' hn, (Finset.mem_filter.mp (s.max'_mem hn)).2, ?_⟩
  intro n h'
  by_contra h''
  have he : n < k := lt_of_not_ge (mt (hk n) h'')
  exact h'.not_ge (s.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h''⟩))

theorem bg_fold (x : H →WOT[ℂ] H) (k n : ℕ) :
    let A := star x * x
    let y := x * A^k
    y * (star y * y)^n = x * A^(k + (k + 1 + k) * n) := by
  intro A y
  have he : star y * y = A^(k+1+k) := by
    have h : star A = A := by simp [A]
    rw [show y = x * A^k from rfl,star_mul,star_pow,h,
      ← mul_assoc, mul_assoc (A^k),show star x * x = A from rfl,
      ← pow_succ,← pow_add]
  rw [he,pow_add A k ( _ * n),pow_mul,← mul_assoc]

theorem gR_drop (x : H →WOT[ℂ] H) (hx : ‖x.toCLM‖ ≤ 1) (v : H) :
    ‖v - (star x * x) v‖^2 + ‖x v‖^2 ≤ ‖v‖^2 := by
  have hs : ‖(star x * x) v‖ ≤ ‖x v‖ := by
    rw [ContinuousLinearMapWOT.mul_apply, ContinuousLinearMapWOT.star_apply]
    calc
      _ ≤ ‖star x.toCLM‖ * ‖x v‖ := (star x.toCLM).le_opNorm _
      _ ≤ 1 * ‖x v‖ := mul_le_mul_of_nonneg_right ((norm_star _).trans_le hx) (norm_nonneg _)
      _ = _ := one_mul _
  have he : RCLike.re ⟪v,(star x * x) v⟫_ℂ = ‖x v‖^2 := by
    rw [ContinuousLinearMapWOT.mul_apply, ContinuousLinearMapWOT.star_apply,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMapWOT.toCLM_apply, inner_self_eq_norm_sq]
  rw [norm_sub_sq (𝕜 := ℂ), he]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hs 2]

theorem gR_repeat (x : H →WOT[ℂ] H) (hx : ‖x.toCLM‖ ≤ 1) (v w : H)
    (hf : ∀ n : ℕ, (⟪w, (x * (star x * x)^(n+1)) v⟫_ℂ).re = 0) (k : ℕ) :
    (k : ℝ) * (⟪w,x v⟫_ℂ).re^2 ≤ ‖w‖^2 * ‖v‖^2 := by
  induction k generalizing v with
  | zero => simp only [Nat.cast_zero, zero_mul]; positivity
  | succ k ih =>
    let A := star x * x
    have hf' : ∀ n : ℕ, (⟪w, (x * A^(n+1)) (v - A v)⟫_ℂ).re = 0 := by
      intro n
      have ht : (x * A^(n+1)) (A v) = (x * A^(n+1+1)) v := by
        rw [← ContinuousLinearMapWOT.mul_apply, mul_assoc, ← pow_succ]
      rw [map_sub, ht, inner_sub_right, Complex.sub_re, hf n, hf (n+1), sub_zero]
    have he : (⟪w,x (v - A v)⟫_ℂ).re = (⟪w,x v⟫_ℂ).re := by
      have hz : (⟪w,x (A v)⟫_ℂ).re = 0 := by
        simpa only [A, Nat.zero_add, pow_one, ContinuousLinearMapWOT.mul_apply] using hf 0
      rw [map_sub, inner_sub_right, Complex.sub_re, hz, sub_zero]
    have hu := ih (v - A v) hf'
    rw [he] at hu
    have hcs := pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm
      ⟪w,x v⟫_ℂ).trans (norm_inner_le_norm _ _)) 2
    rw [sq_abs, mul_pow] at hcs
    rw [Nat.cast_succ, add_mul, one_mul]
    exact (add_le_add hu hcs).trans (by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (gR_drop x hx v) (sq_nonneg _))

theorem gR_one_step (x : H →WOT[ℂ] H) (hx : ‖x.toCLM‖ ≤ 1) (v w : H)
    (hf : ∀ n : ℕ, (⟪w, (x * (star x * x)^(n+1)) v⟫_ℂ).re = 0) :
    (⟪w,x v⟫_ℂ).re = 0 := by
  by_contra hn
  obtain ⟨k,hk⟩ := exists_nat_gt (‖w‖^2 * ‖v‖^2 / (⟪w,x v⟫_ℂ).re^2)
  exact ((div_lt_iff₀ (sq_pos_of_ne_zero hn)).mp hk).not_ge (gR_repeat x hx v w hf k)

theorem gR_reverse (x : H →WOT[ℂ] H) (hx : ‖x.toCLM‖ ≤ 1) (v w : H)
    (hf : ∀ᶠ n : ℕ in atTop, (⟪w, (x * (star x * x)^n) v⟫_ℂ).re = 0) :
    (⟪w,x v⟫_ℂ).re = 0 := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp hf
  induction m with
  | zero => simpa only [pow_zero, mul_one] using hm 0 le_rfl
  | succ m ih =>
    apply ih
    intro n hn
    rw [ContinuousLinearMapWOT.mul_apply]
    apply gR_one_step x hx
    intro k
    rw [← ContinuousLinearMapWOT.mul_apply, mul_assoc, ← pow_add]
    exact hm _ (by omega)



def coef (v w : H) (x : H →WOT[ℂ] H) := (⟪w, x v⟫_ℂ).re

theorem coef_cont (v w : H) : Continuous (coef v w) :=
  Complex.continuous_re.comp (continuous_inner_apply continuous_id v w)

theorem coef_dichotomy (v w : H) (c : ℝ) (hc : 0 < c)
    (hg : ∀ γ, coef v w (wu U γ) = 0 ∨ c ≤ coef v w (wu U γ)) :
    (∀ x ∈ orbit U, ∀ᶠ y in 𝓝[orbit U] x,
      (coef v w y ≠ 0 ↔ coef v w x ≠ 0)) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ orbit U, ∀ y ∈ orbit U,
      ‖x v - y v‖ < ε → (coef v w x ≠ 0 ↔ coef v w y ≠ 0) := by
  have h (x) (hx : x ∈ orbit U) : coef v w x = 0 ∨ c ≤ coef v w x :=
    orb_ind U (P := fun a => coef v w a = 0 ∨ c ≤ coef v w a)
      ((isClosed_eq (coef_cont v w) continuous_const).union
        (isClosed_le continuous_const (coef_cont v w))) hg hx
  have he (x) (hx : x ∈ orbit U) (y) (hy : y ∈ orbit U)
      (hd : |coef v w x - coef v w y| < c) : coef v w x ≠ 0 ↔ coef v w y ≠ 0 := by
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hd
    apply not_congr
    constructor
    · intro he'; exact (h y hy).resolve_right (by linarith)
    · intro he'; exact (h x hx).resolve_right (by linarith)
  constructor
  · intro x hx
    have ht := ((coef_cont v w).continuousWithinAt (x := x) (s := orbit U)).tendsto
    filter_upwards [self_mem_nhdsWithin, (Metric.tendsto_nhds.mp ht c hc)] with y hy h'
    exact he y hy x hx (by rwa [Real.dist_eq] at h')
  · refine ⟨c / (‖w‖+1),by positivity,?_⟩
    intro x hx y hy hxy
    apply he x hx y hy
    unfold coef
    rw [← Complex.sub_re, ← inner_sub_right]
    refine (Complex.abs_re_le_norm _).trans_lt ((norm_inner_le_norm _ _).trans_lt ?_)
    rw [mul_comm]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (norm_nonneg _)) ((lt_div_iff₀ (by positivity : 0 < ‖w‖+1)).mp hxy)


theorem coef_tail (hs : ∀ γ, U γ⁻¹ = star (U γ)) (hb : ∀ γ, ‖U γ‖ ≤ 1)
    (v w : H) (d : (H →WOT[ℂ] H) → Prop)
    (he : ∀ x, d x ↔ coef v w x ≠ 0)
    (ε : ℝ) (hε : 0 < ε)
    (hgap : ∀ x ∈ orbit U, ∀ y ∈ orbit U, ‖x v - y v‖ < ε → (d x ↔ d y))
    (hno : ∀ x ∈ orbit U, ¬ d x → (∀ n : ℕ, 0 < n → d (x * (star x * x)^n)) → False)
    (x) (hx : x ∈ orbit U) :
    ∀ᶠ n : ℕ in atTop, d (x * (star x * x)^n) ↔ d x := by
  let A := star x * x
  have ha := orb_mul U (orb_star U hs hx) hx
  have hxp (n : ℕ) := orb_mul U hx (orb_pow U ha n)
  have hz := orb_bound U hb hx
  let P (n : ℕ) := d (x * A^n)
  have ht : ∀ᶠ n in atTop, P n ↔ P (n+1) := by
    filter_upwards [(Metric.tendsto_nhds.mp (bg_decay x hz v) ε hε)] with n hn
    apply hgap _ (hxp n) _ (hxp (n+1))
    rw [mul_apply,mul_apply, ← map_sub]
    rw [dist_zero_right] at hn
    exact (bg_apply_le x hz _).trans_lt hn
  rcases bg_const_tail ht with h|h
  · have hx' : d x := by
      by_contra h'
      obtain ⟨k,hk,hk'⟩ := bg_last_zero (P := P) (by simpa [P]) h
      apply hno _ (hxp k) hk
      intro n hn
      rw [bg_fold x k n]
      exact hk' _ (Nat.lt_add_of_pos_right (Nat.mul_pos (by omega) hn))
    filter_upwards [h] with n hn using iff_of_true hn hx'
  · have hx' : ¬ d x := by
      rw [he,not_ne_iff]
      apply gR_reverse x hz v w
      filter_upwards [h] with n hn
      exact not_ne_iff.mp (mt (he _).mpr hn)
    filter_upwards [h] with n hn using iff_of_false hn hx'


theorem orb_limit (hb : ∀ γ, ‖U γ‖ ≤ 1) {α : Type} (l : Ultrafilter α)
    (f : α → (H →WOT[ℂ] H)) (hf : ∀ i, f i ∈ orbit U) :
    ∃ x ∈ orbit U, Tendsto f (l : Filter α) (𝓝 x) := by
  have h : (Ultrafilter.map f l : Filter _) ≤ 𝓟 (orbit U) := by
    rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
    exact Eventually.of_forall hf
  obtain ⟨x,hx,hf⟩ := (orb_compact U hb).ultrafilter_le_nhds _ h
  rw [Ultrafilter.coe_map] at hf
  exact ⟨x,hx,hf⟩

abbrev far := (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ)
def Supports (x p : H →WOT[ℂ] H) : Prop :=
  Tendsto (fun n : ℕ => (star x * x)^n) far (𝓝 p)

theorem get_support (hs : ∀ γ, U γ⁻¹ = star (U γ)) (hb : ∀ γ, ‖U γ‖ ≤ 1)
    (x) (hx : x ∈ orbit U) :
    ∃ p ∈ orbit U, Supports x p ∧ star p = p ∧ p * p = p ∧
      ∀ v, ‖x (p v)‖ = ‖p v‖ := by
  let A := star x * x
  obtain ⟨p,hp,h⟩ := orb_limit U hb (Ultrafilter.of (atTop : Filter ℕ))
    (fun n => A^n) (orb_pow U (orb_mul U (orb_star U hs hx) hx))
  have hA : star A = A := by simp [A]
  have hs' : star p = p := by
    apply tendsto_nhds_unique h.star
    simpa only [star_pow,hA] using h
  have hf : A * p = p := by
    have he : Tendsto (fun n : ℕ => A^n - A * A^n) far (𝓝 0) := by
      rw [tendsto_iff_forall_inner_apply_tendsto]
      intro v w
      have hv := (bg_decay x (orb_bound U hb hx) v).mono_left (Ultrafilter.of_le atTop)
      simpa only [A,pow_succ' (star x * x),ContinuousLinearMapWOT.sub_apply,mul_apply,ContinuousLinearMapWOT.zero_apply] using
        (tendsto_const_nhds (x := w)).inner (𝕜 := ℂ) hv
    exact (sub_eq_zero.mp (tendsto_nhds_unique (h.sub (h.const_mul A)) he)).symm
  have he (n : ℕ) : A^n * p = p := by
    induction n with
    | zero => rw [pow_zero,one_mul]
    | succ n ih => rw [pow_succ',mul_assoc,ih,hf]
  have hpp : p * p = p := by
    apply tendsto_nhds_unique (h.mul_const p)
    simp_rw [he]
    exact tendsto_const_nhds
  refine ⟨p,hp,h,hs',hpp,fun v => ?_⟩
  have he' : ⟪x (p v), x (p v)⟫_ℂ = ⟪p v, p v⟫_ℂ := by
    change ⟪x.toCLM (p v), x (p v)⟫_ℂ = _
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
    change ⟪p v, (A * p) v⟫_ℂ = _
    rw [hf]
  have hn := congrArg (RCLike.re (K := ℂ)) he'
  rw [inner_self_eq_norm_sq,inner_self_eq_norm_sq] at hn
  nlinarith [norm_nonneg (x (p v)),norm_nonneg (p v)]

theorem support_mul (hs : ∀ γ, U γ⁻¹ = star (U γ))
    {x p q} (hx : x ∈ orbit U) (hq : q ∈ orbit U) (h : Supports x p)
    (hstar : star q = q) (hidem : q * q = q) : Supports (x * q) (p * q) := by
  let A := star x * x
  have ha := orb_mul U (orb_star U hs hx) hx
  have he : star (x * q) * (x * q) = A * q := by
    rw [star_mul,hstar,← mul_assoc, mul_assoc q (star x) x,orb_comm U hq ha,mul_assoc,hidem]
  have hc : Commute A q := orb_comm U ha hq
  have hi : IsIdempotentElem q := hidem
  unfold Supports at h ⊢
  refine Tendsto.congr' ?_ (h.mul_const q)
  filter_upwards [(eventually_gt_atTop 0).filter_mono (Ultrafilter.of_le (atTop : Filter ℕ))] with n hn
  rw [he, hc.mul_pow,hi.pow_eq hn.ne']

theorem support_test (hs : ∀ γ, U γ⁻¹ = star (U γ))
    (d : (H →WOT[ℂ] H) → Prop) (hd : ∀ x ∈ orbit U, ∀ᶠ y in 𝓝[orbit U] x, d y ↔ d x)
    (ht : ∀ x ∈ orbit U, ∀ᶠ n : ℕ in atTop, d (x * (star x * x)^n) ↔ d x)
    {x p} (hx : x ∈ orbit U) (hp : p ∈ orbit U) (h : Supports x p) :
    d x ↔ d (x * p) := by
  unfold Supports at h
  have h' := tendsto_nhdsWithin_iff.mpr ⟨h.const_mul x,
    Eventually.of_forall fun n => orb_mul U hx (orb_pow U (orb_mul U (orb_star U hs hx) hx) n)⟩
  obtain ⟨_,ha,hb⟩ := ((h'.eventually (hd _ (orb_mul U hx hp))).and
    ((ht x hx).filter_mono (Ultrafilter.of_le atTop))).exists
  exact hb.symm.trans ha

def gIK (d : (H →WOT[ℂ] H) → Prop) (p : H →WOT[ℂ] H) : Subgroup Γ where
  carrier := {a | ∀ b : Γ, ∀ z ∈ orbit U,
          d (wu U (a*b) * p * z) ↔ d (wu U b * p * z)}
  one_mem' := by
    intro b z _
    rw [one_mul]
  mul_mem' := by
    intro a t ha ht b z hz
    rw [mul_assoc a]
    exact (ha (t*b) z hz).trans (ht b z hz)
  inv_mem' := by
    intro a ha b z hz
    have h := ha (a⁻¹*b) z hz
    rw [mul_inv_cancel_left] at h
    exact h.symm

omit [CompleteSpace H] in
theorem gIK_coset (d : (H →WOT[ℂ] H) → Prop) (p : H →WOT[ℂ] H) (a t : Γ) :
    a⁻¹ * t ∈ gIK U d p ↔ ∀ b : Γ, ∀ z ∈ orbit U,
      d (wu U (t*b) * p * z) ↔ d (wu U (a*b) * p * z) := by
  constructor
  · intro h b z hz
    have h' := h (a*b) z hz
    rw [mul_comm (a⁻¹), mul_assoc t, inv_mul_cancel_left] at h'
    exact h'
  · intro h b z hz
    have h' := h (a⁻¹*b) z hz
    rw [mul_inv_cancel_left, ← mul_assoc t, mul_comm t (a⁻¹)] at h'
    exact h'

theorem gI_contract (hb : ∀ γ, ‖U γ‖ ≤ 1) {z : H →WOT[ℂ] H} (hz : z ∈ orbit U) (r : H) :
    ‖z r‖ ≤ ‖r‖ := by
  simpa only [one_mul, toCLM_apply] using (z.toCLM.le_opNorm r).trans
    (mul_le_mul_of_nonneg_right (orb_bound U hb hz) (norm_nonneg _))

theorem gI_near (hb : ∀ γ, ‖U γ‖ ≤ 1)
    (v : H) (d : (H →WOT[ℂ] H) → Prop) (c : ℝ)
    (hgap : ∀ x ∈ orbit U, ∀ y ∈ orbit U, ‖x v - y v‖ < c → (d x ↔ d y))
    (p : H →WOT[ℂ] H) (hp : p ∈ orbit U) (a t : Γ)
    (h : ‖wu U t (p v) - wu U a (p v)‖ < c) :
    a⁻¹ * t ∈ gIK U d p := by
  rw [gIK_coset U d p a t]
  intro b z hz
  have he (s : Γ) : wu U (s*b) * p * z = (z * wu U b) * (wu U s * p) := by
    rw [mul_comm s, orb_comm U (orb_mul U (orb_in U _) hp) hz, map_mul]
    simp only [mul_assoc]
  apply hgap _ (orb_mul U (orb_mul U (orb_in U _) hp) hz)
    _ (orb_mul U (orb_mul U (orb_in U _) hp) hz)
  rw [he, he, mul_apply, mul_apply (z * _), ← map_sub]
  exact (gI_contract U hb (orb_mul U hz (orb_in U b)) _).trans_lt h

variable {α : Type}

theorem gI_strong (hb : ∀ γ, ‖U γ‖ ≤ 1) (l : Filter α) (f : α → Γ)
    (x : H →WOT[ℂ] H) (hf : Tendsto (fun i => wu U (f i)) l (𝓝 x))
    (r : H) (hr : ‖x r‖ = ‖r‖) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in l, ‖wu U (f i) r - x r‖ < ε := by
  have hi := tendsto_iff_forall_inner_apply_tendsto.mp hf r (x r)
  have ht : Tendsto (fun i => RCLike.re ⟪x r, wu U (f i) r⟫_ℂ) l
      (𝓝 (RCLike.re ⟪x r, x r⟫_ℂ)) :=
    (Complex.continuous_re.tendsto _).comp hi
  rw [inner_self_eq_norm_sq] at ht
  apply (ht.eventually_const_lt (show ‖x r‖^2 - ε^2 / 2 < ‖x r‖^2 by
    exact sub_lt_self _ (by positivity))).mono
  intro i hi'
  rw [norm_sub_rev]
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (gI_contract U hb (orb_in U (f i)) r) 2
  rw [← hr] at h2
  have hsq : ‖x r - wu U (f i) r‖^2 < ε^2 := by
    rw [norm_sub_sq (𝕜 := ℂ)]
    linarith only [hi', h2]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq

theorem gI_event (d : (H →WOT[ℂ] H) → Prop)
    (hd : ∀ x ∈ orbit U, ∀ᶠ y in 𝓝[orbit U] x, d y ↔ d x)
    (l : Filter α) (f : α → Γ)
    (x p z : H →WOT[ℂ] H) (hx : x ∈ orbit U) (hp : p ∈ orbit U) (hz : z ∈ orbit U)
    (hf : Tendsto (fun i => wu U (f i)) l (𝓝 x)) :
    ∀ᶠ i in l, d (wu U (f i) * p * z) ↔ d (x * p * z) := by
  have ht : Tendsto (fun i => wu U (f i) * p * z) l (𝓝[orbit U] (x * p * z)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(hf.mul_const p).mul_const z,
      Eventually.of_forall fun i => orb_mul U (orb_mul U (orb_in U _) hp) hz⟩
  exact ht.eventually (hd _ (orb_mul U (orb_mul U hx hp) hz))

/- On the vector p v the weak limit along f preserves the norm. A single coset of the
   stabilizer therefore captures the tail of f, and the coset hypothesis captures g too. -/
theorem identify_cosets (hb : ∀ γ, ‖U γ‖ ≤ 1)
    (v : H) (d : (H →WOT[ℂ] H) → Prop)
    (hd : ∀ x ∈ orbit U, ∀ᶠ y in 𝓝[orbit U] x, d y ↔ d x)
    (c : ℝ) (hc : 0 < c)
    (hgap : ∀ x ∈ orbit U, ∀ y ∈ orbit U, ‖x v - y v‖ < c → (d x ↔ d y))
    (l : Filter α) [l.NeBot] (f g : α → Γ)
    (hcos : ∀ (K : Subgroup Γ) (a : Γ), ∀ᶠ i in l, a⁻¹ * f i ∈ K ↔ a⁻¹ * g i ∈ K)
    (x y p : H →WOT[ℂ] H) (hx : x ∈ orbit U) (hy : y ∈ orbit U) (hp : p ∈ orbit U)
    (hf : Tendsto (fun i => wu U (f i)) l (𝓝 x))
    (hg : Tendsto (fun i => wu U (g i)) l (𝓝 y))
    (hn : ‖x (p v)‖ = ‖p v‖) :
    ∀ z ∈ orbit U, d (x * p * z) ↔ d (y * p * z) := by
  have hclose := gI_strong U hb l f x hf (p v) hn (c/2) (by positivity)
  obtain ⟨j, hj⟩ := hclose.exists
  have ha : ∀ᶠ i in l, (f j)⁻¹ * f i ∈ gIK U d p := by
    refine hclose.mono fun i hi => gI_near U hb v d c hgap p hp (f j) (f i) ?_
    refine (norm_sub_le_norm_sub_add_norm_sub _ (x (p v)) _).trans_lt ?_
    rw [norm_sub_rev (x (p v))]
    linarith only [hi, hj]
  intro z hz
  obtain ⟨i, hi, hc', hx', hy'⟩ := (ha.and ((hcos (gIK U d p) (f j)).and
    ((gI_event U d hd l f x p z hx hp hz hf).and (gI_event U d hd l g y p z hy hp hz hg)))).exists
  have hfix (t : Γ) (ht : (f j)⁻¹ * t ∈ gIK U d p) :
      d (wu U t * p * z) ↔ d (wu U (f j) * p * z) := by
    simpa only [mul_one] using (gIK_coset U d p (f j) t).mp ht 1 z hz
  exact hx'.symm.trans ((hfix _ hi).trans ((hfix _ (hc'.mp hi)).symm.trans hy'))


theorem bg_zigzag (hs : ∀ γ, U γ⁻¹ = star (U γ)) (hb : ∀ γ, ‖U γ‖ ≤ 1)
    (v : H) (d : (H →WOT[ℂ] H) → Prop)
    (hd : ∀ x ∈ orbit U, ∀ᶠ y in 𝓝[orbit U] x, d y ↔ d x)
    (c : ℝ) (hc : 0 < c)
    (hgap : ∀ x ∈ orbit U, ∀ y ∈ orbit U, ‖x v - y v‖ < c → (d x ↔ d y))
    (ht : ∀ x ∈ orbit U, ∀ᶠ n : ℕ in atTop, d (x * (star x * x)^n) ↔ d x)

    (l : Filter α) [l.NeBot] (f g : α → Γ)
    (hcos : ∀ (K : Subgroup Γ) (a : Γ), ∀ᶠ i in l, a⁻¹ * f i ∈ K ↔ a⁻¹ * g i ∈ K)
    (x y : H →WOT[ℂ] H) (hx : x ∈ orbit U) (hy : y ∈ orbit U)
    (hf : Tendsto (fun i => wu U (f i)) l (𝓝 x))
    (hg : Tendsto (fun i => wu U (g i)) l (𝓝 y)) : d x ↔ d y := by
  obtain ⟨p,hp,hxp,hsp,hpp,hpn⟩ := get_support U hs hb x hx
  obtain ⟨q,hq,hyq,hsq,hqq,hqn⟩ := get_support U hs hb y hy
  have ip := identify_cosets U hb v d hd c hc hgap l f g hcos x y p hx hy hp hf hg (hpn v)
  have iq := identify_cosets U hb v d hd c hc hgap l g f
    (fun K a => (hcos K a).mono fun _ h => h.symm) y x q hy hx hq hg hf (hqn v)
  have e₁ := support_test U hs d hd ht (orb_mul U hy hp) (orb_mul U hq hp)
    (support_mul U hs hy hp hyq hsp hpp)
  have e₂ := support_test U hs d hd ht (orb_mul U hx hq) (orb_mul U hp hq)
    (support_mul U hs hx hq hxp hsq hqq)
  rw [orb_comm U hq hp, ← mul_assoc (y*p), mul_assoc y p p, hpp] at e₁
  rw [orb_comm U hp hq, ← mul_assoc (x*q), mul_assoc x q q, hqq, mul_assoc x q p,
    orb_comm U hq hp, ← mul_assoc] at e₂
  calc
    d x ↔ d (x*p) := support_test U hs d hd ht hx hp hxp
    _ ↔ d (y*p) := by simpa only [mul_one] using ip 1 (orb_one U)
    _ ↔ d (y*p*q) := e₁
    _ ↔ d (x*p*q) := (ip q hq).symm
    _ ↔ d (x*q) := e₂.symm
    _ ↔ d (y*q) := by simpa only [mul_one] using (iq 1 (orb_one U)).symm
    _ ↔ d y := (support_test U hs d hd ht hy hq hyq).symm

theorem bg_finite (hs : ∀ γ, U γ⁻¹ = star (U γ)) (hb : ∀ γ, ‖U γ‖ ≤ 1)
    (v : H) (d : (H →WOT[ℂ] H) → Prop)
    (hd : ∀ x ∈ orbit U, ∀ᶠ y in 𝓝[orbit U] x, d y ↔ d x)
    (c : ℝ) (hc : 0 < c)
    (hgap : ∀ x ∈ orbit U, ∀ y ∈ orbit U, ‖x v - y v‖ < c → (d x ↔ d y))
    (ht : ∀ x ∈ orbit U, ∀ᶠ n : ℕ in atTop, d (x * (star x * x)^n) ↔ d x)
    : ∃ s : Finset (Subgroup Γ × Γ), ∀ γ δ : Γ,
      (∀ i ∈ s, i.2⁻¹ * γ ∈ i.1 ↔ i.2⁻¹ * δ ∈ i.1) → (d (wu U γ) ↔ d (wu U δ)) := by
  let J := Finset (Subgroup Γ × Γ)
  by_contra hn
  have h : ∀ s : J, ∃ γ δ : Γ, (∀ i ∈ s, i.2⁻¹ * γ ∈ i.1 ↔ i.2⁻¹ * δ ∈ i.1) ∧
      ¬ (d (wu U γ) ↔ d (wu U δ)) := by
    intro s
    obtain ⟨a,ha⟩ := not_forall.mp ((not_exists.mp hn) s)
    obtain ⟨b,hb⟩ := not_forall.mp ha
    exact ⟨a,b,Classical.not_imp.mp hb⟩
  choose f g hfg hne using h
  let l := Ultrafilter.of (atTop : Filter J)
  have hcos (K : Subgroup Γ) (a : Γ) :
      ∀ᶠ i in (l : Filter J), a⁻¹ * f i ∈ K ↔ a⁻¹ * g i ∈ K := by
    apply Eventually.filter_mono (Ultrafilter.of_le atTop)
    filter_upwards [eventually_ge_atTop ({(K,a)} : J)] with i hi
    exact hfg i (K,a) (hi (Finset.mem_singleton_self _))
  obtain ⟨x,hx,hf⟩ := orb_limit U hb l (fun i => wu U (f i)) (fun i => orb_in U _)
  obtain ⟨y,hy,hg⟩ := orb_limit U hb l (fun i => wu U (g i)) (fun i => orb_in U _)
  have he := bg_zigzag U hs hb v d hd c hc hgap ht _ f g hcos x y hx hy hf hg
  have hx' := (tendsto_nhdsWithin_iff.mpr
    ⟨hf,Eventually.of_forall fun i => orb_in U (f i)⟩).eventually (hd x hx)
  have hy' := (tendsto_nhdsWithin_iff.mpr
    ⟨hg,Eventually.of_forall fun i => orb_in U (g i)⟩).eventually (hd y hy)
  obtain ⟨i,hi,hj⟩ := (hx'.and hy').exists
  exact hne i (hi.trans (he.trans hj.symm))

end Bourg
end

/-! ## Conclusion -/

noncomputable section
open MeasureTheory Filter Set
open scoped ComplexConjugate Classical Topology InnerProductSpace
namespace Bourg

variable {G : Type} [TopologicalSpace G] [AddCommGroup G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsAddHaarMeasure]

theorem complemented (E : Submodule ℂ (L μ))
    (hi : ∀ (g : G), ∀ f ∈ E, Lp.compMeasurePreserving (fun x => g + x)
      (measurePreserving_add_left μ g) f ∈ E)
    (e : E ≃L[ℂ] L μ) : E.ClosedComplemented := by
  have hc : IsClosed (E : Set (L μ)) := by
    apply IsComplete.isClosed
    apply completeSpace_coe_iff_isComplete.mp
    apply e.isUniformEmbedding.isUniformInducing.completeSpace
    rw [e.surjective.range_eq]
    exact isComplete_univ
  obtain ⟨he,hv⟩ := harmonic μ E hc hi
  obtain ⟨D,hD,ht⟩ := trace_exists μ E e (gE_density μ E he)
  obtain ⟨ν,c,hν,hc',hin,hout⟩ := separate μ kh_upper
    (fun γ => by rw [cf_ch, if_pos rfl]) E D hD ht hv
  obtain ⟨v,w,hw⟩ := rep_coef ν
  let U := rep ν
  let d := fun x => coef v w x ≠ 0
  have heq (γ) : coef v w (wu U γ) = ∫ x, observe γ x ∂ν := hw γ
  have hf (γ) : γ ∈ freq μ E ↔ d (wu U γ) := by
    unfold d
    rw [heq]
    exact ⟨fun hγ => (hc'.trans_le (hin γ hγ)).ne',fun hγ =>
      by_contra fun h => hγ (hout γ h)⟩
  obtain ⟨hd,ε,hε,hgap⟩ := coef_dichotomy U v w c hc' (fun γ => by
    rw [heq]
    by_cases h : γ ∈ freq μ E
    · exact .inr (hin γ h)
    · exact .inl (hout γ h))
  have hno : ∀ x ∈ orbit U, ¬ d x → (∀ n : ℕ, 0 < n → d (x * (star x * x)^n)) → False := by
    intro x hx h0 h1
    apply obstruction μ E D hD ht
    intro n
    obtain ⟨γ,hγ,hd',hg⟩ :=
      extract_exceptional U (rep_star ν) d hd x hx h0 h1 (Signs (Fin n))
    exact produce_lift μ E (cf_ch μ) hv n γ (fun i hi' => hγ i ((hf _).mp hi')) hd'
      (fun A B h h' h'' => (hf _).mpr (hg A B h h' h''))
  have ht' := coef_tail U (rep_star ν) (rep_bound ν) v w d (fun _ => Iff.rfl) ε hε hgap hno
  obtain ⟨s,hs⟩ := bg_finite U (rep_star ν) (rep_bound ν) v d hd ε hε hgap ht'
  exact gE_closed μ E he (harmonic μ ⊤ isClosed_univ
    (fun _ _ _ => Submodule.mem_top)).1 (coset_proj μ)
      ⟨s, fun γ δ h => (hf γ).trans ((hs γ δ h).trans (hf δ).symm)⟩

end Bourg
end

theorem OMA.solution : type_of% @OMA.S_translation_invariant_l1_isomorphs_complemented_p_0100.main := by
  rintro G _ _ _ _ _ _ _ μ _ _ E hi ⟨e⟩
  exact Bourg.complemented μ E hi e
