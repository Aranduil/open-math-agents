import OMAReductions.R_AlgebraicGeometry_resolution_of_singularities_of_topologicalKrullDim_le_three_R2_H2_R1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.IntermediateField
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Order
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.LinearPMap
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Filter.CountableInter
import Mathlib.Order.Zorn
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.MvPowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.Unramified.Field
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.Topology.Order.IsLUB
/-! Apache-2.0; adapted from OpenAI openai/math (commit 0364b3e0); see AlgebraicGeometry.resolution_of_singularities.R1.
-- Credit: @laurilehtinen
-/


-- === MODULE OAI.Analysis.Nonarchimedean.Basic ===
section

section

namespace OAI.Analysis.Nonarchimedean

public class NormOneLeOne (R : Type*) [Norm R] [One R] : Prop where
  norm_one_le : ‖(1 : R)‖ ≤ 1

export NormOneLeOne (norm_one_le)

public instance (priority := low) NormOneLeOne.ofNormOneClass (R : Type*) [Norm R] [One R] [NormOneClass R] :
    NormOneLeOne R := ⟨norm_one.le⟩

theorem NormOneLeOne.toNormOneClass (R : Type*) [NormedRing R] [NormOneLeOne R] [Nontrivial R] :
    NormOneClass R := ⟨norm_one_le.antisymm (one_le_norm_one R)⟩

public class AllRadii (R : Type*) [Norm R] : Prop where
  exists_norm_eq (r : ℝ) (hr : 0 < r) : ∃ x : R, ‖x‖ = r

public abbrev Radius := {x : ℝ // 0 < x}

universe u

public structure BanachRing where
  carrier : Type u
  [normedCommRing : NormedCommRing carrier]
  [complete : CompleteSpace carrier]
  [ultrametric : IsUltrametricDist carrier]
  [normOneLeOne : NormOneLeOne carrier]

public instance (B : BanachRing.{u}) : NormedCommRing B.carrier := B.normedCommRing
public instance (B : BanachRing.{u}) : CompleteSpace B.carrier := B.complete
public instance (B : BanachRing.{u}) : IsUltrametricDist B.carrier := B.ultrametric
public instance (B : BanachRing.{u}) : NormOneLeOne B.carrier := B.normOneLeOne

public instance : CoeSort BanachRing (Type u) := ⟨BanachRing.carrier⟩

public abbrev BanachRing.of (R : Type*) [NormedCommRing R] [CompleteSpace R] [IsUltrametricDist R]
    [NormOneLeOne R] : BanachRing := ⟨R⟩

theorem BanachRing.coe_of (R : Type u) [NormedCommRing R] [CompleteSpace R] [IsUltrametricDist R]
    [NormOneLeOne R] : (BanachRing.of R : Type u) = R := rfl

theorem BanachRing.of_coe (P : BanachRing) : BanachRing.of P = P := rfl

end OAI.Analysis.Nonarchimedean
end


-- === MODULE OAI.Analysis.Nonarchimedean.NormedSpace.Orthogonality ===
section

section

namespace OAI.Analysis.Nonarchimedean.NormedSpace

open IsUltrametricDist Module
open scoped NNReal

public structure NearOrthogonal (R : Type*) [SeminormedRing R]
    {E : Type*} [SeminormedAddCommGroup E] [Module R E] {ι : Type*}
    (C : ℝ) (v : ι → E) : Prop where
  one_le : 1 ≤ C
  bound (s : Finset ι) (a : ι → R) (i : ι) (hi : i ∈ s) :
    ‖a i‖ * ‖v i‖ ≤ C * ‖∑ j ∈ s, a j • v j‖

namespace NearOrthogonal

section Basic

variable {R E F ι κ : Type*} [SeminormedRing R]
  [SeminormedAddCommGroup E] [Module R E]
  [SeminormedAddCommGroup F] [Module R F]
  {C D : ℝ} {v : ι → E}

lemma pos (hv : NearOrthogonal R C v) : 0 < C :=
  lt_of_lt_of_le zero_lt_one hv.one_le

lemma nonneg (hv : NearOrthogonal R C v) : 0 ≤ C := hv.pos.le

lemma mono (hv : NearOrthogonal R C v) (h : C ≤ D) : NearOrthogonal R D v :=
  ⟨hv.one_le.trans h, fun _ _ _ hi => (hv.bound _ _ _ hi).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))⟩

lemma comp (hv : NearOrthogonal R C v) (f : κ → ι) (hf : Function.Injective f) :
    NearOrthogonal R C (fun i => v (f i)) := by
  classical
  refine ⟨hv.one_le, fun s a i hi => ?_⟩
  have := hv.bound (s.image f) (Function.extend f a 0) (f i) (Finset.mem_image_of_mem f hi)
  rw [Finset.sum_image hf.injOn] at this
  simpa only [hf.extend_apply] using this

lemma reindex {b : Basis ι R E} (hb : NearOrthogonal R C b) (e : ι ≃ κ) :
    NearOrthogonal R C (b.reindex e) := by
  rw [show ⇑(b.reindex e) = _ from funext (b.reindex_apply e)]
  exact hb.comp _ e.symm.injective

lemma isEmpty [IsEmpty ι] (h : 1 ≤ C) : NearOrthogonal R C v :=
  ⟨h, fun _ _ i => isEmptyElim i⟩

lemma bound_finsupp (hv : NearOrthogonal R C v) (a : ι →₀ R) (i : ι) :
    ‖a i‖ * ‖v i‖ ≤ C * ‖Finsupp.linearCombination R v a‖ := by
  by_cases hi : a i = 0
  · rw [hi, norm_zero, zero_mul]
    exact mul_nonneg hv.nonneg (norm_nonneg _)
  rw [Finsupp.linearCombination_apply]
  exact hv.bound _ _ _ (Finsupp.mem_support_iff.mpr hi)

lemma of_finsupp (hC : 1 ≤ C) (h : ∀ (a : ι →₀ R) (i : ι),
    ‖a i‖ * ‖v i‖ ≤ C * ‖Finsupp.linearCombination R v a‖) : NearOrthogonal R C v := by
  refine ⟨hC, fun s a i hi => ?_⟩
  let b := Finsupp.indicator s (fun j _ => a j)
  have hs : b ∈ Finsupp.supported R R (s : Set ι) :=
    (Finsupp.mem_supported _ _).mpr (Finsupp.support_indicator_subset _ _)
  have hba (j : ι) (hj : j ∈ s) : b j = a j := Finsupp.indicator_of_mem hj _
  have hb : Finsupp.linearCombination R v b = ∑ j ∈ s, a j • v j := by
    rw [Finsupp.linearCombination_apply_of_mem_supported R hs]
    exact Finset.sum_congr rfl (fun j hj => by rw [hba j hj])
  simpa only [hb, hba i hi] using h b i

lemma bound_univ [Fintype ι] (hv : NearOrthogonal R C v) (a : ι → R) (i : ι) :
    ‖a i‖ * ‖v i‖ ≤ C * ‖∑ j, a j • v j‖ :=
  hv.bound _ _ _ (Finset.mem_univ _)

lemma of_univ [Fintype ι] (hC : 1 ≤ C) (h : ∀ (a : ι → R) (i : ι),
    ‖a i‖ * ‖v i‖ ≤ C * ‖∑ j, a j • v j‖) : NearOrthogonal R C v := by
  refine of_finsupp hC fun a i => ?_
  rw [Finsupp.linearCombination_apply_of_mem_supported R (s := Finset.univ)]
  · exact h _ _
  · simp

lemma bound_repr {b : Basis ι R E} (hb : NearOrthogonal R C b) (x : E) (i : ι) :
    ‖b.repr x i‖ * ‖b i‖ ≤ C * ‖x‖ := by
  simpa only [b.linearCombination_repr] using hb.bound_finsupp (b.repr x) i

lemma of_repr {b : Basis ι R E} (hC : 1 ≤ C) (h : ∀ (x : E) (i : ι),
    ‖b.repr x i‖ * ‖b i‖ ≤ C * ‖x‖) : NearOrthogonal R C b := by
  refine of_finsupp hC fun a i => ?_
  simpa only [b.repr_linearCombination] using h (Finsupp.linearCombination R b a) i

lemma map {G : Type*} [FunLike G E F] [LinearMapClass G R E F]
    (hv : NearOrthogonal R C v) (f : G) (hf : ∀ x, ‖f x‖ = ‖x‖) :
    NearOrthogonal R C (fun i => f (v i)) := by
  refine ⟨hv.one_le, fun s a i hi => ?_⟩
  simp only [← map_smul, ← map_sum, hf]
  exact hv.bound s a i hi

lemma of_map {G : Type*} [FunLike G E F] [LinearMapClass G R E F]
    (f : G) (hf : ∀ x, ‖f x‖ = ‖x‖)
    (h : NearOrthogonal R C (fun i => f (v i))) :
    NearOrthogonal R C v := by
  refine ⟨h.one_le, fun s a i hi => ?_⟩
  simpa only [← map_smul, ← map_sum, hf] using h.bound s a i hi

lemma subsingleton [NormSMulClass R E] [Subsingleton ι] :
    NearOrthogonal R 1 v := by
  refine ⟨le_rfl, fun s a i hi => ?_⟩
  have hs : s = {i} := Finset.ext fun j => by
    obtain rfl := Subsingleton.elim i j
    simp [hi]
  rw [hs, Finset.sum_singleton, norm_smul, one_mul]

end Basic

lemma linearIndependent {R E ι : Type*} [NormedRing R] [SeminormedAddCommGroup E]
    [Module R E] {C : ℝ} {v : ι → E}
    (hv : NearOrthogonal R C v) (h : ∀ i, 0 < ‖v i‖) : LinearIndependent R v := by
  rw [linearIndependent_iff]
  intro a ha
  ext i
  rw [Finsupp.zero_apply]
  by_contra hi
  have hi' : 0 < ‖a i‖ * ‖v i‖ := mul_pos (norm_pos_iff.mpr hi) (h i)
  apply hi'.not_ge
  simpa only [ha, norm_zero, mul_zero] using hv.bound_finsupp a i

section Estimates

variable {R E F ι : Type*} [SeminormedRing R]
  [SeminormedAddCommGroup E] [Module R E]
  [SeminormedAddCommGroup F] [Module R F]
  {C : ℝ} {v : ι → E}

lemma norm_sum_le [IsUltrametricDist F] [IsBoundedSMul R F]
    {w : ι → F} {d : ℝ} (hv : NearOrthogonal R C v)
    (hd : 0 ≤ d) (hw : ∀ i, ‖w i‖ ≤ d * ‖v i‖)
    (s : Finset ι) (a : ι → R) :
    ‖∑ i ∈ s, a i • w i‖ ≤ d * C * ‖∑ i ∈ s, a i • v i‖ := by
  refine norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg (mul_nonneg hd hv.nonneg) (norm_nonneg _)) fun i hi => ?_
  calc
    _ ≤ ‖a i‖ * ‖w i‖ := norm_smul_le _ _
    _ ≤ ‖a i‖ * (d * ‖v i‖) := mul_le_mul_of_nonneg_left (hw i) (norm_nonneg _)
    _ ≤ _ := by
      rw [mul_left_comm, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hv.bound _ _ _ hi) hd

lemma norm_linearCombination_le [IsUltrametricDist F] [IsBoundedSMul R F]
    {w : ι → F} {d : ℝ} (hv : NearOrthogonal R C v)
    (hd : 0 ≤ d) (hw : ∀ i, ‖w i‖ ≤ d * ‖v i‖)
    (a : ι →₀ R) :
    ‖Finsupp.linearCombination R w a‖ ≤ d * C * ‖Finsupp.linearCombination R v a‖ := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  exact hv.norm_sum_le hd hw _ _

lemma norm_map_le [IsUltrametricDist F] [IsBoundedSMul R F]
    {G : Type*} [FunLike G E F] [LinearMapClass G R E F]
    {b : Basis ι R E} {d : ℝ} (hb : NearOrthogonal R C b)
    (f : G) (hd : 0 ≤ d) (hf : ∀ i, ‖f (b i)‖ ≤ d * ‖b i‖) (x : E) :
    ‖f x‖ ≤ d * C * ‖x‖ := by
  rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
  simp only [map_sum, map_smul]
  exact hb.norm_sum_le hd hf _ _

variable [IsUltrametricDist E] [IsBoundedSMul R E]

lemma norm_sum_eq_of_near {w : ι → E} {d : ℝ} (hv : NearOrthogonal R C v)
    (hd : 0 ≤ d) (hsmall : d * C < 1) (hw : ∀ i, ‖w i - v i‖ ≤ d * ‖v i‖)
    (s : Finset ι) (a : ι → R) :
    ‖∑ i ∈ s, a i • w i‖ = ‖∑ i ∈ s, a i • v i‖ := by
  by_contra hne
  have hpos : 0 < max ‖∑ i ∈ s, a i • w i‖ ‖∑ i ∈ s, a i • v i‖ :=
    (lt_or_gt_of_ne hne).elim
      (fun h => ((norm_nonneg _).trans_lt h).trans_le (le_max_right _ _))
      (fun h => ((norm_nonneg _).trans_lt h).trans_le (le_max_left _ _))
  have h := hv.norm_sum_le (w := fun i => w i - v i) hd hw s a
  simp only [smul_sub, Finset.sum_sub_distrib] at h
  rw [sub_eq_add_neg] at h
  rw [norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg]; exact hne), norm_neg] at h
  exact (mul_lt_of_lt_one_left hpos hsmall).not_ge (h.trans
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (mul_nonneg hd hv.nonneg)))

lemma norm_eq_of_near {w : ι → E} {d : ℝ} (hv : NearOrthogonal R C v)
    (hd : 0 ≤ d) (hsmall : d * C < 1) (hw : ∀ i, ‖w i - v i‖ ≤ d * ‖v i‖)
    (i : ι) : ‖w i‖ = ‖v i‖ := by
  simpa only [Finset.sum_singleton, one_smul] using hv.norm_sum_eq_of_near hd hsmall hw {i}
    (fun _ => 1)

lemma of_near {w : ι → E} {d : ℝ} (hv : NearOrthogonal R C v)
    (hd : 0 ≤ d) (hsmall : d * C < 1) (hw : ∀ i, ‖w i - v i‖ ≤ d * ‖v i‖) :
    NearOrthogonal R C w := by
  refine ⟨hv.one_le, fun s a i hi => ?_⟩
  rw [hv.norm_eq_of_near hd hsmall hw, hv.norm_sum_eq_of_near hd hsmall hw]
  exact hv.bound _ _ _ hi

lemma norm_sum_le_iff (hv : NearOrthogonal R 1 v) (s : Finset ι) (a : ι → R)
    {r : ℝ} (hr : 0 ≤ r) :
    ‖∑ i ∈ s, a i • v i‖ ≤ r ↔ ∀ i ∈ s, ‖a i‖ * ‖v i‖ ≤ r := by
  constructor
  · intro h i hi
    exact (hv.bound _ _ _ hi).trans ((one_mul _).le.trans h)
  · intro h
    exact norm_sum_le_of_forall_le_of_nonneg hr fun i hi =>
      (norm_smul_le _ _).trans (h i hi)

lemma norm_sum_eq (hv : NearOrthogonal R 1 v) (s : Finset ι) (a : ι → R) :
    ‖∑ i ∈ s, a i • v i‖ =
    ↑(s.sup fun i => ‖a i‖₊ * ‖v i‖₊) := by
  apply le_antisymm
  · rw [hv.norm_sum_le_iff _ _ (NNReal.coe_nonneg _)]
    intro i hi
    exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun i => ‖a i‖₊ * ‖v i‖₊) hi)
  · change _ ≤ ‖∑ i ∈ s, a i • v i‖₊
    rw [Finset.sup_le_iff]
    intro i hi
    exact NNReal.coe_le_coe.mp ((hv.bound _ _ _ hi).trans (one_mul _).le)

lemma norm_le_iff {b : Basis ι R E} (hb : NearOrthogonal R 1 b) (x : E)
    {r : ℝ} (hr : 0 ≤ r) :
    ‖x‖ ≤ r ↔ ∀ i, ‖b.repr x i‖ * ‖b i‖ ≤ r := by
  constructor
  · intro h i
    exact (hb.bound_repr _ _).trans ((one_mul _).le.trans h)
  · intro h
    rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum,
        hb.norm_sum_le_iff _ _ hr]
    exact fun i _ => h i

end Estimates

lemma smul {R E ι : Type*} [SeminormedRing R] [SeminormedAddCommGroup E]
    [Module R E] [IsBoundedSMul R E] [NormMulClass R]
    {C : ℝ} {v : ι → E} (hv : NearOrthogonal R C v) (w : ι → R) :
    NearOrthogonal R C (fun i => w i • v i) := by
  refine ⟨hv.one_le, fun s a i hi => ?_⟩
  refine (mul_le_mul_of_nonneg_left (norm_smul_le _ _) (norm_nonneg _)).trans ?_
  rw [← mul_assoc, ← norm_mul]
  simp only [← smul_assoc, smul_eq_mul]
  exact hv.bound s (fun j => a j * w j) i hi

end NearOrthogonal

public structure OrthonormalFamily (R : Type*) [SeminormedRing R]
    {E : Type*} [SeminormedAddCommGroup E] [Module R E] {ι : Type*}
    (v : ι → E) : Prop extends NearOrthogonal R 1 v where
  norm_eq_one (i : ι) : ‖v i‖ = 1

namespace OrthonormalFamily

section Basic

variable {R E F ι κ : Type*} [SeminormedRing R]
  [SeminormedAddCommGroup E] [Module R E]
  [SeminormedAddCommGroup F] [Module R F]
  {v : ι → E}

lemma comp (hv : OrthonormalFamily R v) (f : κ → ι) (hf : Function.Injective f) :
    OrthonormalFamily R (fun i => v (f i)) :=
  ⟨hv.toNearOrthogonal.comp f hf, fun _ => hv.norm_eq_one _⟩

lemma reindex {b : Basis ι R E} (hb : OrthonormalFamily R b) (e : ι ≃ κ) :
    OrthonormalFamily R (b.reindex e) := by
  rw [show ⇑(b.reindex e) = _ from funext (b.reindex_apply e)]
  exact hb.comp _ e.symm.injective

lemma map {G : Type*} [FunLike G E F] [LinearMapClass G R E F]
    (hv : OrthonormalFamily R v) (f : G) (hf : ∀ x, ‖f x‖ = ‖x‖) :
    OrthonormalFamily R (fun i => f (v i)) :=
  ⟨hv.toNearOrthogonal.map f hf, fun _ => (hf _).trans (hv.norm_eq_one _)⟩

lemma coeff_le (hv : OrthonormalFamily R v) (s : Finset ι)
    (a : ι → R) (i : ι) (hi : i ∈ s) :
    ‖a i‖ ≤ ‖∑ j ∈ s, a j • v j‖ := by
  simpa only [hv.norm_eq_one, mul_one, one_mul] using hv.bound s a i hi

lemma of_coeff_le (hv : ∀ i, ‖v i‖ ≤ 1)
    (h : ∀ (s : Finset ι) (a : ι → R) (i : ι), i ∈ s → ‖a i‖ ≤ ‖∑ j ∈ s, a j • v j‖)
    (h1 : 1 ≤ ‖(1 : R)‖) : OrthonormalFamily R v := by
  have hu (i : ι) : ‖v i‖ = 1 := by
    refine le_antisymm (hv i) (h1.trans ?_)
    simpa only [Finset.sum_singleton, one_smul] using h {i} (fun _ => 1) i (by simp)
  refine ⟨⟨le_rfl, fun s a i hi => ?_⟩, hu⟩
  rw [hu, mul_one, one_mul]
  exact h s a i hi

lemma coeff_le_univ [Fintype ι] (hv : OrthonormalFamily R v)
    (a : ι → R) (i : ι) :
    ‖a i‖ ≤ ‖∑ j, a j • v j‖ :=
  hv.coeff_le _ _ _ (Finset.mem_univ _)

lemma repr_le {b : Basis ι R E} (hb : OrthonormalFamily R b) (x : E) (i : ι) :
    ‖b.repr x i‖ ≤ ‖x‖ := by
  simpa only [hb.norm_eq_one, mul_one, one_mul] using hb.bound_repr x i

variable [IsUltrametricDist E] [IsBoundedSMul R E]

lemma norm_sum_le_iff (hv : OrthonormalFamily R v) (s : Finset ι) (a : ι → R)
    {r : ℝ} (hr : 0 ≤ r) :
    ‖∑ i ∈ s, a i • v i‖ ≤ r ↔ ∀ i ∈ s, ‖a i‖ ≤ r := by
  simpa only [hv.norm_eq_one, mul_one] using hv.toNearOrthogonal.norm_sum_le_iff s a hr

lemma norm_sum_eq (hv : OrthonormalFamily R v) (s : Finset ι) (a : ι → R) :
    ‖∑ i ∈ s, a i • v i‖ = ↑(s.sup fun i => ‖a i‖₊) := by
  have h (i : ι) : ‖v i‖₊ = 1 := NNReal.eq (hv.norm_eq_one i)
  simpa only [h, mul_one] using hv.toNearOrthogonal.norm_sum_eq s a

lemma norm_le_iff {b : Basis ι R E} (hb : OrthonormalFamily R b) (x : E)
    {r : ℝ} (hr : 0 ≤ r) :
    ‖x‖ ≤ r ↔ ∀ i, ‖b.repr x i‖ ≤ r := by
  simpa only [hb.norm_eq_one, mul_one] using hb.toNearOrthogonal.norm_le_iff x hr

lemma of_near {w : ι → E} (hv : OrthonormalFamily R v)
    (hw : ∀ i, ‖w i - v i‖ < 1) :
    OrthonormalFamily R w := by
  have he (i : ι) : ‖w i‖ = 1 := by
    have hi : ‖w i - v i‖ < ‖v i‖ := (hw i).trans_eq (hv.norm_eq_one i).symm
    rw [← sub_add_cancel (w i) (v i), norm_add_eq_max_of_norm_ne_norm hi.ne,
        max_eq_right hi.le, hv.norm_eq_one]
  refine ⟨⟨le_rfl, fun s a i hi => ?_⟩, he⟩
  rw [he, mul_one, one_mul]
  by_cases hp : 0 < ‖∑ j ∈ s, a j • v j‖
  · have he' : ‖∑ j ∈ s, a j • w j - ∑ j ∈ s, a j • v j‖ <
        ‖∑ j ∈ s, a j • v j‖ := by
      simp only [← Finset.sum_sub_distrib, ← smul_sub]
      obtain ⟨j, hj, hj'⟩ := exists_norm_finsetSum_le_of_nonempty (t := s) ⟨_, hi⟩
        (fun j => a j • (w j - v j))
      exact (((hj'.trans (norm_smul_le _ _)).trans
        (mul_le_mul_of_nonneg_right (hv.coeff_le _ _ _ hj) (norm_nonneg _))).trans_lt
          (mul_lt_of_lt_one_right hp (hw j)))
    have hh := norm_add_eq_max_of_norm_ne_norm he'.ne
    rw [sub_add_cancel, max_eq_right he'.le] at hh
    rw [hh]
    exact hv.coeff_le _ _ _ hi
  · exact ((hv.coeff_le _ _ _ hi).trans (not_lt.mp hp)).trans (norm_nonneg _)

end Basic

lemma linearIndependent {R E ι : Type*} [NormedRing R] [SeminormedAddCommGroup E]
    [Module R E] {v : ι → E} (hv : OrthonormalFamily R v) : LinearIndependent R v :=
  hv.toNearOrthogonal.linearIndependent fun i => by rw [hv.norm_eq_one i]; exact zero_lt_one

lemma norm_map_le {R E F ι : Type*} [SeminormedRing R]
    [SeminormedAddCommGroup E] [Module R E]
    [SeminormedAddCommGroup F] [Module R F] [IsUltrametricDist F] [IsBoundedSMul R F]
    {G : Type*} [FunLike G E F] [LinearMapClass G R E F]
    {b : Basis ι R E} {d : ℝ} (hb : OrthonormalFamily R b)
    (f : G) (hd : 0 ≤ d) (hf : ∀ i, ‖f (b i)‖ ≤ d) (x : E) :
    ‖f x‖ ≤ d * ‖x‖ := by
  simpa only [mul_one] using hb.toNearOrthogonal.norm_map_le f hd
    (fun i => by rw [hb.norm_eq_one, mul_one]; exact hf i) x

end OrthonormalFamily

end OAI.Analysis.Nonarchimedean.NormedSpace
end


-- === MODULE OAI.Analysis.Nonarchimedean.SphericalCompleteness ===
section

section

open Filter
open scoped Topology

namespace OAI.Analysis.Nonarchimedean

public class SphericallyComplete (E : Type*) [PseudoMetricSpace E] : Prop where
  exists_seq (c : ℕ → E) (r : ℕ → ℝ) (hr : StrictAnti r)
    (h : ∀ i j : ℕ, i ≤ j → dist (c i) (c j) ≤ r i) :
    ∃ x, ∀ i, dist x (c i) ≤ r i

namespace SphericallyComplete

variable {E : Type*} [PseudoMetricSpace E] [SphericallyComplete E]

public instance (priority := 50) : CompleteSpace E := by
  obtain ⟨r, hr, hr₀, hr'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  apply Metric.complete_of_convergent_controlled_sequences r hr₀
  intro c hc
  obtain ⟨x, hx⟩ := exists_seq c r hr (fun i j hij ↦ (hc i i j le_rfl hij).le)
  refine ⟨x, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  exact (hr'.eventually (gt_mem_nhds hε)).mono fun i hi ↦ by
    rw [dist_comm]
    exact (hx i).trans_lt hi

theorem exists_dist_le [IsUltrametricDist E]
    {ι : Type*} [Nonempty ι] (c : ι → E) (r : ι → ℝ)
    (h : ∀ i j, dist (c i) (c j) ≤ max (r i) (r j)) :
    ∃ x, ∀ i, dist x (c i) ≤ r i := by
  have hb : BddBelow (Set.range r) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨i, rfl⟩
    simpa using h i i
  by_cases hmin : sInf (Set.range r) ∈ Set.range r
  · obtain ⟨i, hi⟩ := hmin
    exact ⟨c i, fun j ↦ (h i j).trans
      (max_le (hi.le.trans (csInf_le hb ⟨j, rfl⟩)) le_rfl)⟩
  obtain ⟨b, hanti, -, ht, hmem⟩ :=
    (isGLB_csInf (Set.range_nonempty r) hb).exists_seq_strictAnti_tendsto_of_notMem
      hmin (Set.range_nonempty r)
  choose u hu using hmem
  have H (i j : ℕ) (hij : i ≤ j) : dist (c <| u i) (c <| u j) ≤ b i := by
    simpa only [hu, max_eq_left (hanti.antitone hij)] using h (u i) (u j)
  obtain ⟨x, hx⟩ := exists_seq (c ∘ u) b hanti H
  refine ⟨x, fun i ↦ ?_⟩
  have hlt := lt_of_le_of_ne (csInf_le hb ⟨i, rfl⟩) (fun e ↦ hmin ⟨i, e.symm⟩)
  obtain ⟨j, hj⟩ := (ht.eventually (gt_mem_nhds hlt)).exists
  have hj' : b j ≤ r i := le_of_lt hj
  refine (dist_triangle_max x (c (u j)) _).trans ?_
  exact max_le ((hx j).trans hj') ((h _ _).trans (max_le ((hu j).le.trans hj') le_rfl))

theorem exists_best_approximation {X : Type*} [PseudoMetricSpace X] [IsUltrametricDist X]
    [IsUltrametricDist E] [Nonempty E]
    {f : E → X} (hf : Isometry f) (x : X) :
    ∃ e, ∀ a, dist x (f e) ≤ dist x (f a) := by
  have hc (a b : E) : dist a b ≤ max (dist x (f a)) (dist x (f b)) := by
    rw [← hf.dist_eq, dist_comm x (f a)]
    exact dist_triangle_max _ _ _
  obtain ⟨e, he⟩ := exists_dist_le id (fun a ↦ dist x (f a)) hc
  refine ⟨e, fun a ↦ (dist_triangle_max x (f a) _).trans (max_le le_rfl ?_)⟩
  rw [hf.dist_eq, dist_comm a e]
  exact he a

end SphericallyComplete

end OAI.Analysis.Nonarchimedean
end


-- === MODULE OAI.Analysis.Nonarchimedean.NormedSpace.Basis ===
section

section

namespace OAI.Analysis.Nonarchimedean.NormedSpace

open IsUltrametricDist Module

open Filter in

lemma exists_approx_center {X ι : Type*} [PseudoMetricSpace X] [CompleteSpace X]
    [Nonempty ι] {D : ℝ} (hD : 1 < D) (c : ι → X) (r : ι → ℝ)
    (h : ∀ i j, dist (c i) (c j) ≤ max (r i) (r j)) :
    ∃ x, ∀ i, dist x (c i) ≤ D * r i := by
  have hD0 := (zero_lt_one.trans hD).le
  have hr (i : ι) : 0 ≤ r i := by simpa using h i i
  have hb : BddBelow (Set.range r) := ⟨0, Set.forall_mem_range.mpr hr⟩
  by_cases hpos : 0 < sInf (Set.range r)
  · obtain ⟨_, ⟨i, rfl⟩, hi⟩ := exists_lt_of_csInf_lt (Set.range_nonempty r)
      (lt_mul_of_one_lt_left hpos hD)
    exact ⟨c i, fun j => (h i j).trans (max_le
      (hi.le.trans (mul_le_mul_of_nonneg_left (csInf_le hb (Set.mem_range_self j)) hD0))
      (le_mul_of_one_le_left (hr _) hD.le))⟩
  obtain ⟨u, -, hu, hu'⟩ := exists_seq_tendsto_sInf (Set.range_nonempty r) hb
  choose t ht using hu'
  have hc : CauchySeq (c ∘ t) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := eventually_atTop.mp
      ((tendsto_order.mp hu).2 _ ((not_lt.mp hpos).trans_lt hε))
    refine ⟨n, fun i hi j hj => (h _ _).trans_lt ?_⟩
    rw [ht, ht]
    exact max_lt (hn i hi) (hn j hj)
  have : Nonempty X := ⟨c (t 0)⟩
  refine ⟨atTop.limUnder (c ∘ t), fun i => ?_⟩
  have hlim := le_of_tendsto_of_tendsto'
    (hc.tendsto_limUnder.dist (tendsto_const_nhds (x := c i)))
    (hu.max (tendsto_const_nhds (x := r i))) (fun n => by
      dsimp only [Function.comp_apply]
      rw [← ht]
      exact h _ _)
  rw [max_eq_right (csInf_le hb (Set.mem_range_self i))] at hlim
  exact hlim.trans (le_mul_of_one_le_left (hr _) hD.le)

section Step

variable {K E : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [SeminormedAddCommGroup E] [NormedSpace K E] [IsUltrametricDist E]

private lemma center_scaled {ι : Type*} [Nonempty ι]
    (c : ι → K) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    {C D w : ℝ} (hw : 0 ≤ w) (hC : 0 < C) (hD : C ≤ D)
    (hCD : C < D ∨ SphericallyComplete K)
    (h : ∀ i j, dist (c i) (c j) * w ≤ C * max (r i) (r j)) :
    ∃ x, ∀ i, dist x (c i) * w ≤ D * r i := by
  rcases hw.eq_or_lt with hw|hw
  · subst w
    exact ⟨0, fun i => by rw [mul_zero]; exact mul_nonneg (hC.le.trans hD) (hr i)⟩
  let s (i : ι) := C * r i / w
  have hs (i j) : dist (c i) (c j) ≤ max (s i) (s j) := by
    rcases le_total (r i) (r j) with hij|hij
    · apply le_max_of_le_right
      exact (le_div_iff₀ hw).mpr (by simpa only [max_eq_right hij] using h i j)
    · apply le_max_of_le_left
      exact (le_div_iff₀ hw).mpr (by simpa only [max_eq_left hij] using h i j)
  rcases hCD with hlt|hsc
  · obtain ⟨x, hx⟩ := exists_approx_center ((one_lt_div hC).mpr hlt) c s hs
    refine ⟨x, fun i => (le_div_iff₀ hw).mp ((hx i).trans ?_)⟩
    dsimp [s]
    rw [← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ hC.ne']
  · obtain ⟨x, hx⟩ := SphericallyComplete.exists_dist_le c s hs
    exact ⟨x, fun i => ((le_div_iff₀ hw).mp (hx i)).trans
      (mul_le_mul_of_nonneg_right hD (hr i))⟩

lemma NearOrthogonal.exists_snoc {n : ℕ} {v : Fin n → E}
    {C D : ℝ} (hv : NearOrthogonal K C v)
    (hD : C ≤ D) (hCD : C < D ∨ SphericallyComplete K)
    (x : E) :
    ∃ y : E, y ∈ Submodule.span K (Set.range v) ∧
      NearOrthogonal K D (Fin.snoc (α := fun _ => E) v (x - y)) := by
  let f : (Fin n → K) →ₗ[K] E :=
    ∑ i : Fin n, (LinearMap.proj i).smulRight (v i)
  have hf (a) : f a = ∑ i, a i • v i := by simp [f, LinearMap.sum_apply]
  have hb (a : Fin n → K) (i : Fin n) : ‖a i‖ * ‖v i‖ ≤ C * ‖f a‖ := by
    rw [hf]
    exact hv.bound_univ a i
  let r (a : Fin n → K) := dist x (f a)
  have hcoord (i : Fin n) :
      ∃ t : K, ∀ a : Fin n → K, dist t (a i) * ‖v i‖ ≤ D * r a := by
    refine center_scaled (fun a => a i) r (fun _ => dist_nonneg)
      (norm_nonneg (v i)) hv.pos hD hCD (fun a b => ?_)
    rw [dist_eq_norm]
    exact (hb (a - b) i).trans (mul_le_mul_of_nonneg_left (by
      rw [map_sub, ← dist_eq_norm]
      exact (IsUltrametricDist.dist_triangle_max _ x _).trans (by rw [dist_comm (f a)])) hv.nonneg)
  choose t ht using hcoord
  let z := x - f t
  have hbound1 (a : Fin n → K) (i : Fin n) :
      ‖a i‖ * ‖v i‖ ≤ D * ‖f a + z‖ := by
    specialize ht i (t - a)
    dsimp only [r, Pi.sub_apply] at ht
    rw [dist_eq_norm, sub_sub_cancel, map_sub, dist_eq_norm,
        sub_sub_eq_add_sub] at ht
    rwa [add_comm, sub_add_eq_add_sub]
  have hbound (a : Fin n → K) (b : K) (i : Fin n) :
      ‖a i‖ * ‖v i‖ ≤ D * ‖f a + b • z‖ := by
    by_cases h0 : b = 0
    · subst b
      rw [zero_smul, add_zero]
      exact (hb _ _).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
    apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr (inv_ne_zero h0))).mp
    have h := hbound1 (b⁻¹ • a) i
    rw [map_smul, Pi.smul_apply, norm_smul] at h
    rwa [mul_left_comm _ D, ← norm_smul b⁻¹ (f a + _), smul_add, inv_smul_smul₀ h0, ← mul_assoc]
  have hD1 := hv.one_le.trans hD
  have hlast (a : Fin n → K) (b : K) :
      ‖b‖ * ‖z‖ ≤ D * ‖f a + b • z‖ := by
    have ha : ‖f a‖ ≤ D * ‖f a + b • z‖ := by
      conv_lhs => rw [hf]
      exact norm_sum_le_of_forall_le_of_nonneg
        (mul_nonneg (hv.nonneg.trans hD) (norm_nonneg _))
        fun i _ => by rw [norm_smul]; exact hbound _ _ _
    have h := norm_add_le_max (-f a) (f a + b • z)
    rw [neg_add_cancel_left, norm_neg, norm_smul] at h
    exact h.trans (max_le ha (le_mul_of_one_le_left (norm_nonneg _) hD1))
  refine ⟨f t, ?_, NearOrthogonal.of_univ hD1 ?_⟩
  · rw [hf]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  intro a i
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [← hf (fun j => a j.castSucc)]
  induction i using Fin.lastCases with
  | last => rw [Fin.snoc_last]; exact hlast _ _
  | cast i => rw [Fin.snoc_castSucc]; exact hbound (fun j => a j.castSucc) _ _

end Step

section Shear
variable (K : Type*) [Ring K]
variable {E : Type*} [AddCommGroup E] [Module K E] {n : ℕ}

public def IsShear (x y : Fin n → E) : Prop :=
  ∀ (p : Submodule K E) (i : Fin n), (∀ j < i, x j ∈ p) → y i - x i ∈ p

variable {K}
variable {x y : Fin n → E}

lemma IsShear.refl (x : Fin n → E) : IsShear K x x := by
  intro p i _
  rw [sub_self]
  exact p.zero_mem

lemma IsShear.mem (h : IsShear K x y)
    (p : Submodule K E) (i : Fin n) (hx : ∀ j ≤ i, x j ∈ p) : y i ∈ p := by
  have := p.add_mem (h p i (fun j hj => hx j hj.le)) (hx i le_rfl)
  rwa [sub_add_cancel] at this

lemma IsShear.symm (h : IsShear K x y) : IsShear K y x := by
  intro p i hy
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [← neg_sub]
    refine p.neg_mem (h p i fun j hj => ?_)
    have := p.add_mem (ih j hj (fun k hk => hy k (hk.trans hj))) (hy j hj)
    rwa [sub_add_cancel] at this

lemma IsShear.span_le (h : IsShear K x y) :
    Submodule.span K (Set.range y) ≤ Submodule.span K (Set.range x) := by
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact h.mem _ i (fun j _ => Submodule.subset_span (Set.mem_range_self j))

lemma IsShear.span_eq (h : IsShear K x y) :
    Submodule.span K (Set.range y) = Submodule.span K (Set.range x) :=
  le_antisymm h.span_le h.symm.span_le

private lemma shear_snoc {x : Fin (n+1) → E}
    (h : IsShear K (fun i => x i.castSucc) y) (z : E)
    (hz : z ∈ Submodule.span K (Set.range y)) :
    IsShear K x (Fin.snoc (α := fun _ => E) y (x (Fin.last n) - z)) := by
  intro p i hx
  induction i using Fin.lastCases with
  | last =>
      rw [h.span_eq] at hz
      rw [Fin.snoc_last, sub_right_comm, sub_self, zero_sub]
      refine p.neg_mem ((?_ : Submodule.span K _ ≤ p) hz)
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact hx _ (Fin.castSucc_lt_last j)
  | cast i =>
      rw [Fin.snoc_castSucc]
      exact h p i fun j hj => hx _ hj

end Shear

section GramSchmidt

variable {K E : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [SeminormedAddCommGroup E] [NormedSpace K E] [IsUltrametricDist E] {n : ℕ}

theorem exists_shear_nearOrthogonal {m : ℕ} (hm : m ≤ n)
    (x : Fin n → E) {C D : ℝ}
    (hx : NearOrthogonal K C (fun i => x (Fin.castLE hm i)))
    (hD : C ≤ D) (hCD : C < D ∨ SphericallyComplete K) :
    ∃ y : Fin n → E, NearOrthogonal K D y ∧ IsShear K x y ∧
      ∀ i : Fin m, y (Fin.castLE hm i) = x (Fin.castLE hm i) := by
  induction n, hm using Nat.le_induction generalizing D with
  | base => exact ⟨x, hx.mono hD, .refl x, fun _ => rfl⟩
  | succ n hn ih =>
      obtain ⟨d, hcd, hdD, hcd', hdD'⟩ : ∃ d, C ≤ d ∧ d ≤ D ∧
          (C < d ∨ SphericallyComplete K) ∧ (d < D ∨ SphericallyComplete K) := by
        rcases hCD with hlt|hsc
        · obtain ⟨d, hd1, hd2⟩ := exists_between hlt
          exact ⟨d, hd1.le, hd2.le, .inl hd1, .inl hd2⟩
        · exact ⟨C, le_rfl, hD, .inr hsc, .inr hsc⟩
      obtain ⟨y, hy, hxy, hfix⟩ := ih (fun i => x i.castSucc) hx hcd hcd'
      obtain ⟨z, hz, hz'⟩ := hy.exists_snoc hdD hdD' (x (Fin.last n))
      refine ⟨_, hz', shear_snoc hxy z hz, fun i => ?_⟩
      exact (Fin.snoc_castSucc (α := fun _ => E) _ y (Fin.castLE hn i)).trans (hfix i)

theorem exists_basis_shear_nearOrthogonal {m : ℕ} (hm : m ≤ n)
    (b : Basis (Fin n) K E) {C D : ℝ}
    (hb : NearOrthogonal K C (fun i => b (Fin.castLE hm i)))
    (hD : C ≤ D) (hCD : C < D ∨ SphericallyComplete K) :
    ∃ b' : Basis (Fin n) K E, NearOrthogonal K D b' ∧ IsShear K b b' ∧
      ∀ i : Fin m, b' (Fin.castLE hm i) = b (Fin.castLE hm i) := by
  obtain ⟨v, hv, hsh, hfix⟩ := exists_shear_nearOrthogonal hm b hb hD hCD
  have hspan : ⊤ ≤ Submodule.span K (Set.range v) := by rw [hsh.span_eq, b.span_eq]
  have hcard : Fintype.card (Fin n) = finrank K E := (finrank_eq_card_basis b).symm
  refine ⟨basisOfTopLeSpanOfCardEqFinrank v hspan hcard, ?_⟩
  rw [coe_basisOfTopLeSpanOfCardEqFinrank]
  exact ⟨hv, hsh, hfix⟩

variable (K E)

theorem exists_nearOrthogonal_basis [FiniteDimensional K E] {C : ℝ} (hC : 1 < C) :
    ∃ b : Basis (Fin (finrank K E)) K E, NearOrthogonal K C b := by
  obtain ⟨b, hb, -⟩ := exists_basis_shear_nearOrthogonal
    (Nat.zero_le _) (finBasis K E) (.isEmpty le_rfl) hC.le (.inl hC)
  exact ⟨b, hb⟩

end GramSchmidt

section Spherical

variable (K E : Type*) [NormedField K] [IsUltrametricDist K] [SphericallyComplete K]
  [SeminormedAddCommGroup E] [NormedSpace K E] [IsUltrametricDist E]

theorem exists_orthogonal_basis [FiniteDimensional K E] :
    ∃ b : Basis (Fin (finrank K E)) K E, NearOrthogonal K 1 b := by
  obtain ⟨b, hb, -⟩ := exists_basis_shear_nearOrthogonal
    (Nat.zero_le _) (finBasis K E) (.isEmpty le_rfl) (le_refl 1) (.inr ‹_›)
  exact ⟨b, hb⟩

end Spherical

section Normalize

variable {K E ι : Type*} [NormedField K]
  [NormedAddCommGroup E] [NormedSpace K E]

lemma NearOrthogonal.unitsSMul {C : ℝ} {b : Basis ι K E}
    (hb : NearOrthogonal K C b) (u : ι → Kˣ) :
    NearOrthogonal K C (b.unitsSMul u) := by
  rw [show ⇑(b.unitsSMul u) = _ from funext (fun i => Basis.unitsSMul_apply i)]
  exact hb.smul (fun i => (u i : K))

variable [AllRadii K]

lemma exists_unitsSMul_basis_norm_eq_one (b : Basis ι K E) :
    ∃ u : ι → Kˣ, (∀ i, ‖(b.unitsSMul u) i‖ = 1) ∧ (∀ i, ‖b i‖ = 1 → u i = 1) := by
  have hu (i : ι) : ∃ x : Kˣ, ‖x • b i‖ = 1 ∧ (‖b i‖ = 1 → x = 1) := by
    by_cases hi : ‖b i‖ = 1
    · exact ⟨1, by rw [one_smul, hi], fun _ => rfl⟩
    have hi0 := norm_pos_iff.mpr (b.ne_zero i)
    obtain ⟨y, hy⟩ := AllRadii.exists_norm_eq (R := K) _ (inv_pos.mpr hi0)
    have hy0 := norm_pos_iff.mp ((inv_pos.mpr hi0).trans_eq hy.symm)
    refine ⟨Units.mk0 y hy0, ?_, fun h => (hi h).elim⟩
    change ‖y • b i‖ = _
    rw [norm_smul, hy, inv_mul_cancel₀ hi0.ne']
  choose u hu hfix using hu
  exact ⟨u, fun i => by rw [Basis.unitsSMul_apply]; exact hu i, hfix⟩

variable (K E) [IsUltrametricDist K] [IsUltrametricDist E] [FiniteDimensional K E]

theorem exists_nearOrthogonal_basis_norm_eq_one [CompleteSpace K] {C : ℝ} (hC : 1 < C) :
    ∃ b : Basis (Fin (finrank K E)) K E, NearOrthogonal K C b ∧ ∀ i, ‖b i‖ = 1 := by
  obtain ⟨b, hb⟩ := exists_nearOrthogonal_basis K E hC
  obtain ⟨u, hu, -⟩ := exists_unitsSMul_basis_norm_eq_one b
  exact ⟨_, hb.unitsSMul u, hu⟩

theorem exists_orthonormal_basis [SphericallyComplete K] :
    ∃ b : Basis (Fin (finrank K E)) K E, OrthonormalFamily K b := by
  obtain ⟨b, hb⟩ := exists_orthogonal_basis K E
  obtain ⟨u, hu, -⟩ := exists_unitsSMul_basis_norm_eq_one b
  exact ⟨_, hb.unitsSMul u, hu⟩

end Normalize

section Perturb

variable {K E ι : Type*} [NormedField K]
  [NormedAddCommGroup E] [NormedSpace K E] [IsUltrametricDist E]
  [Finite ι]
  {b : Basis ι K E} {C : ℝ}

lemma NearOrthogonal.exists_basis_of_near {v : ι → E} {d : ℝ} (hb : NearOrthogonal K C b)
    (hd : 0 ≤ d) (hsmall : d * C < 1) (hv : ∀ i, ‖v i - b i‖ ≤ d * ‖b i‖) :
    ∃ b' : Basis ι K E, NearOrthogonal K C b' ∧ ⇑b' = v := by
  have hv' := hb.of_near hd hsmall hv
  have hpos (i : ι) : 0 < ‖v i‖ := by
    rw [hb.norm_eq_of_near hd hsmall hv]
    exact norm_pos_iff.mpr (b.ne_zero i)
  have hl := hv'.linearIndependent hpos
  let := Fintype.ofFinite ι
  have := b.finiteDimensional_of_finite
  have hcard := linearIndependent_iff_card_eq_finrank_span.mp hl
  have hsp : Submodule.span K (Set.range v) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hcard.symm.trans (finrank_eq_card_basis b).symm)
  refine ⟨Basis.mk hl hsp.ge, ?_⟩
  rw [Basis.coe_mk]
  exact ⟨hv', rfl⟩

lemma NearOrthogonal.exists_basis_mem (hb : NearOrthogonal K C b)
    {s : Set E} (hs : Dense s) :
    ∃ b' : Basis ι K E, NearOrthogonal K C b' ∧ (∀ i, b' i ∈ s) ∧
      ∀ i, ‖b' i‖ = ‖b i‖ := by
  obtain ⟨d, hd, hd'⟩ := exists_between (one_div_pos.mpr hb.pos)
  have hsmall := (lt_div_iff₀ hb.pos).mp hd'
  choose v hv hv' using fun i =>
    hs.exists_dist_lt (b i) (mul_pos hd (norm_pos_iff.mpr (b.ne_zero i)))
  have hv'' (i : ι) : ‖v i - b i‖ ≤ d * ‖b i‖ := by
    rw [← dist_eq_norm, dist_comm]
    exact (hv' i).le
  obtain ⟨b', hb', rfl⟩ := hb.exists_basis_of_near hd.le hsmall hv''
  exact ⟨b', hb', hv, hb.norm_eq_of_near hd.le hsmall hv''⟩

variable (K) [IsUltrametricDist K] [FiniteDimensional K E]

theorem exists_nearOrthogonal_basis_of_dense [CompleteSpace K]
    {s : Set E} (hs : Dense s) (hC : 1 < C) :
    ∃ b : Basis (Fin (finrank K E)) K E, NearOrthogonal K C b ∧ ∀ i, b i ∈ s := by
  obtain ⟨b, hb⟩ := exists_nearOrthogonal_basis K E hC
  obtain ⟨b', hb', h, -⟩ := hb.exists_basis_mem hs
  exact ⟨b', hb', h⟩

theorem exists_orthogonal_basis_of_dense [SphericallyComplete K]
    {s : Set E} (hs : Dense s) :
    ∃ b : Basis (Fin (finrank K E)) K E, NearOrthogonal K 1 b ∧ ∀ i, b i ∈ s := by
  obtain ⟨b, hb⟩ := exists_orthogonal_basis K E
  obtain ⟨b', hb', h, -⟩ := hb.exists_basis_mem hs
  exact ⟨b', hb', h⟩

theorem exists_orthonormal_basis_of_dense [SphericallyComplete K] [AllRadii K]
    {s : Set E} (hs : Dense s) :
    ∃ b : Basis (Fin (finrank K E)) K E, OrthonormalFamily K b ∧ ∀ i, b i ∈ s := by
  obtain ⟨b, hb⟩ := exists_orthonormal_basis K E
  obtain ⟨b', hb', h, hnorm⟩ := hb.exists_basis_mem hs
  exact ⟨b', ⟨hb', fun i => (hnorm i).trans (hb.norm_eq_one i)⟩, h⟩

end Perturb

end OAI.Analysis.Nonarchimedean.NormedSpace
end


-- === MODULE OAI.Analysis.Nonarchimedean.NormedSpace.HahnBanach ===
section

section

namespace OAI.Analysis.Nonarchimedean.NormedSpace

open Module IsUltrametricDist

section Complete

variable {K E : Type*} [NormedField K]
  [SeminormedAddCommGroup E] [NormedSpace K E] [IsUltrametricDist E]

private lemma finite_nested {ι : Type*} [Fintype ι] {b : Basis ι K E}
    {C D : ℝ} (hb : NearOrthogonal K C b) (hD : 0 ≤ D)
    (hK : ∀ (c : ℕ → K) (r : ℕ → ℝ),
      (∀ i j, i ≤ j → dist (c i) (c j) ≤ r i) → ∃ x, ∀ i, dist x (c i) ≤ D * r i)
    (c : ℕ → E) (r : ℕ → ℝ)
    (h : ∀ i j, i ≤ j → dist (c i) (c j) ≤ r i) :
    ∃ x, ∀ i, dist x (c i) ≤ (D*C) * r i := by
  have hnonneg (i : ℕ) : 0 ≤ (D*C) * r i :=
    mul_nonneg (mul_nonneg hD hb.nonneg) (dist_nonneg.trans (h i i le_rfl))
  have hcoord (k : ι) : ∃ x, ∀ i, dist x (b.repr (c i) k) * ‖b k‖ ≤ (D*C) * r i := by
    rcases (norm_nonneg (b k)).eq_or_lt with he|hp
    · exact ⟨0, fun i => by rw [← he, mul_zero]; exact hnonneg i⟩
    obtain ⟨x, hx⟩ := hK (fun i => b.repr (c i) k) (fun i => C * r i / ‖b k‖) (by
      intro i j hij
      rw [le_div_iff₀ hp, dist_eq_norm, ← Finsupp.sub_apply, ← map_sub]
      refine (hb.bound_repr _ _).trans ?_
      rw [← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (h i j hij) hb.nonneg)
    refine ⟨x, fun i => ?_⟩
    rw [← le_div_iff₀ hp, mul_assoc, mul_div_assoc]
    exact hx i
  choose x hx using hcoord
  refine ⟨∑ k, x k • b k, fun i => ?_⟩
  rw [dist_eq_norm, ← b.sum_repr (c i), ← Finset.sum_sub_distrib]
  refine norm_sum_le_of_forall_le_of_nonneg (hnonneg i) fun k _ => ?_
  rw [← sub_smul, norm_smul, ← dist_eq_norm]
  exact hx k i

private lemma compatible_of_nested {X : Type*} [PseudoMetricSpace X]
    {c : ℕ → X} {r : ℕ → ℝ} (h : ∀ i j, i ≤ j → dist (c i) (c j) ≤ r i) :
    ∀ i j, dist (c i) (c j) ≤ max (r i) (r j) := by
  intro i j
  rcases le_total i j with hij|hji
  · exact le_max_of_le_left (h i j hij)
  · rw [dist_comm]
    exact le_max_of_le_right (h j i hji)

variable (K E) [IsUltrametricDist K] [FiniteDimensional K E]

theorem finiteDimensional_complete [CompleteSpace K] : CompleteSpace E := by
  obtain ⟨b, hb⟩ := exists_nearOrthogonal_basis K E one_lt_two
  obtain ⟨r, -, hr, hr'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  apply Metric.complete_of_convergent_controlled_sequences r hr
  intro c hc
  obtain ⟨x, hx⟩ := finite_nested hb zero_le_two
    (fun _ _ h => exists_approx_center one_lt_two _ _ (compatible_of_nested h))
    c r (fun i j hij => (hc _ _ _ le_rfl hij).le)
  refine ⟨x, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  have ht := hr'.const_mul (2*2 : ℝ)
  rw [mul_zero] at ht
  exact ((tendsto_order.mp ht).2 _ hε).mono fun i hi => by
    rw [dist_comm]
    exact (hx i).trans_lt hi

theorem finiteDimensional_sphericallyComplete [SphericallyComplete K] :
    SphericallyComplete E := by
  obtain ⟨b, hb⟩ := exists_orthogonal_basis K E
  constructor
  intro c r _ h
  simpa only [one_mul] using finite_nested hb zero_le_one
    (fun _ _ h' => by
      simp only [one_mul]
      exact SphericallyComplete.exists_dist_le _ _ (compatible_of_nested h')) c r h

end Complete

section Extension

variable {K E F : Type*} [NormedField K]
  [SeminormedAddCommGroup E] [NormedSpace K E] [IsUltrametricDist E]
  [SeminormedAddCommGroup F] [NormedSpace K F] [IsUltrametricDist F]
  [CompleteSpace F]

private def Controlled (f : E →ₗ.[K] F) (C : ℝ) : Prop :=
  ∀ z : f.domain, ‖f z‖ ≤ C * ‖(z : E)‖

omit [IsUltrametricDist E] [IsUltrametricDist F] [CompleteSpace F] in
private lemma Controlled.mono {f : E →ₗ.[K] F} {C D : ℝ} (hf : Controlled f C)
    (h : C ≤ D) : Controlled f D :=
  fun z => (hf z).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

private lemma exists_value {f : E →ₗ.[K] F} {C D : ℝ} (hf : Controlled f C)
    (hC : 0 ≤ C) (hD : 1 ≤ D)
    (h : 1 < D ∨ SphericallyComplete F ∨ Dense (f.domain : Set E))
    (x : E) :
    ∃ y, ∀ z : f.domain, dist y (f z) ≤ D * (C * dist x (z : E)) := by
  let r (z : E) := C * dist x z
  have hdist (z w : f.domain) : dist (f z) (f w) ≤ max (r z) (r w) := by
    rw [dist_eq_norm, ← f.map_sub]
    refine (hf _).trans ?_
    rw [Submodule.coe_sub, ← dist_eq_norm]
    dsimp only [r]
    rw [← mul_max_of_nonneg _ _ hC]
    exact mul_le_mul_of_nonneg_left ((IsUltrametricDist.dist_triangle_max _ x _).trans
      (by rw [dist_comm _ x])) hC
  rcases hD.eq_or_lt with he|hlt
  · subst D
    simp only [one_mul]
    rcases h.resolve_left (lt_irrefl _) with hs|hd
    · exact SphericallyComplete.exists_dist_le f (fun z => r z) hdist
    
    obtain ⟨y, hy⟩ := exists_approx_center one_lt_two f (fun z => r z) hdist
    refine ⟨y, fun z => ?_⟩
    have ha (w : E) (hw : w ∈ f.domain) :
        dist y (f z) ≤ max (2 * r w) (max (r w) (r z)) :=
      (IsUltrametricDist.dist_triangle_max _ (f ⟨w, hw⟩) _).trans
        (max_le_max (hy ⟨w, hw⟩) (hdist ⟨w, hw⟩ z))
    have hr : Continuous r := continuous_const.mul (continuous_const.dist continuous_id)
    have := le_on_closure ha continuousOn_const
      (((continuous_const.mul hr).max (hr.max continuous_const)).continuousOn) (hd x)
    have hz := mul_nonneg hC (dist_nonneg (x := x) (y := (z : E)))
    simpa only [r, dist_self, mul_zero, max_eq_right hz] using this
  · exact exists_approx_center hlt f (fun z => r z) hdist

private lemma extension_step {f : E →ₗ.[K] F} {C D : ℝ} (hf : Controlled f C)
    (hC : 0 ≤ C) (hD : 1 ≤ D)
    (h : 1 < D ∨ SphericallyComplete F ∨ Dense (f.domain : Set E))
    {x : E} (hx : x ∉ f.domain) :
    ∃ g, f ≤ g ∧ x ∈ g.domain ∧ Controlled g (D * C) := by
  obtain ⟨y, hy⟩ := exists_value hf hC hD h x
  refine ⟨f.supSpanSingleton x y hx, ?_,
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self x), ?_⟩
  · refine ⟨le_sup_left, ?_⟩
    rintro ⟨z, hz⟩ ⟨w, hw⟩ hzw
    change z = w at hzw
    subst w
    exact (f.supSpanSingleton_apply_mk_of_mem y hx hz).symm
  rintro ⟨z, hz⟩
  change z ∈ f.domain ⊔ Submodule.span K ({x} : Set E) at hz
  obtain ⟨w, hw, z', hz', rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz'
  rw [f.supSpanSingleton_apply_mk _ _ _ w hw a, RingHom.id_apply]
  change ‖f ⟨w, hw⟩ + a • y‖ ≤ _ * ‖w + a • x‖
  by_cases ha : a = 0
  · subst a
    simp only [zero_smul, add_zero]
    exact hf.mono (le_mul_of_one_le_left hC hD) ⟨_, hw⟩
  specialize hy (-(a⁻¹ • (⟨w, hw⟩ : f.domain)))
  rw [dist_eq_norm, dist_eq_norm, f.map_neg, f.map_smul,
    Submodule.coe_neg, Submodule.coe_smul_of_tower,
    sub_neg_eq_add, sub_neg_eq_add] at hy
  have h' := mul_le_mul_of_nonneg_left hy (norm_nonneg a)
  rw [← mul_assoc D, mul_left_comm _ (D*C), ← norm_smul, ← norm_smul, smul_add, smul_add,
    smul_inv_smul₀ ha, smul_inv_smul₀ ha] at h'
  rwa [add_comm, add_comm w]

omit [IsUltrametricDist E] [IsUltrametricDist F] [CompleteSpace F] in
private lemma controlled_sSup {s : Set (E →ₗ.[K] F)}
    (hs : s.Nonempty) (hd : DirectedOn (· ≤ ·) s)
    {C : ℝ} (h : ∀ f ∈ s, Controlled f C) :
    Controlled (LinearPMap.sSup s hd) C := by
  rintro ⟨x, hx⟩
  obtain ⟨f, hf, hx'⟩ := (LinearPMap.mem_domain_sSup_iff hs hd).mp hx
  rw [show (LinearPMap.sSup s hd) ⟨x, hx⟩ = f ⟨x, hx'⟩ from
    LinearPMap.sSup_apply hd hf ⟨_, hx'⟩]
  exact h f hf ⟨_, hx'⟩

private lemma exists_extension_of_controlled {p : Submodule K E} (f : p →ₗ[K] F)
    {C D : ℝ} (hC : 0 ≤ C) (hf : ∀ z, ‖f z‖ ≤ C * ‖z‖)
    (v : ℕ → E) (hD : 1 ≤ D)
    (h : SphericallyComplete F ∨
      (1 < D ∧ Dense ((p ⊔ Submodule.span K (Set.range v) : Submodule K E) : Set E))) :
    ∃ g : E →ₗ[K] F, (∀ z : p, g z = f z) ∧ ∀ x, ‖g x‖ ≤ (D * C) * ‖x‖ := by
  classical
  
  obtain ⟨b, hb₁, hbD, hbm, hbs⟩ : ∃ b : ℕ → ℝ, (∀ n, 1 ≤ b n) ∧ (∀ n, b n ≤ D) ∧
      Monotone b ∧ (StrictMono b ∨ SphericallyComplete F) := by
    rcases h with hs|⟨hlt, -⟩
    · exact ⟨fun _ => 1, fun _ => le_rfl, fun _ => hD, monotone_const, .inr hs⟩
    · obtain ⟨b, hs, hb, -⟩ := exists_seq_strictMono_tendsto' hlt
      exact ⟨b, fun n => (hb n).1.le, fun n => (hb n).2.le, hs.monotone, .inl hs⟩
  
  let s : Set (E →ₗ.[K] F) := {g | Controlled g (D * C) ∧
    ∀ n, v n ∉ g.domain → Controlled g (b n * C)}
  let f₀ : E →ₗ.[K] F := ⟨p, f⟩
  have hf₀ : Controlled f₀ C := hf
  have hmem : f₀ ∈ s :=
    ⟨hf₀.mono (le_mul_of_one_le_left hC hD), fun n _ =>
      hf₀.mono (le_mul_of_one_le_left hC (hb₁ n))⟩
  obtain ⟨g, hfg, ⟨hg, hg'⟩, hmax⟩ := zorn_le_nonempty₀ s (by
    intro t ht hc a ha
    have hn : t.Nonempty := ⟨a, ha⟩
    have hd := hc.directedOn
    refine ⟨LinearPMap.sSup t hd, ⟨controlled_sSup hn hd (fun _ hk => (ht hk).1), ?_⟩,
      fun _ => LinearPMap.le_sSup hd⟩
    intro n hv
    exact controlled_sSup hn hd (fun _ hk => (ht hk).2 n
      (fun hh => hv ((LinearPMap.le_sSup hd hk).1 hh)))) _ hmem
  have hv : ∀ n, v n ∈ g.domain := by
    by_contra! hex
    let n := Nat.find hex
    have hn : v n ∉ g.domain := Nat.find_spec hex
    have hpos : 0 < b n := zero_lt_one.trans_le (hb₁ n)
    obtain ⟨g', hgg, hv', hg'⟩ := extension_step (hg' n hn)
      (mul_nonneg hpos.le hC)
      ((one_le_div hpos).mpr (hbm (Nat.le_succ n)))
      (hbs.imp (fun h' => (one_lt_div hpos).mpr (h' (Nat.lt_succ_self _))) Or.inl) hn
    rw [← mul_assoc, div_mul_cancel₀ _ hpos.ne'] at hg'
    refine hn ((hmax ?_ hgg).1 hv')
    refine ⟨hg'.mono (mul_le_mul_of_nonneg_right (hbD _) hC), fun m hm => ?_⟩
    have hlt : n < m := lt_of_le_of_ne
      (Nat.find_min' hex (fun hh => hm (hgg.1 hh)))
      (fun e => hm (e ▸ hv'))
    exact hg'.mono (mul_le_mul_of_nonneg_right (hbm hlt) hC)
  have hfinal : SphericallyComplete F ∨ Dense (g.domain : Set E) := by
    refine h.imp_right (fun h' => h'.2.mono ?_)
    exact sup_le hfg.1 (Submodule.span_le.mpr (Set.range_subset_iff.mpr hv))
  have hall (x : E) : x ∈ g.domain := by
    by_contra hx
    obtain ⟨g', hgg, hx', hg'⟩ := extension_step hg
      (mul_nonneg (zero_le_one.trans hD) hC) le_rfl (.inr hfinal) hx
    rw [one_mul] at hg'
    exact hx ((hmax ⟨hg', fun n hn => (hn (hgg.1 (hv n))).elim⟩ hgg).1 hx')
  exact ⟨g.toFun.comp (LinearMap.id.codRestrict _ hall),
    fun z => (@hfg.2 z ⟨z, hall z⟩ rfl).symm, fun x => hg ⟨x, hall x⟩⟩

variable {p : Submodule K E} {C D : ℝ}

omit [CompleteSpace F] in

theorem exists_extension_of_sphericallyComplete [SphericallyComplete F] (f : p →ₗ[K] F)
    (hC : 0 ≤ C) (hf : ∀ z, ‖f z‖ ≤ C * ‖z‖) :
    ∃ g : E →ₗ[K] F, (∀ z : p, g z = f z) ∧ ∀ x, ‖g x‖ ≤ C * ‖x‖ := by
  simpa only [one_mul] using exists_extension_of_controlled f hC hf (fun _ => 0) le_rfl (.inl ‹_›)

theorem exists_extension_of_countable_span (f : p →ₗ[K] F)
    (hC : 0 ≤ C) (hf : ∀ z, ‖f z‖ ≤ C * ‖z‖)
    {s : Set E} (hs : s.Countable)
    (hd : Dense ((p ⊔ Submodule.span K s : Submodule K E) : Set E))
    (hD : 1 < D) :
    ∃ g : E →ₗ[K] F, (∀ z : p, g z = f z) ∧ ∀ x, ‖g x‖ ≤ (D * C) * ‖x‖ := by
  obtain ⟨v, hv⟩ := (hs.insert 0).exists_eq_range ⟨0, Set.mem_insert ..⟩
  refine exists_extension_of_controlled f hC hf v hD.le (.inr ⟨hD, hd.mono ?_⟩)
  rw [← hv]
  change p ⊔ Submodule.span K s ≤ p ⊔ Submodule.span K (insert 0 s)
  exact sup_le_sup le_rfl (Submodule.span_mono (Set.subset_insert ..))

theorem exists_retraction_of_sphericallyComplete (p : Submodule K E) [SphericallyComplete p] :
    ∃ g : E →ₗ[K] p, (∀ z : p, g z = z) ∧ ∀ x, ‖g x‖ ≤ ‖x‖ := by
  simpa only [one_mul, LinearMap.id_apply] using
    exists_extension_of_sphericallyComplete (p := p) LinearMap.id zero_le_one (by simp)

theorem exists_retraction_of_countable_span (p : Submodule K E) [CompleteSpace p]
    {s : Set E} (hs : s.Countable)
    (hd : Dense ((p ⊔ Submodule.span K s : Submodule K E) : Set E))
    (hD : 1 < D) :
    ∃ g : E →ₗ[K] p, (∀ z : p, g z = z) ∧ ∀ x, ‖g x‖ ≤ D * ‖x‖ := by
  simpa only [mul_one, LinearMap.id_apply] using
    exists_extension_of_countable_span (p := p) LinearMap.id zero_le_one (by simp) hs hd hD

theorem exists_retraction_of_finiteDimensional [CompleteSpace K] [IsUltrametricDist K]
    [FiniteDimensional K E] (p : Submodule K E) (hD : 1 < D) :
    ∃ g : E →ₗ[K] p, (∀ z : p, g z = z) ∧ ∀ x, ‖g x‖ ≤ D * ‖x‖ := by
  have := finiteDimensional_complete K p
  exact exists_retraction_of_countable_span p (Set.countable_range (finBasis K E))
    (by rw [Basis.span_eq, sup_top_eq]; exact dense_univ) hD

omit [CompleteSpace F] [IsUltrametricDist F] in
theorem exists_extension_of_finiteDimensional [CompleteSpace K] [IsUltrametricDist K]
    [FiniteDimensional K E] (f : p →ₗ[K] F)
    (hC : 0 ≤ C) (hf : ∀ z, ‖f z‖ ≤ C * ‖z‖)
    (hD : 1 < D) :
    ∃ g : E →ₗ[K] F, (∀ z : p, g z = f z) ∧ ∀ x, ‖g x‖ ≤ (D * C) * ‖x‖ := by
  obtain ⟨π, hπ, hπ'⟩ := exists_retraction_of_finiteDimensional p hD
  refine ⟨f.comp π, fun z => congrArg f (hπ z), fun x => (hf _).trans ?_⟩
  rw [mul_comm D, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hπ' x) hC

end Extension

section Factor

variable {K E F V : Type*} [NormedField K]
  [SeminormedAddCommGroup E] [NormedSpace K E] [IsUltrametricDist E]
  [NormedAddCommGroup F] [NormedSpace K F] [IsUltrametricDist F]
  [AddCommGroup V] [Module K V]
  {C D : ℝ}

omit [IsUltrametricDist E] [IsUltrametricDist F] in
private lemma factor_range (e : V →ₗ[K] E) (f : V →ₗ[K] F)
    (hf : ∀ z, ‖f z‖ ≤ C * ‖e z‖) :
    ∃ g : e.range →ₗ[K] F, (∀ z, g (e.rangeRestrict z) = f z) ∧ ∀ x, ‖g x‖ ≤ C * ‖x‖ := by
  obtain ⟨s, hs⟩ := e.rangeRestrict.exists_rightInverse_of_surjective (by simp)
  have he (x : e.range) : e (s x) = x :=
    congrArg Subtype.val (LinearMap.congr_fun hs x)
  refine ⟨f.comp s, fun z => ?_, fun x => (hf _).trans ?_⟩
  · rw [LinearMap.comp_apply, ← sub_eq_zero, ← norm_le_zero_iff, ← map_sub]
    refine (hf _).trans ?_
    rw [map_sub, he, LinearMap.codRestrict_apply, sub_self, norm_zero, mul_zero]
  · rw [he]
    exact le_rfl

theorem exists_factor_of_sphericallyComplete [SphericallyComplete F] (e : V →ₗ[K] E) (f : V →ₗ[K] F)
    (hC : 0 ≤ C) (hf : ∀ z, ‖f z‖ ≤ C * ‖e z‖) :
    ∃ g : E →ₗ[K] F, (∀ z, g (e z) = f z) ∧ ∀ x, ‖g x‖ ≤ C * ‖x‖ := by
  obtain ⟨g, hg, hg'⟩ := factor_range e f hf
  obtain ⟨k, hk, hk'⟩ := exists_extension_of_sphericallyComplete g hC hg'
  exact ⟨k, fun z => (hk (e.rangeRestrict z)).trans (hg z), hk'⟩

theorem exists_factor_of_countable_span [CompleteSpace F] (e : V →ₗ[K] E) (f : V →ₗ[K] F)
    (hC : 0 ≤ C) (hf : ∀ z, ‖f z‖ ≤ C * ‖e z‖)
    {s : Set E} (hs : s.Countable)
    (hd : Dense ((e.range ⊔ Submodule.span K s : Submodule K E) : Set E))
    (hD : 1 < D) :
    ∃ g : E →ₗ[K] F, (∀ z, g (e z) = f z) ∧ ∀ x, ‖g x‖ ≤ (D * C) * ‖x‖ := by
  obtain ⟨g, hg, hg'⟩ := factor_range e f hf
  obtain ⟨k, hk, hk'⟩ := exists_extension_of_countable_span g hC hg' hs hd hD
  exact ⟨k, fun z => (hk (e.rangeRestrict z)).trans (hg z), hk'⟩

omit [IsUltrametricDist F] in
theorem exists_factor_of_finiteDimensional [CompleteSpace K] [IsUltrametricDist K] [FiniteDimensional K E]
    (e : V →ₗ[K] E) (f : V →ₗ[K] F)
    (hC : 0 ≤ C) (hf : ∀ z, ‖f z‖ ≤ C * ‖e z‖)
    (hD : 1 < D) :
    ∃ g : E →ₗ[K] F, (∀ z, g (e z) = f z) ∧ ∀ x, ‖g x‖ ≤ (D * C) * ‖x‖ := by
  obtain ⟨g, hg, hg'⟩ := factor_range e f hf
  obtain ⟨k, hk, hk'⟩ := exists_extension_of_finiteDimensional g hC hg' hD
  exact ⟨k, fun z => (hk (e.rangeRestrict z)).trans (hg z), hk'⟩

variable {ι : Type*} {v : ι → E} {d : ℝ}

lemma NearOrthogonal.exists_map_of_sphericallyComplete [SphericallyComplete F]
    (hv : NearOrthogonal K C v) (w : ι → F)
    (hd : 0 ≤ d) (hw : ∀ i, ‖w i‖ ≤ d * ‖v i‖) :
    ∃ g : E →ₗ[K] F, (∀ i, g (v i) = w i) ∧ ∀ x, ‖g x‖ ≤ d * C * ‖x‖ := by
  obtain ⟨g, hg, hg'⟩ := exists_factor_of_sphericallyComplete _ _
    (mul_nonneg hd hv.nonneg) (hv.norm_linearCombination_le hd hw)
  exact ⟨g, fun i => by simpa using hg (Finsupp.single i 1), hg'⟩

lemma NearOrthogonal.exists_map_of_finiteDimensional
    [CompleteSpace K] [IsUltrametricDist K] [FiniteDimensional K E]
    (hv : NearOrthogonal K C v) (w : ι → F)
    (hd : 0 ≤ d) (hw : ∀ i, ‖w i‖ ≤ d * ‖v i‖) (hD : 1 < D) :
    ∃ g : E →ₗ[K] F, (∀ i, g (v i) = w i) ∧ ∀ x, ‖g x‖ ≤ D * (d * C) * ‖x‖ := by
  obtain ⟨g, hg, hg'⟩ := exists_factor_of_finiteDimensional _ _
    (mul_nonneg hd hv.nonneg) (hv.norm_linearCombination_le hd hw) hD
  exact ⟨g, fun i => by simpa using hg (Finsupp.single i 1), hg'⟩

variable (K)

lemma exists_map_singleton_of_sphericallyComplete [SphericallyComplete F] (x : E) (y : F)
    (hd : 0 ≤ d) (hy : ‖y‖ ≤ d * ‖x‖) :
    ∃ g : E →ₗ[K] F, g x = y ∧ ∀ z, ‖g z‖ ≤ d * ‖z‖ := by
  have h : NearOrthogonal K 1 (fun _ : Unit => x) := .subsingleton
  obtain ⟨g, hg, hg'⟩ := h.exists_map_of_sphericallyComplete (fun _ => y) hd (fun _ => hy)
  rw [mul_one] at hg'
  exact ⟨g, hg (), hg'⟩

lemma exists_map_singleton_of_finiteDimensional
    [CompleteSpace K] [IsUltrametricDist K] [FiniteDimensional K E]
    (x : E) (y : F) (hd : 0 ≤ d) (hy : ‖y‖ ≤ d * ‖x‖) (hD : 1 < D) :
    ∃ g : E →ₗ[K] F, g x = y ∧ ∀ z, ‖g z‖ ≤ D * d * ‖z‖ := by
  have h : NearOrthogonal K 1 (fun _ : Unit => x) := .subsingleton
  obtain ⟨g, hg, hg'⟩ := h.exists_map_of_finiteDimensional (fun _ => y) hd (fun _ => hy) hD
  rw [mul_one] at hg'
  exact ⟨g, hg (), hg'⟩

end Factor

variable {K M : Type*} [NormedField K]
  [SeminormedAddCommGroup M] [Module K M] [IsBoundedSMul K M]
  [IsUltrametricDist M]

private theorem exists_map_annihilating_vector (S : Submodule K M) {ι : Type*} (s : Finset ι) (x : ι → M)
    (h : ¬ ∀ i ∈ s, x i ∈ S) :
    ∃ j ∈ s, ∃ p : M →ₗ[K] M,
      (∀ y ∈ S, p y = y) ∧ p (x j) = 0 ∧ ∀ i ∈ s, ‖p (x i)‖ ≤ ‖x i‖ := by
  let : NormedSpace K M := { norm_smul_le := norm_smul_le }
  classical
  obtain ⟨k, hk, hnk⟩ : ∃ k ∈ s, x k ∉ S := by simpa using h
  obtain ⟨f, hn, hf⟩ := Submodule.exists_le_ker_of_notMem hnk
  obtain ⟨j, hj, hm⟩ := (s.filter (fun i => f (x i) ≠ 0)).exists_min_image
    (fun i => ‖x i‖ / ‖f (x i)‖) ⟨k, Finset.mem_filter.mpr ⟨hk, hn⟩⟩
  obtain ⟨hj, hnj⟩ := Finset.mem_filter.mp hj
  let v := (f (x j))⁻¹ • x j
  refine ⟨j, hj, LinearMap.id - f.smulRight v, ?_, ?_, ?_⟩
  · intro y hy
    have zero : f y = 0 := hf hy
    change y - f y • v = y
    simp [zero]
  · change x j - f (x j) • v = 0
    simp [v, smul_smul, hnj]
  · intro i hi
    change ‖x i - f (x i) • v‖ ≤ ‖x i‖
    rw [sub_eq_add_neg]
    refine (norm_add_le_max ..).trans (max_le le_rfl ?_)
    rw [norm_neg, norm_smul]
    by_cases hni : f (x i) = 0
    · simpa only [hni, norm_zero, zero_mul] using norm_nonneg (x i)
    apply (le_div_iff₀' (norm_pos_iff.mpr hni)).mp
    simpa only [v, norm_smul, norm_inv, div_eq_inv_mul] using
      hm i (Finset.mem_filter.mpr ⟨hi, hni⟩)

theorem exists_projection_on_finset (S : Submodule K M) {ι : Type*} (s : Finset ι) (x : ι → M) :
    ∃ p : M →ₗ[K] S,
      (∀ y : S, p y = y) ∧ ∀ i ∈ s, ‖p (x i)‖ ≤ ‖x i‖ := by
  classical
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    by_cases h : ∀ i ∈ s, x i ∈ S
    · obtain ⟨p, hp⟩ := (LinearMap.id : S →ₗ[K] S).exists_extend
      have hp' (y : S) : p y = y := LinearMap.congr_fun hp y
      refine ⟨p, hp', fun i hi => ?_⟩
      let yi : S := ⟨x i, h i hi⟩
      change ‖p yi‖ ≤ ‖yi‖
      rw [hp']
    · obtain ⟨j, hj, f, hs, hz, hf⟩ := exists_map_annihilating_vector S s x h
      obtain ⟨p, hp, hle⟩ := ih _ (Finset.erase_ssubset hj) (fun i => f (x i))
      refine ⟨p ∘ₗ f, fun y => ?_, fun i hi => ?_⟩
      · rw [LinearMap.comp_apply, hs y y.property, hp]
      · rw [LinearMap.comp_apply]
        by_cases hij : i = j
        · rw [hij, hz, map_zero, norm_zero]
          exact norm_nonneg _
        · exact (hle i (Finset.mem_erase.mpr ⟨hij, hi⟩)).trans (hf i hi)

variable {X : Type*} [SeminormedAddCommGroup X] [Module K X]

theorem exists_retraction_on_finset (f : X →ₗ[K] M) (hf : Function.Injective f)
    {ι : Type*} (s : Finset ι) (m : ι → M) :
    ∃ p : M →ₗ[K] X, p ∘ₗ f = LinearMap.id ∧ ∀ i ∈ s, ‖f (p (m i))‖ ≤ ‖m i‖ := by
  obtain ⟨p, hp, hle⟩ := exists_projection_on_finset (LinearMap.range f) s m
  let e := LinearEquiv.ofInjective f hf
  refine ⟨e.symm.toLinearMap ∘ₗ p, LinearMap.ext fun x => ?_, fun i hi => ?_⟩
  · change e.symm (p (e x)) = x
    rw [hp, e.symm_apply_apply]
  · change ‖e (e.symm (p (m i)))‖ ≤ _
    rw [e.apply_symm_apply]
    exact hle i hi

end OAI.Analysis.Nonarchimedean.NormedSpace
end


-- === MODULE OAI.Analysis.Nonarchimedean.PotentArc ===
section

section

open Filter PowerSeries
open scoped Topology

namespace OAI.Analysis.Nonarchimedean

public def SpecializesPolynomialNorms (E Ω : Type*) [NormedField E] [NormedField Ω] [Algebra E Ω] : Prop :=
  ∀ (σ : Type) [Finite σ] (z : σ → Ω),
    (fun P : MvPolynomial σ E => ‖MvPolynomial.aeval z P‖) ∈
      closure (Set.range fun y : σ → E => fun P => ‖MvPolynomial.aeval y P‖)

public structure IsPotentArc {E Ω : Type*} [NormedField E] [NormedField Ω] [Algebra E Ω]
    (r : ℝ) (a : E →+* PowerSeries Ω) : Prop where
  radius_pos : 0 < r
  constantCoeff_eq : ∀ f, constantCoeff (a f) = algebraMap E Ω f
  weight_le : ∀ f n, ‖coeff n (a f)‖ * r ^ n ≤ ‖f‖
  weight_tendsto : ∀ f, Tendsto (fun n => ‖coeff n (a f)‖ * r ^ n) atTop (𝓝 0)
  exists_displacement_gt : ∀ c : ℝ, c < 1 → ∃ f n, n ≠ 0 ∧ c * ‖f‖ < ‖coeff n (a f)‖ * r ^ n

universe u

public def HasPotentExtension (E : Type u) [NormedField E] : Prop :=
  ∃ (Ω : Type u) (_ : NormedField Ω) (_ : IsUltrametricDist Ω) (_ : NormedAlgebra E Ω),
    SpecializesPolynomialNorms E Ω ∧ ∃ (r : ℝ) (a : E →+* PowerSeries Ω), IsPotentArc r a

theorem specializesPolynomialNorms_self (E : Type*) [NormedField E] :
    SpecializesPolynomialNorms E E :=
  fun _ _ z => subset_closure ⟨z, rfl⟩

end OAI.Analysis.Nonarchimedean
end


-- === MODULE OAI.Analysis.Nonarchimedean.ContractiveHom ===
section

section
noncomputable section

namespace OAI.Analysis.Nonarchimedean

public structure ContractiveHom (R S : Type*) [SeminormedRing R] [SeminormedRing S]
    extends R →+* S where
  norm_le' : ∀ x : R, ‖toRingHom x‖ ≤ ‖x‖

variable {R S T U : Type*} [SeminormedRing R] [SeminormedRing S] [SeminormedRing T] [SeminormedRing U]

namespace ContractiveHom

public instance : FunLike (ContractiveHom R S) R S where
  coe f := f.toRingHom
  coe_injective := by
    rintro ⟨f, _⟩ ⟨g, _⟩ h
    obtain rfl : f = g := DFunLike.coe_injective h
    rfl

public instance : RingHomClass (ContractiveHom R S) R S where
  map_mul f := map_mul f.toRingHom
  map_one f := map_one f.toRingHom
  map_add f := map_add f.toRingHom
  map_zero f := map_zero f.toRingHom

theorem ext {f g : ContractiveHom R S} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h

theorem norm_le (f : ContractiveHom R S) (x : R) : ‖f x‖ ≤ ‖x‖ := f.norm_le' x

theorem dist_le (f : ContractiveHom R S) (x y : R) : dist (f x) (f y) ≤ dist x y := by
  simpa only [dist_eq_norm_sub, ← map_sub] using f.norm_le (x - y)

theorem lipschitz (f : ContractiveHom R S) : LipschitzWith 1 f :=
  LipschitzWith.mk_one f.dist_le

protected theorem continuous (f : ContractiveHom R S) : Continuous f := f.lipschitz.continuous

public instance : ContinuousMapClass (ContractiveHom R S) R S where
  map_continuous f := f.continuous

public def Simps.apply (f : ContractiveHom R S) : R → S := f

initialize_simps_projections ContractiveHom (toFun → apply)

@[simp] theorem coe_toRingHom (f : ContractiveHom R S) : ⇑f.toRingHom = f := rfl

@[simp] theorem toRingHom_inj (f g : ContractiveHom R S) : f.toRingHom = g.toRingHom ↔ f = g :=
  ⟨fun h => ext (DFunLike.congr_fun (F := R →+* S) h), fun h => h ▸ rfl⟩

@[simp] theorem coe_ringHom (f : ContractiveHom R S) : (f : R →+* S) = f.toRingHom := rfl

@[simp] theorem coe_mk (f : R →+* S) (h) : ⇑(⟨f, h⟩ : ContractiveHom R S) = f := rfl

protected theorem map_one (f : ContractiveHom R S) : f 1 = 1 := map_one f
protected theorem map_mul (f : ContractiveHom R S) (x y : R) : f (x * y) = f x * f y := map_mul ..
protected theorem map_zero (f : ContractiveHom R S) : f 0 = 0 := map_zero f
protected theorem map_add (f : ContractiveHom R S) (x y : R) : f (x + y) = f x + f y := map_add ..
protected theorem map_neg (f : ContractiveHom R S) (x : R) : f (-x) = - f x := map_neg ..
protected theorem map_sub (f : ContractiveHom R S) (x y : R) : f (x - y) = f x - f y := map_sub ..
protected theorem map_pow (f : ContractiveHom R S) (x : R) (n : ℕ) : f (x ^ n) = f x ^ n := map_pow ..

protected def id (R : Type*) [SeminormedRing R] : ContractiveHom R R :=
  ⟨.id _, fun _ => le_rfl⟩

public def comp (g : ContractiveHom S T) (f : ContractiveHom R S) : ContractiveHom R T :=
  ⟨g.toRingHom.comp f.toRingHom, fun x => (g.norm_le _).trans (f.norm_le x)⟩

@[simp] theorem id_apply (x : R) : ContractiveHom.id R x = x := rfl

@[simp] theorem comp_apply (g : ContractiveHom S T) (f : ContractiveHom R S) (x : R) :
    g.comp f x = g (f x) := rfl

@[simp] theorem comp_id (f : ContractiveHom R S) : f.comp (.id R) = f := rfl

@[simp] theorem id_comp (f : ContractiveHom R S) : (ContractiveHom.id S).comp f = f := rfl

theorem comp_assoc (h : ContractiveHom T U) (g : ContractiveHom S T) (f : ContractiveHom R S) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

public def ofIsometry (f : R →+* S) (h : Isometry f) : ContractiveHom R S :=
  ⟨f, fun x => le_of_eq (by simpa using h.dist_eq x 0)⟩

@[simp] theorem coe_ofIsometry (f : R →+* S) (h : Isometry f) :
    ⇑(ofIsometry f h) = f := rfl

public def subtype {s : Type*} [SetLike s R] [SubringClass s R] (S : s) : ContractiveHom S R :=
  ⟨SubringClass.subtype S, fun _ => le_rfl⟩

@[simp] theorem subtype_apply {s : Type*} [SetLike s R] [SubringClass s R]
    (S : s) (x : S) : subtype S x = x := rfl

public def codRestrict {s : Type*} [SetLike s S] [SubringClass s S]
    (f : ContractiveHom R S) (T : s) (h : ∀ x, f x ∈ T) : ContractiveHom R T :=
  ⟨f.toRingHom.codRestrict T h, fun x => f.norm_le x⟩

@[simp] theorem codRestrict_apply {s : Type*} [SetLike s S] [SubringClass s S]
    (f : ContractiveHom R S) (T : s) (h : ∀ x, f x ∈ T) (x : R) :
    (f.codRestrict T h x : S) = f x := rfl

variable {K A : Type*} [NormedField K] [SeminormedCommRing A]

public abbrev toNormedAlgebra (f : ContractiveHom K A) : NormedAlgebra K A where
  toAlgebra := f.toRingHom.toAlgebra
  norm_smul_le k x := (norm_mul_le (f k) x).trans
    (mul_le_mul_of_nonneg_right (f.norm_le k) (norm_nonneg x))

theorem isometry [NormOneClass S] (f : ContractiveHom K S) : Isometry f := by
  refine (AddMonoidHomClass.isometry_iff_norm f).mpr fun x => ?_
  refine le_antisymm (f.norm_le x) ?_
  by_cases hx : x = 0
  · simp [hx]
  · have h := (norm_mul_le (f x) (f x⁻¹)).trans
      (mul_le_mul_of_nonneg_left (f.norm_le x⁻¹) (norm_nonneg _))
    rw [← map_mul, mul_inv_cancel₀ hx, map_one, norm_one, norm_inv, ← div_eq_mul_inv] at h
    exact (one_le_div (norm_pos_iff.mpr hx)).mp h

theorem norm_map [NormOneClass S] (f : ContractiveHom K S) (x : K) : ‖f x‖ = ‖x‖ := by
  simpa using f.isometry.dist_eq x 0

theorem injective [NormOneClass S] (f : ContractiveHom K S) : Function.Injective f :=
  f.isometry.injective

protected def algebraMap (K S : Type*) [NormedField K] [SeminormedRing S]
    [NormedAlgebra K S] [NormOneLeOne S] : ContractiveHom K S :=
  ⟨algebraMap K S, fun x => by
    rw [norm_algebraMap]
    exact mul_le_of_le_one_right (norm_nonneg x) norm_one_le⟩

@[simp] theorem algebraMap_apply [NormedAlgebra K S] [NormOneLeOne S] (x : K) :
    ContractiveHom.algebraMap K S x = algebraMap K S x := rfl

end ContractiveHom

end OAI.Analysis.Nonarchimedean
end


-- === MODULE OAI.Analysis.Nonarchimedean.IsometricRingEquiv ===
section

section
noncomputable section

namespace OAI.Analysis.Nonarchimedean

public structure IsometricRingEquiv (R S : Type*) [SeminormedRing R] [SeminormedRing S]
    extends R ≃+* S where
  norm_map' : ∀ x : R, ‖toRingEquiv x‖ = ‖x‖

variable {R S T U : Type*} [SeminormedRing R] [SeminormedRing S] [SeminormedRing T] [SeminormedRing U]

namespace IsometricRingEquiv

public instance : EquivLike (IsometricRingEquiv R S) R S where
  coe e := e.toRingEquiv
  inv e := e.toRingEquiv.symm
  left_inv e := e.toRingEquiv.left_inv
  right_inv e := e.toRingEquiv.right_inv
  coe_injective' := by
    rintro ⟨e, _⟩ ⟨e', _⟩ h _
    obtain rfl : e = e' := DFunLike.coe_injective h
    rfl

public instance : RingEquivClass (IsometricRingEquiv R S) R S where
  map_mul f := map_mul f.toRingEquiv
  map_add f := map_add f.toRingEquiv

theorem ext {f g : IsometricRingEquiv R S} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h

@[simp] theorem coe_toRingEquiv (e : IsometricRingEquiv R S) : ⇑e.toRingEquiv = e := rfl

@[simp] theorem coe_mk (f : R ≃+* S) (h) : ⇑(⟨f, h⟩ : IsometricRingEquiv R S) = f := rfl

@[simp] theorem norm_map (e : IsometricRingEquiv R S) (x : R) : ‖e x‖ = ‖x‖ := e.norm_map' x

theorem isometry (e : IsometricRingEquiv R S) : Isometry e :=
  (AddMonoidHomClass.isometry_iff_norm e).mpr e.norm_map

protected theorem continuous (e : IsometricRingEquiv R S) : Continuous e := e.isometry.continuous

public instance : ContinuousMapClass (IsometricRingEquiv R S) R S where
  map_continuous f := f.continuous

protected theorem bijective (e : IsometricRingEquiv R S) : Function.Bijective e := e.toRingEquiv.bijective

protected theorem injective (e : IsometricRingEquiv R S) : Function.Injective e := e.bijective.1

protected theorem surjective (e : IsometricRingEquiv R S) : Function.Surjective e := e.bijective.2

protected theorem map_one (f : IsometricRingEquiv R S) : f 1 = 1 := map_one f
protected theorem map_mul (f : IsometricRingEquiv R S) (x y : R) : f (x * y) = f x * f y := map_mul ..
protected theorem map_zero (f : IsometricRingEquiv R S) : f 0 = 0 := map_zero f
protected theorem map_add (f : IsometricRingEquiv R S) (x y : R) : f (x + y) = f x + f y := map_add ..
protected theorem map_neg (f : IsometricRingEquiv R S) (x : R) : f (-x) = - f x := map_neg ..
protected theorem map_sub (f : IsometricRingEquiv R S) (x y : R) : f (x - y) = f x - f y := map_sub ..
protected theorem map_pow (f : IsometricRingEquiv R S) (x : R) (n : ℕ) : f (x ^ n) = f x ^ n := map_pow ..

public def hom (e : IsometricRingEquiv R S) : ContractiveHom R S :=
  ⟨e.toRingEquiv.toRingHom, fun x => (e.norm_map x).le⟩

@[simp] theorem coe_hom (e : IsometricRingEquiv R S) : ⇑e.hom = e := rfl

protected def refl (R : Type*) [SeminormedRing R] : IsometricRingEquiv R R :=
  ⟨.refl _, fun _ => rfl⟩

public def symm (e : IsometricRingEquiv R S) : IsometricRingEquiv S R :=
  ⟨e.toRingEquiv.symm, fun y => by
    rw [← e.norm_map]
    exact congrArg norm (e.toRingEquiv.apply_symm_apply y)⟩

public def trans (e : IsometricRingEquiv R S) (g : IsometricRingEquiv S T) : IsometricRingEquiv R T :=
  ⟨e.toRingEquiv.trans g.toRingEquiv, fun x => (g.norm_map _).trans (e.norm_map x)⟩

@[simp] theorem refl_apply (x : R) : (IsometricRingEquiv.refl R) x = x := rfl

@[simp] theorem trans_apply (e : IsometricRingEquiv R S) (g : IsometricRingEquiv S T) (x : R) :
    (e.trans g) x = g (e x) := rfl

@[simp] theorem apply_symm_apply (e : IsometricRingEquiv R S) (y : S) : e (e.symm y) = y :=
  e.right_inv y

@[simp] theorem symm_apply_apply (e : IsometricRingEquiv R S) (x : R) : e.symm (e x) = x :=
  e.left_inv x

@[simp] theorem symm_symm (e : IsometricRingEquiv R S) : e.symm.symm = e := rfl

@[simp] theorem refl_symm : (IsometricRingEquiv.refl R).symm = .refl R := rfl

@[simp] theorem symm_trans (e : IsometricRingEquiv R S) (g : IsometricRingEquiv S T) :
    (e.trans g).symm = g.symm.trans e.symm := rfl

@[simp] theorem hom_refl : (IsometricRingEquiv.refl R).hom = .id R := rfl

@[simp] theorem hom_trans (e : IsometricRingEquiv R S) (g : IsometricRingEquiv S T) :
    (e.trans g).hom = g.hom.comp e.hom := rfl

@[simp] theorem symm_comp_self (e : IsometricRingEquiv R S) : e.symm.hom.comp e.hom = .id R :=
  ContractiveHom.ext e.symm_apply_apply

@[simp] theorem self_comp_symm (e : IsometricRingEquiv R S) : e.hom.comp e.symm.hom = .id S :=
  ContractiveHom.ext e.apply_symm_apply

public def Simps.apply (e : IsometricRingEquiv R S) : R → S := e

public def Simps.symm_apply (e : IsometricRingEquiv R S) : S → R := e.symm

initialize_simps_projections IsometricRingEquiv (toFun → apply, invFun → symm_apply)

public def ofHomInv (f : ContractiveHom R S) (g : ContractiveHom S R)
    (h : g.comp f = .id R) (h' : f.comp g = .id S) : IsometricRingEquiv R S where
  toFun := f
  invFun := g
  left_inv x := DFunLike.congr_fun h x
  right_inv y := DFunLike.congr_fun h' y
  map_mul' := f.map_mul
  map_add' := f.map_add
  norm_map' x := (f.norm_le x).antisymm
    (calc
      ‖x‖ = ‖(g.comp f) x‖ := by rw [h, ContractiveHom.id_apply]
      _ ≤ ‖f x‖ := g.norm_le (f x))

@[simp] theorem coe_ofHomInv (f : ContractiveHom R S) (g : ContractiveHom S R) (h h') :
    ⇑(ofHomInv f g h h') = f := rfl

@[simp] theorem ofHomInv_symm (f : ContractiveHom R S) (g : ContractiveHom S R) (h h') :
    (ofHomInv f g h h').symm = ofHomInv g f h' h := rfl

@[simp] theorem ofHomInv_hom (f : ContractiveHom R S) (g : ContractiveHom S R) (h h') :
    (ofHomInv f g h h').hom = f := rfl

public def ofBijective (f : ContractiveHom R S) (hf : Function.Bijective f) (hi : Isometry f) : IsometricRingEquiv R S :=
  ⟨.ofBijective f hf, (AddMonoidHomClass.isometry_iff_norm f).mp hi⟩

@[simp] theorem coe_ofBijective (f : ContractiveHom R S) (hf hi) : ⇑(ofBijective f hf hi) = f := rfl

@[simp] theorem ofBijective_hom (f : ContractiveHom R S) (hf hi) : (ofBijective f hf hi).hom = f := rfl

end IsometricRingEquiv

end OAI.Analysis.Nonarchimedean
end


-- === MODULE OAI.Analysis.Nonarchimedean.UnitBall ===
section

section
noncomputable section

namespace OAI.Analysis.Nonarchimedean

variable (A : Type*) [SeminormedCommRing A] [IsUltrametricDist A] [NormOneLeOne A]

public structure UnitBall (A : Type*) [SeminormedCommRing A] [IsUltrametricDist A] [NormOneLeOne A] where
  
  val : A
  norm_le : ‖val‖ ≤ 1

variable {A}
variable {B C : Type*}
  [SeminormedCommRing B] [IsUltrametricDist B] [NormOneLeOne B]
  [SeminormedCommRing C] [IsUltrametricDist C] [NormOneLeOne C]
variable {S : Type*} [Semiring S]

namespace UnitBall

open IsUltrametricDist

public instance : CoeOut (UnitBall A) A := ⟨val⟩

theorem ext {x y : UnitBall A} (h : (x : A) = (y : A)) : x = y := by
  cases x
  cases y
  cases h
  rfl

theorem coe_injective : Function.Injective ((↑) : UnitBall A → A) := fun _ _ => ext

@[simp] theorem coe_inj {x y : UnitBall A} : (x : A) = (y : A) ↔ x = y :=
  coe_injective.eq_iff

@[simp] theorem coe_mk (x : A) (h) : (UnitBall.mk x h : A) = x := rfl

@[simp] theorem mk_coe (x : UnitBall A) : UnitBall.mk (x : A) x.norm_le = x := rfl

public instance : CanLift A (UnitBall A) (↑) (‖·‖ ≤ 1) where
  prf x h := ⟨⟨x, h⟩, rfl⟩

variable (A)

public def subring : Subring A where
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := by change ‖(0 : A)‖ ≤ 1; simp
  one_mem' := norm_one_le
  add_mem' hx hy := (norm_add_le_max _ _).trans <| max_le hx hy
  neg_mem' {x} hx := (norm_neg x).le.trans hx
  mul_mem' hx hy := (norm_mul_le _ _).trans <| (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy

variable {A}

theorem mem_subring {x : A} : x ∈ subring A ↔ ‖x‖ ≤ 1 := Iff.rfl

theorem mem (x : UnitBall A) : (x : A) ∈ subring A := x.norm_le

public instance : CommRing (UnitBall A) := fast_instance% by
  letI : Zero (UnitBall A) := ⟨⟨_, mem_subring.mp ((subring A).zero_mem)⟩⟩
  letI : One (UnitBall A) := ⟨⟨_, mem_subring.mp ((subring A).one_mem)⟩⟩
  letI : Neg (UnitBall A) := ⟨fun x => ⟨_, mem_subring.mp ((subring A).neg_mem x.mem)⟩⟩
  letI : Add (UnitBall A) := ⟨fun x y => ⟨_, mem_subring.mp ((subring A).add_mem x.mem y.mem)⟩⟩
  letI : Sub (UnitBall A) := ⟨fun x y => ⟨_, mem_subring.mp ((subring A).sub_mem x.mem y.mem)⟩⟩
  letI : Mul (UnitBall A) := ⟨fun x y => ⟨_, mem_subring.mp ((subring A).mul_mem x.mem y.mem)⟩⟩
  letI : Pow (UnitBall A) ℕ := ⟨fun x n => ⟨_, mem_subring.mp ((subring A).pow_mem x.mem n)⟩⟩
  letI : SMul ℕ (UnitBall A) := ⟨fun n x => ⟨_, mem_subring.mp (nsmul_mem x.mem n)⟩⟩
  letI : SMul ℤ (UnitBall A) := ⟨fun n x => ⟨_, mem_subring.mp (zsmul_mem x.mem n)⟩⟩
  letI : NatCast (UnitBall A) := ⟨fun n => ⟨_, mem_subring.mp (natCast_mem (subring A) n)⟩⟩
  letI : IntCast (UnitBall A) := ⟨fun n => ⟨_, mem_subring.mp (intCast_mem (subring A) n)⟩⟩
  apply coe_injective.commRing val <;> intros <;> rfl

public def coe : UnitBall A →+* A where
  toFun := val
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp] theorem coe_apply (x : UnitBall A) : coe x = (x : A) := rfl

@[simp] theorem coe_zero :
    ((0 : UnitBall A) : A) = 0 := rfl

@[simp] theorem coe_one :
    ((1 : UnitBall A) : A) = 1 := rfl

@[simp] theorem coe_natCast (n : ℕ) :
    ((n : UnitBall A) : A) = n := rfl

@[simp] theorem coe_intCast (n : ℤ) :
    ((n : UnitBall A) : A) = n := rfl

@[simp] theorem coe_ofNat (n : ℕ) [n.AtLeastTwo] :
    ((ofNat(n) : UnitBall A) : A) = ofNat(n) := rfl

@[simp] theorem coe_neg (x : UnitBall A) :
    ↑(-x) = -(x : A) := rfl

@[simp] theorem coe_add (x y : UnitBall A) :
    ↑(x + y) = (x : A) + (y : A) := rfl

@[simp] theorem coe_sub (x y : UnitBall A) :
    ↑(x - y) = (x : A) - (y : A) := rfl

@[simp] theorem coe_mul (x y : UnitBall A) :
    ↑(x * y) = (x : A) * (y : A) := rfl

@[simp] theorem coe_pow (x : UnitBall A) (n : ℕ) :
    ↑(x ^ n) = (x : A) ^ n := rfl

@[simp] theorem coe_nsmul (n : ℕ) (x : UnitBall A) :
    ↑(n • x) = n • (x : A) := rfl

@[simp] theorem coe_zsmul (n : ℤ) (x : UnitBall A) :
    ↑(n • x) = n • (x : A) := rfl

@[simp] theorem coe_sum {ι : Type*} (s : Finset ι) (f : ι → UnitBall A) :
    ((∑ i ∈ s, f i) : UnitBall A).val = ∑ i ∈ s, (f i : A) := map_sum coe _ _

@[simp] theorem coe_prod {ι : Type*} (s : Finset ι) (f : ι → UnitBall A) :
    ((∏ i ∈ s, f i) : UnitBall A).val = ∏ i ∈ s, (f i : A) := map_prod coe _ _

public def lift (f : S →+* A) (h : ∀ x, ‖f x‖ ≤ 1) : S →+* UnitBall A where
  toFun x := ⟨f x, h x⟩
  map_one' := ext (map_one f)
  map_zero' := ext (map_zero f)
  map_mul' x y := ext (map_mul f x y)
  map_add' x y := ext (map_add f x y)

@[simp] theorem coe_lift (f : S →+* A) (h) (x) : (lift f h x : A) = f x := rfl

@[simp] theorem coe_comp_lift (f : S →+* A) (h) : coe.comp (lift f h) = f := rfl

theorem hom_ext {f g : S →+* UnitBall A} (h : coe.comp f = coe.comp g) : f = g :=
  RingHom.ext fun x => ext (DFunLike.congr_fun h x)

public def map (f : ContractiveHom A B) : UnitBall A →+* UnitBall B :=
  lift (f.toRingHom.comp coe) fun x => (f.norm_le _).trans x.norm_le

@[simp] theorem coe_map (f : ContractiveHom A B) (x : UnitBall A) :
    (map f x : B) = f x := rfl

theorem map_mk (f : ContractiveHom A B) (x : A) (hx) :
    map f ⟨x, hx⟩ = ⟨f x, (f.norm_le _).trans hx⟩ := rfl

theorem coe_comp_map (f : ContractiveHom A B) :
    coe.comp (map f) = f.toRingHom.comp coe := rfl

@[simp] theorem map_id :
    map (ContractiveHom.id A) = RingHom.id _ := rfl

theorem map_comp (f : ContractiveHom B C) (g : ContractiveHom A B) :
    map (f.comp g) = (map f).comp (map g) := rfl

theorem map_injective {f : ContractiveHom A B} (hf : Function.Injective f) :
    Function.Injective (map f) := fun _ _ h => ext <| hf <| congrArg val h

public def mapEquiv (e : IsometricRingEquiv A B) : UnitBall A ≃+* UnitBall B where
  __ := map e.hom
  invFun := map e.symm.hom
  left_inv x := ext (e.symm_apply_apply x)
  right_inv x := ext (e.apply_symm_apply x)

@[simp] theorem mapEquiv_apply (e : IsometricRingEquiv A B) (x : UnitBall A) :
    mapEquiv e x = map e.hom x := rfl

@[simp] theorem mapEquiv_symm (e : IsometricRingEquiv A B) :
    (mapEquiv e).symm = mapEquiv e.symm := rfl

theorem range_coe : Set.range ((↑) : UnitBall A → A) = {x | ‖x‖ ≤ 1} :=
  Set.ext fun x => ⟨by rintro ⟨x, rfl⟩; exact x.norm_le, fun h => ⟨⟨x, h⟩, rfl⟩⟩

public instance : SeminormedCommRing (UnitBall A) :=
  SeminormedCommRing.induced (UnitBall A) A coe

public instance {R : Type*} [NormedCommRing R] [IsUltrametricDist R] [NormOneLeOne R] :
    NormedCommRing (UnitBall R) :=
  NormedCommRing.induced (UnitBall R) R coe coe_injective

@[simp] theorem norm_eq (x : UnitBall A) : ‖x‖ = ‖(x : A)‖ := rfl

theorem norm_le_one (x : UnitBall A) : ‖x‖ ≤ 1 := x.norm_le

theorem isometry_coe : Isometry ((↑) : UnitBall A → A) := fun _ _ => rfl

theorem dist_eq (x y : UnitBall A) : dist x y = dist (x : A) (y : A) := rfl

theorem continuous_coe : Continuous ((↑) : UnitBall A → A) :=
  isometry_coe.continuous

theorem norm_map_le (f : ContractiveHom A B) (x : UnitBall A) : ‖map f x‖ ≤ ‖x‖ :=
  f.norm_le x

public instance : NormOneLeOne (UnitBall A) := ⟨norm_le_one _⟩

public instance [NormOneClass A] : NormOneClass (UnitBall A) := ⟨norm_one (α := A)⟩

public instance [Nontrivial A] : Nontrivial (UnitBall A) :=
  ⟨0, 1, fun h => zero_ne_one' A (congrArg val h)⟩

public instance : IsUltrametricDist (UnitBall A) where
  dist_triangle_max x y z := IsUltrametricDist.dist_triangle_max (x : A) y z

public instance [CompleteSpace A] : CompleteSpace (UnitBall A) :=
  isometry_coe.isUniformInducing.completeSpace <| by
    rw [range_coe]
    exact (isClosed_le continuous_norm continuous_const).isComplete

end UnitBall

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem UnitBall.isUnit_iff {x : UnitBall K} : IsUnit x ↔ ‖x‖ = 1 := by
  rw [isUnit_iff_exists_inv]
  constructor
  · rintro ⟨y, h⟩
    apply x.norm_le_one.antisymm
    calc
      1 = ‖x * y‖ := by rw [h, norm_one]
      _ ≤ ‖x‖ * ‖y‖ := norm_mul_le x y
      _ ≤ ‖x‖ := mul_le_of_le_one_right (norm_nonneg _) y.norm_le_one
  · intro h
    have hx : ‖(x : K)‖ = 1 := h
    exact ⟨⟨(x : K)⁻¹, by simp [hx]⟩,
      UnitBall.ext (mul_inv_cancel₀ (norm_ne_zero_iff.mp (hx ▸ one_ne_zero)))⟩

variable {R : Type*} [SeminormedCommRing R] [IsUltrametricDist R] [NormOneLeOne R]
  {p : ℕ} [CharP R p]

scoped instance (priority := 500) unitBallCharP : CharP (UnitBall R) p :=
  UnitBall.coe.charP UnitBall.coe_injective p

end OAI.Analysis.Nonarchimedean
end


-- === MODULE OAI.Analysis.Nonarchimedean.Reduction ===
section

section
noncomputable section

namespace OAI.Analysis.Nonarchimedean

variable {A : Type*} [SeminormedCommRing A] [IsUltrametricDist A] [NormOneLeOne A]
variable {B C : Type*}
  [SeminormedCommRing B] [IsUltrametricDist B] [NormOneLeOne B]
  [SeminormedCommRing C] [IsUltrametricDist C] [NormOneLeOne C]
variable {S : Type*} [Semiring S]

variable {r s t : ℝ}

public def Reduction.ideal (r : ℝ) (A : Type*) [SeminormedCommRing A] [IsUltrametricDist A]
    [NormOneLeOne A] : Ideal (UnitBall A) where
  carrier := {x | ‖x‖ < r ∨ x = 0}
  zero_mem' := Or.inr rfl
  add_mem' {x y} hx hy := by
    rcases hx with hx | rfl
    · rcases hy with hy | rfl
      · exact Or.inl ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy))
      · rw [add_zero]
        exact Or.inl hx
    · simpa only [zero_add] using hy
  smul_mem' x y hy := by
    rcases hy with hy | rfl
    · exact Or.inl (((norm_mul_le x y).trans
        (mul_le_of_le_one_left (norm_nonneg _) x.norm_le_one)).trans_lt hy)
    · exact Or.inr (smul_zero _)

public structure Reduction (r : ℝ) (A : Type*) [SeminormedCommRing A] [IsUltrametricDist A]
    [NormOneLeOne A] where
  ofQuot ::
  toQuot : UnitBall A ⧸ Reduction.ideal r A

variable (A) in

public abbrev ResidueRing := Reduction 1 A

namespace Reduction

private def equivQuot (r : ℝ) (A : Type*) [SeminormedCommRing A] [IsUltrametricDist A]
    [NormOneLeOne A] : Reduction r A ≃ UnitBall A ⧸ ideal r A where
  toFun := Reduction.toQuot
  invFun := Reduction.ofQuot
  left_inv _ := rfl
  right_inv _ := rfl

public instance : CommRing (Reduction r A) :=
  letI := (equivQuot r A).commRing
  inferInstance

private def ringEquivQuot (r : ℝ) (A : Type*) [SeminormedCommRing A] [IsUltrametricDist A]
    [NormOneLeOne A] : Reduction r A ≃+* UnitBall A ⧸ ideal r A :=
  { equivQuot r A with map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl }

theorem mem_ideal' {x : UnitBall A} :
    x ∈ ideal r A ↔ ‖x‖ < r ∨ x = 0 := Iff.rfl

theorem mem_ideal (hr : 0 < r) {x : UnitBall A} : x ∈ ideal r A ↔ ‖x‖ < r :=
  mem_ideal'.trans <| or_iff_left_of_imp (by rintro rfl; simpa using hr)

public def mk (r : ℝ) : UnitBall A →+* Reduction r A :=
  (ringEquivQuot r A).symm.toRingHom.comp (Ideal.Quotient.mk (ideal r A))

theorem mk_surjective : Function.Surjective (mk (A := A) r) :=
  (ringEquivQuot r A).symm.surjective.comp Ideal.Quotient.mk_surjective

theorem mk_eq_zero_iff_mem {x : UnitBall A} : mk r x = 0 ↔ x ∈ ideal r A := by
  simp only [mk, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    map_eq_zero_iff _ (ringEquivQuot r A).symm.injective, Ideal.Quotient.eq_zero_iff_mem]

theorem mk_eq_zero' {x : UnitBall A} :
    mk r x = 0 ↔ ‖x‖ < r ∨ x = 0 := mk_eq_zero_iff_mem.trans mem_ideal'

theorem mk_eq_zero (hr : 0 < r) {x : UnitBall A} :
    mk r x = 0 ↔ ‖x‖ < r := mk_eq_zero_iff_mem.trans (mem_ideal hr)

theorem mk_eq_mk' {x y : UnitBall A} :
    mk r x = mk r y ↔ ‖x - y‖ < r ∨ x = y := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero', sub_eq_zero]

theorem mk_eq_mk (hr : 0 < r) {x y : UnitBall A} :
    mk r x = mk r y ↔ ‖x - y‖ < r := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero hr]

theorem mk_eq_zero_of_lt {x : UnitBall A} (h : ‖x‖ < r) :
    mk r x = 0 := mk_eq_zero'.mpr (Or.inl h)

theorem mk_eq_mk_of_lt {x y : UnitBall A} (h : ‖x - y‖ < r) :
    mk r x = mk r y := mk_eq_mk'.mpr (Or.inl h)

theorem induction_on {P : Reduction r A → Prop} (x : Reduction r A)
    (mk : ∀ a, P (mk r a)) : P x := by
  obtain ⟨a, rfl⟩ := mk_surjective x
  exact mk a

theorem forall_mk {P : Reduction r A → Prop} : (∀ x, P x) ↔ ∀ a, P (mk r a) :=
  mk_surjective.forall

public def lift (r : ℝ) (f : UnitBall A →+* S) (h : ∀ x, ‖x‖ < r → f x = 0) :
    Reduction r A →+* S :=
  (Ideal.Quotient.lift (ideal r A) f fun x hx =>
    (mem_ideal'.mp hx).elim (h x) (by rintro rfl; exact map_zero _)).comp (ringEquivQuot r A).toRingHom

@[simp] theorem lift_mk (f : UnitBall A →+* S) (h) (x) :
    lift r f h (mk r x) = f x := by
  simp [lift, mk]

@[simp] theorem lift_comp_mk (f : UnitBall A →+* S) (h) :
    (lift r f h).comp (mk r) = f :=
  RingHom.ext (lift_mk f h)

theorem hom_ext {f g : Reduction r A →+* S} (h : f.comp (mk r) = g.comp (mk r)) : f = g :=
  RingHom.ext <| forall_mk.mpr (DFunLike.congr_fun h)

theorem ext {f g : Reduction r A →+* S} (h : ∀ x, f (mk r x) = g (mk r x)) : f = g :=
  RingHom.ext <| forall_mk.mpr h

public def map (r : ℝ) (f : ContractiveHom A B) : Reduction r A →+* Reduction r B :=
  lift r ((mk r).comp (UnitBall.map f)) fun x hx =>
    mk_eq_zero_of_lt ((UnitBall.norm_map_le f x).trans_lt hx)

@[simp] theorem map_mk (f : ContractiveHom A B) (x) :
    map r f (mk r x) = mk r (UnitBall.map f x) :=
  lift_mk _ _ _

theorem map_comp_mk (f : ContractiveHom A B) :
    (map r f).comp (mk r) = (mk r).comp (UnitBall.map f) :=
  RingHom.ext (map_mk f)

@[simp] theorem map_id : map r (ContractiveHom.id A) = RingHom.id _ :=
  ext fun _ => by rw [map_mk, UnitBall.map_id]; rfl

theorem map_comp (r : ℝ) (f : ContractiveHom B C) (g : ContractiveHom A B) :
    map r (f.comp g) = (map r f).comp (map r g) :=
  ext fun _ => by rw [RingHom.comp_apply, map_mk, map_mk, map_mk, UnitBall.map_comp]; rfl

theorem map_eq_iff (hr : 0 < r) {f g : ContractiveHom A B} :
    map r f = map r g ↔ ∀ x, ‖x‖ ≤ 1 → ‖f x - g x‖ < r := by
  have iff (x : UnitBall A) :
      map r f (mk r x) = map r g (mk r x) ↔ ‖f x - g x‖ < r := by
    rw [map_mk, map_mk]
    exact mk_eq_mk hr
  exact ⟨fun h x hx => (iff ⟨x, hx⟩).mp (by rw [h]),
    fun h => ext fun x => (iff x).mpr (h _ x.norm_le)⟩

public def weaken (h : r ≤ s) : Reduction r A →+* Reduction s A :=
  lift r (mk s) fun _ hx => mk_eq_zero_of_lt (hx.trans_le h)

@[simp] theorem weaken_mk (h : r ≤ s) (x : UnitBall A) :
    weaken h (mk r x) = mk s x :=
  lift_mk _ _ _

@[simp] theorem weaken_comp_mk (h : r ≤ s) :
    (weaken h).comp (mk r) = mk (A := A) s :=
  RingHom.ext (weaken_mk h)

@[simp] theorem weaken_refl : weaken (A := A) (le_refl r) = RingHom.id _ :=
  ext (weaken_mk _)

@[simp] theorem weaken_comp_weaken (h : s ≤ t) (h' : r ≤ s) :
    (weaken h).comp (weaken h') = weaken (A := A) (h'.trans h) := by
  apply ext
  simp

@[simp] theorem weaken_weaken (h : s ≤ t) (h' : r ≤ s) (x : Reduction r A) :
    weaken h (weaken h' x) = weaken (h'.trans h) x :=
  DFunLike.congr_fun (weaken_comp_weaken h h') x

theorem weaken_surjective (h : r ≤ s) : Function.Surjective (weaken (A := A) h) := by
  rintro x
  obtain ⟨x, rfl⟩ := mk_surjective x
  exact ⟨_, weaken_mk h x⟩

theorem weaken_comp_map (h : r ≤ s) (f : ContractiveHom A B) :
    (weaken h).comp (map r f) = (map s f).comp (weaken h) := by
  apply ext
  simp

theorem weaken_map (h : r ≤ s) (f : ContractiveHom A B) (x : Reduction r A) :
    weaken h (map r f x) = map s f (weaken h x) :=
  DFunLike.congr_fun (weaken_comp_map h f) x

theorem map_eq_mono (h : r ≤ s) {f g : ContractiveHom A B} (hfg : map r f = map r g) :
    map s f = map s g := by
  apply RingHom.ext
  intro x
  obtain ⟨x, rfl⟩ := weaken_surjective h x
  rw [← weaken_map, ← weaken_map, hfg]

theorem map_injective (hr : 0 < r) {f : ContractiveHom A B} (hf : Isometry f) :
    Function.Injective (map r f) := by
  intro x y
  obtain ⟨x, rfl⟩ := mk_surjective x
  obtain ⟨y, rfl⟩ := mk_surjective y
  rw [map_mk, map_mk, mk_eq_mk hr, mk_eq_mk hr,
    UnitBall.norm_eq, UnitBall.coe_sub, UnitBall.coe_map, UnitBall.coe_map, ← dist_eq_norm_sub, hf.dist_eq]
  rw [dist_eq_norm_sub]
  exact id

theorem map_surjective {f : ContractiveHom A B} (hf : Function.Surjective (UnitBall.map f)) :
    Function.Surjective (map r f) := by
  intro y
  obtain ⟨y, rfl⟩ := mk_surjective y
  obtain ⟨x, rfl⟩ := hf y
  exact ⟨_, map_mk f x⟩

theorem map_bijective (hr : 0 < r) {f : ContractiveHom A B} (hf : Isometry f)
    (hd : DenseRange f) : Function.Bijective (map r f) := by
  refine ⟨map_injective hr hf, fun y => ?_⟩
  obtain ⟨y, rfl⟩ := mk_surjective y
  obtain ⟨x, hx⟩ := hd.exists_dist_lt (y : B) (lt_min hr one_pos)
  rw [dist_comm, dist_eq_norm_sub, lt_min_iff] at hx
  have hx' : ‖x‖ ≤ 1 := by
    rw [← (AddMonoidHomClass.isometry_iff_norm f).mp hf]
    exact le_trans (by rw [sub_add_cancel]) <|
      (IsUltrametricDist.norm_add_le_max (f x - y) (y : B)).trans (max_le hx.2.le y.norm_le)
  exact ⟨mk r ⟨x, hx'⟩, (map_mk _ _).trans (mk_eq_mk_of_lt hx.1)⟩

public def mapEquiv (r : ℝ) (e : IsometricRingEquiv A B) : Reduction r A ≃+* Reduction r B where
  __ := map r e.hom
  invFun := map r e.symm.hom
  left_inv := by
    change ∀ x, ((map r e.symm.hom).comp (map r e.hom)) x = x
    rw [← map_comp, e.symm_comp_self, map_id]
    intro; rfl
  right_inv := by
    change ∀ x, ((map r e.hom).comp (map r e.symm.hom)) x = x
    rw [← map_comp, e.self_comp_symm, map_id]
    intro; rfl

@[simp] theorem mapEquiv_apply (e : IsometricRingEquiv A B) (x) :
    mapEquiv r e x = map r e.hom x := rfl

@[simp] theorem mapEquiv_symm (e : IsometricRingEquiv A B) :
    (mapEquiv r e).symm = mapEquiv r e.symm := rfl

theorem subsingleton (h : 1 < r) : Subsingleton (Reduction r A) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨x, rfl⟩ := mk_surjective x
  obtain ⟨y, rfl⟩ := mk_surjective y
  exact mk_eq_mk_of_lt ((x - y).norm_le_one.trans_lt h)

theorem nontrivial [NormOneClass A] (h : r ≤ 1) : Nontrivial (Reduction r A) := by
  refine ⟨mk r 1, 0, fun e => ?_⟩
  rcases mk_eq_zero'.mp e with h' | h'
  · exact h.not_gt (by rwa [norm_one] at h')
  · have : (1 : ℝ) = 0 := by simpa using congrArg norm h'
    exact one_ne_zero this

end Reduction

namespace ResidueRing

public abbrev mk : UnitBall A →+* ResidueRing A := Reduction.mk 1

public abbrev map (f : ContractiveHom A B) : ResidueRing A →+* ResidueRing B := Reduction.map 1 f

theorem mk_surjective : Function.Surjective (mk (A := A)) :=
  Reduction.mk_surjective

theorem mk_eq_zero {x : UnitBall A} : mk x = 0 ↔ ‖x‖ < 1 :=
  Reduction.mk_eq_zero one_pos

theorem mk_ne_zero {x : UnitBall A} : mk x ≠ 0 ↔ ‖x‖ = 1 := by
  rw [Ne, mk_eq_zero, not_lt]
  exact ⟨fun h => x.norm_le_one.antisymm h, Eq.ge⟩

theorem mk_eq_mk {x y : UnitBall A} : mk x = mk y ↔ ‖x - y‖ < 1 :=
  Reduction.mk_eq_mk one_pos

theorem map_eq_iff {f g : ContractiveHom A B} :
    map f = map g ↔ ∀ x, ‖x‖ ≤ 1 → ‖f x - g x‖ < 1 :=
  Reduction.map_eq_iff one_pos

public instance [NormOneClass A] : Nontrivial (ResidueRing A) :=
  Reduction.nontrivial le_rfl

end ResidueRing

section Field

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem ResidueRing.isField : IsField (ResidueRing K) where
  exists_pair_ne := exists_pair_ne _
  mul_comm := mul_comm
  mul_inv_cancel {a} ha := by
    obtain ⟨x, rfl⟩ := ResidueRing.mk_surjective a
    exact isUnit_iff_exists_inv.mp ((UnitBall.isUnit_iff.mpr (ResidueRing.mk_ne_zero.mp ha)).map ResidueRing.mk)

public instance : Field (ResidueRing K) := fast_instance% ResidueRing.isField.toField

end Field

variable {R : Type*} [SeminormedCommRing R] [IsUltrametricDist R] [NormOneLeOne R]
  {p : ℕ} [CharP R p]

scoped instance (priority := 500) residueRingCharP [Nontrivial (ResidueRing R)] [Fact p.Prime] :
    CharP (ResidueRing R) p := by
  apply (CharP.charP_iff_prime_eq_zero Fact.out).mpr
  rw [← map_natCast ResidueRing.mk, CharP.cast_eq_zero, map_zero]

end OAI.Analysis.Nonarchimedean
end


-- === MODULE OAI.Analysis.Nonarchimedean.Ultraproduct.Basic ===
section

noncomputable section

open Filter
open scoped Topology

namespace OAI.Analysis.Nonarchimedean

universe u v

section

namespace Ultraproduct

variable {ι : Type*} {R : ι → Type*} {U : Ultrafilter ι} {x y : ∀ i, R i}

public def EventuallyNormBounded [∀ i, Norm (R i)] (U : Ultrafilter ι) (x : ∀ i, R i) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in U, ‖x i‖ ≤ C

namespace EventuallyNormBounded

section Basic

variable [∀ i, SeminormedAddCommGroup (R i)]

lemma congr (hx : EventuallyNormBounded U x) (h : ∀ᶠ i in U, x i = y i) : EventuallyNormBounded U y := by
  obtain ⟨C, hC⟩ := hx
  exact ⟨C, (hC.and h).mono fun i hi => by rw [← hi.2]; exact hi.1⟩

lemma of_tendsto {r : ℝ} (h : Tendsto (fun i => ‖x i‖) U (𝓝 r)) : EventuallyNormBounded U x := by
  obtain ⟨s, hs⟩ := exists_gt r
  exact ⟨s, ((tendsto_order.mp h).2 s hs).mono fun _ => le_of_lt⟩

lemma zero : EventuallyNormBounded U (fun i => (0 : R i)) :=
  ⟨0, Eventually.of_forall fun _ => (norm_zero).le⟩

lemma add (hx : EventuallyNormBounded U x) (hy : EventuallyNormBounded U y) :
    EventuallyNormBounded U (fun i => x i + y i) := by
  obtain ⟨C, hC⟩ := hx
  obtain ⟨D, hD⟩ := hy
  exact ⟨C + D, (hC.and hD).mono fun i hi =>
    (norm_add_le _ _).trans (add_le_add hi.1 hi.2)⟩

lemma neg (hx : EventuallyNormBounded U x) : EventuallyNormBounded U (fun i => -x i) := by
  obtain ⟨C, hC⟩ := hx
  exact ⟨C, hC.mono fun i hi => by rw [norm_neg]; exact hi⟩

lemma sub (hx : EventuallyNormBounded U x) (hy : EventuallyNormBounded U y) :
    EventuallyNormBounded U (fun i => x i - y i) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

lemma tendsto (hx : EventuallyNormBounded U x) :
    Tendsto (fun i => ‖x i‖) U (𝓝 (limUnder U (fun i => ‖x i‖))) := by
  obtain ⟨C, hC⟩ := hx
  obtain ⟨r, -, hr⟩ := isCompact_iff_ultrafilter_le_nhds.mp
    (isCompact_Icc (a := 0) (b := C)) (U.map (fun i => ‖x i‖))
    (le_principal_iff.mpr (mem_map.mpr (hC.mono fun i hi => ⟨norm_nonneg _, hi⟩)))
  exact tendsto_nhds_limUnder ⟨r, hr⟩

end Basic

variable [∀ i, SeminormedRing (R i)]

lemma one [∀ i, NormOneLeOne (R i)] : EventuallyNormBounded U (fun i => (1 : R i)) :=
  ⟨1, Eventually.of_forall fun _ => norm_one_le⟩

lemma mul (hx : EventuallyNormBounded U x) (hy : EventuallyNormBounded U y) :
    EventuallyNormBounded U (fun i => x i * y i) := by
  obtain ⟨C, hC⟩ := hx
  obtain ⟨D, hD⟩ := hy
  exact ⟨C * D, (hC.and hD).mono fun i hi => (norm_mul_le _ _).trans
    (mul_le_mul hi.1 hi.2 (norm_nonneg _) ((norm_nonneg _).trans hi.1))⟩

end EventuallyNormBounded

variable (U R) [∀ i, SeminormedCommRing (R i)] [∀ i, NormOneLeOne (R i)]

public def boundedSubring (U : Ultrafilter ι) (R : ι → Type*)
    [∀ i, SeminormedCommRing (R i)] [∀ i, NormOneLeOne (R i)] : Subring (∀ i, R i) where
  carrier := {x | EventuallyNormBounded U x}
  add_mem' := EventuallyNormBounded.add
  neg_mem' := EventuallyNormBounded.neg
  mul_mem' := EventuallyNormBounded.mul
  zero_mem' := EventuallyNormBounded.zero
  one_mem' := EventuallyNormBounded.one

lemma mem_boundedSubring : x ∈ boundedSubring U R ↔ EventuallyNormBounded U x :=
  Iff.rfl

end Ultraproduct

end

section Quotient

public structure Ultraproduct.NormedQuotient {A : Type v} [CommRing A] (p : A → ℝ) where
  carrier : Type v
  [normedCommRing : NormedCommRing carrier]
  mkHom : A →+* carrier
  surjective : Function.Surjective mkHom
  norm_mk (x : A) : ‖mkHom x‖ = p x

private def normedQuotient {A : Type v} [CommRing A] (p : RingSeminorm A) :
    Ultraproduct.NormedQuotient (A := A) p :=
  letI : SeminormedCommRing A := { p.toSeminormedRing, ‹CommRing A› with }
  { carrier := SeparationQuotient A
    mkHom := SeparationQuotient.mkRingHom
    surjective := SeparationQuotient.surjective_mk
    norm_mk := fun x => SeparationQuotient.norm_mk _ }

variable {ι : Type u} (U : Ultrafilter ι) (R : ι → Type v)
  [∀ i, SeminormedCommRing (R i)] [∀ i, NormOneLeOne (R i)]

private def limitSeminorm : RingSeminorm (Ultraproduct.boundedSubring U R) := by
  have h (x : Ultraproduct.boundedSubring U R) :
      Tendsto (fun i => ‖x.val i‖) U (𝓝 (limUnder U (fun i => ‖x.val i‖))) :=
    Ultraproduct.EventuallyNormBounded.tendsto x.property
  exact {
    toFun := fun x => limUnder U (fun i => ‖x.val i‖)
    map_zero' := tendsto_nhds_unique (h 0)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun _ => norm_zero.symm))
    add_le' := fun x y => le_of_tendsto_of_tendsto' (h (x+y)) ((h x).add (h y)) fun _ =>
      norm_add_le _ _
    neg' := fun x => tendsto_nhds_unique (h (-x))
      ((h x).congr' (Eventually.of_forall fun _ => (norm_neg _).symm))
    mul_le' := fun x y => le_of_tendsto_of_tendsto' (h (x*y)) ((h x).mul (h y)) fun _ =>
      norm_mul_le _ _
  }

public def Ultraproduct.limitQuotient : Ultraproduct.NormedQuotient
    (fun x : Ultraproduct.boundedSubring U R => limUnder U (fun i => ‖x.val i‖)) :=
  normedQuotient (limitSeminorm U R)

public def Ultraproduct : Type (max u v) := (Ultraproduct.limitQuotient U R).carrier

public instance Ultraproduct.instNormedCommRing : NormedCommRing (Ultraproduct U R) :=
  (Ultraproduct.limitQuotient U R).normedCommRing

variable {U R}

public def Ultraproduct.mk : Ultraproduct.boundedSubring U R →+* Ultraproduct U R :=
  (Ultraproduct.limitQuotient U R).mkHom

lemma Ultraproduct.mk_surjective : Function.Surjective (mk (U := U) (R := R)) :=
  (Ultraproduct.limitQuotient U R).surjective

lemma Ultraproduct.norm_mk (x : Ultraproduct.boundedSubring U R) :
    ‖Ultraproduct.mk x‖ = limUnder U (fun i => ‖x.val i‖) :=
  (Ultraproduct.limitQuotient U R).norm_mk x

end Quotient

namespace Ultraproduct

section

section Rep

variable {ι : Type*} {U : Ultrafilter ι} {R : ι → Type*}
  [∀ i, SeminormedCommRing (R i)] [∀ i, NormOneLeOne (R i)]

public def Represents (x : ∀ i, R i) (a : Ultraproduct U R) : Prop :=
  ∃ h : EventuallyNormBounded U x, Ultraproduct.mk ⟨x, h⟩ = a

variable {x y : ∀ i, R i} {a b : Ultraproduct U R}

lemma EventuallyNormBounded.exists_rep (hx : EventuallyNormBounded U x) :
    ∃ a : Ultraproduct U R, Represents x a :=
  ⟨_, hx, rfl⟩

lemma exists_rep (a : Ultraproduct U R) : ∃ x, Represents x a := by
  obtain ⟨⟨x, hx⟩, h⟩ := mk_surjective a
  exact ⟨x, hx, h⟩

public def rep (a : Ultraproduct U R) : ∀ i, R i := (exists_rep a).choose

lemma represents (a : Ultraproduct U R) : Represents a.rep a := (exists_rep a).choose_spec

namespace Represents

lemma mk (x : Ultraproduct.boundedSubring U R) : Represents x.val (Ultraproduct.mk x) :=
  ⟨x.property, rfl⟩

lemma bounded (hx : Represents x a) : EventuallyNormBounded U x := hx.choose

lemma mk_eq (hx : Represents x a) : Ultraproduct.mk ⟨x, hx.bounded⟩ = a := hx.choose_spec

lemma unique (hx : Represents x a) (hy : Represents x b) : a = b :=
  hx.mk_eq.symm.trans hy.mk_eq

private lemma mk_of_eq_val {z : Ultraproduct.boundedSubring U R} (h : x = z.val) :
    Represents x (Ultraproduct.mk z) := h ▸ mk z

lemma zero :
    Represents (U := U) (R := R) (fun _ => 0) 0 := by
  rw [← RingHom.map_zero (Ultraproduct.mk (U := U) (R := R))]
  apply mk_of_eq_val
  rfl

lemma one :
    Represents (U := U) (R := R) (fun _ => 1) 1 := by
  rw [← RingHom.map_one (Ultraproduct.mk (U := U) (R := R))]
  apply mk_of_eq_val
  rfl

lemma natCast (n : ℕ) :
    Represents (U := U) (R := R) (fun i => (n : R i)) (n : Ultraproduct U R) := by
  rw [← map_natCast (Ultraproduct.mk (U := U) (R := R))]
  apply mk_of_eq_val
  rfl

lemma intCast (n : ℤ) :
    Represents (U := U) (R := R) (fun i => (n : R i)) (n : Ultraproduct U R) := by
  rw [← map_intCast (Ultraproduct.mk (U := U) (R := R))]
  apply mk_of_eq_val
  rfl

lemma neg (hx : Represents x a) :
    Represents (fun i => -x i) (-a) := by
  rw [← hx.mk_eq, ← RingHom.map_neg (Ultraproduct.mk (U := U) (R := R))]
  apply mk_of_eq_val
  rfl

lemma pow (hx : Represents x a) (n : ℕ) :
    Represents (fun i => x i ^ n) (a ^ n) := by
  rw [← hx.mk_eq, ← RingHom.map_pow (Ultraproduct.mk (U := U) (R := R))]
  apply mk_of_eq_val
  rfl

lemma add (hx : Represents x a) (hy : Represents y b) :
    Represents (fun i => x i + y i) (a + b) := by
  rw [← hx.mk_eq, ← hy.mk_eq, ← RingHom.map_add (Ultraproduct.mk (U := U) (R := R))]
  apply mk_of_eq_val
  rfl

lemma sub (hx : Represents x a) (hy : Represents y b) :
    Represents (fun i => x i - y i) (a - b) := by
  rw [← hx.mk_eq, ← hy.mk_eq, ← RingHom.map_sub (Ultraproduct.mk (U := U) (R := R))]
  apply mk_of_eq_val
  rfl

lemma mul (hx : Represents x a) (hy : Represents y b) :
    Represents (fun i => x i * y i) (a * b) := by
  rw [← hx.mk_eq, ← hy.mk_eq, ← RingHom.map_mul (Ultraproduct.mk (U := U) (R := R))]
  apply mk_of_eq_val
  rfl

lemma sum {κ : Type*} {s : Finset κ} {x : ∀ i, κ → R i} {a : κ → Ultraproduct U R}
    (h : ∀ j ∈ s, Represents (fun i => x i j) (a j)) :
    Represents (fun i => ∑ j ∈ s, x i j) (∑ j ∈ s, a j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact zero
  | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact (h j (Finset.mem_insert_self ..)).add
        (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

lemma prod {κ : Type*} {s : Finset κ} {x : ∀ i, κ → R i} {a : κ → Ultraproduct U R}
    (h : ∀ j ∈ s, Represents (fun i => x i j) (a j)) :
    Represents (fun i => ∏ j ∈ s, x i j) (∏ j ∈ s, a j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty]
      exact one
  | @insert j s hj ih =>
      simp only [Finset.prod_insert hj]
      exact (h j (Finset.mem_insert_self ..)).mul
        (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

lemma norm (hx : Represents x a) : Tendsto (fun i => ‖x i‖) U (𝓝 ‖a‖) := by
  rw [← hx.mk_eq, Ultraproduct.norm_mk]
  exact hx.bounded.tendsto

lemma dist (hx : Represents x a) (hy : Represents y b) :
    Tendsto (fun i => dist (x i) (y i)) U (𝓝 (dist a b)) := by
  simp only [dist_eq_norm]
  exact (hx.sub hy).norm

lemma of_tendsto_zero (h : Tendsto (fun i => ‖x i‖) U (𝓝 0)) :
    Represents x (0 : Ultraproduct U R) := by
  obtain ⟨a, hx⟩ := (EventuallyNormBounded.of_tendsto h).exists_rep
  have := norm_eq_zero.mp (tendsto_nhds_unique hx.norm h)
  rwa [← this]

lemma iff_tendsto_zero :
    Represents x (0 : Ultraproduct U R) ↔ Tendsto (fun i => ‖x i‖) U (𝓝 0) :=
  ⟨fun h => by simpa only [norm_zero] using h.norm, of_tendsto_zero⟩

lemma iff_dist_tendsto (hx : Represents x a) :
    Represents y a ↔ Tendsto (fun i => Dist.dist (x i) (y i)) U (𝓝 0) := by
  constructor
  · intro h
    simpa only [dist_self] using hx.dist h
  · intro h
    simp only [dist_eq_norm] at h
    simpa only [sub_sub_cancel, sub_zero] using hx.sub (of_tendsto_zero h)

lemma congr (hx : Represents x a) (h : ∀ᶠ i in U, x i = y i) : Represents y a :=
  hx.iff_dist_tendsto.mpr (tendsto_const_nhds.congr' (h.mono fun i hi => by
    dsimp only
    rw [hi, dist_self]))

lemma eq (hx : Represents x a) (hy : Represents y b) (h : ∀ᶠ i in U, x i = y i) : a = b :=
  (hx.congr h).unique hy

lemma norm_le {r : ℝ} (hx : Represents x a) (h : ∀ᶠ i in U, ‖x i‖ ≤ r) : ‖a‖ ≤ r :=
  le_of_tendsto hx.norm h

lemma eventually_norm_lt {r : ℝ} (hx : Represents x a) (h : ‖a‖ < r) :
    ∀ᶠ i in U, ‖x i‖ < r :=
  (tendsto_order.mp hx.norm).2 _ h

lemma eventually_ne_zero (hx : Represents x a) (ha : a ≠ 0) :
    ∀ᶠ i in U, x i ≠ 0 := by
  filter_upwards [(tendsto_order.mp hx.norm).1 _ (norm_pos_iff.mpr ha)] with i hi h
  rw [h, norm_zero] at hi
  exact lt_irrefl _ hi

end Represents

end Rep

variable {ι : Type*} {U : Ultrafilter ι} {R : ι → Type*}
  [∀ i, SeminormedCommRing (R i)] [∀ i, NormOneLeOne (R i)]

public instance : NormOneLeOne (Ultraproduct U R) :=
  ⟨Represents.one.norm_le (Eventually.of_forall fun _ => norm_one_le)⟩

public instance [∀ i, NormOneClass (R i)] : NormOneClass (Ultraproduct U R) :=
  ⟨tendsto_nhds_unique Represents.one.norm
    (tendsto_const_nhds.congr' (Eventually.of_forall fun _ => norm_one.symm))⟩

public instance [∀ i, IsUltrametricDist (R i)] : IsUltrametricDist (Ultraproduct U R) where
  dist_triangle_max a b c :=
    le_of_tendsto_of_tendsto' (a.represents.dist c.represents)
      ((a.represents.dist b.represents).max (b.represents.dist c.represents)) fun _ =>
        IsUltrametricDist.dist_triangle_max _ _ _

public instance [∀ i, NormMulClass (R i)] : NormMulClass (Ultraproduct U R) :=
  ⟨fun a b => tendsto_nhds_unique (a.represents.mul b.represents).norm
    ((a.represents.norm.mul b.represents.norm).congr'
      (Eventually.of_forall fun _ => (norm_mul _ _).symm))⟩

lemma exists_norm_eq {r : ℝ} (x : ∀ i, R i)
    (h : Tendsto (fun i => ‖x i‖) U (𝓝 r)) : ∃ a : Ultraproduct U R, ‖a‖ = r := by
  obtain ⟨a, hx⟩ := (EventuallyNormBounded.of_tendsto h).exists_rep
  exact ⟨a, tendsto_nhds_unique hx.norm h⟩

public instance [∀ i, AllRadii (R i)] : AllRadii (Ultraproduct U R) where
  exists_norm_eq r hr := by
    choose x hx using fun i => AllRadii.exists_norm_eq (R := R i) r hr
    exact Ultraproduct.exists_norm_eq x (by simpa only [hx] using tendsto_const_nhds)

section Field

variable {ι : Type*} {U : Ultrafilter ι} {K : ι → Type*}
  [∀ i, NormedField (K i)]
  {x y : ∀ i, K i} {a b : Ultraproduct U K}

private lemma inv_aux (hx : Represents x a) (ha : a ≠ 0) :
    ∃ b, a * b = 1 ∧ Represents (fun i => (x i)⁻¹) b := by
  have hi : Tendsto (fun i => ‖(x i)⁻¹‖) U (𝓝 (‖a‖⁻¹)) := by
    simpa only [norm_inv] using hx.norm.inv₀ (norm_ne_zero_iff.mpr ha)
  obtain ⟨b, hb⟩ := (EventuallyNormBounded.of_tendsto hi).exists_rep
  exact ⟨b, (hx.mul hb).eq Represents.one
    ((hx.eventually_ne_zero ha).mono fun _ => mul_inv_cancel₀), hb⟩

lemma isField : IsField (Ultraproduct U K) where
  exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (α := ℝ) (by
    simpa using (congrArg norm h))⟩
  mul_comm := mul_comm
  mul_inv_cancel {a} ha := by
    obtain ⟨b, h, -⟩ := inv_aux a.represents ha
    exact ⟨b, h⟩

public instance : NormedField (Ultraproduct U K) where
  toField := { (inferInstance : CommRing (Ultraproduct U K)),
    (Ultraproduct.isField (U := U) (K := K)).toField with }
  dist_eq := SeminormedAddGroup.dist_eq
  norm_mul := norm_mul

lemma Represents.inv (hx : Represents x a) (ha : a ≠ 0) :
    Represents (fun i => (x i)⁻¹) a⁻¹ := by
  obtain ⟨b, h, hb⟩ := inv_aux hx ha
  rwa [inv_eq_of_mul_eq_one_right h]

lemma Represents.div (hx : Represents x a) (hy : Represents y b) (hb : b ≠ 0) :
    Represents (fun i => x i / y i) (a / b) := by
  simpa only [div_eq_mul_inv] using hx.mul (hy.inv hb)

end Field

end

end Ultraproduct

end OAI.Analysis.Nonarchimedean
end


-- === MODULE OAI.Analysis.Nonarchimedean.Ultraproduct.Completeness ===
section

section

open Filter
open scoped Topology

namespace OAI.Analysis.Nonarchimedean.Ultraproduct

section Diagonal

variable {ι : Type*} {X : ι → Type*} [∀ i, Nonempty (X i)] {l : Filter ι}

private lemma diagonal_aux (P : ℕ → ∀ i, X i → Prop)
    (hp : ∀ m n, m ≤ n → ∀ i x, P n i x → P m i x)
    (h : ∀ n, ∀ᶠ i in l, ∃ x, P n i x)
    (ha : ∀ i, (∀ n, ∃ x, P n i x) → ∃ x, ∀ n, P n i x) :
    ∃ x : ∀ i, X i, ∀ n, ∀ᶠ i in l, P n i (x i) := by
  classical
  have h' (i) : ∃ x, ∀ n, (∃ z, P n i z) → P n i x := by
    by_cases hall : ∀ n, ∃ x, P n i x
    · obtain ⟨x, hx⟩ := ha i hall
      exact ⟨x, fun n _ => hx n⟩
    push Not at hall
    let k := Nat.find hall
    have hk (n) (hn : ∃ z, P n i z) : n < k := by
      by_contra! hle
      obtain ⟨z, hz⟩ := hn
      exact Nat.find_spec hall z (hp k n hle i z hz)
    by_cases h0 : k = 0
    · exact ⟨Classical.ofNonempty, fun n hn => False.elim (by have := hk n hn; omega)⟩
    have hk' : k - 1 < k := by omega
    have := Nat.find_min hall hk'
    push Not at this
    obtain ⟨x, hx⟩ := this
    exact ⟨x, fun n hn => hp n (k-1) (by have := hk n hn; omega) i x hx⟩
  choose x hx using h'
  exact ⟨x, fun n => (h n).mono fun i => hx i n⟩

lemma exists_diagonal {k : ι → ℕ} (hk : Tendsto k l atTop)
    (P : ℕ → ∀ i, X i → Prop)
    (hp : ∀ m n, m ≤ n → ∀ i x, P n i x → P m i x)
    (h : ∀ n, ∀ᶠ i in l, ∃ x, P n i x) :
    ∃ x : ∀ i, X i, ∀ n, ∀ᶠ i in l, P n i (x i) := by
  obtain ⟨x, hx⟩ := diagonal_aux (l := l) (fun n i x => n ≤ k i ∧ P n i x)
    (fun m n hmn i x h => ⟨hmn.trans h.1, hp _ _ hmn _ _ h.2⟩)
    (fun n => by
      filter_upwards [hk.eventually (eventually_ge_atTop n), h n] with i hi ⟨x,hx⟩
      exact ⟨x,hi,hx⟩)
    (fun i ha => by
      obtain ⟨_, hki, -⟩ := ha (k i + 1)
      omega)
  exact ⟨x, fun n => (hx n).mono fun _ => And.right⟩

end Diagonal

variable {ι : Type*} {U : Ultrafilter ι} {R : ι → Type*}
  [∀ i, SeminormedCommRing (R i)] [∀ i, NormOneLeOne (R i)]

private lemma nest (c : ℕ → Ultraproduct U R) (r : ℕ → ℝ)
    (h : ∀ j k, j ≤ k → dist (c j) (c k) ≤ r j)
    (ha : (∃ d : ι → ℕ, Tendsto d U atTop) ∨
      ∀ i (e : ℕ → R i), (∀ j k, j ≤ k → dist (e j) (e k) ≤ r j) →
        ∃ x, ∀ j, dist x (e j) ≤ r j) :
    ∃ x, ∀ j, dist x (c j) ≤ r j := by
  obtain ⟨ε, hm, hε, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have lim (j) : Tendsto (fun n => r j + ε n) atTop (𝓝 (r j)) := by
    simpa only [add_zero] using ht.const_add (r j)
  let e j := (c j).rep
  let Q (n : ℕ) i := ∀ k ≤ n, ∀ j ≤ k, dist (e j i) (e k i) ≤ r j + ε n
  let P (n : ℕ) i (x : R i) := Q n i ∧ ∀ j ≤ n, dist x (e j i) ≤ r j + ε n
  have hp m n (hmn : m ≤ n) i x (hx : P n i x) : P m i x :=
    ⟨fun k hk j hj => (hx.1 k (hk.trans hmn) j hj).trans
      (by gcongr; exact hm.antitone hmn),
      fun j hj => (hx.2 j (hj.trans hmn)).trans (by gcongr; exact hm.antitone hmn)⟩
  have hfinite n : ∀ᶠ i in U, ∃ x, P n i x := by
    have hq : ∀ᶠ i in U, Q n i := by
      unfold Q
      change ∀ᶠ i in (U : Filter ι), ∀ k ∈ Set.Iic n, ∀ j ∈ Set.Iic k, dist (e j i) (e k i) ≤ r j + ε n
      refine (eventually_all_finite (Set.finite_Iic _)).mpr fun k _ =>
        (eventually_all_finite (Set.finite_Iic _)).mpr fun j hj => ?_
      exact ((tendsto_order.mp ((c j).represents.dist (c k).represents)).2 _
        ((h j k hj).trans_lt (lt_add_of_pos_right _ (hε n)))).mono fun i => le_of_lt
    exact hq.mono fun i hi => ⟨e n i, hi, fun j hj => by rw [dist_comm]; exact hi n le_rfl j hj⟩
  obtain ⟨x, hx⟩ : ∃ x : ∀ i, R i, ∀ n, ∀ᶠ i in U, P n i (x i) := by
    rcases ha with ⟨d, hd⟩|ha
    · exact exists_diagonal hd P hp hfinite
    · refine diagonal_aux P hp hfinite fun i hi => ?_
      have hq n : Q n i := (hi n).choose_spec.1
      obtain ⟨y, hy⟩ := ha i (fun j => e j i) (fun j k hj =>
        ge_of_tendsto (lim j) ((eventually_ge_atTop k).mono fun n hn => hq n k hn j hj))
      exact ⟨y, fun n => ⟨hq n, fun j _ => (hy j).trans (le_add_of_nonneg_right (hε n).le)⟩⟩
  have hb : EventuallyNormBounded U x := by
    obtain ⟨C, hC⟩ := (c 0).represents.bounded
    refine ⟨(r 0 + ε 0) + C, ?_⟩
    filter_upwards [hx 0, hC] with i hi hi'
    exact (norm_le_norm_add_norm_sub (e 0 i) (x i)).trans (by
      rw [← dist_eq_norm, dist_comm, add_comm]
      exact add_le_add (hi.2 0 le_rfl) hi')
  obtain ⟨y, hy⟩ := hb.exists_rep
  exact ⟨y, fun j => ge_of_tendsto (lim j)
    ((eventually_ge_atTop j).mono fun n hn =>
      le_of_tendsto (hy.dist (c j).represents) ((hx n).mono fun _ hi => hi.2 j hn))⟩

theorem sphericallyComplete_of_tendsto (R : ι → Type*)
    [∀ i, SeminormedCommRing (R i)] [∀ i, NormOneLeOne (R i)]
    {d : ι → ℕ} (hd : Tendsto d U atTop) : SphericallyComplete (Ultraproduct U R) where
  exists_seq c r _ h := nest c r h (.inl ⟨d, hd⟩)

public instance [∀ i, SphericallyComplete (R i)] : SphericallyComplete (Ultraproduct U R) where
  exists_seq c r hr h := nest c r h (.inr fun _ e => SphericallyComplete.exists_seq e r hr)

public instance [∀ i, CompleteSpace (R i)] : CompleteSpace (Ultraproduct U R) := by
  obtain ⟨r, -, hr, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  apply Metric.complete_of_convergent_controlled_sequences r hr
  intro c hc
  obtain ⟨x, hx⟩ := nest c r (fun j k hj => (hc _ _ _ le_rfl hj).le)
    (.inr fun i e he => by
      have he' : CauchySeq e := by
        refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
        obtain ⟨j, hj⟩ := ((tendsto_order.mp ht).2 _ hε).exists
        exact ⟨j, fun k hk => by rw [dist_comm]; exact (he _ _ hk).trans_lt hj⟩
      exact ⟨limUnder atTop e, fun j =>
        le_of_tendsto (he'.tendsto_limUnder.dist tendsto_const_nhds)
          ((eventually_ge_atTop j).mono fun k hk => by
            rw [dist_comm]
            exact he _ _ hk)⟩)
  exact ⟨x, Metric.tendsto_nhds.mpr fun ε hε =>
    ((tendsto_order.mp ht).2 _ hε).mono fun j hj => by
      rw [dist_comm]; exact (hx j).trans_lt hj⟩

end OAI.Analysis.Nonarchimedean.Ultraproduct
end


-- === MODULE OAI.Analysis.Nonarchimedean.Saturation.Diagonal ===
section

section

open Filter
open scoped Topology

namespace OAI.Analysis.Nonarchimedean

open OAI.Analysis.Nonarchimedean Ultraproduct

public structure Saturation (Z : Type*) [NormedField Z] where
  filter : Filter (ℕ → ℕ)
  [neBot : filter.NeBot]
  [countableInter : CountableInterFilter filter]
  IsDiagonal : (ℕ → Z) → ((ℕ → ℕ) → Z) → Prop
  exists_diagonal {x : ℕ → Z} : EventuallyNormBounded (Filter.hyperfilter ℕ) x → ∃ y, IsDiagonal x y
  diagonal_const (z : Z) : IsDiagonal (fun _ => z) (fun _ => z)
  diagonal_sub {x x' y y'} : IsDiagonal x y → IsDiagonal x' y' →
    IsDiagonal (fun n => x n - x' n) (fun i => y i - y' i)
  diagonal_mul {x x' y y'} : IsDiagonal x y → IsDiagonal x' y' →
    IsDiagonal (fun n => x n * x' n) (fun i => y i * y' i)
  norm_tendsto {x y} : IsDiagonal x y →
    ∀ᶠ i in filter, Tendsto (fun n => ‖x n‖) (Filter.hyperfilter ℕ) (𝓝 ‖y i‖)

public instance {Z : Type*} [NormedField Z] (S : Saturation Z) : S.filter.NeBot := S.neBot
public instance {Z : Type*} [NormedField Z] (S : Saturation Z) : CountableInterFilter S.filter := S.countableInter

namespace Saturation

variable {Z : Type*} [NormedField Z]

namespace IsDiagonal

variable {s : Saturation Z} {x x' : ℕ → Z} {y y' : (ℕ → ℕ) → Z}

theorem norm (h : s.IsDiagonal x y) :
    ∀ᶠ i in s.filter, Tendsto (fun n => ‖x n‖) (Filter.hyperfilter ℕ) (𝓝 ‖y i‖) := s.norm_tendsto h

theorem bounded (h : s.IsDiagonal x y) : EventuallyNormBounded (Filter.hyperfilter ℕ) x :=
  h.norm.exists.elim fun _ => EventuallyNormBounded.of_tendsto

theorem norm_le {r : ℝ} (h : s.IsDiagonal x y) (hx : ∀ᶠ n in (Filter.hyperfilter ℕ), ‖x n‖ ≤ r) :
    ∀ᶠ i in s.filter, ‖y i‖ ≤ r := h.norm.mono fun _ hi => le_of_tendsto hi hx

theorem const (z : Z) : s.IsDiagonal (fun _ => z) (fun _ => z) :=
  s.diagonal_const z

theorem sub (h : s.IsDiagonal x y) (h' : s.IsDiagonal x' y') :
    s.IsDiagonal (fun n => x n - x' n) (fun i => y i - y' i) := s.diagonal_sub h h'

theorem mul (h : s.IsDiagonal x y) (h' : s.IsDiagonal x' y') :
    s.IsDiagonal (fun n => x n * x' n) (fun i => y i * y' i) := s.diagonal_mul h h'

theorem eq (h : s.IsDiagonal x y) (h' : s.IsDiagonal x' y') (hx : ∀ᶠ n in (Filter.hyperfilter ℕ), x n = x' n) :
    ∀ᶠ i in s.filter, y i = y' i := by
  simpa only [norm_le_zero_iff, sub_eq_zero] using
    (h.sub h').norm_le (r := 0) (by simpa only [norm_le_zero_iff, sub_eq_zero] using hx)

theorem add (h : s.IsDiagonal x y) (h' : s.IsDiagonal x' y') :
    s.IsDiagonal (fun n => x n + x' n) (fun i => y i + y' i) := by
  simpa only [zero_sub, sub_neg_eq_add] using h.sub ((const 0).sub h')

theorem pow (h : s.IsDiagonal x y) (k : ℕ) :
    s.IsDiagonal (fun n => x n ^ k) (fun i => y i ^ k) := by
  induction k with
  | zero => simpa using const (s := s) 1
  | succ k ih => simpa only [pow_succ] using ih.mul h

theorem sum {ι : Type*} {t : Finset ι} {x : ℕ → ι → Z} {y : (ℕ → ℕ) → ι → Z}
    (h : ∀ j, s.IsDiagonal (fun n => x n j) (fun i => y i j)) :
    s.IsDiagonal (fun n => ∑ j ∈ t, x n j) (fun i => ∑ j ∈ t, y i j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using const (s := s) 0
  | @insert j t hj ih => simpa only [Finset.sum_insert hj] using (h j).add ih

end IsDiagonal

public def DiagonalStable (s : Saturation Z) (D : Subfield Z) : Prop :=
  ∀ ⦃x y⦄, s.IsDiagonal x y → (∀ᶠ n in (Filter.hyperfilter ℕ), x n ∈ D) → ∀ᶠ i in s.filter, y i ∈ D

namespace DiagonalStable

variable {s : Saturation Z} {D : Subfield Z}

theorem top : s.DiagonalStable (⊤ : Subfield Z) :=
  fun _ _ _ _ => Eventually.of_forall fun _ => trivial

theorem iInf {ι : Sort*} [Countable ι] {D : ι → Subfield Z}
    (h : ∀ i, s.DiagonalStable (D i)) :
    s.DiagonalStable (⨅ i, D i) := by
  intro x y hy hx
  simp only [Subfield.mem_iInf] at hx ⊢
  exact eventually_countable_forall.mpr fun i => h i hy (hx.mono fun _ hn => hn i)

theorem exists_mem_iInf {D : ℕ → Subfield Z} {a : Z} {r : ℝ}
    (h : ∀ n, s.DiagonalStable (D n)) (hmono : Antitone D)
    (ha : ∀ n, ∃ x ∈ D n, ‖a - x‖ ≤ r) :
    ∃ x ∈ ⨅ n, D n, ‖a - x‖ ≤ r := by
  choose x hx hx' using ha
  obtain ⟨y, hy⟩ := s.exists_diagonal (x := x) ⟨‖a‖ + r, Eventually.of_forall fun n => by
    simpa using (norm_sub_le a (a - x n)).trans (add_le_add le_rfl (hx' n))⟩
  have hyi : ∀ᶠ i in s.filter, y i ∈ ⨅ n, D n := by
    simp only [Subfield.mem_iInf]
    refine eventually_countable_forall.mpr fun n => h n hy ?_
    exact Nat.hyperfilter_le_atTop ((eventually_ge_atTop n).mono fun k hk => hmono hk (hx k))
  obtain ⟨i, hi, hi'⟩ := (hyi.and (((IsDiagonal.const a).sub hy).norm_le
    (Eventually.of_forall hx'))).exists
  exact ⟨_, hi, hi'⟩

theorem sphericallyComplete (h : s.DiagonalStable D) : SphericallyComplete D := by
  constructor
  intro c r _ hn
  have hb : EventuallyNormBounded (Filter.hyperfilter ℕ) (fun n => (c n : Z)) := by
    refine ⟨‖c 0‖ + r 0, Eventually.of_forall fun n => ?_⟩
    change ‖c n‖ ≤ _
    simpa using (norm_sub_le (c 0) (c 0 - c n)).trans
      (add_le_add le_rfl (show ‖c 0 - c n‖ ≤ r 0 from
        (dist_eq_norm ..).symm.trans_le (hn _ _ (Nat.zero_le n))))
  obtain ⟨y, hy⟩ := s.exists_diagonal hb
  have hy' : ∀ᶠ i in s.filter, ∀ n, ‖y i - (c n : Z)‖ ≤ r n := by
    refine eventually_countable_forall.mpr fun n => (hy.sub (IsDiagonal.const _)).norm_le
      (Nat.hyperfilter_le_atTop ?_)
    filter_upwards [eventually_ge_atTop n] with k hk
    change ‖c k - c n‖ ≤ _
    rw [← dist_eq_norm, dist_comm]
    exact hn _ _ hk
  obtain ⟨i, hi, hi'⟩ := ((h hy (Eventually.of_forall fun n => (c n).property)).and hy').exists
  exact ⟨⟨_, hi⟩, fun n => (dist_eq_norm ..).trans_le (hi' n)⟩

end DiagonalStable

end Saturation

namespace Saturation.Ultrapower

private noncomputable def diagonalFilter : Filter (ℕ → ℕ) :=
  countableGenerate {
    s | ∃ p : ℕ → ℕ → Prop,
      (∀ᶠ n in (Filter.hyperfilter ℕ), ∀ᶠ m in (Filter.hyperfilter ℕ), p n m) ∧
      s = {i | ∀ᶠ m in (Filter.hyperfilter ℕ), p (i m) m} }

private theorem diagonal {p : ℕ → ℕ → Prop}
    (h : ∀ᶠ n in (Filter.hyperfilter ℕ), ∀ᶠ m in (Filter.hyperfilter ℕ), p n m) :
    ∀ᶠ i in diagonalFilter, ∀ᶠ m in (Filter.hyperfilter ℕ), p (i m) m :=
  CountableGenerateSets.basic ⟨p, h, rfl⟩

private local instance : CountableInterFilter diagonalFilter := by
  unfold diagonalFilter
  infer_instance

private theorem diagonal_neBot : diagonalFilter.NeBot := by
  refine Filter.neBot_iff.mpr fun hempty => ?_
  have h : ∅ ∈ diagonalFilter := by rw [hempty]; simp
  obtain ⟨t, ht, htc, h⟩ := mem_countableGenerate_iff.mp h
  rcases Set.eq_empty_or_nonempty t with rfl|htne
  · simp at h
  obtain ⟨f, hf⟩ := htc.exists_eq_range htne
  subst t
  choose p hp hp' using fun j => ht (Set.mem_range_self j)
  have hf (k : ℕ) : ∀ᶠ m in (Filter.hyperfilter ℕ), ∃ n, ∀ j ≤ k, p j n m := by
    have : ∀ᶠ n in (Filter.hyperfilter ℕ), ∀ j ≤ k, ∀ᶠ m in (Filter.hyperfilter ℕ), p j n m :=
      (eventually_all_finite (Set.finite_Iic k)).mpr fun j _ => hp j
    obtain ⟨n, hn⟩ := this.exists
    have : ∀ᶠ m in (Filter.hyperfilter ℕ), ∀ j ≤ k, p j n m :=
      (eventually_all_finite (Set.finite_Iic k)).mpr hn
    exact this.mono fun _ hm => ⟨n, hm⟩
  obtain ⟨i, hi⟩ := Ultraproduct.exists_diagonal
    (tendsto_id'.mpr Nat.hyperfilter_le_atTop)
    (fun k m n => ∀ j ≤ k, p j n m)
    (fun k l hkl m n h j hj => h j (hj.trans hkl))
    hf
  apply h (a := i)
  rw [Set.sInter_range, Set.mem_iInter]
  intro j
  rw [hp' j]
  exact (hi j).mono fun _ hm => hm j le_rfl

private theorem diagonal_lim {g : ℕ → ℕ → ℝ} {x : ℕ → ℝ} {r : ℝ}
    (hg : ∀ᶠ n in (Filter.hyperfilter ℕ), Tendsto (g n) (Filter.hyperfilter ℕ) (𝓝 (x n))) (hx : Tendsto x (Filter.hyperfilter ℕ) (𝓝 r)) :
    ∀ᶠ i in diagonalFilter, Tendsto (fun m => g (i m) m) (Filter.hyperfilter ℕ) (𝓝 r) := by
  obtain ⟨t, ht⟩ := (𝓝 r).exists_antitone_basis
  have h (k) : ∀ᶠ i in diagonalFilter, ∀ᶠ m in (Filter.hyperfilter ℕ), g (i m) m ∈ t k := by
    refine diagonal (p := fun n m => g n m ∈ t k) ?_
    filter_upwards [hg, hx.eventually (eventually_eventually_nhds.mpr (ht.mem k))]
      with n h h' using h.eventually h'
  refine (eventually_countable_forall.mpr h).mono fun i hi => ?_
  exact ht.tendsto_right_iff.mpr fun j _ => hi j

variable {K : Type*} [NormedField K]

private theorem diagonal_rep {v : ℕ → ℕ → K} {x : ℕ → (Ultraproduct (Filter.hyperfilter ℕ) (fun _ => K))}
    (hx : EventuallyNormBounded (Filter.hyperfilter ℕ) x) (hv : ∀ᶠ n in (Filter.hyperfilter ℕ), Represents (v n) (x n)) :
    ∃ y : (ℕ → ℕ) → (Ultraproduct (Filter.hyperfilter ℕ) (fun _ => K)), ∀ᶠ i in diagonalFilter, Represents (fun m => v (i m) m) (y i) := by
  apply skolem.mp
  exact (diagonal_lim (g := fun n m => ‖v n m‖)
    (hv.mono fun _ h => h.norm) hx.tendsto).mono fun _ h =>
      (EventuallyNormBounded.of_tendsto h).exists_rep

private noncomputable def ultrapowerDiagonal : Saturation (Ultraproduct (Filter.hyperfilter ℕ) (fun _ => K)) where
  filter := diagonalFilter
  neBot := diagonal_neBot
  IsDiagonal x y := EventuallyNormBounded (Filter.hyperfilter ℕ) x ∧ ∃ v : ℕ → ℕ → K,
    (∀ᶠ n in (Filter.hyperfilter ℕ), Represents (v n) (x n)) ∧
    (∀ᶠ i in diagonalFilter, Represents (fun m => v (i m) m) (y i))
  exists_diagonal {x} hx := by
    have hv := Eventually.of_forall (f := ((Filter.hyperfilter ℕ) : Filter ℕ)) fun n => (x n).represents
    obtain ⟨y, hy⟩ := diagonal_rep hx hv
    exact ⟨y, hx, _, hv, hy⟩
  diagonal_const z :=
    ⟨⟨_, Eventually.of_forall fun _ => le_rfl⟩, fun _ => z.rep,
      Eventually.of_forall fun _ => z.represents, Eventually.of_forall fun _ => z.represents⟩
  diagonal_sub := by
    rintro x x' y y' ⟨hx, v, hv, hv'⟩ ⟨hx', w, hw, hw'⟩
    exact ⟨hx.sub hx', fun n m => v n m - w n m,
      (hv.and hw).mono fun _ h => h.1.sub h.2, (hv'.and hw').mono fun _ h => h.1.sub h.2⟩
  diagonal_mul := by
    rintro x x' y y' ⟨hx, v, hv, hv'⟩ ⟨hx', w, hw, hw'⟩
    exact ⟨hx.mul hx', fun n m => v n m * w n m,
      (hv.and hw).mono fun _ h => h.1.mul h.2, (hv'.and hw').mono fun _ h => h.1.mul h.2⟩
  norm_tendsto := by
    rintro x y ⟨hx, v, hv, hv'⟩
    filter_upwards [diagonal_lim (g := fun n m => ‖v n m‖)
      (hv.mono fun _ h => h.norm) hx.tendsto, hv'] with i hi hi'
    rw [tendsto_nhds_unique hi'.norm hi]
    exact hx.tendsto

theorem exists_diagonalStable_internal :
    ∃ s : Saturation (Ultraproduct (Filter.hyperfilter ℕ) (fun _ => K)), ∀ (D : Subfield (Ultraproduct (Filter.hyperfilter ℕ) (fun _ => K))) (P : ℕ → K → Prop),
      (∀ z, z ∈ D ↔ ∃ v, Represents v z ∧ ∀ᶠ m in (Filter.hyperfilter ℕ), P m (v m)) →
      s.DiagonalStable D := by
  refine ⟨ultrapowerDiagonal, ?_⟩
  intro D P h x y hy hx
  obtain ⟨v, hv⟩ := (hx.mono fun n hn => (h _).mp hn).choice
  have hv' := hv.mono fun _ hn => hn.1
  obtain ⟨w, hw⟩ := diagonal_rep hy.bounded hv'
  have hw' : ultrapowerDiagonal.IsDiagonal x w := ⟨hy.bounded, v, hv', hw⟩
  have eq : ∀ᶠ i in diagonalFilter, y i = w i := hy.eq hw' (Eventually.of_forall fun _ => rfl)
  change ∀ᶠ i in diagonalFilter, y i ∈ D
  filter_upwards [eq, hw,
    diagonal (p := fun n m => P m (v n m)) (hv.mono fun _ hn => hn.2)] with i he hi hi'
  exact he.symm ▸ (h _).mpr ⟨_, hi, hi'⟩

theorem exists_diagonalStable {D : Subfield (Ultraproduct (Filter.hyperfilter ℕ) (fun _ => K))} (P : K → Prop)
    (h : ∀ z, z ∈ D ↔ ∃ v, Represents v z ∧ ∀ᶠ m in (Filter.hyperfilter ℕ), P (v m)) :
    ∃ s : Saturation (Ultraproduct (Filter.hyperfilter ℕ) (fun _ => K)), s.DiagonalStable D := by
  obtain ⟨s, hs⟩ := exists_diagonalStable_internal (K := K)
  exact ⟨s, hs D (fun _ => P) h⟩

end Saturation.Ultrapower

end OAI.Analysis.Nonarchimedean
end


-- === MODULE OAI.Analysis.Nonarchimedean.Unramified.Basic ===
section

section

namespace OAI.Analysis.Nonarchimedean.Unramified

section
variable {Z : Type*} [Field Z]
variable (D M N : Subfield Z) [Fact (D ≤ M)]

scoped instance (priority := low) subfieldAlgebra : Algebra D M :=
  (Subfield.inclusion Fact.out).toAlgebra

theorem algebraMap_subfield_eq_inclusion :
    algebraMap D M = Subfield.inclusion Fact.out := rfl

theorem coe_algebraMap_subfield (x : D) : (algebraMap D M x : Z) = x := rfl

scoped instance (priority := low) subfieldTower : IsScalarTower D M Z :=
  .of_algebraMap_eq fun _ => rfl

scoped instance (priority := low) subfieldTower_of_le [Fact (M ≤ N)] [Fact (D ≤ N)] :
    IsScalarTower D M N :=
  .of_algebraMap_eq fun _ => rfl

end

section
variable {Z : Type*} [NormedField Z]
variable (D M : Subfield Z)

scoped instance (priority := low) : NormedAlgebra D Z where
  toAlgebra := inferInstance
  norm_smul_le x y := norm_mul_le (x : Z) y

scoped instance (priority := low) [Fact (D ≤ M)] : NormedAlgebra D M where
  toAlgebra := subfieldAlgebra D M
  norm_smul_le x y := norm_mul_le (x : Z) y

end

variable {Z : Type*} [NormedField Z]

public structure IsLevel (D M : Subfield Z) [Fact (D ≤ M)] : Prop where
  finite : FiniteDimensional D M
  galois : IsGalois D M
  faithful_on_residue (σ : Gal(M/D)) (hne : σ ≠ 1) : ∃ x : M, ‖x‖ ≤ 1 ∧ ‖σ x - x‖ = 1

public def InLevel {C : Type*} [Field C] (D : Subfield Z) (σ : C →+* Z) : Prop :=
  ∃ M : Subfield Z, ∃ _ : Fact (D ≤ M), IsLevel D M ∧ ∀ x, σ x ∈ M

end OAI.Analysis.Nonarchimedean.Unramified
end


-- === MODULE OAI.Analysis.Nonarchimedean.Saturation.Subfield ===
section

section

namespace OAI.Analysis.Nonarchimedean.Saturation.DiagonalStable

open OAI.Analysis.Nonarchimedean Reduction Ultraproduct Filter
open OAI.Analysis.Nonarchimedean.NormedSpace
open scoped OAI.Analysis.Nonarchimedean.Unramified

variable {Z : Type*} [NormedField Z] {s : Saturation Z} {D : Subfield Z}

theorem mk
    (h : ∀ (x : ℕ → D) (y : (ℕ → ℕ) → Z), s.IsDiagonal (fun n => x n) y →
      ∀ᶠ i in s.filter, y i ∈ D) :
    s.DiagonalStable D := by
  intro x y hr hx
  obtain ⟨x', hx'⟩ := (hx.mono (q := fun n => ∃ z : D, x n = z)
    fun n hn => ⟨⟨_, hn⟩, rfl⟩).choice
  obtain ⟨c, hc⟩ := hr.bounded
  obtain ⟨y', hr'⟩ := s.exists_diagonal (x := fun n => x' n) ⟨c, by
    filter_upwards [hc, hx'] with n hn hn' using hn' ▸ hn⟩
  filter_upwards [hr.eq hr' hx', h x' y' hr'] with i hi hi' using hi.symm ▸ hi'

theorem mem_iInf {D : ℕ → Subfield Z} (h : ∀ n, s.DiagonalStable (D n))
    (hD : Antitone D) {x : ℕ → Z} {y : (ℕ → ℕ) → Z}
    (hy : s.IsDiagonal x y) (hx : ∀ n, x n ∈ D n) :
    ∀ᶠ i in s.filter, y i ∈ (⨅ n, D n) := by
  simp only [Subfield.mem_iInf]
  exact eventually_countable_forall.mpr fun n => h n hy
    (Nat.hyperfilter_le_atTop ((eventually_ge_atTop n).mono fun k hk => hD hk (hx k)))

theorem bounded_of_pow {x : ℕ → Z} {q : ℕ} [NeZero q] {c : ℝ}
    (h : ∀ᶠ n in (Filter.hyperfilter ℕ), ‖x n‖ ^ q ≤ c) :
    EventuallyNormBounded (Filter.hyperfilter ℕ) x :=
  ⟨max 1 c, h.mono fun n hn => (le_total ‖x n‖ 1).elim (le_max_of_le_left ·)
    fun h' => le_max_of_le_right ((le_self_pow₀ h' (NeZero.ne q)).trans hn)⟩

theorem pow_image (h : s.DiagonalStable D) (C : Subfield Z) (q : ℕ) [NeZero q]
    (hC : ∀ x, x ∈ C ↔ ∃ y ∈ D, y ^ q = x) :
    s.DiagonalStable C := by
  refine mk fun x y hr => ?_
  choose z hz he using fun n => (hC _).mp (x n).property
  obtain ⟨c, hc⟩ := hr.bounded
  obtain ⟨w, hw⟩ := s.exists_diagonal (bounded_of_pow (x := z) (q := q)
    (c := c) (hc.mono fun n hn => by rw [← norm_pow, he]; exact hn))
  filter_upwards [(hw.pow q).eq hr (Eventually.of_forall he), h hw (Eventually.of_forall hz)]
    with i hi hi' using (hC _).mpr ⟨_, hi', hi⟩

variable [IsUltrametricDist Z]

theorem of_finite_extension (h : s.DiagonalStable D) (C : Subfield Z)
    [Fact (D ≤ C)] [FiniteDimensional D C] :
    s.DiagonalStable C := by
  refine mk fun x y hr => ?_
  have := h.sphericallyComplete
  obtain ⟨b, hb⟩ := exists_orthogonal_basis D C
  obtain ⟨c, hc⟩ := hr.bounded
  let v n j := (b.repr (x n) j : Z)
  have hv (j) : EventuallyNormBounded (Filter.hyperfilter ℕ) (fun n => v n j) := by
    refine ⟨c / ‖b j‖, hc.mono fun n hn => (le_div_iff₀ (norm_pos_iff.mpr (b.ne_zero j))).mpr ?_⟩
    exact (hb.bound_repr _ _).trans ((one_mul _).trans_le hn)
  choose w hw using fun j => s.exists_diagonal (hv j)
  have hw' : ∀ᶠ i in s.filter, ∀ j, w j i ∈ D :=
    eventually_all.mpr fun j => h (hw j) (Eventually.of_forall fun n => (b.repr (x n) j).property)
  have hw'' : s.IsDiagonal (fun n => ∑ j, v n j * (b j : Z)) (fun i => ∑ j, w j i * (b j : Z)) :=
    IsDiagonal.sum fun j => (hw j).mul (IsDiagonal.const _)
  have he (n) : (x n : Z) = ∑ j, v n j * (b j : Z) := by
    exact (congrArg C.subtype (b.sum_repr (x n))).symm.trans (map_sum ..)
  filter_upwards [hr.eq hw'' (Eventually.of_forall he), hw'] with i hi hi'
  rw [hi]
  exact C.sum_mem fun j _ => C.mul_mem ((Fact.out : D ≤ C) (hi' j)) (b j).property

theorem infinite_residue_iInf {D : ℕ → Subfield Z} (h : ∀ n, s.DiagonalStable (D n))
    (hD : Antitone D) (hi : ∀ n, Infinite (ResidueRing (D n))) :
    Infinite (ResidueRing ↑(⨅ n, D n)) := by
  let f n := Infinite.natEmbedding (ResidueRing (D n))
  choose a ha using fun n j => ResidueRing.mk_surjective (f n j)
  let x j n := ((a n j : D n) : Z)
  have hx (j) : ∀ᶠ n in (Filter.hyperfilter ℕ), ‖x j n‖ ≤ 1 := Eventually.of_forall fun n => (a n j).norm_le
  choose y hy using fun j => s.exists_diagonal ⟨_, hx j⟩
  have h' : ∀ᶠ i in s.filter, ∀ j,
      y j i ∈ (⨅ n, D n) ∧ ‖y j i‖ ≤ 1 ∧ ∀ k, j ≠ k → 1 ≤ ‖y j i - y k i‖ := by
    refine eventually_countable_forall.mpr fun j =>
      (mem_iInf h hD (hy j) (fun n => (a n j : D n).property)).and
        (((hy j).norm_le (hx j)).and (eventually_countable_forall.mpr fun k => ?_))
    refine ((hy j).sub (hy k)).norm.mono fun _ hn hjk =>
      ge_of_tendsto hn (Eventually.of_forall fun n =>
        le_of_not_gt fun hn' => hjk ((f n).injective ?_))
    rw [← ha, ← ha n k, ResidueRing.mk_eq_mk]
    exact hn'
  obtain ⟨i, hi'⟩ := h'.exists
  let b j : UnitBall ↑(⨅ n, D n) := ⟨⟨_, (hi' j).1⟩, (hi' j).2.1⟩
  exact Infinite.of_injective (fun j => ResidueRing.mk (b j)) fun j k he =>
    by_contra fun hjk => ((hi' j).2.2 k hjk).not_gt (ResidueRing.mk_eq_mk.mp he)

end OAI.Analysis.Nonarchimedean.Saturation.DiagonalStable
end


-- === MODULE OAI.Analysis.Nonarchimedean.Ultrametric.Basic ===
section

section

namespace OAI.Analysis.Nonarchimedean.Ultrametric

variable {A E ι : Type*} {u v r s : ℝ}

section

variable [SeminormedAddCommGroup E] [IsUltrametricDist E] {x y z : E}

theorem add (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x + y‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

theorem add_lt (hx : ‖x‖ < r) (hy : ‖y‖ < r) : ‖x + y‖ < r :=
  (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt hx hy)

theorem sub (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact add hx ((norm_neg y).le.trans hy)

theorem sub_lt (hx : ‖x‖ < r) (hy : ‖y‖ < r) : ‖x - y‖ < r := by
  rw [sub_eq_add_neg]
  exact add_lt hx ((norm_neg y).trans_lt hy)

theorem trans (hxy : ‖x - y‖ ≤ r) (hyz : ‖y - z‖ ≤ r) : ‖x - z‖ ≤ r :=
  sub_add_sub_cancel x y z ▸ add hxy hyz

theorem trans_lt (hxy : ‖x - y‖ < r) (hyz : ‖y - z‖ < r) : ‖x - z‖ < r :=
  sub_add_sub_cancel x y z ▸ add_lt hxy hyz

theorem norm_le (h : ‖x - y‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x‖ ≤ r := by
  simpa only [sub_add_cancel] using add h hy

theorem norm_eq (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  refine (norm_le h.le le_rfl).eq_of_not_lt ?_
  intro hxy
  have := sub_lt hxy h
  rw [sub_sub_cancel] at this
  exact lt_irrefl _ this

theorem norm_eq_of_le (h : ‖x - y‖ ≤ u * ‖y‖) (hu : u < 1) : ‖x‖ = ‖y‖ := by
  rcases (norm_nonneg y).eq_or_lt with hy | hy
  · refine le_antisymm (norm_le (h.trans ?_) le_rfl) (hy.ge.trans (norm_nonneg _))
    rw [← hy, mul_zero]
  · exact norm_eq (h.trans_lt (mul_lt_of_lt_one_left hy hu))

theorem sum {s : Finset ι} {x : ι → E} (hr : 0 ≤ r) (h : ∀ i ∈ s, ‖x i‖ ≤ r) :
    ‖∑ i ∈ s, x i‖ ≤ r :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr h

theorem sum_lt {s : Finset ι} {x : ι → E} (hr : 0 < r) (h : ∀ i ∈ s, ‖x i‖ < r) :
    ‖∑ i ∈ s, x i‖ < r := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rwa [Finset.sum_empty, norm_zero]
  · obtain ⟨i, hi, hi'⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs x
    exact hi'.trans_lt (h i hi)

theorem tsum {x : ι → E} (hr : 0 ≤ r) (h : ∀ i, ‖x i‖ ≤ r) : ‖∑' i, x i‖ ≤ r :=
  IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hr h

end

theorem smul [SeminormedAddGroup A] [SeminormedAddGroup E] [SMulZeroClass A E]
    [IsBoundedSMul A E] {a : A} {x : E} (ha : ‖a‖ ≤ r) (hx : ‖x‖ ≤ s) :
    ‖a • x‖ ≤ r * s :=
  (norm_smul_le _ _).trans (mul_le_mul ha hx (norm_nonneg _) ((norm_nonneg _).trans ha))

theorem mul [NonUnitalSeminormedRing A] {x y : A} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ s) :
    ‖x * y‖ ≤ r * s :=
  (norm_mul_le _ _).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))

theorem pow [SeminormedRing A] (h1 : ‖(1 : A)‖ ≤ 1) {x : A} (hx : ‖x‖ ≤ r) (n : ℕ) :
    ‖x ^ n‖ ≤ r ^ n := by
  induction n with
  | zero => rwa [pow_zero, pow_zero]
  | succ n ih => rw [pow_succ, pow_succ]; exact mul ih hx

theorem prod [SeminormedCommRing A] (h1 : ‖(1 : A)‖ ≤ 1) {s : Finset ι}
    {x : ι → A} {r : ι → ℝ} (h : ∀ i ∈ s, ‖x i‖ ≤ r i) :
    ‖∏ i ∈ s, x i‖ ≤ ∏ i ∈ s, r i := by
  induction s using Finset.cons_induction with
  | empty => rwa [Finset.prod_empty, Finset.prod_empty]
  | cons i s _ ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    exact mul (h i (Finset.mem_cons_self _ _)) (ih fun j hj ↦ h j (Finset.mem_cons_of_mem hj))

public structure RelativelyClose [SeminormedAddCommGroup E] (u : ℝ) (x y : E) (r : ℝ) : Prop where
  left : ‖x‖ ≤ r
  right : ‖y‖ ≤ r
  error : ‖x - y‖ ≤ u * r

namespace RelativelyClose

section
variable [SeminormedAddCommGroup E] {x y z w : E}

theorem nonneg (h : RelativelyClose u x y r) : 0 ≤ r :=
  (norm_nonneg _).trans h.left

theorem symm (h : RelativelyClose u x y r) : RelativelyClose u y x r :=
  ⟨h.right, h.left, (norm_sub_rev y x).le.trans h.error⟩

theorem refl (hu : 0 ≤ u) (hx : ‖x‖ ≤ r) : RelativelyClose u x x r := by
  refine ⟨hx, hx, ?_⟩
  rw [sub_self, norm_zero]
  exact mul_nonneg hu ((norm_nonneg _).trans hx)

theorem zero (hu : 0 ≤ u) (hr : 0 ≤ r) : RelativelyClose u (0 : E) 0 r :=
  refl hu (by rwa [norm_zero])

theorem mono (h : RelativelyClose u x y r) (hu : 0 ≤ u) (hrs : r ≤ s) : RelativelyClose u x y s :=
  ⟨h.left.trans hrs, h.right.trans hrs, h.error.trans (mul_le_mul_of_nonneg_left hrs hu)⟩

theorem of_le (h : RelativelyClose u x y r) (hu : u ≤ v) : RelativelyClose v x y r :=
  ⟨h.left, h.right, h.error.trans (mul_le_mul_of_nonneg_right hu h.nonneg)⟩

theorem neg (h : RelativelyClose u x y r) : RelativelyClose u (-x) (-y) r := by
  refine ⟨(norm_neg x).le.trans h.left, (norm_neg y).le.trans h.right, ?_⟩
  rw [neg_sub_neg]
  exact h.symm.error

variable [IsUltrametricDist E]

theorem of_right (hu : u ≤ 1) (hy : ‖y‖ ≤ r) (he : ‖x - y‖ ≤ u * r) : RelativelyClose u x y r :=
  ⟨Ultrametric.norm_le (he.trans (mul_le_of_le_one_left ((norm_nonneg _).trans hy) hu)) hy, hy, he⟩

theorem of_left (hu : u ≤ 1) (hx : ‖x‖ ≤ r) (he : ‖x - y‖ ≤ u * r) : RelativelyClose u x y r :=
  (of_right hu hx ((norm_sub_rev y x).le.trans he)).symm

theorem trans (hx : RelativelyClose u x y r) (hy : RelativelyClose u y z r) : RelativelyClose u x z r :=
  ⟨hx.left, hy.right, Ultrametric.trans hx.error hy.error⟩

theorem add (hx : RelativelyClose u x y r) (hz : RelativelyClose u z w r) :
    RelativelyClose u (x + z) (y + w) r := by
  refine ⟨Ultrametric.add hx.left hz.left, Ultrametric.add hx.right hz.right, ?_⟩
  rw [add_sub_add_comm]
  exact Ultrametric.add hx.error hz.error

theorem sub (hx : RelativelyClose u x y r) (hz : RelativelyClose u z w r) :
    RelativelyClose u (x - z) (y - w) r := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact add hx hz.neg

theorem sum (hu : 0 ≤ u) (hr : 0 ≤ r) {s : Finset ι} {x y : ι → E}
    (h : ∀ i ∈ s, RelativelyClose u (x i) (y i) r) :
    RelativelyClose u (∑ i ∈ s, x i) (∑ i ∈ s, y i) r := by
  refine ⟨Ultrametric.sum hr fun i hi ↦ (h i hi).left,
    Ultrametric.sum hr fun i hi ↦ (h i hi).right, ?_⟩
  rw [← Finset.sum_sub_distrib]
  exact Ultrametric.sum (mul_nonneg hu hr) fun i hi ↦ (h i hi).error

theorem tsum (hu : 0 ≤ u) (hr : 0 ≤ r) {x y : ι → E} (hx : Summable x) (hy : Summable y)
    (h : ∀ i, RelativelyClose u (x i) (y i) r) [T2Space E] :
    RelativelyClose u (∑' i, x i) (∑' i, y i) r := by
  refine ⟨Ultrametric.tsum hr fun i ↦ (h i).left, Ultrametric.tsum hr fun i ↦ (h i).right, ?_⟩
  rw [← hx.tsum_sub hy]
  exact Ultrametric.tsum (mul_nonneg hu hr) fun i ↦ (h i).error

theorem norm_eq (hu : u < 1) (h : RelativelyClose u x y ‖y‖) : ‖x‖ = ‖y‖ :=
  Ultrametric.norm_eq_of_le h.error hu

theorem smul [SeminormedRing A] [Module A E] [IsBoundedSMul A E] {a b : A}
    (ha : RelativelyClose u a b r) (hx : RelativelyClose u x y s) :
    RelativelyClose u (a • x) (b • y) (r * s) := by
  refine ⟨Ultrametric.smul ha.left hx.left, Ultrametric.smul ha.right hx.right,
    Ultrametric.trans (y := b • x) ?_ ?_⟩
  · rw [← sub_smul, ← mul_assoc]
    exact Ultrametric.smul ha.error hx.left
  · rw [← smul_sub, mul_left_comm u r]
    exact Ultrametric.smul ha.right hx.error

end

theorem mul [SeminormedRing A] [IsUltrametricDist A] {a b x y : A}
    (ha : RelativelyClose u a b r) (hx : RelativelyClose u x y s) :
    RelativelyClose u (a * x) (b * y) (r * s) :=
  smul ha hx

theorem one [SeminormedRing A] (h1 : ‖(1 : A)‖ ≤ 1) (hu : 0 ≤ u) :
    RelativelyClose u (1 : A) 1 1 :=
  refl hu h1

theorem pow [SeminormedRing A] [IsUltrametricDist A] (h1 : ‖(1 : A)‖ ≤ 1)
    (hu : 0 ≤ u) {x y : A} (h : RelativelyClose u x y r) (n : ℕ) :
    RelativelyClose u (x ^ n) (y ^ n) (r ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_zero]; exact one h1 hu
  | succ n ih => rw [pow_succ, pow_succ, pow_succ]; exact mul ih h

theorem prod [SeminormedCommRing A] [IsUltrametricDist A] (h1 : ‖(1 : A)‖ ≤ 1)
    (hu : 0 ≤ u) {s : Finset ι} {x y : ι → A} {r : ι → ℝ}
    (h : ∀ i ∈ s, RelativelyClose u (x i) (y i) (r i)) :
    RelativelyClose u (∏ i ∈ s, x i) (∏ i ∈ s, y i) (∏ i ∈ s, r i) := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, Finset.prod_empty]; exact one h1 hu
  | cons i s _ ih =>
    rw [Finset.prod_cons, Finset.prod_cons, Finset.prod_cons]
    exact mul (h i (Finset.mem_cons_self _ _)) (ih fun j hj ↦ h j (Finset.mem_cons_of_mem hj))

theorem inv [NormedDivisionRing A] [IsUltrametricDist A] {x y : A}
    (hu : u < 1) (h : RelativelyClose u x y ‖y‖) : RelativelyClose u x⁻¹ y⁻¹ ‖y‖⁻¹ := by
  refine of_right hu.le (norm_inv y).le ?_
  have he := h.norm_eq hu
  by_cases hy : y = 0
  · subst y; rw [norm_zero, norm_eq_zero] at he; simp [he]
  have hx : x ≠ 0 := norm_ne_zero_iff.mp (he ▸ norm_ne_zero_iff.mpr hy)
  rw [inv_sub_inv' hx hy, norm_mul, norm_mul, norm_inv, norm_inv, he]
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (norm_nonneg _))
  rw [inv_mul_le_iff₀ (norm_pos_iff.mpr hy), mul_comm]
  exact h.symm.error

end RelativelyClose

theorem mul_sub [SeminormedRing A] [IsUltrametricDist A] {a b x y : A}
    (ha : ‖a‖ ≤ r) (hy : ‖y‖ ≤ s) (hab : ‖a - b‖ ≤ u * r) (hxy : ‖x - y‖ ≤ u * s) :
    ‖a * x - b * y‖ ≤ u * (r * s) := by
  apply trans (y := a * y)
  · rw [← _root_.mul_sub, mul_left_comm u r]
    exact mul ha hxy
  · rw [← sub_mul, ← mul_assoc]
    exact mul hab hy

theorem prod_sub [SeminormedCommRing A] [IsUltrametricDist A] (h1 : ‖(1 : A)‖ ≤ 1)
    (hu : 0 ≤ u) {s : Finset ι} {x y : ι → A} {r : ι → ℝ}
    (hx : ∀ i ∈ s, ‖x i‖ ≤ r i) (hy : ∀ i ∈ s, ‖y i‖ ≤ r i)
    (he : ∀ i ∈ s, ‖x i - y i‖ ≤ u * r i) :
    ‖(∏ i ∈ s, x i) - ∏ i ∈ s, y i‖ ≤ u * ∏ i ∈ s, r i :=
  (RelativelyClose.prod h1 hu fun i hi ↦ ⟨hx i hi, hy i hi, he i hi⟩).error

theorem pow_sub [SeminormedRing A] [IsUltrametricDist A] (h1 : ‖(1 : A)‖ ≤ 1)
    (hu : 0 ≤ u) {x y : A} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (he : ‖x - y‖ ≤ u * r) (n : ℕ) :
    ‖x ^ n - y ^ n‖ ≤ u * r ^ n :=
  (RelativelyClose.pow h1 hu ⟨hx, hy, he⟩ n).error

end OAI.Analysis.Nonarchimedean.Ultrametric
end


-- === MODULE OAI.Analysis.Nonarchimedean.Ultrametric.Units ===
section

section

open scoped Ring

namespace OAI.Analysis.Nonarchimedean.Ultrametric

variable {A : Type*} {x y : A} {r s t u : ℝ}

section
variable [SeminormedRing A]

theorem norm_inverse_sub_inverse_le (hx : IsUnit x) (hy : IsUnit y) :
    ‖x⁻¹ʳ - y⁻¹ʳ‖ ≤ ‖x⁻¹ʳ‖ * ‖x - y‖ * ‖y⁻¹ʳ‖ := by
  have hh : x⁻¹ʳ * (y - x) * y⁻¹ʳ = x⁻¹ʳ - y⁻¹ʳ := by
    rw [_root_.mul_sub, sub_mul, Ring.mul_inverse_cancel_right _ _ hy,
      Ring.inverse_mul_cancel _ hx, one_mul]
  rw [← hh, norm_sub_rev x y]
  exact mul (norm_mul_le _ _) le_rfl

theorem norm_inverse_sub_le (hx : IsUnit x) (y : A) :
    ‖x⁻¹ʳ - y‖ ≤ ‖x * y - 1‖ * ‖x⁻¹ʳ‖ := by
  rw [norm_sub_rev, mul_comm]
  have h := norm_mul_le x⁻¹ʳ (x * y - 1)
  rwa [_root_.mul_sub, Ring.inverse_mul_cancel_left _ _ hx, mul_one] at h

theorem norm_inverse_eq [IsUltrametricDist A] (hx : IsUnit x) (h : ‖x * y - 1‖ < 1) :
    ‖x⁻¹ʳ‖ = ‖y‖ :=
  (norm_eq_of_le ((norm_sub_rev _ _).le.trans (norm_inverse_sub_le hx y)) h).symm

end

variable [NormedRing A] [HasSummableGeomSeries A]

theorem isUnit_near_one (h : ‖x - 1‖ < 1) : IsUnit x := by
  have := isUnit_one_sub_of_norm_lt_one ((norm_sub_rev _ _).trans_lt h)
  rwa [sub_sub_cancel] at this

variable [IsUltrametricDist A]

theorem isUnit_of_approx_right_inverse [IsDedekindFiniteMonoid A] (h : ‖x * y - 1‖ < 1) :
    IsUnit x ∧ ‖x⁻¹ʳ‖ = ‖y‖ :=
  have hx := isUnit_of_mul_isUnit_left (isUnit_near_one h)
  ⟨hx, norm_inverse_eq hx h⟩

theorem isUnit_of_approx_inverses {z : A} (h : ‖x * y - 1‖ < 1) (h' : ‖z * x - 1‖ < 1) :
    IsUnit x ∧ ‖x⁻¹ʳ‖ = ‖y‖ := by
  have hx : IsUnit x := by
    obtain ⟨w, hw⟩ := (isUnit_near_one h).exists_right_inv
    obtain ⟨v, hv⟩ := (isUnit_near_one h').exists_left_inv
    exact isUnit_iff_exists_and_exists.mpr
      ⟨⟨y * w, by rwa [← mul_assoc]⟩, ⟨v * z, by rwa [mul_assoc]⟩⟩
  exact ⟨hx, norm_inverse_eq hx h⟩

theorem norm_inverse_le_one_of_near_one [NormOneLeOne A] (h : ‖x - 1‖ < 1) :
    IsUnit x ∧ ‖x⁻¹ʳ‖ ≤ 1 :=
  have hx := isUnit_near_one h
  ⟨hx, (norm_inverse_eq (y := 1) hx (by rwa [mul_one])).le.trans norm_one_le⟩

theorem norm_inverse_eq_of_near (hy : IsUnit y) (h : ‖x - y‖ * ‖y⁻¹ʳ‖ < 1) :
    IsUnit x ∧ ‖x⁻¹ʳ‖ = ‖y⁻¹ʳ‖ := by
  have h' : ‖x * y⁻¹ʳ - 1‖ < 1 := by
    rw [← Ring.mul_inverse_cancel _ hy, ← sub_mul]
    exact (norm_mul_le _ _).trans_lt h
  have hx := hy.ringInverse.mul_right_iff.mp (isUnit_near_one h')
  exact ⟨hx, norm_inverse_eq hx h'⟩

theorem norm_inverse_le_of_near (hy : IsUnit y) (hy' : ‖y⁻¹ʳ‖ ≤ r) (h : ‖x - y‖ * r < 1) :
    IsUnit x ∧ ‖x⁻¹ʳ‖ ≤ r := by
  obtain ⟨hx, hx'⟩ := norm_inverse_eq_of_near hy
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hy' (norm_nonneg _)) h)
  exact ⟨hx, hx'.le.trans hy'⟩

theorem relativelyClose_inverse (hy : IsUnit y) (hy' : ‖y⁻¹ʳ‖ ≤ r) (hu : u < 1)
    (h : ‖x - y‖ * r ≤ u) :
    IsUnit x ∧ RelativelyClose u x⁻¹ʳ y⁻¹ʳ r := by
  obtain ⟨hx, hx'⟩ := norm_inverse_le_of_near hy hy' (h.trans_lt hu)
  refine ⟨hx, hx', hy', (norm_inverse_sub_inverse_le hx hy).trans ?_⟩
  have hr := (norm_nonneg _).trans hy'
  have h₁ : ‖x⁻¹ʳ‖ * ‖x - y‖ ≤ u := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hx' (norm_nonneg _)).trans h
  exact mul_le_mul h₁ hy' (norm_nonneg _) ((mul_nonneg (norm_nonneg _) hr).trans h)

end OAI.Analysis.Nonarchimedean.Ultrametric
end


-- === MODULE OAI.Analysis.Nonarchimedean.Ultraproduct.Map ===
section

section
noncomputable section

open Filter
open scoped Topology Ring

namespace OAI.Analysis.Nonarchimedean.Ultraproduct

variable {ι : Type*} {A : Type*} {R S T : ι → Type*}

section Map

variable [SeminormedRing A] [∀ i, SeminormedCommRing (R i)]
  [∀ i, SeminormedCommRing (S i)] [∀ i, SeminormedCommRing (T i)]

variable {U : Ultrafilter ι}

lemma EventuallyNormBounded.ofFamily (f : ∀ i, ContractiveHom A (R i)) (x : A) :
    EventuallyNormBounded U (fun i => f i x) :=
  ⟨_, Eventually.of_forall fun i => (f i).norm_le x⟩

lemma EventuallyNormBounded.map {x : ∀ i, R i} (hx : EventuallyNormBounded U x) (f : ∀ i, ContractiveHom (R i) (S i)) :
    EventuallyNormBounded U (fun i => f i (x i)) := by
  obtain ⟨C, hC⟩ := hx
  exact ⟨C, hC.mono fun i hi => ((f i).norm_le _).trans hi⟩

variable [∀ i, NormOneLeOne (R i)] [∀ i, NormOneLeOne (S i)] [∀ i, NormOneLeOne (T i)]

variable (U)

public def ofFamily (f : ∀ i, ContractiveHom A (R i)) : ContractiveHom A (Ultraproduct U R) where
  toRingHom := mk.comp ((RingHom.pi fun i => (f i).toRingHom).codRestrict
    (boundedSubring U R) (fun x => EventuallyNormBounded.ofFamily f x))
  norm_le' x := (Represents.mk _).norm_le (Eventually.of_forall fun i => (f i).norm_le x)

lemma ofFamily_represents (f : ∀ i, ContractiveHom A (R i)) (x : A) :
    Represents (fun i => f i x) (ofFamily U f x) :=
  Represents.mk ⟨_, EventuallyNormBounded.ofFamily f x⟩

lemma ofFamily_isometry (f : ∀ i, ContractiveHom A (R i)) (h : ∀ᶠ i in U, Isometry (f i)) :
    Isometry (ofFamily U f) :=
  isometry_iff_dist_eq.mpr fun x y =>
    tendsto_nhds_unique ((ofFamily_represents U f x).dist (ofFamily_represents U f y))
      (tendsto_const_nhds.congr' (h.mono fun _ hi => (hi.dist_eq x y).symm))

section Diagonal

variable (B : Type*) [SeminormedCommRing B] [NormOneLeOne B]

public def diagonal : ContractiveHom B (Ultraproduct U (fun _ => B)) := ofFamily U (fun _ => .id B)

lemma diagonal_isometry : Isometry (diagonal U B) :=
  ofFamily_isometry U (fun _ => .id B) (Eventually.of_forall fun _ => isometry_id)

variable {B}

lemma diagonal_represents (x : B) : Represents (fun _ => x) (diagonal U B x) :=
  ofFamily_represents U (fun _ => .id B) x

@[simp] lemma norm_diagonal (x : B) : ‖diagonal U B x‖ = ‖x‖ :=
  tendsto_nhds_unique (diagonal_represents U x).norm tendsto_const_nhds

lemma diagonal_represents_iff (x : B) (y : ι → B) :
    Represents y (diagonal U B x) ↔ Tendsto y U (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero, (diagonal_represents U x).iff_dist_tendsto]
  simp_rw [dist_comm x]

end Diagonal

lemma exists_map (f : ∀ i, ContractiveHom (R i) (S i)) (a : Ultraproduct U R) :
    ∃ b : Ultraproduct U S, ∀ x, Represents x a → Represents (fun i => f i (x i)) b := by
  obtain ⟨b, hb⟩ := (a.represents.bounded.map f).exists_rep
  exact ⟨b, fun x hx => hb.iff_dist_tendsto.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun i => (f i).dist_le _ _)
      (a.represents.iff_dist_tendsto.mp hx))⟩

public def map (f : ∀ i, ContractiveHom (R i) (S i)) : ContractiveHom (Ultraproduct U R) (Ultraproduct U S) := by
  choose g hg using exists_map U f
  have hg' (a : Ultraproduct U R) := hg a _ a.represents
  exact
    { toFun := g
      map_zero' := (hg _ _ .zero).eq .zero (Eventually.of_forall fun i => (f i).map_zero)
      map_one' := (hg _ _ .one).eq .one (Eventually.of_forall fun i => (f i).map_one)
      map_add' := fun a b =>
        (hg _ _ (a.represents.add b.represents)).eq ((hg' a).add (hg' b))
          (Eventually.of_forall fun i => (f i).map_add _ _)
      map_mul' := fun a b =>
        (hg _ _ (a.represents.mul b.represents)).eq ((hg' a).mul (hg' b))
          (Eventually.of_forall fun i => (f i).map_mul _ _)
      norm_le' := fun a => le_of_tendsto_of_tendsto' (hg' a).norm a.represents.norm
        (fun i => (f i).norm_le _) }

lemma Represents.map {U} {x : ∀ i, R i} {a : Ultraproduct U R}
    (hx : Represents x a) (f : ∀ i, ContractiveHom (R i) (S i)) :
    Represents (fun i => f i (x i)) (Ultraproduct.map U f a) :=
  (Ultraproduct.exists_map U f a).choose_spec x hx

lemma map_isometry (f : ∀ i, ContractiveHom (R i) (S i)) (h : ∀ᶠ i in U, Isometry (f i)) :
    Isometry (map U f) :=
  isometry_iff_dist_eq.mpr fun x y =>
    tendsto_nhds_unique ((x.represents.map f).dist (y.represents.map f))
      ((x.represents.dist y.represents).congr' (h.mono fun _ hi => (hi.dist_eq _ _).symm))

lemma map_id : map U (fun i => .id (R i)) = ContractiveHom.id (Ultraproduct U R) :=
  ContractiveHom.ext fun x => (x.represents.map fun i => .id (R i)).unique x.represents

lemma map_comp (f : ∀ i, ContractiveHom (R i) (S i)) (g : ∀ i, ContractiveHom (S i) (T i)) :
    map U (fun i => (g i).comp (f i)) = (map U g).comp (map U f) :=
  ContractiveHom.ext fun x =>
    (x.represents.map fun i => (g i).comp (f i)).unique ((x.represents.map f).map g)

lemma ofFamily_comp (f : ∀ i, ContractiveHom A (R i)) (g : ∀ i, ContractiveHom (R i) (S i)) :
    ofFamily U (fun i => (g i).comp (f i)) = (map U g).comp (ofFamily U f) :=
  ContractiveHom.ext fun x =>
    (ofFamily_represents U (fun i => (g i).comp (f i)) x).unique ((ofFamily_represents U f x).map g)

lemma map_congr (f g : ∀ i, ContractiveHom (R i) (S i)) (h : ∀ᶠ i in U, f i = g i) :
    map U f = map U g :=
  ContractiveHom.ext fun x =>
    (x.represents.map f).eq (x.represents.map g) (h.mono fun _ hi => DFunLike.congr_fun hi _)

end Map

namespace Represents

lemma isUnit [∀ i, SeminormedCommRing (R i)] [∀ i, NormOneLeOne (R i)]
    {U : Ultrafilter ι} {x : ∀ i, R i} {a : Ultraproduct U R}
    (hx : Represents x a) (hu : ∀ᶠ i in U, IsUnit (x i)) (hi : EventuallyNormBounded U fun i => (x i)⁻¹ʳ) :
    IsUnit a := by
  obtain ⟨b, hb⟩ := hi.exists_rep
  exact .of_mul_eq_one b ((hx.mul hb).eq .one (hu.mono fun _ => Ring.mul_inverse_cancel _))

variable [∀ i, NormedCommRing (R i)] [∀ i, NormOneLeOne (R i)]
  [∀ i, IsUltrametricDist (R i)] [∀ i, HasSummableGeomSeries (R i)]
  {U : Ultrafilter ι} {x : ∀ i, R i} {a : Ultraproduct U R}

lemma isUnit_iff (hx : Represents x a) :
    IsUnit a ↔ (∀ᶠ i in U, IsUnit (x i)) ∧ EventuallyNormBounded U (fun i => (x i)⁻¹ʳ) := by
  refine ⟨fun ha => ?_, fun h => hx.isUnit h.1 h.2⟩
  have h := ((hx.mul a⁻¹ʳ.represents).sub .one).eventually_norm_lt (r := 1) (by
    rw [Ring.mul_inverse_cancel _ ha, sub_self, norm_zero]
    exact zero_lt_one)
  refine ⟨h.mono fun _ hi => (Ultrametric.isUnit_of_approx_right_inverse hi).1, ?_⟩
  obtain ⟨C, hC⟩ := a⁻¹ʳ.represents.bounded
  exact ⟨C, (h.and hC).mono fun _ hi =>
    (Ultrametric.isUnit_of_approx_right_inverse hi.1).2.le.trans hi.2⟩

lemma eventually_isUnit (hx : Represents x a) (ha : IsUnit a) : ∀ᶠ i in U, IsUnit (x i) :=
  (hx.isUnit_iff.mp ha).1

lemma inverse (hx : Represents x a) (ha : IsUnit a) : Represents (fun i => (x i)⁻¹ʳ) a⁻¹ʳ := by
  obtain ⟨hu, hi⟩ := hx.isUnit_iff.mp ha
  obtain ⟨b, hb⟩ := hi.exists_rep
  have h := (hx.mul hb).eq .one (hu.mono fun _ => Ring.mul_inverse_cancel _)
  rwa [← mul_one a⁻¹ʳ, ← h, Ring.inverse_mul_cancel_left _ _ ha]

end Represents

end OAI.Analysis.Nonarchimedean.Ultraproduct
end


-- === MODULE OAI.Analysis.Nonarchimedean.Saturation.Ultrapower ===
section

open OAI.Analysis.Nonarchimedean Ultraproduct

open Filter
open scoped Topology

namespace OAI.Analysis.Nonarchimedean.Saturation

universe u

section AlgClosed

open Polynomial

variable {K : Type*} [NormedField K] [IsAlgClosed K]

private lemma root_exists [IsUltrametricDist K]
    (d : ℕ) (hd : 0 < d) (a : ℕ → K) :
    ∃ r, r ^ d + ∑ j ∈ Finset.range d, a j * r ^ j = 0 ∧
      ∀ c : ℝ, 1 ≤ c → (∀ j < d, ‖a j‖ ≤ c) → ‖r‖ ≤ c := by
  let P : K[X] := X ^ d + ∑ j ∈ Finset.range d, C (a j) * X ^ j
  have hp : P.coeff d = 1 := by
    simp [P, finsetSum_coeff]
  have hdeg := le_degree_of_ne_zero (show P.coeff d ≠ 0 by simp [hp])
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P
    (ne_of_gt (lt_of_lt_of_le (by exact_mod_cast hd) hdeg))
  simp only [P, IsRoot.def, eval_add, eval_finsetSum, eval_mul, eval_pow, eval_X, eval_C] at hr
  refine ⟨r, hr, fun c hc ha => le_of_not_gt fun h => ?_⟩
  have hle : ‖r‖ ^ d ≤ c * ‖r‖ ^ (d - 1) := by
    rw [← norm_pow, eq_neg_of_add_eq_zero_left hr, norm_neg]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j hj => ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul (ha j (Finset.mem_range.mp hj))
      (pow_le_pow_right₀ (hc.trans h.le) (Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)))
      (by positivity) (by positivity)
  have hpos : 0 < ‖r‖ := zero_lt_one.trans (lt_of_le_of_lt hc h)
  have hlt := hle.trans_lt (mul_lt_mul_of_pos_right h (pow_pos hpos _))
  rw [← pow_succ', Nat.sub_add_cancel hd] at hlt
  exact lt_irrefl _ hlt

private lemma ultrapower_isAlgClosed [IsUltrametricDist K] :
    IsAlgClosed (Ultraproduct (Filter.hyperfilter ℕ) (fun _ => K)) := by
  apply IsAlgClosed.of_exists_root
  intro p hp hi
  let a i j := (p.coeff j).rep i
  let d := p.natDegree
  choose r hr hc using fun i => root_exists d hi.natDegree_pos (a i)
  let c := 1 + ∑ j ∈ Finset.range d, ‖p.coeff j‖
  have h : ∀ᶠ i in (Filter.hyperfilter ℕ), ∀ j < d, ‖a i j‖ ≤ c := by
    refine (eventually_all_finite (Set.finite_Iio d)).mpr fun j hj =>
      ((p.coeff j).represents.eventually_norm_lt (r := c) ?_).mono fun _ => le_of_lt
    exact (Finset.single_le_sum (f := fun k => ‖p.coeff k‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr hj)).trans_lt
      (lt_add_of_pos_left _ zero_lt_one)
  obtain ⟨x, hx⟩ := EventuallyNormBounded.exists_rep (U := (Filter.hyperfilter ℕ)) (x := r)
    ⟨c, h.mono fun i => hc i c (le_add_of_nonneg_right (by positivity))⟩
  have hs : Represents (fun i => ∑ j ∈ Finset.range d, a i j * r i ^ j)
      (∑ j ∈ Finset.range d, p.coeff j * x ^ j) := Represents.sum fun j _ =>
    (p.coeff j).represents.mul (hx.pow j)
  refine ⟨x, ?_⟩
  rw [hp.as_sum]
  simp only [eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
  exact ((hx.pow d).add hs).eq Represents.zero (Eventually.of_forall hr)

end AlgClosed

section Setup

public def IsMetricUltrapower {E Ω : Type*} [NormedField E] [NormedField Ω]
    (j : E →+* Ω) : Prop :=
  ∃ g : IsometricRingEquiv (Ultraproduct (Filter.hyperfilter ℕ) (fun _ => E)) Ω, ∀ x, g (Ultraproduct.diagonal (Filter.hyperfilter ℕ) E x) = j x

private theorem diagonalStable_range {E K : Type*} [NormedField E] [NormedField K]
    (f : ContractiveHom E K) :
    ∃ s : Saturation (Ultraproduct (Filter.hyperfilter ℕ) (fun _ => K)),
      s.DiagonalStable (Ultraproduct.map (Filter.hyperfilter ℕ) (fun _ => f)).toRingHom.fieldRange := by
  apply Saturation.Ultrapower.exists_diagonalStable (· ∈ Set.range f)
  intro z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, x.represents.map (fun _ => f), Eventually.of_forall fun _ => ⟨_, rfl⟩⟩
  · rintro ⟨v, hv, hv'⟩
    obtain ⟨x, hx⟩ := Eventually.choice (r := fun n x => f x = v n) hv'
    have hb : EventuallyNormBounded (Filter.hyperfilter ℕ) x := by
      obtain ⟨c, hc⟩ := hv.bounded
      exact ⟨c, (hx.and hc).mono fun n h => by rw [← f.norm_map, h.1]; exact h.2⟩
    obtain ⟨y, hy⟩ := hb.exists_rep
    exact ⟨y, (hy.map (fun _ => f)).eq hv hx⟩

private theorem exists_algClosed_extension (F : Type u)
    [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] :
    ∃ (K : Type u) (_ : NormedField K), IsUltrametricDist K ∧ IsAlgClosed K ∧
      Nonempty (ContractiveHom F K) := by
  let := spectralNorm.normedField F (AlgebraicClosure F)
  refine ⟨AlgebraicClosure F, inferInstance, ⟨fun x y z => ?_⟩, inferInstance,
    ⟨algebraMap F _, fun x => (spectralNorm_extends (L := AlgebraicClosure F) x).le⟩⟩
  simp only [dist_eq_norm]
  simpa only [sub_add_sub_cancel] using!
    (isNonarchimedean_spectralNorm (K := F) (x-y) (y-z))

private noncomputable def isoRange {K L : Type*} [NormedField K] [NormedField L]
    (f : ContractiveHom K L) : IsometricRingEquiv K f.toRingHom.fieldRange :=
  ⟨f.toRingHom.rangeRestrictFieldEquiv, f.norm_map⟩

theorem exists_metricUltrapower (F : Type u)
    [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] :
    ∃ (Z : Type u) (_ : NormedField Z), IsUltrametricDist Z ∧ IsAlgClosed Z ∧
      CompleteSpace Z ∧
      ∃ (E Ω : Subfield Z) (h : E ≤ Ω) (s : Saturation Z), Nonempty (IsometricRingEquiv F E) ∧
        IsMetricUltrapower (Subfield.inclusion h) ∧ s.DiagonalStable Ω := by
  obtain ⟨K, _, hK, hK', f⟩ := exists_algClosed_extension F
  obtain ⟨f⟩ := f
  let Z := Ultraproduct (Filter.hyperfilter ℕ) (fun _ => K)
  let j := (Ultraproduct.diagonal (Filter.hyperfilter ℕ) K).comp f
  let E := j.toRingHom.fieldRange
  let e : IsometricRingEquiv F E := isoRange j
  let g : ContractiveHom E K := f.comp e.symm.hom
  let G := Ultraproduct.map (Filter.hyperfilter ℕ) (fun _ => g)
  let Ω := G.toRingHom.fieldRange
  obtain ⟨s, hs⟩ := diagonalStable_range g
  have hG (x : E) : G (Ultraproduct.diagonal (Filter.hyperfilter ℕ) E x) = x := by
    have he : Ultraproduct.diagonal (Filter.hyperfilter ℕ) K (g x) = x :=
      congrArg Subtype.val (e.apply_symm_apply x)
    exact (((Ultraproduct.diagonal_represents (Filter.hyperfilter ℕ) x).map fun _ => g).unique
      (Ultraproduct.diagonal_represents (Filter.hyperfilter ℕ) (g x))).trans he
  have hle : E ≤ Ω := fun x hx => ⟨_, hG ⟨x, hx⟩⟩
  have : SphericallyComplete Z := Ultraproduct.sphericallyComplete_of_tendsto _
    (tendsto_id'.mpr Nat.hyperfilter_le_atTop)
  exact ⟨Z, inferInstance, inferInstance, ultrapower_isAlgClosed, inferInstance,
    E, Ω, hle, s, ⟨e⟩, ⟨isoRange G, fun x => Subtype.ext (hG x)⟩, hs⟩

end Setup

public def HasNormApproximation {E : Type u} {Ω : Type*} [NormedField E] [NormedField Ω]
    (j : E →+* Ω) : Prop :=
  ∃ (A : Type u) (_ : CommRing A) (i : E →+* A) (f : ℕ → (A →+* E)) (g : A →+* Ω)
    (F : Filter ℕ),
    (∀ x, g (i x) = j x) ∧ (∀ n x, f n (i x) = x) ∧
      Function.Surjective g ∧ F.NeBot ∧
      ∀ a, Tendsto (fun n => ‖f n a‖) F (𝓝 ‖g a‖)

theorem IsMetricUltrapower.hasNormApproximation {E Ω : Type*} [NormedField E] [NormedField Ω]
    {j : E →+* Ω} (h : IsMetricUltrapower j) : HasNormApproximation j := by
  obtain ⟨e, he⟩ := h
  let A := Ultraproduct.boundedSubring (Filter.hyperfilter ℕ) (fun _ => E)
  let i : E →+* A := (RingHom.pi fun _ => RingHom.id E).codRestrict _ fun x =>
    (Ultraproduct.diagonal_represents (Filter.hyperfilter ℕ) x).bounded
  refine ⟨A, inferInstance, i, fun n => (Pi.evalRingHom _ n).comp A.subtype,
    e.hom.toRingHom.comp Ultraproduct.mk, (Filter.hyperfilter ℕ), fun x => ?_, fun _ _ => rfl,
    e.surjective.comp Ultraproduct.mk_surjective, inferInstance, fun a => ?_⟩
  · exact he x
  · change Tendsto _ _ (𝓝 ‖e (Ultraproduct.mk a)‖)
    rw [e.norm_map]
    exact (Represents.mk a).norm

end OAI.Analysis.Nonarchimedean.Saturation
end


-- === MODULE OAI.RingTheory.Frobenius.PBasis ===
section

section

namespace OAI.RingTheory.Frobenius

noncomputable section

variable {p : ℕ} {ι : Type*}

section Monomial

variable {M N : Type*} [CommMonoid M] [CommMonoid N]

public def pMonomial [Finite ι] (x : ι → M) (e : ι → Fin p) : M :=
  letI := Fintype.ofFinite ι
  ∏ i, x i ^ (e i).val

theorem pMonomial_eq [inst : Fintype ι] (x : ι → M) (e : ι → Fin p) :
    pMonomial x e = ∏ i, x i ^ (e i).val := by
  unfold pMonomial
  rw [Subsingleton.elim (Fintype.ofFinite ι) inst]

variable [Finite ι]

@[simp] theorem pMonomial_zero [NeZero p] (x : ι → M) :
    pMonomial x (0 : ι → Fin p) = 1 := by
  let := Fintype.ofFinite ι
  simp [pMonomial_eq]

theorem pMonomial_single [NeZero p] [DecidableEq ι] (x : ι → M) (i : ι) (a : Fin p) :
    pMonomial x (Pi.single i a) = x i ^ a.val := by
  let := Fintype.ofFinite ι
  rw [pMonomial_eq, Finset.prod_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, Fin.val_zero, pow_zero]
  · simp

@[simp] theorem pMonomial_single_one [Fact (1 < p)] [DecidableEq ι] (x : ι → M) (i : ι) :
    pMonomial x (Pi.single i (1 : Fin p)) = x i := by
  rw [pMonomial_single, Fin.val_one', Nat.mod_eq_of_lt Fact.out, pow_one]

theorem map_pMonomial {F : Type*} [FunLike F M N] [MonoidHomClass F M N]
    (f : F) (x : ι → M) (e : ι → Fin p) :
    f (pMonomial x e) = pMonomial (fun i => f (x i)) e := by
  let := Fintype.ofFinite ι
  simp only [pMonomial_eq, map_prod, map_pow]

@[simp] theorem pMonomial_one (e : ι → Fin p) :
    pMonomial (1 : ι → M) e = 1 := by
  let := Fintype.ofFinite ι
  simp [pMonomial_eq]

theorem pMonomial_mul (x y : ι → M) (e : ι → Fin p) :
    pMonomial (x * y) e = pMonomial x e * pMonomial y e := by
  let := Fintype.ofFinite ι
  simp only [pMonomial_eq, Pi.mul_apply, mul_pow, Finset.prod_mul_distrib]

theorem pMonomial_pow (x : ι → M) (k : ℕ) (e : ι → Fin p) :
    pMonomial (x ^ k) e = pMonomial x e ^ k :=
  (map_pMonomial (powMonoidHom k) x e).symm

end Monomial

variable {R S : Type*} [CommRing R] [CommRing S]
variable [Finite ι]

public def pSum (p : ℕ) (x : ι → R) (c : (ι → Fin p) → R) : R :=
  letI := Fintype.ofFinite (ι → Fin p)
  ∑ e, c e ^ p * pMonomial x e

theorem pSum_eq (p : ℕ) [inst : Fintype (ι → Fin p)]
    (x : ι → R) (c : (ι → Fin p) → R) :
    pSum p x c = ∑ e, c e ^ p * pMonomial x e := by
  unfold pSum
  rw [Subsingleton.elim (Fintype.ofFinite (ι → Fin p)) inst]

public def IsPIndependent (p : ℕ) (x : ι → R) : Prop :=
  Function.Injective (pSum p x)

public def IsPSpanning (p : ℕ) (x : ι → R) : Prop :=
  Function.Surjective (pSum p x)

public def IsPBasis (p : ℕ) (x : ι → R) : Prop :=
  Function.Bijective (pSum p x)

theorem isPBasis_iff (p : ℕ) (x : ι → R) :
    IsPBasis p x ↔ IsPIndependent p x ∧ IsPSpanning p x :=
  Iff.rfl

variable {x : ι → R}

theorem IsPBasis.independent (h : IsPBasis p x) : IsPIndependent p x :=
  h.1

theorem IsPBasis.spanning (h : IsPBasis p x) : IsPSpanning p x :=
  h.2

theorem IsPBasis.injective_pSum (h : IsPBasis p x) : Function.Injective (pSum p x) :=
  h.1

theorem IsPBasis.surjective_pSum (h : IsPBasis p x) : Function.Surjective (pSum p x) :=
  h.2

theorem IsPIndependent.injective_pSum (h : IsPIndependent p x) :
    Function.Injective (pSum p x) := h

theorem IsPSpanning.surjective_pSum (h : IsPSpanning p x) :
    Function.Surjective (pSum p x) := h

public def IsPBasis.coeff (h : IsPBasis p x) (r : R) : (ι → Fin p) → R :=
  (Equiv.ofBijective (pSum p x) h).symm r

@[simp] theorem IsPBasis.coeff_pSum (h : IsPBasis p x) (c : (ι → Fin p) → R) :
    h.coeff (pSum p x c) = c :=
  (Equiv.ofBijective _ h).symm_apply_apply _

@[simp] theorem IsPBasis.pSum_coeff (h : IsPBasis p x) (r : R) :
    pSum p x (h.coeff r) = r :=
  (Equiv.ofBijective _ h).apply_symm_apply _

theorem IsPBasis.coeff_injective (h : IsPBasis p x) :
    Function.Injective h.coeff :=
  (Equiv.ofBijective _ h).symm.injective

theorem IsPBasis.coeff_eq_iff (h : IsPBasis p x) (r : R) (c : (ι → Fin p) → R) :
    h.coeff r = c ↔ r = pSum p x c :=
  (Equiv.ofBijective _ h).symm_apply_eq

theorem map_pSum {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (f : F) (p : ℕ) (x : ι → R) (c : (ι → Fin p) → R) :
    f (pSum p x c) = pSum p (fun i => f (x i)) (fun e => f (c e)) := by
  let := Fintype.ofFinite (ι → Fin p)
  simp only [pSum_eq, map_sum, map_mul, map_pow, map_pMonomial]

theorem IsPBasis.map_coeff {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (h : IsPBasis p x) (f : F) (hx : IsPBasis p (fun i => f (x i)))
    (r : R) (e : ι → Fin p) :
    f (h.coeff r e) = hx.coeff (f r) e := by
  exact congrFun
    ((hx.coeff_eq_iff _ (fun e => f (h.coeff r e))).2
      (by rw [← map_pSum, h.pSum_coeff])).symm _

theorem pSum_smul (p : ℕ) (x : ι → R) (r : R) (c : (ι → Fin p) → R) :
    pSum p x (r • c) = r ^ p * pSum p x c := by
  let := Fintype.ofFinite (ι → Fin p)
  simp only [pSum_eq, Pi.smul_apply, smul_eq_mul, mul_pow, mul_assoc, Finset.mul_sum]

theorem IsPBasis.coeff_pow_mul (h : IsPBasis p x) (a r : R) :
    h.coeff (a ^ p * r) = a • h.coeff r :=
  (h.coeff_eq_iff _ _).2 (by rw [pSum_smul, h.pSum_coeff])

theorem IsPIndependent.of_map {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F)
    (h : IsPIndependent p (fun i => f (x i))) (hf : Function.Injective f) :
    IsPIndependent p x := by
  intro a b hab
  have h' := congrArg f hab
  rw [map_pSum, map_pSum] at h'
  exact funext fun e => hf (congrFun (h h') e)

theorem IsPSpanning.map {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F)
    (h : IsPSpanning p x) (hf : Function.Surjective f) :
    IsPSpanning p (fun i => f (x i)) := by
  intro s
  obtain ⟨r, rfl⟩ := hf s
  obtain ⟨c, rfl⟩ := h r
  exact ⟨_, (map_pSum f _ x c).symm⟩

theorem IsPIndependent.map {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F)
    (h : IsPIndependent p x) (hf : Function.Bijective f) :
    IsPIndependent p (fun i => f (x i)) := by
  intro a b hab
  choose a' ha using fun e => hf.2 (a e)
  choose b' hb using fun e => hf.2 (b e)
  rw [← funext ha, ← funext hb] at hab ⊢
  rw [← map_pSum, ← map_pSum] at hab
  rw [h (hf.1 hab)]

theorem IsPBasis.map {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F)
    (h : IsPBasis p x) (hf : Function.Bijective f) :
    IsPBasis p (fun i => f (x i)) :=
  ⟨h.independent.map f hf, h.spanning.map f hf.2⟩

section Single

@[simp] theorem pSum_zero (p : ℕ) [NeZero p] (x : ι → R) :
    pSum p x 0 = 0 := by
  let := Fintype.ofFinite (ι → Fin p)
  simp [pSum_eq, NeZero.ne]

theorem pSum_single (p : ℕ) [NeZero p] [DecidableEq (ι → Fin p)] (x : ι → R)
    (e : ι → Fin p) (r : R) :
    pSum p x (Pi.single e r) = r ^ p * pMonomial x e := by
  let := Fintype.ofFinite (ι → Fin p)
  rw [pSum_eq, Finset.sum_eq_single e, Pi.single_eq_same]
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi, zero_pow (NeZero.ne p), zero_mul]
  · simp

@[simp] theorem IsPBasis.coeff_zero [NeZero p] (h : IsPBasis p x) :
    h.coeff 0 = 0 :=
  (h.coeff_eq_iff _ _).2 (pSum_zero p x).symm

section
variable [NeZero p] [DecidableEq (ι → Fin p)]

theorem IsPBasis.coeff_pMonomial (h : IsPBasis p x) (e : ι → Fin p) :
    h.coeff (pMonomial x e) = Pi.single e 1 :=
  (h.coeff_eq_iff _ _).2 (by rw [pSum_single, one_pow, one_mul])

theorem IsPBasis.coeff_one (h : IsPBasis p x) :
    h.coeff 1 = Pi.single 0 1 := by
  simpa only [pMonomial_zero] using h.coeff_pMonomial 0

theorem IsPBasis.coeff_pow (h : IsPBasis p x) (r : R) :
    h.coeff (r ^ p) = Pi.single 0 r :=
  (h.coeff_eq_iff _ _).2 (by rw [pSum_single, pMonomial_zero, mul_one])

end

theorem IsPBasis.coeff_self [Fact (1 < p)] [DecidableEq ι] [DecidableEq (ι → Fin p)]
    (h : IsPBasis p x) (i : ι) :
    h.coeff (x i) = Pi.single (Pi.single i 1) 1 := by
  rw [← h.coeff_pMonomial, pMonomial_single_one]

theorem IsPIndependent.pow_injective [NeZero p] (h : IsPIndependent p x) :
    Function.Injective (fun r : R => r ^ p) := by
  classical
  intro a b hab
  change a ^ p = b ^ p at hab
  have : (Pi.single 0 a : (ι → Fin p) → R) = Pi.single 0 b :=
    h (by rw [pSum_single, pSum_single, hab])
  simpa only [Pi.single_eq_same] using congrFun this 0

end Single

theorem IsPIndependent.isReduced [Fact (1 < p)] (h : IsPIndependent p x) :
    IsReduced R := by
  have hp : 2 ≤ p := (Fact.out : 1 < p)
  refine ⟨?_⟩
  rintro r ⟨n, hn⟩
  induction n with
  | zero =>
    have : r ^ 1 = 0 := pow_eq_zero_of_le (by decide : 0 ≤ 1) hn
    rwa [pow_one] at this
  | succ n ih =>
    cases n with
    | zero => rwa [pow_one] at hn
    | succ n =>
      apply ih
      apply h.pow_injective
      change (r ^ (n + 1)) ^ p = 0 ^ p
      rw [zero_pow (NeZero.ne _), ← pow_mul]
      exact pow_eq_zero_of_le
        (le_trans (by omega) (Nat.mul_le_mul_left (n + 1) hp)) hn

theorem IsPBasis.isReduced [Fact (1 < p)] (h : IsPBasis p x) :
    IsReduced R :=
  h.independent.isReduced

public class IsFrobeniusExponent (R : Type*) [CommRing R] (p : ℕ) : Prop where
  add_pow : ∀ a b : R, (a + b) ^ p = a ^ p + b ^ p

public instance (priority := 100) [ExpChar R p] : IsFrobeniusExponent R p :=
  ⟨fun a b => add_pow_expChar a b p⟩

public instance [ExpChar R p] (n : ℕ) : IsFrobeniusExponent R (p ^ n) :=
  ⟨fun a b => add_pow_expChar_pow a b p n⟩

public instance : IsFrobeniusExponent R 1 :=
  ⟨fun a b => by simp⟩

public def frobeniusPower (R : Type*) [CommRing R] (p : ℕ) [IsFrobeniusExponent R p] [NeZero p] :
    R →+* R where
  toFun a := a ^ p
  map_one' := one_pow _
  map_mul' _ _ := mul_pow ..
  map_zero' := zero_pow (NeZero.ne _)
  map_add' := IsFrobeniusExponent.add_pow

theorem frobeniusPower_apply (p : ℕ) [IsFrobeniusExponent R p] [NeZero p] (a : R) :
    frobeniusPower R p a = a ^ p := rfl

theorem pSum_add (p : ℕ) [IsFrobeniusExponent R p] (x : ι → R) (a b : (ι → Fin p) → R) :
    pSum p x (a + b) = pSum p x a + pSum p x b := by
  let := Fintype.ofFinite (ι → Fin p)
  simp only [pSum_eq, Pi.add_apply, IsFrobeniusExponent.add_pow, add_mul, Finset.sum_add_distrib]

public def pSumHom (p : ℕ) [IsFrobeniusExponent R p] [NeZero p] (x : ι → R) :
    ((ι → Fin p) → R) →+ R where
  toFun := pSum p x
  map_zero' := pSum_zero _ _
  map_add' := pSum_add _ _

section
variable (p : ℕ) [IsFrobeniusExponent R p] [NeZero p] (x : ι → R)

theorem pSumHom_apply (a : (ι → Fin p) → R) : pSumHom p x a = pSum p x a := rfl

theorem pSum_neg (a : (ι → Fin p) → R) : pSum p x (-a) = -pSum p x a :=
  map_neg (pSumHom p x) _

theorem pSum_sub (a b : (ι → Fin p) → R) :
    pSum p x (a - b) = pSum p x a - pSum p x b :=
  map_sub (pSumHom p x) _ _

theorem pSum_sum {J : Type*} (s : Finset J) (a : J → (ι → Fin p) → R) :
    pSum p x (∑ j ∈ s, a j) = ∑ j ∈ s, pSum p x (a j) :=
  map_sum (pSumHom p x) _ _

theorem isPIndependent_iff :
    IsPIndependent p x ↔ ∀ c, pSum p x c = 0 → c = 0 := by
  constructor
  · intro h c hc
    exact h (hc.trans (pSum_zero _ _).symm)
  · intro h a b hab
    exact sub_eq_zero.mp (h (a - b) (by rw [pSum_sub, hab, sub_self]))

end

variable [IsFrobeniusExponent R p]

theorem IsPBasis.coeff_add (h : IsPBasis p x) (a b : R) :
    h.coeff (a + b) = h.coeff a + h.coeff b :=
  (h.coeff_eq_iff _ _).2 (by rw [pSum_add, h.pSum_coeff, h.pSum_coeff])

public def IsPBasis.coeffEquiv (h : IsPBasis p x) : R ≃+ ((ι → Fin p) → R) where
  toFun := h.coeff
  invFun := pSum p x
  left_inv := h.pSum_coeff
  right_inv := h.coeff_pSum
  map_add' := h.coeff_add

theorem IsPBasis.coeff_neg (h : IsPBasis p x) (a : R) :
    h.coeff (-a) = -h.coeff a :=
  map_neg h.coeffEquiv _

theorem IsPBasis.coeff_sub (h : IsPBasis p x) (a b : R) :
    h.coeff (a - b) = h.coeff a - h.coeff b :=
  map_sub h.coeffEquiv _ _

theorem IsPBasis.coeff_sum (h : IsPBasis p x) {J : Type*} (s : Finset J) (a : J → R) :
    h.coeff (∑ j ∈ s, a j) = ∑ j ∈ s, h.coeff (a j) :=
  map_sum h.coeffEquiv _ _

end

end OAI.RingTheory.Frobenius
end


-- === MODULE OAI.RingTheory.Frobenius.Field ===
section

noncomputable section

namespace OAI.RingTheory.Frobenius

section Field

public def pRank (p : ℕ) (K : Type*) [Field K] : ℕ∞ :=
  ⨆ (n : ℕ) (x : Fin n → K) (_ : IsPIndependent p x), (n : ℕ∞)

variable {K L : Type*} [Field K] [Field L] {p : ℕ}

theorem pRank_le_iff {m : ℕ∞} :
    pRank p K ≤ m ↔ ∀ (n : ℕ) (x : Fin n → K),
      IsPIndependent p x → (n : ℕ∞) ≤ m := by
  simp only [pRank, iSup_le_iff]

public def pField (p : ℕ) (s : Set K) : Subfield K :=
  Subfield.closure (Set.range (· ^ p) ∪ s)

section

variable {s t : Set K}

theorem subset_pField : s ⊆ pField p s :=
  fun _ ha => Subfield.subset_closure (.inr ha)

theorem pow_mem_pField (p : ℕ) (s : Set K) (a : K) :
    a ^ p ∈ pField p s :=
  Subfield.subset_closure (.inl ⟨a, rfl⟩)

theorem pField_le {S : Subfield K} :
    pField p s ≤ S ↔ (∀ a : K, a ^ p ∈ S) ∧ s ⊆ S := by
  rw [pField, Subfield.closure_le, Set.union_subset_iff, Set.range_subset_iff]
  rfl

theorem pField_le_pField : pField p s ≤ pField p t ↔ s ⊆ pField p t := by
  rw [pField_le, and_iff_right (pow_mem_pField p t)]

theorem pField_mono (h : s ⊆ t) : pField p s ≤ pField p t :=
  pField_le_pField.mpr (h.trans subset_pField)

theorem pField_univ (p : ℕ) (K : Type*) [Field K] :
    pField p (Set.univ : Set K) = ⊤ :=
  top_unique fun _ _ => subset_pField trivial

theorem pField_union (p : ℕ) (s t : Set K) :
    pField p (s ∪ t) = pField p s ⊔ pField p t := by
  refine le_antisymm ?_ (sup_le (pField_mono Set.subset_union_left)
    (pField_mono Set.subset_union_right))
  rw [pField_le, Set.union_subset_iff]
  have hs : pField p s ≤ pField p s ⊔ pField p t := le_sup_left
  have ht : pField p t ≤ pField p s ⊔ pField p t := le_sup_right
  exact ⟨fun _ => hs (pow_mem_pField p _ _),
    fun _ ha => hs (subset_pField ha), fun _ ha => ht (subset_pField ha)⟩

theorem pField_map_le {f : K →+* L} {u : Set L}
    (h : ∀ a ∈ s, f a ∈ pField p u) :
    (pField p s).map f ≤ pField p u := by
  rw [Subfield.map_le_iff_le_comap, pField_le]
  refine ⟨fun a => ?_, h⟩
  change f (a ^ p) ∈ pField p u
  rw [map_pow]
  exact pow_mem_pField p _ _

end

variable [Fact p.Prime] [CharP K p] {ι : Type*} [Finite ι] {x : ι → K}

theorem frobenius_fieldRange_le_pField (s : Set K) :
    (frobenius K p).fieldRange ≤ pField p s := by
  rintro _ ⟨a, rfl⟩
  exact pow_mem_pField p s a

theorem pField_empty :
    pField p ∅ = (frobenius K p).fieldRange :=
  le_antisymm (pField_le.mpr ⟨fun a => ⟨a, rfl⟩, Set.empty_subset _⟩)
    (frobenius_fieldRange_le_pField ∅)

private def coeffCast :
    ((ι → Fin p) → K) ≃ ((ι → Fin p) → (frobenius K p).fieldRange) :=
  Equiv.piCongrRight fun _ => (frobenius K p).rangeRestrictFieldEquiv.toEquiv

private theorem sum_coeffCast [Fintype (ι → Fin p)] (x : ι → K)
    (c : (ι → Fin p) → K) :
    ∑ e, coeffCast c e • pMonomial x e = pSum p x c :=
  (pSum_eq p x c).symm

theorem isPIndependent_iff_linearIndependent :
    IsPIndependent p x ↔
      LinearIndependent (frobenius K p).fieldRange (pMonomial (p := p) x) := by
  let := Fintype.ofFinite (ι → Fin p)
  rw [Fintype.linearIndependent_iffₛ]
  constructor
  · intro h a b
    obtain ⟨a, rfl⟩ := coeffCast.surjective a
    obtain ⟨b, rfl⟩ := coeffCast.surjective b
    rw [sum_coeffCast, sum_coeffCast]
    intro he
    rw [h he]
    intro; rfl
  · intro h a b he
    apply coeffCast.injective
    exact funext (h _ _ (by rw [sum_coeffCast, sum_coeffCast, he]))

theorem mem_span_pMonomial {a : K} :
    a ∈ Submodule.span (frobenius K p).fieldRange
      (Set.range (pMonomial (p := p) x)) ↔ ∃ c, pSum p x c = a := by
  let := Fintype.ofFinite (ι → Fin p)
  rw [Submodule.mem_span_range_iff_exists_fun,
      coeffCast.surjective.exists]
  simp only [sum_coeffCast]

theorem isPSpanning_iff_span_eq_top :
    IsPSpanning p x ↔
      Submodule.span (frobenius K p).fieldRange
        (Set.range (pMonomial (p := p) x)) = ⊤ := by
  rw [eq_top_iff]
  exact ⟨fun h a _ => mem_span_pMonomial.mpr (h a),
    fun h _ => mem_span_pMonomial.mp (h trivial)⟩

theorem IsPIndependent.linearIndependent (h : IsPIndependent p x) :
    LinearIndependent (frobenius K p).fieldRange (pMonomial (p := p) x) :=
  isPIndependent_iff_linearIndependent.mp h

theorem IsPSpanning.span_eq_top (h : IsPSpanning p x) :
    Submodule.span (frobenius K p).fieldRange
      (Set.range (pMonomial (p := p) x)) = ⊤ :=
  isPSpanning_iff_span_eq_top.mp h

public def IsPBasis.fieldBasis (h : IsPBasis p x) :
    Module.Basis (ι → Fin p) (frobenius K p).fieldRange K :=
  Module.Basis.mk h.independent.linearIndependent
    h.spanning.span_eq_top.ge

theorem IsPBasis.fieldBasis_apply (h : IsPBasis p x) (e : ι → Fin p) :
    h.fieldBasis e = pMonomial x e :=
  Module.Basis.mk_apply _ _ _

theorem IsPBasis.fieldBasis_repr (h : IsPBasis p x) (a : K) (e : ι → Fin p) :
    (h.fieldBasis.repr a e : K) = h.coeff a e ^ p := by
  let := Fintype.ofFinite (ι → Fin p)
  have h₁ := h.fieldBasis.repr_sum_self (coeffCast (h.coeff a))
  simp only [h.fieldBasis_apply, sum_coeffCast, h.pSum_coeff] at h₁
  exact congrArg Subtype.val (congrFun h₁ e)

theorem IsPSpanning.finite_over_frobenius (h : IsPSpanning p x) :
    Module.Finite (frobenius K p).fieldRange K := by
  constructor
  rw [← h.span_eq_top]
  exact Submodule.fg_span (Set.finite_range _)

theorem IsPBasis.finrank_frobenius (h : IsPBasis p x) :
    Module.finrank (frobenius K p).fieldRange K = p ^ Nat.card ι := by
  rw [Module.finrank_eq_nat_card_basis h.fieldBasis,
    Nat.card_fun, Nat.card_fin]

theorem IsPIndependent.le_finrank_frobenius
    [Module.Finite (frobenius K p).fieldRange K]
    (h : IsPIndependent p x) :
    p ^ Nat.card ι ≤ Module.finrank (frobenius K p).fieldRange K := by
  let := Fintype.ofFinite (ι → Fin p)
  have h₁ := h.linearIndependent.fintype_card_le_finrank
  rwa [← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_fin] at h₁

theorem IsPSpanning.finrank_frobenius_le (h : IsPSpanning p x) :
    Module.finrank (frobenius K p).fieldRange K ≤ p ^ Nat.card ι := by
  let := Fintype.ofFinite (ι → Fin p)
  have h₁ := finrank_le_of_span_eq_top h.span_eq_top
  rwa [← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_fin] at h₁

theorem IsPSpanning.pRank_le_card (h : IsPSpanning p x) :
    pRank p K ≤ (Nat.card ι : ℕ∞) := by
  have := h.finite_over_frobenius
  rw [pRank_le_iff]
  intro n y hy
  have hle := hy.le_finrank_frobenius.trans h.finrank_frobenius_le
  rw [Nat.card_fin, Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt] at hle
  exact_mod_cast hle

theorem IsPSpanning.pRank_ne_top (h : IsPSpanning p x) :
    pRank p K ≠ ⊤ :=
  (h.pRank_le_card.trans_lt (WithTop.coe_lt_top _)).ne

end Field

section Intersection

variable {p : ℕ} {ι J : Type*} [Finite ι] [Nonempty J]
variable {Z : Type*} [Field Z]

theorem isPBasis_iInf (D : J → Subfield Z) (dir : Directed (· ≥ ·) D) (x : ι → Z)
    (hx : ∀ j i, x i ∈ D j)
    (h : ∀ j, IsPBasis p (fun i ↦ (⟨x i, hx j i⟩ : D j))) :
    IsPBasis p (fun i ↦ (⟨x i, Subfield.mem_iInf.mpr (fun j ↦ hx j i)⟩ : ↥(⨅ j, D j))) := by
  let f (j : J) := Subfield.inclusion (iInf_le D j)
  obtain ⟨j⟩ := ‹Nonempty J›
  rw [isPBasis_iff]
  constructor
  · exact .of_map (f j) (h j).independent (f j).injective
  intro a
  
  let b (i : J) := (h i).coeff (f i a)
  have eq (i k : J) (le : D i ≤ D k) (e : ι → Fin p) :
      (b i e : Z) = b k e :=
    congrArg (D k).subtype ((h i).map_coeff (Subfield.inclusion le) (h k) (f i a) e)
  have hm (e : ι → Fin p) : (b j e : Z) ∈ ⨅ i, D i := by
    refine Subfield.mem_iInf.mpr (fun i ↦ ?_)
    obtain ⟨k, hj, hi⟩ := dir j i
    rw [← eq k j hj, eq k i hi]
    exact (b i e).property
  refine ⟨fun e ↦ ⟨_, hm e⟩, (f j).injective ?_⟩
  rw [map_pSum]
  exact (h j).pSum_coeff (f j a)

end Intersection

end OAI.RingTheory.Frobenius
end


-- === MODULE OAI.RingTheory.Frobenius.Reindex ===
section

section

namespace OAI.RingTheory.Frobenius

open Function

variable {ι κ M R : Type*} [Finite ι] [Finite κ] [CommMonoid M] [CommRing R] {p : ℕ}

lemma pMonomial_sum (x : ι ⊕ κ → M) (e : ι ⊕ κ → Fin p) :
    pMonomial x e =
      pMonomial (x ∘ Sum.inl) (e ∘ Sum.inl) * pMonomial (x ∘ Sum.inr) (e ∘ Sum.inr) := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  rw [pMonomial_eq, pMonomial_eq, pMonomial_eq, Fintype.prod_sum_type]
  rfl

lemma pMonomial_sum_elim (x : ι → M) (y : κ → M) (e : ι → Fin p) (f : κ → Fin p) :
    pMonomial (Sum.elim x y) (Sum.elim e f) = pMonomial x e * pMonomial y f :=
  pMonomial_sum _ _

lemma pMonomial_option (x : Option ι → M) (e : Option ι → Fin p) :
    pMonomial x e = pMonomial (x ∘ some) (e ∘ some) * x none ^ (e none).val := by
  let := Fintype.ofFinite ι
  rw [pMonomial_eq, pMonomial_eq, Fintype.prod_option, mul_comm]
  rfl

lemma pMonomial_option_elim' (y : M) (x : ι → M) (f : Fin p) (e : ι → Fin p) :
    pMonomial (Option.elim' y x) (Option.elim' f e) = pMonomial x e * y ^ f.val :=
  pMonomial_option _ _

lemma pSum_sum_type [Fintype (κ → Fin p)] (x : ι ⊕ κ → R)
    (c : (ι ⊕ κ → Fin p) → R) :
    pSum p x c = ∑ f, pSum p (x ∘ Sum.inl) (fun e ↦ c (Sum.elim e f)) *
      pMonomial (x ∘ Sum.inr) f := by
  let := Fintype.ofFinite (ι → Fin p)
  let := Fintype.ofFinite (ι ⊕ κ → Fin p)
  rw [pSum_eq, ← (Equiv.sumArrowEquivProdArrow ι κ (Fin p)).symm.sum_comp,
    Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [pSum_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [pMonomial_sum, ← mul_assoc]
  rfl

lemma pSum_sum_elim [Fintype (κ → Fin p)] (x : ι → R) (y : κ → R)
    (c : (ι ⊕ κ → Fin p) → R) :
    pSum p (Sum.elim x y) c = ∑ f, pSum p x (fun e ↦ c (Sum.elim e f)) * pMonomial y f :=
  pSum_sum_type _ _

lemma pSum_option (x : Option ι → R) (c : (Option ι → Fin p) → R) :
    pSum p x c = ∑ f, pSum p (x ∘ some) (fun e ↦ c (Option.elim' f e)) *
      x none ^ f.val := by
  let := Fintype.ofFinite (ι → Fin p)
  let := Fintype.ofFinite (Option ι → Fin p)
  let ϕ := Equiv.piOptionEquivProd (β := fun _ : Option ι ↦ Fin p)
  rw [pSum_eq, ← ϕ.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [pSum_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have : ϕ.symm (f, e) = Option.elim' f e := by funext i; cases i <;> rfl
  rw [this, pMonomial_option, ← mul_assoc]
  rfl

lemma pSum_option_elim' (y : R) (x : ι → R) (c : (Option ι → Fin p) → R) :
    pSum p (Option.elim' y x) c =
      ∑ f, pSum p x (fun e ↦ c (Option.elim' f e)) * y ^ f.val :=
  pSum_option _ _

lemma pMonomial_of_isEmpty [IsEmpty ι] (x : ι → M) (e : ι → Fin p) : pMonomial x e = 1 := by
  let := Fintype.ofFinite ι
  rw [pMonomial_eq, Fintype.prod_empty]

lemma pSum_of_isEmpty [IsEmpty ι] (x : ι → R) (c : (ι → Fin p) → R) (e : ι → Fin p) :
    pSum p x c = c e ^ p := by
  classical
  rw [pSum_eq, Fintype.sum_unique, pMonomial_of_isEmpty, mul_one,
    Subsingleton.elim (default : ι → Fin p) e]

lemma pMonomial_of_unique [Unique ι] (x : ι → M) (e : ι → Fin p) :
    pMonomial x e = x default ^ (e default).val := by rw [pMonomial_eq, Fintype.prod_unique]

lemma pSum_of_unique [Unique ι] (x : ι → R) (c : (ι → Fin p) → R) :
    pSum p x c = ∑ j : Fin p, c (fun _ ↦ j) ^ p * x default ^ j.val := by
  classical
  rw [pSum_eq, ← (Equiv.funUnique ι (Fin p)).symm.sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pMonomial_of_unique]
  rfl

section
variable [NeZero p]

lemma pMonomial_extend (x : κ → M) (e : ι → Fin p) {f : ι → κ} (hf : Injective f) :
    pMonomial x (extend f e 0) = pMonomial (x ∘ f) e := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  rw [pMonomial_eq, pMonomial_eq]
  symm
  refine Fintype.prod_of_injective f hf _ _ ?_ ?_
  · intro i hi
    rw [extend_apply' _ _ _ hi]
    simp
  · intro i
    rw [hf.extend_apply]
    rfl

omit [Finite ι] [Finite κ] in
private lemma exp_extend_injective {f : ι → κ} (hf : Injective f) :
    Injective (fun e : ι → Fin p ↦ extend f e 0) := by
  intro e d he
  funext i
  simpa only [hf.extend_apply] using congrFun he (f i)

lemma pSum_extend (x : κ → R) (c : (ι → Fin p) → R) {f : ι → κ} (hf : Injective f) :
    pSum p x (extend (fun e ↦ extend f e 0) c 0) = pSum p (x ∘ f) c := by
  let := Fintype.ofFinite (ι → Fin p)
  let := Fintype.ofFinite (κ → Fin p)
  rw [pSum_eq, pSum_eq]
  symm
  refine Fintype.sum_of_injective _ (exp_extend_injective hf) _ _ ?_ ?_
  · intro e he
    rw [extend_apply' _ _ _ he, Pi.zero_apply, zero_pow (NeZero.ne p), zero_mul]
  · intro e
    rw [(exp_extend_injective hf).extend_apply, pMonomial_extend _ _ hf]

variable {x : κ → R}

lemma IsPIndependent.subfamily (hx : IsPIndependent p x) (f : ι → κ) (hf : Injective f) :
    IsPIndependent p (x ∘ f) := by
  intro c d he
  rw [← pSum_extend _ _ hf, ← pSum_extend _ _ hf] at he
  funext e
  simpa only [(exp_extend_injective hf).extend_apply] using
    congrFun (hx he) (extend f e 0)

lemma IsPSpanning.of_subfamily (f : ι → κ) (hf : Injective f)
    (h : IsPSpanning p (x ∘ f)) :
    IsPSpanning p x := by
  intro r
  obtain ⟨c, rfl⟩ := h r
  exact ⟨_, pSum_extend _ _ hf⟩

lemma IsPIndependent.reindex (hx : IsPIndependent p x) (f : ι ≃ κ) :
    IsPIndependent p (x ∘ f) :=
  hx.subfamily f f.injective

lemma IsPSpanning.reindex (hx : IsPSpanning p x) (f : ι ≃ κ) :
    IsPSpanning p (x ∘ f) := by
  refine IsPSpanning.of_subfamily f.symm f.symm.injective ?_
  simpa [Function.comp_assoc] using hx

lemma IsPBasis.reindex (hx : IsPBasis p x) (f : ι ≃ κ) :
    IsPBasis p (x ∘ f) :=
  ⟨hx.independent.reindex f, hx.spanning.reindex f⟩

end

lemma pMonomial_reindex (x : κ → M) (f : ι ≃ κ) (e : ι → Fin p) :
    pMonomial (x ∘ f) e = pMonomial x (e ∘ f.symm) := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  rw [pMonomial_eq, pMonomial_eq]
  exact Fintype.prod_equiv f _ _ (by simp)

lemma pSum_reindex (x : κ → R) (f : ι ≃ κ) (c : (ι → Fin p) → R) :
    pSum p (x ∘ f) c = pSum p x (fun e ↦ c (e ∘ f)) := by
  let := Fintype.ofFinite (ι → Fin p)
  let := Fintype.ofFinite (κ → Fin p)
  rw [pSum_eq, pSum_eq]
  refine Fintype.sum_equiv (f.arrowCongr (Equiv.refl _)) _ _ fun e ↦ ?_
  rw [pMonomial_reindex]
  change _ = c ((e ∘ f.symm) ∘ f) ^ _ * pMonomial x (e ∘ f.symm)
  simp [Function.comp_assoc]

lemma IsPBasis.coeff_reindex [NeZero p] {x : κ → R} (hx : IsPBasis p x)
    (f : ι ≃ κ) (r : R) (e : ι → Fin p) :
    (hx.reindex f).coeff r e = hx.coeff r (e ∘ f.symm) := by
  have := ((hx.reindex f).pSum_coeff r).trans (hx.pSum_coeff r).symm
  rw [pSum_reindex] at this
  simpa [Function.comp_assoc] using congrFun (hx.1 this) (e ∘ f.symm)

variable {q : ℕ}

public def pDigitEquiv :
    ((ι → Fin p) × (ι → Fin q)) ≃ (ι → Fin (q * p)) :=
  (Equiv.prodComm _ _).trans ((Equiv.arrowProdEquivProdArrow ι (fun _ ↦ Fin q)
    (fun _ ↦ Fin p)).symm.trans ((Equiv.refl _).arrowCongr finProdFinEquiv))

omit [Finite ι] in
lemma pDigitEquiv_val (e : ι → Fin p) (f : ι → Fin q) (i : ι) :
    (pDigitEquiv (e, f) i).val = (e i).val + p * (f i).val := rfl

lemma pMonomial_pDigitEquiv (x : ι → M) (e : ι → Fin p) (f : ι → Fin q) :
    pMonomial x (pDigitEquiv (e, f)) = pMonomial x f ^ p * pMonomial x e := by
  let := Fintype.ofFinite ι
  rw [pMonomial_eq, pMonomial_eq, pMonomial_eq, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [pDigitEquiv_val, pow_add, pow_mul', mul_comm]

variable [NeZero p] [IsFrobeniusExponent R p]

lemma pSum_mul_index (x : ι → R) (c : (ι → Fin (q * p)) → R) :
    pSum (q * p) x c = pSum p x (fun e ↦ pSum q x (fun f ↦ c (pDigitEquiv (e, f)))) := by
  let := Fintype.ofFinite (ι → Fin p)
  let := Fintype.ofFinite (ι → Fin q)
  let := Fintype.ofFinite (ι → Fin (q * p))
  rw [pSum_eq, ← pDigitEquiv.sum_comp, Fintype.sum_prod_type]
  rw [pSum_eq (p := p)]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [pSum_eq, ← frobeniusPower_apply (p := p), map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [pMonomial_pDigitEquiv, pow_mul, frobeniusPower_apply, mul_pow, mul_assoc]

lemma IsPIndependent.mul_index {x : ι → R} (hq : IsPIndependent q x)
    (hp : IsPIndependent p x) : IsPIndependent (q * p) x := by
  intro c d he
  rw [pSum_mul_index, pSum_mul_index] at he
  funext e
  obtain ⟨⟨e, f⟩, rfl⟩ := pDigitEquiv.surjective e
  exact congrFun (hq (congrFun (hp he) e)) f

lemma IsPSpanning.mul_index {x : ι → R} (hq : IsPSpanning q x)
    (hp : IsPSpanning p x) : IsPSpanning (q * p) x := by
  intro r
  obtain ⟨c, rfl⟩ := hp r
  choose d hd using (fun e ↦ hq (c e))
  refine ⟨fun g ↦ uncurry d (pDigitEquiv.symm g), ?_⟩
  rw [pSum_mul_index]
  simp only [Equiv.symm_apply_apply, uncurry_apply_pair, hd]

lemma IsPBasis.mul_index {x : ι → R} (hq : IsPBasis q x)
    (hp : IsPBasis p x) : IsPBasis (q * p) x :=
  ⟨hq.independent.mul_index hp.independent, hq.spanning.mul_index hp.spanning⟩

lemma IsPBasis.coeff_mul_index {x : ι → R} (hq : IsPBasis q x) (hp : IsPBasis p x)
    (r : R) (e : ι → Fin p) (f : ι → Fin q) :
    (hq.mul_index hp).coeff r (pDigitEquiv (e, f)) = hq.coeff (hp.coeff r e) f := by
  have h := ((hq.mul_index hp).pSum_coeff r).trans (hp.pSum_coeff r).symm
  rw [pSum_mul_index] at h
  exact congrFun (hq.1 ((congrFun (hp.1 h) e).trans (hq.pSum_coeff _).symm)) f

lemma pSum_one_index (x : ι → R) (c : (ι → Fin 1) → R) :
    pSum 1 x c = c 0 := by
  classical
  let := Fintype.ofFinite ι
  rw [pSum_eq, Fintype.sum_unique, Subsingleton.elim (default : ι → Fin 1) 0, pMonomial_eq]
  simp

lemma isPBasis_one_index (x : ι → R) : IsPBasis 1 x := by
  constructor
  · intro c d h
    funext e
    rw [pSum_one_index, pSum_one_index] at h
    rw [Subsingleton.elim e 0, h]
  · intro r
    exact ⟨fun _ ↦ r, pSum_one_index _ _⟩

lemma IsPIndependent.pow {x : ι → R} (hx : IsPIndependent p x) (n : ℕ) :
    IsPIndependent (p ^ n) x := by
  induction n with
  | zero => rw [pow_zero]; exact (isPBasis_one_index x).independent
  | succ n ih => rw [pow_succ]; exact ih.mul_index hx

lemma IsPSpanning.pow {x : ι → R} (hx : IsPSpanning p x) (n : ℕ) :
    IsPSpanning (p ^ n) x := by
  induction n with
  | zero => rw [pow_zero]; exact (isPBasis_one_index x).spanning
  | succ n ih => rw [pow_succ]; exact ih.mul_index hx

lemma IsPBasis.pow {x : ι → R} (hx : IsPBasis p x) (n : ℕ) :
    IsPBasis (p ^ n) x :=
  ⟨hx.independent.pow n, hx.spanning.pow n⟩

end OAI.RingTheory.Frobenius
end


-- === MODULE OAI.RingTheory.Frobenius.Span ===
section

section

namespace OAI.RingTheory.Frobenius

noncomputable section

variable {R : Type*} [CommRing R] {ι : Type*}

private theorem mul_term_mem (p : ℕ) [NeZero p] [IsFrobeniusExponent R p]
    [Finite ι] (x : ι → R) (e f : ι → Fin p) (a b : R) :
    a ^ p * pMonomial x e * (b ^ p * pMonomial x f) ∈ (pSumHom p x).range := by
  classical
  let := Fintype.ofFinite ι
  let n i := (e i).val + (f i).val
  let r : ι → Fin p := fun i => ⟨n i % p, Nat.mod_lt _ (NeZero.pos p)⟩
  let h := ∏ i, x i ^ (n i / p)
  have hh : pMonomial x e * pMonomial x f = h ^ p * pMonomial x r := by
    rw [pMonomial_eq, pMonomial_eq, pMonomial_eq]
    dsimp [h]
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [← pow_add, ← pow_mul, ← pow_add, mul_comm (_ / p)]
    exact congrArg (fun a => x i ^ a) (Nat.div_add_mod (n i) p).symm
  refine ⟨Pi.single r (a * b * h), ?_⟩
  rw [pSumHom_apply, pSum_single, mul_pow, mul_pow, mul_assoc, ← hh, mul_mul_mul_comm]

variable [Finite ι]

public def pSpan (p : ℕ) [NeZero p] [IsFrobeniusExponent R p] (x : ι → R) : Subring R where
  __ := (pSumHom p x).range
  one_mem' := by
    classical
    exact ⟨Pi.single 0 (1 : R), by rw [pSumHom_apply, pSum_single, pMonomial_zero, one_pow, one_mul]⟩
  mul_mem' := by
    classical
    have := Fintype.ofFinite (ι → Fin p)
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    rw [pSumHom_apply, pSumHom_apply, pSum_eq, pSum_eq, Finset.sum_mul]
    change _ ∈ (pSumHom p x).range
    apply sum_mem
    intro e _
    rw [Finset.mul_sum]
    exact sum_mem fun f _ => mul_term_mem p x e f _ _

variable {p : ℕ} [NeZero p] [IsFrobeniusExponent R p] {x : ι → R}

theorem mem_pSpan {a : R} : a ∈ pSpan p x ↔ ∃ c, pSum p x c = a :=
  Iff.rfl

theorem pSum_mem_pSpan (p : ℕ) [NeZero p] [IsFrobeniusExponent R p] (x : ι → R)
    (c : (ι → Fin p) → R) : pSum p x c ∈ pSpan p x :=
  mem_pSpan.mpr ⟨_, rfl⟩

theorem pMonomial_mem_pSpan (x : ι → R) (e : ι → Fin p) : pMonomial x e ∈ pSpan p x := by
  classical
  exact mem_pSpan.mpr ⟨Pi.single e 1, by rw [pSum_single, one_pow, one_mul]⟩

theorem pow_mem_pSpan (p : ℕ) [NeZero p] [IsFrobeniusExponent R p] (x : ι → R) (a : R) :
    a ^ p ∈ pSpan p x := by
  classical
  exact mem_pSpan.mpr ⟨Pi.single 0 a, by rw [pSum_single, pMonomial_zero, mul_one]⟩

theorem mem_pSpan_self (p : ℕ) [NeZero p] [IsFrobeniusExponent R p] (x : ι → R) (i : ι) :
    x i ∈ pSpan p x := by
  classical
  rcases (NeZero.one_le : 1 ≤ p).eq_or_lt with h | h
  · subst p; simpa only [pow_one] using pow_mem_pSpan 1 x (x i)
  · have := Fact.mk h
    simpa only [pMonomial_single_one] using pMonomial_mem_pSpan x (Pi.single i (1 : Fin p))

theorem pSpan_le {S : Subring R} :
    pSpan p x ≤ S ↔ (∀ a : R, a ^ p ∈ S) ∧ (∀ i, x i ∈ S) := by
  classical
  let := Fintype.ofFinite ι
  refine ⟨fun h => ⟨fun a => h (pow_mem_pSpan p x a), fun i => h (mem_pSpan_self p x i)⟩, ?_⟩
  rintro ⟨h, h'⟩ _ (he : _ ∈ pSpan p x)
  obtain ⟨c, rfl⟩ := mem_pSpan.mp he
  rw [pSum_eq]
  refine sum_mem fun e _ => mul_mem (h _) ?_
  rw [pMonomial_eq]
  exact prod_mem fun i _ => pow_mem (h' i) _

theorem pSpan_le_pSpan {κ : Type*} [Finite κ] {y : κ → R} :
    pSpan p x ≤ pSpan p y ↔ ∀ i, x i ∈ pSpan p y := by
  rw [pSpan_le, and_iff_right (pow_mem_pSpan _ _)]

theorem pSpan_eq_top : pSpan p x = ⊤ ↔ IsPSpanning p x :=
  ⟨fun h r => mem_pSpan.mp (h.symm ▸ (show r ∈ (⊤ : Subring R) from trivial)),
   fun h => top_unique fun r _ => mem_pSpan.mpr (h r)⟩

end

end OAI.RingTheory.Frobenius
end


-- === MODULE OAI.RingTheory.Frobenius.ExtendBasis ===
section

noncomputable section

namespace OAI.RingTheory.Frobenius

section Field

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

open Polynomial in
theorem natDegree_minpoly_of_notMem_of_pow_mem
    {S : Subfield K} {y : K} (hy : y ∉ S) (hp : y ^ p ∈ S) :
    (minpoly S y).natDegree = p := by
  let z : S := ⟨y ^ p, hp⟩
  have h : X ^ p - C z = minpoly S y := by
    apply minpoly.eq_of_irreducible_of_monic _ _
      (monic_X_pow_sub_C z (NeZero.ne p))
    · refine X_pow_sub_C_irreducible_of_prime Fact.out fun a ha => hy ?_
      have h' : (a : K) ^ p = y ^ p := congrArg Subtype.val ha
      rw [← (frobenius K p).injective h']
      exact a.property
    · rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]
      rfl
  rw [← h, natDegree_X_pow_sub_C]

theorem linearIndependent_of_notMem_of_pow_mem
    {S : Subfield K} {y : K} (hy : y ∉ S) (hp : y ^ p ∈ S) :
    LinearIndependent S (fun i : Fin p => y ^ i.val) := by
  rw [← natDegree_minpoly_of_notMem_of_pow_mem hy hp]
  exact linearIndependent_pow y

variable {ι κ : Type*} [Finite ι] [Finite κ] {x : ι → K}

omit [CharP K p] in
theorem pField_le_subring {s : Set K} {S : Subring K}
    (hp : ∀ a : K, a ^ p ∈ S) (hs : s ⊆ S) :
    (pField p s).toSubring ≤ S := by
  have invMem (a : K) (ha : a ∈ S) : a⁻¹ ∈ S := by
    obtain ⟨n, he⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne p)
    by_cases h : a = 0
    · rw [h, inv_zero]; exact S.zero_mem
    simpa [he, pow_succ', mul_assoc, inv_pow, h] using
      S.mul_mem (hp a⁻¹) (S.pow_mem ha n)
  change pField p s ≤ Subfield.mk S invMem
  exact pField_le.mpr ⟨hp, hs⟩

theorem pField_range_toSubring :
    (pField p (Set.range x)).toSubring = pSpan p x := by
  apply le_antisymm
  · refine pField_le_subring (pow_mem_pSpan p x) ?_
    rintro _ ⟨i, rfl⟩
    exact mem_pSpan_self p x i
  · exact pSpan_le.mpr ⟨pow_mem_pField p _, fun i => subset_pField ⟨i, rfl⟩⟩

theorem mem_pField_range {a : K} :
    a ∈ pField p (Set.range x) ↔ ∃ c, pSum p x c = a := by
  rw [← mem_pSpan, ← pField_range_toSubring]
  rfl

theorem isPSpanning_iff_pField_eq_top :
    IsPSpanning p x ↔ pField p (Set.range x) = ⊤ := by
  rw [eq_top_iff]
  exact ⟨fun h a _ => mem_pField_range.mpr (h a),
    fun h _ => mem_pField_range.mp (h trivial)⟩

theorem IsPSpanning.pField_eq_top (h : IsPSpanning p x) :
    pField p (Set.range x) = ⊤ :=
  isPSpanning_iff_pField_eq_top.mp h

theorem mem_span_pMonomial_iff_mem_pField {a : K} :
    a ∈ Submodule.span (frobenius K p).fieldRange
      (Set.range (pMonomial (p := p) x)) ↔ a ∈ pField p (Set.range x) := by
  rw [mem_span_pMonomial, mem_pField_range]

omit [CharP K p] in
theorem IsPIndependent.card_le_pRank (h : IsPIndependent p x) :
    (Nat.card ι : ℕ∞) ≤ pRank p K :=
  pRank_le_iff.mp le_rfl _ _ (h.reindex (Finite.equivFin ι).symm)

private theorem IsPIndependent.card_le_and_transfer {y : κ → K}
    (h : IsPIndependent p x)
    (hmem : ∀ i, x i ∈ pField p (Set.range y)) :
    Nat.card ι ≤ Nat.card κ ∧
      (Nat.card ι = Nat.card κ → IsPIndependent p y) := by
  have hF : pField p (Set.range x) ≤ pField p (Set.range y) := by
    rw [pField_le_pField]
    rintro _ ⟨i, rfl⟩
    exact hmem i
  let S := (frobenius K p).fieldRange
  have hs : Submodule.span S (Set.range (pMonomial (p := p) x)) ≤
      Submodule.span S (Set.range (pMonomial (p := p) y)) :=
    fun _ ha => mem_span_pMonomial_iff_mem_pField.mpr
      (hF (mem_span_pMonomial_iff_mem_pField.mp ha))
  let := Fintype.ofFinite (ι → Fin p)
  let := Fintype.ofFinite (κ → Fin p)
  have := Module.Finite.span_of_finite S (Set.finite_range (pMonomial (p := p) y))
  have hle := (Submodule.finrank_mono hs).trans (finrank_range_le_card _)
  rw [finrank_span_eq_card h.linearIndependent,
      ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Nat.card_fun, Nat.card_fun, Nat.card_fin,
      Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt] at hle
  refine ⟨hle, fun he => ?_⟩
  rw [isPIndependent_iff_linearIndependent, linearIndependent_iff_card_le_finrank_span]
  refine le_trans ?_ (Submodule.finrank_mono hs)
  rw [finrank_span_eq_card h.linearIndependent,
      ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Nat.card_fun, Nat.card_fun, he]

theorem IsPIndependent.card_le_of_mem {y : κ → K}
    (h : IsPIndependent p x)
    (hmem : ∀ i, x i ∈ pField p (Set.range y)) :
    Nat.card ι ≤ Nat.card κ :=
  (h.card_le_and_transfer hmem).1

theorem IsPIndependent.of_card_eq_of_mem {y : κ → K}
    (h : IsPIndependent p x) (he : Nat.card ι = Nat.card κ)
    (hmem : ∀ i, x i ∈ pField p (Set.range y)) :
    IsPIndependent p y :=
  (h.card_le_and_transfer hmem).2 he

private theorem card_option (ι : Type*) [Finite ι] :
    Nat.card (Option ι) = Nat.card ι + 1 := by
  let := Fintype.ofFinite ι
  simp [Nat.card_eq_fintype_card]

theorem isPIndependent_option_iff {y : K} :
    IsPIndependent p (Option.elim' y x) ↔
      IsPIndependent p x ∧ y ∉ pField p (Set.range x) := by
  constructor
  · intro h
    refine ⟨h.subfamily some (Option.some_injective _), fun hy => ?_⟩
    have hle : Nat.card (Option ι) ≤ Nat.card ι := by
      apply h.card_le_of_mem (y := x)
      rintro (_ | i)
      · exact hy
      · exact subset_pField ⟨i, rfl⟩
    rw [card_option] at hle
    exact Nat.not_succ_le_self _ hle
  rintro ⟨h, hy⟩
  rw [isPIndependent_iff] at h ⊢
  intro c hc
  rw [pSum_option_elim'] at hc
  let b (i : Fin p) (e : ι → Fin p) := c (Option.elim' i e)
  let a (i : Fin p) : pField p (Set.range x) :=
    ⟨pSum p x (b i), mem_pField_range.mpr ⟨_, rfl⟩⟩
  have ha := (Fintype.linearIndependent_iff (R := pField p (Set.range x))
    (M := K)).mp
    (linearIndependent_of_notMem_of_pow_mem hy (pow_mem_pField p _ y)) a hc
  have hb (i : Fin p) : b i = 0 :=
    h _ (congrArg Subtype.val (ha i))
  funext e
  have he : Option.elim' (e none) (e ∘ some) = e := by
    funext i; cases i <;> rfl
  rw [← he]
  exact congrFun (hb (e none)) (e ∘ some)

theorem IsPIndependent.option {y : K}
    (h : IsPIndependent p x) (hy : y ∉ pField p (Set.range x)) :
    IsPIndependent p (Option.elim' y x) :=
  isPIndependent_option_iff.mpr ⟨h, hy⟩

theorem IsPIndependent.isPBasis (h : IsPIndependent p x)
    (hle : pRank p K ≤ (Nat.card ι : ℕ∞)) :
    IsPBasis p x := by
  refine ⟨h, isPSpanning_iff_pField_eq_top.mpr ?_⟩
  rw [eq_top_iff]
  intro y _
  by_contra hy
  have ha := (h.option hy).card_le_pRank.trans hle
  rw [card_option, Nat.cast_le] at ha
  exact Nat.not_succ_le_self _ ha

theorem IsPBasis.pRank_eq (h : IsPBasis p x) :
    pRank p K = (Nat.card ι : ℕ∞) :=
  le_antisymm h.spanning.pRank_le_card h.independent.card_le_pRank

private theorem IsPIndependent.exists_independent_option {s : Set K}
    (h : IsPIndependent p x)
    (hlt : (Nat.card ι : ℕ∞) < pRank p K)
    (hs : pField p (Set.range x ∪ s) = ⊤) :
    ∃ y ∈ s, IsPIndependent p (Option.elim' y x) := by
  by_contra! hn
  apply hlt.not_ge
  apply IsPSpanning.pRank_le_card (x := x)
  rw [isPSpanning_iff_pField_eq_top, eq_top_iff, ← hs,
    pField_le_pField, Set.union_subset_iff]
  exact ⟨subset_pField, fun y hy =>
    of_not_not fun hy' => hn y hy (h.option hy')⟩

theorem IsPIndependent.extend_independent_mem {n : ℕ} {s : Set K}
    (h : IsPIndependent p x)
    (hle : (Nat.card ι : ℕ∞) + n ≤ pRank p K)
    (hs : pField p (Set.range x ∪ s) = ⊤) :
    ∃ y : Fin n → K, IsPIndependent p (Sum.elim x y) ∧ ∀ j, y j ∈ s := by
  induction n with
  | zero =>
      refine ⟨Fin.elim0, h.of_card_eq_of_mem (by rw [Nat.card_sum, Nat.card_fin, add_zero]) ?_,
        fun j => j.elim0⟩
      exact fun i => subset_pField ⟨Sum.inl i, rfl⟩
  | succ n ih =>
      have hlt : (Nat.card ι : ℕ∞) + n < pRank p K := by
        refine lt_of_lt_of_le ?_ hle
        exact_mod_cast Nat.lt_succ_self (Nat.card ι + n)
      obtain ⟨y, hy, hym⟩ := ih hlt.le
      obtain ⟨z, hz, hzy⟩ := hy.exists_independent_option (s := s)
        (by rwa [Nat.card_sum, Nat.card_fin, Nat.cast_add]) (by
          rw [eq_top_iff, ← hs]
          refine pField_mono (Set.union_subset_union_left _ ?_)
          rintro _ ⟨i, rfl⟩
          exact ⟨Sum.inl i, rfl⟩)
      refine ⟨Fin.cons z y, hzy.of_card_eq_of_mem ?_ ?_, ?_⟩
      · rw [card_option, Nat.card_sum, Nat.card_sum, Nat.card_fin, Nat.card_fin, add_assoc]
      · intro i
        apply subset_pField
        rcases i with _ | i
        · exact ⟨Sum.inr 0, Fin.cons_zero ..⟩
        rcases i with i | j
        · exact ⟨Sum.inl i, rfl⟩
        · exact ⟨Sum.inr j.succ, Fin.cons_succ ..⟩
      · intro j
        refine Fin.cases ?_ (fun k => ?_) j
        · rwa [Fin.cons_zero]
        · rw [Fin.cons_succ]; exact hym _

theorem IsPIndependent.extend_mem {n : ℕ} {s : Set K}
    (h : IsPIndependent p x)
    (he : pRank p K = (Nat.card ι : ℕ∞) + n)
    (hs : pField p (Set.range x ∪ s) = ⊤) :
    ∃ y : Fin n → K, IsPBasis p (Sum.elim x y) ∧ ∀ j, y j ∈ s := by
  obtain ⟨y, hy, hym⟩ := h.extend_independent_mem he.ge hs
  refine ⟨y, hy.isPBasis ?_, hym⟩
  rw [he, Nat.card_sum, Nat.card_fin, Nat.cast_add]

theorem IsPIndependent.extend {n : ℕ}
    (h : IsPIndependent p x)
    (he : pRank p K = (Nat.card ι : ℕ∞) + n) :
    ∃ y : Fin n → K, IsPBasis p (Sum.elim x y) := by
  obtain ⟨y, hy, -⟩ := h.extend_mem (s := Set.univ) he
    (by rw [Set.union_univ, pField_univ])
  exact ⟨y, hy⟩

theorem IsPIndependent.exists_extend
    (h : IsPIndependent p x) (hf : pRank p K ≠ ⊤) :
    ∃ (n : ℕ) (y : Fin n → K), IsPBasis p (Sum.elim x y) := by
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hf
  have hle := h.card_le_pRank
  rw [← hm, Nat.cast_le] at hle
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [Nat.cast_add] at hm
  exact ⟨n, h.extend hm.symm⟩

variable (p) in
theorem isPIndependent_field_empty [IsEmpty ι] (x : ι → K) :
    IsPIndependent p x := by
  intro a b he
  funext e
  rw [pSum_of_isEmpty x a e, pSum_of_isEmpty x b e] at he
  exact (frobenius K p).injective he

variable {n : ℕ} {s : Set K}

theorem exists_isPIndependent_mem (hle : (n : ℕ∞) ≤ pRank p K)
    (hs : pField p s = ⊤) :
    ∃ x : Fin n → K, IsPIndependent p x ∧ ∀ i, x i ∈ s := by
  have h₀ := isPIndependent_field_empty p (Fin.elim0 : Fin 0 → K)
  obtain ⟨y, hy, hym⟩ := h₀.extend_independent_mem (s := s) (n := n)
    (by simpa only [Nat.card_fin, Nat.cast_zero, zero_add] using hle)
    (by rwa [Set.range_eq_empty, Set.empty_union])
  exact ⟨y, hy.subfamily Sum.inr Sum.inr_injective, hym⟩

theorem exists_isPIndependent (hle : (n : ℕ∞) ≤ pRank p K) :
    ∃ x : Fin n → K, IsPIndependent p x := by
  obtain ⟨x, hx, -⟩ := exists_isPIndependent_mem hle (pField_univ p K)
  exact ⟨x, hx⟩

theorem exists_isPBasis_mem (he : pRank p K = n)
    (hs : pField p s = ⊤) :
    ∃ x : Fin n → K, IsPBasis p x ∧ ∀ i, x i ∈ s := by
  obtain ⟨x, hx, hxm⟩ := exists_isPIndependent_mem he.ge hs
  exact ⟨x, hx.isPBasis (by rw [he, Nat.card_fin]), hxm⟩

theorem exists_isPBasis (he : pRank p K = n) :
    ∃ x : Fin n → K, IsPBasis p x := by
  obtain ⟨x, hx, -⟩ := exists_isPBasis_mem he (pField_univ p K)
  exact ⟨x, hx⟩

theorem exists_isPBasis_of_finite_pRank (hf : pRank p K ≠ ⊤) :
    ∃ (n : ℕ) (x : Fin n → K), IsPBasis p x := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hf
  exact ⟨n, exists_isPBasis hn.symm⟩

theorem IsPSpanning.isPBasis (h : IsPSpanning p x)
    (hle : (Nat.card ι : ℕ∞) ≤ pRank p K) :
    IsPBasis p x := by
  obtain ⟨y, hy⟩ := exists_isPIndependent hle
  exact ⟨hy.of_card_eq_of_mem (Nat.card_fin _) (fun i => by rw [h.pField_eq_top]; trivial), h⟩

theorem pRank_ne_top_iff :
    pRank p K ≠ ⊤ ↔ Module.Finite (frobenius K p).fieldRange K := by
  constructor
  · intro hf
    obtain ⟨m, x, hx⟩ := exists_isPBasis_of_finite_pRank hf
    exact hx.spanning.finite_over_frobenius
  · intro h
    set d := Module.finrank (frobenius K p).fieldRange K
    intro he
    obtain ⟨x, hx⟩ := exists_isPIndependent
      (show (d : ℕ∞) ≤ pRank p K by rw [he]; exact le_top)
    have hle := hx.le_finrank_frobenius
    rw [Nat.card_fin] at hle
    exact (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).not_ge hle

theorem pRank_eq_iff_finrank :
    pRank p K = n ↔ Module.finrank (frobenius K p).fieldRange K = p ^ n := by
  constructor
  · intro he
    obtain ⟨x, hx⟩ := exists_isPBasis he
    rw [hx.finrank_frobenius, Nat.card_fin]
  · intro he
    have hf : pRank p K ≠ ⊤ := by
      rw [pRank_ne_top_iff]
      apply Module.finite_of_finrank_pos
      rw [he]
      exact pow_pos (NeZero.pos p) _
    obtain ⟨m, x, hx⟩ := exists_isPBasis_of_finite_pRank hf
    rw [hx.finrank_frobenius, Nat.card_fin] at he
    have hm := Nat.pow_right_injective (Fact.out : p.Prime).two_le he
    rw [hx.pRank_eq, Nat.card_fin, hm]

theorem exists_isPIndependent_pField (s : Set K) (hf : pRank p K ≠ ⊤) :
    ∃ (n : ℕ) (y : Fin n → K), IsPIndependent p y ∧
      pField p (Set.range y) = pField p s ∧ ∀ i, y i ∈ s := by
  classical
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hf
  let P (n : ℕ) := ∃ y : Fin n → K, IsPIndependent p y ∧ ∀ i, y i ∈ s
  let m := Nat.findGreatest P d
  have hm : P m :=
    Nat.findGreatest_spec (Nat.zero_le d)
      ⟨Fin.elim0, isPIndependent_field_empty p _, fun i => i.elim0⟩
  obtain ⟨y, hy, hym⟩ := hm
  refine ⟨m, y, hy, le_antisymm (pField_mono (Set.range_subset_iff.mpr hym)) ?_, hym⟩
  rw [pField_le_pField]
  intro z hz
  by_contra h
  have h' := (hy.option h).reindex (finSuccEquiv m)
  have hle := h'.card_le_pRank
  rw [Nat.card_fin, ← hd, Nat.cast_le] at hle
  apply Nat.not_succ_le_self m
  apply Nat.le_findGreatest hle
  refine ⟨_, h', fun i => ?_⟩
  dsimp only [Function.comp_apply]
  cases finSuccEquiv m i with
  | none => exact hz
  | some j => exact hym j

end Field

section Ring

variable {R : Type*} [CommRing R] [Nontrivial R] {ι : Type*} [Finite ι] {x : ι → R}
variable {p : ℕ}

theorem IsPIndependent.pMonomial_ne_zero [NeZero p]
    (h : IsPIndependent p x) (e : ι → Fin p) :
    pMonomial x e ≠ 0 := by
  classical
  intro he
  have ha : (Pi.single e 1 : (ι → Fin p) → R) = 0 :=
    h (by rw [pSum_single, he, mul_zero, pSum_zero])
  have hh := congrFun ha e
  rw [Pi.single_eq_same, Pi.zero_apply] at hh
  exact one_ne_zero hh

theorem IsPIndependent.pMonomial_injective [NeZero p]
    (h : IsPIndependent p x) :
    Function.Injective (pMonomial (p := p) x) := by
  classical
  intro e f he
  have ha : (Pi.single e 1 : (ι → Fin p) → R) = Pi.single f 1 :=
    h (by rw [pSum_single, pSum_single, he])
  by_contra hn
  have hh := congrFun ha e
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hn] at hh
  exact one_ne_zero hh

variable [Fact (1 < p)]

theorem IsPIndependent.ne_zero (h : IsPIndependent p x) (i : ι) : x i ≠ 0 := by
  classical
  rw [← pMonomial_single_one (p := p) x i]
  exact h.pMonomial_ne_zero _

theorem IsPIndependent.injective (h : IsPIndependent p x) :
    Function.Injective x := by
  classical
  intro i j he
  have ha : (Pi.single i 1 : ι → Fin p) = Pi.single j 1 :=
    h.pMonomial_injective (by rwa [pMonomial_single_one, pMonomial_single_one])
  by_contra hn
  have hh := congrFun ha i
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hn] at hh
  have hv := congrArg Fin.val hh
  rw [Fin.val_one', Nat.mod_eq_of_lt Fact.out, Fin.val_zero] at hv
  exact one_ne_zero hv

theorem IsPBasis.ne_zero (h : IsPBasis p x) (i : ι) : x i ≠ 0 :=
  h.independent.ne_zero i

end Ring

section Image

variable {p : ℕ}

theorem IsPSpanning.map_mem_pField
    {ι : Type*} [Finite ι] {K L : Type*} [Field K] [Field L]
    [Fact p.Prime] [CharP K p] {x : ι → K}
    (h : IsPSpanning p x) (f : K →+* L) {u : Set L}
    (hx : ∀ i, f (x i) ∈ pField p u) (a : K) : f a ∈ pField p u :=
  pField_map_le (s := Set.range x) (by rintro _ ⟨i, rfl⟩; exact hx i)
    ⟨a, h.pField_eq_top.symm ▸ trivial, rfl⟩

theorem IsPSpanning.map_mem
    {K Z : Type*} [Field K] [Field Z] [Fact p.Prime] [CharP K p] {ι : Type*} [Finite ι]
    {x : ι → K} (h : IsPSpanning p x) (f : K →+* Z) (P : Subfield Z)
    (hp : ∀ a, f a ^ p ∈ P) (hx : ∀ i, f (x i) ∈ P) (a : K) :
    f a ∈ P := by
  have he : pField p (Set.range x) ≤ P.comap f := by
    rw [pField_le, Set.range_subset_iff]
    refine ⟨fun a ↦ ?_, hx⟩
    change f (a ^ p) ∈ P
    rw [map_pow]; exact hp a
  rw [h.pField_eq_top] at he
  exact he trivial

end Image

end OAI.RingTheory.Frobenius
end


-- === MODULE OAI.RingTheory.Frobenius.MonomialBound ===
section

section

namespace OAI.RingTheory.Frobenius

open OAI.Analysis.Nonarchimedean
open Ultrametric (RelativelyClose)

variable {ι : Type*} [Finite ι] {p : ℕ} {a b u : ℝ}

section

variable {A : Type*} [SeminormedCommRing A] {x y : ι → A} {r : ι → ℝ}

theorem norm_pMonomial [NormOneClass A] [NormMulClass A] (x : ι → A) (e : ι → Fin p) :
    ‖pMonomial x e‖ = pMonomial (fun i ↦ ‖x i‖) e :=
  map_pMonomial normHom x e

theorem norm_pMonomial_le (h1 : ‖(1 : A)‖ ≤ 1) (hx : ∀ i, ‖x i‖ ≤ r i) (e : ι → Fin p) :
    ‖pMonomial x e‖ ≤ pMonomial r e := by
  let := Fintype.ofFinite ι
  rw [pMonomial_eq, pMonomial_eq]
  exact Ultrametric.prod h1 fun i _ ↦ Ultrametric.pow h1 (hx i) _

variable [IsUltrametricDist A]

theorem relativelyClose_pMonomial (h1 : ‖(1 : A)‖ ≤ 1) (hu : 0 ≤ u)
    (hx : ∀ i, RelativelyClose u (x i) (y i) (r i)) (e : ι → Fin p) :
    RelativelyClose u (pMonomial x e) (pMonomial y e) (pMonomial r e) := by
  let := Fintype.ofFinite ι
  rw [pMonomial_eq, pMonomial_eq, pMonomial_eq]
  exact RelativelyClose.prod h1 hu fun i _ ↦ RelativelyClose.pow h1 hu (hx i) _

theorem norm_pMonomial_sub_le (h1 : ‖(1 : A)‖ ≤ 1) (hu : 0 ≤ u)
    (hx : ∀ i, ‖x i‖ ≤ r i) (hy : ∀ i, ‖y i‖ ≤ r i)
    (he : ∀ i, ‖x i - y i‖ ≤ u * r i) (e : ι → Fin p) :
    ‖pMonomial x e - pMonomial y e‖ ≤ u * pMonomial r e :=
  (relativelyClose_pMonomial h1 hu (fun i ↦ ⟨hx i, hy i, he i⟩) e).error

end

theorem continuous_pSum {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    (p : ℕ) (x : ι → R) : Continuous (pSum p x) := by
  let := Fintype.ofFinite (ι → Fin p)
  rw [show pSum p x = _ from funext (pSum_eq p x)]
  exact continuous_finsetSum _ fun e _ ↦ ((continuous_apply e).pow p).mul_const _

variable {E L : Type*} [NormedField E] [NormedField L]

public def PMonomialBound (p : ℕ) (x : ι → E) (a : ℝ) : Prop :=
  ∀ (c : (ι → Fin p) → E) (e : ι → Fin p), ‖c e ^ p * pMonomial x e‖ ≤ a * ‖pSum p x c‖

namespace PMonomialBound

variable {x y : ι → E}

theorem one_iff :
    PMonomialBound p x 1 ↔
      ∀ (c : (ι → Fin p) → E) e, ‖c e ^ p * pMonomial x e‖ ≤ ‖pSum p x c‖ := by
  simp only [PMonomialBound, one_mul]

theorem mono (h : PMonomialBound p x a) (hab : a ≤ b) : PMonomialBound p x b :=
  fun c e ↦ (h c e).trans (mul_le_mul_of_nonneg_right hab (norm_nonneg _))

theorem bound (h : PMonomialBound p x a) (c : (ι → Fin p) → E) (e : ι → Fin p) :
    ‖c e‖ ^ p * pMonomial (fun i ↦ ‖x i‖) e ≤ a * ‖pSum p x c‖ := by
  rw [← norm_pow, ← norm_pMonomial, ← norm_mul]
  exact h c e

theorem coeff (h : PMonomialBound p x a) (hx : IsPBasis p x) (z : E) (e : ι → Fin p) :
    ‖hx.coeff z e ^ p * pMonomial x e‖ ≤ a * ‖z‖ := by
  simpa only [hx.pSum_coeff] using h (hx.coeff z) e

theorem coeff_bound (h : PMonomialBound p x a) (hx : IsPBasis p x) (z : E) (e : ι → Fin p) :
    ‖hx.coeff z e‖ ^ p * pMonomial (fun i ↦ ‖x i‖) e ≤ a * ‖z‖ := by
  rw [← norm_pow, ← norm_pMonomial, ← norm_mul]
  exact h.coeff hx z e

theorem of_map (f : E →+* L) (hf : ∀ z, ‖f z‖ = ‖z‖)
    (h : PMonomialBound p (fun i ↦ f (x i)) a) : PMonomialBound p x a := by
  intro c e
  rw [← hf, ← hf (pSum ..), map_mul, map_pow, map_pMonomial, map_pSum]
  exact h (fun i ↦ f (c i)) e

theorem of_denseRange {R : Type*} [CommRing R] {x : ι → R} {a : ℝ}
    (f : R →+* E) (hd : DenseRange f)
    (h : ∀ (c : (ι → Fin p) → R) e,
      ‖f (c e ^ p * pMonomial x e)‖ ≤ a * ‖f (pSum p x c)‖) :
    PMonomialBound p (fun i => f (x i)) a := by
  intro c e
  refine (DenseRange.piMap fun _ => hd).induction_on c ?_ ?_
  · exact isClosed_le (((continuous_apply e).pow p).mul_const _).norm
      ((continuous_pSum _ _).norm.const_mul _)
  · intro d
    have hh := h d e
    rw [map_mul, map_pow, map_pMonomial, map_pSum] at hh
    exact hh

theorem map (f : E →+* L) (hf : ∀ z, ‖f z‖ = ‖z‖) (hd : DenseRange f) (h : PMonomialBound p x a) :
    PMonomialBound p (fun i ↦ f (x i)) a := by
  apply of_denseRange f hd
  intro c e
  rw [hf, hf]
  exact h c e

variable [NeZero p]

theorem one_le (h : PMonomialBound p x a) : 1 ≤ a := by
  classical
  simpa only [pSum_single, pMonomial_zero, Pi.single_eq_same, one_pow, mul_one, norm_one] using
    h (Pi.single 0 1) 0

theorem pos (h : PMonomialBound p x a) : 0 < a :=
  zero_lt_one.trans_le h.one_le

theorem independent [IsFrobeniusExponent E p] (h : PMonomialBound p x a) (hx : ∀ i, x i ≠ 0) :
    IsPIndependent p x := by
  apply (isPIndependent_iff p x).mpr
  intro c hc
  ext e
  change c e = 0
  by_contra he
  have hn := h c e
  rw [hc, norm_zero, mul_zero, norm_le_zero_iff] at hn
  let := Fintype.ofFinite ι
  rw [pMonomial_eq] at hn
  exact mul_ne_zero (pow_ne_zero _ he)
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hx i)) hn

variable [IsUltrametricDist E]

theorem norm_pSum_sub_le (h : PMonomialBound p x a) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hy : ∀ i, ‖y i - x i‖ ≤ u * ‖x i‖) (c : (ι → Fin p) → E) :
    ‖pSum p y c - pSum p x c‖ ≤ a * u * ‖pSum p x c‖ := by
  have hm (e : ι → Fin p) : RelativelyClose u (pMonomial y e) (pMonomial x e) ‖pMonomial x e‖ := by
    rw [norm_pMonomial]
    exact relativelyClose_pMonomial norm_one.le hu
      (fun i ↦ RelativelyClose.of_right hu' le_rfl (hy i)) e
  suffices RelativelyClose u (pSum p y c) (pSum p x c) (a * ‖pSum p x c‖) by
    rw [mul_assoc, mul_left_comm a u]
    exact this.error
  let := Fintype.ofFinite (ι → Fin p)
  rw [pSum_eq]
  nth_rw 1 [pSum_eq]
  refine RelativelyClose.sum hu (mul_nonneg h.pos.le (norm_nonneg _)) fun e _ ↦ ?_
  exact ((RelativelyClose.refl hu le_rfl).mul (hm e)).mono hu ((norm_mul _ _).ge.trans (h c e))

theorem norm_pSum_eq (h : PMonomialBound p x a) (hu : 0 ≤ u) (hu' : a * u < 1)
    (hy : ∀ i, ‖y i - x i‖ ≤ u * ‖x i‖) (c : (ι → Fin p) → E) :
    ‖pSum p y c‖ = ‖pSum p x c‖ :=
  Ultrametric.norm_eq_of_le (h.norm_pSum_sub_le hu
    ((le_mul_of_one_le_left hu h.one_le).trans hu'.le) hy c) hu'

theorem of_close (h : PMonomialBound p x a) (hu : 0 ≤ u) (hu' : a * u < 1)
    (hy : ∀ i, ‖y i - x i‖ ≤ u * ‖x i‖) : PMonomialBound p y a := by
  have hn : (fun i ↦ ‖y i‖) = (fun i ↦ ‖x i‖) :=
    funext fun i ↦ Ultrametric.norm_eq_of_le (hy i)
      ((le_mul_of_one_le_left hu h.one_le).trans_lt hu')
  intro c e
  rw [h.norm_pSum_eq hu hu' hy, norm_mul, norm_pMonomial, hn, norm_pow]
  exact h.bound c e

theorem independent_of_close [IsFrobeniusExponent E p]
    (h : PMonomialBound p x a) (hx : IsPIndependent p x)
    (hu : 0 ≤ u) (hu' : a * u < 1) (hy : ∀ i, ‖y i - x i‖ ≤ u * ‖x i‖) :
    IsPIndependent p y := by
  rw [isPIndependent_iff] at hx ⊢
  intro c hc
  apply hx c
  rw [← norm_eq_zero, ← h.norm_pSum_eq hu hu' hy, hc, norm_zero]

end PMonomialBound

end OAI.RingTheory.Frobenius
end


-- === MODULE OAI.RingTheory.Frobenius.Completion ===
section

namespace OAI.RingTheory.Frobenius

section

variable {ι : Type*} [Finite ι] {p : ℕ}
variable {E : Type*} [NormedField E]
variable [NeZero p] [IsFrobeniusExponent E p]
variable {x : ι → E} {s : Finset (ι → Fin p)} {e : ι → Fin p}

private def span (x : ι → E) (s : Finset (ι → Fin p)) : Set E :=
  {z | ∃ c, (∀ i, i ∉ s → c i = 0) ∧ pSum p x c = z}

section Span

variable [DecidableEq (ι → Fin p)]

private theorem into_span (c : (ι → Fin p) → E)
    (hc : ∀ i, i ∉ insert e s → c i = 0) :
    c e ^ p * pMonomial x e - pSum p x c ∈ span x s := by
  refine ⟨Pi.single e (c e) - c, ?_, by rw [pSum_sub, pSum_single]⟩
  intro i hi
  rw [Pi.sub_apply]
  rcases eq_or_ne i e with rfl | h
  · rw [Pi.single_eq_same, sub_self]
  · rw [Pi.single_eq_of_ne h, hc i (by simpa [h] using hi), sub_self]

private theorem into_span_insert {a z : E}
    (h : a ^ p * pMonomial x e - z ∈ span x s) :
    z ∈ span x (insert e s) := by
  obtain ⟨c, hc, hc'⟩ := h
  refine ⟨Pi.single e a - c, ?_, by rw [pSum_sub, pSum_single, hc', sub_sub_cancel]⟩
  intro i hi
  obtain ⟨h, hi⟩ := not_or.mp (mt Finset.mem_insert.mpr hi)
  rw [Pi.sub_apply, Pi.single_eq_of_ne h, hc i hi, sub_self]

private theorem span_insert_eq (he : pMonomial x e ∈ span x s) :
    span x (insert e s) = span x s := by
  ext z
  constructor
  · obtain ⟨d, hd, hd'⟩ := he
    rintro ⟨c, hc, rfl⟩
    obtain ⟨b, hb, hb'⟩ := into_span (x := x) c hc
    refine ⟨c e • d - b, ?_, by rw [pSum_sub, pSum_smul, hd', hb', sub_sub_cancel]⟩
    intro i hi
    rw [Pi.sub_apply, Pi.smul_apply, hd i hi, hb i hi, smul_zero, sub_self]
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c, fun i hi => hc i (mt Finset.mem_insert_of_mem hi), rfl⟩

private theorem bound_of_notMem (hs : IsClosed (span x s)) (he : pMonomial x e ∉ span x s) :
    ∃ δ > (0 : ℝ), ∀ c : (ι → Fin p) → E, (∀ i, i ∉ insert e s → c i = 0) →
      ‖c e‖ ^ p * δ ≤ ‖pSum p x c‖ := by
  obtain ⟨δ, hδ, hsep⟩ := Metric.isOpen_iff.mp hs.isOpen_compl _ he
  refine ⟨δ, hδ, ?_⟩
  intro c hc
  by_cases hz : c e = 0
  · rw [hz, norm_zero, zero_pow (NeZero.ne p), zero_mul]
    exact norm_nonneg _
  have hc' : ∀ i, i ∉ insert e s → ((c e)⁻¹ • c) i = 0 := by
    intro i hi
    rw [Pi.smul_apply, hc i hi, smul_zero]
  have hm := into_span (x := x) _ hc'
  rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hz, one_pow, one_mul, pSum_smul] at hm
  by_contra! h
  refine hsep ?_ hm
  rw [Metric.mem_ball, dist_comm, dist_eq_norm_sub, sub_sub_cancel, norm_mul,
    norm_pow, norm_inv, inv_pow, inv_mul_lt_iff₀]
  · exact h
  exact pow_pos (norm_pos_iff.mpr hz) _

end Span

variable [CompleteSpace E]

private theorem isClosed_span (x : ι → E) (s : Finset (ι → Fin p)) :
    IsClosed (span x s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hempty : span x (∅ : Finset (ι → Fin p)) = {0} := by
      ext z
      constructor
      · rintro ⟨c, hc, rfl⟩
        have : c = 0 := funext fun i => hc i (Finset.notMem_empty _)
        rw [this, pSum_zero]
        exact Set.mem_singleton _
      · rw [Set.mem_singleton_iff]
        rintro rfl
        exact ⟨0, fun _ _ => rfl, pSum_zero _ _⟩
    rw [hempty]
    exact isClosed_singleton
  | @insert e s _ ih =>
    by_cases he : pMonomial x e ∈ span x s
    · rwa [span_insert_eq he]
    obtain ⟨δ, hδ, hsep⟩ := bound_of_notMem ih he
    refine IsSeqClosed.isClosed fun u z hu hz => ?_
    change ∀ n, ∃ c, (∀ i, i ∉ insert e s → c i = 0) ∧ pSum p x c = u n at hu
    choose c hc hc' using hu
    have hcau : CauchySeq (fun n => c n e) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hz.cauchySeq _ (mul_pos (pow_pos hε p) hδ)
      refine ⟨N, ?_⟩
      intro m hm n hn
      have h := hN m hm n hn
      rw [← hc', ← hc', dist_eq_norm_sub, ← pSum_sub] at h
      rw [dist_eq_norm_sub, ← Pi.sub_apply]
      apply lt_of_pow_lt_pow_left₀ p hε.le
      apply lt_of_mul_lt_mul_right _ hδ.le
      refine (hsep _ ?_).trans_lt h
      intro i hi
      rw [Pi.sub_apply, hc m i hi, hc n i hi, sub_self]
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hcau
    refine into_span_insert (a := a) (ih.mem_of_tendsto
      (((ha.pow p).mul_const _).sub hz) (.of_forall fun n => ?_))
    rw [← hc']
    exact into_span _ (hc n)

section

theorem isClosed_range_pSum (p : ℕ) [NeZero p] [IsFrobeniusExponent E p] (x : ι → E) :
    IsClosed (Set.range (pSum p x)) := by
  classical
  let := Fintype.ofFinite (ι → Fin p)
  have : Set.range (pSum p x) = span x (Finset.univ : Finset (ι → Fin p)) := by
    ext z
    simp [Set.mem_range, span]
  rw [this]
  exact isClosed_span x _

theorem IsPIndependent.coeff_bound (hx : IsPIndependent p x) (e : ι → Fin p) :
    ∃ δ > (0 : ℝ), ∀ c : (ι → Fin p) → E,
      ‖c e‖ ^ p * δ ≤ ‖pSum p x c‖ := by
  classical
  let := Fintype.ofFinite (ι → Fin p)
  have he : pMonomial x e ∉ span x (Finset.univ.erase e) := by
    rintro ⟨c, hc, hc'⟩
    have h : c = Pi.single e 1 := by
      apply hx
      rw [hc', pSum_single, one_pow, one_mul]
    have := hc e (Finset.notMem_erase _ _)
    rw [h, Pi.single_eq_same] at this
    exact one_ne_zero this
  simpa [Finset.insert_erase (Finset.mem_univ _)] using
    bound_of_notMem (isClosed_span _ _) he

theorem IsPIndependent.exists_pMonomialBound (hx : IsPIndependent p x) :
    ∃ b : ℝ, PMonomialBound p x b := by
  choose δ hδ hbd using hx.coeff_bound
  obtain ⟨b, hb⟩ := Finite.exists_le fun e => ‖pMonomial x e‖ / δ e
  refine ⟨b, fun c e => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hb e) (norm_nonneg _))
  rw [norm_mul, norm_pow, div_mul_eq_mul_div, le_div_iff₀ (hδ e),
    mul_comm _ ‖pMonomial x e‖, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hbd e c) (norm_nonneg _)

theorem IsPSpanning.map_of_denseRange {R : Type*} [CommRing R] {y : ι → R}
    (hy : IsPSpanning p y) (f : R →+* E) (hd : DenseRange f) :
    IsPSpanning p (fun i => f (y i)) := by
  intro z
  change z ∈ Set.range _
  refine hd.induction_on z (isClosed_range_pSum _ _) ?_
  intro r
  obtain ⟨c, rfl⟩ := hy r
  exact ⟨_, (map_pSum _ _ _ _).symm⟩

end

end

section

variable {K E : Type*} [Field K] [NormedField E] [CompleteSpace E]
    {ι : Type*} [Finite ι] {x : ι → K} {a : ℝ}

theorem pRank_le_of_denseRange (p : ℕ) [Fact p.Prime] [CharP K p] [CharP E p]
    (f : K →+* E) (hd : DenseRange f) :
    pRank p E ≤ pRank p K := by
  by_cases hf : pRank p K = ⊤
  · exact hf ▸ le_top
  obtain ⟨n, y, hy⟩ := exists_isPBasis_of_finite_pRank hf
  rw [hy.pRank_eq]
  exact (hy.spanning.map_of_denseRange f hd).pRank_le_card

namespace IsPBasis

variable {p : ℕ} [Fact p.Prime] [CharP K p] [CharP E p]

theorem map_of_pRank (hx : IsPBasis p x) (f : K →+* E) (hd : DenseRange f)
    (hp : pRank p E = pRank p K) : IsPBasis p (fun i => f (x i)) :=
  (hx.spanning.map_of_denseRange f hd).isPBasis (hp.trans hx.pRank_eq).ge

omit [CharP K p] in
theorem map_of_pMonomialBound (hx : IsPBasis p x) (f : K →+* E) (hd : DenseRange f)
    (hb : PMonomialBound p (fun i => f (x i)) a) : IsPBasis p (fun i => f (x i)) :=
  ⟨hb.independent (fun i => (map_ne_zero f).mpr (hx.ne_zero i)), hx.spanning.map_of_denseRange f hd⟩

theorem pRank_eq_iff_exists_pMonomialBound
    (hx : IsPBasis p x) (f : K →+* E) (hd : DenseRange f) :
    pRank p E = pRank p K ↔ ∃ b, PMonomialBound p (fun i => f (x i)) b :=
  ⟨fun hp => (hx.map_of_pRank f hd hp).independent.exists_pMonomialBound,
    fun ⟨_, hb⟩ => (hx.map_of_pMonomialBound f hd hb).pRank_eq.trans hx.pRank_eq.symm⟩

end IsPBasis

end

end OAI.RingTheory.Frobenius
end


-- === MODULE OAI.Analysis.Nonarchimedean.Reduction.ZeroExtension ===
section

section

noncomputable section

namespace OAI.Analysis.Nonarchimedean.Reduction

section Ring

variable {R S : Type*} [SeminormedCommRing R] [IsUltrametricDist R] [NormOneLeOne R]
  [SeminormedCommRing S] [IsUltrametricDist S] [NormOneLeOne S]
  {x y : R}

public def residue (x : R) : ResidueRing R :=
  if h : ‖x‖ ≤ 1 then ResidueRing.mk ⟨x, h⟩ else 0

@[simp]
theorem residue_coe (x : UnitBall R) : residue (x : R) = ResidueRing.mk x :=
  dif_pos x.norm_le

theorem residue_of_le (hx : ‖x‖ ≤ 1) : residue x = ResidueRing.mk ⟨x, hx⟩ :=
  dif_pos hx

theorem residue_of_gt (hx : 1 < ‖x‖) : residue x = 0 :=
  dif_neg hx.not_ge

theorem exists_residue (a : ResidueRing R) : ∃ x, ‖x‖ ≤ 1 ∧ residue x = a := by
  obtain ⟨x, rfl⟩ := ResidueRing.mk_surjective a
  exact ⟨_, x.norm_le, residue_coe _⟩

theorem residue_eq_residue (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    residue x = residue y ↔ ‖x - y‖ < 1 := by
  rw [residue_of_le hx, residue_of_le hy]
  exact ResidueRing.mk_eq_mk

theorem residue_eq_zero (hx : ‖x‖ ≤ 1) : residue x = 0 ↔ ‖x‖ < 1 := by
  rw [residue_of_le hx]
  exact ResidueRing.mk_eq_zero

theorem residue_ne_zero : residue x ≠ 0 ↔ ‖x‖ = 1 := by
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · rw [residue_of_le hx]
    exact ResidueRing.mk_ne_zero
  · simp only [residue_of_gt hx, ne_eq, not_true_eq_false, false_iff]
    exact hx.ne'

@[simp]
theorem residue_zero : residue (0 : R) = 0 :=
  (residue_coe 0).trans (map_zero _)

@[simp]
theorem residue_one : residue (1 : R) = 1 :=
  (residue_coe 1).trans (map_one _)

@[simp]
theorem residue_neg (x : R) : residue (-x) = -residue x := by
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · rw [residue_of_le hx, ← map_neg]
    rw [← residue_coe]
    rfl
  · rw [residue_of_gt hx, residue_of_gt (by rwa [norm_neg]), neg_zero]

theorem residue_add (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residue (x + y) = residue x + residue y := by
  rw [residue_of_le hx, residue_of_le hy, ← map_add]
  rw [← residue_coe]
  rfl

theorem residue_sub (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residue (x - y) = residue x - residue y := by
  rw [residue_of_le hx, residue_of_le hy, ← map_sub]
  rw [← residue_coe]
  rfl

theorem residue_mul (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residue (x * y) = residue x * residue y := by
  rw [residue_of_le hx, residue_of_le hy, ← map_mul]
  rw [← residue_coe]
  rfl

theorem residue_pow (hx : ‖x‖ ≤ 1) (n : ℕ) : residue (x ^ n) = residue x ^ n := by
  rw [residue_of_le hx, ← map_pow]
  rw [← residue_coe]
  rfl

theorem residue_map (f : ContractiveHom R S) (hx : ‖x‖ ≤ 1) :
    residue (f x) = ResidueRing.map f (residue x) := by
  rw [residue_of_le hx, Reduction.map_mk]
  rw [← residue_coe]
  rfl

theorem residue_map_of_isometry (f : ContractiveHom R S) (hf : Isometry f) (x : R) :
    residue (f x) = ResidueRing.map f (residue x) := by
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · exact residue_map f hx
  · rw [residue_of_gt hx, map_zero]
    exact residue_of_gt (by rwa [hf.norm_map_of_map_zero (map_zero _)])

theorem residue_sum {ι : Type*} {s : Finset ι} {x : ι → R} (hx : ∀ i ∈ s, ‖x i‖ ≤ 1) :
    residue (∑ i ∈ s, x i) = ∑ i ∈ s, residue (x i) := by
  let y (i : s) : UnitBall R := ⟨_, hx i i.2⟩
  rw [← Finset.sum_attach, ← Finset.sum_attach s (fun i => residue (x i))]
  change residue (∑ i ∈ _, UnitBall.coe (y i)) = ∑ i ∈ _, residue ((y i : UnitBall R) : R)
  rw [← map_sum, UnitBall.coe_apply, residue_coe, map_sum]
  simp only [residue_coe]

theorem residue_prod {ι : Type*} {s : Finset ι} {x : ι → R} (hx : ∀ i ∈ s, ‖x i‖ ≤ 1) :
    residue (∏ i ∈ s, x i) = ∏ i ∈ s, residue (x i) := by
  let y (i : s) : UnitBall R := ⟨_, hx i i.2⟩
  rw [← Finset.prod_attach, ← Finset.prod_attach s (fun i => residue (x i))]
  change residue (∏ i ∈ _, UnitBall.coe (y i)) = ∏ i ∈ _, residue ((y i : UnitBall R) : R)
  rw [← map_prod, UnitBall.coe_apply, residue_coe, map_prod]
  simp only [residue_coe]

end Ring

section Field

variable {R : Type*} [NormedField R] [IsUltrametricDist R]

theorem residue_pow' (x : R) (n : ℕ) : residue (x ^ n) = residue x ^ n := by
  rcases le_or_gt ‖x‖ 1 with h | h
  · exact residue_pow h n
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [residue_of_gt h, zero_pow hn,
        residue_of_gt (by simpa only [norm_pow] using one_lt_pow₀ h hn)]

@[simp]
theorem residue_inv (x : R) : residue (x⁻¹) = (residue x)⁻¹ := by
  by_cases hx : residue x = 0
  · rw [hx, inv_zero]
    by_contra h
    apply (residue_ne_zero.mpr _ : residue x ≠ 0) hx
    simpa [norm_inv] using residue_ne_zero.mp h
  · have h := residue_ne_zero.mp hx
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by simp [h])
    apply eq_inv_of_mul_eq_one_left
    rw [← residue_mul (by simp [h]) h.le, inv_mul_cancel₀ hx0, residue_one]

theorem residue_div {x y : R} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ = 1) :
    residue (x / y) = residue x / residue y := by
  rw [div_eq_mul_inv, residue_mul hx (by simp [hy]), residue_inv, div_eq_mul_inv]

end Field

section Pi

variable {R S ι : Type*} [SeminormedCommRing R] [IsUltrametricDist R] [NormOneLeOne R]
  [SeminormedCommRing S] [IsUltrametricDist S] [NormOneLeOne S]

theorem residue_comp_ball (x : ι → UnitBall R) : residue ∘ UnitBall.coe ∘ x = ResidueRing.mk ∘ x :=
  funext fun i => residue_coe (x i)

variable [Fintype ι] {x y : ι → R}

theorem norm_ball_comp (x : ι → UnitBall R) : ‖UnitBall.coe ∘ x‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (x i).norm_le

theorem exists_ball_comp (hx : ‖x‖ ≤ 1) :
    ∃ y : ι → UnitBall R, UnitBall.coe ∘ y = x :=
  ⟨fun i => ⟨_, (norm_le_pi_norm x i).trans hx⟩, rfl⟩

theorem residue_comp_map (f : ContractiveHom R S) (hx : ‖x‖ ≤ 1) :
    residue ∘ f ∘ x = ResidueRing.map f ∘ residue ∘ x :=
  funext fun i => residue_map f ((norm_le_pi_norm x i).trans hx)

theorem residue_comp_eq_residue_comp (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    residue ∘ x = residue ∘ y ↔ ‖x - y‖ < 1 := by
  rw [funext_iff, pi_norm_lt_iff zero_lt_one]
  exact forall_congr' fun i =>
    residue_eq_residue ((norm_le_pi_norm x i).trans hx) ((norm_le_pi_norm y i).trans hy)

end Pi

end OAI.Analysis.Nonarchimedean.Reduction
end


-- === MODULE OAI.RingTheory.Frobenius.OrthonormalBasis ===
section

open OAI.Analysis.Nonarchimedean OAI.Analysis.Nonarchimedean.Reduction

section

namespace OAI.RingTheory.Frobenius

section Norm

variable {ι : Type*} [Finite ι] {p : ℕ} {K : Type*} [NormedField K]

public structure IsOrthonormalPBasis (p : ℕ) (x : ι → K) : Prop where
  pBasis : IsPBasis p x
  bound : PMonomialBound p x 1
  unit : ∀ i, ‖x i‖ = 1

variable {x : ι → K}

theorem norm_pMonomial_eq_one (hx : ∀ i, ‖x i‖ = 1) (e : ι → Fin p) :
    ‖pMonomial x e‖ = 1 := by
  rw [norm_pMonomial, (show (fun i ↦ ‖x i‖) = 1 from funext hx), pMonomial_one]

theorem norm_pMonomial_le_one (hx : ∀ i, ‖x i‖ ≤ 1) (e : ι → Fin p) :
    ‖pMonomial x e‖ ≤ 1 :=
  (norm_pMonomial_le (r := 1) (le_of_eq norm_one) hx e).trans_eq (pMonomial_one _)

theorem norm_pSum_le [IsUltrametricDist K] (hx : ∀ i, ‖x i‖ ≤ 1)
    {c : (ι → Fin p) → K} {r : ℝ} (hr : 0 ≤ r) (hc : ∀ e, ‖c e‖ ^ p ≤ r) :
    ‖pSum p x c‖ ≤ r := by
  let := Fintype.ofFinite (ι → Fin p)
  rw [pSum_eq]
  refine Ultrametric.sum hr (fun e _ ↦ ?_)
  rw [norm_mul, norm_pow]
  exact (mul_le_mul (hc e) (norm_pMonomial_le_one hx e) (norm_nonneg _) hr).trans_eq
    (mul_one r)

theorem norm_pSum_le_one [IsUltrametricDist K] (hx : ∀ i, ‖x i‖ ≤ 1)
    {c : (ι → Fin p) → K} (hc : ∀ e, ‖c e‖ ≤ 1) :
    ‖pSum p x c‖ ≤ 1 :=
  norm_pSum_le hx zero_le_one (fun e ↦ pow_le_one₀ (norm_nonneg _) (hc e))

theorem le_norm_pSum (hx : ∀ i, ‖x i‖ = 1) (h : PMonomialBound p x 1)
    (c : (ι → Fin p) → K) (e : ι → Fin p) :
    ‖c e‖ ^ p ≤ ‖pSum p x c‖ := by
  simpa only [norm_mul, norm_pow, norm_pMonomial_eq_one hx, mul_one, one_mul] using h c e

theorem IsOrthonormalPBasis.coeff_bound (h : IsOrthonormalPBasis p x) (a : K) (e : ι → Fin p) :
    ‖h.pBasis.coeff a e‖ ^ p ≤ ‖a‖ := by
  simpa only [h.pBasis.pSum_coeff] using le_norm_pSum h.unit h.bound (h.pBasis.coeff a) e

theorem IsOrthonormalPBasis.coeff_le_one [NeZero p] (h : IsOrthonormalPBasis p x)
    {a : K} (ha : ‖a‖ ≤ 1) (e : ι → Fin p) :
    ‖h.pBasis.coeff a e‖ ≤ 1 := by
  by_contra! h'
  exact ((h.coeff_bound _ e).trans ha).not_gt (one_lt_pow₀ h' (NeZero.ne _))

end Norm

variable {ι : Type*} [Finite ι] {p : ℕ}

section Ring
variable {R : Type*} [SeminormedCommRing R] [IsUltrametricDist R] [NormOneLeOne R]
variable {x : ι → R}

theorem residue_pMonomial (hx : ∀ i, ‖x i‖ ≤ 1) (e : ι → Fin p) :
    residue (pMonomial x e) = pMonomial (fun i ↦ residue (x i)) e := by
  let y : ι → UnitBall R := fun i ↦ ⟨x i, hx i⟩
  change residue (pMonomial (fun i ↦ UnitBall.coe (y i)) e) =
    pMonomial (fun i ↦ residue (y i : R)) e
  rw [← map_pMonomial]
  simp only [UnitBall.coe_apply, residue_coe]
  rw [map_pMonomial]

theorem residue_pSum (hx : ∀ i, ‖x i‖ ≤ 1) {c : (ι → Fin p) → R} (hc : ∀ e, ‖c e‖ ≤ 1) :
    residue (pSum p x c) = pSum p (fun i ↦ residue (x i)) (fun e ↦ residue (c e)) := by
  let y : ι → UnitBall R := fun i ↦ ⟨x i, hx i⟩
  let b : (ι → Fin p) → UnitBall R := fun e ↦ ⟨c e, hc e⟩
  change residue (pSum p (fun i ↦ UnitBall.coe (y i)) (fun e ↦ UnitBall.coe (b e))) =
    pSum p (fun i ↦ residue (y i : R)) (fun e ↦ residue (b e : R))
  rw [← map_pSum]
  simp only [UnitBall.coe_apply, residue_coe]
  rw [map_pSum]

end Ring

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {x : ι → K}

theorem pMonomialBound_of_integral_of_residue [NeZero p] (hx : ∀ i, ‖x i‖ ≤ 1)
    (h : IsPIndependent p (fun i ↦ residue (x i))) : PMonomialBound p x 1 := by
  intro c e
  rw [one_mul, norm_mul, norm_pow]
  refine (mul_le_of_le_one_right (by positivity) (norm_pMonomial_le_one hx e)).trans ?_
  obtain ⟨d, hd⟩ := Finite.exists_max (fun e ↦ ‖c e‖)
  refine (pow_le_pow_left₀ (norm_nonneg _) (hd e) p).trans ?_
  by_cases hd0 : c d = 0
  · simp [hd0, NeZero.ne p]
  let b i := c i / c d
  have hb (i) : ‖b i‖ ≤ 1 := by
    unfold b
    rw [norm_div]
    exact (div_le_one (norm_pos_iff.mpr hd0)).mpr (hd i)
  have hsum : ‖pSum p x b‖ = 1 := by
    apply residue_ne_zero.mp
    rw [residue_pSum hx hb]
    intro heq
    have := congrFun (h (heq.trans (pSum_zero _ _).symm)) d
    simp [b, hd0] at this
  have eq : pSum p x c = pSum p x (c d • b) :=
    congrArg _ (funext fun _ ↦ (mul_div_cancel₀ _ hd0).symm)
  rw [eq, pSum_smul, norm_mul, norm_pow, hsum, mul_one]

theorem norm_eq_one_of_independent_residues [Fact (1 < p)]
    (h : IsPIndependent p (fun i ↦ residue (x i))) (i : ι) : ‖x i‖ = 1 :=
  residue_ne_zero.mp (h.ne_zero i)

theorem pMonomialBound_of_residue [Fact (1 < p)]
    (h : IsPIndependent p (fun i ↦ residue (x i))) : PMonomialBound p x 1 :=
  pMonomialBound_of_integral_of_residue (fun i ↦ (norm_eq_one_of_independent_residues h i).le) h

theorem isPIndependent_of_residue [Fact (1 < p)] [IsFrobeniusExponent K p]
    (h : IsPIndependent p (fun i ↦ residue (x i))) : IsPIndependent p x :=
  (pMonomialBound_of_residue h).independent
    (fun i ↦ norm_ne_zero_iff.mp (by simp [norm_eq_one_of_independent_residues h i]))

theorem PMonomialBound.isPIndependent_residue
    [NeZero p] [IsFrobeniusExponent K p]
    (h : PMonomialBound p x 1) (hx : ∀ i, ‖x i‖ = 1) :
    IsPIndependent p (fun i ↦ residue (x i)) := by
  intro a b heq
  choose c hc hc' using (fun e ↦ exists_residue (a e))
  choose d hd hd' using (fun e ↦ exists_residue (b e))
  rw [← funext hc', ← funext hd'] at heq ⊢
  have hx' (i) := (hx i).le
  rw [← residue_pSum hx' hc, ← residue_pSum hx' hd,
    residue_eq_residue (norm_pSum_le_one hx' hc) (norm_pSum_le_one hx' hd),
    ← pSum_sub] at heq
  funext e
  apply (residue_eq_residue (hc e) (hd e)).mpr
  by_contra! h'
  exact ((one_le_pow₀ h').trans (le_norm_pSum hx h (c - d) e)).not_gt heq

theorem IsOrthonormalPBasis.residue [NeZero p] [IsFrobeniusExponent K p]
    (h : IsOrthonormalPBasis p x) :
    IsPBasis p (fun i ↦ residue (x i)) := by
  refine ⟨h.bound.isPIndependent_residue h.unit, ?_⟩
  intro a
  obtain ⟨b, hb, rfl⟩ := exists_residue a
  refine ⟨fun e ↦ OAI.Analysis.Nonarchimedean.Reduction.residue (h.pBasis.coeff b e), ?_⟩
  rw [← residue_pSum (fun i ↦ (h.unit i).le) (h.coeff_le_one hb), h.pBasis.pSum_coeff]

variable [Fact p.Prime] [CharP K p]

theorem IsOrthonormalPBasis.pow (h : IsOrthonormalPBasis p x) (n : ℕ) :
    IsOrthonormalPBasis (p ^ n) x :=
  ⟨h.pBasis.pow n, pMonomialBound_of_integral_of_residue (fun i ↦ (h.unit i).le)
    (h.residue.pow n).independent, h.unit⟩

theorem isOrthonormalPBasis_of_residue
    (h : IsPIndependent p (fun i ↦ residue (x i))) (hr : pRank p K ≤ Nat.card ι) :
    IsOrthonormalPBasis p x :=
  ⟨(isPIndependent_of_residue h).isPBasis hr, pMonomialBound_of_residue h,
    norm_eq_one_of_independent_residues h⟩

variable (p K) in
theorem pRank_residue_le : pRank p (ResidueRing K) ≤ pRank p K := by
  refine pRank_le_iff.mpr (fun n y hy ↦ ?_)
  choose x _ hx using (fun i ↦ exists_residue (y i))
  rw [← funext hx] at hy
  simpa only [Nat.card_fin] using (isPIndependent_of_residue hy).card_le_pRank

theorem exists_isOrthonormalPBasis {n : ℕ} (h : pRank p K = n) (hr : pRank p (ResidueRing K) = n) :
    ∃ x : Fin n → K, IsOrthonormalPBasis p x := by
  obtain ⟨y, hy⟩ := exists_isPBasis hr
  choose x _ hx using (fun i ↦ exists_residue (y i))
  rw [← funext hx] at hy
  exact ⟨x, isOrthonormalPBasis_of_residue hy.independent (by rw [h, Nat.card_fin])⟩

end OAI.RingTheory.Frobenius
end


-- === MODULE OAI.Analysis.Nonarchimedean.Saturation.PBasis ===
section

open OAI.RingTheory.Frobenius OAI.RingTheory OAI.Analysis.Nonarchimedean Ultraproduct

namespace OAI.Analysis.Nonarchimedean.Saturation

open Filter

variable {p : ℕ} {ι : Type*} [Finite ι]

universe u

theorem HasNormApproximation.monomialBound {E Ω : Type u} [NormedField E] [NormedField Ω]
    {j : E →+* Ω} (h : HasNormApproximation j) {x : ι → E} {c : ℝ} (hx : PMonomialBound p x c) :
    PMonomialBound p (j ∘ x) c := by
  obtain ⟨A, _, i, f, g, F, hg, hf, hs, hF, lim⟩ := h
  intro d e
  choose a ha using fun e ↦ hs (d e)
  have H : ‖g (a e ^ p * pMonomial (i ∘ x) e)‖ ≤ c * ‖g (pSum p (i ∘ x) a)‖ := by
    refine le_of_tendsto_of_tendsto' (lim _) ((lim _).const_mul c) fun m ↦ ?_
    simp only [map_mul, map_pow, map_pMonomial, map_pSum, Function.comp_apply, hf]
    exact hx (f m ∘ a) e
  simpa only [map_mul, map_pow, map_pMonomial, map_pSum, Function.comp_def, ha, hg] using H

section Transfer

variable {E : Type*} [NormedField E]

private theorem represents_sum {c : ℕ → (ι → Fin p) → E}
    {d : (ι → Fin p) → Ultraproduct (Filter.hyperfilter ℕ) (fun _ => E)}
    (x : ι → E) (h : ∀ e, Represents (fun n => c n e) (d e)) :
    Represents (fun n => pSum p x (c n)) (pSum p (fun i => Ultraproduct.diagonal (Filter.hyperfilter ℕ) E (x i)) d) := by
  let := Fintype.ofFinite (ι → Fin p)
  simp only [pSum_eq, ← map_pMonomial]
  exact Represents.sum fun e _ => ((h e).pow _).mul (Ultraproduct.diagonal_represents ..)

variable [Fact p.Prime] [CharP E p] [CompleteSpace E] {x : ι → E}

private theorem ultrapower_pBasis (h : IsPBasis p x) :
    IsPBasis p (fun i => Ultraproduct.diagonal (Filter.hyperfilter ℕ) E (x i)) := by
  choose δ hδ hcoeff using h.independent.coeff_bound
  constructor
  · have := charP_of_injective_ringHom (Ultraproduct.diagonal (Filter.hyperfilter ℕ) E).toRingHom.injective p
    refine (isPIndependent_iff ..).mpr fun d hd => funext fun e => ?_
    have hsum := represents_sum (c := fun n e => (d e).rep n) x fun _ => (d _).represents
    rw [hd] at hsum
    change d e = 0
    by_contra hne
    have hle := le_of_tendsto_of_tendsto (((d e).represents.norm.pow p).mul_const (δ e))
      hsum.norm (Eventually.of_forall fun n => hcoeff e (fun e => (d e).rep n))
    exact (mul_pos (pow_pos (norm_pos_iff.mpr hne) p) (hδ e)).not_ge (hle.trans_eq norm_zero)
  · intro y
    let c n := h.coeff (y.rep n)
    have hc n : pSum p x (c n) = y.rep n := h.pSum_coeff _
    obtain ⟨a, ha⟩ := y.represents.bounded
    have hb e : EventuallyNormBounded (Filter.hyperfilter ℕ) (fun n => c n e) := by
      refine Saturation.DiagonalStable.bounded_of_pow (q := p) (c := a / δ e)
        (ha.mono fun n hn => (le_div_iff₀ (hδ e)).mpr ((hcoeff _ _).trans ?_))
      rwa [hc]
    choose d hd using fun e => (hb e).exists_rep
    exact ⟨d, (represents_sum x hd).eq y.represents (Eventually.of_forall hc)⟩

theorem IsMetricUltrapower.pBasis {Ω : Type*} [NormedField Ω] {j : E →+* Ω}
    (h : IsMetricUltrapower j) (hx : IsPBasis p x) :
    IsPBasis p (j ∘ x) := by
  obtain ⟨e, he⟩ := h
  simpa only [Function.comp_def, he] using (ultrapower_pBasis hx).map e ⟨e.injective, e.surjective⟩

end Transfer

variable {Z : Type*} [NormedField Z] {s : Saturation Z}

theorem IsDiagonal.pSum_const
    (x : ι → Z) {a : ℕ → (ι → Fin p) → Z} {d : (ℕ → ℕ) → (ι → Fin p) → Z}
    (h : ∀ e, s.IsDiagonal (fun n => a n e) (fun i => d i e)) :
    s.IsDiagonal (fun n => pSum p x (a n)) (fun i => pSum p x (d i)) := by
  let := Fintype.ofFinite (ι → Fin p)
  simp only [pSum_eq]
  exact IsDiagonal.sum fun e => ((h e).pow _).mul (IsDiagonal.const _)

variable [NeZero p]

private theorem failure {x : ι → Z} {c : ℝ} (hx : ∀ i, ‖x i‖ = 1)
    (hc : 1 < c) (hp : ¬ PMonomialBound p x c) :
    ∃ a, c * ‖pSum p x a‖ ≤ 1 ∧ (∀ e, ‖a e‖ ≤ 1) ∧ ∃ e, ‖a e‖ = 1 := by
  unfold PMonomialBound at hp
  push Not at hp
  obtain ⟨a, e, he⟩ := hp
  rw [norm_mul, norm_pow, norm_pMonomial_eq_one hx, mul_one] at he
  obtain ⟨m, hm⟩ := Finite.exists_max (fun e => ‖a e‖)
  have hm' := he.trans_le (pow_le_pow_left₀ (norm_nonneg _) (hm e) _)
  have hpos : 0 < ‖a m‖ := lt_of_pow_lt_pow_left₀ p (norm_nonneg _) (by
    rw [zero_pow (NeZero.ne p)]
    exact lt_of_le_of_lt (by positivity) hm')
  refine ⟨(a m)⁻¹ • a, ?_, fun j => ?_, m, ?_⟩
  · rw [pSum_smul, norm_mul, norm_pow, norm_inv, inv_pow, mul_left_comm,
      inv_mul_le_iff₀ (pow_pos hpos p), mul_one]
    exact hm'.le
  · rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, inv_mul_le_iff₀ hpos, mul_one]
    exact hm j
  · rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, inv_mul_cancel₀ hpos.ne']

theorem DiagonalStable.iInf_pMonomialBound
    {D : ℕ → Subfield Z} {b : ι → ↑(⨅ n, D n)} {c : ℝ}
    (h : ∀ n, s.DiagonalStable (D n)) (hD : Antitone D)
    (hb : IsOrthonormalPBasis p b) (hc : 1 < c) :
    ∀ᶠ n in atTop, PMonomialBound p (Subfield.inclusion (iInf_le D n) ∘ b) c := by
  let b' n := Subfield.inclusion (iInf_le D n) ∘ b
  by_contra hn
  have hfail (n) : ¬ PMonomialBound p (b' n) c := fun hp =>
    hn ((eventually_ge_atTop n).mono fun k hk =>
      PMonomialBound.of_map (Subfield.inclusion (hD hk)) (fun _ => rfl) hp)
  choose a ha ha' ha'' using fun n => failure (x := b' n) hb.unit hc (hfail n)
  choose d hd using fun e => s.exists_diagonal (x := fun n => a n e)
    ⟨1, Eventually.of_forall fun n => ha' n e⟩
  let C := ⨅ n, D n
  have hd' : ∀ᶠ i in s.filter, ∀ e, d e i ∈ C :=
    eventually_all.mpr fun e => DiagonalStable.mem_iInf h hD (hd e) (fun n => (a n e).property)
  let b₀ j := (b j : Z)
  have hsum : s.IsDiagonal (fun n => pSum p b₀ (fun e => a n e))
      (fun i => pSum p b₀ (fun e => d e i)) := IsDiagonal.pSum_const _ hd
  obtain ⟨i, hi, hi', hi''⟩ := (hd'.and (hsum.norm.and
    (eventually_all.mpr fun e => (hd e).norm))).exists
  let w e : C := ⟨_, hi e⟩
  have hwn : c * ‖pSum p b w‖ ≤ 1 := by
    change c * ‖C.subtype _‖ ≤ 1
    rw [map_pSum]
    refine le_of_tendsto (hi'.const_mul c) (Eventually.of_forall fun n => ?_)
    have hle : c * ‖(D n).subtype (pSum p (b' n) (a n))‖ ≤ 1 := ha n
    rw [map_pSum] at hle
    exact hle
  have hw : ‖pSum p b w‖ < 1 := by
    by_contra! hge
    exact hc.not_ge ((le_mul_of_one_le_right (by positivity) hge).trans hwn)
  have he : ∀ᶠ n in (Filter.hyperfilter ℕ), ∀ e, ‖a n e‖ < 1 := by
    refine eventually_all.mpr fun e => (hi'' e).eventually (gt_mem_nhds ?_)
    rw [← one_pow p] at hw
    exact lt_of_pow_lt_pow_left₀ p zero_le_one
      ((le_norm_pSum hb.unit hb.bound w e).trans_lt hw)
  obtain ⟨n, hn⟩ := he.exists
  obtain ⟨e, he⟩ := ha'' n
  exact (hn e).ne he

end OAI.Analysis.Nonarchimedean.Saturation
end


-- === MODULE OAI.RingTheory.Frobenius.ResidueBasis ===
section

open OAI.Analysis.Nonarchimedean OAI.Analysis.Nonarchimedean.Reduction

section

namespace OAI.RingTheory.Frobenius

section Spherical

variable {p : ℕ} {K : Type*} [NormedField K] [IsUltrametricDist K]
variable [SphericallyComplete K] [Fact p.Prime] [CharP K p]
variable {ι : Type*} [Finite ι] {x : ι → K}

theorem exists_best_pSum (hx : ∀ i, ‖x i‖ = 1) (h : PMonomialBound p x 1) (a : K) :
    ∃ c, ∀ d, ‖pSum p x c - a‖ ≤ ‖pSum p x d - a‖ := by
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  let r (d : (ι → Fin p) → K) := ‖pSum p x d - a‖ ^ ((p : ℝ)⁻¹)
  have best (e) : ∃ z, ∀ d, dist z (d e) ≤ r d := by
    apply SphericallyComplete.exists_dist_le (fun d ↦ d e) r
    intro b d
    dsimp [r]
    rw [← Real.rpow_max (norm_nonneg _) (norm_nonneg _) (by positivity),
      Real.le_rpow_inv_iff_of_pos dist_nonneg (le_max_of_le_left (norm_nonneg _))
        hp,
      Real.rpow_natCast, dist_eq_norm_sub]
    refine (le_norm_pSum hx h (b - d) e).trans ?_
    rw [pSum_sub]
    refine Ultrametric.trans (le_max_left _ _) ?_
    rw [norm_sub_rev]
    exact le_max_right _ _
  choose c hc using best
  refine ⟨c, fun d ↦ Ultrametric.trans ?_ le_rfl⟩
  rw [← pSum_sub]
  refine norm_pSum_le (fun i ↦ (hx i).le) (norm_nonneg _) (fun e ↦ ?_)
  rw [← Real.rpow_natCast, ← Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (norm_nonneg _)
    hp]
  simpa only [Pi.sub_apply, dist_eq_norm_sub] using hc e d

variable [AllRadii K]

theorem isOrthonormalPBasis_spherical (h : IsPBasis p (fun i ↦ residue (x i))) :
    IsOrthonormalPBasis p x := by
  have hi := h.independent
  have hx := norm_eq_one_of_independent_residues hi
  have hb := pMonomialBound_of_residue hi
  refine ⟨⟨isPIndependent_of_residue hi, ?_⟩, hb, hx⟩
  intro a
  obtain ⟨c, hc⟩ := exists_best_pSum hx hb a
  refine ⟨c, ?_⟩
  by_contra hne
  
  let y := pSum p x c - a
  have hy : 0 < ‖y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨t, ht⟩ := AllRadii.exists_norm_eq (R := K)
    (‖y‖ ^ ((p : ℝ)⁻¹)) (by positivity)
  have hd : ‖t ^ p‖ = ‖y‖ := by
    rw [norm_pow, ht]
    exact Real.rpow_inv_natCast_pow hy.le (NeZero.ne _)
  have hd0 : t ^ p ≠ 0 := norm_pos_iff.mp (hy.trans_eq hd.symm)
  let z := y / t ^ p
  have hz : ‖z‖ = 1 := by rw [show ‖z‖ = _ from norm_div .., hd, div_self hy.ne']
  
  obtain ⟨b, hres⟩ := h.surjective_pSum (residue z)
  choose w hw hw' using (fun e ↦ exists_residue (b e))
  have hxl i := (hx i).le
  rw [← funext hw', ← residue_pSum hxl hw] at hres
  have hlt := (residue_eq_residue hz.le (norm_pSum_le_one hxl hw)).mp hres.symm
  apply (hc (c - t • w)).not_gt
  rw [pSum_sub, pSum_smul, sub_right_comm]
  change ‖y - _‖ < ‖y‖
  have eq : y - t ^ p * pSum p x w = t ^ p * (z - pSum p x w) := by
    rw [mul_sub, show t ^ p * z = y from mul_div_cancel₀ _ hd0]
  rw [eq, norm_mul, hd]
  exact mul_lt_of_lt_one_right hy hlt

variable (p K) in
theorem pRank_residue_eq : pRank p (ResidueRing K) = pRank p K := by
  by_cases h : pRank p (ResidueRing K) = ⊤
  · exact le_antisymm (pRank_residue_le p K) (by rw [h]; exact le_top)
  obtain ⟨n, y, hy⟩ := exists_isPBasis_of_finite_pRank h
  choose x _ hx using (fun i ↦ exists_residue (y i))
  rw [← funext hx] at hy
  rw [hy.pRank_eq, (isOrthonormalPBasis_spherical hy).pBasis.pRank_eq]

theorem exists_isOrthonormalPBasis_spherical {n : ℕ} (h : pRank p K = n) :
    ∃ x : Fin n → K, IsOrthonormalPBasis p x :=
  exists_isOrthonormalPBasis h ((pRank_residue_eq p K).trans h)

end Spherical

variable {Z : Type*} [NormedField Z]

theorem exists_norm_one_denominator (R : Subring Z) (hr : AllRadii R)
    {x : Z} (hx : x ∈ Subfield.closure (R : Set Z)) :
    ∃ d ∈ R, ‖d‖ = 1 ∧ d * x ∈ R := by
  rw [Subfield.mem_closure_iff, Subring.closure_eq] at hx
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  by_cases hb0 : b = 0
  · exact ⟨1, R.one_mem, norm_one, by simp [hb0]⟩
  have hp := norm_pos_iff.mpr hb0
  obtain ⟨c, hc⟩ := AllRadii.exists_norm_eq (R := R) _ (inv_pos.mpr hp)
  change ‖(c : Z)‖ = _ at hc
  refine ⟨c * b, R.mul_mem c.property hb, ?_, ?_⟩
  · rw [norm_mul, hc, inv_mul_cancel₀ hp.ne']
  · rw [mul_assoc, mul_div_cancel₀ _ hb0]
    exact R.mul_mem c.property ha

theorem exists_common_norm_one_denominator (R : Subring Z) (hr : AllRadii R)
    {ι : Type*} [Finite ι] {x : ι → Z} (hx : ∀ i, x i ∈ Subfield.closure (R : Set Z)) :
    ∃ d ∈ R, ‖d‖ = 1 ∧ ∀ i, d * x i ∈ R := by
  classical
  choose d hd hd' hm using fun i ↦ exists_norm_one_denominator R hr (hx i)
  let := Fintype.ofFinite ι
  refine ⟨∏ i, d i, R.prod_mem (fun _ _ ↦ hd _), ?_, fun i ↦ ?_⟩
  · simp [norm_prod, hd']
  · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]
    exact R.mul_mem (R.prod_mem fun _ _ ↦ hd _) (hm i)

variable [IsUltrametricDist Z] {E k : Subfield Z} {R : Subring Z}

theorem residue_generates
    (hd : (Subfield.closure (R : Set Z)).topologicalClosure = E) (hr : AllRadii R)
    (F : Subfield (ResidueRing E)) (h : ∀ x : E, ↑x ∈ R → ‖x‖ = 1 → residue x ∈ F) :
    F = ⊤ := by
  refine top_unique ?_
  intro a _
  obtain ⟨x, -, rfl⟩ := exists_residue a
  by_cases hx0 : residue x = 0
  · rw [hx0]
    exact F.zero_mem
  have hx := residue_ne_zero.mp hx0
  let K := Subfield.closure (R : Set Z)
  have hle : K ≤ E := hd ▸ K.le_topologicalClosure
  have hxK : (x : Z) ∈ closure (K : Set Z) := by
    change (x : Z) ∈ K.topologicalClosure
    exact (show K.topologicalClosure = E from hd).symm ▸ x.property
  obtain ⟨z, hz, hz'⟩ := Metric.mem_closure_iff.mp hxK _ zero_lt_one
  let y : E := ⟨z, hle hz⟩
  have hyx : ‖y - x‖ < 1 := by
    rw [norm_sub_rev, ← dist_eq_norm_sub]
    exact hz'
  have hy : ‖y‖ = 1 := (Ultrametric.norm_eq (hyx.trans_eq hx.symm)).trans hx
  rw [← (residue_eq_residue hy.le hx.le).mpr hyx]
  obtain ⟨d, hdR, hd', hdR'⟩ := exists_norm_one_denominator R hr hz
  let b : E := ⟨d, hle (Subfield.subset_closure hdR)⟩
  have hb : ‖b‖ = 1 := hd'
  have hby : residue (b * y) ∈ F := h (b * y) hdR' (by rw [norm_mul, hb, hy, one_mul])
  have hdiv := F.div_mem hby (h b hdR hb)
  rwa [residue_mul hb.le hy.le, mul_div_cancel_left₀ _ (residue_ne_zero.mpr hb)] at hdiv

variable {p : ℕ} [Fact p.Prime] [CharP Z p]

theorem exists_residue_pBasis_in_subring {n : ℕ}
    (hd : (Subfield.closure (R : Set Z)).topologicalClosure = E) (hr : AllRadii R)
    (h : pRank p (ResidueRing E) = n) :
    ∃ μ : Fin n → E, (∀ i, ↑(μ i) ∈ R) ∧ IsPBasis p (fun i ↦ residue (μ i)) := by
  let s : Set (ResidueRing E) := {a | ∃ x : E, ↑x ∈ R ∧ residue x = a}
  have hs : pField p s = ⊤ :=
    residue_generates hd hr _ (fun x hx _ ↦ subset_pField (s := s) ⟨x, hx, rfl⟩)
  obtain ⟨y, hy, hy'⟩ := exists_isPBasis_mem h hs
  choose x hx hx' using hy'
  rw [← funext hx'] at hy
  exact ⟨x, hx, hy⟩

theorem exists_residue_pBasis_in_closure {s : Set Z}
    (hd : (Subfield.closure (k ∪ s)).topologicalClosure = E) (hr : AllRadii k)
    (h : pRank p E ≠ ⊤) :
    ∃ (m : ℕ) (μ : Fin m → UnitBall E),
      (∀ i, ((μ i : E) : Z) ∈ Subring.closure (k ∪ s)) ∧
      IsPBasis p (fun i ↦ ResidueRing.mk (μ i)) := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top h (pRank_residue_le p E))
  let R := Subring.closure (k ∪ s)
  have eq : Subfield.closure (k ∪ s) = Subfield.closure (R : Set Z) :=
    le_antisymm (Subfield.closure_mono Subring.subset_closure)
      (Subfield.closure_le.mpr (Subfield.subring_closure_le _))
  rw [eq] at hd
  have hr' : AllRadii R := by
    refine ⟨fun r h ↦ ?_⟩
    obtain ⟨x, hx⟩ := AllRadii.exists_norm_eq (R := k) r h
    exact ⟨⟨x, Subring.subset_closure (Or.inl x.property)⟩, hx⟩
  obtain ⟨x, hx, hb⟩ := exists_residue_pBasis_in_subring hd hr' hn.symm
  let μ (i) : UnitBall E := ⟨x i, (norm_eq_one_of_independent_residues hb.independent i).le⟩
  refine ⟨n, μ, hx, ?_⟩
  simp only [← residue_coe]
  exact hb

theorem exists_isOrthonormalPBasis_dense {n : ℕ}
    (hd : (Subfield.closure (R : Set Z)).topologicalClosure = E) (hr : AllRadii R)
    (hp : ∃ a : Fin n → E, IsPBasis p a)
    (hf : ∃ a : Fin n → ResidueRing E, IsPIndependent p a) :
    ∃ a : Fin n → E, IsOrthonormalPBasis p a ∧ ∀ i, ↑(a i) ∈ R := by
  obtain ⟨x, hx⟩ := hp
  obtain ⟨y, hy⟩ := hf
  have heq : pRank p (ResidueRing E) = n := by
    rw [← Nat.card_fin n]
    exact le_antisymm ((pRank_residue_le p E).trans_eq hx.pRank_eq) hy.card_le_pRank
  obtain ⟨a, ha, hb⟩ := exists_residue_pBasis_in_subring hd hr heq
  exact ⟨a, isOrthonormalPBasis_of_residue hb.independent hx.pRank_eq.le, ha⟩

end OAI.RingTheory.Frobenius
end


-- === MODULE OAI.RingTheory.Frobenius.FieldExtension ===
section

noncomputable section

namespace OAI.RingTheory.Frobenius

variable {p : ℕ} {K L M : Type*} [Field K] [Field L] [Field M]

theorem pRank_ringEquiv (p : ℕ) (e : K ≃+* L) : pRank p K = pRank p L := by
  apply le_antisymm
  · exact pRank_le_iff.mpr fun n _ hx =>
      pRank_le_iff.mp le_rfl n _ (hx.map e e.bijective)
  · exact pRank_le_iff.mpr fun n _ hx =>
      pRank_le_iff.mp le_rfl n _ (hx.map e.symm e.symm.bijective)

private def fieldDegree (f : K →+* L) : ℕ :=
  letI := f.toAlgebra
  Module.finrank K L

private theorem fieldDegree_algebraMap [a : Algebra K L] :
    fieldDegree (algebraMap K L) = Module.finrank K L := by
  have he : (algebraMap K L).toAlgebra = a := Algebra.algebra_ext _ _ fun _ => rfl
  unfold fieldDegree
  rw [he]

private theorem fieldDegree_ringEquiv (e : K ≃+* L) : fieldDegree (e : K →+* L) = 1 := by
  let := (e : K →+* L).toAlgebra
  exact Module.finrank_of_bijective_algebraMap (R := K) (S := L) e.bijective

private theorem fieldDegree_comp (g : L →+* M) (f : K →+* L) :
    fieldDegree (g.comp f) = fieldDegree f * fieldDegree g := by
  let := f.toAlgebra
  let := g.toAlgebra
  let := (g.comp f).toAlgebra
  have : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact (Module.finrank_mul_finrank K L M).symm

private theorem fieldDegree_eq_finrank (f : K →+* L) :
    fieldDegree f = Module.finrank f.fieldRange L := by
  change fieldDegree ((algebraMap f.fieldRange L).comp
    (f.rangeRestrictFieldEquiv : K →+* f.fieldRange)) = _
  rw [fieldDegree_comp, fieldDegree_ringEquiv, fieldDegree_algebraMap, one_mul]

private theorem enat_ext {a b : ℕ∞} (h : ∀ n : ℕ, a = n ↔ b = n) :
    a = b := by
  by_cases ha : a = ⊤
  · by_cases hb : b = ⊤
    · rw [ha, hb]
    obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp hb
    exact (h n).mpr rfl
  obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp ha
  exact ((h n).mp rfl).symm

variable [Fact p.Prime] [CharP K p] [Algebra K L]

section
variable (p K L)

theorem pRank_eq_of_finite [Module.Finite K L] :
    pRank p L = pRank p K := by
  have := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hf : (frobenius L p).comp (algebraMap K L) =
      (algebraMap K L).comp (frobenius K p) :=
    RingHom.ext fun x => (map_pow _ x p).symm
  have hd := congrArg fieldDegree hf
  rw [fieldDegree_comp, fieldDegree_comp, fieldDegree_algebraMap, mul_comm (fieldDegree _)] at hd
  have he := Nat.eq_of_mul_eq_mul_left Module.finrank_pos hd
  apply enat_ext
  intro n
  rw [pRank_eq_iff_finrank, pRank_eq_iff_finrank, ← fieldDegree_eq_finrank, he,
    fieldDegree_eq_finrank]

theorem pRank_le_of_isAlgebraic [Algebra.IsAlgebraic K L] :
    pRank p L ≤ pRank p K := by
  rw [pRank_le_iff]
  intro n x hx
  let E := IntermediateField.adjoin K (Set.range x)
  have : Module.Finite K E := IntermediateField.finiteDimensional_adjoin
    (fun z _ => (Algebra.IsAlgebraic.isAlgebraic z).isIntegral)
  let y : Fin n → E := fun i => ⟨x i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩
  rw [← pRank_eq_of_finite p K E]
  exact pRank_le_iff.mp le_rfl n y (.of_map E.val hx E.val.injective)

end

variable {ι : Type*} [Finite ι] {x : ι → K}

section

variable {J : Type*} {b b' : Module.Basis J K L}

private theorem coord_pow (hb : ∀ j, b' j = b j ^ p) (j : J) (z : L) :
    b'.coord j (z ^ p) = b.coord j z ^ p := by
  classical
  have := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hm : z ∈ Submodule.span K (Set.range b) := b.span_eq.ge trivial
  induction hm using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    rw [← hb, b'.coord_apply, b.coord_apply,
        b'.repr_self_apply, b.repr_self_apply]
    split
    · rw [one_pow]
    · rw [zero_pow (NeZero.ne p)]
  | zero =>
    rw [zero_pow (NeZero.ne p), map_zero, map_zero, zero_pow (NeZero.ne p)]
  | add _ _ _ _ h₁ h₂ =>
    rw [add_pow_char, map_add, map_add, add_pow_char, h₁, h₂]
  | smul _ _ _ h =>
    rw [smul_pow, map_smul, map_smul, smul_pow, h]

theorem coord_pSum (hb : ∀ j, b' j = b j ^ p) (j : J) (x : ι → K)
    (c : (ι → Fin p) → L) :
    b'.coord j (pSum p (fun i => algebraMap K L (x i)) c) =
      pSum p x (fun e => b.coord j (c e)) := by
  let := Fintype.ofFinite (ι → Fin p)
  rw [pSum_eq, pSum_eq, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← map_pMonomial, mul_comm, ← Algebra.smul_def, map_smul, coord_pow hb, smul_eq_mul, mul_comm]

variable [Algebra.IsSeparable K L]

variable (p) in
theorem exists_basis_pow (b : Module.Basis J K L) :
    ∃ b' : Module.Basis J K L, ∀ j, b' j = b j ^ p := by
  have h₁ := b.linearIndependent.map_pow_expChar_pow_of_isSeparable p 1
  have h₂ := Field.span_map_pow_expChar_pow_eq_top_of_isSeparable p 1 b.span_eq
  rw [pow_one] at h₁ h₂
  exact ⟨.mk h₁ h₂.ge, Module.Basis.mk_apply _ _⟩

variable (L) in
theorem IsPIndependent.of_isSeparable (hx : IsPIndependent p x) :
    IsPIndependent p (fun i => algebraMap K L (x i)) := by
  let b := Module.Free.chooseBasis K L
  obtain ⟨b', hb⟩ := exists_basis_pow p b
  intro c d he
  funext e
  apply b.ext_elem
  intro j
  have hj := congrArg (b'.coord j) he
  rw [coord_pSum hb, coord_pSum hb] at hj
  exact congrFun (hx hj) e

theorem isPIndependent_map_iff_of_isSeparable :
    IsPIndependent p (fun i => algebraMap K L (x i)) ↔ IsPIndependent p x :=
  ⟨fun h => .of_map _ h (algebraMap K L).injective,
    IsPIndependent.of_isSeparable L⟩

variable (p K L) in
theorem pRank_eq_of_isSeparable : pRank p L = pRank p K := by
  refine le_antisymm (pRank_le_of_isAlgebraic p K L) (pRank_le_iff.mpr fun n _ h => ?_)
  exact pRank_le_iff.mp le_rfl n _ (h.of_isSeparable L)

variable (p K L) in
theorem pField_eq_top_of_isSeparable :
    pField p (Set.range (algebraMap K L)) = ⊤ := by
  let E : IntermediateField K L :=
    (pField p (Set.range (algebraMap K L))).toIntermediateField
      (fun z => subset_pField ⟨z, rfl⟩)
  have hE : IntermediateField.adjoin K Set.univ ≤ E := by
    rw [IntermediateField.adjoin_eq_adjoin_pow_expChar_of_isSeparable' K L _ p,
        IntermediateField.adjoin_le_iff]
    rintro _ ⟨z, -, rfl⟩
    exact pow_mem_pField p _ z
  exact top_unique (fun _ _ => hE (IntermediateField.subset_adjoin K _ trivial))

variable (L) in
theorem IsPSpanning.of_isSeparable (hx : IsPSpanning p x) :
    IsPSpanning p (fun i => algebraMap K L (x i)) := by
  have := charP_of_injective_algebraMap (algebraMap K L).injective p
  rw [isPSpanning_iff_pField_eq_top, eq_top_iff,
      ← pField_eq_top_of_isSeparable p K L, pField_le_pField]
  rintro _ ⟨z, rfl⟩
  obtain ⟨c, rfl⟩ := hx z
  rw [map_pSum]
  exact mem_pField_range.mpr ⟨_, rfl⟩

theorem isPSpanning_map_iff_of_isSeparable :
    IsPSpanning p (fun i => algebraMap K L (x i)) ↔ IsPSpanning p x := by
  classical
  refine ⟨fun h z => ?_, IsPSpanning.of_isSeparable L⟩
  let b := Module.Free.chooseBasis K L
  obtain ⟨b', hb⟩ := exists_basis_pow p b
  obtain ⟨j⟩ := b.index_nonempty
  obtain ⟨c, hc⟩ := h (z • b' j)
  refine ⟨fun e => b.coord j (c e), ?_⟩
  rw [← coord_pSum hb, hc, map_smul, b'.coord_apply, b'.repr_self_apply,
      if_pos rfl, smul_eq_mul, mul_one]

theorem isPBasis_map_iff_of_isSeparable :
    IsPBasis p (fun i => algebraMap K L (x i)) ↔ IsPBasis p x :=
  and_congr isPIndependent_map_iff_of_isSeparable isPSpanning_map_iff_of_isSeparable

variable (L) in
theorem IsPBasis.of_isSeparable (hx : IsPBasis p x) :
    IsPBasis p (fun i => algebraMap K L (x i)) :=
  isPBasis_map_iff_of_isSeparable.mpr hx

end

theorem formallyUnramified_of_pField_eq_top
    (h : pField p (Set.range (algebraMap K L)) = ⊤) :
    Algebra.FormallyUnramified K L := by
  rw [Algebra.FormallyUnramified.iff_comp_injective]
  intro B _ _ I hI f g he
  have hall : (pField p (Set.range (algebraMap K L))).toSubring ≤
      (f.equalizer g).toSubring := by
    apply pField_le_subring
    · intro z
      apply (f.mem_equalizer g _).mpr
      cases subsingleton_or_nontrivial B
      · exact Subsingleton.elim _ _
      have := charP_of_injective_algebraMap (algebraMap K B).injective p
      have hz : f z - g z ∈ I := (Ideal.Quotient.mk_eq_mk_iff_sub_mem ..).mp
        (AlgHom.congr_fun he z)
      have hIp : I ^ p ≤ ⊥ :=
        (Ideal.pow_le_pow_right (Fact.out : p.Prime).two_le).trans hI.le
      rw [map_pow, map_pow, ← sub_eq_zero, ← sub_pow_char]
      exact hIp (Ideal.pow_mem_pow hz p)
    · rintro _ ⟨z, rfl⟩
      exact (f.equalizer g).algebraMap_mem z
  rw [h] at hall
  exact AlgHom.ext fun z => (f.mem_equalizer g z).mp (hall trivial)

variable (p K L) in
theorem isSeparable_iff_pField_eq_top [Algebra.EssFiniteType K L] :
    Algebra.IsSeparable K L ↔ pField p (Set.range (algebraMap K L)) = ⊤ :=
  ⟨fun _ => pField_eq_top_of_isSeparable p K L,
    fun h => (Algebra.FormallyUnramified.iff_isSeparable K L).mp
      (formallyUnramified_of_pField_eq_top h)⟩

theorem IsPSpanning.isSeparable [Algebra.EssFiniteType K L]
    (h : IsPSpanning p (fun i => algebraMap K L (x i))) :
    Algebra.IsSeparable K L := by
  have := charP_of_injective_algebraMap (algebraMap K L).injective p
  rw [isSeparable_iff_pField_eq_top p K L, eq_top_iff, ← h.pField_eq_top]
  exact pField_mono (Set.range_subset_iff.mpr fun i => ⟨_, rfl⟩)

open IntermediateField in

theorem IsPBasis.isSeparable_iff [Algebra.IsAlgebraic K L]
    (hx : IsPBasis p x) :
    Algebra.IsSeparable K L ↔ IsPIndependent p (fun i => algebraMap K L (x i)) := by
  refine ⟨fun _ => hx.independent.of_isSeparable L, fun h => ⟨fun z => ?_⟩⟩
  rw [← isSeparable_adjoin_simple_iff_isSeparable]
  let E := K⟮z⟯
  have : Module.Finite K E :=
    adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
  have := charP_of_injective_algebraMap (algebraMap K E).injective p
  have hy : IsPIndependent p (fun i => algebraMap K E (x i)) :=
    .of_map E.val h E.val.injective
  have hr : pRank p E ≤ Nat.card ι := by rw [pRank_eq_of_finite p K E, hx.pRank_eq]
  exact (hy.isPBasis hr).spanning.isSeparable

end OAI.RingTheory.Frobenius
end


-- === MODULE OAI.RingTheory.Frobenius.ResidueExtension ===
section

section
noncomputable section

namespace OAI.RingTheory.Frobenius

open OAI.Analysis.Nonarchimedean Reduction
open scoped OAI.Analysis.Nonarchimedean.Unramified

universe u

section Subfields
variable {Z : Type u} [Field Z] {A B C : Subfield Z}

public def FiniteSubfieldExtension (A B : Subfield Z) : Prop :=
  ∃ _ : Fact (A ≤ B), FiniteDimensional A B

theorem FiniteSubfieldExtension.le (h : FiniteSubfieldExtension A B) : A ≤ B :=
  h.choose.out

theorem FiniteSubfieldExtension.mk (A B : Subfield Z) [Fact (A ≤ B)] [FiniteDimensional A B] :
    FiniteSubfieldExtension A B :=
  ⟨inferInstance, inferInstance⟩

theorem FiniteSubfieldExtension.refl (A : Subfield Z) : FiniteSubfieldExtension A A :=
  ⟨⟨le_rfl⟩, inferInstanceAs (Module.Finite A A)⟩

theorem FiniteSubfieldExtension.trans (h : FiniteSubfieldExtension A B) (h' :
    FiniteSubfieldExtension B C) : FiniteSubfieldExtension A C := by
  have : Fact (A ≤ C) := ⟨h.le.trans h'.le⟩
  obtain ⟨_, _⟩ := h
  obtain ⟨_, _⟩ := h'
  exact ⟨this, FiniteDimensional.trans A B C⟩

theorem FiniteSubfieldExtension.adjoin {s : Set Z} (hs : s.Finite)
    (ha : ∀ x ∈ s, IsAlgebraic A x) :
    FiniteSubfieldExtension A (A ⊔ Subfield.closure s) := by
  have he : (IntermediateField.adjoin A s).toSubfield = A ⊔ Subfield.closure s := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_union,
      show Set.range (algebraMap A Z) = ↑A from Subtype.range_coe, Subfield.closure_eq]
  rw [← he]
  have := hs.to_subtype
  exact ⟨⟨he.symm ▸ le_sup_left⟩, IntermediateField.finiteDimensional_adjoin
    (fun x hx ↦ (ha x hx).isIntegral)⟩

theorem FiniteSubfieldExtension.extend (h : FiniteSubfieldExtension A B) (hAC : A ≤ C) :
    FiniteSubfieldExtension C (C ⊔ B) := by
  obtain ⟨hAB, hfin⟩ := h
  have : Fact (A ≤ C) := ⟨hAC⟩
  let b := Module.finBasis A B
  let s := Set.range (B.subtype ∘ b)
  have he : C ⊔ B = C ⊔ Subfield.closure s := by
    refine le_antisymm (sup_le le_sup_left ?_) (sup_le_sup le_rfl (Subfield.closure_le.mpr ?_))
    · intro x hx
      rw [show x = B.subtype ⟨x, hx⟩ from rfl, ← b.sum_repr ⟨x, hx⟩, map_sum]
      refine sum_mem fun i _ ↦ ?_
      rw [Algebra.smul_def, map_mul]
      exact mul_mem (SetLike.le_def.mp le_sup_left (hAC (b.repr _ i).property))
        (SetLike.le_def.mp le_sup_right (Subfield.subset_closure ⟨i, rfl⟩))
    · exact Set.range_subset_iff.mpr (fun i ↦ (b i).property)
  rw [he]
  apply FiniteSubfieldExtension.adjoin (Set.finite_range _)
  rintro _ ⟨i, rfl⟩
  exact ((IsAlgebraic.of_finite A (b i)).algHom (IsScalarTower.toAlgHom A B Z)).tower_top C

variable {p : ℕ}

theorem FiniteSubfieldExtension.pRank [Fact p.Prime] [CharP Z p] (h : FiniteSubfieldExtension A B) :
    pRank p B = pRank p A := by
  obtain ⟨_, _⟩ := h
  exact pRank_eq_of_finite p A B

end Subfields

variable {Z : Type u} [NormedField Z] [IsUltrametricDist Z]

public def residueInclusion (A : Subfield Z) : ResidueRing A →+* ResidueRing Z :=
  ResidueRing.map ⟨A.subtype, fun _ ↦ le_rfl⟩

theorem residueInclusion_residue (A : Subfield Z) (x : A) :
    residueInclusion A (residue x) = residue (x : Z) :=
  (residue_map_of_isometry _ (fun _ _ ↦ rfl) _).symm

public def residueSubfield (A : Subfield Z) : Subfield (ResidueRing Z) :=
  (residueInclusion A).fieldRange

variable {A B : Subfield Z} {p : ℕ}

theorem residue_mem_residueSubfield {x : Z} (hx : x ∈ A) : residue x ∈ residueSubfield A :=
  ⟨_, residueInclusion_residue _ ⟨x, hx⟩⟩

theorem residueSubfield_lift {x : ResidueRing Z} (hx : x ∈ residueSubfield A) :
    ∃ y ∈ A, ‖y‖ ≤ 1 ∧ residue y = x := by
  obtain ⟨z, rfl⟩ := hx
  obtain ⟨y, hy, rfl⟩ := exists_residue z
  exact ⟨y, y.property, hy, (residueInclusion_residue A y).symm⟩

theorem residueSubfield_mono : Monotone (residueSubfield (Z := Z)) := by
  intro A B h x hx
  obtain ⟨_, hy, _, rfl⟩ := residueSubfield_lift hx
  exact residue_mem_residueSubfield (h hy)

public def residueSubfieldEquiv (A : Subfield Z) : ResidueRing A ≃+* residueSubfield A :=
  (residueInclusion A).rangeRestrictFieldEquiv

theorem pRank_residueSubfield (A : Subfield Z) : pRank p (ResidueRing A) = pRank p (residueSubfield A) :=
  pRank_ringEquiv p (residueSubfieldEquiv A)

private theorem linearIndependent_lift [Fact (A ≤ B)] [Fact (residueSubfield A ≤ residueSubfield B)]
    {ι : Type u} (b : ι → residueSubfield B) (h : LinearIndependent (residueSubfield A) b)
    (v : ι → B) (hv : ∀ i, ‖(v i : Z)‖ ≤ 1) (hb : ∀ i, residue (v i : Z) = (b i : ResidueRing Z)) :
    LinearIndependent A v := by
  refine linearIndependent_iff'.mpr fun s c hc i hi ↦ ?_
  by_contra hi0
  obtain ⟨j, hj, hm⟩ := Finset.exists_max_image s (fun i ↦ ‖c i‖) ⟨i, hi⟩
  have hjp : 0 < ‖c j‖ := (norm_pos_iff.mpr hi0).trans_le (hm i hi)
  let a (i : ι) := (c j : Z)⁻¹ * c i
  have ha i (hi : i ∈ s) : ‖a i‖ ≤ 1 := by
    unfold a
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ (show 0 < ‖(c j : Z)‖ from hjp), mul_one]
    exact hm i hi
  have hz : ∑ i ∈ s, a i * (v i : Z) = 0 := by
    simp only [a, mul_assoc, ← Finset.mul_sum]
    change _ * ∑ i ∈ s, B.subtype (c i • v i) = 0
    rw [← map_sum, hc, map_zero, mul_zero]
  let d (i : ι) : residueSubfield A := ⟨residue (a i), residue_mem_residueSubfield
    (mul_mem (inv_mem (c j).property) (c i).property)⟩
  have H : ∑ i ∈ s, d i • b i = 0 := by
    apply (residueSubfield B).subtype.injective
    rw [map_sum, map_zero, ← residue_zero, ← hz, residue_sum]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [residue_mul (ha i hi) (hv i), hb]; rfl
    · intro i hi
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ha i hi)).trans (hv i)
  have hj0 : residue (a j) = 0 :=
    congrArg Subtype.val (linearIndependent_iff'.mp h s d H j hj)
  rw [show a j = 1 from inv_mul_cancel₀ (norm_pos_iff.mp hjp), residue_one] at hj0
  exact one_ne_zero hj0

theorem FiniteSubfieldExtension.on_residue (h : FiniteSubfieldExtension A B) :
    FiniteSubfieldExtension (residueSubfield A) (residueSubfield B) := by
  have : Fact (residueSubfield A ≤ residueSubfield B) := ⟨residueSubfield_mono h.le⟩
  obtain ⟨_, _⟩ := h
  let b := Module.Free.chooseBasis (residueSubfield A) (residueSubfield B)
  choose v hm hv hb using fun i ↦ residueSubfield_lift (b i).property
  have := (linearIndependent_lift b b.linearIndependent (fun i ↦ ⟨v i, hm i⟩) hv hb).finite
  exact ⟨inferInstance, Module.Finite.of_basis b⟩

theorem FiniteSubfieldExtension.reduction_infinite (h : FiniteSubfieldExtension A B)
    (hi : Infinite (ResidueRing B)) : Infinite (ResidueRing A) := by
  refine ⟨fun hf ↦ ?_⟩
  have : Finite (residueSubfield A) := Finite.of_injective (residueSubfieldEquiv A).symm
      (residueSubfieldEquiv A).symm.injective
  obtain ⟨_, _⟩ := h.on_residue
  have : Finite (residueSubfield B) := Module.finite_of_finite (residueSubfield A)
  have := Finite.of_injective (residueSubfieldEquiv B) (residueSubfieldEquiv B).injective
  exact hi.false

variable [Fact p.Prime] [CharP Z p]

theorem IsOrthonormalPBasis.residueSubfield_le {F : Subfield Z} {ι : Type} [Finite ι] {x : ι → F}
    (h : IsOrthonormalPBasis p x) {P : Subfield (ResidueRing Z)}
    (hp : ∀ z ∈ residueSubfield F, z ^ p ∈ P) (hx : ∀ i, Reduction.residue (x i : Z) ∈ P) :
    residueSubfield F ≤ P := by
  rintro _ ⟨z, rfl⟩
  exact h.residue.spanning.map_mem (residueInclusion F) P (fun a ↦ hp _ ⟨_, rfl⟩)
    (fun i ↦ (residueInclusion_residue F (x i)).symm ▸ hx i) z

end OAI.RingTheory.Frobenius
end


-- === MODULE OAI.AlgebraicGeometry.Resolution.Arcs.DefectField ===
section

open OAI.RingTheory.Frobenius OAI.RingTheory OAI.Analysis.Nonarchimedean Reduction
open scoped OAI.Analysis.Nonarchimedean.Unramified

section
noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Arcs

universe u

public structure DefectField (p n : ℕ) (Z : Type u) [NormedField Z] [IsUltrametricDist Z] where
  
  ground : Subfield Z
  
  rational : Subfield Z
  
  ultrapower : Subfield Z
  coordinates : Fin n → Z
  saturation : Saturation Z
  residueRank : ℕ
  
  markers : Fin residueRank → UnitBall rational
  ground_le : ground ≤ rational
  coordinates_mem : ∀ i, coordinates i ∈ rational
  perfect : PerfectRing ground p
  radii : AllRadii ground
  dense_eq : (Subfield.closure (ground ∪ Set.range coordinates)).topologicalClosure = rational
  pBasis : IsPBasis p (fun i ↦ (⟨coordinates i, coordinates_mem i⟩ : rational))
  defect : ¬ ∃ a : Fin n → ResidueRing rational, IsPIndependent p a
  no_potent_arc : ¬ ∃ f : rational →+* PowerSeries rational, IsPotentArc 1 f
  rational_le : rational ≤ ultrapower
  diagonalStable : saturation.DiagonalStable ultrapower
  isMetricUltrapower : Saturation.IsMetricUltrapower (Subfield.inclusion rational_le)
  markers_mem : ∀ i, ((markers i : rational) : Z) ∈ Subring.closure (ground ∪ Set.range coordinates)
  markers_pBasis : IsPBasis p (fun i ↦ ResidueRing.mk (markers i))

namespace DefectField

section Coordinates

variable {p n : ℕ} {Z : Type u} [NormedField Z] [IsUltrametricDist Z]
  (s : DefectField p n Z) {ι : Type}

public def marker (i : Fin s.residueRank) : Z :=
  (s.markers i : s.rational)

public def coordinateRing (X : ι → Z) : Subring Z :=
  Subring.closure (s.ground ∪ Set.range X)

public def allCoordinateRing : Subring Z :=
  s.coordinateRing s.coordinates

public def coordinateField (X : ι → Z) : Subfield Z :=
  Subfield.closure (s.ground ∪ Set.range X)

public def generatedField (D : Subfield Z) : Subfield Z :=
  Subfield.closure (D ∪ Set.range s.coordinates)

public def completedField (D : Subfield Z) : Subfield Z :=
  (s.generatedField D).topologicalClosure

public def PoweredCoordinates (X : ι → Z) : Prop :=
  ∃ (e : ι ↪ Fin n) (a : ι → ℕ), ∀ i, X i = s.coordinates (e i) ^ p ^ a i

public structure CoordinateBasis [Finite ι] (X : ι → Z) (D : Subfield Z) : Prop where
  powered : s.PoweredCoordinates X
  mem : ∀ i, X i ∈ D
  pBasis : IsPBasis p (fun i ↦ (⟨X i, mem i⟩ : D))
  ground_le : s.ground ≤ D
  le : D ≤ s.ultrapower

public def FullResidueRank (D : Subfield Z) : Prop :=
  ∃ a : Fin n → ResidueRing (s.completedField D), IsPIndependent p a

public structure CompleteCoordinateBasis [Finite ι] (X : ι → Z) (D : Subfield Z) : Prop
    extends s.CoordinateBasis X D where
  full : s.FullResidueRank D
  sphericallyComplete : SphericallyComplete D
  infinite : Infinite (ResidueRing D)

public structure AdmissibleBasis [Finite ι] (X : ι → Z) (D : Subfield Z) : Prop
    extends s.CompleteCoordinateBasis X D where
  diagonalStable : s.saturation.DiagonalStable D

variable (X : ι → Z) (D : Subfield Z)

theorem ground_le_coordinateRing : s.ground.toSubring ≤ s.coordinateRing X :=
  fun _ ha ↦ Subring.subset_closure (.inl ha)

theorem mem_coordinateRing (i : ι) : X i ∈ s.coordinateRing X :=
  Subring.subset_closure (.inr ⟨_, rfl⟩)

theorem coordinates_mem_allCoordinateRing (i : Fin n) : s.coordinates i ∈ s.allCoordinateRing :=
  s.mem_coordinateRing _ _

theorem marker_mem_allCoordinateRing (i : Fin s.residueRank) : s.marker i ∈ s.allCoordinateRing :=
  s.markers_mem i

theorem norm_marker (i : Fin s.residueRank) : ‖s.marker i‖ ≤ 1 :=
  (s.markers i).norm_le

theorem allCoordinateRing_le : s.allCoordinateRing ≤ s.rational.toSubring :=
  Subring.closure_le.mpr (Set.union_subset s.ground_le (Set.range_subset_iff.mpr s.coordinates_mem))

theorem coordinateRing_le_coordinateField : s.coordinateRing X ≤ (s.coordinateField X).toSubring :=
  Subring.closure_le.mpr Subfield.subset_closure

theorem coordinateField_le_iff : s.coordinateField X ≤ D ↔ s.coordinateRing X ≤ D.toSubring :=
  Subfield.closure_le.trans Subring.closure_le.symm

theorem le_generatedField : D ≤ s.generatedField D :=
  fun _ ha ↦ Subfield.subset_closure (.inl ha)

theorem coordinates_mem_generatedField (i : Fin n) : s.coordinates i ∈ s.generatedField D :=
  Subfield.subset_closure (.inr ⟨_, rfl⟩)

theorem generatedField_le_iff (H : Subfield Z) :
    s.generatedField D ≤ H ↔ D ≤ H ∧ ∀ i, s.coordinates i ∈ H :=
  Subfield.closure_le.trans <| Set.union_subset_iff.trans <|
    and_congr_right' Set.range_subset_iff

theorem generatedField_le_completedField : s.generatedField D ≤ s.completedField D :=
  (s.generatedField D).le_topologicalClosure

theorem le_completedField : D ≤ s.completedField D :=
  le_trans (s.le_generatedField D) (s.generatedField_le_completedField D)

theorem coordinates_mem_completedField (i : Fin n) : s.coordinates i ∈ s.completedField D :=
  s.generatedField_le_completedField D (s.coordinates_mem_generatedField D i)

theorem isClosed_completedField : IsClosed (s.completedField D : Set Z) :=
  (s.generatedField D).isClosed_topologicalClosure

theorem completedField_le {H : Subfield Z} (h : D ≤ H) (hr : ∀ i, s.coordinates i ∈ H)
    (hc : IsClosed (H : Set Z)) : s.completedField D ≤ H :=
  (s.generatedField D).topologicalClosure_minimal ((s.generatedField_le_iff D H).mpr ⟨h, hr⟩) hc

theorem completedField_mono : Monotone s.completedField :=
  fun _ _ h ↦ s.completedField_le _ (h.trans (s.le_completedField _))
      (s.coordinates_mem_completedField _) (s.isClosed_completedField _)

theorem completedField_ground : s.completedField s.ground = s.rational :=
  s.dense_eq

theorem rational_le_completedField (h : s.ground ≤ D) : s.rational ≤ s.completedField D :=
  s.completedField_ground ▸ s.completedField_mono h

public def inclusion : D →+* s.completedField D :=
  Subfield.inclusion (s.le_completedField D)

public def completedCoordinate (i : Fin n) : s.completedField D :=
  ⟨_, s.coordinates_mem_completedField D i⟩

public instance : Fact (D ≤ s.completedField D) := ⟨s.le_completedField D⟩

public instance : Fact (s.ground ≤ s.rational) := ⟨s.ground_le⟩
public instance : Fact (s.rational ≤ s.ultrapower) := ⟨s.rational_le⟩

public instance [CompleteSpace Z] : CompleteSpace (s.completedField D) :=
  (s.isClosed_completedField D).completeSpace_coe

public instance [CompleteSpace Z] : CompleteSpace s.rational := by rw [← s.completedField_ground]; infer_instance

public instance : SphericallyComplete s.ultrapower :=
  s.diagonalStable.sphericallyComplete

theorem completedField_le_ultrapower (h : D ≤ s.ultrapower) : s.completedField D ≤ s.ultrapower :=
  s.completedField_le D h (fun i ↦ s.rational_le (s.coordinates_mem i))
    (completeSpace_coe_iff_isComplete.mp (inferInstanceAs (CompleteSpace s.ultrapower))).isClosed

public instance : AllRadii s.ground := s.radii

theorem radii_of_le (h : s.ground ≤ D) : AllRadii D := by
  refine ⟨fun r hr ↦ ?_⟩
  obtain ⟨x, hx⟩ := AllRadii.exists_norm_eq (R := s.ground) r hr
  exact ⟨Subfield.inclusion h x, hx⟩

public instance : AllRadii s.rational :=
  s.radii_of_le s.rational s.ground_le

public instance : AllRadii s.ultrapower :=
  s.radii_of_le s.ultrapower (s.ground_le.trans s.rational_le)

public instance [AllRadii D] : AllRadii (s.completedField D) := by
  refine ⟨fun r hr ↦ ?_⟩
  obtain ⟨x, hx⟩ := AllRadii.exists_norm_eq (R := D) r hr
  exact ⟨s.inclusion D x, hx⟩

theorem poweredCoordinates_self : s.PoweredCoordinates s.coordinates :=
  ⟨.refl _, fun _ ↦ 0, by simp⟩

variable {s X D}

theorem PoweredCoordinates.mem_allCoordinateRing (h : s.PoweredCoordinates X) (i : ι) :
    X i ∈ s.allCoordinateRing := by
  obtain ⟨e, a, he⟩ := h
  rw [he]
  exact pow_mem (s.coordinates_mem_allCoordinateRing _) _

theorem PoweredCoordinates.coordinateRing_le (h : s.PoweredCoordinates X) :
    s.coordinateRing X ≤ s.allCoordinateRing :=
  Subring.closure_le.mpr (Set.union_subset (s.ground_le_coordinateRing _)
      (Set.range_subset_iff.mpr h.mem_allCoordinateRing))

variable [Finite ι]

theorem CoordinateBasis.coordinateField_le (h : s.CoordinateBasis X D) : s.coordinateField X ≤ D :=
  Subfield.closure_le.mpr (Set.union_subset h.ground_le (Set.range_subset_iff.mpr h.mem))

theorem CoordinateBasis.coordinateRing_le (h : s.CoordinateBasis X D) : s.coordinateRing X ≤ D.toSubring :=
  (s.coordinateField_le_iff X D).mp h.coordinateField_le

theorem CoordinateBasis.rational_le (h : s.CoordinateBasis X D) : s.rational ≤ s.completedField D :=
  s.rational_le_completedField D h.ground_le

theorem CoordinateBasis.allCoordinateRing_le (h : s.CoordinateBasis X D) :
    s.allCoordinateRing ≤ (s.completedField D).toSubring :=
  fun _ hx ↦ h.rational_le (s.allCoordinateRing_le hx)

theorem CoordinateBasis.completedField_le (h : s.CoordinateBasis X D) : s.completedField D ≤ s.ultrapower :=
  s.completedField_le_ultrapower D h.le

theorem CoordinateBasis.radii (h : s.CoordinateBasis X D) : AllRadii D :=
  s.radii_of_le D h.ground_le

theorem CoordinateBasis.coordinateRing_ind (h : s.CoordinateBasis X D) (T : Subring D)
    (hk : ∀ x : D, (x : Z) ∈ s.ground → x ∈ T)
    (hX : ∀ x : D, (x : Z) ∈ Set.range X → x ∈ T)
    (x : D) (hx : (x : Z) ∈ s.coordinateRing X) : x ∈ T := by
  have H : s.coordinateRing X ≤ T.map D.subtype := by
    refine Subring.closure_le.mpr (Set.union_subset ?_ ?_)
    · exact fun a ha ↦ ⟨⟨a, h.ground_le ha⟩, hk _ ha, rfl⟩
    · exact Set.range_subset_iff.mpr fun i ↦ ⟨⟨_, h.mem i⟩, hX _ ⟨i, rfl⟩, rfl⟩
  obtain ⟨y, hy, he⟩ := H hx
  exact (show y = x from Subtype.ext he) ▸ hy

end Coordinates

section Bases

variable {p n : ℕ} {Z : Type u} [NormedField Z] [IsUltrametricDist Z]
    {ι : Type} [Finite ι]
variable {s : DefectField p n Z} {X : ι → Z} {D : Subfield Z}
    {κ : Type} [Finite κ] {x : κ → s.rational}

theorem CoordinateBasis.monomialBound_map (h : s.CoordinateBasis X D) {c : ℝ} (hx : PMonomialBound p x c) :
    PMonomialBound p (Subfield.inclusion h.rational_le ∘ x) c :=
  .of_map (Subfield.inclusion h.completedField_le) (fun _ ↦ rfl)
      (s.isMetricUltrapower.hasNormApproximation.monomialBound hx)

theorem CoordinateBasis.iInf {D : ℕ → Subfield Z} (h : ∀ i, s.CoordinateBasis X (D i)) (ha : Antitone D) :
    s.CoordinateBasis X (⨅ i, D i) where
  powered := (h 0).powered
  mem i := Subfield.mem_iInf.mpr fun j ↦ (h j).mem i
  pBasis := isPBasis_iInf D ha.directed_ge X (fun j ↦ (h j).mem) (fun j ↦ (h j).pBasis)
  ground_le := le_iInf fun i ↦ (h i).ground_le
  le := iInf_le_of_le 0 (h 0).le

variable [Fact p.Prime] [CharP Z p]

theorem CoordinateBasis.exists_orthonormalPBasis [SphericallyComplete D] (h : s.CoordinateBasis X D) :
    ∃ b : Fin (Nat.card ι) → D, IsOrthonormalPBasis p b := by
  have := h.radii
  exact exists_isOrthonormalPBasis_spherical h.pBasis.pRank_eq

theorem CompleteCoordinateBasis.exists_orthonormalPBasis (h : s.CompleteCoordinateBasis X D) :
    ∃ b : Fin (Nat.card ι) → D, IsOrthonormalPBasis p b := by
  have := h.sphericallyComplete
  exact h.toCoordinateBasis.exists_orthonormalPBasis

variable [CompleteSpace Z]

theorem CoordinateBasis.pBasis_map (h : s.CoordinateBasis X D) (hx : IsPBasis p x) :
    IsPBasis p (Subfield.inclusion h.rational_le ∘ x) := by
  rw [isPBasis_iff]
  constructor
  · exact .of_map (Subfield.inclusion h.completedField_le) (s.isMetricUltrapower.pBasis hx).independent
      (RingHom.injective _)
  let u := Set.range (Subfield.inclusion h.rational_le ∘ x)
  have hclosed : IsClosed (pField p u : Set (s.completedField D)) := by
    have heq : (pField p u : Set (s.completedField D)) =
        Set.range (pSum p (Subfield.inclusion h.rational_le ∘ x)) := Set.ext fun _ ↦ mem_pField_range
    rw [heq]
    exact isClosed_range_pSum ..
  have hE : ∀ a : s.rational, Subfield.inclusion h.rational_le a ∈ pField p u :=
    hx.spanning.map_mem_pField _ (fun i ↦ subset_pField ⟨i, rfl⟩)
  have hD : ∀ a : D, s.inclusion D a ∈ pField p u :=
    h.pBasis.spanning.map_mem_pField _ (fun i ↦ hE ⟨_,
        s.allCoordinateRing_le (h.powered.mem_allCoordinateRing i)⟩)
  have H : s.completedField D ≤ (pField p u).map (s.completedField D).subtype :=
    s.completedField_le D (fun a ha ↦ ⟨_, hD ⟨a, ha⟩, rfl⟩)
      (fun i ↦ ⟨_, hE ⟨_, s.coordinates_mem i⟩, rfl⟩)
      ((s.isClosed_completedField D).isClosedEmbedding_subtypeVal.isClosedMap _ hclosed)
  intro a
  obtain ⟨z, hz, he⟩ := H a.property
  exact (show z = a from Subtype.ext he) ▸ mem_pField_range.mp hz

theorem CoordinateBasis.pBasis_completedField (h : s.CoordinateBasis X D) :
    IsPBasis p (s.completedCoordinate D) :=
  (show Subfield.inclusion h.rational_le ∘ (fun i ↦ ⟨_, s.coordinates_mem i⟩) = s.completedCoordinate D from rfl) ▸
    h.pBasis_map s.pBasis

end Bases

open OAI.Analysis.Nonarchimedean.NormedSpace

section Finite

variable {Z : Type u} [NormedField Z] [IsUltrametricDist Z] {p : ℕ}

variable {n : ℕ} {s : DefectField p n Z} {C D : Subfield Z}
    {ι : Type} [Finite ι] {X : ι → Z}
    [CompleteSpace Z]

theorem finiteExtension_completedField (h : FiniteSubfieldExtension C D) :
    FiniteSubfieldExtension (s.completedField C) (s.completedField D) := by
  have he : FiniteSubfieldExtension (s.completedField C) (s.completedField C ⊔ D) :=
      h.extend (s.le_completedField C)
  have hc : IsClosed (↑(s.completedField C ⊔ D) : Set Z) := by
    obtain ⟨_, _⟩ := he
    exact (completeSpace_coe_iff_isComplete.mp
      (finiteDimensional_complete (s.completedField C) (↥(s.completedField C ⊔ D)))).isClosed
  have heq : s.completedField D = s.completedField C ⊔ D := le_antisymm
    (s.completedField_le D le_sup_right (fun i ↦ he.le (s.coordinates_mem_completedField C i)) hc)
    (sup_le (s.completedField_mono h.le) (s.le_completedField D))
  rwa [heq]

variable [Fact p.Prime] [CharP Z p]

omit [CompleteSpace Z] in
theorem fullResidueRank_iff : s.FullResidueRank C ↔ n ≤ pRank p (residueSubfield (s.completedField C)) := by
  rw [← pRank_residueSubfield]
  exact ⟨fun ⟨_, ha⟩ ↦ by simpa only [Nat.card_fin] using ha.card_le_pRank,
    fun h ↦ exists_isPIndependent h⟩

variable [Fact (C ≤ D)] [FiniteDimensional C D]

theorem FullResidueRank.of_finite_extension (h : s.FullResidueRank D) : s.FullResidueRank C := by
  rwa [fullResidueRank_iff, ← (finiteExtension_completedField (s := s) (.mk C D)).on_residue.pRank,
    ← fullResidueRank_iff]

theorem AdmissibleBasis.of_finite_extension (h : s.AdmissibleBasis X D) (ha : s.saturation.DiagonalStable C)
    (hr : s.coordinateRing X ≤ C.toSubring) : s.AdmissibleBasis X C where
  powered := h.powered
  mem i := hr (s.mem_coordinateRing X i)
  ground_le := (s.ground_le_coordinateRing X).trans hr
  le := (Fact.out : C ≤ D).trans h.le
  pBasis := by
    apply IsPIndependent.isPBasis
    · exact .of_map (Subfield.inclusion (Fact.out : C ≤ D)) h.pBasis.independent
        (RingHom.injective _)
    · rw [← (FiniteSubfieldExtension.mk C D).pRank, h.pBasis.pRank_eq]
  full := h.full.of_finite_extension
  sphericallyComplete := ha.sphericallyComplete
  infinite := (FiniteSubfieldExtension.mk C D).reduction_infinite h.infinite
  diagonalStable := ha

end Finite

section

variable {p : ℕ} [Fact p.Prime] {Z : Type u} [Field Z]
variable [CharP Z p] {A T : Subfield Z}

private theorem pRank_le_of_generates (h : T ≤ A)
    (gen : ∀ P : Subfield Z, (∀ z ∈ A, z ^ p ∈ P) → T ≤ P → A ≤ P) :
    pRank p A ≤ pRank p T := by
  rcases eq_or_ne (pRank p T) ⊤ with he | he
  · exact he.symm ▸ le_top
  obtain ⟨n, x, hx⟩ := exists_isPBasis_of_finite_pRank he
  let y := Subfield.inclusion h ∘ x
  rw [hx.pRank_eq]
  refine IsPSpanning.pRank_le_card (x := y) ?_
  rw [isPSpanning_iff_pField_eq_top]
  let P := (pField p (Set.range y)).map A.subtype
  have hp : ∀ z ∈ A, z ^ p ∈ P :=
    fun z hz ↦ ⟨_, pow_mem_pField _ _ (⟨z, hz⟩ : A), rfl⟩
  have ht : ∀ a : T, (a : Z) ∈ P :=
    hx.spanning.map_mem T.subtype P (fun a ↦ hp _ (h a.property))
      (fun i ↦ ⟨_, subset_pField ⟨i, rfl⟩, rfl⟩)
  refine top_unique fun a _ ↦ ?_
  obtain ⟨v, hv, he⟩ := gen P hp (fun z hz ↦ ht ⟨_, hz⟩) a.property
  exact (show v = a from Subtype.ext he) ▸ hv

end

variable {p n : ℕ} [Fact p.Prime] {Z : Type u} [NormedField Z]
  [IsUltrametricDist Z] [CharP Z p]

variable {s : DefectField p n Z} {C D : Subfield Z}

theorem descend_fullResidueRank (h : s.FullResidueRank D) (hCD : C ≤ D)
    (D' T : Subfield Z) (hD : FiniteSubfieldExtension D D') (hT :
        FiniteSubfieldExtension (s.completedField C) T)
    (gD : ∀ P : Subfield (ResidueRing Z), (∀ z ∈ residueSubfield D', z ^ p ∈ P) →
      residueSubfield (s.completedField C) ≤ P → residueSubfield D' ≤ P)
    (gL : ∀ P : Subfield (ResidueRing Z), (∀ z ∈ residueSubfield (s.completedField D), z ^ p ∈ P) →
      residueSubfield D' ≤ P → residueSubfield T ≤ P → residueSubfield (s.completedField D) ≤ P) :
    s.FullResidueRank C := by
  
  
  have hL := hD.on_residue.extend (residueSubfield_mono (s.le_completedField D))
  have he := hL.trans (hT.on_residue.extend ((residueSubfield_mono
      (s.completedField_mono hCD)).trans hL.le))
  rw [fullResidueRank_iff, ← he.pRank] at h
  rw [fullResidueRank_iff, ← hT.on_residue.pRank]
  refine h.trans (pRank_le_of_generates le_sup_right fun P hp ht ↦ ?_)
  have hd : residueSubfield D' ≤ P := gD _ (fun z hz ↦ hp z
    (SetLike.le_def.mp (le_sup_right.trans le_sup_left) hz)) (hT.on_residue.le.trans ht)
  have hl := gL _ (fun z hz ↦ hp z (he.le hz)) hd ht
  exact sup_le (sup_le hl hd) ht

end DefectField
end OAI.AlgebraicGeometry.Resolution.Arcs
end


-- === MODULE OAI.LinearAlgebra.Unitriangular.Basic ===
section

section

noncomputable section

namespace OAI.LinearAlgebra

public structure Unitriangular (n : ℕ) (R : Type*) [CommRing R] where
  toMatrix : Matrix (Fin n) (Fin n) R
  diag_one : ∀ i, toMatrix i i = 1
  below_diag_zero : ∀ {i j}, j < i → toMatrix i j = 0

namespace Unitriangular

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] {m n k : ℕ}

public instance : CoeFun (Unitriangular n R) (fun _ => Fin n → Fin n → R) := ⟨toMatrix⟩

@[simp] theorem diag_one_eq (g : Unitriangular n R) (i : Fin n) : g i i = 1 := g.diag_one i

theorem toMatrix_injective : Function.Injective (toMatrix : Unitriangular n R → _) := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl
  rfl

theorem ext {x y : Unitriangular n R} (h : ∀ i j, x i j = y i j) : x = y :=
  toMatrix_injective (Matrix.ext h)

theorem ext_iff {x y : Unitriangular n R} : x = y ↔ ∀ i j, x i j = y i j :=
  ⟨fun h _ _ => h ▸ rfl, ext⟩

theorem ext_lt {x y : Unitriangular n R} (h : ∀ i j, i < j → x i j = y i j) : x = y := by
  refine ext fun i j => ?_
  rcases lt_trichotomy i j with h' | h' | h'
  · exact h i j h'
  · rw [h', diag_one, diag_one]
  · rw [x.below_diag_zero h', y.below_diag_zero h']

public abbrev UpperIndex (n : ℕ) := {ij : Fin n × Fin n // ij.1 < ij.2}

public def ofUpper (f : UpperIndex n → R) : Unitriangular n R where
  toMatrix := Matrix.of fun i j => if h : i < j then f ⟨(i, j), h⟩ else if i = j then 1 else 0
  diag_one i := by simp
  below_diag_zero h := by simp [h.not_gt, h.ne']

theorem ofUpper_apply (f : UpperIndex n → R) {i j} (h : i < j) : ofUpper f i j = f ⟨(i, j), h⟩ :=
  dif_pos h

public def upperEquiv : Unitriangular n R ≃ (UpperIndex n → R) where
  toFun x ij := x ij.val.1 ij.val.2
  invFun := ofUpper
  left_inv _ := ext_lt (fun _ _ h => ofUpper_apply _ h)
  right_inv _ := funext (fun ij => ofUpper_apply _ ij.property)

@[simp] theorem upperEquiv_apply (x : Unitriangular n R) (ij) :
    upperEquiv x ij = x ij.val.1 ij.val.2 := rfl

public instance : One (Unitriangular n R) where
  one := ⟨1, fun _ => Matrix.one_apply_eq _, fun h => Matrix.one_apply_ne h.ne'⟩

theorem one_apply (i j) : (1 : Unitriangular n R) i j = if i = j then 1 else 0 :=
  Matrix.one_apply

theorem one_apply_ne {i j} (h : i ≠ j) : (1 : Unitriangular n R) i j = 0 :=
  Matrix.one_apply_ne h

theorem toMatrix_one : (1 : Unitriangular n R).toMatrix = 1 := rfl

public instance : Mul (Unitriangular n R) where
  mul x y := {
    toMatrix := x.toMatrix * y.toMatrix
    diag_one i := by
      rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · rw [diag_one, diag_one, one_mul]
      · intro j _ h
        rcases h.lt_or_gt with h|h
        · rw [x.below_diag_zero h, zero_mul]
        · rw [y.below_diag_zero h, mul_zero]
    below_diag_zero {i j} h := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      rcases lt_or_ge k i with h'|h'
      · rw [x.below_diag_zero h', zero_mul]
      · rw [y.below_diag_zero (h.trans_le h'), mul_zero] }

theorem toMatrix_mul (x y : Unitriangular n R) : (x * y).toMatrix = x.toMatrix * y.toMatrix := rfl

theorem mul_apply (x y : Unitriangular n R) (i j) :
    (x * y) i j = ∑ k, x i k * y k j := rfl

public instance : Monoid (Unitriangular n R) where
  mul_assoc x y z := toMatrix_injective (mul_assoc x.toMatrix y.toMatrix z.toMatrix)
  one_mul x := toMatrix_injective (one_mul x.toMatrix)
  mul_one x := toMatrix_injective (mul_one x.toMatrix)

public instance : Subsingleton (Unitriangular 0 R) :=
  ⟨fun _ _ => ext fun i => i.elim0⟩

public instance : Subsingleton (Unitriangular 1 R) :=
  ⟨fun _ _ => ext_lt fun _ _ h => (h.ne (Subsingleton.elim ..)).elim⟩

public def actVec (x : Unitriangular n R) := x.toMatrix.mulVecLin

theorem actVec_apply (x : Unitriangular n R) (v) (i) :
    x.actVec v i = ∑ j, x i j * v j := rfl

@[simp] theorem actVec_one (v) : (1 : Unitriangular n R).actVec v = v := by
  simp [actVec, toMatrix_one]

@[simp] theorem actVec_mul (x y : Unitriangular n R) (v) :
    (x * y).actVec v = x.actVec (y.actVec v) := by
  simp only [actVec, toMatrix_mul, Matrix.mulVecLin_mul, LinearMap.comp_apply]

public def leadingBlock (h : m ≤ n) : Unitriangular n R →* Unitriangular m R where
  toFun x := {
    toMatrix := x.toMatrix.submatrix (Fin.castLE h) (Fin.castLE h)
    diag_one _ := x.diag_one _
    below_diag_zero h := x.below_diag_zero h }
  map_one' := ext_lt fun i j hij => by
    change (1 : Unitriangular n R) (i.castLE h) (j.castLE h) = _
    rw [one_apply_ne hij.ne, one_apply_ne ((Fin.castLE_injective h).ne hij.ne)]
  map_mul' x y := ext fun i j => by
    rw [mul_apply]
    change (x * y) (i.castLE h) (j.castLE h) = _
    rw [mul_apply]
    refine (Fintype.sum_of_injective _ (Fin.castLE_injective h) _ _ ?_ (fun _ => rfl)).symm
    intro k hk
    rw [Fin.range_castLE] at hk
    have : j.castLE h < k := show j.val < k.val from j.isLt.trans_le (le_of_not_gt hk)
    rw [y.below_diag_zero this, mul_zero]

theorem leadingBlock_apply (h : m ≤ n) (x : Unitriangular n R) (i j) :
    leadingBlock h x i j = x (i.castLE h) (j.castLE h) := rfl

@[simp] theorem leadingBlock_self (x : Unitriangular n R) : leadingBlock (Nat.le_refl n) x = x := rfl

@[simp] theorem leadingBlock_leadingBlock (h : k ≤ m) (h' : m ≤ n) (x : Unitriangular n R) :
    leadingBlock h (leadingBlock h' x) = leadingBlock (h.trans h') x := rfl

theorem leadingBlock_succ_apply (x : Unitriangular (n + 1) R) (i j) :
    leadingBlock (Nat.le_succ n) x i j = x i.castSucc j.castSucc := rfl

section Column

public def lastCol (x : Unitriangular (n + 1) R) : Fin n → R :=
  fun i => x i.castSucc (Fin.last n)

theorem lastCol_apply (x : Unitriangular (n + 1) R) (i) :
    x.lastCol i = x i.castSucc (Fin.last n) := rfl

@[simp] theorem lastCol_one : (1 : Unitriangular (n + 1) R).lastCol = 0 :=
  funext fun _ => one_apply_ne (Fin.castSucc_lt_last _).ne

theorem lastCol_mul (x y : Unitriangular (n + 1) R) :
    (x * y).lastCol = (leadingBlock (Nat.le_succ n) x).actVec y.lastCol + x.lastCol := by
  funext i
  rw [lastCol_apply, mul_apply, Fin.sum_univ_castSucc, diag_one, mul_one]
  rfl

theorem ext_lastCol {x y : Unitriangular (n + 1) R}
    (h : leadingBlock (Nat.le_succ n) x = leadingBlock (Nat.le_succ n) y) (hc : x.lastCol = y.lastCol) :
    x = y := by
  apply ext_lt
  intro i j hij
  induction i using Fin.lastCases with
  | last => exact ((Fin.le_last _).not_gt hij).elim
  | cast i =>
    induction j using Fin.lastCases with
    | last => exact congrFun hc i
    | cast j => exact congrArg (fun z : Unitriangular n R => z i j) h

public def snoc (x : Unitriangular n R) (v : Fin n → R) : Unitriangular (n + 1) R where
  toMatrix := Matrix.of fun i j =>
    Fin.lastCases (Fin.lastCases 1 (fun _ => 0) j) (fun i =>
      Fin.lastCases (v i) (x i) j) i
  diag_one i := by induction i using Fin.lastCases <;> simp
  below_diag_zero {i j} hij := by
    induction j using Fin.lastCases with
    | last => exact ((Fin.le_last _).not_gt hij).elim
    | cast j =>
      induction i using Fin.lastCases with
      | last => simp
      | cast i => simp [x.below_diag_zero (show j < i from hij)]

@[simp] theorem snoc_cast (x : Unitriangular n R) (v) (i j : Fin n) :
    x.snoc v i.castSucc j.castSucc = x i j := by simp [snoc]

@[simp] theorem snoc_last (x : Unitriangular n R) (v) (i : Fin n) :
    x.snoc v i.castSucc (Fin.last n) = v i := by simp [snoc]

@[simp] theorem leadingBlock_snoc (x : Unitriangular n R) (v) :
    leadingBlock (Nat.le_succ n) (x.snoc v) = x :=
  ext fun _ _ => snoc_cast ..

@[simp] theorem lastCol_snoc (x : Unitriangular n R) (v) : (x.snoc v).lastCol = v :=
  funext fun _ => snoc_last ..

@[simp] theorem snoc_lastCol (x : Unitriangular (n + 1) R) :
    (leadingBlock (Nat.le_succ n) x).snoc x.lastCol = x :=
  ext_lastCol (leadingBlock_snoc ..) (lastCol_snoc ..)

theorem snoc_mul_snoc (x y : Unitriangular n R) (v w) :
    x.snoc v * y.snoc w = (x * y).snoc (x.actVec w + v) := by
  apply ext_lastCol <;> simp [lastCol_mul]

@[simp] theorem snoc_zero : (1 : Unitriangular n R).snoc 0 = 1 := by
  apply ext_lastCol <;> simp

theorem leadingBlock_surjective (h : m ≤ n) :
    Function.Surjective (leadingBlock h : Unitriangular n R → Unitriangular m R) := by
  induction n, h using Nat.le_induction with
  | base => exact fun x => ⟨x, rfl⟩
  | succ n h ih =>
    intro x
    obtain ⟨x, rfl⟩ := ih x
    exact ⟨x.snoc 0, by rw [← leadingBlock_leadingBlock h (Nat.le_succ n), leadingBlock_snoc]⟩

end Column

theorem exists_inv (x : Unitriangular n R) : ∃ y, y * x = 1 := by
  induction n with
  | zero => exact ⟨1, Subsingleton.elim ..⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih (leadingBlock (Nat.le_succ n) x)
    exact ⟨y.snoc (-y.actVec x.lastCol), by apply ext_lastCol <;> simp [lastCol_mul, hy]⟩

public instance : Group (Unitriangular n R) where
  inv x := (exists_inv x).choose
  inv_mul_cancel x := (exists_inv x).choose_spec

theorem lastCol_inv (x : Unitriangular (n + 1) R) :
    x⁻¹.lastCol = -(leadingBlock (Nat.le_succ n) x)⁻¹.actVec x.lastCol := by
  rw [eq_neg_iff_add_eq_zero, add_comm, ← map_inv, ← lastCol_mul, inv_mul_cancel, lastCol_one]

theorem snoc_inv (x : Unitriangular n R) (v) :
    (x.snoc v)⁻¹ = x⁻¹.snoc (-x⁻¹.actVec v) := by
  apply ext_lastCol <;> simp [lastCol_inv]

public def lastColumnHom : Multiplicative (Fin n → R) →* Unitriangular (n + 1) R where
  toFun v := (1 : Unitriangular n R).snoc v.toAdd
  map_one' := snoc_zero
  map_mul' v w := by rw [snoc_mul_snoc, one_mul, actVec_one, add_comm w.toAdd]; rfl

theorem lastColumnHom_apply (v : Multiplicative (Fin n → R)) :
    lastColumnHom v = (1 : Unitriangular n R).snoc v.toAdd := rfl

theorem lastColumnHom_mul (v) (x : Unitriangular (n + 1) R) :
    lastColumnHom v * x = (leadingBlock (Nat.le_succ n) x).snoc (x.lastCol + v.toAdd) := by
  apply ext_lastCol <;> simp [lastColumnHom_apply, lastCol_mul]

theorem lastColumnHom_injective : Function.Injective (lastColumnHom (n := n) (R := R)) := by
  intro v w e
  have := congrArg lastCol e
  rw [lastColumnHom_apply, lastColumnHom_apply, lastCol_snoc, lastCol_snoc] at this
  exact Multiplicative.toAdd.injective this

theorem lastColumnHom_range (x : Unitriangular (n + 1) R) :
    (∃ v, lastColumnHom v = x) ↔ leadingBlock (Nat.le_succ n) x = 1 := by
  constructor
  · rintro ⟨v, rfl⟩
    exact leadingBlock_snoc ..
  · intro h
    exact ⟨Multiplicative.ofAdd x.lastCol,
      (show (1 : Unitriangular n R).snoc x.lastCol = x by rw [← h, snoc_lastCol])⟩

theorem mul_lastColumnHom (x : Unitriangular (n + 1) R) (v) :
    x * lastColumnHom v = lastColumnHom
      (Multiplicative.ofAdd ((leadingBlock (Nat.le_succ n) x).actVec v.toAdd)) * x := by
  rw [lastColumnHom_mul]
  apply ext_lastCol
  · simp [lastColumnHom_apply]
  · rw [lastCol_mul, lastColumnHom_apply, lastCol_snoc, lastCol_snoc]
    exact add_comm _ _

section Map

public def map (f : R →+* S) : Unitriangular n R →* Unitriangular n S where
  toFun x := {
    toMatrix := x.toMatrix.map f
    diag_one i := by rw [Matrix.map_apply, diag_one, map_one]
    below_diag_zero h := by rw [Matrix.map_apply, x.below_diag_zero h, map_zero] }
  map_one' := ext_lt fun _ _ hij => by
    dsimp only
    rw [Matrix.map_apply, one_apply_ne hij.ne, one_apply_ne hij.ne, map_zero]
  map_mul' x y := ext fun i j => by
    rw [mul_apply]
    simp only [Matrix.map_apply, mul_apply, map_sum, map_mul]

@[simp] theorem map_apply (f : R →+* S) (x : Unitriangular n R) (i j) :
    map f x i j = f (x i j) := rfl

@[simp] theorem map_id (x : Unitriangular n R) : map (RingHom.id R) x = x := rfl

theorem map_comp (g : S →+* T) (f : R →+* S) (x : Unitriangular n R) :
    map (g.comp f) x = map g (map f x) := rfl

theorem map_injective {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective (map (n := n) f) :=
  fun _ _ e => ext fun i j => hf (congrArg (fun z : Unitriangular n S => z i j) e)

theorem map_surjective {f : R →+* S} (hf : Function.Surjective f) :
    Function.Surjective (map (n := n) f) := by
  intro y
  choose u hu using fun ij => hf (upperEquiv y ij)
  refine ⟨ofUpper u, ext_lt fun i j h => ?_⟩
  rw [map_apply, ofUpper_apply u h, hu, upperEquiv_apply]

@[simp] theorem leadingBlock_map (f : R →+* S) (h : m ≤ n) (x : Unitriangular n R) :
    leadingBlock h (map f x) = map f (leadingBlock h x) := rfl

@[simp] theorem lastCol_map (f : R →+* S) (x : Unitriangular (n + 1) R) :
    (map f x).lastCol = f ∘ x.lastCol := rfl

@[simp] theorem map_snoc (f : R →+* S) (x : Unitriangular n R) (v) :
    map f (x.snoc v) = (map f x).snoc (f ∘ v) := by
  apply ext_lastCol <;> simp

theorem actVec_map (f : R →+* S) (x : Unitriangular n R) (v) :
    (map f x).actVec (f ∘ v) = f ∘ x.actVec v := by
  funext i
  simp [actVec_apply]

theorem upperEquiv_one : upperEquiv (1 : Unitriangular n R) = 0 :=
  _root_.funext fun i => one_apply_ne i.property.ne

theorem ofUpper_upperEquiv (g : Unitriangular n R) : ofUpper (upperEquiv g) = g :=
  upperEquiv.symm_apply_apply g

theorem ofUpper_zero : ofUpper (0 : UpperIndex n → R) = 1 := by
  rw [← upperEquiv_one, ofUpper_upperEquiv]

theorem map_ofUpper (φ : R →+* S) (x : UpperIndex n → R) :
    map φ (ofUpper x) = ofUpper (φ ∘ x) :=
  ext_lt fun _ _ hij => by simp [ofUpper_apply _ hij]

theorem upperEquiv_map (φ : R →+* S) (g : Unitriangular n R) :
    upperEquiv (map φ g) = φ ∘ upperEquiv g := rfl

theorem exists_map (f : R →+* S) {g : Unitriangular n S} (hg : ∀ i j, g i j ∈ Set.range f) :
    ∃ g₀ : Unitriangular n R, map f g₀ = g := by
  choose a ha using hg
  refine ⟨ofUpper (fun i => a i.val.1 i.val.2), ext_lt fun i j h => ?_⟩
  rw [map_apply, ofUpper_apply _ h]
  exact ha i j

variable {σ : Type*} [SetLike σ R] [SubringClass σ R]

theorem exists_subtype (s : σ) {g : Unitriangular n R} (hg : ∀ i j, g i j ∈ s) :
    ∃ g₀ : Unitriangular n s, map (SubringClass.subtype s) g₀ = g :=
  exists_map _ fun i j => ⟨⟨_, hg i j⟩, rfl⟩

end Map

section Scale

public def scale (a : R) : Unitriangular n R →* Unitriangular n R where
  toFun x := {
    toMatrix := Matrix.of fun i j => a ^ (j.val - i.val) * x i j
    diag_one i := by simp
    below_diag_zero h := by rw [Matrix.of_apply, x.below_diag_zero h, mul_zero] }
  map_one' := ext_lt fun i j h => by
    change _ * (1 : Unitriangular n R) i j = _
    rw [one_apply_ne h.ne, mul_zero]
  map_mul' x y := ext_lt fun i j hij => by
    rw [mul_apply]
    simp only [Matrix.of_apply, mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rcases lt_or_ge k i with h|h
    · simp only [x.below_diag_zero h, zero_mul, mul_zero]
    rcases lt_or_ge j k with h'|h'
    · simp only [y.below_diag_zero h', mul_zero]
    rw [show j.val - i.val = (k.val - i.val) + (j.val - k.val) by omega, pow_add,
      mul_mul_mul_comm]

theorem scale_apply (a : R) (x : Unitriangular n R) (i j) :
    scale a x i j = a ^ (j.val - i.val) * x i j := rfl

theorem scale_mul (a b : R) (x : Unitriangular n R) : scale (a * b) x = scale a (scale b x) :=
  ext fun i j => by rw [scale_apply, scale_apply, scale_apply, mul_pow, mul_assoc]

@[simp] theorem scale_one (x : Unitriangular n R) : scale 1 x = x :=
  ext fun i j => by rw [scale_apply, one_pow, one_mul]

@[simp] theorem scale_zero (x : Unitriangular n R) : scale 0 x = 1 :=
  ext_lt fun i j h => by
    rw [scale_apply, zero_pow (by omega : j.val - i.val ≠ 0), zero_mul, one_apply_ne h.ne]

theorem leadingBlock_scale (h : m ≤ n) (a : R) (x : Unitriangular n R) :
    leadingBlock h (scale a x) = scale a (leadingBlock h x) := rfl

theorem map_scale (f : R →+* S) (a : R) (x : Unitriangular n R) :
    map f (scale a x) = scale (f a) (map f x) :=
  ext fun i j => by simp only [map_apply, scale_apply, map_mul, map_pow]

end Scale

section Block

public def blockDiagonal (x : Unitriangular m R) (y : Unitriangular n R) : Unitriangular (m + n) R where
  toMatrix := Matrix.of fun i j =>
    Fin.addCases
      (fun i => Fin.addCases (x i) (fun _ => 0) j)
      (fun i => Fin.addCases (fun _ => 0) (y i) j) i
  diag_one i := by induction i using Fin.addCases <;> simp
  below_diag_zero {i j} hij := by
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [Matrix.of_apply, Fin.addCases_left, Fin.addCases_right]
    · exact x.below_diag_zero hij
    · exact y.below_diag_zero (by simpa using hij)

variable (x : Unitriangular m R) (y : Unitriangular n R)

@[simp] theorem blockDiagonal_left_left (i j : Fin m) :
    blockDiagonal x y (i.castAdd n) (j.castAdd n) = x i j := by simp [blockDiagonal]

@[simp] theorem blockDiagonal_left_right (i : Fin m) (j : Fin n) :
    blockDiagonal x y (i.castAdd n) (j.natAdd m) = 0 := by simp [blockDiagonal]

@[simp] theorem blockDiagonal_right_left (i : Fin n) (j : Fin m) :
    blockDiagonal x y (i.natAdd m) (j.castAdd n) = 0 := by simp [blockDiagonal]

@[simp] theorem blockDiagonal_right_right (i j : Fin n) :
    blockDiagonal x y (i.natAdd m) (j.natAdd m) = y i j := by simp [blockDiagonal]

theorem blockDiagonal_mul (x' : Unitriangular m R) (y' : Unitriangular n R) :
    blockDiagonal (x * x') (y * y') = blockDiagonal x y * blockDiagonal x' y' := by
  refine ext fun i j => ?_
  rw [mul_apply, Fin.sum_univ_add]
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [mul_apply]

@[simp] theorem blockDiagonal_one : blockDiagonal (1 : Unitriangular m R) (1 : Unitriangular n R) = 1 := by
  apply mul_left_cancel (a := blockDiagonal (1 : Unitriangular m R) (1 : Unitriangular n R))
  rw [← blockDiagonal_mul, mul_one, mul_one, mul_one]

theorem map_blockDiagonal (f : R →+* S) : map f (blockDiagonal x y) = blockDiagonal (map f x) (map f y) := by
  refine ext fun i j => ?_
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp

theorem blockDiagonal_inj {x x' : Unitriangular m R} {y y' : Unitriangular n R} :
    blockDiagonal x y = blockDiagonal x' y' ↔ x = x' ∧ y = y' := by
  refine ⟨fun h => ⟨ext fun i j => ?_, ext fun i j => ?_⟩, by rintro ⟨rfl, rfl⟩; rfl⟩
  · rw [← blockDiagonal_left_left x y i j, h, blockDiagonal_left_left]
  · rw [← blockDiagonal_right_right x y i j, h, blockDiagonal_right_right]

theorem leadingBlock_blockDiagonal : leadingBlock (Nat.le_add_right m n) (blockDiagonal x y) = x :=
  ext fun i j => blockDiagonal_left_left x y i j

theorem leadingBlock_blockDiagonal_add (h : k ≤ n) :
    leadingBlock (Nat.add_le_add_left h m) (blockDiagonal x y) = blockDiagonal x (leadingBlock h y) := by
  have hl (i : Fin m) :
      (i.castAdd k).castLE (Nat.add_le_add_left h m) = i.castAdd n := rfl
  have hr (i : Fin k) :
      (i.natAdd m).castLE (Nat.add_le_add_left h m) = (i.castLE h).natAdd m := rfl
  refine ext fun i j => ?_
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [leadingBlock_apply, hl, hr, blockDiagonal_left_left, blockDiagonal_left_right,
      blockDiagonal_right_left, blockDiagonal_right_right]

end Block

end Unitriangular

end OAI.LinearAlgebra
end


-- === MODULE OAI.LinearAlgebra.Unitriangular.Norm ===
section

section

noncomputable section

namespace OAI.LinearAlgebra.Unitriangular

open OAI.Analysis.Nonarchimedean

variable {m n : ℕ} {R S : Type*} [NormedCommRing R] [NormedCommRing S]

variable {x y : Unitriangular n R} {r : ℝ}

public instance : Norm (Unitriangular n R) where
  norm x := sInf {r : ℝ | 1 ≤ r ∧
    ∀ (i j : Fin n), i < j → ‖x i j‖ ≤ r ^ (j.val - i.val)}

theorem norm_le_iff_upper :
    ‖x‖ ≤ r ↔ 1 ≤ r ∧ ∀ (i j : Fin n), i < j → ‖x i j‖ ≤ r ^ (j.val - i.val) := by
  let s := {r : ℝ | 1 ≤ r ∧ ∀ (i j : Fin n), i < j → ‖x i j‖ ≤ r ^ (j.val - i.val)}
  change sInf s ≤ r ↔ r ∈ s
  have hb : BddBelow s := ⟨1, fun _ h => h.1⟩
  refine ⟨fun h => ?_, csInf_le hb⟩
  have hmem : sInf s ∈ s := by
    refine IsClosed.csInf_mem ?_ ?_ hb
    · simp only [s, Set.ofPred_and, Set.ofPred_forall]
      exact (isClosed_le continuous_const continuous_id).inter <|
        isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
          isClosed_le continuous_const (continuous_id.pow _)
    · obtain ⟨t, ht⟩ := (Set.finite_range fun p : Fin n × Fin n => ‖x p.1 p.2‖).bddAbove
      refine ⟨max 1 t, le_max_left .., fun i j hij => ?_⟩
      have : ‖x i j‖ ≤ max 1 t := (ht ⟨(i, j), rfl⟩).trans (le_max_right ..)
      rw [← pow_one (max 1 t)] at this
      exact this.trans (pow_le_pow_right₀ (le_max_left ..) (by omega))
  exact ⟨hmem.1.trans h, fun i j hij => (hmem.2 i j hij).trans
    (pow_le_pow_left₀ (zero_le_one.trans hmem.1) h _)⟩

theorem one_le_norm (x : Unitriangular n R) : 1 ≤ ‖x‖ :=
  (norm_le_iff_upper.mp le_rfl).1

theorem norm_one : ‖(1 : Unitriangular n R)‖ = 1 := by
  refine le_antisymm (norm_le_iff_upper.mpr ⟨le_rfl, fun i j hij => ?_⟩) (one_le_norm _)
  simp [one_apply_ne hij.ne]

public instance : NormOneClass (Unitriangular n R) := ⟨norm_one⟩

theorem norm_map_le (f : ContractiveHom R S) (x : Unitriangular n R) : ‖map f.toRingHom x‖ ≤ ‖x‖ := by
  obtain ⟨h, hh⟩ := norm_le_iff_upper.mp (le_refl ‖x‖)
  exact norm_le_iff_upper.mpr ⟨h, fun i j hij => (f.norm_le _).trans (hh i j hij)⟩

theorem norm_map (f : ContractiveHom R S) (hf : Isometry f) (x : Unitriangular n R) :
    ‖map f.toRingHom x‖ = ‖x‖ := by
  obtain ⟨h, hh⟩ := norm_le_iff_upper.mp (le_refl ‖map f.toRingHom x‖)
  refine le_antisymm (norm_map_le ..) (norm_le_iff_upper.mpr ⟨h, fun i j hij => ?_⟩)
  rw [← hf.norm_map_of_map_zero (map_zero f)]
  exact hh i j hij

theorem norm_leadingBlock_le (h : m ≤ n) (x : Unitriangular n R) : ‖leadingBlock h x‖ ≤ ‖x‖ := by
  obtain ⟨h', hh⟩ := norm_le_iff_upper.mp (le_refl ‖x‖)
  exact norm_le_iff_upper.mpr ⟨h', fun i j hij => hh (i.castLE h) (j.castLE h) hij⟩

section
variable [NormOneLeOne R]

theorem norm_le_iff :
    ‖x‖ ≤ r ↔ 1 ≤ r ∧ ∀ i j, ‖x i j‖ ≤ r ^ (j.val - i.val) := by
  rw [norm_le_iff_upper]
  refine ⟨fun h => ⟨h.1, fun i j => ?_⟩, fun h => ⟨h.1, fun i j _ => h.2 i j⟩⟩
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact h.2 _ _ hij
  · simpa only [diag_one, Nat.sub_self, pow_zero] using (norm_one_le (R := R))
  · rw [x.below_diag_zero hij, norm_zero]
    exact pow_nonneg (zero_le_one.trans h.1) _

theorem entry_le (h : ‖x‖ ≤ r) (i j : Fin n) : ‖x i j‖ ≤ r ^ (j.val - i.val) :=
  (norm_le_iff.mp h).2 i j

theorem entry_le_pow (h : ‖x‖ ≤ r) (i j : Fin n) : ‖x i j‖ ≤ r ^ n :=
  (entry_le h i j).trans (pow_le_pow_right₀ ((one_le_norm _).trans h) (by omega))

theorem norm_le_one_iff : ‖x‖ ≤ 1 ↔ ∀ i j, ‖x i j‖ ≤ 1 := by
  simp only [norm_le_iff, le_refl, true_and, one_pow]

open IsUltrametricDist

private theorem mul_entry_term (hr : 0 ≤ r) (i j k : Fin n)
    (hx : ‖x‖ ≤ r) (hy : i ≤ k → ‖y k j‖ ≤ r ^ (j.val - k.val)) :
    ‖x i k * y k j‖ ≤ r ^ (j.val - i.val) := by
  rcases lt_or_ge k i with hik | hik
  · rw [x.below_diag_zero hik, zero_mul, norm_zero]
    exact pow_nonneg hr _
  rcases lt_or_ge j k with hkj | hkj
  · rw [y.below_diag_zero hkj, mul_zero, norm_zero]
    exact pow_nonneg hr _
  rw [show j.val - i.val = (k.val - i.val) + (j.val - k.val) by omega, pow_add]
  exact (norm_mul_le ..).trans
    (mul_le_mul (entry_le hx i k) (hy hik) (norm_nonneg _) (pow_nonneg hr _))

variable [IsUltrametricDist R]

theorem mul_le (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x * y‖ ≤ r := by
  have hr := (one_le_norm x).trans hx
  have hr' := zero_le_one.trans hr
  refine norm_le_iff.mpr ⟨hr, fun i j => ?_⟩
  rw [mul_apply]
  exact norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hr' _) fun k _ =>
    mul_entry_term hr' _ _ _ hx (fun _ => entry_le hy k j)

theorem norm_mul_le_max (x y : Unitriangular n R) : ‖x * y‖ ≤ max ‖x‖ ‖y‖ :=
  mul_le (le_max_left ..) (le_max_right ..)

private theorem le_of_mul_le (hx : ‖x‖ ≤ r) (h : ‖x * y‖ ≤ r) : ‖y‖ ≤ r := by
  have hr := (one_le_norm x).trans hx
  have hr' := zero_le_one.trans hr
  refine norm_le_iff.mpr ⟨hr, fun i j => ?_⟩
  induction i using (measure fun i : Fin n => n - i.val).wf.induction with
  | h i ih =>
    let s := Finset.univ.erase i
    have e : y i j = (x * y) i j - ∑ k ∈ s, x i k * y k j := by
      rw [mul_apply, eq_sub_iff_add_eq, add_comm, ← Finset.sum_erase_add _ _ (Finset.mem_univ i),
        diag_one, one_mul]
    rw [e, sub_eq_add_neg]
    refine (norm_add_le_max ..).trans <| max_le (entry_le h _ _) ?_
    rw [norm_neg]
    exact norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hr' _) fun k hk =>
      mul_entry_term hr' _ _ _ hx fun hik => ih k (by
        have := (Finset.mem_erase.mp hk).1
        change n - k.val < n - i.val
        omega)

private theorem norm_inv_le (x : Unitriangular n R) : ‖x⁻¹‖ ≤ ‖x‖ := by
  apply le_of_mul_le (le_refl ‖x‖)
  rw [mul_inv_cancel, norm_one]
  exact one_le_norm _

@[simp] theorem norm_inv (x : Unitriangular n R) : ‖x⁻¹‖ = ‖x‖ :=
  (norm_inv_le _).antisymm (by simpa only [inv_inv] using norm_inv_le x⁻¹)

theorem norm_div_symm (x y : Unitriangular n R) : ‖x / y‖ = ‖y / x‖ := by
  rw [← norm_inv, inv_div]

theorem div_le (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x / y‖ ≤ r := by
  rw [div_eq_mul_inv]
  exact mul_le hx (by rw [norm_inv]; exact hy)

theorem norm_div_le_trans {z : Unitriangular n R} (hxy : ‖x / y‖ ≤ r) (hyz : ‖y / z‖ ≤ r) :
    ‖x / z‖ ≤ r := by
  simpa only [div_mul_div_cancel] using mul_le hxy hyz

theorem norm_div_trans (x y z : Unitriangular n R) : ‖x / z‖ ≤ max ‖x / y‖ ‖y / z‖ :=
  norm_div_le_trans (le_max_left ..) (le_max_right ..)

theorem norm_div_eq_of_le_one (h : ‖x / y‖ ≤ 1) (z : Unitriangular n R) : ‖x / z‖ = ‖y / z‖ := by
  exact le_antisymm
    (norm_div_le_trans (h.trans (one_le_norm _)) le_rfl)
    (norm_div_le_trans ((norm_div_symm y x).trans_le (h.trans (one_le_norm _))) le_rfl)

end

public def ApproximableOver (f : ContractiveHom R S) (y : Unitriangular n S) : Prop :=
  ∀ ε : ℝ, 1 < ε → ∃ x : Unitriangular n R, ‖y / map f.toRingHom x‖ ≤ ε

section ApproximableOver

variable {R' S' : Type*} [NormedCommRing R'] [NormedCommRing S']
  {f : ContractiveHom R S} {y : Unitriangular n S}

theorem map_normNonincreasing_comp (g : ContractiveHom S S') (f : ContractiveHom R S) (x : Unitriangular n R) :
    map (g.comp f).toRingHom x = map g.toRingHom (map f.toRingHom x) :=
  rfl

theorem map_square {f' : ContractiveHom R' S'}
    {a : ContractiveHom R R'} {b : ContractiveHom S S'} (h : b.comp f = f'.comp a) (x : Unitriangular n R) :
    map b.toRingHom (map f.toRingHom x) = map f'.toRingHom (map a.toRingHom x) := by
  rw [← map_normNonincreasing_comp, ← map_normNonincreasing_comp, h]

theorem ApproximableOver.square (hy : ApproximableOver f y) (f' : ContractiveHom R' S')
    (a : ContractiveHom R R') (b : ContractiveHom S S') (h : b.comp f = f'.comp a) :
    ApproximableOver f' (map b.toRingHom y) := by
  intro ε he
  obtain ⟨x, hx⟩ := hy ε he
  refine ⟨map a.toRingHom x, ?_⟩
  rw [← map_square h, ← map_div]
  exact (norm_map_le ..).trans hx

theorem ApproximableOver.of_div_le_one [NormOneLeOne S] [IsUltrametricDist S]
    (hy : ApproximableOver f y) {z : Unitriangular n S} (h : ‖z / y‖ ≤ 1) :
    ApproximableOver f z := by
  intro ε he
  obtain ⟨x, hx⟩ := hy ε he
  exact ⟨x, norm_div_le_trans (h.trans he.le) hx⟩

theorem approximableOver_map (f : ContractiveHom R S) (x : Unitriangular n R) :
    ApproximableOver f (map f.toRingHom x) :=
  fun _ h => ⟨x, by rw [div_self', norm_one]; exact h.le⟩

theorem ApproximableOver.mul_map (hy : ApproximableOver f y) (x : Unitriangular n R) :
    ApproximableOver f (y * map f.toRingHom x) := by
  intro ε he
  obtain ⟨z, hz⟩ := hy ε he
  exact ⟨z * x, by simpa only [map_mul, mul_div_mul_right_eq_div] using hz⟩

theorem ApproximableOver.norm_div_le_one_of_agree [NormOneLeOne S'] [IsUltrametricDist S']
    (hy : ApproximableOver f y) (a b : ContractiveHom S S') (h : a.comp f = b.comp f) :
    ‖map a.toRingHom y / map b.toRingHom y‖ ≤ 1 := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro ε he
  obtain ⟨x, hx⟩ := hy ε he
  have aux (c : ContractiveHom S S') :
      ‖map c.toRingHom y / map (c.comp f).toRingHom x‖ ≤ ε := by
    rw [map_normNonincreasing_comp, ← map_div]
    exact (norm_map_le ..).trans hx
  apply norm_div_le_trans (aux a)
  rw [norm_div_symm, h]
  exact aux b

end ApproximableOver

end OAI.LinearAlgebra.Unitriangular
end


-- === MODULE OAI.RingTheory.AbsoluteDerivation.Basic ===
section

section

namespace OAI.RingTheory

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

public structure AbsoluteDerivation (f : R →+* S) where
  toFun : R → S
  map_add' (x y : R) : toFun (x + y) = toFun x + toFun y
  leibniz' (x y : R) : toFun (x * y) = f x * toFun y + toFun x * f y

namespace AbsoluteDerivation

variable {f : R →+* S}

public instance : FunLike (AbsoluteDerivation f) R S where
  coe := AbsoluteDerivation.toFun
  coe_injective := by rintro ⟨⟩ ⟨⟩ rfl; rfl

public instance : AddMonoidHomClass (AbsoluteDerivation f) R S where
  map_add := AbsoluteDerivation.map_add'
  map_zero D := by
    apply add_left_cancel (a := D 0)
    rw [add_zero]
    simpa only [add_zero] using! (D.map_add' 0 0).symm

@[simp]
theorem mk_apply (d ha hm x) : (AbsoluteDerivation.mk (f := f) d ha hm) x = d x := rfl

theorem ext {D E : AbsoluteDerivation f} (h : ∀ x, D x = E x) : D = E :=
  DFunLike.ext _ _ h

theorem leibniz (D : AbsoluteDerivation f) (x y : R) : D (x * y) = f x * D y + D x * f y :=
  D.leibniz' x y

@[simp]
theorem map_one_eq_zero (D : AbsoluteDerivation f) : D 1 = 0 := by
  apply add_left_cancel (a := D 1)
  simpa only [add_zero, mul_one, map_one, one_mul] using (D.leibniz 1 1).symm

theorem leibniz_pow (D : AbsoluteDerivation f) (x : R) (n : ℕ) :
    D (x ^ n) = n * f x ^ (n - 1) * D x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', leibniz, ih, map_pow, Nat.cast_succ, Nat.succ_sub_one, add_mul, one_mul, add_mul]
    congr 1
    · rw [← mul_assoc, mul_left_comm (f x), ← pow_succ']
      cases n with
      | zero => simp
      | succ n => rfl
    · exact mul_comm _ _

section

public instance : Zero (AbsoluteDerivation f) where
  zero := ⟨fun _ => 0, fun _ _ => (zero_add _).symm, fun _ _ => by
    rw [zero_mul, mul_zero, zero_add]⟩

public instance : Add (AbsoluteDerivation f) where
  add D E := ⟨fun x => D x + E x,
    fun _ _ => by rw [map_add, map_add, add_add_add_comm],
    fun _ _ => by rw [leibniz, leibniz, mul_add, add_mul, add_add_add_comm]⟩

public instance : Neg (AbsoluteDerivation f) where
  neg D := ⟨fun x => -D x,
    fun _ _ => by rw [map_add, neg_add],
    fun _ _ => by rw [leibniz, neg_add, neg_mul, mul_neg]⟩

public instance : Sub (AbsoluteDerivation f) where
  sub D E := ⟨fun x => D x - E x,
    fun _ _ => by rw [map_add, map_add, add_sub_add_comm],
    fun _ _ => by rw [leibniz, leibniz, mul_sub, sub_mul, add_sub_add_comm]⟩

public def scale {A : Type*} [Semiring A] [Module A S] [IsScalarTower A S S] (a : A)
    (D : AbsoluteDerivation f) : AbsoluteDerivation f :=
  ⟨fun x => a • D x, fun _ _ => by rw [map_add, smul_add],
   fun x y => by
     rw [leibniz, smul_add, mul_comm (f x) (D y), ← smul_mul_assoc,
       ← smul_mul_assoc, mul_comm _ (f x)]⟩

public instance : AddCommGroup (AbsoluteDerivation f) :=
  letI : SMul ℕ (AbsoluteDerivation f) := ⟨scale⟩
  letI : SMul ℤ (AbsoluteDerivation f) := ⟨scale⟩
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

public instance : Module S (AbsoluteDerivation f) :=
  letI : SMul S (AbsoluteDerivation f) := ⟨scale⟩
  let F : AbsoluteDerivation f →+ (R → S) :=
    { toFun := DFunLike.coe, map_zero' := rfl, map_add' := fun _ _ => rfl }
  Function.Injective.module S F (by exact DFunLike.coe_injective) (fun _ _ => rfl)

@[simp] theorem zero_apply (x : R) : (0 : AbsoluteDerivation f) x = 0 := rfl

@[simp] theorem add_apply (D E : AbsoluteDerivation f) (x : R) : (D + E) x = D x + E x := rfl

@[simp] theorem neg_apply (D : AbsoluteDerivation f) (x : R) : (-D) x = -D x := rfl

@[simp] theorem sub_apply (D E : AbsoluteDerivation f) (x : R) : (D - E) x = D x - E x := rfl

@[simp] theorem smul_apply (a : S) (D : AbsoluteDerivation f) (x : R) : (a • D) x = a • D x := rfl

end

variable (f)

public def eval (x : R) : AbsoluteDerivation f →ₗ[S] S where
  toFun D := D x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

public def evals {ι : Type*} (x : ι → R) : AbsoluteDerivation f →ₗ[S] (ι → S) where
  toFun D i := D (x i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

public def precomp (g : T →+* R) : AbsoluteDerivation f →ₗ[S] AbsoluteDerivation (f.comp g) where
  toFun D := ⟨fun x => D (g x), fun x y => by rw [map_add, map_add],
    fun x y => by rw [map_mul, leibniz]; rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

public def postcomp (g : T →+* R) : AbsoluteDerivation g →ₛₗ[f] AbsoluteDerivation (f.comp g) where
  toFun D := ⟨fun x => f (D x), fun x y => by rw [map_add, map_add],
    fun x y => by rw [leibniz, map_add, map_mul, map_mul]; rfl⟩
  map_add' D E := ext fun x => map_add f (D x) (E x)
  map_smul' a D := ext fun x => map_mul f a (D x)

variable {f}

protected def congr {g : R →+* S} (h : f = g) : AbsoluteDerivation f ≃ₗ[S] AbsoluteDerivation g where
  toFun D := ⟨D, map_add D, fun x y => by subst g; exact D.leibniz x y⟩
  invFun D := ⟨D, map_add D, fun x y => by subst g; exact D.leibniz x y⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem eval_apply (x : R) (D : AbsoluteDerivation f) : eval f x D = D x := rfl

@[simp] theorem evals_apply {ι : Type*} (x : ι → R) (D : AbsoluteDerivation f) (i : ι) :
    evals f x D i = D (x i) := rfl

@[simp] theorem precomp_apply (g : T →+* R) (D : AbsoluteDerivation f) (x : T) :
    precomp f g D x = D (g x) := rfl

@[simp] theorem postcomp_apply (g : T →+* R) (D : AbsoluteDerivation g) (x : T) :
    postcomp f g D x = f (D x) := rfl

@[simp] theorem congr_apply {g : R →+* S} (h : f = g) (D : AbsoluteDerivation f) (x : R) :
    AbsoluteDerivation.congr h D x = D x := rfl

@[simp] theorem congr_symm_apply {g : R →+* S} (h : f = g) (D : AbsoluteDerivation g) (x : R) :
    (AbsoluteDerivation.congr h).symm D x = D x := rfl

@[simp] theorem nsmul_apply (n : ℕ) (D : AbsoluteDerivation f) (x : R) : (n • D) x = n • D x := rfl

@[simp] theorem zsmul_apply (n : ℤ) (D : AbsoluteDerivation f) (x : R) : (n • D) x = n • D x := rfl

@[simp]
theorem sum_apply {ι : Type*} (s : Finset ι) (d : ι → AbsoluteDerivation f) (x : R) :
    (∑ i ∈ s, d i) x = ∑ i ∈ s, d i x :=
  map_sum (eval f x) d s

variable (D : AbsoluteDerivation f)

theorem apply_pow_eq_zero_of_cast_eq_zero (p : ℕ) (hp : (p : S) = 0) (x : R) : D (x ^ p) = 0 := by
  rw [leibniz_pow, hp, zero_mul, zero_mul]

theorem apply_pow_charP_eq_zero (p : ℕ) [CharP R p] (x : R) : D (x ^ p) = 0 :=
  D.apply_pow_eq_zero_of_cast_eq_zero p (by rw [← map_natCast f, CharP.cast_eq_zero R p, map_zero]) x

@[simp] theorem map_natCast_eq_zero (n : ℕ) : D n = 0 := by
  rw [← nsmul_one, map_nsmul, map_one_eq_zero, smul_zero]

@[simp] theorem map_intCast_eq_zero (n : ℤ) : D n = 0 := by
  rw [← zsmul_one, map_zsmul, map_one_eq_zero, smul_zero]

@[simp] theorem map_ofNat_eq_zero (n : ℕ) [n.AtLeastTwo] : D ofNat(n) = 0 :=
  D.map_natCast_eq_zero n

public def constants : Subring R where
  carrier := {x | D x = 0}
  add_mem' hx hy := by
    change D (_ + _) = 0
    rw [map_add, show D _ = 0 from hx, show D _ = 0 from hy, add_zero]
  mul_mem' hx hy := by
    change D (_ * _) = 0
    rw [leibniz, show D _ = 0 from hx, show D _ = 0 from hy, zero_mul, mul_zero, add_zero]
  neg_mem' hx := by
    change D (-_) = 0
    rw [map_neg, show D _ = 0 from hx, neg_zero]
  zero_mem' := map_zero D
  one_mem' := D.map_one_eq_zero

@[simp] theorem mem_constants (x : R) : x ∈ D.constants ↔ D x = 0 := Iff.rfl

open TrivSqZeroExt

public def dual : R →+* DualNumber S where
  toFun x := (f x, D x)
  map_one' := TrivSqZeroExt.ext (map_one f) D.map_one_eq_zero
  map_mul' x y := TrivSqZeroExt.ext (map_mul f x y) (D.leibniz x y)
  map_zero' := TrivSqZeroExt.ext (map_zero f) (map_zero D)
  map_add' x y := TrivSqZeroExt.ext (map_add f x y) (map_add D x y)

@[simp] theorem dual_fst (x : R) : (D.dual x).fst = f x := rfl

@[simp] theorem dual_snd (x : R) : (D.dual x).snd = D x := rfl

theorem dual_injective : Function.Injective (dual (f := f)) := by
  intro D E h
  exact AbsoluteDerivation.ext fun x => by rw [← dual_snd D, h, dual_snd]

theorem dual_precomp (g : T →+* R) : (precomp f g D).dual = D.dual.comp g := rfl

public def ofDual (d : R →+* DualNumber S) (h : ∀ x, (d x).fst = f x) : AbsoluteDerivation f :=
  ⟨fun x => (d x).snd, fun x y => by rw [map_add]; rfl,
    fun x y => by rw [map_mul, DualNumber.snd_mul, h, h]⟩

@[simp] theorem ofDual_apply (d : R →+* DualNumber S) (h : ∀ x, (d x).fst = f x) (x : R) :
    ofDual d h x = (d x).snd := rfl

@[simp] theorem ofDual_dual (d : R →+* DualNumber S) (h : ∀ x, (d x).fst = f x) :
    (ofDual d h).dual = d :=
  RingHom.ext fun x => TrivSqZeroExt.ext (h x).symm rfl

end AbsoluteDerivation

end OAI.RingTheory
end


-- === MODULE OAI.RingTheory.Frobenius.Lift ===
section

section

namespace OAI.RingTheory.Frobenius

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

theorem prod_pow_eq_mul_pMonomial {ι M : Type*} [Fintype ι] [CommMonoid M]
    (p : ℕ) [NeZero p] (x : ι → M) (d : ι → ℕ) :
    ∏ i, x i ^ d i =
      (∏ i, x i ^ (d i / p)) ^ p * pMonomial x (fun i ↦ Fin.ofNat p (d i)) := by
  rw [pMonomial_eq, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  simp only [← pow_mul', Fin.val_ofNat, ← pow_add, Nat.div_add_mod]

variable {p : ℕ} {ι : Type*} [Finite ι] {x : ι → R}

theorem IsPSpanning.ringHom_ext (hx : IsPSpanning p x) {f g : R →+* S}
    (hp : ∀ r, f (r ^ p) = g (r ^ p)) (he : ∀ i, f (x i) = g (x i)) :
    f = g := by
  classical
  cases nonempty_fintype ι
  ext r
  obtain ⟨c, rfl⟩ := hx r
  simp only [pSum_eq, map_sum, map_mul, hp, map_pMonomial, he]

namespace IsPBasis

section
variable [NeZero p] [IsFrobeniusExponent R p]

theorem exists_ringHom (hx : IsPBasis p x)
    (f : R →+* S) (y : ι → S) (hy : ∀ i, y i ^ p = f (x i)) :
    ∃ g : R →+* S, (∀ r, g (r ^ p) = f r) ∧ (∀ i, g (x i) = y i) := by
  classical
  cases nonempty_fintype ι
  
  let g : R →+ S := AddMonoidHom.mk'
    (fun r ↦ ∑ e, f (hx.coeff r e) * pMonomial y e) (by
      intro a b
      simp only [hx.coeff_add, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib])
  have gMon (a : R) (e : ι → Fin p) : g (a ^ p * pMonomial x e) = f a * pMonomial y e := by
    change ∑ e', f (hx.coeff _ e') * pMonomial y e' = _
    simp only [← pSum_single, hx.coeff_pSum]
    simp [Pi.single_apply, apply_ite f]
  
  have gAny (a : R) (d : ι → ℕ) : g (a ^ p * ∏ i, x i ^ d i) = f a * ∏ i, y i ^ d i := by
    rw [prod_pow_eq_mul_pMonomial p x d, prod_pow_eq_mul_pMonomial p y d]
    rw [← mul_assoc, ← mul_pow, gMon, map_mul, mul_assoc]
    simp only [map_prod, map_pow, ← Finset.prod_pow, pow_right_comm _ _ p, hy]
  
  have gMul (a b : R) : g (a * b) = g a * g b := by
    obtain ⟨c, rfl⟩ := hx.spanning a
    obtain ⟨d, rfl⟩ := hx.spanning b
    simp only [pSum_eq, Finset.sum_mul, Finset.mul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [gMon, gMon, mul_mul_mul_comm, mul_mul_mul_comm (f _)]
    simp only [← mul_pow, pMonomial_eq, ← Finset.prod_mul_distrib, ← pow_add]
    rw [gAny, map_mul]
  have gp (r : R) : g (r ^ p) = f r := by simpa using gAny r (fun _ ↦ 0)
  have gx (i : ι) : g (x i) = y i := by
    simpa [apply_ite ((· ^ ·) _)] using gAny 1 (fun j ↦ if j = i then 1 else 0)
  exact ⟨{ g with map_one' := by simpa using gp 1, map_mul' := gMul }, gp, gx⟩

public noncomputable def lift (hx : IsPBasis p x) (f : R →+* S) (y : ι → S)
    (hy : ∀ i, y i ^ p = f (x i)) : R →+* S :=
  (hx.exists_ringHom f y hy).choose

theorem lift_pow (hx : IsPBasis p x) (f : R →+* S) (y : ι → S)
    (hy : ∀ i, y i ^ p = f (x i)) (r : R) : hx.lift f y hy (r ^ p) = f r :=
  (hx.exists_ringHom f y hy).choose_spec.1 r

theorem lift_x (hx : IsPBasis p x) (f : R →+* S) (y : ι → S)
    (hy : ∀ i, y i ^ p = f (x i)) (i : ι) : hx.lift f y hy (x i) = y i :=
  (hx.exists_ringHom f y hy).choose_spec.2 i

theorem lift_pSum (hx : IsPBasis p x) (f : R →+* S) (y : ι → S)
    (hy : ∀ i, y i ^ p = f (x i)) [Fintype (ι → Fin p)] (c : (ι → Fin p) → R) :
    hx.lift f y hy (pSum p x c) = ∑ e, f (c e) * pMonomial y e := by
  simp only [pSum_eq, map_sum, map_mul, lift_pow, map_pMonomial, lift_x]

end

theorem existsUnique_lift_of_isFrobeniusExponent
    [NeZero p] [IsFrobeniusExponent R p] [IsFrobeniusExponent S p]
    (hx : IsPBasis p x) (σ : S →+* T) (hsurj : Function.Surjective σ)
    (hker : ∀ a, σ a = 0 → a ^ p = 0)
    (f : R →+* T) (y : ι → S) (hy : ∀ i, σ (y i) = f (x i)) :
    ∃! g : R →+* S, σ.comp g = f ∧ ∀ i, g (x i) = y i := by
  
  obtain ⟨F, hF⟩ : ∃ F : T →+* S, ∀ s, F (σ s) = s ^ p :=
    ⟨σ.liftOfSurjective hsurj ⟨frobeniusPower S p, fun a ha ↦ hker a ha⟩,
     fun s ↦ σ.liftOfSurjective_comp_apply hsurj _ _⟩
  have hy' (i : ι) : y i ^ p = (F.comp f) (x i) := by rw [← hF, hy]; rfl
  obtain ⟨g, gp, gx⟩ := hx.exists_ringHom _ y hy'
  refine ⟨g, ⟨hx.spanning.ringHom_ext ?_ ?_, gx⟩, ?_⟩
  · intro r
    rw [RingHom.comp_apply, gp, RingHom.comp_apply, map_pow]
    obtain ⟨s, hs⟩ := hsurj (f r)
    rw [← hs, hF, map_pow]
  · intro i
    rw [RingHom.comp_apply, gx, hy]
  · rintro h ⟨hh, he⟩
    refine hx.spanning.ringHom_ext ?_ (fun i ↦ (he i).trans (gx i).symm)
    intro r
    rw [gp, RingHom.comp_apply, ← hh, RingHom.comp_apply, hF, map_pow]

theorem existsUnique_lift [Fact p.Prime] [CharP R p]
    (hx : IsPBasis p x) (σ : S →+* T) (hsurj : Function.Surjective σ)
    (hker : ∀ a, σ a = 0 → a ^ p = 0) (hchar : (p : S) = 0)
    (f : R →+* T) (y : ι → S) (hy : ∀ i, σ (y i) = f (x i)) :
    ∃! g : R →+* S, σ.comp g = f ∧ ∀ i, g (x i) = y i := by
  have : IsFrobeniusExponent S p := by
    cases subsingleton_or_nontrivial S
    · exact ⟨fun _ _ ↦ Subsingleton.elim ..⟩
    have : CharP S p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hchar
    infer_instance
  exact hx.existsUnique_lift_of_isFrobeniusExponent σ hsurj hker f y hy

end IsPBasis

end OAI.RingTheory.Frobenius
end


-- === MODULE OAI.RingTheory.AbsoluteDerivation.Relative ===
section

section

noncomputable section

namespace OAI.RingTheory.AbsoluteDerivation

section

variable {A R S : Type*} [CommSemiring A] [CommRing R] [CommRing S] [Algebra R S]
  [Algebra A R]

public def ofDerivation [Module A S] (d : Derivation A R S) : AbsoluteDerivation (algebraMap R S) where
  toFun := d
  map_add' := map_add d
  leibniz' x y := by rw [d.leibniz, Algebra.smul_def, Algebra.smul_def, mul_comm (d x)]

@[simp] theorem ofDerivation_apply [Module A S] (d : Derivation A R S) (x : R) :
    (ofDerivation d) x = d x :=
  rfl

section

public def relative [Algebra A S] [IsScalarTower A R S] (D : AbsoluteDerivation (algebraMap R S))
    (h : ∀ x, D (algebraMap A R x) = 0) :
    Derivation A R S where
  toFun := D
  map_add' := map_add D
  map_smul' a x := by
    change D (a • x) = a • D x
    rw [Algebra.smul_def, Algebra.smul_def, D.leibniz, h, zero_mul, add_zero,
      ← IsScalarTower.algebraMap_apply]
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' x y := by
    change D (x * y) = x • D y + y • D x
    rw [Algebra.smul_def, Algebra.smul_def, D.leibniz, mul_comm (D x)]

@[simp] theorem relative_apply [Algebra A S] [IsScalarTower A R S]
    (D : AbsoluteDerivation (algebraMap R S)) (h : ∀ x, D (algebraMap A R x) = 0) (y : R) :
    D.relative h y = D y :=
  rfl

public abbrev asDerivation (D : AbsoluteDerivation (algebraMap R S)) : Derivation ℤ R S :=
  D.relative fun x => by rw [eq_intCast, D.map_intCast_eq_zero]

@[simp] theorem asDerivation_apply (D : AbsoluteDerivation (algebraMap R S)) (y : R) :
    D.asDerivation y = D y :=
  rfl

public def derivationEquiv : AbsoluteDerivation (algebraMap R S) ≃ₗ[S] Derivation ℤ R S where
  toFun := asDerivation
  invFun := ofDerivation
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end

end

section

open MvPolynomial

variable {σ R S : Type*} [CommRing R] [CommRing S]

section Lift

variable {f : MvPolynomial σ R →+* S}

theorem ext_mvPolynomial {D E : AbsoluteDerivation f} (hC : ∀ x, D (C x) = E (C x))
    (hX : ∀ i, D (X i) = E (X i)) : D = E := by
  refine AbsoluteDerivation.ext fun p => ?_
  induction p using MvPolynomial.induction_on with
  | C => apply hC
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp => rw [leibniz, leibniz, hp, hX]

variable (f) (D : AbsoluteDerivation (f.comp C)) (v : σ → S)

public def polynomialLift : AbsoluteDerivation f :=
  ofDual (eval₂Hom D.dual fun i => TrivSqZeroExt.inl (f (X i)) + TrivSqZeroExt.inr (v i)) (by
    intro p
    induction p using MvPolynomial.induction_on with
    | C => simp
    | add p q hp hq => rw [map_add, map_add, TrivSqZeroExt.fst_add, hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, TrivSqZeroExt.fst_mul, hp]; simp)

@[simp] theorem polynomialLift_C (x : R) : polynomialLift f D v (C x) = D x := by
  simp [polynomialLift]

@[simp] theorem polynomialLift_X (i : σ) : polynomialLift f D v (X i) = v i := by
  simp [polynomialLift]

end Lift

section Coeff

variable (D : AbsoluteDerivation (.id R))

public def polynomialCoeff (σ : Type*) : AbsoluteDerivation (.id (MvPolynomial σ R)) :=
  polynomialLift _ (postcomp C (.id R) D) 0

@[simp] theorem polynomialCoeff_C (x : R) : D.polynomialCoeff σ (C x) = C (D x) :=
  polynomialLift_C ..

@[simp] theorem polynomialCoeff_X (i : σ) : D.polynomialCoeff σ (X i) = 0 :=
  polynomialLift_X ..

@[simp] theorem coeff_polynomialCoeff (m : σ →₀ ℕ) (p : MvPolynomial σ R) :
    (D.polynomialCoeff σ p).coeff m = D (p.coeff m) := by
  classical
  induction p using MvPolynomial.induction_on generalizing m with
  | C => rw [polynomialCoeff_C, coeff_C, coeff_C]; split <;> simp
  | add p q hp hq =>
    rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [leibniz, polynomialCoeff_X, mul_zero, zero_add, RingHom.id_apply, coeff_mul_X', coeff_mul_X']
    split
    · exact hp _
    · rw [map_zero]

end Coeff

public def polynomialPartial (i : σ) : AbsoluteDerivation (.id (MvPolynomial σ R)) where
  toFun := pderiv i
  map_add' := map_add _
  leibniz' p q := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm q]
    rfl

theorem polynomialPartial_apply (i : σ) (p : MvPolynomial σ R) :
    polynomialPartial i p = pderiv i p :=
  rfl

@[simp] theorem polynomialPartial_C (i : σ) (x : R) : polynomialPartial i (C x) = 0 :=
  pderiv_C

@[simp] theorem polynomialPartial_X [DecidableEq σ] (i j : σ) :
    polynomialPartial i (X j : MvPolynomial σ R) = if i = j then 1 else 0 := by
  rw [polynomialPartial_apply, pderiv_X, Pi.single_apply]; simp only [eq_comm]

variable {ι : Type*} (D : ι → AbsoluteDerivation (.id R))

public def polynomialPartials (σ : Type*) : ι ⊕ σ → AbsoluteDerivation (.id (MvPolynomial σ R)) :=
  Sum.elim (fun i => (D i).polynomialCoeff σ) polynomialPartial

@[simp] theorem polynomialPartials_inl (i : ι) : polynomialPartials D σ (.inl i) = (D i).polynomialCoeff σ := rfl

@[simp] theorem polynomialPartials_inr (j : σ) : polynomialPartials D σ (.inr j) = polynomialPartial j := rfl

end

end OAI.RingTheory.AbsoluteDerivation
end


-- === MODULE OAI.RingTheory.Frobenius.Expansion ===
section

section

noncomputable section

namespace OAI.RingTheory.Frobenius

section

open Function

variable {ι R : Type*}

public structure PIndex (p : ℕ) (ι : Type*) where
  val : ι →₀ ℕ
  isLt : ∀ i, val i < p

namespace PIndex

variable {p : ℕ}

theorem ext {a b : PIndex p ι} (h : a.val = b.val) : a = b := by cases a; cases b; cases h; rfl

lemma val_injective : Injective (val : PIndex p ι → _) :=
  fun _ _ h => PIndex.ext h

public instance : CoeOut (PIndex p ι) (ι →₀ ℕ) := ⟨val⟩

public instance : CoeFun (PIndex p ι) (fun _ => ι → ℕ) := ⟨fun e => e.val⟩

variable [NeZero p]

public instance : Zero (PIndex p ι) := ⟨⟨0, fun _ => NeZero.pos p⟩⟩

@[simp] lemma val_zero : (0 : PIndex p ι).val = 0 := rfl

end PIndex

public def PBasis.powMonomial [CommMonoid R] (x : ι → R) (e : ι →₀ ℕ) : R :=
  e.prod fun i n => x i ^ n

variable [CommRing R]

open PBasis

public def PBasis.pExpansion (p : ℕ) (x : ι → R) (c : PIndex p ι →₀ R) : R :=
  c.sum fun e a => a ^ p * PBasis.powMonomial x e

public def PIndependent (p : ℕ) (x : ι → R) : Prop :=
  Injective (PBasis.pExpansion p x)

public def PSpans (p : ℕ) (x : ι → R) : Prop :=
  Surjective (PBasis.pExpansion p x)

public def PBasis (p : ℕ) (x : ι → R) : Prop :=
  Bijective (PBasis.pExpansion p x)

variable {p : ℕ} {x : ι → R}

lemma pBasis_iff : PBasis p x ↔ PIndependent p x ∧ PSpans p x :=
  Iff.rfl

lemma PBasis.independent (h : PBasis p x) : PIndependent p x := h.1

lemma PBasis.spans (h : PBasis p x) : PSpans p x := h.2

lemma PIndependent.injective_pExpansion (h : PIndependent p x) :
    Injective (PBasis.pExpansion p x) := h

lemma PSpans.surjective_pExpansion (h : PSpans p x) :
    Surjective (PBasis.pExpansion p x) := h

namespace PBasis

variable (h : PBasis p x)

lemma injective_pExpansion (h : PBasis p x) : Injective (pExpansion p x) := h.1

lemma surjective_pExpansion (h : PBasis p x) : Surjective (pExpansion p x) := h.2

public def coeff (h : PBasis p x) (r : R) : PIndex p ι →₀ R :=
  (Equiv.ofBijective _ h).symm r

@[simp] lemma coeff_pExpansion (c : PIndex p ι →₀ R) :
    h.coeff (pExpansion p x c) = c :=
  (Equiv.ofBijective _ h).symm_apply_apply _

@[simp] lemma pExpansion_coeff (r : R) :
    pExpansion p x (h.coeff r) = r :=
  (Equiv.ofBijective _ h).apply_symm_apply _

lemma coeff_injective : Injective h.coeff :=
  (Equiv.ofBijective _ h).symm.injective

lemma coeff_eq_iff (r : R) (c : PIndex p ι →₀ R) :
    h.coeff r = c ↔ r = pExpansion p x c :=
  (Equiv.ofBijective _ h).symm_apply_eq

end PBasis

end

section

open Function
open PBasis

variable {p : ℕ} {ι κ : Type*}

namespace PIndex

public def single (i : ι) (n : ℕ) (hn : n < p) : PIndex p ι where
  val := Finsupp.single i n
  isLt := by
    classical
    intro j
    rw [Finsupp.single_apply]
    split
    · exact hn
    · exact Nat.zero_lt_of_lt hn

@[simp] lemma val_single (i : ι) (n : ℕ) (hn : n < p) :
    (single i n hn).val = Finsupp.single i n := rfl

public def unit (p : ℕ) [Fact (1 < p)] (i : ι) : PIndex p ι :=
  single i 1 Fact.out

@[simp] lemma val_unit (p : ℕ) [Fact (1 < p)] (i : ι) :
    (unit p i).val = Finsupp.single i 1 := rfl

lemma unit_injective (p : ℕ) [Fact (1 < p)] :
    Injective (unit p : ι → _) := by
  classical
  intro i j h
  by_contra hn
  have := congrArg (fun e : PIndex p ι => e j) h
  simp only [val_unit, Finsupp.single_apply, if_neg hn, ite_true, Nat.zero_ne_one] at this

end PIndex

namespace PBasis

section Monomial

variable {M N : Type*} [CommMonoid M] [CommMonoid N]

@[simp] lemma powMonomial_zero (x : ι → M) : powMonomial x 0 = 1 :=
  Finsupp.prod_zero_index

@[simp] lemma powMonomial_single (x : ι → M) (i : ι) (n : ℕ) :
    powMonomial x (Finsupp.single i n) = x i ^ n :=
  Finsupp.prod_single_index (pow_zero _)

lemma powMonomial_add (x : ι → M) (e f : ι →₀ ℕ) :
    powMonomial x (e + f) = powMonomial x e * powMonomial x f :=
  Finsupp.prod_add_index' (fun i => pow_zero (x i)) (fun i => pow_add (x i))

lemma powMonomial_nsmul (x : ι → M) (n : ℕ) (e : ι →₀ ℕ) :
    powMonomial x (n • e) = powMonomial x e ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, powMonomial_add, ih, pow_succ]

lemma map_powMonomial {F : Type*} [FunLike F M N] [MonoidHomClass F M N] (f : F)
    (x : ι → M) (e : ι →₀ ℕ) :
    f (powMonomial x e) = powMonomial (fun i => f (x i)) e := by
  simp only [powMonomial, map_finsuppProd, map_pow]

@[simp] lemma one_powMonomial (e : ι →₀ ℕ) : powMonomial (1 : ι → M) e = 1 := by
  simp [powMonomial]

lemma mul_powMonomial (x y : ι → M) (e : ι →₀ ℕ) :
    powMonomial (x * y) e = powMonomial x e * powMonomial y e := by
  simp only [powMonomial, Pi.mul_apply, mul_pow, Finsupp.prod_mul]

lemma pow_powMonomial (x : ι → M) (n : ℕ) (e : ι →₀ ℕ) :
    powMonomial (x ^ n) e = powMonomial x e ^ n :=
  (map_powMonomial (powMonoidHom n) x e).symm

lemma powMonomial_embDomain (x : ι → M) (j : κ ↪ ι) (e : κ →₀ ℕ) :
    powMonomial x (e.embDomain j) = powMonomial (x ∘ j) e :=
  Finsupp.prod_embDomain

lemma powMonomial_congr {x y : ι → M} {e : ι →₀ ℕ}
    (h : ∀ i ∈ e.support, x i = y i) : powMonomial x e = powMonomial y e :=
  Finsupp.prod_congr fun i hi => congrArg (· ^ e i) (h i hi)

lemma powMonomial_fintype [Fintype ι] (x : ι → M) (e : ι →₀ ℕ) :
    powMonomial x e = ∏ i, x i ^ e i :=
  Finsupp.prod_fintype _ _ (fun i => pow_zero (x i))

end Monomial

lemma powMonomial_ne_zero {R : Type*} [CommRing R] [IsDomain R] {x : ι → R}
    (hx : ∀ i, x i ≠ 0) (e : ι →₀ ℕ) : powMonomial x e ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hx i)

end PBasis

variable {R S : Type*} [CommRing R] [CommRing S]

namespace PBasis

@[simp] lemma pExpansion_zero (p : ℕ) (x : ι → R) : pExpansion p x 0 = 0 :=
  Finsupp.sum_zero_index

@[simp] lemma coeff_zero {x : ι → R} (h : PBasis p x) : h.coeff 0 = 0 :=
  (h.coeff_eq_iff _ _).mpr (pExpansion_zero _ _).symm

section
variable (p : ℕ) [NeZero p] (x : ι → R)

@[simp] lemma pExpansion_single (e : PIndex p ι) (r : R) :
    pExpansion p x (Finsupp.single e r) = r ^ p * powMonomial x e :=
  Finsupp.sum_single_index (by simp only [zero_pow (NeZero.ne p), zero_mul])

lemma pExpansion_smul (r : R) (c : PIndex p ι →₀ R) :
    pExpansion p x (r • c) = r ^ p * pExpansion p x c := by
  have : r • c = c.mapRange (r * ·) (mul_zero r) := by ext; rfl
  rw [this, pExpansion, Finsupp.sum_mapRange_index]
  · simp only [mul_pow, mul_assoc, pExpansion, Finsupp.sum, Finset.mul_sum]
  · intro
    rw [zero_pow (NeZero.ne p), zero_mul]

lemma pExpansion_fintype [Fintype (PIndex p ι)] (c : PIndex p ι →₀ R) :
    pExpansion p x c = ∑ e, c e ^ p * powMonomial x e :=
  Finsupp.sum_fintype _ _ (fun _ => by rw [zero_pow (NeZero.ne p), zero_mul])

variable [IsFrobeniusExponent R p]

lemma pExpansion_add (a b : PIndex p ι →₀ R) :
    pExpansion p x (a + b) = pExpansion p x a + pExpansion p x b :=
  Finsupp.sum_add_index'
    (fun _ => by rw [zero_pow (NeZero.ne p), zero_mul])
    (fun _ _ _ => by rw [IsFrobeniusExponent.add_pow, add_mul])

public def pExpansionHom : (PIndex p ι →₀ R) →+ R where
  toFun := pExpansion p x
  map_zero' := pExpansion_zero _ _
  map_add' := pExpansion_add _ _

lemma pExpansionHom_apply (c : PIndex p ι →₀ R) : pExpansionHom p x c = pExpansion p x c := rfl

lemma pExpansion_neg (c : PIndex p ι →₀ R) :
    pExpansion p x (-c) = -pExpansion p x c :=
  map_neg (pExpansionHom p x) _

lemma pExpansion_sub (a b : PIndex p ι →₀ R) :
    pExpansion p x (a - b) = pExpansion p x a - pExpansion p x b :=
  map_sub (pExpansionHom p x) _ _

lemma pExpansion_sum (s : Finset κ) (c : κ → PIndex p ι →₀ R) :
    pExpansion p x (∑ i ∈ s, c i) = ∑ i ∈ s, pExpansion p x (c i) :=
  map_sum (pExpansionHom p x) _ _

lemma pExpansion_finsuppSum {A : Type*} [Zero A] (s : κ →₀ A) (c : κ → A → PIndex p ι →₀ R) :
    pExpansion p x (s.sum c) = s.sum (fun i a => pExpansion p x (c i a)) :=
  map_finsuppSum (pExpansionHom p x) _ _

end

end PBasis

variable {x : ι → R}

lemma PIndependent.pExpansion_eq_zero (h : PIndependent p x) (c : PIndex p ι →₀ R) :
    PBasis.pExpansion p x c = 0 ↔ c = 0 := by
  rw [← PBasis.pExpansion_zero p x, h.injective_pExpansion.eq_iff]

lemma pIndependent_iff (p : ℕ) [NeZero p] [IsFrobeniusExponent R p] (x : ι → R) :
    PIndependent p x ↔ ∀ c, PBasis.pExpansion p x c = 0 → c = 0 := by
  constructor
  · exact fun h c => (h.pExpansion_eq_zero c).mp
  · intro h a b hab
    exact sub_eq_zero.mp (h (a - b) (by rw [PBasis.pExpansion_sub, hab, sub_self]))

namespace PBasis

section
variable [NeZero p]

lemma coeff_pow_mul (h : PBasis p x) (a r : R) :
    h.coeff (a ^ p * r) = a • h.coeff r :=
  (h.coeff_eq_iff _ _).mpr (by rw [pExpansion_smul, pExpansion_coeff])

lemma coeff_pow_mul_powMonomial (h : PBasis p x) (a : R) (e : PIndex p ι) :
    h.coeff (a ^ p * powMonomial x e) = Finsupp.single e a :=
  (h.coeff_eq_iff _ _).mpr (pExpansion_single ..).symm

lemma coeff_powMonomial (h : PBasis p x) (e : PIndex p ι) :
    h.coeff (powMonomial x e) = Finsupp.single e 1 := by
  simpa only [one_pow, one_mul] using h.coeff_pow_mul_powMonomial 1 e

lemma coeff_one (h : PBasis p x) : h.coeff 1 = Finsupp.single 0 1 := by
  simpa only [PIndex.val_zero, powMonomial_zero] using h.coeff_powMonomial 0

lemma coeff_pow (h : PBasis p x) (r : R) : h.coeff (r ^ p) = Finsupp.single 0 r := by
  simpa only [PIndex.val_zero, powMonomial_zero, mul_one] using h.coeff_pow_mul_powMonomial r 0

variable [IsFrobeniusExponent R p]

lemma coeff_add (h : PBasis p x) (a b : R) :
    h.coeff (a + b) = h.coeff a + h.coeff b :=
  (h.coeff_eq_iff _ _).mpr (by rw [pExpansion_add, pExpansion_coeff, pExpansion_coeff])

public def coeffEquiv (h : PBasis p x) : R ≃+ (PIndex p ι →₀ R) where
  toFun := h.coeff
  invFun := pExpansion p x
  left_inv := h.pExpansion_coeff
  right_inv := h.coeff_pExpansion
  map_add' := h.coeff_add

lemma coeff_neg (h : PBasis p x) (a : R) :
    h.coeff (-a) = -h.coeff a :=
  map_neg h.coeffEquiv _

lemma coeff_sub (h : PBasis p x) (a b : R) :
    h.coeff (a - b) = h.coeff a - h.coeff b :=
  map_sub h.coeffEquiv _ _

lemma coeff_sum (h : PBasis p x) (s : Finset κ) (a : κ → R) :
    h.coeff (∑ j ∈ s, a j) = ∑ j ∈ s, h.coeff (a j) :=
  map_sum h.coeffEquiv _ _

lemma coeff_finsuppSum (h : PBasis p x) {A : Type*} [Zero A] (s : κ →₀ A) (b : κ → A → R) :
    h.coeff (s.sum b) = s.sum (fun i a => h.coeff (b i a)) :=
  map_finsuppSum h.coeffEquiv _ _

end

lemma coeff_self [Fact (1 < p)] (h : PBasis p x) (i : ι) :
    h.coeff (x i) = Finsupp.single (PIndex.unit p i) 1 := by
  simpa only [PIndex.val_unit, powMonomial_single, pow_one] using h.coeff_powMonomial (PIndex.unit p i)

end PBasis

namespace PIndependent

lemma pow_injective [NeZero p] (h : PIndependent p x) :
    Injective (fun a : R => a ^ p) := by
  intro a b hab
  change a ^ p = b ^ p at hab
  have hs : (Finsupp.single 0 a : PIndex p ι →₀ R) = Finsupp.single 0 b :=
    h (by rw [PBasis.pExpansion_single, PBasis.pExpansion_single, hab])
  simpa only [Finsupp.single_eq_same] using DFunLike.congr_fun hs 0

lemma isReduced [Fact (1 < p)] (h : PIndependent p x) :
    IsReduced R := by
  have hp : 2 ≤ p := (Fact.out : 1 < p)
  refine ⟨?_⟩
  rintro r ⟨n, hn⟩
  induction n with
  | zero =>
    have : r ^ 1 = 0 := pow_eq_zero_of_le (by decide : 0 ≤ 1) hn
    rwa [pow_one] at this
  | succ n ih =>
    cases n with
    | zero => rwa [pow_one] at hn
    | succ n =>
      apply ih
      apply h.pow_injective
      change (r ^ (n + 1)) ^ p = 0 ^ p
      rw [zero_pow (NeZero.ne _), ← pow_mul]
      exact pow_eq_zero_of_le
        (le_trans (by omega) (Nat.mul_le_mul_left (n + 1) hp)) hn

variable [Nontrivial R]

lemma powMonomial_injective [NeZero p] (h : PIndependent p x) :
    Injective (fun e : PIndex p ι => PBasis.powMonomial x e) := by
  classical
  intro i j hij
  change PBasis.powMonomial x i = PBasis.powMonomial x j at hij
  have hs : Finsupp.single i (1 : R) = Finsupp.single j 1 :=
    h (by rw [PBasis.pExpansion_single, PBasis.pExpansion_single, hij])
  by_contra ne
  have := DFunLike.congr_fun hs j
  simp only [Finsupp.single_apply, if_neg ne, ite_true, zero_ne_one] at this

lemma powMonomial_ne_zero [NeZero p] (h : PIndependent p x) (e : PIndex p ι) :
    PBasis.powMonomial x e ≠ 0 := by
  intro he
  have hs : Finsupp.single e (1 : R) = 0 :=
    h (by rw [PBasis.pExpansion_single, he, mul_zero, PBasis.pExpansion_zero])
  have := DFunLike.congr_fun hs e
  simp only [Finsupp.single_eq_same, Finsupp.coe_zero, Pi.zero_apply, one_ne_zero] at this

variable [Fact (1 < p)]

lemma injective (h : PIndependent p x) : Injective x :=
  fun _ _ he => PIndex.unit_injective p (h.powMonomial_injective (by simpa using he))

lemma ne_zero (h : PIndependent p x) (i : ι) : x i ≠ 0 := by
  simpa using h.powMonomial_ne_zero (PIndex.unit p i)

end PIndependent

lemma PBasis.isReduced [Fact (1 < p)] (h : PBasis p x) : IsReduced R :=
  h.independent.isReduced

section map

variable {F : Type*} [FunLike F R S] [RingHomClass F R S]

lemma PBasis.map_pExpansion (f : F) (p : ℕ) [NeZero p] (x : ι → R) (c : PIndex p ι →₀ R) :
    f (PBasis.pExpansion p x c) =
      PBasis.pExpansion p (fun i => f (x i)) (c.mapRange f (map_zero f)) := by
  rw [PBasis.pExpansion, PBasis.pExpansion, map_finsuppSum, Finsupp.sum_mapRange_index]
  · simp only [map_mul, map_pow, PBasis.map_powMonomial]
  · intro
    rw [zero_pow (NeZero.ne p), zero_mul]

variable [NeZero p]

lemma PBasis.coeff_map (hx : PBasis p x) (f : F) (hy : PBasis p (fun i => f (x i))) (a : R) :
    hy.coeff (f a) = (hx.coeff a).mapRange f (map_zero f) :=
  (hy.coeff_eq_iff _ _).mpr (by rw [← PBasis.map_pExpansion, hx.pExpansion_coeff])

lemma PBasis.map_coeff (hx : PBasis p x) (f : F) (hy : PBasis p (fun i => f (x i))) (a : R)
    (e : PIndex p ι) : f (hx.coeff a e) = hy.coeff (f a) e := by
  exact DFunLike.congr_fun (hx.coeff_map f hy a).symm e

lemma PIndependent.of_map (f : F) (hy : PIndependent p (fun i => f (x i))) (hf : Injective f) :
    PIndependent p x := by
  intro a b hab
  have h := congrArg f hab
  rw [PBasis.map_pExpansion, PBasis.map_pExpansion] at h
  exact Finsupp.ext fun i => hf (DFunLike.congr_fun (hy h) i)

lemma PSpans.map (hx : PSpans p x) (f : F) (hf : Surjective f) :
    PSpans p (fun i => f (x i)) := by
  intro s
  obtain ⟨r, rfl⟩ := hf s
  obtain ⟨c, rfl⟩ := hx r
  exact ⟨_, (PBasis.map_pExpansion f p x c).symm⟩

lemma PIndependent.map (hx : PIndependent p x) (f : F) (hf : Bijective f) :
    PIndependent p (fun i => f (x i)) := by
  intro a b hab
  obtain ⟨a, rfl⟩ := Finsupp.mapRange_surjective f (map_zero f) hf.2 a
  obtain ⟨b, rfl⟩ := Finsupp.mapRange_surjective f (map_zero f) hf.2 b
  rw [← PBasis.map_pExpansion, ← PBasis.map_pExpansion] at hab
  rw [hx (hf.1 hab)]

lemma PSpans.of_map (f : F) (hy : PSpans p (fun i => f (x i))) (hf : Bijective f) :
    PSpans p x := by
  intro a
  obtain ⟨c, hc⟩ := hy (f a)
  obtain ⟨c, rfl⟩ := Finsupp.mapRange_surjective f (map_zero f) hf.2 c
  exact ⟨c, hf.1 (by rw [PBasis.map_pExpansion, hc])⟩

lemma PBasis.map (hx : PBasis p x) (f : F) (hf : Bijective f) :
    PBasis p (fun i => f (x i)) :=
  ⟨hx.independent.map f hf, hx.spans.map f hf.2⟩

lemma PBasis.of_map (f : F) (hy : PBasis p (fun i => f (x i))) (hf : Bijective f) :
    PBasis p x :=
  ⟨hy.independent.of_map f hf.1, hy.spans.of_map f hf⟩

end map

lemma PSpans.induction {C : R → Prop} (h : PSpans p x) (a : R)
    (zero : C 0)
    (add : ∀ a b, C a → C b → C (a + b))
    (monomial : ∀ (e : PIndex p ι) a, C (a ^ p * PBasis.powMonomial x e)) : C a := by
  obtain ⟨c, rfl⟩ := h a
  exact Finset.sum_induction _ C (fun a b => add a b) zero (fun _ _ => monomial _ _)

end

end OAI.RingTheory.Frobenius
end


-- === MODULE OAI.RingTheory.Frobenius.ExpansionSpan ===
section

section

noncomputable section

namespace OAI.RingTheory.Frobenius

section

open Function
open PBasis

variable {p q : ℕ} {ι : Type*}

namespace PIndex

public instance : Subsingleton (PIndex 1 ι) where
  allEq e f := by
    apply PIndex.ext; ext i
    rw [Nat.lt_one_iff.mp (e.isLt i), Nat.lt_one_iff.mp (f.isLt i)]

public def div (p : ℕ) (e : ι →₀ ℕ) : ι →₀ ℕ :=
  e.mapRange (· / p) (Nat.zero_div p)

@[simp] lemma div_apply (p : ℕ) (e : ι →₀ ℕ) (i : ι) :
    div p e i = e i / p := rfl

public def rem (p : ℕ) [NeZero p] (e : ι →₀ ℕ) : PIndex p ι :=
  ⟨e.mapRange (· % p) (Nat.zero_mod p), fun i => Nat.mod_lt (e i) (NeZero.pos p)⟩

@[simp] lemma rem_apply (p : ℕ) [NeZero p] (e : ι →₀ ℕ) (i : ι) :
    rem p e i = e i % p := rfl

lemma div_add_rem (p : ℕ) [NeZero p] (e : ι →₀ ℕ) :
    p • div p e + (rem p e).val = e :=
  Finsupp.ext fun i => Nat.div_add_mod (e i) p

public def join (e : PIndex p ι) (f : PIndex q ι) : PIndex (p * q) ι where
  val := p • f.val + e.val
  isLt i := by
    calc
      p * f i + e i < p * f i + p := Nat.add_lt_add_left (e.isLt i) _
      _ = p * (f i + 1) := (Nat.mul_succ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (f.isLt i)

lemma val_join (e : PIndex p ι) (f : PIndex q ι) :
    (join e f).val = p • f.val + e.val := rfl

@[simp] lemma join_apply (e : PIndex p ι) (f : PIndex q ι) (i : ι) :
    join e f i = p * f i + e i := rfl

public def digits (p q : ℕ) [NeZero p] :
    PIndex (p * q) ι ≃ PIndex p ι × PIndex q ι where
  toFun e := (rem p e, ⟨div p e, fun i =>
    (Nat.div_lt_iff_lt_mul (NeZero.pos p)).mpr (by rw [Nat.mul_comm q p]; exact e.isLt i)⟩)
  invFun ef := join ef.1 ef.2
  left_inv e := val_injective (div_add_rem p e.val)
  right_inv ef := by
    refine Prod.ext (PIndex.ext (Finsupp.ext fun i => ?_)) (PIndex.ext (Finsupp.ext fun i => ?_))
    · change (p * ef.2 i + ef.1 i) % p = ef.1 i
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (ef.1.isLt i)]
    · change (p * ef.2 i + ef.1 i) / p = ef.2 i
      rw [Nat.mul_add_div (NeZero.pos p), Nat.div_eq_of_lt (ef.1.isLt i), Nat.add_zero]

@[simp] lemma digits_symm [NeZero p] (ef : PIndex p ι × PIndex q ι) :
    (digits p q).symm ef = join ef.1 ef.2 := rfl

@[simp] lemma digits_join [NeZero p] (e : PIndex p ι) (f : PIndex q ι) :
    digits p q (join e f) = (e, f) :=
  (digits p q).apply_symm_apply (e, f)

end PIndex

namespace PBasis

lemma powMonomial_div_rem {M : Type*} [CommMonoid M]
    (p : ℕ) [NeZero p] (x : ι → M) (e : ι →₀ ℕ) :
    powMonomial x e = powMonomial x (PIndex.div p e) ^ p * powMonomial x (PIndex.rem p e) := by
  rw [← powMonomial_nsmul, ← powMonomial_add, PIndex.div_add_rem]

lemma powMonomial_join {M : Type*} [CommMonoid M] (x : ι → M)
    (e : PIndex p ι) (f : PIndex q ι) :
    powMonomial x (e.join f) = powMonomial x f ^ p * powMonomial x e := by
  rw [PIndex.val_join, powMonomial_add, powMonomial_nsmul]

end PBasis

variable {R : Type*} [CommRing R]

lemma isFrobeniusExponent_mul (R : Type*) [CommRing R] (p q : ℕ) [IsFrobeniusExponent R p] [IsFrobeniusExponent R q] :
    IsFrobeniusExponent R (p * q) :=
  ⟨fun _ _ => by rw [pow_mul, pow_mul, pow_mul, IsFrobeniusExponent.add_pow, IsFrobeniusExponent.add_pow]⟩

lemma isFrobeniusExponent_pow (R : Type*) [CommRing R] (p : ℕ) [IsFrobeniusExponent R p] (n : ℕ) :
    IsFrobeniusExponent R (p ^ n) := by
  induction n with
  | zero => rw [pow_zero]; infer_instance
  | succ _ ih => rw [pow_succ]; exact isFrobeniusExponent_mul _ _ _

namespace PBasis

lemma pExpansion_one (x : ι → R) (c : PIndex 1 ι →₀ R) : pExpansion 1 x c = c 0 := by
  have he : Finsupp.single 0 (c 0) = c := by
    ext i
    rw [Subsingleton.elim i 0, Finsupp.single_eq_same]
  exact (congrArg (pExpansion 1 x) he.symm).trans (by simp)

lemma one (x : ι → R) : PBasis 1 x := by
  constructor
  · intro a b h
    rw [pExpansion_one, pExpansion_one] at h
    ext i
    rw [Subsingleton.elim i 0, h]
  · exact fun r => ⟨Finsupp.single 0 r, by rw [pExpansion_one, Finsupp.single_eq_same]⟩

public def digitSplit (p q : ℕ) [NeZero p] :
    (PIndex (p * q) ι →₀ R) ≃+ (PIndex p ι →₀ PIndex q ι →₀ R) :=
  (Finsupp.domCongr (PIndex.digits p q)).trans Finsupp.curryAddEquiv

lemma digitSplit_apply (p q : ℕ) [NeZero p] (c : PIndex (p * q) ι →₀ R)
    (e : PIndex p ι) (f : PIndex q ι) :
    digitSplit p q c e f = c (e.join f) := rfl

lemma digitSplit_single [NeZero p] (e : PIndex p ι) (f : PIndex q ι) (a : R) :
    digitSplit p q (Finsupp.single (e.join f) a) =
      Finsupp.single e (Finsupp.single f a) := by
  change (Finsupp.equivMapDomain _ (Finsupp.single _ a)).curry = _
  rw [Finsupp.equivMapDomain_single, PIndex.digits_join, Finsupp.curry_single]

variable (p q : ℕ) [NeZero p] [NeZero q] [IsFrobeniusExponent R p] [IsFrobeniusExponent R q]

lemma pExpansion_mul (x : ι → R) (c : PIndex (p * q) ι →₀ R) :
    pExpansion (p * q) x c =
      pExpansion p x ((digitSplit p q c).mapRange (pExpansion q x) (pExpansion_zero ..)) := by
  have := isFrobeniusExponent_mul R p q
  have key (e : PIndex (p * q) ι) (a : R) :
      pExpansion (p * q) x (Finsupp.single e a) =
        pExpansion p x ((digitSplit p q (Finsupp.single e a)).mapRange
          (pExpansion q x) (pExpansion_zero ..)) := by
    obtain ⟨⟨i, j⟩, rfl⟩ := (PIndex.digits p q).symm.surjective e
    rw [PIndex.digits_symm, digitSplit_single, Finsupp.mapRange_single,
      pExpansion_single, pExpansion_single, pExpansion_single, powMonomial_join, mul_pow,
      mul_assoc, pow_mul']
  induction c using Finsupp.induction with
  | zero => rw [pExpansion_zero, map_zero, Finsupp.mapRange_zero, pExpansion_zero]
  | single_add e a c _ _ ih =>
    rw [pExpansion_add, map_add, Finsupp.mapRange_add, pExpansion_add, ih, key]
    exact pExpansion_add _ _

end PBasis

variable [NeZero p] [IsFrobeniusExponent R p] {x : ι → R}

section
variable [NeZero q] [IsFrobeniusExponent R q]

lemma PIndependent.mul (hp : PIndependent p x) (hq : PIndependent q x) :
    PIndependent (p * q) x := by
  intro a b h
  rw [PBasis.pExpansion_mul, PBasis.pExpansion_mul] at h
  apply (PBasis.digitSplit p q).injective
  exact Finsupp.ext fun e => hq (DFunLike.congr_fun (hp h) e)

lemma PSpans.mul (hp : PSpans p x) (hq : PSpans q x) : PSpans (p * q) x := by
  intro a
  obtain ⟨c, rfl⟩ := hp a
  obtain ⟨d, rfl⟩ := Finsupp.mapRange_surjective _ (PBasis.pExpansion_zero ..) hq c
  obtain ⟨e, rfl⟩ := (PBasis.digitSplit p q).surjective d
  exact ⟨e, PBasis.pExpansion_mul ..⟩

lemma PBasis.mul (hp : PBasis p x) (hq : PBasis q x) : PBasis (p * q) x :=
  ⟨hp.independent.mul hq.independent, hp.spans.mul hq.spans⟩

lemma PBasis.coeff_join (hp : PBasis p x) (hq : PBasis q x)
    (a : R) (e : PIndex p ι) (f : PIndex q ι) :
    (hp.mul hq).coeff a (e.join f) = hq.coeff (hp.coeff a e) f := by
  obtain ⟨c, rfl⟩ := (hp.mul hq).spans a
  rw [PBasis.coeff_pExpansion, PBasis.pExpansion_mul, PBasis.coeff_pExpansion, Finsupp.mapRange_apply,
    PBasis.coeff_pExpansion, PBasis.digitSplit_apply]

end

lemma PIndependent.pow (hp : PIndependent p x) (n : ℕ) : PIndependent (p ^ n) x := by
  induction n with
  | zero => rw [pow_zero]; exact (PBasis.one x).independent
  | succ n ih =>
    have := isFrobeniusExponent_pow R p n
    rw [pow_succ]
    exact ih.mul hp

lemma PSpans.pow (hp : PSpans p x) (n : ℕ) : PSpans (p ^ n) x := by
  induction n with
  | zero => rw [pow_zero]; exact (PBasis.one x).spans
  | succ n ih =>
    have := isFrobeniusExponent_pow R p n
    rw [pow_succ]
    exact ih.mul hp

lemma PBasis.pow (hp : PBasis p x) (n : ℕ) : PBasis (p ^ n) x :=
  ⟨hp.independent.pow _, hp.spans.pow _⟩

end

section

open Function
open PBasis

variable {p : ℕ} {ι κ R : Type*} [CommRing R]

namespace PIndex

public def restrict (j : ι ↪ κ) (e : PIndex p κ) : PIndex p ι where
  val := e.val.comapDomain j j.injective.injOn
  isLt i := e.isLt (j i)

@[simp] lemma restrict_apply (j : ι ↪ κ) (e : PIndex p κ) (i : ι) :
    restrict j e i = e (j i) := rfl

variable [NeZero p]

public def embed (j : ι ↪ κ) : PIndex p ι ↪ PIndex p κ where
  toFun e := ⟨e.val.embDomain j, fun i => by
    rw [Finsupp.embDomain_apply]; split
    · apply e.isLt
    · exact NeZero.pos p⟩
  inj' := fun _ _ h => val_injective (Finsupp.embDomain_injective j (congrArg val h))

lemma val_embed (j : ι ↪ κ) (e : PIndex p ι) : (embed j e).val = e.val.embDomain j := rfl

@[simp] lemma embed_apply_self (j : ι ↪ κ) (e : PIndex p ι) (i : ι) :
    embed j e (j i) = e i :=
  Finsupp.embDomain_apply_self j e.val i

lemma embed_apply_of_notMem (j : ι ↪ κ) (e : PIndex p ι) (i : κ) (hi : i ∉ Set.range j) :
    embed j e i = 0 :=
  Finsupp.embDomain_of_notMem_range j e.val i hi

@[simp] lemma restrict_embed (j : ι ↪ κ) (e : PIndex p ι) : restrict j (embed j e) = e := by
  apply PIndex.ext; ext i
  rw [restrict_apply, embed_apply_self]

lemma embed_restrict (j : ι ↪ κ) (e : PIndex p κ) (h : ↑e.val.support ⊆ Set.range j) :
    embed j (restrict j e) = e :=
  val_injective (Finsupp.embDomain_comapDomain h)

lemma mem_range_embed (j : ι ↪ κ) (e : PIndex p κ) :
    e ∈ Set.range (embed j) ↔ ↑e.val.support ⊆ Set.range j := by
  constructor
  · rintro ⟨e, rfl⟩
    rw [val_embed, Finsupp.support_embDomain]
    rintro _ hi
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hi
    exact ⟨i, rfl⟩
  · exact fun h => ⟨_, embed_restrict j e h⟩

end PIndex

section

variable [NeZero p]

namespace PBasis

lemma powMonomial_embed {M : Type*} [CommMonoid M] (x : κ → M)
    (j : ι ↪ κ) (e : PIndex p ι) :
    powMonomial x (PIndex.embed j e) = powMonomial (x ∘ j) e :=
  powMonomial_embDomain x j e.val

lemma pExpansion_embed (x : κ → R) (j : ι ↪ κ) (c : PIndex p ι →₀ R) :
    pExpansion p x (c.embDomain (PIndex.embed j)) = pExpansion p (x ∘ j) c := by
  simp only [pExpansion, Finsupp.sum_embDomain, powMonomial_embed]

lemma coeff_pExpansion_embed {x : κ → R} (hx : PBasis p x)
    (j : ι ↪ κ) (c : PIndex p ι →₀ R) :
    hx.coeff (pExpansion p (x ∘ j) c) = c.embDomain (PIndex.embed j) := by
  rw [← pExpansion_embed, coeff_pExpansion]

lemma exists_embDomain_of_support (j : ι ↪ κ) (c : PIndex p κ →₀ R)
    (h : ∀ e ∈ c.support, ↑e.val.support ⊆ Set.range j) :
    ∃ d : PIndex p ι →₀ R, d.embDomain (PIndex.embed j) = c :=
  ⟨_, Finsupp.embDomain_comapDomain (fun e he => (PIndex.mem_range_embed j e).mpr (h e he))⟩

lemma exists_finset_embDomain (c : PIndex p ι →₀ R) :
    ∃ (s : Finset ι) (d : PIndex p s →₀ R),
      d.embDomain (PIndex.embed (Embedding.subtype (· ∈ s))) = c := by
  classical
  let s := c.support.biUnion fun e => e.val.support
  refine ⟨s, exists_embDomain_of_support _ c (fun e he i hi => ?_)⟩
  exact ⟨⟨i, Finset.mem_biUnion.mpr ⟨e, he, hi⟩⟩, rfl⟩

end PBasis

variable {x : ι → R}

lemma PIndependent.comp (hx : PIndependent p x) (j : κ → ι) (hj : Injective j) :
    PIndependent p (x ∘ j) := by
  intro c d h
  apply Finsupp.embDomain_injective (PIndex.embed (⟨j, hj⟩ : κ ↪ ι))
  apply hx
  rw [PBasis.pExpansion_embed, PBasis.pExpansion_embed]
  exact h

lemma PIndependent.of_range_subset (hx : PIndependent p x) {y : κ → R} (hy : Injective y)
    (h : Set.range y ⊆ Set.range x) : PIndependent p y := by
  choose j hj using fun i => h (Set.mem_range_self i)
  rw [← show x ∘ j = y from funext hj] at hy ⊢
  exact hx.comp j (Injective.of_comp hy)

lemma PIndependent.range (hx : PIndependent p x) :
    PIndependent p (fun i : Set.range x => (i : R)) :=
  hx.of_range_subset Subtype.val_injective (by rintro _ ⟨i, rfl⟩; exact i.property)

lemma PIndependent.subtype (hx : PIndependent p x) (s : Set ι) :
    PIndependent p (fun i : s => x i) :=
  hx.comp _ Subtype.val_injective

lemma PIndependent.mono {s t : Set R} (ht : PIndependent p ((↑) : t → R))
    (h : s ⊆ t) : PIndependent p ((↑) : s → R) :=
  ht.comp (Set.inclusion h) (Set.inclusion_injective h)

lemma pIndependent_iff_finset [IsFrobeniusExponent R p] :
    PIndependent p x ↔ ∀ s : Finset ι, PIndependent p (fun i : s => x i) := by
  refine ⟨fun h s => h.subtype s, fun h => ?_⟩
  rw [pIndependent_iff]
  intro c hc
  obtain ⟨s, d, rfl⟩ := PBasis.exists_finset_embDomain c
  rw [PBasis.pExpansion_embed] at hc
  rw [((h s).pExpansion_eq_zero d).mp hc, Finsupp.embDomain_zero]

lemma PSpans.of_comp (j : κ → ι) (hj : Injective j) (h : PSpans p (x ∘ j)) :
    PSpans p x := by
  intro r
  obtain ⟨c, rfl⟩ := h r
  exact ⟨_, PBasis.pExpansion_embed x ⟨j, hj⟩ c⟩

lemma PSpans.comp (hx : PSpans p x) (j : κ → ι) (hj : Surjective j) :
    PSpans p (x ∘ j) := by
  obtain ⟨i, hi⟩ := hj.hasRightInverse
  refine PSpans.of_comp i hi.injective ?_
  rw [Function.comp_assoc, hi.comp_eq_id, Function.comp_id]
  exact hx

lemma PIndependent.reindex (hx : PIndependent p x) (j : κ ≃ ι) :
    PIndependent p (x ∘ j) :=
  hx.comp j j.injective

lemma PSpans.reindex (hx : PSpans p x) (j : κ ≃ ι) :
    PSpans p (x ∘ j) :=
  hx.comp j j.surjective

lemma PBasis.reindex (hx : PBasis p x) (j : κ ≃ ι) :
    PBasis p (x ∘ j) :=
  ⟨hx.independent.reindex j, hx.spans.reindex j⟩

end

section finite

variable [Finite ι]

public def PIndex.equivPiFin : PIndex p ι ≃ (ι → Fin p) where
  toFun e i := ⟨e i, e.isLt i⟩
  invFun f := ⟨Finsupp.equivFunOnFinite.symm (fun i => (f i).val), fun i => (f i).isLt⟩
  left_inv _ := PIndex.val_injective (Finsupp.ext fun _ => rfl)
  right_inv _ := rfl

@[simp] lemma PIndex.equivPiFin_apply_val (e : PIndex p ι) (i : ι) :
    (PIndex.equivPiFin e i).val = e i := rfl

public instance : Finite (PIndex p ι) := Finite.of_equiv _ PIndex.equivPiFin.symm

namespace PBasis

lemma pMonomial_equivPiFin {M : Type*} [CommMonoid M] (x : ι → M) (e : PIndex p ι) :
    pMonomial x (PIndex.equivPiFin e) = powMonomial x e := by
  let := Fintype.ofFinite ι
  rw [pMonomial_eq, powMonomial_fintype]
  rfl

public def equivPiCoeff : (PIndex p ι →₀ R) ≃ ((ι → Fin p) → R) :=
  Finsupp.equivFunOnFinite.trans (Equiv.arrowCongr PIndex.equivPiFin (.refl R))

lemma equivPiCoeff_apply (c : PIndex p ι →₀ R) (f : ι → Fin p) :
    equivPiCoeff c f = c (PIndex.equivPiFin.symm f) := rfl

lemma pExpansion_eq_pSum [NeZero p] (x : ι → R) (c : PIndex p ι →₀ R) :
    pExpansion p x c = pSum p x (equivPiCoeff c) := by
  let := Fintype.ofFinite (PIndex p ι)
  let := Fintype.ofFinite (ι → Fin p)
  rw [pExpansion_fintype, pSum_eq]
  exact Fintype.sum_equiv PIndex.equivPiFin _ _ (fun e => by
    rw [pMonomial_equivPiFin, equivPiCoeff_apply, Equiv.symm_apply_apply])

end PBasis

variable [NeZero p] {x : ι → R}

lemma pIndependent_iff_finite : PIndependent p x ↔ IsPIndependent p x := by
  unfold PIndependent IsPIndependent
  rw [show PBasis.pExpansion p x = pSum p x ∘ PBasis.equivPiCoeff by
    exact funext (PBasis.pExpansion_eq_pSum x)]
  exact PBasis.equivPiCoeff.injective_comp _

lemma pSpans_iff_finite : PSpans p x ↔ IsPSpanning p x := by
  unfold PSpans IsPSpanning
  rw [show PBasis.pExpansion p x = pSum p x ∘ PBasis.equivPiCoeff by
    exact funext (PBasis.pExpansion_eq_pSum x)]
  exact PBasis.equivPiCoeff.surjective.of_comp_iff _

lemma pBasis_iff_finite : PBasis p x ↔ IsPBasis p x :=
  pBasis_iff.trans ((and_congr pIndependent_iff_finite pSpans_iff_finite).trans
    (isPBasis_iff p x).symm)

lemma PBasis.equivPiCoeff_coeff (hx : PBasis p x) (a : R) :
    PBasis.equivPiCoeff (hx.coeff a) = (pBasis_iff_finite.mp hx).coeff a := by
  symm
  rw [IsPBasis.coeff_eq_iff, ← PBasis.pExpansion_eq_pSum, PBasis.pExpansion_coeff]

end finite

end

section

open Function
open PBasis

variable {R : Type*} [CommRing R] {ι κ : Type*} {p : ℕ}

public def pSubring (p : ℕ) (x : ι → R) : Subring R :=
  Subring.closure (Set.range x ∪ Set.range (fun a => a ^ p))

lemma pow_mem_pSubring (p : ℕ) (x : ι → R) (a : R) : a ^ p ∈ pSubring p x :=
  Subring.subset_closure (Or.inr ⟨a, rfl⟩)

lemma mem_pSubring_self (p : ℕ) (x : ι → R) (i : ι) : x i ∈ pSubring p x :=
  Subring.subset_closure (Or.inl ⟨i, rfl⟩)

variable {x : ι → R} {y : κ → R}

lemma pSubring_le {S : Subring R} :
    pSubring p x ≤ S ↔ (∀ i, x i ∈ S) ∧ ∀ a : R, a ^ p ∈ S := by
  rw [pSubring, Subring.closure_le, Set.union_subset_iff,
    Set.range_subset_iff, Set.range_subset_iff]
  rfl

lemma pSubring_le_pSubring :
    pSubring p x ≤ pSubring p y ↔ ∀ i, x i ∈ pSubring p y := by
  rw [pSubring_le, and_iff_left (pow_mem_pSubring p y)]

lemma pSubring_mono (h : Set.range x ⊆ Set.range y) : pSubring p x ≤ pSubring p y :=
  Subring.closure_mono (Set.union_subset_union h (Set.Subset.refl _))

lemma PBasis.powMonomial_mem_pSubring (p : ℕ) (x : ι → R) (e : ι →₀ ℕ) :
    PBasis.powMonomial x e ∈ pSubring p x :=
  prod_mem fun i _ => pow_mem (mem_pSubring_self _ _ i) _

lemma PBasis.pExpansion_mem_pSubring (p : ℕ) (x : ι → R) (c : PIndex p ι →₀ R) :
    PBasis.pExpansion p x c ∈ pSubring p x :=
  sum_mem fun _ _ => mul_mem (pow_mem_pSubring _ _ _) (PBasis.powMonomial_mem_pSubring _ _ _)

lemma PSpans.pSubring_eq_top (hx : PSpans p x) : pSubring p x = ⊤ := by
  apply top_unique
  intro a _
  obtain ⟨_, rfl⟩ := hx a
  exact PBasis.pExpansion_mem_pSubring _ _ _

variable [NeZero p] [IsFrobeniusExponent R p]

lemma mem_pSubring {a : R} :
    a ∈ pSubring p x ↔ ∃ c, PBasis.pExpansion p x c = a := by
  refine ⟨?_, by rintro ⟨_, rfl⟩; exact PBasis.pExpansion_mem_pSubring _ _ _⟩
  let T := (PBasis.pExpansionHom p x).range
  have hT (e : ι →₀ ℕ) (r : R) : r ^ p * PBasis.powMonomial x e ∈ T := by
    rw [PBasis.powMonomial_div_rem p x e, ← mul_assoc, ← mul_pow]
    exact ⟨_, PBasis.pExpansion_single ..⟩
  have hp (r : R) : r ^ p ∈ T := by simpa using hT 0 r
  let S : Subring R := {
    T with
    one_mem' := by simpa using hp 1
    mul_mem' := by
      rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
      change PBasis.pExpansion p x c * PBasis.pExpansion p x d ∈ T
      simp only [PBasis.pExpansion, Finsupp.sum, Finset.sum_mul, Finset.mul_sum]
      refine sum_mem (fun _ _ => sum_mem fun _ _ => ?_)
      rw [mul_mul_mul_comm, ← mul_pow, ← PBasis.powMonomial_add]
      exact hT _ _ }
  have h : pSubring p x ≤ S :=
    pSubring_le.mpr ⟨fun i => show x i ∈ T by simpa using hT (Finsupp.single i 1) 1, hp⟩
  exact fun ha => h ha

lemma pSpans_iff : PSpans p x ↔ pSubring p x = ⊤ :=
  ⟨PSpans.pSubring_eq_top, fun h _ => mem_pSubring.mp (by rw [h]; trivial)⟩

lemma mem_pSubring_iff_exists_finset {a : R} :
    a ∈ pSubring p x ↔ ∃ s : Finset ι, a ∈ pSubring p (fun i : s => x i) := by
  constructor
  · intro h
    obtain ⟨c, rfl⟩ := mem_pSubring.mp h
    obtain ⟨s, d, rfl⟩ := PBasis.exists_finset_embDomain c
    rw [PBasis.pExpansion_embed]
    exact ⟨s, PBasis.pExpansion_mem_pSubring _ _ _⟩
  · rintro ⟨s, hs⟩
    exact pSubring_mono (Set.range_comp_subset_range _ _) hs

lemma PSpans.of_range_subset (hx : PSpans p x)
    (h : Set.range x ⊆ Set.range y) : PSpans p y :=
  pSpans_iff.mpr (top_unique (hx.pSubring_eq_top.ge.trans (pSubring_mono h)))

lemma PBasis.of_range_eq (hx : PBasis p x) (hy : Injective y)
    (h : Set.range y = Set.range x) : PBasis p y :=
  ⟨hx.independent.of_range_subset hy h.subset, hx.spans.of_range_subset h.symm.subset⟩

lemma PSpans.range (hx : PSpans p x) :
    PSpans p (fun i : Set.range x => (i : R)) :=
  hx.of_range_subset fun a ha => ⟨⟨a, ha⟩, rfl⟩

lemma PBasis.range (hx : PBasis p x) :
    PBasis p (fun i : Set.range x => (i : R)) :=
  ⟨hx.independent.range, hx.spans.range⟩

lemma PBasis.mem_pSubring_iff (hx : PBasis p x) (j : κ ↪ ι) (a : R) :
    a ∈ pSubring p (x ∘ j) ↔
      ∀ e ∈ (hx.coeff a).support, ↑e.val.support ⊆ Set.range j := by
  rw [mem_pSubring]
  constructor
  · rintro ⟨c, rfl⟩ e he
    rw [hx.coeff_pExpansion_embed, Finsupp.support_embDomain] at he
    obtain ⟨f, _, rfl⟩ := Finset.mem_map.mp he
    exact (PIndex.mem_range_embed ..).mp (Set.mem_range_self f)
  · intro h
    obtain ⟨c, hc⟩ := PBasis.exists_embDomain_of_support j _ h
    exact ⟨c, by rw [← PBasis.pExpansion_embed, hc, PBasis.pExpansion_coeff]⟩

end

end OAI.RingTheory.Frobenius
end


-- === MODULE OAI.RingTheory.Frobenius.FormalLifting ===
section

section

noncomputable section

namespace OAI.RingTheory.Frobenius

open Function
open PBasis

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
variable {p : ℕ} {ι : Type*} {x : ι → R}

lemma isFrobeniusExponent_of_cast_eq_zero [Fact p.Prime] (h : (p : R) = 0) :
    IsFrobeniusExponent R p := by
  cases subsingleton_or_nontrivial R with
  | inl _ => exact ⟨fun _ _ => Subsingleton.elim ..⟩
  | inr _ =>
    have := (CharP.charP_iff_prime_eq_zero Fact.out).mpr h
    infer_instance

lemma PSpans.ringHom_ext (hx : PSpans p x) {f g : R →+* S}
    (hp : ∀ r, f (r ^ p) = g (r ^ p)) (he : ∀ i, f (x i) = g (x i)) :
    f = g := by
  ext r
  obtain ⟨c, rfl⟩ := hx r
  simp only [PBasis.pExpansion, map_finsuppSum, map_mul, hp, PBasis.map_powMonomial, he]

namespace PBasis

section

variable [NeZero p] [IsFrobeniusExponent R p]

lemma exists_ringHom (hx : PBasis p x) (f : R →+* S)
    (y : ι → S) (hy : ∀ i, y i ^ p = f (x i)) :
    ∃ g : R →+* S, (∀ a, g (a ^ p) = f a) ∧ ∀ i, g (x i) = y i := by
  let g : R →+ S := AddMonoidHom.mk'
    (fun r => (hx.coeff r).sum fun e a => f a * powMonomial y e) (by
      intro a b
      rw [hx.coeff_add, Finsupp.sum_add_index']
      · intro; rw [map_zero, zero_mul]
      · intros; rw [map_add, add_mul])
  have gMon (a : R) (e : PIndex p ι) : g (a ^ p * powMonomial x e) = f a * powMonomial y e := by
    change (hx.coeff _).sum (fun e' b => f b * powMonomial y e') = _
    rw [hx.coeff_pow_mul_powMonomial, Finsupp.sum_single_index]
    rw [map_zero, zero_mul]
  have gAny (a : R) (e : ι →₀ ℕ) : g (a ^ p * powMonomial x e) = f a * powMonomial y e := by
    rw [powMonomial_div_rem p x e, powMonomial_div_rem p y e]
    rw [← mul_assoc, ← mul_pow, gMon, map_mul, mul_assoc, map_powMonomial,
      ← pow_powMonomial, show (fun i => f (x i)) = y ^ p from funext (fun i => (hy i).symm)]
  have gMul (a b : R) : g (a * b) = g a * g b := by
    induction a using hx.spans.induction with
    | zero => rw [zero_mul, map_zero, zero_mul]
    | add _ _ ih₁ ih₂ => rw [add_mul, map_add, ih₁, ih₂, map_add, add_mul]
    | monomial e a =>
      induction b using hx.spans.induction with
      | zero => rw [mul_zero, map_zero, mul_zero]
      | add _ _ ih₁ ih₂ => rw [mul_add, map_add, ih₁, ih₂, map_add, mul_add]
      | monomial d b =>
        rw [gMon, gMon, mul_mul_mul_comm, ← mul_pow, ← powMonomial_add,
          gAny, map_mul, powMonomial_add, mul_mul_mul_comm]
  have gp (a : R) : g (a ^ p) = f a := by simpa using gAny a 0
  have gx (i : ι) : g (x i) = y i := by simpa using gAny 1 (Finsupp.single i 1)
  exact ⟨{ g with map_one' := by simpa using gp 1, map_mul' := gMul }, gp, gx⟩

private lemma exists_ringHom_rel {U : Type*} [CommRing U] [IsFrobeniusExponent S p]
    (hx : PBasis p x) (g : S →+* T) (hg : Surjective g) (u : S →+* U)
    (hker : ∀ a, g a = 0 → u (a ^ p) = 0)
    (f : R →+* T) (y : ι → S) (hy : ∀ i, g (y i) = f (x i)) :
    ∃ h : R →+* U, (∀ a b, g b = f a → h (a ^ p) = u (b ^ p)) ∧ ∀ i, h (x i) = u (y i) := by
  obtain ⟨F, hF⟩ : ∃ F : T →+* U, ∀ s, F (g s) = u (s ^ p) :=
    ⟨g.liftOfSurjective hg ⟨u.comp (frobeniusPower S p), fun {a} ha => hker a ha⟩,
     fun _ => g.liftOfSurjective_comp_apply hg ..⟩
  have hy' (i : ι) : u (y i) ^ p = (F.comp f) (x i) := by
    rw [← map_pow, ← hF, hy, RingHom.comp_apply]
  obtain ⟨h, hp, he⟩ := hx.exists_ringHom _ _ hy'
  exact ⟨h, fun _ _ hb => by rw [hp, RingHom.comp_apply, ← hb, hF], he⟩

lemma existsUnique_lift_of_frob [IsFrobeniusExponent S p] (hx : PBasis p x)
    (g : S →+* T) (hg : Surjective g) (hker : ∀ a, g a = 0 → a ^ p = 0)
    (f : R →+* T) (y : ι → S) (hy : ∀ i, g (y i) = f (x i)) :
    ∃! h : R →+* S, g.comp h = f ∧ ∀ i, h (x i) = y i := by
  obtain ⟨h, hp, he⟩ := hx.exists_ringHom_rel g hg (RingHom.id S) hker f y hy
  simp only [RingHom.id_apply] at hp he
  refine ⟨h, ⟨hx.spans.ringHom_ext ?_ ?_, he⟩, ?_⟩
  · intro a
    obtain ⟨b, hb⟩ := hg (f a)
    rw [RingHom.comp_apply, hp a b hb, map_pow, hb, map_pow]
  · intro i
    rw [RingHom.comp_apply, he, hy]
  · rintro h' ⟨hf, he'⟩
    refine hx.spans.ringHom_ext ?_ (fun i => (he' i).trans (he i).symm)
    intro a
    rw [hp a (h' a) (DFunLike.congr_fun hf a), map_pow]

end

open Ideal

section prime
variable [Fact p.Prime] [IsFrobeniusExponent R p]

lemma existsUnique_lift_nilpotent (hx : PBasis p x) (hs : (p : S) = 0)
    (g : S →+* T) (hg : Surjective g) (hker : IsNilpotent (RingHom.ker g))
    (f : R →+* T) (y : ι → S) (hy : ∀ i, g (y i) = f (x i)) :
    ∃! h : R →+* S, g.comp h = f ∧ ∀ i, h (x i) = y i := by
  obtain ⟨n, hn⟩ := hker
  have := isFrobeniusExponent_of_cast_eq_zero hs
  have := isFrobeniusExponent_pow R p n
  have := isFrobeniusExponent_pow S p n
  refine (hx.pow n).existsUnique_lift_of_frob g hg ?_ f y hy
  intro a ha
  have hm : a ^ n ∈ (RingHom.ker g) ^ n := pow_mem_pow ha n
  rw [hn] at hm
  exact pow_eq_zero_of_le (Nat.lt_pow_self (Fact.out : 1 < p)).le hm

lemma existsUnique_lift (hx : PBasis p x) (hs : (p : S) = 0)
    (g : S →+* T) (hg : Surjective g) [IsAdicComplete (RingHom.ker g) S]
    (f : R →+* T) (y : ι → S) (hy : ∀ i, g (y i) = f (x i)) :
    ∃! h : R →+* S, g.comp h = f ∧ ∀ i, h (x i) = y i := by
  have := isFrobeniusExponent_of_cast_eq_zero hs
  let I := RingHom.ker g
  have aux (n : ℕ) : ∃ h : R →+* S ⧸ I ^ n,
      (∀ a b, g b = f a → h (a ^ (p ^ n)) = Ideal.Quotient.mk _ (b ^ (p ^ n))) ∧
      ∀ i, h (x i) = Ideal.Quotient.mk _ (y i) := by
    have := isFrobeniusExponent_pow R p n
    have := isFrobeniusExponent_pow S p n
    refine (hx.pow n).exists_ringHom_rel g hg (Ideal.Quotient.mk _) ?_ f y hy
    intro a ha
    exact Ideal.Quotient.eq_zero_iff_mem.mpr <|
      Ideal.pow_le_pow_right (Nat.lt_pow_self (Fact.out : 1 < p)).le (pow_mem_pow ha _)
  choose h hp he using aux
  have compat {m n : ℕ} (hmn : m ≤ n) :
      (Ideal.Quotient.factorPow I hmn).comp (h n) = h m := by
    apply (hx.pow n).spans.ringHom_ext
    · intro a
      obtain ⟨b, hb⟩ := hg (f a)
      have ha : h m (a ^ (p ^ n)) = Ideal.Quotient.mk _ (b ^ (p ^ n)) := by
        rw [show p ^ n = p ^ m * p ^ (n - m) by rw [← pow_add, Nat.add_sub_of_le hmn],
          pow_mul, pow_mul, map_pow, hp m a b hb, ← map_pow]
      rw [RingHom.comp_apply, hp n a b hb, ha]
      rfl
    · intro i
      rw [RingHom.comp_apply, he, he]
      rfl
  let H := IsAdicComplete.liftRingHom I h compat
  have mk_H (n : ℕ) (a : R) : Ideal.Quotient.mk (I ^ n) (H a) = h n a :=
    IsAdicComplete.mk_liftRingHom I h compat n a
  have HE : (fun i => H (x i)) = y := IsHausdorff.funext' I (fun n i => by rw [mk_H, he])
  refine ⟨H, ⟨(hx.pow 1).spans.ringHom_ext ?_ ?_, congrFun HE⟩, ?_⟩
  · intro a
    obtain ⟨b, hb⟩ := hg (f a)
    have hm := Ideal.Quotient.eq.mp ((mk_H 1 _).trans (hp 1 a b hb))
    rw [pow_one I] at hm
    rw [RingHom.comp_apply, map_pow f, ← hb, ← map_pow g, ← sub_eq_zero, ← map_sub]
    exact hm
  · intro i
    rw [RingHom.comp_apply, show H (x i) = y i from congrFun HE i, hy]
  · rintro H' ⟨hf, he'⟩
    apply IsAdicComplete.eq_liftRingHom
    intro n
    apply (hx.pow n).spans.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, hp n a (H' a) (DFunLike.congr_fun hf a), map_pow H']
    · intro i
      rw [RingHom.comp_apply, he', he]

lemma existsUnique_lift_quotient (hx : PBasis p x) (hs : (p : S) = 0)
    (I : Ideal S) [IsAdicComplete I S]
    (f : R →+* S ⧸ I) (y : ι → S) (hy : ∀ i, Ideal.Quotient.mk I (y i) = f (x i)) :
    ∃! h : R →+* S, (Ideal.Quotient.mk I).comp h = f ∧ ∀ i, h (x i) = y i := by
  have : IsAdicComplete (RingHom.ker (Ideal.Quotient.mk I)) S := by
    rw [Ideal.mk_ker]; infer_instance
  exact hx.existsUnique_lift hs _ Ideal.Quotient.mk_surjective f y hy

end prime

end PBasis

namespace PSpans

open Ideal

lemma agree_pow [NeZero p] [IsFrobeniusExponent S p] (hx : PSpans p x) (I : Ideal S)
    {f g : R →+* S} (hI : ∀ a, f a - g a ∈ I) (he : ∀ i, f (x i) - g (x i) ∈ I ^ p) :
    ∀ a, f a - g a ∈ I ^ p := by
  have h : (Ideal.Quotient.mk (I ^ p)).comp f = (Ideal.Quotient.mk (I ^ p)).comp g := by
    refine hx.ringHom_ext ?_ (fun i => Ideal.Quotient.eq.mpr (he i))
    intro a
    rw [RingHom.comp_apply, RingHom.comp_apply, Ideal.Quotient.eq, map_pow, map_pow]
    exact map_sub (frobeniusPower S p) (f a) (g a) ▸ pow_mem_pow (hI a) _
  exact fun a => Ideal.Quotient.eq.mp (DFunLike.congr_fun h a)

lemma eq_of_agree [Fact (1 < p)] [IsFrobeniusExponent R p] [IsFrobeniusExponent S p] (hx : PSpans p x)
    (I : Ideal S) [IsHausdorff I S] {f g : R →+* S} (hI : ∀ a, f a - g a ∈ I)
    (he : ∀ i, f (x i) = g (x i)) :
    f = g := by
  apply DFunLike.coe_injective
  apply IsHausdorff.funext' I
  intro n a
  rw [Ideal.Quotient.eq]
  apply Ideal.pow_le_pow_right (Nat.lt_pow_self (n := n) (Fact.out : 1 < p)).le
  have := isFrobeniusExponent_pow S p n
  exact (hx.pow n).agree_pow I hI (fun i => by rw [he, sub_self]; exact zero_mem _) a

universe v

lemma exists_finite_agree (hx : PSpans p x) (r : R) :
    ∃ s : Finset ι, ∀ {A : Type v} [CommRing A] (f g : R →+* A),
      (∀ a, f (a ^ p) = g (a ^ p)) → (∀ i ∈ s, f (x i) = g (x i)) → f r = g r := by
  classical
  induction r using hx.induction with
  | zero => exact ⟨∅, by intros; rw [map_zero, map_zero]⟩
  | add a b ia ib =>
    obtain ⟨s, hs⟩ := ia
    obtain ⟨t, ht⟩ := ib
    refine ⟨s ∪ t, ?_⟩
    intro A _ f g hp he
    rw [map_add, map_add, hs f g hp (fun i hi => he i (Finset.mem_union_left t hi)),
      ht f g hp (fun i hi => he i (Finset.mem_union_right s hi))]
  | monomial e a =>
    refine ⟨e.val.support, ?_⟩
    intro A _ f g hp he
    rw [map_mul, map_mul, hp, PBasis.map_powMonomial, PBasis.map_powMonomial]
    exact congrArg _ (PBasis.powMonomial_congr he)

end PSpans

end OAI.RingTheory.Frobenius
end


-- === MODULE OAI.RingTheory.Frobenius.KahlerBasis ===
section

noncomputable section

namespace OAI.RingTheory.Frobenius

section

open Function KaehlerDifferential
open PBasis

variable {R : Type*} [CommRing R] {p : ℕ} {ι : Type*} {x : ι → R}

section
variable {M : Type*} [AddCommGroup M] [Module R M]

lemma derivation_ppow (p : ℕ) [CharP R p] (d : Derivation ℤ R M) (r : R) :
    d (r ^ p) = 0 := by
  rw [d.leibniz_pow, ← Nat.cast_smul_eq_nsmul R, CharP.cast_eq_zero R p, zero_smul]

variable [CharP R p]

lemma PSpans.derivation_mem (hx : PSpans p x)
    (d : Derivation ℤ R M) (N : Submodule R M) (hN : ∀ i, d (x i) ∈ N)
    (r : R) : d r ∈ N := by
  induction r using hx.induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add a b ia ib => rw [map_add]; exact add_mem ia ib
  | monomial e a =>
    rw [d.leibniz, derivation_ppow, smul_zero, add_zero]
    apply N.smul_mem
    unfold PBasis.powMonomial Finsupp.prod
    generalize e.val.support = s
    classical
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty, d.map_one_eq_zero]; exact zero_mem _
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, d.leibniz, d.leibniz_pow]
      exact add_mem (N.smul_mem _ ih)
        (N.smul_mem _ (nsmul_mem (N.smul_mem _ (hN i)) _))

lemma PSpans.derivation_ext (hx : PSpans p x)
    {d d' : Derivation ℤ R M} (h : ∀ i, d (x i) = d' (x i)) : d = d' := by
  rw [← sub_eq_zero]
  ext r
  exact hx.derivation_mem _ ⊥ (fun i => sub_eq_zero.mpr (h i)) r

lemma PSpans.span_differentials (hx : PSpans p x) :
    Submodule.span R (Set.range (fun i => D ℤ R (x i))) = ⊤ := by
  apply top_unique
  rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
  rintro _ ⟨r, rfl⟩
  apply hx.derivation_mem
  exact fun i => Submodule.subset_span ⟨i, rfl⟩

end

namespace PBasis

variable [Fact p.Prime] [CharP R p]

open TrivSqZeroExt in
private lemma exists_derivation_self (hx : PBasis p x) (y : ι → R) :
    ∃ d : Derivation ℤ R R, ∀ i, d (x i) = y i := by
  let g := (fstHom ℤ R R).toRingHom
  have hg : Surjective g := fun r => ⟨inl r, rfl⟩
  have hker (a : TrivSqZeroExt R R) (ha : g a = 0) : a ^ p = 0 := by
    apply pow_eq_zero_of_le (Fact.out : 1 < p)
    change a.fst = 0 at ha
    ext <;> simp [pow_two, ha]
  have : IsFrobeniusExponent (TrivSqZeroExt R R) p :=
    isFrobeniusExponent_of_cast_eq_zero (by
      rw [← map_natCast (algebraMap R (TrivSqZeroExt R R)), CharP.cast_eq_zero R p, map_zero])
  let z (i : ι) : TrivSqZeroExt R R := inl (x i) + inr (y i)
  have hz (i) : g (z i) = RingHom.id R (x i) := by
    change (z i).fst = x i
    simp [z]
  obtain ⟨f, hf, he⟩ := (hx.existsUnique_lift_of_frob g hg hker _ z hz).exists
  have hf' (r : R) : (f r).fst = r := DFunLike.congr_fun hf r
  let d : R →+ R := AddMonoidHom.mk' (fun r => (f r).snd) (by
    intros; rw [map_add, snd_add])
  refine ⟨Derivation.mk' d.toIntLinearMap ?_, ?_⟩
  · intro a b
    change (f (a * b)).snd = a * (f b).snd + b * (f a).snd
    rw [map_mul, snd_mul, hf', hf', mul_comm b]
    rfl
  · intro i
    change (f (x i)).snd = y i
    rw [he]
    simp [z]

lemma linearIndependent_differentials (hx : PBasis p x) :
    LinearIndependent R (fun i => D ℤ R (x i)) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc j hj
  obtain ⟨d, hd⟩ := hx.exists_derivation_self (fun i => if j = i then 1 else 0)
  replace hc := congrArg d.liftKaehlerDifferential hc
  simp only [map_sum, map_smul, map_zero, Derivation.liftKaehlerDifferential_comp_D,
    hd, smul_eq_mul] at hc
  rw [Finset.sum_eq_single_of_mem j hj, if_pos rfl, mul_one] at hc
  · exact hc
  · intro i _ h
    rw [if_neg (Ne.symm h), mul_zero]

public def kaehlerBasis (hx : PBasis p x) : Module.Basis ι R Ω[R⁄ℤ] :=
  Module.Basis.mk hx.linearIndependent_differentials hx.spans.span_differentials.ge

lemma kaehlerBasis_apply (hx : PBasis p x) (i : ι) :
    hx.kaehlerBasis i = D ℤ R (x i) :=
  Module.Basis.mk_apply ..

section
variable {M : Type*} [AddCommGroup M] [Module R M]

public def derivation (hx : PBasis p x) (y : ι → M) : Derivation ℤ R M :=
  (hx.kaehlerBasis.constr R y).compDer (D ℤ R)

lemma derivation_self (hx : PBasis p x) (y : ι → M) (i : ι) :
    hx.derivation y (x i) = y i := by
  change hx.kaehlerBasis.constr R y (D ℤ R (x i)) = _
  rw [← hx.kaehlerBasis_apply, Module.Basis.constr_basis]

lemma existsUnique_derivation (hx : PBasis p x) (y : ι → M) :
    ∃! d : Derivation ℤ R M, ∀ i, d (x i) = y i :=
  ⟨_, hx.derivation_self y, fun _ h =>
    hx.spans.derivation_ext (fun i => (h i).trans (hx.derivation_self y i).symm)⟩

end

public def gradient (hx : PBasis p x) : Derivation ℤ R (ι →₀ R) :=
  hx.kaehlerBasis.repr.toLinearMap.compDer (D ℤ R)

lemma repr_D (hx : PBasis p x) (a : R) :
    hx.kaehlerBasis.repr (D ℤ R a) = hx.gradient a := rfl

lemma gradient_self (hx : PBasis p x) (i : ι) :
    hx.gradient (x i) = Finsupp.single i 1 := by
  rw [← hx.repr_D, ← hx.kaehlerBasis_apply, Module.Basis.repr_self]

public def partialDeriv (hx : PBasis p x) (i : ι) : Derivation ℤ R R :=
  (hx.kaehlerBasis.coord i).compDer (D ℤ R)

lemma gradient_apply (hx : PBasis p x) (a : R) (i : ι) :
    hx.gradient a i = hx.partialDeriv i a := rfl

lemma partialDeriv_self [DecidableEq ι] (hx : PBasis p x) (i j : ι) :
    hx.partialDeriv i (x j) = if i = j then 1 else 0 := by
  rw [← gradient_apply, gradient_self, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

@[simp] lemma partialDeriv_self_same (hx : PBasis p x) (i : ι) :
    hx.partialDeriv i (x i) = 1 := by
  classical
  rw [partialDeriv_self, if_pos rfl]

lemma partialDeriv_self_of_ne (hx : PBasis p x) {i j : ι} (h : i ≠ j) :
    hx.partialDeriv i (x j) = 0 := by
  classical
  rw [partialDeriv_self, if_neg h]

lemma finite_partialDeriv (hx : PBasis p x) (a : R) :
    Set.Finite {i : ι | hx.partialDeriv i a ≠ 0} :=
  (hx.gradient a).support.finite_toSet.subset (fun _ h => Finsupp.mem_support_iff.mpr h)

section
variable {M : Type*} [AddCommGroup M] [Module R M]

lemma derivation_eq_finsuppSum (hx : PBasis p x) (d : Derivation ℤ R M) (a : R) :
    d a = (hx.gradient a).sum (fun i r => r • d (x i)) := by
  have h := congrArg d.liftKaehlerDifferential (hx.kaehlerBasis.linearCombination_repr (D ℤ R a))
  rw [repr_D, Finsupp.linearCombination_apply, map_finsuppSum] at h
  simp only [map_smul, kaehlerBasis_apply, Derivation.liftKaehlerDifferential_comp_D] at h
  exact h.symm

lemma derivation_eq_sum (hx : PBasis p x) (d : Derivation ℤ R M) (a : R) :
    d a = ∑ i ∈ (hx.gradient a).support, hx.partialDeriv i a • d (x i) :=
  hx.derivation_eq_finsuppSum d a

lemma derivation_eq_sum_of_support (hx : PBasis p x) (d : Derivation ℤ R M)
    (a : R) (s : Finset ι) (hs : ∀ i, i ∉ s → hx.partialDeriv i a • d (x i) = 0) :
    d a = ∑ i ∈ s, hx.partialDeriv i a • d (x i) := by
  classical
  refine (hx.derivation_eq_sum d a).trans ?_
  rw [← Finset.sum_subset (Finset.inter_subset_left (s₂ := s)),
    Finset.sum_subset Finset.inter_subset_right]
  · intro i hi h
    have hzero : hx.partialDeriv i a = 0 := Finsupp.notMem_support_iff.mp
      (fun him => h (Finset.mem_inter.mpr ⟨him, hi⟩))
    rw [hzero, zero_smul]
  · exact fun i hi h => hs i (fun him => h (Finset.mem_inter.mpr ⟨hi, him⟩))

end

section
variable {S : Type*} [CommRing S]

lemma derivation_map (hx : PBasis p x) {M : Type*} [AddCommGroup M] [Module S M]
    {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (f : F) (d : Derivation ℤ S M) (a : R) :
    d (f a) = ∑ i ∈ (hx.gradient a).support, f (hx.partialDeriv i a) • d (f (x i)) := by
  let : Module R M := Module.compHom M (f : R →+* S)
  let d' : Derivation ℤ R M :=
    Derivation.mk' (d.toLinearMap.comp (f : R →+* S).toAddMonoidHom.toIntLinearMap)
      (fun r s => show d (f (r * s)) = f r • d (f s) + f s • d (f r) by rw [map_mul, d.leibniz])
  exact hx.derivation_eq_sum d' a

lemma map_partialDeriv [CharP S p] {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (hx : PBasis p x) (f : F) (hy : PBasis p (fun i => f (x i))) (i : ι) (a : R) :
    f (hx.partialDeriv i a) = hy.partialDeriv i (f a) := by
  rw [hx.derivation_map f, Finset.sum_eq_single i]
  · rw [hy.partialDeriv_self_same, smul_eq_mul, mul_one]
  · intro j _ h
    rw [hy.partialDeriv_self_of_ne (Ne.symm h), smul_zero]
  · intro hi
    rw [← hx.gradient_apply, Finsupp.notMem_support_iff.mp hi, map_zero, zero_smul]

end

end PBasis

end

section

open Function

variable {R S : Type*} [CommRing R] [CommRing S]

variable {p : ℕ} [CharP R p] {ι : Type*} {x : ι → R}

lemma PSpans.evals_injective (hx : PSpans p x) (f : R →+* S) :
    Injective (AbsoluteDerivation.evals f x) := by
  let := f.toAlgebra
  intro d d' h
  have : AbsoluteDerivation.asDerivation d = AbsoluteDerivation.asDerivation d' :=
    hx.derivation_ext (fun i => congrFun h i)
  have he := DFunLike.congr_fun this
  exact AbsoluteDerivation.ext he

namespace PBasis

variable [Fact p.Prime]

lemma evals_bijective (hx : PBasis p x) (f : R →+* S) :
    Bijective (AbsoluteDerivation.evals f x) := by
  let := f.toAlgebra
  refine ⟨hx.spans.evals_injective f, fun y => ?_⟩
  let d := hx.derivation y
  exact ⟨⟨d, map_add d, fun a b => by rw [d.leibniz, mul_comm (d a)]; rfl⟩,
    funext (hx.derivation_self y)⟩

variable {f : R →+* S}

lemma deriv_eq_sum (hx : PBasis p x) (d : AbsoluteDerivation f) (a : R) :
    d a = ∑ i ∈ (hx.gradient a).support, f (hx.partialDeriv i a) * d (x i) := by
  let := f.toAlgebra
  exact hx.derivation_eq_sum (AbsoluteDerivation.asDerivation d) a

lemma deriv_eq_sum_of_support (hx : PBasis p x) (d : AbsoluteDerivation f)
    (a : R) (s : Finset ι) (hs : ∀ i, i ∉ s → f (hx.partialDeriv i a) * d (x i) = 0) :
    d a = ∑ i ∈ s, f (hx.partialDeriv i a) * d (x i) := by
  let := f.toAlgebra
  exact hx.derivation_eq_sum_of_support (AbsoluteDerivation.asDerivation d) a s hs

public def absolutePartial (hx : PBasis p x) (i : ι) : AbsoluteDerivation (.id R) :=
  AbsoluteDerivation.ofDerivation (hx.partialDeriv i)

lemma absolutePartial_apply (hx : PBasis p x) (i : ι) (a : R) :
    hx.absolutePartial i a = hx.partialDeriv i a := rfl

end PBasis

end

end OAI.RingTheory.Frobenius
end


-- === MODULE OAI.RingTheory.PowerSeries.Jet ===
section

noncomputable section

namespace OAI.RingTheory.PowerSeries

open MvPowerSeries

variable (σ A : Type*) [CommRing A]

public def jetIdeal (n : ℕ) : Ideal (MvPowerSeries σ A) where
  carrier := { f | ↑(n + 1 : ℕ) ≤ f.order }
  zero_mem' := by simp
  add_mem' hf hg := (le_min hf hg).trans min_order_le_add
  smul_mem' _ _ hf := hf.trans (le_add_self.trans le_order_mul)

public abbrev Jet (n : ℕ) := MvPowerSeries σ A ⧸ jetIdeal σ A n

variable {σ A} {n m : ℕ}

theorem mem_jetIdeal_iff {f : MvPowerSeries σ A} :
    f ∈ jetIdeal σ A n ↔ ↑(n + 1 : ℕ) ≤ f.order := Iff.rfl

public def jet (n : ℕ) : MvPowerSeries σ A →+* Jet σ A n := Ideal.Quotient.mk _

theorem jet_surjective (n : ℕ) :
    Function.Surjective (jet (σ := σ) (A := A) n) :=
  Ideal.Quotient.mk_surjective

theorem jet_eq_iff {f g : MvPowerSeries σ A} :
    jet n f = jet n g ↔ ∀ d, d.degree ≤ n → coeff d f = coeff d g := by
  rw [jet, Ideal.Quotient.eq, mem_jetIdeal_iff]
  constructor
  · intro h d hd
    have hd' : (d.degree : ℕ∞) < ↑(n + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_of_le hd
    exact sub_eq_zero.mp (by rw [← map_sub]; exact coeff_of_lt_order (hd'.trans_le h))
  · intro h
    refine nat_le_order ?_
    intro d hd
    rw [map_sub, h d (Nat.le_of_lt_succ hd), sub_self]

theorem jet_eq_zero_iff {f : MvPowerSeries σ A} :
    jet n f = 0 ↔ f ∈ jetIdeal σ A n :=
  Ideal.Quotient.eq_zero_iff_mem

theorem jet_zero_eq_iff {f g : MvPowerSeries σ A} :
    jet 0 f = jet 0 g ↔ constantCoeff f = constantCoeff g := by
  simp [jet_eq_iff, Finsupp.degree_eq_zero_iff]

theorem jetIdeal_anti (h : m ≤ n) : jetIdeal σ A n ≤ jetIdeal σ A m := by
  intro f hf
  rw [mem_jetIdeal_iff] at *
  exact le_trans (by exact_mod_cast Nat.succ_le_succ h) hf

public def jetCut (h : m ≤ n) : Jet σ A n →+* Jet σ A m :=
  Ideal.Quotient.factor (jetIdeal_anti h)

theorem jetCut_jet (h : m ≤ n) (f : MvPowerSeries σ A) :
    jetCut h (jet n f) = jet m f :=
  Ideal.Quotient.factor_mk _ _

theorem jetCut_surjective (h : m ≤ n) :
    Function.Surjective (jetCut (σ := σ) (A := A) h) := by
  intro x
  obtain ⟨f, rfl⟩ := jet_surjective m x
  exact ⟨_, jetCut_jet h f⟩

theorem jetCut_self (x : Jet σ A n) : jetCut le_rfl x = x := by
  obtain ⟨f, rfl⟩ := jet_surjective n x
  exact jetCut_jet ..

theorem jetCut_trans {i : ℕ} (h : i ≤ m) (h' : m ≤ n) (x : Jet σ A n) :
    jetCut h (jetCut h' x) = jetCut (h.trans h') x := by
  obtain ⟨f, rfl⟩ := jet_surjective n x
  rw [jetCut_jet, jetCut_jet, jetCut_jet]

theorem jetCut_succ_mul {x y : Jet σ A (n + 1)}
    (hx : jetCut (Nat.le_succ n) x = 0) (hy : jetCut (Nat.le_succ n) y = 0) :
    x * y = 0 := by
  obtain ⟨f, rfl⟩ := jet_surjective _ x
  obtain ⟨g, rfl⟩ := jet_surjective _ y
  rw [jetCut_jet, jet_eq_zero_iff, mem_jetIdeal_iff] at hx hy
  rw [← map_mul, jet_eq_zero_iff, mem_jetIdeal_iff]
  refine le_trans ?_ ((add_le_add hx hy).trans le_order_mul)
  exact_mod_cast show n + 1 + 1 ≤ (n + 1) + (n + 1) by omega

theorem jetCut_succ_pow {p : ℕ} (hp : 2 ≤ p) (x : Jet σ A (n + 1))
    (hx : jetCut (Nat.le_succ n) x = 0) :
    x ^ p = 0 :=
  pow_eq_zero_of_le hp (by rw [pow_two]; exact jetCut_succ_mul hx hx)

theorem jet_ext {f g : MvPowerSeries σ A} (h : ∀ n, jet n f = jet n g) :
    f = g :=
  MvPowerSeries.ext fun d ↦ jet_eq_iff.mp (h d.degree) d le_rfl

theorem exists_jet (x : ∀ n, Jet σ A n)
    (hx : ∀ n, jetCut (Nat.le_succ n) (x (n + 1)) = x n) :
    ∃ f, ∀ n, jet n f = x n := by
  have hx' (i j : ℕ) (h : i ≤ j) : jetCut h (x j) = x i := by
    induction j, h using Nat.le_induction with
    | base => exact jetCut_self _
    | succ j hij ih =>
      rw [← jetCut_trans hij (Nat.le_succ j), hx, ih]
  choose g hg using fun n ↦ jet_surjective n (x n)
  let f : MvPowerSeries σ A := fun d ↦ coeff d (g d.degree)
  refine ⟨f, ?_⟩
  intro n
  rw [← hg n, jet_eq_iff]
  intro d hd
  have e := (hx' _ _ hd).symm
  rw [← hg d.degree, ← hg n, jetCut_jet] at e
  exact jet_eq_iff.mp e d le_rfl

theorem exists_jet_ringHom {R : Type*} [CommRing R] (x : ∀ n, R →+* Jet σ A n)
    (hx : ∀ n, (jetCut (Nat.le_succ n)).comp (x (n + 1)) = x n) :
    ∃ f : R →+* MvPowerSeries σ A, ∀ n a, jet n (f a) = x n a := by
  choose f hf using fun a ↦ exists_jet (fun n ↦ x n a)
    (fun n ↦ DFunLike.congr_fun (hx n) a)
  refine ⟨{ toFun := f, map_zero' := ?_, map_add' := ?_,
            map_one' := ?_, map_mul' := ?_ }, fun n a ↦ hf a n⟩
  all_goals first | apply jet_ext | intro a b; apply jet_ext
  all_goals intro n; simp [hf]

end OAI.RingTheory.PowerSeries
end


-- === MODULE OAI.RingTheory.Frobenius.SeriesLift ===
section

section
noncomputable section

namespace OAI.RingTheory.Frobenius

section Dependence

universe v

variable {p : ℕ} {ι R S : Type*} [CommRing R] [CommRing S] {x : ι → R}
open OAI.RingTheory.Frobenius.PBasis Finset

namespace PSpans

variable [Fact p.Prime] [CharP R p] (hx : PSpans p x)

open scoped Classical in

public def coordinates (r : R) (n : ℕ) : Finset ι :=
  (hx.pow n r).choose.support.biUnion fun e => e.val.support

theorem eq_of_coordinates (r : R) (n : ℕ) (f g : R →+* S)
    (hh : ∀ a, f (a ^ (p ^ n)) = g (a ^ (p ^ n)))
    (he : ∀ i ∈ hx.coordinates r n, f (x i) = g (x i)) :
    f r = g r := by
  classical
  let c := (hx.pow n r).choose
  have repr : PBasis.pExpansion _ x c = r := (hx.pow n r).choose_spec
  rw [← repr]
  simp only [PBasis.pExpansion, map_finsuppSum]
  refine sum_congr rfl fun e hec => ?_
  beta_reduce
  rw [map_mul, map_mul, hh, PBasis.map_powMonomial, PBasis.map_powMonomial]
  exact congrArg _ (PBasis.powMonomial_congr fun i hi => he i (mem_biUnion.mpr ⟨e, hec, hi⟩))

theorem sub_mem_of_coordinates (r : R) (n : ℕ) (f g : R →+* S) (I : Ideal S)
    (h : ∀ a, (f a - g a) ^ (p ^ n) ∈ I)
    (he : ∀ i ∈ hx.coordinates r n, f (x i) - g (x i) ∈ I) :
    f r - g r ∈ I := by
  cases subsingleton_or_nontrivial S
  · rw [Subsingleton.elim (f r - g r) 0]
    exact zero_mem _
  have : CharP S p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    (by rw [← map_natCast f, CharP.cast_eq_zero, map_zero])
  let q := Ideal.Quotient.mk I
  refine Ideal.Quotient.eq.mp
    (hx.eq_of_coordinates r n (q.comp f) (q.comp g) ?_ fun i hi => Ideal.Quotient.eq.mpr (he i hi))
  intro a
  rw [RingHom.comp_apply, RingHom.comp_apply, map_pow f, map_pow g]
  apply Ideal.Quotient.eq.mpr
  rw [← sub_pow_char_pow]
  exact h a

theorem sub_mem_pow_of_coordinates (r : R) (n : ℕ) (f g : R →+* S) (I : Ideal S)
    (h : ∀ a, f a - g a ∈ I)
    (he : ∀ i ∈ hx.coordinates r n, f (x i) - g (x i) ∈ I ^ n) :
    f r - g r ∈ I ^ n :=
  hx.sub_mem_of_coordinates r n f g (I ^ n)
    (fun a => Ideal.pow_le_pow_right (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
      (Ideal.pow_mem_pow (h a) _))
    he

end PSpans

namespace PBasis

variable [Fact p.Prime] [CharP R p]

theorem exists_finite_coordinates (hx : PBasis p x) (r : R) (n : ℕ) :
    ∃ s : Finset ι, ∀ (S : Type v) [CommRing S] (f g : R →+* S) (I : Ideal S),
      (∀ a, f a - g a ∈ I) →
      (∀ i ∈ s, f (x i) - g (x i) ∈ I ^ n) →
      f r - g r ∈ I ^ n :=
  ⟨_, fun _ _ => hx.spans.sub_mem_pow_of_coordinates r n⟩

theorem exists_finite_coordinates_of_nilpotent (hx : PBasis p x) (r : R) (n : ℕ) :
    ∃ s : Finset ι, ∀ (S : Type v) [CommRing S] (f g : R →+* S) (I : Ideal S),
      I ^ n = ⊥ →
      (∀ a, f a - g a ∈ I) →
      (∀ i ∈ s, f (x i) = g (x i)) →
      f r = g r := by
  obtain ⟨s, hs⟩ := exists_finite_coordinates.{v} hx r n
  refine ⟨s, fun S _ f g I hI h => ?_⟩
  simpa only [hI, Ideal.mem_bot, sub_eq_zero] using hs S f g I h

end PBasis

end Dependence

section Lifting

variable {p : ℕ} {ι R A : Type*} [CommRing R] [CommRing A]
variable [Fact p.Prime] [CharP R p] {x : ι → R}

section Mv

open _root_.MvPowerSeries

variable {σ : Type*}

theorem PSpans.mvSeries_coeff_eq_of_coordinates (hx : PSpans p x)
    {f g : R →+* MvPowerSeries σ A} (hc : ∀ r, constantCoeff (f r) = constantCoeff (g r))
    (n : ℕ) (r : R) (he : ∀ i ∈ hx.coordinates r n, ∀ d, d.degree ≤ n →
      coeff d (f (x i)) = coeff d (g (x i))) :
    ∀ d, d.degree ≤ n → coeff d (f r) = coeff d (g r) := by
  rw [← PowerSeries.jet_eq_iff, PowerSeries.jet, Ideal.Quotient.eq]
  refine hx.sub_mem_of_coordinates r n f g _ ?_ fun i hi =>
    Ideal.Quotient.eq.mp (PowerSeries.jet_eq_iff.mpr (he i hi))
  intro a
  rw [PowerSeries.mem_jetIdeal_iff]
  exact le_trans
    (Nat.cast_le.mpr (Nat.lt_pow_self (Fact.out : 1 < p)))
    (le_order_pow_of_constantCoeff_eq_zero _ (by rw [map_sub, hc, sub_self]))

theorem PSpans.mvSeries_coeff_ext (hx : PSpans p x)
    {f g : R →+* MvPowerSeries σ A} (hc : ∀ r, constantCoeff (f r) = constantCoeff (g r))
    (n : ℕ) (he : ∀ i d, d.degree ≤ n → coeff d (f (x i)) = coeff d (g (x i))) :
    ∀ r d, d.degree ≤ n → coeff d (f r) = coeff d (g r) := by
  exact fun r => hx.mvSeries_coeff_eq_of_coordinates hc n r fun i _ => he i

theorem PSpans.mvSeries_ext (hx : PSpans p x)
    {f g : R →+* MvPowerSeries σ A} (hc : ∀ r, constantCoeff (f r) = constantCoeff (g r))
    (he : ∀ i, f (x i) = g (x i)) : f = g := by
  ext r d
  exact hx.mvSeries_coeff_ext hc d.degree (by intros; rw [he]) r d le_rfl

section

variable (hx : PBasis p x) (f : R →+* A) (y : ι → MvPowerSeries σ A)
  (hy : ∀ i, constantCoeff (y i) = f (x i))

include hx hy in

theorem PBasis.existsUnique_mvSeriesLift :
    ∃! g : R →+* MvPowerSeries σ A, (∀ r, constantCoeff (g r) = f r) ∧ ∀ i, g (x i) = y i := by
  let D (n : ℕ) := { g : R →+* PowerSeries.Jet σ A n // ∀ i, g (x i) = PowerSeries.jet n (y i) }
  let base (n : ℕ) : R →+* PowerSeries.Jet σ A n := (PowerSeries.jet n).comp (C.comp f)
  let g₀ : D 0 :=
    ⟨base 0, fun i ↦ PowerSeries.jet_zero_eq_iff.mpr
      (by rw [RingHom.comp_apply, constantCoeff_C, hy])⟩
  have step (n : ℕ) (g : D n) :
      ∃ g' : D (n + 1), (PowerSeries.jetCut (Nat.le_succ n)).comp g'.val = g.val := by
    have hchar : (p : PowerSeries.Jet σ A (n + 1)) = 0 := by
      rw [← map_natCast (base _), CharP.cast_eq_zero, map_zero]
    have := isFrobeniusExponent_of_cast_eq_zero hchar
    obtain ⟨g', ⟨hc, he⟩, -⟩ := hx.existsUnique_lift_of_frob
      (PowerSeries.jetCut (σ := σ) (A := A) (Nat.le_succ n))
      (PowerSeries.jetCut_surjective (σ := σ) (A := A) (Nat.le_succ n))
      (PowerSeries.jetCut_succ_pow (σ := σ) (A := A) (n := n) (Fact.out : 1 < p)) g.val
      (fun i ↦ PowerSeries.jet (n + 1) (y i)) (fun i ↦ by rw [PowerSeries.jetCut_jet, g.property])
    exact ⟨⟨g', he⟩, hc⟩
  choose s hs using step
  let seq (n : ℕ) : D n := Nat.rec g₀ s n
  obtain ⟨g, hg⟩ := PowerSeries.exists_jet_ringHom (fun n ↦ (seq n).val) (fun n ↦ hs n _)
  have hc (r : R) : constantCoeff (g r) = f r := by
    rw [← constantCoeff_C (σ := σ) (f r), ← PowerSeries.jet_zero_eq_iff]
    exact hg 0 r
  have he (i : ι) : g (x i) = y i :=
    PowerSeries.jet_ext (fun n ↦ (hg n _).trans ((seq n).property i))
  refine ⟨g, ⟨hc, he⟩, ?_⟩
  rintro g' ⟨hc', he'⟩
  exact hx.spans.mvSeries_ext
    (fun r ↦ (hc' r).trans (hc r).symm) (fun i ↦ (he' i).trans (he i).symm)

public noncomputable def PBasis.mvSeriesLift : R →+* MvPowerSeries σ A :=
  (hx.existsUnique_mvSeriesLift f y hy).exists.choose

theorem PBasis.constantCoeff_mvSeriesLift (r : R) :
    constantCoeff (hx.mvSeriesLift f y hy r) = f r :=
  (hx.existsUnique_mvSeriesLift f y hy).exists.choose_spec.1 r

theorem PBasis.mvSeriesLift_x (i : ι) :
    hx.mvSeriesLift f y hy (x i) = y i :=
  (hx.existsUnique_mvSeriesLift f y hy).exists.choose_spec.2 i

end

variable (hx : PBasis p x)

public noncomputable def PBasis.taylor : R →+* MvPowerSeries ι R :=
  hx.mvSeriesLift (RingHom.id _) (fun i => C (x i) + X i) (by simp)

theorem PBasis.constantCoeff_taylor (r : R) :
    constantCoeff (hx.taylor r) = r :=
  hx.constantCoeff_mvSeriesLift _ _ _ _

theorem PBasis.taylor_x (i : ι) :
    hx.taylor (x i) = C (x i) + X i :=
  hx.mvSeriesLift_x _ _ _ _

end Mv

open _root_.PowerSeries

theorem PSpans.series_coeff_ext (hx : PSpans p x)
    {f g : R →+* PowerSeries A} (hc : ∀ r, constantCoeff (f r) = constantCoeff (g r))
    (n : ℕ) (he : ∀ i d, d ≤ n → coeff d (f (x i)) = coeff d (g (x i))) :
    ∀ r d, d ≤ n → coeff d (f r) = coeff d (g r) := by
  intro r d hd
  refine hx.mvSeries_coeff_ext (σ := Unit) (f := f) (g := g) hc n ?_ r (Finsupp.single () d)
    (by simpa)
  intro i e
  rw [Finsupp.unique_single e]
  intro he'
  exact he i (e default) (by simpa using he')

theorem PSpans.series_ext (hx : PSpans p x)
    {f g : R →+* PowerSeries A} (hc : ∀ r, constantCoeff (f r) = constantCoeff (g r))
    (he : ∀ i, f (x i) = g (x i)) : f = g :=
  hx.mvSeries_ext (σ := Unit) (f := f) (g := g) hc he

variable (hx : PBasis p x) (f : R →+* A) (y : ι → PowerSeries A)
  (hy : ∀ i, constantCoeff (y i) = f (x i))

include hx hy in

theorem PBasis.existsUnique_seriesLift :
    ∃! g : R →+* PowerSeries A, (∀ r, constantCoeff (g r) = f r) ∧ ∀ i, g (x i) = y i :=
  hx.existsUnique_mvSeriesLift (σ := Unit) f y hy

public noncomputable def PBasis.seriesLift : R →+* PowerSeries A :=
  hx.mvSeriesLift (σ := Unit) f y hy

theorem PBasis.constantCoeff_seriesLift (r : R) :
    constantCoeff (hx.seriesLift f y hy r) = f r :=
  hx.constantCoeff_mvSeriesLift (σ := Unit) f y hy r

theorem PBasis.seriesLift_x (i : ι) :
    hx.seriesLift f y hy (x i) = y i :=
  hx.mvSeriesLift_x (σ := Unit) f y hy i

end Lifting

section Linearization

open _root_.MvPowerSeries in
private lemma coeff_mul_vanish_left {σ A : Type*} [CommSemiring A] (f g : MvPowerSeries σ A)
    (d : σ →₀ ℕ) (h : ∀ e, e.degree < d.degree → coeff e f = 0) :
    coeff d (f * g) = coeff d f * constantCoeff g := by
  classical
  rw [coeff_mul, Finset.sum_eq_single_of_mem (d, 0) (by simp)]
  · rw [coeff_zero_eq_constantCoeff_apply]
  · rintro ⟨a, b⟩ hab hn
    have hab' : a + b = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    apply mul_eq_zero_of_left
    apply h
    rw [← hab', map_add]
    have hb : b ≠ 0 := by rintro rfl; simp at hab'; exact hn (by rw [hab'])
    exact Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff _).mp hb))

namespace PBasis

variable {p : ℕ} {ι R A : Type*} [CommRing R] [CommRing A]
variable [Fact p.Prime] [CharP R p] {x : ι → R} (hx : PBasis p x)

section Mv

variable {σ : Type*}

open _root_.MvPowerSeries

lemma diff_mvSeries_coeff (φ ψ : R →+* MvPowerSeries σ A) (d : σ →₀ ℕ)
    (hc : ∀ r, constantCoeff (φ r) = constantCoeff (ψ r))
    (he : ∀ i e, e.degree < d.degree → (MvPowerSeries.coeff) e (φ (x i)) = (MvPowerSeries.coeff) e (ψ (x i))) (r : R) :
    (MvPowerSeries.coeff) d (φ r) - (MvPowerSeries.coeff) d (ψ r) =
      ∑ i ∈ (hx.gradient r).support,
        constantCoeff (φ (hx.partialDeriv i r)) * ((MvPowerSeries.coeff) d (φ (x i)) - (MvPowerSeries.coeff) d (ψ (x i))) := by
  have h (a : R) : ∀ e, e.degree < d.degree → (MvPowerSeries.coeff) e (φ a - ψ a) = 0 := by
    intro e hed
    rw [_root_.map_sub, sub_eq_zero]
    exact hx.spans.mvSeries_coeff_ext hc e.degree
      (fun i k hk => he i k (hk.trans_lt hed)) a e le_rfl
  let : Module R A := Module.compHom A (constantCoeff.comp φ)
  let d₀ := AddMonoidHom.mk' (fun a => (MvPowerSeries.coeff) d (φ a) - (MvPowerSeries.coeff) d (ψ a)) (by
    intros
    simp only [_root_.map_add]
    rw [add_sub_add_comm])
  let D : Derivation ℤ R A := Derivation.mk' d₀.toIntLinearMap (by
    intro a b
    change (MvPowerSeries.coeff) d _ - (MvPowerSeries.coeff) d _ = constantCoeff (φ a) * ((MvPowerSeries.coeff) d _ - (MvPowerSeries.coeff) d _) +
      constantCoeff (φ b) * ((MvPowerSeries.coeff) d _ - (MvPowerSeries.coeff) d _)
    rw [map_mul φ, map_mul ψ, ← map_sub, ← map_sub, ← map_sub,
      show φ a * φ b - ψ a * ψ b = (φ b - ψ b) * φ a + (φ a - ψ a) * ψ b by
        rw [sub_mul, sub_mul, mul_comm _ (φ a), mul_comm _ (φ a), sub_add_sub_cancel],
      map_add, coeff_mul_vanish_left _ _ _ (h b), coeff_mul_vanish_left _ _ _ (h a), ← hc,
      mul_comm, mul_comm _ (constantCoeff (φ b))])
  exact hx.derivation_eq_sum D r

lemma mvSeries_coeff_single (φ : R →+* MvPowerSeries σ A) (j : σ) (r : R) :
    (MvPowerSeries.coeff) (Finsupp.single j 1) (φ r) =
      ∑ i ∈ (hx.gradient r).support,
        constantCoeff (φ (hx.partialDeriv i r)) * (MvPowerSeries.coeff) (Finsupp.single j 1) (φ (x i)) := by
  have hd : (Finsupp.single j 1 : σ →₀ ℕ) ≠ 0 := by simp
  have he (a : R) (e : σ →₀ ℕ) (he : e.degree < (Finsupp.single j 1).degree) :
      (MvPowerSeries.coeff) e (φ a) = (MvPowerSeries.coeff) e (C (constantCoeff (φ a))) := by
    simp [Finsupp.degree_eq_zero_iff] at he
    rw [he, coeff_zero_C, coeff_zero_eq_constantCoeff_apply]
  simpa only [RingHom.comp_apply, coeff_C_of_ne_zero hd, sub_zero] using
    hx.diff_mvSeries_coeff φ (C.comp (constantCoeff.comp φ)) (Finsupp.single j 1)
      (fun a => (constantCoeff_C _).symm) (fun i => he (x i)) r

lemma coeff_taylor_single (j : ι) (r : R) :
    (MvPowerSeries.coeff) (Finsupp.single j 1) (hx.taylor r) = hx.partialDeriv j r := by
  classical
  have hd : (Finsupp.single j 1 : ι →₀ ℕ) ≠ 0 := by simp
  rw [hx.mvSeries_coeff_single]
  simp_rw [constantCoeff_taylor, taylor_x, map_add, coeff_C_of_ne_zero hd, zero_add,
    coeff_X, Finsupp.single_left_inj one_ne_zero, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split
  · rfl
  · rename_i h
    exact (Finsupp.notMem_support_iff.mp h).symm

end Mv

open _root_.PowerSeries

lemma diff_series_coeff (φ ψ : R →+* PowerSeries A) (d : ℕ)
    (hc : ∀ r, constantCoeff (φ r) = constantCoeff (ψ r))
    (he : ∀ i e, e < d → (PowerSeries.coeff) e (φ (x i)) = (PowerSeries.coeff) e (ψ (x i))) (r : R) :
    (PowerSeries.coeff) d (φ r) - (PowerSeries.coeff) d (ψ r) =
      ∑ i ∈ (hx.gradient r).support,
        constantCoeff (φ (hx.partialDeriv i r)) * ((PowerSeries.coeff) d (φ (x i)) - (PowerSeries.coeff) d (ψ (x i))) := by
  refine hx.diff_mvSeries_coeff (σ := Unit) φ ψ (Finsupp.single () d) hc ?_ r
  intro i e
  rw [Finsupp.unique_single e]
  intro h
  exact he i (e default) (by simpa using h)

lemma series_coeff_one (φ : R →+* PowerSeries A) (r : R) :
    (PowerSeries.coeff) 1 (φ r) =
      ∑ i ∈ (hx.gradient r).support,
        constantCoeff (φ (hx.partialDeriv i r)) * (PowerSeries.coeff) 1 (φ (x i)) :=
  hx.mvSeries_coeff_single (σ := Unit) φ () r

lemma coeff_one_seriesLift (f : R →+* A) (y : ι → PowerSeries A)
    (hy : ∀ i, constantCoeff (y i) = f (x i)) (r : R) :
    (PowerSeries.coeff) 1 (hx.seriesLift f y hy r) =
      ∑ i ∈ (hx.gradient r).support, f (hx.partialDeriv i r) * (PowerSeries.coeff) 1 (y i) := by
  rw [hx.series_coeff_one]
  simp_rw [constantCoeff_seriesLift, seriesLift_x]

end PBasis

end Linearization

end OAI.RingTheory.Frobenius
end


-- === MODULE OAI.RingTheory.Frobenius.PowerSeries ===
section

section

namespace OAI.RingTheory.Frobenius

section Lift

variable {p : ℕ} {ι R A : Type*} [CommRing R] [CommRing A]
variable [Finite ι] [Fact p.Prime] [CharP R p] {x : ι → R}

theorem IsPSpanning.ext_of_lift {B : Type*} [CommRing B]
    (hx : IsPSpanning p x) (π : A →+* B) (hker : ∀ a, π a = 0 → a ^ p = 0)
    {f g : R →+* A} (h : π.comp f = π.comp g)
    (he : ∀ i, f (x i) = g (x i)) :
    f = g := by
  refine hx.ringHom_ext ?_ he
  intro r
  cases subsingleton_or_nontrivial A
  · exact Subsingleton.elim ..
  have : CharP A p := by
    apply (CharP.charP_iff_prime_eq_zero Fact.out).mpr
    rw [← map_natCast f, CharP.cast_eq_zero, map_zero]
  rw [map_pow, map_pow, ← sub_eq_zero, ← sub_pow_char]
  apply hker
  rw [map_sub, sub_eq_zero]
  exact DFunLike.congr_fun h r

section Mv

open _root_.MvPowerSeries OAI.RingTheory.PowerSeries
variable {σ : Type*}

theorem IsPSpanning.jet_ext (hx : IsPSpanning p x) {n : ℕ} {f g : R →+* Jet σ A n}
    (h : (jetCut (Nat.zero_le n)).comp f = (jetCut (Nat.zero_le n)).comp g)
    (he : ∀ i, f (x i) = g (x i)) :
    f = g := by
  induction n with
  | zero =>
    ext r
    simpa only [RingHom.comp_apply, jetCut_self] using DFunLike.congr_fun h r
  | succ n ih =>
    refine hx.ext_of_lift (jetCut (σ := σ) (A := A) (Nat.le_succ n))
      (jetCut_succ_pow (σ := σ) (A := A) (n := n) (Fact.out : 1 < p)) ?_ he
    apply ih
    · ext r
      simpa only [RingHom.comp_apply, jetCut_trans] using DFunLike.congr_fun h r
    · intro i
      rw [RingHom.comp_apply, RingHom.comp_apply, he]

theorem IsPSpanning.mvPowerSeries_coeff_ext (hx : IsPSpanning p x)
    {f g : R →+* MvPowerSeries σ A} (hc : ∀ r, constantCoeff (f r) = constantCoeff (g r))
    (n : ℕ) (he : ∀ i d, d.degree ≤ n → coeff d (f (x i)) = coeff d (g (x i))) :
    ∀ r d, d.degree ≤ n → coeff d (f r) = coeff d (g r) :=
  (pSpans_iff_finite.mpr hx).mvSeries_coeff_ext hc n he

theorem IsPSpanning.mvPowerSeries_ext (hx : IsPSpanning p x)
    {f g : R →+* MvPowerSeries σ A} (hc : ∀ r, constantCoeff (f r) = constantCoeff (g r))
    (he : ∀ i, f (x i) = g (x i)) : f = g := by
  ext r d
  exact hx.mvPowerSeries_coeff_ext hc d.degree (by intros; rw [he]) r d le_rfl

section

variable (hx : IsPBasis p x) (f : R →+* A) (y : ι → MvPowerSeries σ A)
  (hy : ∀ i, constantCoeff (y i) = f (x i))

include hx hy in

theorem IsPBasis.existsUnique_mvPowerSeriesLift :
    ∃! g : R →+* MvPowerSeries σ A, (∀ r, constantCoeff (g r) = f r) ∧ ∀ i, g (x i) = y i :=
  (pBasis_iff_finite.mpr hx).existsUnique_mvSeriesLift f y hy

public noncomputable def IsPBasis.mvPowerSeriesLift : R →+* MvPowerSeries σ A :=
  (hx.existsUnique_mvPowerSeriesLift f y hy).exists.choose

theorem IsPBasis.constantCoeff_mvPowerSeriesLift (r : R) :
    constantCoeff (hx.mvPowerSeriesLift f y hy r) = f r :=
  (hx.existsUnique_mvPowerSeriesLift f y hy).exists.choose_spec.1 r

theorem IsPBasis.mvPowerSeriesLift_x (i : ι) :
    hx.mvPowerSeriesLift f y hy (x i) = y i :=
  (hx.existsUnique_mvPowerSeriesLift f y hy).exists.choose_spec.2 i

end
end Mv

open _root_.PowerSeries

theorem IsPSpanning.powerSeries_coeff_ext (hx : IsPSpanning p x)
    {f g : R →+* PowerSeries A} (hc : ∀ r, constantCoeff (f r) = constantCoeff (g r))
    (n : ℕ) (he : ∀ i d, d ≤ n → coeff d (f (x i)) = coeff d (g (x i))) :
    ∀ r d, d ≤ n → coeff d (f r) = coeff d (g r) :=
  (pSpans_iff_finite.mpr hx).series_coeff_ext hc n he

theorem IsPSpanning.powerSeries_ext (hx : IsPSpanning p x)
    {f g : R →+* PowerSeries A} (hc : ∀ r, constantCoeff (f r) = constantCoeff (g r))
    (he : ∀ i, f (x i) = g (x i)) : f = g :=
  hx.mvPowerSeries_ext (σ := Unit) (f := f) (g := g) hc he

variable (hx : IsPBasis p x) (f : R →+* A) (y : ι → PowerSeries A)
  (hy : ∀ i, constantCoeff (y i) = f (x i))

include hx hy in

theorem IsPBasis.existsUnique_powerSeriesLift :
    ∃! g : R →+* PowerSeries A, (∀ r, constantCoeff (g r) = f r) ∧ ∀ i, g (x i) = y i :=
  hx.existsUnique_mvPowerSeriesLift (σ := Unit) f y hy

public noncomputable def IsPBasis.powerSeriesLift : R →+* PowerSeries A :=
  hx.mvPowerSeriesLift (σ := Unit) f y hy

theorem IsPBasis.constantCoeff_powerSeriesLift (r : R) :
    constantCoeff (hx.powerSeriesLift f y hy r) = f r :=
  hx.constantCoeff_mvPowerSeriesLift (σ := Unit) f y hy r

theorem IsPBasis.powerSeriesLift_x (i : ι) :
    hx.powerSeriesLift f y hy (x i) = y i :=
  hx.mvPowerSeriesLift_x (σ := Unit) f y hy i

end Lift

section Perfect

variable {k R S : Type*} [CommRing k] [CommRing R] [CommRing S]

open _root_.MvPowerSeries in
theorem mvPowerSeries_apply_of_perfect {ι : Type*} (p : ℕ) [Fact p.Prime] [CharP k p]
    [PerfectRing k p] (f : k →+* R) (σ : R →+* MvPowerSeries ι S) (x : k) :
    σ (f x) = C (constantCoeff (σ (f x))) := by
  classical
  have h : IsPSpanning p (Empty.elim : Empty → k) := by
    intro a
    refine ⟨Pi.single 0 ((powMulEquiv k p).symm a), ?_⟩
    rw [pSum_single, pMonomial_zero, mul_one, powMulEquiv_symm_pow_p]
  have e : σ.comp f = C.comp (constantCoeff.comp (σ.comp f)) := by
    refine h.mvPowerSeries_ext ?_ (fun i ↦ i.elim)
    simp
  exact DFunLike.congr_fun e x

open _root_.PowerSeries in
theorem powerSeries_apply_of_perfect (p : ℕ) [Fact p.Prime] [CharP k p]
    [PerfectRing k p] (f : k →+* R) (σ : R →+* PowerSeries S) (x : k) :
    σ (f x) = C (constantCoeff (σ (f x))) :=
  mvPowerSeries_apply_of_perfect (ι := Unit) p f σ x

end Perfect

end OAI.RingTheory.Frobenius
end


-- === MODULE OAI.RingTheory.Frobenius.Perturbation ===
section

namespace OAI.RingTheory.Frobenius

open OAI.Analysis.Nonarchimedean

section

variable {ι E A : Type*} [Finite ι] [NormedField E] {p : ℕ} {x : ι → E} {a : ℝ}

theorem IsPBasis.induction_on_norm [NeZero p] (hx : IsPBasis p x) (ha : PMonomialBound p x a)
    (P : ℝ → E → Prop)
    (basis : ∀ i, P ‖x i‖ (x i))
    (power : ∀ y, P ‖y ^ p‖ (y ^ p))
    (mul : ∀ y z, P ‖y‖ y → P ‖z‖ z → P ‖y * z‖ (y * z))
    (mono : ∀ y s, ‖y‖ ≤ s → P ‖y‖ y → P s y)
    (add : ∀ s y z, P s y → P s z → P s (y + z))
    (y : E) : P (a * ‖y‖) y := by
  classical
  let := Fintype.ofFinite ι
  have hone : P ‖(1 : E)‖ 1 := by simpa only [one_pow] using power 1
  have hpow (i : ι) (n : ℕ) : P ‖x i ^ n‖ (x i ^ n) := by
    induction n with
    | zero => rw [pow_zero]; exact hone
    | succ n ih => rw [pow_succ]; exact mul _ _ ih (basis i)
  obtain ⟨c, rfl⟩ := hx.spanning y
  conv => rhs; rw [pSum_eq]
  refine Finset.sum_induction_nonempty _ _ (add _) Finset.univ_nonempty fun e _ =>
    mono _ _ (ha c e) (mul _ _ (power _) ?_)
  rw [pMonomial_eq]
  exact Finset.prod_induction _ (fun z => P ‖z‖ z) mul hone fun i _ => hpow i _

variable [NormedCommRing A] [Fact p.Prime] [CharP E p] {u d : ℝ}

private theorem diff_nonneg {f g : E →+* A} (h : ∀ y, ‖g y - f y‖ ≤ d * ‖y‖) :
    0 ≤ d := by
  simpa only [norm_one, mul_one] using (norm_nonneg _).trans (h 1)

variable [IsUltrametricDist A]

theorem IsPBasis.linearization_error
    (hx : IsPBasis p x) (ha : PMonomialBound p x a) (hd : d ≤ 1) (hu : d ^ 2 ≤ u)
    {f g : E →+* A} (hf : ∀ y, ‖f y‖ ≤ ‖y‖) (hg : ∀ y, ‖g y - f y‖ ≤ d * ‖y‖)
    (D : AbsoluteDerivation f) (hgx : ∀ i, ‖g (x i) - f (x i) - D (x i)‖ ≤ u * ‖x i‖)
    (y : E) : ‖g y - f y - D y‖ ≤ a * u * ‖y‖ := by
  have hp : p.Prime := Fact.out
  have hu₀ := (sq_nonneg _).trans hu
  rw [mul_comm a u, mul_assoc]
  refine hx.induction_on_norm ha (fun s z => ‖g z - f z - D z‖ ≤ u * s) hgx ?_ ?_
    (fun _ _ h h' => h'.trans (mul_le_mul_of_nonneg_left h hu₀)) ?_ y
  · 
    intro z
    rcases subsingleton_or_nontrivial A with h | h
    · rw [Subsingleton.elim (_ - D _) 0, norm_zero]
      exact mul_nonneg hu₀ (norm_nonneg _)
    have := charP_of_injective_ringHom f.injective p
    rw [D.apply_pow_charP_eq_zero, sub_zero, map_pow, map_pow, ← sub_pow_char, norm_pow z]
    refine (norm_pow_le' _ hp.pos).trans ((pow_le_pow_left₀ (norm_nonneg _) (hg z) p).trans ?_)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_of_le_one (diff_nonneg hg) hd hp.two_le).trans hu)
      (pow_nonneg (norm_nonneg _) _)
  · 
    intro z w hz hw
    rw [show g (z * w) - f (z * w) - D (z * w) =
      (g z - f z - D z) * f w + f z * (g w - f w - D w) + (g z - f z) * (g w - f w)
      by rw [map_mul, map_mul, D.leibniz]; ring, norm_mul]
    apply Ultrametric.add
    · apply Ultrametric.add
      · rw [← mul_assoc]
        exact norm_mul_le_of_le hz (hf w)
      · rw [mul_left_comm]
        exact norm_mul_le_of_le (hf z) hw
    · refine (norm_mul_le_of_le (hg z) (hg w)).trans ?_
      rw [mul_mul_mul_comm, ← sq]
      exact mul_le_mul_of_nonneg_right hu (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  · intro _ z w hz hw
    rw [map_add, map_add, map_add, add_sub_add_comm, add_sub_add_comm]
    exact Ultrametric.add hz hw

theorem IsPBasis.quadratic_error
    (hx : IsPBasis p x) (ha : PMonomialBound p x a) (hd : d ≤ 1)
    {f g : E →+* A} (hf : ∀ y, ‖f y‖ ≤ ‖y‖) (hg : ∀ y, ‖g y - f y‖ ≤ d * ‖y‖)
    (D : AbsoluteDerivation f) (hgx : ∀ i, D (x i) = g (x i) - f (x i))
    (y : E) : ‖g y - f y - D y‖ ≤ a * d ^ 2 * ‖y‖ := by
  refine hx.linearization_error ha hd le_rfl hf hg D (fun i => ?_) y
  rw [hgx, sub_self, norm_zero]
  exact mul_nonneg (sq_nonneg _) (norm_nonneg _)

theorem IsPBasis.perturb_lipschitz
    (hx : IsPBasis p x) (ha : PMonomialBound p x a) (had : a * d < 1) (hu : 0 ≤ u)
    {f g : E →+* A} (hf : ∀ y, ‖f y‖ ≤ ‖y‖) (hg : ∀ y, ‖g y - f y‖ ≤ d * ‖y‖)
    (hgx : ∀ i, ‖g (x i) - f (x i)‖ ≤ u * ‖x i‖) :
    ∀ y, ‖g y - f y‖ ≤ a * u * ‖y‖ := by
  have ha₁ := ha.one_le
  have ha₀ := zero_le_one.trans ha₁
  let S := {e : ℝ | ∀ y, ‖g y - f y‖ ≤ e * ‖y‖}
  obtain ⟨e, he, hemin⟩ : ∃ e, IsLeast S e := by
    have hc : IsClosed S := by
      dsimp [S]
      rw [Set.ofPred_forall]
      refine isClosed_iInter fun y => ?_
      exact isClosed_le continuous_const (continuous_id.mul continuous_const)
    exact ⟨_, hc.isLeast_csInf ⟨d, hg⟩ ⟨0, fun _ h => diff_nonneg h⟩⟩
  have hae := (mul_le_mul_of_nonneg_left (hemin hg) ha₀).trans_lt had
  have he₁ := (le_mul_of_one_le_left (diff_nonneg he) ha₁).trans hae.le
  
  have hm : e ≤ a * max (e ^ 2) u := hemin <| by
    simpa only [S, Set.mem_ofPred_eq, AbsoluteDerivation.zero_apply, sub_zero] using
      hx.linearization_error ha he₁ (le_max_left _ u) hf he 0 (fun i => by
        rw [AbsoluteDerivation.zero_apply, sub_zero]
        exact (hgx i).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)))
  have heu : e ≤ a * u := by
    rw [mul_max_of_nonneg _ _ ha₀, sq, ← mul_assoc] at hm
    by_contra! hh
    have he₀ := (mul_nonneg ha₀ hu).trans_lt hh
    exact (not_lt_of_ge hm) (max_lt (mul_lt_of_lt_one_left he₀ hae) hh)
  exact fun y => (he y).trans (mul_le_mul_of_nonneg_right heu (norm_nonneg _))

theorem IsPBasis.perturb_unique
    (hx : IsPBasis p x) (ha : PMonomialBound p x a) (had : a * d < 1)
    {f g : E →+* A} (hf : ∀ y, ‖f y‖ ≤ ‖y‖) (hg : ∀ y, ‖g y - f y‖ ≤ d * ‖y‖)
    (hgx : ∀ i, f (x i) = g (x i)) : f = g := by
  refine RingHom.ext fun y => Eq.symm ?_
  simpa [sub_eq_zero] using hx.perturb_lipschitz ha had (le_refl 0) hf hg (by simp [hgx]) y

omit [IsUltrametricDist A] in

theorem eq_of_iterated_roots (hd : d < 1)
    {f g : E →+* A} (hg : ∀ y, ‖g y - f y‖ ≤ d * ‖y‖)
    {y : E} (hy : ∀ n : ℕ, ∃ z, z ^ p ^ n = y) : g y = f y := by
  rcases subsingleton_or_nontrivial A with h | h
  · exact Subsingleton.elim ..
  have := charP_of_injective_ringHom f.injective p
  have hp : p.Prime := Fact.out
  have hg' (n : ℕ) : ‖g y - f y‖ ≤ d ^ p ^ n * ‖y‖ := by
    obtain ⟨z, rfl⟩ := hy n
    rw [map_pow, map_pow, ← sub_pow_char_pow, norm_pow z, ← mul_pow]
    exact (norm_pow_le' _ (pow_pos hp.pos _)).trans (pow_le_pow_left₀ (norm_nonneg _) (hg z) _)
  simpa [sub_eq_zero] using ge_of_tendsto'
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (diff_nonneg hg) hd).comp
      (tendsto_pow_atTop_atTop_of_one_lt hp.one_lt)).mul_const ‖y‖) hg'

open _root_.PowerSeries

private def CoefficientBounds (r : ℝ) (n : ℕ) (F : PowerSeries A) (s : ℝ) : Prop :=
  ∀ i, i ≤ n → ‖coeff i F‖ * r ^ i ≤ s

variable {r : ℝ}

namespace CoefficientBounds

variable {n : ℕ} {F G : PowerSeries A} {s t : ℝ}

omit [IsUltrametricDist A] in
private theorem mono (h : CoefficientBounds r n F s) (hst : s ≤ t) : CoefficientBounds r n F t :=
  fun i hi => (h i hi).trans hst

private theorem weighted_add {w : ℝ} (hw : 0 ≤ w) (x y : A)
    (hx : ‖x‖ * w ≤ s) (hy : ‖y‖ * w ≤ s) : ‖x + y‖ * w ≤ s := by
  refine (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max x y) hw).trans ?_
  rw [max_mul_of_nonneg _ _ hw]
  exact max_le hx hy

private theorem add (hr : 0 ≤ r) (hF : CoefficientBounds r n F s) (hG : CoefficientBounds r n G s) :
    CoefficientBounds r n (F + G) s := by
  intro i hi
  rw [map_add]
  exact weighted_add (pow_nonneg hr _) _ _ (hF i hi) (hG i hi)

omit [IsUltrametricDist A] in
private theorem nonneg (hF : CoefficientBounds r n F s) : 0 ≤ s :=
  le_trans (by rw [pow_zero, mul_one]; exact norm_nonneg _) (hF 0 (Nat.zero_le _))

private theorem mul (hr : 0 ≤ r) (hF : CoefficientBounds r n F s) (hG : CoefficientBounds r n G t) :
    CoefficientBounds r n (F * G) (s * t) := by
  intro i hi
  rw [coeff_mul]
  refine Finset.sum_induction _ (fun z => ‖z‖ * r ^ i ≤ s * t)
    (weighted_add (pow_nonneg hr _)) ?_ ?_
  · rw [norm_zero, zero_mul]
    exact mul_nonneg hF.nonneg hG.nonneg
  · intro j hj
    obtain rfl := Finset.HasAntidiagonal.mem_antidiagonal.mp hj
    refine (mul_le_mul_of_nonneg_right (norm_mul_le ..) (pow_nonneg hr _)).trans ?_
    rw [pow_add, mul_mul_mul_comm]
    exact mul_le_mul (hF _ (by omega)) (hG _ (by omega))
      (mul_nonneg (norm_nonneg _) (pow_nonneg hr _)) hF.nonneg

omit [IsUltrametricDist A] in

private theorem frob [CharP A p] (hr : 0 ≤ r) (hF : CoefficientBounds r n F s) :
    CoefficientBounds r (n + 1) (F ^ p) (s ^ p) := by
  have hp : p.Prime := Fact.out
  have pow_eq : F ^ p = map (frobenius A p) (expand p hp.ne_zero F) :=
    (MvPowerSeries.map_frobenius_expand p hp.ne_zero).symm
  intro i hi
  rw [pow_eq, coeff_map, coeff_expand]
  split
  next h =>
    have hin : i / p ≤ n := Nat.lt_succ_iff.mp <|
      (Nat.div_le_div_right hi).trans_lt (Nat.div_lt_self (Nat.succ_pos n) hp.one_lt)
    rw [frobenius_def,
      show r ^ i = (r ^ (i / p)) ^ p by rw [← pow_mul, Nat.div_mul_cancel h]]
    refine (mul_le_mul_of_nonneg_right (norm_pow_le' _ hp.pos)
      (pow_nonneg (pow_nonneg hr _) _)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (pow_nonneg hr _)) (hF _ hin) _
  next =>
    rw [map_zero, norm_zero, zero_mul]
    exact pow_nonneg hF.nonneg _

end CoefficientBounds

theorem IsPBasis.norm_coeff_sub_le
    (hx : IsPBasis p x) (ha : PMonomialBound p x a)
    (hr : 0 ≤ r) (hu : 0 ≤ u) (hu' : a ^ 2 * u ≤ 1)
    {f g : E →+* PowerSeries A}
    (hf : ∀ y n, ‖PowerSeries.coeff n (f y)‖ * r ^ n ≤ ‖y‖)
    (hg : ∀ y, ‖constantCoeff (g y - f y)‖ ≤ a * u * ‖y‖)
    (hgx : ∀ i n, ‖PowerSeries.coeff n (g (x i) - f (x i))‖ * r ^ n ≤ u * ‖x i‖)
    (y : E) (n : ℕ) :
    ‖PowerSeries.coeff n (g y - f y)‖ * r ^ n ≤ a * u * ‖y‖ := by
  have ha₀ := zero_le_one.trans ha.one_le
  have hau : a * u ≤ 1 := by
    rw [sq, mul_assoc] at hu'
    exact (le_mul_of_one_le_left (mul_nonneg ha₀ hu) ha.one_le).trans hu'
  have hu₁ := (le_mul_of_one_le_left hu ha.one_le).trans hau
  have hp : p.Prime := Fact.out
  rcases subsingleton_or_nontrivial A with h | h
  · rw [Subsingleton.elim (PowerSeries.coeff n _) 0, norm_zero, zero_mul]
    exact mul_nonneg (mul_nonneg ha₀ hu) (norm_nonneg _)
  have := charP_of_injective_ringHom (constantCoeff.comp f).injective p
  have := charP_of_injective_ringHom f.injective p
  suffices CoefficientBounds r n (g y - f y) (a * u * ‖y‖) from this _ le_rfl
  induction n generalizing y with
  | zero =>
    intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    rw [coeff_zero_eq_constantCoeff, pow_zero, mul_one]
    exact hg _
  | succ n ih =>
    have hf' (z : E) : CoefficientBounds r (n + 1) (f z) ‖z‖ := fun i _ => hf z i
    rw [mul_comm a u, mul_assoc]
    
    
    
    refine hx.induction_on_norm ha (fun s z => CoefficientBounds r (n + 1) (g z - f z) (u * s))
      (fun i j _ => hgx i j) ?_ ?_
      (fun _ _ h h' => h'.mono (mul_le_mul_of_nonneg_left h hu)) ?_ y
    · intro z
      rw [map_pow, map_pow, ← sub_pow_char, norm_pow z]
      refine ((ih z).frob hr).mono ?_
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg _) _)
      calc
        (a * u) ^ p ≤ (a * u) ^ 2 := pow_le_pow_of_le_one (mul_nonneg ha₀ hu) hau hp.two_le
        _ = a ^ 2 * u * u := by ring
        _ ≤ u := mul_le_of_le_one_left hu hu'
    · intro z w hz hw
      have hgw : CoefficientBounds r (n + 1) (g w) ‖w‖ := by
        rw [← sub_add_cancel (g w) (f w)]
        exact (hw.mono (mul_le_of_le_one_left (norm_nonneg _) hu₁)).add hr (hf' w)
      rw [show g (z * w) - f (z * w) = (g z - f z) * g w + f z * (g w - f w)
        by rw [map_mul, map_mul]; ring, norm_mul]
      apply CoefficientBounds.add hr
      · rw [← mul_assoc]
        exact hz.mul hr hgw
      · rw [mul_left_comm]
        exact (hf' z).mul hr hw
    · intro _ z w hz hw
      rw [map_add, map_add, add_sub_add_comm]
      exact hz.add hr hw

theorem IsPBasis.norm_coeff_le
    (hx : IsPBasis p x) (ha : PMonomialBound p x a)
    (hr : 0 ≤ r) (hu : 0 ≤ u) (hu' : a ^ 2 * u ≤ 1)
    {g : E →+* PowerSeries A}
    (hg : ∀ y, ‖constantCoeff (g y)‖ ≤ ‖y‖)
    (hgx : ∀ i n, n ≠ 0 → ‖PowerSeries.coeff n (g (x i))‖ * r ^ n ≤ u * ‖x i‖)
    (y : E) (n : ℕ) (hn : n ≠ 0) :
    ‖PowerSeries.coeff n (g y)‖ * r ^ n ≤ a * u * ‖y‖ := by
  let f := C.comp (constantCoeff.comp g)
  have hf (z : E) (m : ℕ) : ‖PowerSeries.coeff m (f z)‖ * r ^ m ≤ ‖z‖ := by
    cases m with
    | zero => simpa [f] using hg z
    | succ => simp [f]
  have hg' (z : E) : ‖constantCoeff (g z - f z)‖ ≤ a * u * ‖z‖ := by
    simpa [f] using mul_nonneg (mul_nonneg (zero_le_one.trans ha.one_le) hu) (norm_nonneg z)
  have hgx' (i : ι) (m : ℕ) :
      ‖PowerSeries.coeff m (g (x i) - f (x i))‖ * r ^ m ≤ u * ‖x i‖ := by
    cases m with
    | zero => simpa [f] using mul_nonneg hu (norm_nonneg (x i))
    | succ m => simpa [f] using hgx i _ (Nat.succ_ne_zero m)
  simpa [f, coeff_C, hn] using hx.norm_coeff_sub_le ha hr hu hu' hf hg' hgx' y n

end

open _root_.PowerSeries

variable {ι E A : Type*} [Finite ι] [NormedField E] {p : ℕ} [Fact p.Prime] [CharP E p]
variable {x : ι → E} {a u : ℝ}
variable [NormedCommRing A] [CompleteSpace A]

private theorem specialize_one (F : E →+* PowerSeries A)
    (h : ∀ y, Summable (fun n => ‖coeff n (F y)‖)) :
    ∃ g : E →+* A, ∀ y, g y = constantCoeff (F y) + ∑' n : ℕ, coeff (n + 1) (F y) := by
  let g : E →+* A := {
    toFun y := ∑' n, coeff n (F y)
    map_one' := by simp [coeff_one]
    map_mul' y z := by
      simp only [map_mul, coeff_mul]
      exact (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (h y) (h z)).symm
    map_zero' := by simp
    map_add' y z := by
      simp only [map_add]
      exact (h y).of_norm.tsum_add (h z).of_norm
  }
  refine ⟨g, fun y => ?_⟩
  rw [← coeff_zero_eq_constantCoeff]
  exact (h y).of_norm.tsum_eq_zero_add

theorem IsPBasis.exists_perturbation [IsUltrametricDist A]
    (hx : IsPBasis p x) (ha : PMonomialBound p x a) (hu : 0 ≤ u) (hu' : a ^ 2 * u < 1)
    {f : E →+* A} (hf : ∀ y, ‖f y‖ ≤ ‖y‖)
    {Y : ι → A} (hY : ∀ i, ‖Y i - f (x i)‖ ≤ u * ‖x i‖) :
    ∃ g : E →+* A, (∀ y, ‖g y - f y‖ ≤ a * u * ‖y‖) ∧ ∀ i, g (x i) = Y i := by
  have hau := mul_nonneg (zero_le_one.trans ha.one_le) hu
  obtain ⟨F, hF, hFx⟩ : ∃ F : E →+* PowerSeries A,
      (∀ y, constantCoeff (F y) = f y) ∧
      (∀ i, F (x i) = C (f (x i)) + monomial 1 (Y i - f (x i))) :=
    (hx.existsUnique_powerSeriesLift _ _ (fun i => by
      rw [← coeff_zero_eq_constantCoeff, map_add, coeff_C, coeff_monomial]; simp)).exists
  
  obtain ⟨r, hr, hr'⟩ : ∃ r : ℝ, 1 < r ∧ a ^ 2 * (u * r) < 1 := by
    have hc : Continuous (fun r => a ^ 2 * (u * r)) :=
      continuous_const.mul (continuous_const.mul continuous_id)
    exact ((hc.tendsto 1).eventually_lt_const (by rwa [mul_one])).exists_gt
  have hr₀ := zero_lt_one.trans hr
  have hb (y : E) (n : ℕ) :
      ‖PowerSeries.coeff (n + 1) (F y)‖ * r ^ n ≤ a * u * ‖y‖ := by
    refine le_of_mul_le_mul_right ?_ hr₀
    rw [mul_assoc, ← pow_succ, mul_right_comm _ ‖y‖, mul_assoc a u]
    refine hx.norm_coeff_le ha hr₀.le (mul_nonneg hu hr₀.le) hr'.le
      (fun z => by rw [hF]; exact hf z) ?_ y _ (Nat.succ_ne_zero n)
    intro i m hm
    rw [hFx, map_add, coeff_C, if_neg hm, zero_add, coeff_monomial]
    split
    next h =>
      rw [h, pow_one, mul_right_comm u]
      exact mul_le_mul_of_nonneg_right (hY i) hr₀.le
    next =>
      rw [norm_zero, zero_mul]
      exact mul_nonneg (mul_nonneg hu hr₀.le) (norm_nonneg _)
  have hs (y : E) : Summable (fun n => ‖PowerSeries.coeff n (F y)‖) := by
    have hgeom := summable_geometric_of_lt_one (inv_nonneg.mpr hr₀.le) (inv_lt_one_of_one_lt₀ hr)
    refine (summable_nat_add_iff 1).mp <| Summable.of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun n => ?_) (hgeom.mul_left (a * u * ‖y‖))
    rw [inv_pow, le_mul_inv_iff₀ (pow_pos hr₀ _)]
    exact hb y n
  obtain ⟨g, hg⟩ := specialize_one F hs
  refine ⟨g, fun y => ?_, fun i => ?_⟩
  · rw [hg, hF, add_sub_cancel_left]
    exact Ultrametric.tsum (mul_nonneg hau (norm_nonneg _)) fun n =>
      (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hr.le)).trans (hb y n)
  · rw [hg, hF, hFx]
    simp [coeff_monomial, -map_sub]

private theorem surjective_of_close_id {B : Type*} [NormedAddCommGroup B] [CompleteSpace B]
    {d : ℝ} (hd₀ : 0 ≤ d) (hd : d < 1)
    {f : B →+ B} (hf : ∀ z, ‖f z - z‖ ≤ d * ‖z‖) : Function.Surjective f := by
  intro y
  have h : ContractingWith ⟨d, hd₀⟩ (fun z => y - (f z - z)) := by
    refine ⟨hd, LipschitzWith.of_dist_le_mul fun z w => ?_⟩
    rw [dist_sub_left, dist_eq_norm, sub_sub_sub_comm, ← map_sub, dist_eq_norm]
    exact hf _
  let z := ContractingWith.fixedPoint _ h
  have hz : y - (f z - z) = z := h.fixedPoint_isFixedPt
  exact ⟨z, by rwa [sub_eq_iff_eq_add, add_sub_cancel, eq_comm] at hz⟩

theorem IsPBasis.exists_isometricEquiv_of_close [IsUltrametricDist E] [CompleteSpace E]
    (hx : IsPBasis p x) (ha : PMonomialBound p x a) (hu : 0 ≤ u) (hu' : a ^ 2 * u < 1)
    {Y : ι → E} (hY : ∀ i, ‖Y i - x i‖ ≤ u * ‖x i‖) :
    ∃ e : E ≃+* E, (∀ y, ‖e y‖ = ‖y‖) ∧
      (∀ y, ‖e y - y‖ ≤ a * u * ‖y‖) ∧ ∀ i, e (x i) = Y i := by
  have hau₀ := mul_nonneg (zero_le_one.trans ha.one_le) hu
  have hau : a * u < 1 := by
    rw [sq, mul_assoc] at hu'
    exact (le_mul_of_one_le_left hau₀ ha.one_le).trans_lt hu'
  obtain ⟨g, hg, hgx⟩ := hx.exists_perturbation ha hu hu' (f := RingHom.id E) (fun _ => le_rfl) hY
  have hsurj : Function.Surjective g :=
    surjective_of_close_id hau₀ hau (f := g.toAddMonoidHom) hg
  exact ⟨RingEquiv.ofBijective g ⟨g.injective, hsurj⟩,
    fun y => Ultrametric.norm_eq_of_le (hg y) hau, hg, hgx⟩

end OAI.RingTheory.Frobenius
end


-- === MODULE OAI.AlgebraicGeometry.Resolution.Arcs.MarkedEmbedding ===
section

section

namespace OAI.AlgebraicGeometry.Resolution.Arcs

open OAI.RingTheory.Frobenius OAI.RingTheory OAI.LinearAlgebra
open OAI.Analysis.Nonarchimedean Unramified

section

variable {Z : Type*} [NormedField Z] {D : Subfield Z}

public def MarkedEmbedding.IsClose (σ : D →+* Z) : Prop :=
  ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ x : D, ‖σ x - (x : Z)‖ ≤ c * ‖x‖

public structure MarkedEmbedding (Y : Set Z) (σ : D →+* Z) : Prop where
  close : MarkedEmbedding.IsClose σ
  fixed : ∀ x : D, (x : Z) ∈ Y → σ x = x
  level : InLevel D σ

end

namespace MarkedEmbedding

section Closeness

variable {Z : Type*} [NormedField Z] {C D M : Subfield Z}

namespace IsClose

variable {σ τ : D →+* Z}

theorem subtype (D : Subfield Z) : IsClose D.subtype :=
  ⟨_, ⟨one_half_pos, one_half_lt_one⟩, fun x => by
    rw [Subfield.coe_subtype, sub_self, norm_zero]
    exact mul_nonneg one_half_pos.le (norm_nonneg x)⟩

theorem restrict (h : IsClose σ) (hle : C ≤ D) :
    IsClose (σ.comp (Subfield.inclusion hle)) :=
  let ⟨c, hc, hb⟩ := h
  ⟨c, hc, fun x => hb (Subfield.inclusion hle x)⟩

variable [IsUltrametricDist Z]

theorem norm (h : IsClose σ) (x : D) : ‖σ x‖ = ‖x‖ :=
  let ⟨_, hc, hb⟩ := h
  Ultrametric.norm_eq_of_le (hb x) hc.2

theorem isometry (h : IsClose σ) : Isometry σ :=
  AddMonoidHomClass.isometry_of_norm _ h.norm

theorem exists_uniform_bound_sub (hσ : IsClose σ) (hτ : IsClose τ) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ x, ‖σ x - τ x‖ ≤ c * ‖x‖ := by
  obtain ⟨a, ha, ha'⟩ := hσ
  obtain ⟨b, hb, hb'⟩ := hτ
  refine ⟨max a b, ⟨lt_max_of_lt_left ha.1, max_lt ha.2 hb.2⟩, fun x =>
    Ultrametric.trans ((ha' x).trans ?_) ?_⟩
  · gcongr; exact le_max_left ..
  · rw [norm_sub_rev]
    apply (hb' x).trans
    gcongr; exact le_max_right ..

omit [IsUltrametricDist Z] in
theorem exists_uniform_bound {ι : Type*} [Finite ι] {f : ι → D →+* Z}
    (h : ∀ i, IsClose (f i)) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ i x, ‖f i x - (x : Z)‖ ≤ c * ‖x‖ := by
  choose r hr hb using h
  let s : ι → Set.Ioo (0 : ℝ) 1 := fun i => ⟨r i, hr i⟩
  have : Nonempty (Set.Ioo (0 : ℝ) 1) := ⟨_, one_half_pos, one_half_lt_one⟩
  obtain ⟨c, hc⟩ := (Set.finite_range s).bddAbove
  exact ⟨c, c.prop, fun i x => (hb i x).trans
    (mul_le_mul_of_nonneg_right (show s i ≤ c from hc ⟨i, rfl⟩) (norm_nonneg _))⟩

variable {p : ℕ} [Fact p.Prime] [CharP Z p]

theorem ext {ι : Type*} [Finite ι] {x : ι → D}
    (hσ : IsClose σ) (hτ : IsClose τ)
    (hx : IsPBasis p x) (hb : PMonomialBound p x 1) (h : ∀ i, σ (x i) = τ (x i)) :
    σ = τ := by
  obtain ⟨_, hc, H⟩ := hτ.exists_uniform_bound_sub hσ
  exact hx.perturb_unique hb ((one_mul _).trans_lt hc.2) (fun t => (hσ.norm t).le) H h

omit [IsUltrametricDist Z] in
theorem eq_of_perfect (h : IsClose σ) (hC : C ≤ D) [PerfectRing C p] (x : D)
    (hx : (x : Z) ∈ C) :
    σ x = (x : Z) := by
  obtain ⟨_, hc, e⟩ := h
  refine eq_of_iterated_roots (f := D.subtype) (p := p) hc.2 e (fun n => ?_)
  obtain ⟨y, hy⟩ := (iterateFrobeniusEquiv C p n).surjective ⟨x, hx⟩
  refine ⟨Subfield.inclusion hC y, ?_⟩
  rw [← map_pow, ← iterateFrobeniusEquiv_def, hy]
  rfl

end IsClose

public def ReflectsCloseness (h : C ≤ D) : Prop :=
  ∀ σ : D →+* Z, IsClose (σ.comp (Subfield.inclusion h)) → IsClose σ

theorem ReflectsCloseness.refl (D : Subfield Z) : ReflectsCloseness (le_refl D) := fun _ h => h

theorem ReflectsCloseness.trans {h : C ≤ D} {i : D ≤ M} (hh : ReflectsCloseness h)
    (hi : ReflectsCloseness i) :
    ReflectsCloseness (h.trans i) := fun _ h => hi _ (hh _ h)

theorem ReflectsCloseness.of_fixed {h : C ≤ D} (hh : ReflectsCloseness h)
    {σ : D →+* Z} (hσ : ∀ x : C, σ (Subfield.inclusion h x) = x) : IsClose σ := by
  apply hh
  rw [show σ.comp (Subfield.inclusion h) = C.subtype from RingHom.ext hσ]
  exact IsClose.subtype _

variable [IsUltrametricDist Z]

public def automorphisms (Y : Set Z) (M : Subfield Z) : Subgroup (M ≃+* M) where
  carrier := {σ | (∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ x, ‖σ x - x‖ ≤ c * ‖x‖) ∧
    ∀ x : M, (x : Z) ∈ Y → σ x = x}
  one_mem' := ⟨IsClose.subtype M, fun _ _ => rfl⟩
  mul_mem' {σ τ} := by
    rintro ⟨⟨a, ha, e⟩, he⟩ ⟨⟨b, hb, f⟩, hf⟩
    refine ⟨⟨max a b, ⟨lt_max_of_lt_left ha.1, max_lt ha.2 hb.2⟩, fun x =>
      Ultrametric.trans ((e (τ x)).trans ?_) ((f x).trans ?_)⟩, ?_⟩
    · rw [Ultrametric.norm_eq_of_le (f x) hb.2]
      gcongr; exact le_max_left ..
    · gcongr; exact le_max_right ..
    · intro x hx
      rw [RingAut.mul_apply, hf x hx, he x hx]
  inv_mem' {σ} := by
    rintro ⟨⟨c, hc, e⟩, he⟩
    refine ⟨⟨c, hc, fun x => ?_⟩, fun x hx => σ.symm_apply_eq.mpr (he x hx).symm⟩
    obtain ⟨y, rfl⟩ := σ.surjective x
    rw [RingAut.inv_apply, σ.symm_apply_apply, norm_sub_rev, Ultrametric.norm_eq_of_le (e y) hc.2]
    exact e y

variable {Y : Set Z} {σ : M ≃+* M}

theorem mem_automorphisms :
    σ ∈ automorphisms Y M ↔
      (∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ x, ‖σ x - x‖ ≤ c * ‖x‖) ∧
      ∀ x : M, (x : Z) ∈ Y → σ x = x :=
  Iff.rfl

theorem automorphisms.close (h : σ ∈ automorphisms Y M) :
    IsClose (M.subtype.comp σ.toRingHom) := h.1

theorem automorphisms.norm (h : σ ∈ automorphisms Y M) (x : M) : ‖σ x‖ = ‖x‖ :=
  (automorphisms.close h).norm x

theorem automorphisms.isometry (h : σ ∈ automorphisms Y M) : Isometry σ :=
  AddMonoidHomClass.isometry_of_norm _ (automorphisms.norm h)

theorem automorphisms.conj (h : σ ∈ automorphisms Y M) (g : M ≃+* M)
    (hg : ∀ x, ‖g x‖ = ‖x‖)
    (hfix : ∀ x : M, (x : Z) ∈ Y → g x = x) :
    g * σ * g⁻¹ ∈ automorphisms Y M := by
  obtain ⟨⟨c, hc, e⟩, he⟩ := h
  refine ⟨⟨c, hc, fun x => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨y, rfl⟩ := g.surjective x
    simpa [← map_sub, hg] using e y
  · simp [g.symm_apply_eq.mpr (hfix x hx).symm, he x hx, hfix x hx]

variable {p : ℕ} [Fact p.Prime] [CharP Z p] {ι : Type*} [Finite ι]

theorem IsClose.extend [CompleteSpace M] (h : D ≤ M)
    {τ : D →+* Z} (hτ : IsClose τ) (hM : ∀ x, τ x ∈ M)
    {x : ι → D} (hx : IsPBasis p x) (hb : PMonomialBound p x 1)
    (hx' : IsPBasis p (Subfield.inclusion h ∘ x))
    (hb' : PMonomialBound p (Subfield.inclusion h ∘ x) 1) :
    ∃ σ : M ≃+* M, IsClose (M.subtype.comp σ.toRingHom) ∧
      ∀ z, (σ (Subfield.inclusion h z) : Z) = τ z := by
  obtain ⟨c, hc, e⟩ := id hτ
  obtain ⟨σ, -, hσ, y⟩ := hx'.exists_isometricEquiv_of_close hb' hc.1.le (by simpa using hc.2)
    (Y := fun i => ⟨τ (x i), hM _⟩) (fun i => e (x i))
  rw [one_mul] at hσ
  have q : IsClose (M.subtype.comp σ.toRingHom) := ⟨c, hc, hσ⟩
  exact ⟨σ, q, DFunLike.congr_fun ((q.restrict h).ext hτ hx hb
    (fun i => congrArg Subtype.val (y i)))⟩

end Closeness

section Restriction

variable {Z : Type*} [NormedField Z] {D M : Subfield Z}

public def IsRigid (Y : Set Z) (D : Subfield Z) : Prop :=
  ∀ σ : D →+* Z, MarkedEmbedding Y σ → σ = D.subtype

public def IsGaloisStable (D : Subfield Z) [Fact (D ≤ M)] (H : Subgroup (M ≃+* M)) : Prop :=
  ∀ γ : Gal(M/D), ∀ σ ∈ H, γ.toRingEquiv * σ * γ.toRingEquiv⁻¹ ∈ H

public def restrictAutomorphism (D : Subfield Z) [Fact (D ≤ M)] (f : M ≃+* M) : D →+* Z :=
  (M.subtype.comp f.toRingHom).comp (algebraMap D M)

variable [Fact (D ≤ M)]

theorem restrictAutomorphism_apply (f : M ≃+* M) (x : D) :
    restrictAutomorphism D f x = (f (algebraMap D M x) : Z) := rfl

variable [IsUltrametricDist Z] {Y : Set Z} {f : M ≃+* M}

theorem automorphisms.restrict (h : f ∈ automorphisms Y M)
    (hL : IsLevel D M) :
    MarkedEmbedding Y (restrictAutomorphism D f) where
  close := (automorphisms.close h).restrict Fact.out
  fixed _ hx := congrArg Subtype.val (h.2 _ hx)
  level := ⟨M, inferInstance, hL, fun _ => (f _).prop⟩

theorem automorphisms.eq_one (h : f ∈ automorphisms Y M) (hL : IsLevel D M)
    (he : restrictAutomorphism D f = D.subtype) : f = 1 := by
  let g : Gal(M/D) := { f with commutes' := fun x => Subtype.ext (DFunLike.congr_fun he x) }
  suffices g = 1 from congrArg AlgEquiv.toRingEquiv this
  by_contra hn
  obtain ⟨x, hx, e⟩ := hL.faithful_on_residue g hn
  obtain ⟨c, hc, hf⟩ := h.1
  exact (hf x).not_gt ((mul_le_of_le_one_right hc.1.le hx).trans_lt (hc.2.trans_eq e.symm))

end Restriction

section

variable {p : ℕ} [Fact p.Prime] {Z : Type*} [NormedField Z]
  [IsUltrametricDist Z] [CharP Z p] {M : Subfield Z}

variable {Y : Set Z} {S : Set (M ≃+* M)}

include p in
private theorem exists_finite_approximants (hS : S.Finite) (h : ∀ g ∈ S, g ∈ automorphisms Y M) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ,
      ∃ T : Set (M → M), T.Finite ∧
        ∀ w ∈ Subgroup.closure S, ∃ f ∈ T, ∀ x, ‖w x - f x‖ ≤ c^n * ‖x‖ := by
  let A := S ∪ (fun g => g⁻¹) '' S
  have hA : A.Finite := hS.union (hS.image _)
  have le : Subgroup.closure S ≤ automorphisms Y M :=
    (Subgroup.closure_le _).mpr (fun _ => h _)
  have := hA.to_subtype
  obtain ⟨c, hc, e⟩ := IsClose.exists_uniform_bound fun g : A => automorphisms.close <|
    le (show g.val ∈ Subgroup.closure S from g.prop.elim (fun hs => Subgroup.subset_closure hs)
      (by rintro ⟨_, hg, eq⟩; rw [← eq]; exact inv_mem (Subgroup.subset_closure hg)))
  refine ⟨c, hc, ?_⟩
  intro n
  induction n with
  | zero =>
    refine ⟨{0}, Set.finite_singleton _, fun w hw => ⟨0, rfl, fun x => ?_⟩⟩
    simp [automorphisms.norm (le hw)]
  | succ n ih =>
    obtain ⟨T, hT, ih⟩ := ih
    let δ (g : M ≃+* M) (f : M → M) := fun x => g (f x) - f x
    let : Algebra (ZMod p) M := (ZMod.castHom dvd_rfl M).toAlgebra
    let T' := Submodule.span (ZMod p) (insert id (Set.image2 δ A T))
    refine ⟨T', ((hA.image2 δ hT).insert id).submoduleSpan _, fun w hw => ?_⟩
    let P (w : M ≃+* M) := ∃ f ∈ T', ∀ x, ‖w x - f x‖ ≤ c^(n+1) * ‖x‖
    have step (g) (hg : g ∈ A) (v) (hv : v ∈ Subgroup.closure S) :
        P v → P (g * v) := by
      rintro ⟨f, hf, ef⟩
      obtain ⟨u, hu, eu⟩ := ih v hv
      refine ⟨δ g u + f, T'.add_mem (Submodule.subset_span
        (.inr ⟨_, hg, _, hu, rfl⟩)) hf, fun x => ?_⟩
      rw [show (g * v) x - (δ g u + f) x = (g (v x - u x) - (v x - u x)) + (v x - f x) by
        simp [δ]; abel]
      refine Ultrametric.add ((e ⟨g, hg⟩ (v x - u x)).trans ?_) (ef x)
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left (eu x) hc.1.le
    refine Subgroup.closure_induction_left (p := fun w _ => P w) ?_
      (fun g hg => step g (.inl hg)) (fun _ hg => step _ (.inr ⟨_, hg, rfl⟩)) hw
    exact ⟨id, Submodule.subset_span (.inl rfl), fun x => by have := hc.1; simp; positivity⟩

theorem automorphisms.finite_closure {ι : Type*} [Finite ι] {x : ι → M} {a : ℝ}
    (hx : IsPBasis p x) (hb : PMonomialBound p x a) (hY : ∀ i, (x i : Z) ∈ Y)
    (hS : S.Finite) (h : ∀ g ∈ S, g ∈ automorphisms Y M) :
    Finite (Subgroup.closure S) := by
  have le : Subgroup.closure S ≤ automorphisms Y M :=
    (Subgroup.closure_le _).mpr (fun _ => h _)
  obtain ⟨c, hc, ap⟩ := exists_finite_approximants (p := p) hS h
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hc.1.le hc.2).const_mul a
  obtain ⟨n, hn⟩ := (ht.eventually_lt_const (by simp : a * 0 < 1)).exists
  obtain ⟨T, hT, ap⟩ := ap n
  have := hT.to_subtype
  choose f hf ef using fun w : Subgroup.closure S => ap w.1 w.2
  refine Finite.of_injective (fun w => (⟨f w, hf w⟩ : T)) (fun u v huv => Subtype.ext ?_)
  have hu := le u.prop
  have hv := le v.prop
  apply RingEquiv.toRingHom_injective
  refine hx.perturb_unique hb hn (fun y => (automorphisms.norm hu y).le) (fun y => ?_)
    (fun i => (hu.2 _ (hY i)).trans (hv.2 _ (hY i)).symm)
  refine Ultrametric.trans (ef v y) ?_
  rw [norm_sub_rev, ← show f u = f v from congrArg Subtype.val huv]
  exact ef u y

end

variable {Z : Type*} [NormedField Z] {n : ℕ}

theorem norm_map_ratio {W : Type*} [NormedField W]
    (f : W →+* Z) (hf : Isometry f) (a b : Unitriangular n W) :
    ‖Unitriangular.map f a / Unitriangular.map f b‖ = ‖a / b‖ := by
  rw [← map_div]
  exact Unitriangular.norm_map (ContractiveHom.ofIsometry f hf) hf _

variable {D M : Subfield Z}

theorem norm_restrict_ratio [Fact (D ≤ M)] (σ : M ≃+* M) (g : Unitriangular n D) :
    let g' := Unitriangular.map (algebraMap D M) g
    ‖Unitriangular.map (restrictAutomorphism D σ) g / Unitriangular.map D.subtype g‖ =
      ‖Unitriangular.map σ.toRingHom g' / g'‖ := by
  intro g'
  exact norm_map_ratio M.subtype (fun _ _ => rfl) (Unitriangular.map σ.toRingHom g') g'

variable [IsUltrametricDist Z]

private def frameAutomorphisms (g : Unitriangular n M) : Subgroup (M ≃+* M) where
  carrier := {σ | Isometry σ ∧ ‖Unitriangular.map σ.toRingHom g / g‖ ≤ 1}
  one_mem' := ⟨isometry_id, show ‖g / g‖ ≤ 1 by rw [div_self', norm_one]⟩
  mul_mem' {σ τ} := by
    rintro ⟨hs, hs'⟩ ⟨ht, ht'⟩
    exact ⟨hs.comp ht, Unitriangular.norm_div_le_trans
      ((norm_map_ratio σ.toRingHom hs (Unitriangular.map τ.toRingHom g) g).trans_le ht') hs'⟩
  inv_mem' {σ} := by
    rintro ⟨hs, hs'⟩
    refine ⟨fun x y => ?_, ?_⟩
    · rw [← hs.edist_eq]
      simp
    · rw [← norm_map_ratio σ.toRingHom hs, Unitriangular.norm_div_symm]
      rw [← Unitriangular.map_comp, show σ.toRingHom.comp (σ⁻¹).toRingHom = RingHom.id _ from
        RingHom.ext σ.apply_symm_apply]
      exact hs'

variable [Fact (D ≤ M)] {Y : Set Z}

theorem automorphisms.exists_finite_galoisStable [FiniteDimensional D M] [CompleteSpace M]
    (hY : Y ⊆ D) (iso : ∀ γ : Gal(M/D), Isometry γ)
    {p : ℕ} [Fact p.Prime] [CharP Z p] {ι : Type*} [Finite ι] {x : ι → M}
    (hx : IsPBasis p x) (hxY : ∀ i, (x i : Z) ∈ Y)
    {S : Set (M ≃+* M)} (hS : S.Finite) (hd : ∀ σ ∈ S, σ ∈ automorphisms Y M)
    (g : Unitriangular n D)
    (hc : ∀ σ ∈ S, ‖Unitriangular.map
      (restrictAutomorphism D σ) g / Unitriangular.map D.subtype g‖ ≤ 1) :
    ∃ H : Subgroup (M ≃+* M), S ⊆ H ∧ Finite H ∧ IsGaloisStable D H ∧ H ≤ automorphisms Y M ∧
      ∀ σ ∈ H, ‖Unitriangular.map
        (restrictAutomorphism D σ) g / Unitriangular.map D.subtype g‖ ≤ 1 := by
  let i : Gal(M/D) →* (M ≃+* M) := ⟨⟨AlgEquiv.toRingEquiv, rfl⟩, fun _ _ => rfl⟩
  let act := MulAut.conj.comp i
  let T := ⋃ γ, (act γ) '' S
  have hm (γ) (σ) (h : σ ∈ S) : act γ σ ∈ T := Set.mem_iUnion.mpr ⟨γ, _, h, rfl⟩
  let K := frameAutomorphisms (Unitriangular.map (algebraMap D M) g)
  have hK (γ : Gal(M/D)) : γ.toRingEquiv ∈ K := by
    refine ⟨iso γ, ?_⟩
    rw [← Unitriangular.map_comp, show γ.toRingEquiv.toRingHom.comp (algebraMap D M) =
      algebraMap D M from
      RingHom.ext γ.commutes, div_self', norm_one]
  have incl : Subgroup.closure T ≤ automorphisms Y M ⊓ K := by
    refine (Subgroup.closure_le _).mpr (fun τ ht => ?_)
    obtain ⟨γ, σ, hs, rfl⟩ := Set.mem_iUnion.mp ht
    have hk : σ ∈ K := ⟨automorphisms.isometry (hd _ hs),
        (norm_restrict_ratio σ g).symm.trans_le (hc _ hs)⟩
    refine ⟨automorphisms.conj (hd _ hs) γ.toRingEquiv
      ((iso γ).norm_map_of_map_zero (map_zero γ)) (fun x hx => γ.commutes ⟨x, hY hx⟩),
      K.mul_mem (K.mul_mem (hK γ) hk) (K.inv_mem (hK γ))⟩
  obtain ⟨_, hb⟩ := hx.independent.exists_pMonomialBound
  refine ⟨Subgroup.closure T, ?_, automorphisms.finite_closure hx hb hxY
    (Set.finite_iUnion fun _ => hS.image _) (fun _ h => (incl (Subgroup.subset_closure h)).1),
    ?_, incl.trans inf_le_left, fun σ h => (norm_restrict_ratio σ g).trans_le (incl h).2.2⟩
  · intro σ h
    apply Subgroup.subset_closure
    simpa using hm 1 σ h
  · intro γ
    change Subgroup.closure T ≤ (Subgroup.closure T).comap (act γ).toMonoidHom
    refine (Subgroup.closure_le _).mpr (fun τ ht => Subgroup.subset_closure ?_)
    obtain ⟨u, σ, hs, rfl⟩ := Set.mem_iUnion.mp ht
    change act γ (act u σ) ∈ T
    simpa [map_mul] using hm (γ * u) σ hs

end MarkedEmbedding

end OAI.AlgebraicGeometry.Resolution.Arcs
end


namespace OAI.ResBridge
public def m0 : Prop := ∀ {Z : Type} [NormedField Z] [IsUltrametricDist Z] {D : Subfield Z} {σ : D →+* Z}, OAI.AlgebraicGeometry.Resolution.Arcs.MarkedEmbedding.IsClose σ → Isometry σ
end OAI.ResBridge


namespace OMA.R_AlgebraicGeometry_resolution_of_singularities_of_topologicalKrullDim_le_three_R2_H2_R1_H2_R1

def H1 : Prop := OAI.ResBridge.m0

def H2 : Prop := OAI.ResBridge.m0 → ∀ {k K J : Type} [Field k] [PerfectField k] [Fact (ringChar k).Prime] [Field K] [Algebra k K] [Fintype J] (A : Subalgebra k K) [Algebra.FiniteType k A] [IsFractionRing A K] (P : (J → ℕ) → Submodule k K) (a : Submodule k K), OAI.AlgebraicGeometry.Resolution.Graded.IsGrading A P → OAI.AlgebraicGeometry.Resolution.Graded.FiniteHomogeneousSpan A P a → a ≠ 0 → OAI.AlgebraicGeometry.Resolution.Graded.SmoothOff A a → ∃ I : Submodule k K, OAI.AlgebraicGeometry.Resolution.Graded.FiniteHomogeneousSpan A P I ∧ I ≠ 0 ∧ OAI.AlgebraicGeometry.Resolution.Graded.Resolves A a I

theorem main : H1 → H2 → OMA.R_AlgebraicGeometry_resolution_of_singularities_of_topologicalKrullDim_le_three_R2_H2_R1.H2 :=
  fun h1 h2 => h2 h1

end OMA.R_AlgebraicGeometry_resolution_of_singularities_of_topologicalKrullDim_le_three_R2_H2_R1_H2_R1
