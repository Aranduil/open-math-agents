import OMAReductions.R_mo_384850_R1_H2_R1
import Mathlib

-- Credit: @Qwert-ly

noncomputable section
open Classical AlgebraicGeometry CategoryTheory
open OMA.S_mo_384850 OMA.R_mo_384850_R1.Curves
open scoped Polynomial

namespace CurveModel

variable {k : Type} [Field k]

section Regular
open IsLocalRing

variable {B : Type} [CommRing B]

lemma finite_residue (k : Type) [Field k] [Finite k] [Algebra k B] [Algebra.FiniteType k B]
    (q : Ideal B) [q.IsMaximal] : Finite q.ResidueField := by
  have : Algebra.FiniteType k q.ResidueField :=
    Algebra.FiniteType.trans (R := k) (S := B) (A := q.ResidueField)
      inferInstance inferInstance
  have := finite_of_finite_type_of_isJacobsonRing k q.ResidueField
  exact Module.finite_of_finite k

variable [IsDedekindDomain B]

lemma parameter (q : Ideal B) [q.IsPrime] (hq : q ≠ ⊥) :
    ∃ x : B, x ≠ 0 ∧ x ∈ q ∧
      Ideal.span {algebraMap B (Localization.AtPrime q) x} =
        maximalIdeal (Localization.AtPrime q) := by
  let L := Localization.AtPrime q
  have : IsDiscreteValuationRing L :=
    @IsDedekindDomainDvr.is_dvr_at_nonzero_prime B _ _
      (IsDedekindDomain.isDedekindDomainDvr B) q hq inferInstance
  let m := maximalIdeal L
  let z := Submodule.IsPrincipal.generator m
  obtain ⟨⟨x,s⟩,he⟩ := IsLocalization.surj q.primeCompl z
  have hs : Ideal.span {algebraMap B L x} = m := by
    change z * algebraMap B L s.val = algebraMap B L x at he
    rw [← he, Ideal.span_singleton_mul_right_unit (IsLocalization.map_units L s)]
    exact Ideal.span_singleton_generator m
  refine ⟨x,?_,?_,hs⟩
  · intro hx
    apply IsDiscreteValuationRing.not_a_field L
    rw [← show Ideal.span {algebraMap B L x} = maximalIdeal L from hs, hx, map_zero]
    exact Ideal.span_singleton_eq_bot.mpr rfl
  · have hm : algebraMap B L x ∈ m := hs ▸ Ideal.mem_span_singleton_self _
    have hm' : x ∈ m.under B := hm
    rw [show m.under B = q from Localization.AtPrime.under_maximalIdeal] at hm'
    exact hm'

variable (k) [Finite k] [Algebra k B] [Algebra.FiniteType k B]

lemma smooth_at (q : Ideal B) [q.IsMaximal] (hq : q ≠ ⊥) :
    Algebra.IsSmoothAt k q := by
  obtain ⟨x,hx,hxq,hgen⟩ := parameter q hq
  have ht : Transcendental k x := by
    intro ha
    exact (show q.IsPrime from inferInstance).ne_top
      (q.eq_top_of_isUnit_mem hxq (ha.isIntegral.isUnit hx))
  let : Algebra k[X] B := (Polynomial.aeval (R := k) x).toRingHom.toAlgebra
  have : IsScalarTower k k[X] B := IsScalarTower.of_algebraMap_eq
    fun a => ((Polynomial.aeval (R := k) x).commutes a).symm
  have : Algebra.FiniteType k[X] B := Algebra.FiniteType.of_restrictScalars_finiteType k _ _
  have : Algebra.FinitePresentation k[X] B := Algebra.FinitePresentation.of_finiteType.mp
    inferInstance
  have htf : Module.IsTorsionFree k[X] B :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (transcendental_iff_injective.mp ht)
  have : Module.Flat k[X] B := by
    rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout,
      ← Submodule.isTorsionFree_iff_torsion_eq_bot]
    exact htf
  let p := q.under k[X]
  let := Localization.AtPrime.algebraOfLiesOver p q
  have hf : Finite q.ResidueField := finite_residue k q
  have : Finite p.ResidueField :=
    Finite.of_injective _ (algebraMap p.ResidueField q.ResidueField).injective
  have hu : Algebra.IsUnramifiedAt k[X] q := by
    apply (Algebra.isUnramifiedAt_iff_map_eq _ p q).mpr
    refine ⟨inferInstance, le_antisymm ?_ ?_⟩
    · rw [Ideal.map_le_iff_le_comap, IsScalarTower.algebraMap_eq k[X] B,
        ← Ideal.comap_comap]
      change p ≤ Ideal.comap (algebraMap k[X] B)
        ((maximalIdeal (Localization.AtPrime q)).under B)
      rw [Localization.AtPrime.under_maximalIdeal]
    · rw [← hgen, Ideal.span_singleton_le_iff_mem]
      have he : algebraMap k[X] B Polynomial.X = x := Polynomial.aeval_X x
      rw [← he, ← IsScalarTower.algebraMap_apply]
      exact Ideal.mem_map_of_mem _ (show algebraMap k[X] B Polynomial.X ∈ q by rwa [he])
  have he : Algebra.IsEtaleAt k[X] q := Algebra.IsEtaleAt.of_isUnramifiedAt_of_flat q
  exact Algebra.FormallySmooth.comp k k[X] (Localization.AtPrime q)

lemma smooth_affine (hd : ringKrullDim B = 1) :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap k B))) := by
  have : Algebra.FinitePresentation k B := Algebra.FinitePresentation.of_finiteType.mp
    inferInstance
  apply HasRingHomProperty.Spec_iff.mpr
  apply RingHom.smooth_algebraMap.mpr
  refine ⟨Algebra.smoothLocus_eq_univ_iff.mp ?_, inferInstance⟩
  have : JacobsonSpace (PrimeSpectrum B) := by
    have : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := k)
    infer_instance
  by_contra hn
  obtain ⟨q,hq,hc⟩ := nonempty_inter_closedPoints (Set.nonempty_compl.mpr hn)
    (Algebra.isOpen_smoothLocus (R := k) (A := B)).isClosed_compl.isLocallyClosed
  have hm := (PrimeSpectrum.isClosed_singleton_iff_isMaximal q).mp hc
  apply hq
  apply smooth_at k q.asIdeal
  intro h
  have hf := Ring.isField_iff_maximal_bot.mpr (h ▸ hm : (⊥ : Ideal B).IsMaximal)
  exact zero_ne_one ((ringKrullDim_eq_zero_of_isField hf).symm.trans hd)

end Regular

variable {F : Type} [Field F] [Algebra k F]

section Functions
open scoped IntermediateField
open IntermediateField

lemma separating [PerfectField k] [Algebra.EssFiniteType k F] (hd : Algebra.trdeg k F = 1) :
    ∃ t : F, Transcendental k t ∧ Algebra.IsSeparable k⟮t⟯ F := by
  obtain ⟨s,hs,hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k F
  have hc := hs.cardinalMk_eq_trdeg.trans hd
  have hcard : s.card = 1 := by simpa using hc
  obtain ⟨t,rfl⟩ := Finset.card_eq_one.mp hcard
  refine ⟨t,hs.1.transcendental ⟨t,by simp⟩,?_⟩
  rw [Finset.coe_singleton] at hsep
  exact hsep

open scoped IntermediateField.algebraAdjoinAdjoin

structure Chart (k : Type) [Field k] {F : Type} [Field F] [Algebra k F]
    (t : F) (B : Subalgebra k F) : Prop where
  mem : ∀ x : F, x ∈ B ↔ _root_.IsIntegral (Algebra.adjoin k {t}) x
  frac : IsFractionRing B F
  finite : Algebra.FiniteType k B
  dedekind : IsDedekindDomain B
  dim : ringKrullDim B = 1

lemma chart_exists [Algebra.EssFiniteType k F] (t : F) (ht : Transcendental k t)
    (hs : Algebra.IsSeparable k⟮t⟯ F) : ∃ B : Subalgebra k F, Chart k t B := by
  let R := Algebra.adjoin k ({t} : Set F)
  let K := k⟮t⟯
  let B := integralClosure R F
  let e : k[X] ≃ₐ[k] R := Polynomial.algEquivOfTranscendental k t ht
  have : IsPrincipalIdealRing R := IsPrincipalIdealRing.of_surjective e.toRingEquiv e.surjective
  have : Algebra.EssFiniteType K F := .of_comp k K F
  have : Module.Finite K F := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have : Module.Finite R B := IsIntegralClosure.finite R K F B
  have : Algebra.FiniteType k R := Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton t)
  have hfin : Algebra.FiniteType k B :=
    Algebra.FiniteType.trans (R := k) (S := R) (A := B) inferInstance inferInstance
  have hfrac : IsFractionRing B F := IsIntegralClosure.isFractionRing_of_finite_extension R K F B
  have hDed : IsDedekindDomain B := IsIntegralClosure.isDedekindDomain R K F B
  refine ⟨B.restrictScalars k,fun _ => Iff.rfl,hfrac,hfin,hDed,?_⟩
  change ringKrullDim B = 1
  have hinj : Function.Injective (algebraMap R B) := by
    intro x y hxy
    apply Subtype.ext
    have hvxy := congrArg (fun z : B => (z : F)) hxy
    simpa using hvxy
  rw [Ruling.integral_dim (A := R) (B := B) hinj,
    ringKrullDim_eq_of_ringEquiv e.symm.toRingEquiv,
    Polynomial.ringKrullDim_of_isNoetherianRing,ringKrullDim_eq_zero_of_field,zero_add]

lemma both_charts [PerfectField k] [Algebra.EssFiniteType k F] (hd : Algebra.trdeg k F = 1) :
    ∃ (t : F) (B D : Subalgebra k F), t ≠ 0 ∧ Chart k t B ∧ Chart k t⁻¹ D := by
  obtain ⟨t,ht,hs⟩ := separating hd
  have hi : Transcendental k t⁻¹ := fun h => ht (IsAlgebraic.inv_iff.mp h)
  have he : k⟮t⁻¹⟯ = k⟮t⟯ := by
    apply le_antisymm
    · exact adjoin_simple_le_iff.mpr (inv_mem (mem_adjoin_simple_self k t))
    · exact adjoin_simple_le_iff.mpr (by simpa using inv_mem (mem_adjoin_simple_self k t⁻¹))
  obtain ⟨B,hB⟩ := chart_exists t ht hs
  obtain ⟨D,hD⟩ := chart_exists t⁻¹ hi (by rw [he]; exact hs)
  exact ⟨t,B,D,(fun e => ht (by rw [e]; exact isAlgebraic_zero)),hB,hD⟩

end Functions

section Equations

-- Each coefficient in a monic equation is a linear combination of the
-- coordinates 1,t,...,t^n. The same bound works for all generators.
def Bounded (k : Type) [Field k] {F : Type} [Field F] [Algebra k F]
    (t : F) (n : ℕ) (x : F) : Prop :=
  ∃ (m : ℕ) (a : Fin m → k[X]), (∀ i, (a i).natDegree ≤ n) ∧
    x ^ m + ∑ i : Fin m, Polynomial.aeval t (a i) * x ^ (i : ℕ) = 0

lemma bound_one {t x : F} (hx : _root_.IsIntegral (Algebra.adjoin k {t}) x) :
    ∃ N : ℕ, ∀ n ≥ N, Bounded k t n x := by
  obtain ⟨p,hp,he⟩ := hx
  change Polynomial.aeval x p = 0 at he
  choose a ha using fun i : Fin p.natDegree =>
    Algebra.adjoin_mem_exists_aeval k t (p.coeff i).property
  refine ⟨Finset.univ.sup (fun i => (a i).natDegree),fun n hn =>
    ⟨p.natDegree,a,fun i => (Finset.le_sup (f := fun i => (a i).natDegree)
      (Finset.mem_univ i)).trans hn,?_⟩⟩
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree,
    one_smul, add_comm, ← Fin.sum_univ_eq_sum_range] at he
  simp_rw [Algebra.smul_def, Subalgebra.algebraMap_apply, ← ha] at he
  exact he

lemma bound_set {t : F} {B : Subalgebra k F} (h : Chart k t B) :
    ∃ (s : Set F) (N : ℕ), s.Finite ∧ Algebra.adjoin k s = B ∧
      ∀ n ≥ N, ∀ x ∈ s, Bounded k t n x := by
  obtain ⟨s,hs⟩ := B.fg_iff_finiteType.mpr h.finite
  choose N hN using fun x : s => bound_one ((h.mem x).mp
    (hs ▸ (Algebra.subset_adjoin x.property : x.val ∈ Algebra.adjoin k (s : Set F))))
  refine ⟨s,Finset.univ.sup N,s.finite_toSet,hs,?_⟩
  exact fun n hn x hx => hN ⟨x,hx⟩ n
    ((Finset.le_sup (f := N) (Finset.mem_univ _)).trans hn)

lemma reverse_power {t : F} (ht : t ≠ 0) {i n : ℕ} (hi : i ≤ n) :
    (t⁻¹) ^ n * t ^ i = (t⁻¹) ^ (n-i) := by
  have hc : (t⁻¹)^i * t^i = 1 := by rw [inv_pow,inv_mul_cancel₀ (pow_ne_zero i ht)]
  conv_lhs => rw [← Nat.sub_add_cancel hi,pow_add,mul_assoc,hc,mul_one]

lemma reverse_coeff {t : F} (ht : t ≠ 0) {n : ℕ} (p : k[X]) (hp : p.natDegree ≤ n) :
    (t⁻¹) ^ n * Polynomial.aeval t p ∈ Algebra.adjoin k {t⁻¹} := by
  rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
  refine Subalgebra.sum_mem _ fun i hi => ?_
  have hi' := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hp
  rw [mul_smul_comm, reverse_power ht hi']
  exact Subalgebra.smul_mem _ (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton _ _) _) _

lemma reverse_integral {t x : F} (ht : t ≠ 0) {n : ℕ} (hx : Bounded k t n x) :
    _root_.IsIntegral (Algebra.adjoin k {t⁻¹}) ((t⁻¹) ^ n * x) := by
  obtain ⟨m,a,ha,he⟩ := hx
  let R := Algebra.adjoin k ({t⁻¹} : Set F)
  let u := (t⁻¹) ^ n
  have hu : u ∈ R := R.pow_mem (Algebra.self_mem_adjoin_singleton _ _) _
  let b (i : Fin m) : R := ⟨u ^ (m-i.val-1) * (u * Polynomial.aeval t (a i)),
    R.mul_mem (R.pow_mem hu _) (reverse_coeff ht _ (ha i))⟩
  let p := (Polynomial.X : R[X]) ^ m + ∑ i : Fin m, Polynomial.C (b i) * Polynomial.X ^ i.val
  refine ⟨p,Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt b),?_⟩
  change Polynomial.aeval (u*x) p = 0
  unfold p
  rw [map_add,map_pow,Polynomial.aeval_X,mul_pow,map_sum]
  trans u ^ m * (x ^ m + ∑ i : Fin m, Polynomial.aeval t (a i) * x ^ i.val)
  · rw [mul_add,Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul,Polynomial.aeval_C,map_pow,Polynomial.aeval_X,mul_pow]
    change u ^ (m-i.val-1) * (u * _) * (u ^ i.val * _) = _
    have hh : u ^ (m-i.val-1) * u * u ^ i.val = u ^ m := by
      rw [← pow_succ,← pow_add,show m-i.val-1+1+i.val = m by omega]
    rw [← hh]
    ring
  · rw [he,mul_zero]

end Equations

section Coordinates

variable {ι : Type}

lemma scale {R : Type} [CommRing R] [Algebra k R] (v : ι → R) (c : R)
    {p : MvPolynomial ι k} {d : ℕ} (hp : p.IsHomogeneous d) :
    MvPolynomial.aeval (fun i => c * v i) p = c ^ d * MvPolynomial.aeval v p := by
  rw [p.as_sum,map_sum,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [MvPolynomial.aeval_monomial,MvPolynomial.aeval_monomial,
    hp.degree_eq_sum_deg_support ha]
  simp only [Finsupp.prod,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  ring

def Tests (v : ι → F) (I : Ideal (MvPolynomial ι k)) : Prop :=
  ∀ {d : ℕ} {p : MvPolynomial ι k}, 0 < d → p.IsHomogeneous d →
    MvPolynomial.aeval v p = 0 → p ∈ I

lemma kill_powers {v : ι → F} {I : Ideal (MvPolynomial ι k)} [I.IsPrime]
    (H : Tests v I) (t : F) {n : ℕ} (hn : 0 < n)
    (a : ι) (ha : v a = t ^ n) (h : MvPolynomial.X a ∈ I)
    (b : ι) (hb : v b = 1) (j : ℕ) (hj : j ≤ n) (i : ι) (hi : v i = t ^ j)
    (h0 : MvPolynomial.X b ∈ I) : MvPolynomial.X i ∈ I := by
  apply Ideal.IsPrime.mem_of_pow_mem (show I.IsPrime from inferInstance) n
  let r : MvPolynomial ι k := MvPolynomial.X a ^ j * MvPolynomial.X b ^ (n-j)
  have hr : r.IsHomogeneous n := by
    simpa only [Nat.add_sub_of_le hj] using
      (MvPolynomial.isHomogeneous_X_pow (R := k) a j).mul
        (MvPolynomial.isHomogeneous_X_pow b (n-j))
  have hm : r ∈ I := by
    by_cases hj' : j = 0
    · simpa only [r,hj',pow_zero,one_mul,Nat.sub_zero] using I.pow_mem_of_mem h0 n hn
    · exact I.mul_mem_right _ (I.pow_mem_of_mem h _ (Nat.pos_of_ne_zero hj'))
  have hz : MvPolynomial.X i ^ n - r ∈ I := by
    apply H (p := MvPolynomial.X i ^ n - r) hn (show MvPolynomial.X i ^ n - r ∈ MvPolynomial.homogeneousSubmodule ι k n from
      sub_mem (MvPolynomial.isHomogeneous_X_pow _ _) hr)
    simp [r,hi,ha,hb,← pow_mul,mul_comm j n]
  simpa using I.add_mem hz hm

lemma kill_coeff {v : ι → F} {I : Ideal (MvPolynomial ι k)} (t : F) (n : ℕ)
    (h : ∀ j ≤ n, ∃ i, v i = t ^ j ∧ MvPolynomial.X i ∈ I)
    (p : k[X]) (hp : p.natDegree ≤ n) :
    ∃ q : MvPolynomial ι k, q.IsHomogeneous 1 ∧ q ∈ I ∧
      MvPolynomial.aeval v q = Polynomial.aeval t p := by
  choose f hf using fun j : Fin (p.natDegree+1) => h j (by omega)
  let q (j : Fin (p.natDegree+1)) : MvPolynomial ι k :=
    MvPolynomial.C (p.coeff j) * MvPolynomial.X (f j)
  refine ⟨∑ j, q j,MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ =>
    MvPolynomial.isHomogeneous_C_mul_X _ _, I.sum_mem fun j _ =>
      I.mul_mem_left _ (hf j).2,?_⟩
  rw [map_sum, Polynomial.aeval_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ => by simp [q,(hf j).1, Algebra.smul_def]

lemma kill_integral {v : ι → F} {I : Ideal (MvPolynomial ι k)} [I.IsPrime]
    (H : Tests v I) (t : F) (n : ℕ)
    (h : ∀ j ≤ n, ∃ i, v i = t ^ j ∧ MvPolynomial.X i ∈ I)
    (b : ι) (hb : v b = 1) (i : ι) (hi : Bounded k t n (v i)) :
    MvPolynomial.X i ∈ I := by
  obtain ⟨m,a,ha,he⟩ := hi
  have hm : 0 < m := by
    by_contra! e
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero e
    subst m
    norm_num at he
  choose q hq hI hv using fun j => kill_coeff t n h (a j) (ha j)
  let r (j : Fin m) := q j * MvPolynomial.X i ^ j.val * MvPolynomial.X b ^ (m-j.val-1)
  have hr (j : Fin m) : (r j).IsHomogeneous m := by
    have hq' : (q j).IsHomogeneous 1 := hq j
    have hh := (hq'.mul (MvPolynomial.isHomogeneous_X_pow i j.val)).mul
      (MvPolynomial.isHomogeneous_X_pow b (m-j.val-1))
    rwa [show 1+j.val+(m-j.val-1) = m by omega] at hh
  have hs : ∑ j, r j ∈ I := I.sum_mem fun j _ =>
    I.mul_mem_right _ (I.mul_mem_right _ (hI j))
  apply Ideal.IsPrime.mem_of_pow_mem (show I.IsPrime from inferInstance) m
  apply (I.add_mem_iff_left hs).mp
  apply H hm ((MvPolynomial.isHomogeneous_X_pow i m).add
    (MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => hr j))
  simp only [map_add,map_pow,map_sum,r,map_mul,MvPolynomial.aeval_X,hv,hb,one_pow,mul_one]
  exact he

local instance {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra

lemma some_variable {N : ℕ} (x : Proj (projectiveGrading k N)) :
    ∃ i, x ∈ Proj.basicOpen (projectiveGrading k N) (MvPolynomial.X i) := by
  obtain ⟨d,p,hd,hp,hx,-⟩ := OMA.R_mo_384850_R1_H2_R1.positive_basic
    (projectiveGrading k N) (U := ⊤) (x := x) trivial
  let I := x.asHomogeneousIdeal.toIdeal
  by_contra h
  have hall (i : Fin (N+1)) : MvPolynomial.X i ∈ I := by
    by_contra hn
    exact h ⟨i,hn⟩
  let f := Ideal.Quotient.mkₐ k I
  have he : f = MvPolynomial.aeval (fun _ => (0 : MvPolynomial (Fin (N+1)) k ⧸ I)) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [MvPolynomial.aeval_X]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hall i)
  apply hx
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change f p = 0
  rw [he]
  simpa [zero_pow hd.ne'] using scale (fun _ : Fin (N+1) =>
    (0 : MvPolynomial (Fin (N+1)) k ⧸ I)) 0 (p := p) (d := d) hp

end Coordinates

section Projective

local instance {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
open HomogeneousLocalization
variable {N : ℕ} {B : Subalgebra k F}

lemma range_on_open {U V X : Scheme.{0}} (g : U ⟶ V) (j : V ⟶ X)
    [IsClosedImmersion g] [IsOpenImmersion j] {x : X}
    (hx : x ∈ closure (Set.range (g ≫ j))) (hj : x ∈ Set.range j) :
    x ∈ Set.range (g ≫ j) := by
  obtain ⟨y,rfl⟩ := hj
  have hh : y ∈ j ⁻¹' closure (Set.range (g ≫ j)) := hx
  have he : Set.range (g ≫ j) = j '' Set.range g := by
    rw [← Set.range_comp]
    rfl
  rw [j.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage j.continuous,
    he,Set.preimage_image_eq _ j.isOpenEmbedding.injective,
    g.isClosedMap.isClosed_range.closure_eq] at hh
  rw [he]
  exact Set.mem_image_of_mem j hh

lemma ker_reduced {U X : Scheme.{0}} [AlgebraicGeometry.IsReduced U] (f : U ⟶ X) [QuasiCompact f] :
    Scheme.IdealSheafData.vanishingIdeal f.ker.support = f.ker := by
  rw [Scheme.IdealSheafData.vanishingIdeal_support]
  apply Scheme.IdealSheafData.ext
  funext V
  rw [Scheme.IdealSheafData.radical_ideal, f.ker_apply]
  apply Ideal.radical_eq_iff.mpr
  rintro a ⟨n,hn⟩
  rw [RingHom.mem_ker,map_pow] at hn
  exact RingHom.mem_ker.mpr (IsNilpotent.eq_zero ⟨n,hn⟩)

lemma common_image {U V X : Scheme.{0}} [AlgebraicGeometry.IsReduced U] [AlgebraicGeometry.IsReduced V]
    (f : U ⟶ X) (g : V ⟶ X) [QuasiCompact f] [QuasiCompact g]
    [IsImmersion f] [IsImmersion g] (h : closure (Set.range f) = closure (Set.range g)) :
    ∃ j : V ⟶ f.image, IsOpenImmersion j ∧ j ≫ f.imageι = g := by
  have he : f.ker.support = g.ker.support := by
    apply SetLike.coe_injective
    rw [Scheme.Hom.support_ker, Scheme.Hom.support_ker,h]
  have hk : f.ker = g.ker := by rw [← ker_reduced f,he,ker_reduced g]
  change ∃ j : V ⟶ f.ker.subscheme, IsOpenImmersion j ∧ j ≫ f.ker.subschemeι = g
  rw [hk]
  exact ⟨g.toImage,inferInstance,g.toImage_imageι⟩

variable (v : Fin (N+1) → B) (i : Fin (N+1)) (hi : v i = 1)

def dehom (hi : v i = 1) :
    Away (projectiveGrading k N) (MvPolynomial.X i) →+* B :=
  let e := (MvPolynomial.aeval (R := k) v).toRingHom
  (Localization.awayLift e (MvPolynomial.X i) (by
    change IsUnit (MvPolynomial.aeval v (MvPolynomial.X i))
    rw [MvPolynomial.aeval_X,hi]
    exact isUnit_one)).comp (algebraMap _ (Localization.Away (MvPolynomial.X i)))

lemma dehom_mk {p : MvPolynomial (Fin (N+1)) k} {d : ℕ}
    (hp : p ∈ projectiveGrading k N d) :
    dehom v i hi (Away.isLocalizationElem (𝒜 := projectiveGrading k N)
      (f := MvPolynomial.X i) (d := 1) (g := p) (e := d)
      (MvPolynomial.isHomogeneous_X k i) hp) = MvPolynomial.aeval v p := by
  let e := (MvPolynomial.aeval (R := k) v).toRingHom
  have he : e (MvPolynomial.X i) * 1 = 1 := by
    change MvPolynomial.aeval v (MvPolynomial.X i) * 1 = 1
    rw [MvPolynomial.aeval_X,hi,one_mul]
  unfold dehom
  simp only [RingHom.comp_apply,HomogeneousLocalization.algebraMap_apply,
    Away.isLocalizationElem]
  exact (Localization.awayLift_mk e _ (p ^ 1) 1 he d).trans (by simp [e])

lemma dehom_C (c : k) :
    dehom v i hi (fromZeroRingHom (projectiveGrading k N) _
      (constantPolynomial k N c)) = algebraMap k B c := by
  let e := (MvPolynomial.aeval (R := k) v).toRingHom
  have he : e (MvPolynomial.X i) * 1 = 1 := by
    change MvPolynomial.aeval v (MvPolynomial.X i) * 1 = 1
    rw [MvPolynomial.aeval_X,hi,one_mul]
  have hu := isUnit_iff_exists_inv.mpr ⟨(1 : B),he⟩
  change IsLocalization.Away.lift (MvPolynomial.X i) hu
    (algebraMap (MvPolynomial (Fin (N+1)) k) (Localization.Away (MvPolynomial.X i))
      (MvPolynomial.C c)) = _
  rw [IsLocalization.Away.lift_eq]
  exact MvPolynomial.aeval_C v c

lemma dehom_surjective (hv : Algebra.adjoin k (Set.range (fun j => (v j : F))) = B) :
    Function.Surjective (dehom v i hi) := by
  intro b
  have hb : b.val ∈ (MvPolynomial.aeval (R := k) (fun j => (v j : F))).range := by
    rw [MvPolynomial.aeval_range,hv]
    exact b.property
  obtain ⟨p,hp⟩ := hb
  have he : MvPolynomial.aeval v p = b := by
    apply Subtype.ext
    change B.val (MvPolynomial.aeval v p) = _
    rw [MvPolynomial.comp_aeval_apply]
    exact hp
  rw [← he]
  clear he hp
  induction p using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C]; exact ⟨_,dehom_C v i hi a⟩
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    exact ⟨a+b,by rw [map_add,ha,hb,map_add]⟩
  | mul_X p j hp =>
    obtain ⟨a,ha⟩ := hp
    have hj := dehom_mk v i hi (d := 1) (p := MvPolynomial.X j)
      (MvPolynomial.isHomogeneous_X k j)
    exact ⟨a * Away.isLocalizationElem (𝒜 := projectiveGrading k N)
      (f := MvPolynomial.X i) (d := 1) (g := MvPolynomial.X j) (e := 1)
      (MvPolynomial.isHomogeneous_X k i) (MvPolynomial.isHomogeneous_X k j),
      by rw [map_mul,ha,hj,map_mul]⟩

lemma closure_test {U : Scheme.{0}} (f : U ⟶ Proj (projectiveGrading k N))
    (w : Fin (N+1) → F)
    (h : ∀ {d : ℕ} {p : MvPolynomial (Fin (N+1)) k}, 0 < d → p.IsHomogeneous d →
      ((∃ y, f y ∈ Proj.basicOpen (projectiveGrading k N) p) ↔ MvPolynomial.aeval w p ≠ 0))
    (x : Proj (projectiveGrading k N)) :
    x ∈ closure (Set.range f) ↔ Tests w x.asHomogeneousIdeal.toIdeal := by
  constructor
  · intro hx d p hd hp he
    by_contra hn
    obtain ⟨_,hy,y,rfl⟩ := mem_closure_iff.mp hx _
      (Proj.basicOpen (projectiveGrading k N) p).isOpen hn
    exact (h hd hp).mp ⟨y,hy⟩ he
  · intro H
    apply mem_closure_iff.mpr
    intro W ho hx
    obtain ⟨d,p,hd,hp,hx',hsub⟩ := OMA.R_mo_384850_R1_H2_R1.positive_basic
      (projectiveGrading k N) (U := ⟨W,ho⟩) hx
    obtain ⟨y,hy⟩ := (h (p := p) hd hp).mpr (fun he => hx' (H hd hp he))
    exact ⟨f y,hsub hy,y,rfl⟩

lemma project_chart (w : Fin (N+1) → F) (i : Fin (N+1)) (hi : w i = 1)
    (hw : Algebra.adjoin k (Set.range w) = B) :
    ∃ f : Spec (.of B) ⟶ projectiveSpace k N, IsImmersion f ∧
      f ≫ projectiveSpaceMap k N = Spec.map (CommRingCat.ofHom (algebraMap k B)) ∧
      ∀ x : Proj (projectiveGrading k N),
        (x ∈ closure (Set.range f) ↔ Tests w x.asHomogeneousIdeal.toIdeal) ∧
        (x ∈ closure (Set.range f) →
          x ∈ Proj.basicOpen (projectiveGrading k N) (MvPolynomial.X i) → x ∈ Set.range f) := by
  change ∃ f : Spec (.of B) ⟶ Proj (projectiveGrading k N),
    IsImmersion f ∧
      f ≫ (Proj.toSpecZero (projectiveGrading k N) ≫
        Spec.map (CommRingCat.ofHom (constantPolynomial k N))) =
        Spec.map (CommRingCat.ofHom (algebraMap k B)) ∧
      ∀ x : Proj (projectiveGrading k N),
        (x ∈ closure (Set.range f) ↔ Tests w x.asHomogeneousIdeal.toIdeal) ∧
        (x ∈ closure (Set.range f) →
          x ∈ Proj.basicOpen (projectiveGrading k N) (MvPolynomial.X i) → x ∈ Set.range f)
  let v (j : Fin (N+1)) : B := ⟨w j,by rw [← hw]; exact Algebra.subset_adjoin (Set.mem_range_self j)⟩
  have hv : v i = 1 := Subtype.ext hi
  let g := Spec.map (CommRingCat.ofHom (dehom v i hv))
  have hg : IsClosedImmersion g := IsClosedImmersion.spec_of_surjective _
    (dehom_surjective v i hv hw)
  have hx : MvPolynomial.X i ∈ projectiveGrading k N 1 := MvPolynomial.isHomogeneous_X k i
  let j : Spec (.of (Away (projectiveGrading k N) (MvPolynomial.X i))) ⟶
      Proj (projectiveGrading k N) :=
    Proj.awayι (projectiveGrading k N) (MvPolynomial.X i) hx Nat.one_pos
  have hjopen : IsOpenImmersion j := by
    change IsOpenImmersion (Proj.awayι (projectiveGrading k N) (MvPolynomial.X i) hx Nat.one_pos)
    infer_instance
  refine ⟨g ≫ j,inferInstance,?_,fun x => ⟨?_,?_⟩⟩
  · unfold j g
    rw [Category.assoc,Proj.awayι_toSpecZero_assoc,← Spec.map_comp,← Spec.map_comp]
    congr 1
    ext c
    simpa using congrArg (fun x : B => (x : F)) (dehom_C v i hv c)
  · apply closure_test _ w
    intro d p hd hp
    have hh := Proj.awayι_preimage_basicOpen (𝒜 := projectiveGrading k N)
      hx Nat.one_pos (g := p) (m' := d) hp hd
    let z := Away.isLocalizationElem (𝒜 := projectiveGrading k N) hx (g := p) (e := d) hp
    have hz : B.val (dehom v i hv z) = MvPolynomial.aeval w p := by
      rw [show dehom v i hv z = MvPolynomial.aeval v p from
        dehom_mk v i hv (p := p) (d := d) hp,MvPolynomial.comp_aeval_apply]
      rfl
    have he (y : PrimeSpectrum B) : (g ≫ j) y ∈ Proj.basicOpen (projectiveGrading k N) p ↔
        dehom v i hv z ∉ y.asIdeal := by
      change g y ∈ j ⁻¹ᵁ Proj.basicOpen (projectiveGrading k N) p ↔ _
      unfold j
      rw [hh]
      rfl
    rw [show (∃ y, (g ≫ j) y ∈ Proj.basicOpen (projectiveGrading k N) p) ↔
        (∃ y, dehom v i hv z ∉ y.asIdeal) from exists_congr fun y => he y,
      show MvPolynomial.aeval w p = B.val (dehom v i hv z) from hz.symm]
    constructor
    · rintro ⟨y,hy⟩ h
      apply hy
      rw [show dehom v i hv z = 0 from Subtype.ext h]
      exact y.asIdeal.zero_mem
    · intro h
      refine ⟨⟨⊥,inferInstance⟩,fun he' => h ?_⟩
      rw [show dehom v i hv z = 0 from he',map_zero]
  · intro h hj
    apply range_on_open g j h
    change x ∈ j.opensRange
    unfold j
    rw [Proj.opensRange_awayι]
    exact hj

end Projective

section Embedding

open scoped BigOperators
local instance {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra

omit [Field F] in
lemma enumerate {S : Set F} (hs : S.Finite) (hn : S.Nonempty) :
    ∃ (N : ℕ) (w : Fin (N+1) → F), Set.range w = S := by
  let := hs.fintype
  have : Nonempty S := hn.to_subtype
  obtain ⟨N,hN⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := S)).ne'
  let e := (Fintype.equivFinOfCardEq hN).symm
  refine ⟨N,fun i => (e i).val,Set.ext fun x => ⟨?_,?_⟩⟩
  · rintro ⟨i,rfl⟩
    exact (e i).property
  · intro hx
    exact ⟨e.symm ⟨x,hx⟩,by simp⟩

variable {B D : Subalgebra k F} {t : F}

lemma Chart.pow_mem (h : Chart k t B) (j : ℕ) : t ^ j ∈ B := by
  apply B.pow_mem
  apply (h.mem t).mpr
  exact isIntegral_algebraMap (x := (⟨t,Algebra.self_mem_adjoin_singleton k t⟩ :
    Algebra.adjoin k {t}))

lemma coordinates (ht : t ≠ 0) (hB : Chart k t B) (hD : Chart k t⁻¹ D) :
    ∃ (N n : ℕ) (w : Fin (N+1) → F), 0 < n ∧
      (∀ j ≤ n, ∃ i, w i = t ^ j) ∧
      Algebra.adjoin k (Set.range w) = B ∧
      Algebra.adjoin k (Set.range (fun i => (t⁻¹)^n * w i)) = D ∧
      ∀ i, (∃ j ≤ n, w i = t ^ j) ∨ Bounded k t n (w i) ∨
        Bounded k t⁻¹ n ((t⁻¹)^n * w i) := by
  obtain ⟨s,l,hs,es,bs⟩ := bound_set hB
  obtain ⟨r,m,hr,er,br⟩ := bound_set hD
  let n := l+m+1
  have Hs := bs n (by omega)
  have Hr := br n (by omega)
  let S := ((fun j : ℕ => t ^ j) '' Set.Iic n) ∪ s ∪ ((fun x => t ^ n * x) '' r)
  have hpow (j : ℕ) (hj : j ≤ n) : t ^ j ∈ S := Or.inl (Or.inl ⟨j,hj,rfl⟩)
  have hf : S.Finite := (((Set.finite_Iic n).image _).union hs).union (hr.image _)
  obtain ⟨N,w,hw⟩ := enumerate hf ⟨_,hpow n le_rfl⟩
  have hc (y : F) : (t⁻¹)^n * (t^n*y) = y := by
    rw [inv_pow,inv_mul_cancel_left₀ (pow_ne_zero n ht)]
  refine ⟨N,n,w,by omega,fun j hj => (show t^j ∈ Set.range w by rw [hw]; exact hpow j hj),
    ?_,?_,?_⟩
  · rw [hw]
    refine le_antisymm (Algebra.adjoin_le ?_) ?_
    · rintro x ((⟨j,hj,rfl⟩ | hx) | ⟨y,hy,rfl⟩)
      · exact hB.pow_mem _
      · exact (show s ⊆ B from es ▸ Algebra.subset_adjoin) hx
      · apply (hB.mem _).mpr
        have hrev := reverse_integral (t := t⁻¹) (inv_ne_zero ht) (Hr y hy)
        rw [inv_inv] at hrev
        exact hrev
    · rw [← es]
      exact Algebra.adjoin_mono (fun _ hx => Or.inl (Or.inr hx))
  · refine le_antisymm (Algebra.adjoin_le ?_) ?_
    · rintro _ ⟨i,rfl⟩
      change (t⁻¹)^n * w i ∈ (D : Set F)
      have hi : w i ∈ S := hw ▸ Set.mem_range_self i
      rcases hi with ((⟨j,hj,he⟩ | hx) | ⟨y,hy,he⟩)
      · rw [← he, reverse_power ht hj]
        exact hD.pow_mem _
      · exact (hD.mem _).mpr (reverse_integral ht (Hs _ hx))
      · rw [← he,hc]
        exact (show r ⊆ D from er ▸ Algebra.subset_adjoin) hy
    · rw [← er]
      apply Algebra.adjoin_mono
      intro y hy
      obtain ⟨i,hi⟩ : t^n*y ∈ Set.range w := hw.symm ▸ (show t^n*y ∈ S from Or.inr ⟨y,hy,rfl⟩)
      exact ⟨i,by change (t⁻¹)^n * w i = y; rw [hi,hc]⟩
  · intro i
    have hi : w i ∈ S := hw ▸ Set.mem_range_self i
    rcases hi with ((⟨j,hj,he⟩ | hx) | ⟨y,hy,he⟩)
    · exact Or.inl ⟨j,hj,he.symm⟩
    · exact Or.inr (Or.inl (Hs _ hx))
    · exact Or.inr (Or.inr (by rw [← he,hc]; exact Hr y hy))

lemma tests_scale {ι : Type} (w : ι → F) (c : F) (hc : c ≠ 0)
    (I : Ideal (MvPolynomial ι k)) :
    Tests w I ↔ Tests (fun i => c * w i) I := by
  constructor
  · intro H d p hd hp he
    rw [scale w c hp] at he
    exact H hd hp ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hc))
  · intro H d p hd hp he
    exact H hd hp (by rw [scale w c hp,he,mul_zero])

lemma covers {N n : ℕ} (ht : t ≠ 0) (hn : 0 < n)
    (w : Fin (N+1) → F) (hp : ∀ j ≤ n, ∃ i, w i = t ^ j)
    (hcase : ∀ i, (∃ j ≤ n, w i = t ^ j) ∨ Bounded k t n (w i) ∨
        Bounded k t⁻¹ n ((t⁻¹)^n * w i))
    (a b : Fin (N+1)) (ha : w a = t^n) (hb : w b = 1)
    (x : Proj (projectiveGrading k N)) (H : Tests w x.asHomogeneousIdeal.toIdeal) :
    x ∈ Proj.basicOpen (projectiveGrading k N) (MvPolynomial.X b) ∨
    x ∈ Proj.basicOpen (projectiveGrading k N) (MvPolynomial.X a) := by
  let I := x.asHomogeneousIdeal.toIdeal
  have : I.IsPrime := x.isPrime
  let v := fun i => (t⁻¹)^n * w i
  have hv : v a = 1 := by simp [v,ha,inv_pow,ht]
  by_contra h
  have h0 : MvPolynomial.X b ∈ I := by by_contra hh; exact h (Or.inl hh)
  have h1 : MvPolynomial.X a ∈ I := by by_contra hh; exact h (Or.inr hh)
  have kill := fun j hj i hi => kill_powers H t hn a ha h1 b hb j hj i hi h0
  have hp' (j : ℕ) (hj : j ≤ n) : ∃ i, w i = t^j ∧ MvPolynomial.X i ∈ I := by
    obtain ⟨i,hi⟩ := hp j hj
    exact ⟨i,hi,kill j hj i hi⟩
  have hv' (j : ℕ) (hj : j ≤ n) : ∃ i, v i = (t⁻¹)^j ∧ MvPolynomial.X i ∈ I := by
    obtain ⟨i,hi,hm⟩ := hp' (n-j) (by omega)
    exact ⟨i,by unfold v; rw [hi,reverse_power ht (Nat.sub_le _ _),Nat.sub_sub_self hj],hm⟩
  obtain ⟨i,hi⟩ := some_variable x
  apply hi
  rcases hcase i with (⟨j,hj,he⟩ | he | he)
  · exact kill j hj i he
  · exact kill_integral H t n hp' b hb i he
  · have Hv : Tests v I := (tests_scale w _ (pow_ne_zero n (inv_ne_zero ht)) I).mp H
    exact kill_integral Hv t⁻¹ n hv' a hv i he

lemma embed (ht : t ≠ 0) (hB : Chart k t B) (hD : Chart k t⁻¹ D) :
    ∃ (C : Over (Spec (.of k))) (j : Spec (.of B) ⟶ C.left) (l : Spec (.of D) ⟶ C.left),
      ProjectiveOver C ∧ IsOpenImmersion j ∧ IsOpenImmersion l ∧ IsDominant j ∧
      j ≫ C.hom = Spec.map (CommRingCat.ofHom (algebraMap k B)) ∧
      l ≫ C.hom = Spec.map (CommRingCat.ofHom (algebraMap k D)) ∧
      ∀ x : C.left, x ∈ Set.range j ∨ x ∈ Set.range l := by
  obtain ⟨N,n,w,hn,hp,hw,hv,hh⟩ := coordinates ht hB hD
  obtain ⟨a,ha⟩ := hp n le_rfl
  obtain ⟨b,hb⟩ := hp 0 (Nat.zero_le _)
  rw [pow_zero] at hb
  let v := fun i => (t⁻¹)^n * w i
  have hva : v a = 1 := by simp [v,ha,inv_pow,ht]
  obtain ⟨f,hf,ef,Hf⟩ := project_chart w b hb hw
  obtain ⟨g,hg,eg,Hg⟩ := project_chart v a hva hv
  have := proper_proj (K := k) N
  have : QuasiSeparatedSpace (projectiveSpace k N) :=
    quasiSeparatedSpace_of_quasiSeparated (projectiveSpaceMap k N)
  have he : closure (Set.range f) = closure (Set.range g) := by
    ext x
    exact ((Hf x).1).trans
      ( (tests_scale (k := k) w ((t⁻¹)^n) (pow_ne_zero n (inv_ne_zero ht))
          (x.asHomogeneousIdeal.toIdeal)).trans ((Hg x).1).symm )
  obtain ⟨l,hl,el⟩ := common_image f g he
  let C := Over.mk (f.imageι ≫ projectiveSpaceMap k N)
  refine ⟨C,f.toImage,l,⟨N,f.imageι,inferInstance,rfl⟩,inferInstance,hl,inferInstance,
    ?_,?_,?_⟩
  · exact (f.toImage_imageι_assoc _).trans ef
  · change l ≫ f.imageι ≫ _ = _
    rw [← Category.assoc,el,eg]
  · intro y
    let x := f.imageι y
    have hx : x ∈ closure (Set.range f) := by
      rw [← f.support_ker, ← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨y,rfl⟩
    rcases covers ht hn w hp hh a b ha hb x ((Hf x).1.mp hx) with h | h
    · obtain ⟨z,hz⟩ := (Hf x).2 hx h
      left
      refine ⟨z,f.imageι.isEmbedding.injective ?_⟩
      rw [← Scheme.Hom.comp_apply,f.toImage_imageι]
      exact hz
    · obtain ⟨z,hz⟩ := (Hg x).2 (he ▸ hx) h
      right
      refine ⟨z,f.imageι.isEmbedding.injective ?_⟩
      rw [← Scheme.Hom.comp_apply,el]
      exact hz

end Embedding

section BaseChange
open scoped TensorProduct nonZeroDivisors
open CategoryTheory.Limits

variable {A : Type} [CommRing A] [IsDomain A] [Algebra k A]

lemma tensor_reduced [Finite k] (K : Type) [Field K] [Algebra k K] :
    _root_.IsReduced (K ⊗[k] A) := by
  let := Fintype.ofFinite k
  let f := FiniteField.frobeniusAlgHom k K
  let g := FiniteField.frobeniusAlgHom k A
  have hg : Function.Injective g := by
    intro x y h
    apply sub_eq_zero.mp
    apply (isReduced_iff_pow_one_lt (Fintype.card k) Fintype.one_lt_card).mp
      (inferInstance : _root_.IsReduced A) (x-y)
    change g (x-y) = 0
    rw [map_sub,h,sub_self]
  let φ := Algebra.TensorProduct.map f g
  have hi : Function.Injective φ :=
    TensorProduct.map_injective_of_flat_flat f.toLinearMap g.toLinearMap f.injective hg
  have he : φ = FiniteField.frobeniusAlgHom k (K ⊗[k] A) := by
    apply AlgHom.toLinearMap_injective
    apply TensorProduct.ext'
    intro a b
    change Algebra.TensorProduct.map f g (a ⊗ₜ[k] b) = (a ⊗ₜ[k] b) ^ Fintype.card k
    rw [Algebra.TensorProduct.map_tmul,Algebra.TensorProduct.tmul_pow]
    rfl
  apply (isReduced_iff_pow_one_lt (Fintype.card k) Fintype.one_lt_card).mpr
  intro x hx
  apply hi
  rw [map_zero,he]
  exact hx

include A in
lemma tensor_frac (K : Type) [Field K] [Algebra k K] [IsDomain (K ⊗[k] A)]
    [Algebra A F] [IsScalarTower k A F] [IsFractionRing A F] :
    IsDomain (K ⊗[k] F) := by
  let h := Algebra.TensorProduct.map (AlgHom.id k K) (IsScalarTower.toAlgHom k A F)
  let : Algebra (K ⊗[k] A) (K ⊗[k] F) := h.toRingHom.toAlgebra
  have : IsScalarTower K (K ⊗[k] A) (K ⊗[k] F) := IsScalarTower.of_algebraMap_eq fun x => by
    change x ⊗ₜ[k] (1 : F) = h (x ⊗ₜ[k] (1 : A))
    simp [h]
  let r : A →ₐ[k] K ⊗[k] A := Algebra.TensorProduct.includeRight
  have hr : Function.Injective r :=
    Algebra.TensorProduct.includeRight_injective (algebraMap k K).injective
  have : IsLocalization ((nonZeroDivisors A).map r) (K ⊗[k] F) := by
    apply IsLocalization.tensorProduct_tensorProduct_right k K (nonZeroDivisors A) F
    ext x
    change h ((1 : K) ⊗ₜ[k] x) = (1 : K) ⊗ₜ[k] (algebraMap A F x)
    simp [h]
  apply IsLocalization.isDomain_of_le_nonZeroDivisors (K ⊗[k] F)
    (M := (nonZeroDivisors A).map r)
  rintro _ ⟨x,hx,rfl⟩
  exact mem_nonZeroDivisors_of_ne_zero (fun he => nonZeroDivisors.ne_zero hx
    (hr (he.trans (map_zero r).symm)))

variable [Finite k]

include A in
lemma tensor_chart [Algebra A F] [IsScalarTower k A F] [IsFractionRing A F]
    [GeometricallyIrreducible (Spec.map (CommRingCat.ofHom (algebraMap k A)))]
    (K : Type) [Field K] [Algebra k K] (B : Subalgebra k F) :
    IsDomain (K ⊗[k] B) := by
  let f : Spec (.of A) ⟶ Spec (.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k A))
  let y : Spec (.of K) ⟶ Spec (.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k K))
  let P : Scheme.{0} := pullback y f
  have hir : IrreducibleSpace P :=
    GeometricallyIrreducible.geometrically_irreducibleSpace (f := f) y _ _
      (IsPullback.of_hasPullback y f).flip
  have : IrreducibleSpace (Spec (.of (K ⊗[k] A))) :=
    (pullbackSpecIso k K A).hom.homeomorph.surjective.irreducibleSpace
      (pullbackSpecIso k K A).hom.continuous
  have : _root_.IsReduced (K ⊗[k] A) := tensor_reduced K
  have : IsDomain (K ⊗[k] A) := (affine_isIntegral_iff _).mp
    (isIntegral_of_irreducibleSpace_of_isReduced (Spec (.of (K ⊗[k] A))))
  have : IsDomain (K ⊗[k] F) := tensor_frac (A := A) K
  let u := Algebra.TensorProduct.map (AlgHom.id k K) B.val
  have hu : Function.Injective u :=
    TensorProduct.map_injective_of_flat_flat (LinearMap.id (R := k) (M := K))
      B.val.toLinearMap Function.injective_id Subtype.val_injective
  exact hu.isDomain u.toRingHom

include A in
lemma geometric_chart [Algebra A F] [IsScalarTower k A F] [IsFractionRing A F]
    [GeometricallyIrreducible (Spec.map (CommRingCat.ofHom (algebraMap k A)))]
    (B : Subalgebra k F) :
    GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap k B))) := by
  constructor
  intro K _ y Z u v H
  let g := Spec.preimage y
  let : Algebra k K := g.hom.toAlgebra
  have he : Spec.map (CommRingCat.ofHom (algebraMap k K)) = y := Spec.map_preimage y
  have : IsDomain (K ⊗[k] B) := tensor_chart (A := A) K B
  let e : Z ≅ Spec (.of (K ⊗[k] B)) :=
    (show IsPullback v u (Spec.map (CommRingCat.ofHom (algebraMap k K)))
      (Spec.map (CommRingCat.ofHom (algebraMap k B))) by rw [he]; exact H.flip).isoPullback ≪≫
      pullbackSpecIso k K B
  exact AlgebraicGeometry.IsIntegral.of_isIso e.inv

lemma irreducible_of_dense {U X : Scheme.{0}} (j : U ⟶ X) [IrreducibleSpace U]
    (hj : DenseRange j) : IrreducibleSpace X := by
  apply (irreducibleSpace_def _).mpr
  have h := ((IrreducibleSpace.isIrreducible_univ U).image j j.continuous.continuousOn).closure
  rw [Set.image_univ,denseRange_iff_closure_range.mp hj] at h
  exact h

lemma reduced_cover {U V X : Scheme.{0}} (j : U ⟶ X) (l : V ⟶ X)
    [IsOpenImmersion j] [IsOpenImmersion l] [AlgebraicGeometry.IsReduced U] [AlgebraicGeometry.IsReduced V]
    (cover : ∀ x, x ∈ Set.range j ∨ x ∈ Set.range l) : AlgebraicGeometry.IsReduced X := by
  have (x : X) : _root_.IsReduced (X.presheaf.stalk x) := by
    rcases cover x with (⟨z,rfl⟩ | ⟨z,rfl⟩)
    · exact isReduced_of_injective _ (asIso (j.stalkMap z)).commRingCatIsoToRingEquiv.injective
    · exact isReduced_of_injective _ (asIso (l.stalkMap z)).commRingCatIsoToRingEquiv.injective
  exact isReduced_of_isReduced_stalk _

omit [Finite k] in
lemma global_integral {U V X : Scheme.{0}} (g : X ⟶ Spec (.of k))
    (j : U ⟶ X) (l : V ⟶ X) [IsOpenImmersion j] [IsOpenImmersion l]
    [AlgebraicGeometry.IsIntegral U] [IsDominant j] [GeometricallyIntegral (j ≫ g)]
    [GeometricallyIntegral (l ≫ g)]
    (cover : ∀ x, x ∈ Set.range j ∨ x ∈ Set.range l) : GeometricallyIntegral g := by
  have : IrreducibleSpace X := irreducible_of_dense j j.denseRange
  constructor
  intro K _ y Z a b H
  have hy : Flat y := by
    let φ := Spec.preimage y
    let := φ.hom.toAlgebra
    have hf : Flat (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
      Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
    exact (show Spec.map (CommRingCat.ofHom (algebraMap k K)) = y from
      Spec.map_preimage y) ▸ hf
  have : Flat a := MorphismProperty.of_isPullback (P := @Flat) H.flip hy
  have hu : AlgebraicGeometry.IsIntegral (pullback a j) :=
    GeometricallyIntegral.geometrically_isIntegral (f := j ≫ g) y _ _
      ((IsPullback.of_hasPullback a j).flip.paste_vert H)
  have hv : AlgebraicGeometry.IsIntegral (pullback a l) :=
    GeometricallyIntegral.geometrically_isIntegral (f := l ≫ g) y _ _
      ((IsPullback.of_hasPullback a l).flip.paste_vert H)
  have : AlgebraicGeometry.IsReduced Z := reduced_cover (pullback.fst a j) (pullback.fst a l) fun z => by
    rw [Scheme.Pullback.range_fst,Scheme.Pullback.range_fst]
    exact cover (a z)
  have hd : DenseRange (pullback.fst a j) := by
    intro z
    obtain ⟨z',hz,he⟩ := Flat.generalizingMap a (genericPoint_specializes (a z))
    refine closure_minimal (Set.singleton_subset_iff.mpr ?_) isClosed_closure
      (specializes_iff_mem_closure.mp hz)
    apply subset_closure
    rw [Scheme.Pullback.range_fst,Set.mem_preimage,he]
    obtain ⟨u⟩ : Nonempty U := inferInstance
    exact (genericPoint_specializes (j u)).mem_open j.isOpenEmbedding.isOpen_range ⟨u,rfl⟩
  have := irreducible_of_dense (pullback.fst a j) hd
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end BaseChange

section Assembly
open scoped nonZeroDivisors

local instance smoothRespectsIso : MorphismProperty.RespectsIso (@Smooth : MorphismProperty Scheme.{0}) := by
  rw [HasRingHomProperty.eq_affineLocally (@Smooth : MorphismProperty Scheme.{0})]
  exact affineLocally_respectsIso (P := RingHom.Smooth) RingHom.Smooth.respectsIso

local instance smoothZariski : IsZariskiLocalAtSource (@Smooth : MorphismProperty Scheme.{0}) :=
  @HasRingHomProperty.instIsZariskiLocalAtSource (@Smooth : MorphismProperty Scheme.{0})
    RingHom.Smooth inferInstance

lemma smooth_range {X Y U : Scheme.{0}} (f : X ⟶ Y) (j : U ⟶ X)
    [IsOpenImmersion j] (h : Smooth (j ≫ f)) : Smooth (j.opensRange.ι ≫ f) := by
  rw [← IsOpenImmersion.isoOfRangeEq_inv_fac j (Scheme.Opens.ι _)
    (congr_arg TopologicalSpace.Opens.carrier j.opensRange.opensRange_ι.symm),
    Category.assoc,MorphismProperty.cancel_left_of_respectsIso @Smooth]
  exact h

lemma smooth_cover {X Y U V : Scheme.{0}} (f : X ⟶ Y) (j : U ⟶ X) (l : V ⟶ X)
    [IsOpenImmersion j] [IsOpenImmersion l]
    (hj : Smooth (j ≫ f)) (hl : Smooth (l ≫ f))
    (cover : ∀ x, x ∈ Set.range j ∨ x ∈ Set.range l) : Smooth f := by
  let W : Bool → X.Opens := fun b => if b then j.opensRange else l.opensRange
  apply IsZariskiLocalAtSource.of_iSup_eq_top (P := @Smooth) W
  · apply top_unique
    intro x _
    rcases cover x with hx | hx
    · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨true,hx⟩
    · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨false,hx⟩
  · rintro (_ | _)
    · exact smooth_range f l hl
    · exact smooth_range f j hj

variable {A : Type} [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]

omit [IsDomain A] in
lemma clear_denominators {B : Type} [CommRing B] [IsDomain B] [Algebra k B]
    [Algebra B F] [IsScalarTower k B F] [IsFractionRing B F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) :
    ∃ (d : B) (g : A →ₐ[k] Localization.Away d), Function.Injective g := by
  obtain ⟨s,hs⟩ := (show Algebra.FiniteType k A from inferInstance).out
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors B) s f
  let L := Localization.Away d.val
  let b := IsScalarTower.toAlgHom k B F
  have hb : Function.Injective b := IsFractionRing.injective B F
  have hunit : IsUnit (b d.val) :=
    isUnit_iff_ne_zero.mpr (fun he => nonZeroDivisors.ne_zero d.property
      (hb (he.trans (map_zero b).symm)))
  let e : L →ₐ[k] F := IsLocalization.Away.liftAlgHom d.val (f := b) hunit
  have he (x : B) : e (algebraMap B L x) = b x := by
    rw [show e = IsLocalization.Away.liftAlgHom d.val (f := b) hunit from rfl,
      IsLocalization.Away.liftAlgHom_apply]
    exact IsLocalization.Away.lift_eq d.val (g := b.toRingHom) hunit x
  have hi : Function.Injective e := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers d.val)
      e.toRingHom).mpr
    intro x y
    change _ ↔ e (algebraMap B L x) = e (algebraMap B L y)
    rw [he,he,hb.eq_iff]
    exact (IsLocalization.injective L
      (powers_le_nonZeroDivisors_of_noZeroDivisors (nonZeroDivisors.ne_zero d.property))).eq_iff
  have hall : (⊤ : Subalgebra k A) ≤ e.range.comap f := by
    rw [← hs]
    apply Algebra.adjoin_le
    intro x hx
    obtain ⟨z,hz⟩ := hd x hx
    rw [Algebra.smul_def] at hz
    obtain ⟨w,hw⟩ := isUnit_iff_exists_inv.mp (IsLocalization.Away.algebraMap_isUnit d.val
      (S := L))
    change f x ∈ e.range
    refine ⟨w * algebraMap B L z,?_⟩
    change e (w * algebraMap B L z) = f x
    rw [map_mul, he]
    change e w * (algebraMap B F) z = f x
    rw [hz]
    have he' : e (algebraMap B L d.val) = (algebraMap B F) d.val := he d.val
    rw [← he', ← mul_assoc, ← map_mul, mul_comm w, hw, map_one, one_mul]
  let u := f.codRestrict e.range (fun x => hall (show x ∈ (⊤ : Subalgebra k A) from trivial))
  let E := AlgEquiv.ofInjective e hi
  refine ⟨d.val,E.symm.toAlgHom.comp u,E.symm.injective.comp ?_⟩
  exact fun x y h => hf (congrArg Subtype.val (show u x = u y from h))

omit [IsDomain A] in
lemma dominant_open {C : Over (Spec (.of k))} {B : Subalgebra k F}
    [Algebra A F] [IsScalarTower k A F] [IsFractionRing A F] [IsFractionRing B F]
    (j : Spec (.of B) ⟶ C.left) [IsOpenImmersion j]
    (hj : j ≫ C.hom = Spec.map (CommRingCat.ofHom (algebraMap k B))) :
    ∃ (U : Scheme.{0}) (i : U ⟶ C.left) (p : U ⟶ Spec (.of A)),
      IsOpenImmersion i ∧ IsDominant p ∧
      p ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) = i ≫ C.hom := by
  obtain ⟨d,g,hg⟩ := clear_denominators (B := B) (IsScalarTower.toAlgHom k A F)
    (IsFractionRing.injective A F)
  let l := Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away d)))
  let p := Spec.map (CommRingCat.ofHom g.toRingHom)
  refine ⟨_,l ≫ j,p,inferInstance,?_,?_⟩
  · constructor
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical g.toRingHom).mpr
    rw [(RingHom.injective_iff_ker_eq_bot g.toRingHom).mp hg]
    exact bot_le
  · rw [Category.assoc,hj]
    unfold p l
    rw [← Spec.map_comp,← Spec.map_comp]
    congr 1
    ext c
    exact (g.commutes c).trans (IsScalarTower.algebraMap_apply k B (Localization.Away d) c)

lemma field_dimension (hd : ringKrullDim A = 1)
    [Algebra A F] [IsScalarTower k A F] [IsFractionRing A F] : Algebra.trdeg k F = 1 := by
  obtain ⟨d,h,h'⟩ := Ruling.affine_dim k A
  have he : d = 1 := by exact_mod_cast h.symm.trans hd
  have : Algebra.IsAlgebraic A F := IsLocalization.isAlgebraic F (nonZeroDivisors A)
  rw [← trdeg_add_eq k A (A := F),show Algebra.trdeg A F = 0 from trdeg_eq_zero,
    add_zero,h',he,Nat.cast_one]

variable [Finite k]
  [GeometricallyIrreducible (Spec.map (CommRingCat.ofHom (algebraMap k A)))]

lemma model (hd : ringKrullDim A = 1) :
    ∃ (C : Over (Spec (.of k))), IsSmoothProjectiveCurve C ∧
      ∃ (U : Scheme.{0}) (j : U ⟶ C.left) (p : U ⟶ Spec (.of A)),
        IsOpenImmersion j ∧ IsDominant p ∧
        p ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) = j ≫ C.hom := by
  let L := FractionRing A
  have : Algebra.EssFiniteType A L := Algebra.EssFiniteType.of_isLocalization L
    (nonZeroDivisors A)
  have : Algebra.EssFiniteType k L := Algebra.EssFiniteType.comp k A L
  obtain ⟨t,B,D,ht,hB,hD⟩ := both_charts (field_dimension (F := L) (k := k) hd)
  obtain ⟨C,j,l,hproj,hj,hl,hdom,ej,el,hcov⟩ := embed ht hB hD
  have := hB.frac
  have := hB.finite
  have := hB.dedekind
  have := hD.finite
  have := hD.dedekind
  have sm : Smooth C.hom := smooth_cover C.hom j l
    (by rw [ej]; exact smooth_affine k hB.dim) (by rw [el]; exact smooth_affine k hD.dim) hcov
  have gj : GeometricallyIntegral (j ≫ C.hom) := by
    rw [ej]
    exact geometric_chart (A := A) B
  have gl : GeometricallyIntegral (l ≫ C.hom) := by
    rw [el]
    exact geometric_chart (A := A) D
  have gi : GeometricallyIntegral C.hom := global_integral C.hom j l hcov
  have : AlgebraicGeometry.IsIntegral C.left := GeometricallyIntegral.isIntegral_of_subsingleton C.hom
  have dim : topologicalKrullDim C.left = 1 := (Ruling.chart_dim C.hom j).trans hB.dim
  exact ⟨C,⟨sm,hproj,gi,dim⟩,dominant_open (A := A) (B := B) j ej⟩

end Assembly
end CurveModel
end

theorem OMA.solution : OMA.R_mo_384850_R1_H2_R1.H2 := by
  intro k _ _ A _ _ _ _ _ hd
  exact CurveModel.model (k := k) hd
