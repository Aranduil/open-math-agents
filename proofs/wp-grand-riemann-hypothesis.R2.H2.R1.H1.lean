-- Author: Xavier Butler (with AI research assistance).
import OMAReductions.R_wp_grand_riemann_hypothesis_R2_H2_R1
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finrank

/-
Proof of `wp-grand-riemann-hypothesis.R2.H2.R1.H1`:
For every number field `K`, every `n ≥ 1`, and every finite place `v : HeightOneSpectrum (𝓞 K)`:
1. `IsHeckeCosetReps v 0 {1}`: the `k = 0` Hecke double coset equals the maximal compact
   `GL_n(𝒪_v)` (any integral matrix over `𝒪_v` with unit determinant has integral inverse via
   `det⁻¹ • adjugate`).
2. For `1 ≤ k ≤ n`, there exists `T : Finset (GLA K n)` with `IsHeckeCosetReps v k T` and
   `T.card ≤ (Ideal.absNorm v.asIdeal) ^ (n ^ 2)`:
   - Every `h` in the `k`-th Hecke double coset has entries in `𝒪_v` and inverse entries of
     valuation `≤ exp 1`. Reducing `localMatrix v h` modulo the maximal ideal `𝔪_v` of `𝒪_v`
     defines the column space `W(h) : Submodule k_v (Fin n → k_v)` over the residue field
     `k_v = 𝒪_v ⧸ 𝔪_v ≃+* 𝓞 K ⧸ v.asIdeal` of cardinality `q_v = Ideal.absNorm v.asIdeal`.
   - Two elements `h₁, h₂` in the double coset have `W(h₁) = W(h₂)` if and only if
     `h₁⁻¹ * h₂` lies in the maximal compact `GL_n(𝒪_v)` (for `W(h₁) = W(h₂)`, lifting each
     column relation modulo `𝔪_v` gives a residual error of valuation `≤ exp (-1)`, which
     multiplied by `h₁⁻¹` of valuation `≤ exp 1` has valuation `≤ 1`, so `h₁⁻¹ * h₂` is integral).
   - Choosing one representative per realized subspace yields `T` with `IsHeckeCosetReps v k T`.
   - Mapping every subspace `V : Submodule k_v (Fin n → k_v)` to an `n × n` matrix over `k_v`
     whose columns span `V` (padded with zeros from a basis of `V`) injects
     `Submodule k_v (Fin n → k_v)` into `Matrix (Fin n) (Fin n) k_v`, giving
     `T.card ≤ Fintype.card (Matrix (Fin n) (Fin n) k_v) = q_v ^ (n ^ 2)`.
-/

namespace GRHHeckeCosetsH1

open NumberField IsDedekindDomain OMA.S_wp_grand_riemann_hypothesis
open scoped Classical

-- ### Part 1: Valuation & Residue Field of `v.adicCompletionIntegers K`

private lemma withZero_le_exp_neg_one_of_lt_one {x : WithZero (Multiplicative ℤ)} (hx : x < 1) :
    x ≤ WithZero.exp (-1 : ℤ) := by
  cases x with
  | zero => exact zero_le
  | coe a =>
    change WithZero.exp (Multiplicative.toAdd a) < WithZero.exp (0 : ℤ) at hx
    rw [WithZero.exp_lt_exp] at hx
    change WithZero.exp (Multiplicative.toAdd a) ≤ WithZero.exp (-1 : ℤ)
    rw [WithZero.exp_le_exp]
    omega

private lemma mem_maxIdeal_iff_valued_lt_one {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletionIntegers K) :
    x ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ↔ Valued.v (x : v.adicCompletion K) < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
  have hle : Valued.v (x : v.adicCompletion K) ≤ 1 :=
    (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K v).mp x.2
  exact ⟨fun hne => lt_of_le_of_ne hle hne, fun hlt => hlt.ne⟩

private lemma mem_maxIdeal_iff_valued_le_exp_neg_one {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletionIntegers K) :
    x ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ↔
      Valued.v (x : v.adicCompletion K) ≤ WithZero.exp (-1 : ℤ) := by
  rw [mem_maxIdeal_iff_valued_lt_one]
  constructor
  · exact withZero_le_exp_neg_one_of_lt_one
  · intro hle
    refine lt_of_le_of_lt hle ?_
    change WithZero.exp (-1 : ℤ) < WithZero.exp (0 : ℤ)
    rw [WithZero.exp_lt_exp]
    omega

/-- Canonical ring isomorphism `𝓞 K ⧸ v.asIdeal ≃+* Ov ⧸ 𝔪_v`. -/
private noncomputable def residueFieldEquiv {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    (𝓞 K ⧸ v.asIdeal) ≃+*
      (v.adicCompletionIntegers K ⧸ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) := by
  let Ov := v.adicCompletionIntegers K
  let 𝔪 := IsLocalRing.maximalIdeal Ov
  let ψ : 𝓞 K →+* (Ov ⧸ 𝔪) := (Ideal.Quotient.mk 𝔪).comp (algebraMap (𝓞 K) Ov)
  have hker : RingHom.ker ψ = v.asIdeal := by
    ext r
    simp only [RingHom.mem_ker, ψ, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    rw [mem_maxIdeal_iff_valued_lt_one,
      HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply,
      HeightOneSpectrum.adicCompletion.valued_coe,
      HeightOneSpectrum.valuation_lt_one_iff_mem]
  have hsurj : Function.Surjective ψ := by
    intro q
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    -- Use density of `K` in `(v.valuation K).Completion` to approximate `x.1.toCompletion`
    have hlt_iff : ∀ w : (v.valuation K).Completion,
        Valued.v.restrict w < (1 : (MonoidWithZeroHom.ValueGroup₀ (.ofClass (Valued.v (R := (v.valuation K).Completion))))ˣ) ↔
        Valued.v w < 1 := fun w => by
      rw [Units.val_one, ← MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.lt_iff_lt,
        Valuation.embedding_restrict, map_one]
    have hopen : IsOpen {z : (v.valuation K).Completion | Valued.v (z - x.1.toCompletion) < 1} := by
      rw [isOpen_iff_mem_nhds]
      intro z hz
      have h0 : {w : (v.valuation K).Completion | Valued.v w < 1} ∈ nhds (0 : (v.valuation K).Completion) := by
        rw [Valued.mem_nhds_zero]
        exact ⟨1, fun w hw => (hlt_iff w).mp hw⟩
      have hcont : ContinuousAt (fun w : (v.valuation K).Completion => w - z) z :=
        (continuous_id.sub continuous_const).continuousAt
      have hnh : (fun w : (v.valuation K).Completion => w - z) ⁻¹' {w | Valued.v w < 1} ∈ nhds z :=
        hcont.preimage_mem_nhds (by simpa [sub_self] using h0)
      refine Filter.mem_of_superset hnh fun w hw => ?_
      change Valued.v (w - x.1.toCompletion) < 1
      have heq : w - x.1.toCompletion = (w - z) + (z - x.1.toCompletion) := by ring
      rw [heq]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hw hz)
    obtain ⟨y0, hy0⟩ := UniformSpace.Completion.denseRange_coe.exists_mem_open hopen
      ⟨x.1.toCompletion, by simp⟩
    let y : K := WithVal.equiv (v.valuation K) y0
    have hy : Valued.v ((y : v.adicCompletion K) - x.1) < 1 := by
      rw [← HeightOneSpectrum.adicCompletion.valued_toCompletion]
      exact hy0
    have hy_le : v.valuation K y ≤ 1 := by
      rw [← HeightOneSpectrum.adicCompletion.valued_coe]
      have heq : (y : v.adicCompletion K) = ((y : v.adicCompletion K) - x.1) + x.1 := by ring
      rw [heq]
      exact le_trans (Valuation.map_add _ _ _)
        (max_le hy.le ((HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K v).mp x.2))
    have hy_mem : y ∈ HeightOneSpectrum.valuationSubringAtPrime K v := by
      rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
      exact hy_le
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj v.asIdeal.primeCompl
      (⟨y, hy_mem⟩ : HeightOneSpectrum.valuationSubringAtPrime K v)
    have habK : y * algebraMap (𝓞 K) K b.1 = algebraMap (𝓞 K) K a :=
      congrArg Subtype.val hab
    have hb_not : b.1 ∉ v.asIdeal := b.2
    have : v.asIdeal.IsMaximal := v.isMaximal
    let _ : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    have hb_ne : Ideal.Quotient.mk v.asIdeal b.1 ≠ 0 :=
      mt Ideal.Quotient.eq_zero_iff_mem.mp hb_not
    obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (Ideal.Quotient.mk v.asIdeal b.1)⁻¹
    have hbc_mem : b.1 * c - 1 ∈ v.asIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, hc, mul_inv_cancel₀ hb_ne,
        sub_self]
    refine ⟨a * c, ?_⟩
    symm
    rw [← sub_eq_zero]
    change Ideal.Quotient.mk 𝔪 (x - algebraMap (𝓞 K) Ov (a * c)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_maxIdeal_iff_valued_lt_one]
    have hcoe : ((x - algebraMap (𝓞 K) Ov (a * c) : Ov) : v.adicCompletion K) =
        (x.1 - (y : v.adicCompletion K)) + ((y - algebraMap (𝓞 K) K (a * c) : K) : v.adicCompletion K) := by
      change x.1 - (algebraMap (𝓞 K) Ov (a * c) : v.adicCompletion K) = _
      rw [HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply]
      have hsub : ((y - algebraMap (𝓞 K) K (a * c) : K) : v.adicCompletion K) =
          (y : v.adicCompletion K) - (algebraMap (𝓞 K) K (a * c) : v.adicCompletion K) := by
        apply HeightOneSpectrum.adicCompletion.ext
        change ((y - algebraMap (𝓞 K) K (a * c) : K) : (v.valuation K).Completion) =
          (y : (v.valuation K).Completion) - (algebraMap (𝓞 K) K (a * c) : (v.valuation K).Completion)
        exact map_sub (UniformSpace.Completion.coeRingHom) _ _
      rw [hsub]
      ring
    rw [hcoe]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [← Valuation.map_neg, neg_sub]; exact hy
    · rw [HeightOneSpectrum.adicCompletion.valued_coe]
      have hdiff : y - algebraMap (𝓞 K) K (a * c) = -(y * algebraMap (𝓞 K) K (b.1 * c - 1)) := by
        rw [map_sub, map_mul, map_one, map_mul]
        linear_combination habK * algebraMap (𝓞 K) K c
      rw [hdiff, Valuation.map_neg, map_mul]
      have hbc_lt : v.valuation K (algebraMap (𝓞 K) K (b.1 * c - 1)) < 1 :=
        (HeightOneSpectrum.valuation_lt_one_iff_mem v (b.1 * c - 1)).mpr hbc_mem
      calc v.valuation K y * v.valuation K (algebraMap (𝓞 K) K (b.1 * c - 1))
          ≤ 1 * v.valuation K (algebraMap (𝓞 K) K (b.1 * c - 1)) :=
            mul_le_mul_of_nonneg_right hy_le zero_le
        _ < 1 := by simpa using hbc_lt
  exact (Ideal.quotientEquivAlgOfEq ℤ hker.symm).toRingEquiv.trans
    (RingHom.quotientKerEquivOfSurjective hsurj)

private lemma card_residueField_eq_absNorm {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    Nat.card (v.adicCompletionIntegers K ⧸ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) =
      Ideal.absNorm v.asIdeal := by
  rw [← Nat.card_congr (residueFieldEquiv v).toEquiv, Ideal.absNorm_apply, Submodule.cardQuot_apply]

private lemma finite_residueField {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    Finite (v.adicCompletionIntegers K ⧸ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) := by
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  exact Finite.of_equiv _ (residueFieldEquiv v).toEquiv

-- ### Part 2: `localMatrix` & Maximal Compact `GL_n(𝒪_v)` Algebraic Properties

private lemma localMatrix_one {K : Type} [Field K] [NumberField K] {n : ℕ}
    (v : HeightOneSpectrum (𝓞 K)) :
    localMatrix v (1 : GLA K n) = 1 := by
  ext i j
  simp only [localMatrix, Matrix.map_apply, Units.val_one, Matrix.one_apply]
  split_ifs <;> rfl

private lemma localMatrix_mul {K : Type} [Field K] [NumberField K] {n : ℕ}
    (v : HeightOneSpectrum (𝓞 K)) (g h : GLA K n) :
    localMatrix v (g * h) = localMatrix v g * localMatrix v h := by
  let proj : Adeles K →+* v.adicCompletion K :=
    { toFun := fun a => a.2 v
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change ((g : Matrix (Fin n) (Fin n) (Adeles K)) * (h : Matrix (Fin n) (Fin n) (Adeles K))).map proj =
    (g : Matrix (Fin n) (Fin n) (Adeles K)).map proj * (h : Matrix (Fin n) (Fin n) (Adeles K)).map proj
  exact Matrix.map_mul

private lemma localMatrix_mul_inv {K : Type} [Field K] [NumberField K] {n : ℕ}
    (v : HeightOneSpectrum (𝓞 K)) (g : GLA K n) :
    localMatrix v g * localMatrix v g⁻¹ = 1 := by
  rw [← localMatrix_mul, mul_inv_cancel, localMatrix_one]

private lemma localMatrix_inv_mul {K : Type} [Field K] [NumberField K] {n : ℕ}
    (v : HeightOneSpectrum (𝓞 K)) (g : GLA K n) :
    localMatrix v g⁻¹ * localMatrix v g = 1 := by
  rw [← localMatrix_mul, inv_mul_cancel, localMatrix_one]

private lemma isSupportedAt_one {K : Type} [Field K] [NumberField K] {n : ℕ}
    (v : HeightOneSpectrum (𝓞 K)) : IsSupportedAt v (1 : GLA K n) := by
  refine ⟨fun i j => ?_, fun w _ => localMatrix_one w⟩
  simp only [Units.val_one, Matrix.one_apply]
  split_ifs <;> rfl

private lemma isSupportedAt_mul {K : Type} [Field K] [NumberField K] {n : ℕ}
    {v : HeightOneSpectrum (𝓞 K)} {g h : GLA K n}
    (hg : IsSupportedAt v g) (hh : IsSupportedAt v h) : IsSupportedAt v (g * h) := by
  refine ⟨fun i j => ?_, fun w hw => by rw [localMatrix_mul, hg.2 w hw, hh.2 w hw, mul_one]⟩
  let fstHom : Adeles K →+* InfiniteAdeleRing K :=
    RingHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)
  have hg1 : (g : Matrix (Fin n) (Fin n) (Adeles K)).map fstHom = 1 := by
    ext r c; exact hg.1 r c
  have hh1 : (h : Matrix (Fin n) (Fin n) (Adeles K)).map fstHom = 1 := by
    ext r c; exact hh.1 r c
  have hmul : ((g * h : GLA K n) : Matrix (Fin n) (Fin n) (Adeles K)).map fstHom = 1 := by
    change ((g : Matrix (Fin n) (Fin n) (Adeles K)) *
      (h : Matrix (Fin n) (Fin n) (Adeles K))).map fstHom = 1
    rw [Matrix.map_mul, hg1, hh1, mul_one]
  exact congrFun (congrFun hmul i) j

private lemma isSupportedAt_inv {K : Type} [Field K] [NumberField K] {n : ℕ}
    {v : HeightOneSpectrum (𝓞 K)} {g : GLA K n} (hg : IsSupportedAt v g) :
    IsSupportedAt v g⁻¹ := by
  refine ⟨fun i j => ?_, fun w hw => ?_⟩
  · let fstHom : Adeles K →+* InfiniteAdeleRing K :=
      RingHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)
    have hg1 : (g : Matrix (Fin n) (Fin n) (Adeles K)).map fstHom = 1 := by
      ext r c; exact hg.1 r c
    have hmul : ((g⁻¹ : GLA K n) : Matrix (Fin n) (Fin n) (Adeles K)).map fstHom *
        (g : Matrix (Fin n) (Fin n) (Adeles K)).map fstHom = 1 := by
      rw [← Matrix.map_mul]
      change (((g⁻¹ * g : GLA K n) : Matrix (Fin n) (Fin n) (Adeles K))).map fstHom = 1
      rw [inv_mul_cancel]
      ext r c
      simp only [Matrix.map_apply, Units.val_one, Matrix.one_apply]
      split_ifs <;> rfl
    rw [hg1, mul_one] at hmul
    exact congrFun (congrFun hmul i) j
  · have hmul := localMatrix_inv_mul w g
    rw [hg.2 w hw, mul_one] at hmul
    exact hmul

private lemma isInMaximalCompactAt_one {K : Type} [Field K] [NumberField K] {n : ℕ}
    (v : HeightOneSpectrum (𝓞 K)) : IsInMaximalCompactAt v (1 : GLA K n) := by
  refine ⟨isSupportedAt_one v, fun i j => ?_, fun i j => ?_⟩
  · rw [localMatrix_one, HeightOneSpectrum.mem_adicCompletionIntegers, Matrix.one_apply]
    split_ifs <;> simp
  · rw [inv_one, localMatrix_one, HeightOneSpectrum.mem_adicCompletionIntegers, Matrix.one_apply]
    split_ifs <;> simp

private lemma isInMaximalCompactAt_inv {K : Type} [Field K] [NumberField K] {n : ℕ}
    {v : HeightOneSpectrum (𝓞 K)} {u : GLA K n} (hu : IsInMaximalCompactAt v u) :
    IsInMaximalCompactAt v u⁻¹ :=
  ⟨isSupportedAt_inv hu.1, hu.2.2, by simpa only [inv_inv] using hu.2.1⟩

private lemma isInMaximalCompactAt_mul {K : Type} [Field K] [NumberField K] {n : ℕ}
    {v : HeightOneSpectrum (𝓞 K)} {u w : GLA K n}
    (hu : IsInMaximalCompactAt v u) (hw : IsInMaximalCompactAt v w) :
    IsInMaximalCompactAt v (u * w) := by
  refine ⟨isSupportedAt_mul hu.1 hw.1, fun i j => ?_, fun i j => ?_⟩
  · rw [localMatrix_mul, Matrix.mul_apply]
    exact Subring.sum_mem _ fun l _ => Subring.mul_mem _ (hu.2.1 i l) (hw.2.1 l j)
  · rw [mul_inv_rev, localMatrix_mul, Matrix.mul_apply]
    exact Subring.sum_mem _ fun l _ => Subring.mul_mem _ (hw.2.2 i l) (hu.2.2 l j)

-- ### Part 3: Case `k = 0` (`IsHeckeCosetReps v 0 {1}`)

private lemma isHeckeCosetReps_zero {K : Type} [Field K] [NumberField K] {n : ℕ}
    (v : HeightOneSpectrum (𝓞 K)) :
    IsHeckeCosetReps v 0 ({1} : Finset (GLA K n)) := by
  constructor
  · intro r hr
    rw [Finset.mem_singleton] at hr
    subst hr
    refine ⟨isSupportedAt_one v, fun i j => ?_, fun i j => ?_, ?_⟩
    · rw [localMatrix_one, Matrix.one_apply]
      split_ifs <;> simp
    · rw [inv_one, localMatrix_one, Matrix.one_apply]
      split_ifs
      · rw [map_one]
        change WithZero.exp (0 : ℤ) ≤ WithZero.exp (1 : ℤ)
        rw [WithZero.exp_le_exp]; omega
      · simp
    · rw [localMatrix_one, Matrix.det_one, map_one]
      rfl
  · intro h hh
    refine ⟨1, ⟨Finset.mem_singleton_self 1, ?_⟩, fun r hr => (Finset.mem_singleton.mp hr.1)⟩
    rw [inv_one, one_mul]
    refine ⟨hh.1, fun i j => (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K v).mpr (hh.2.1 i j),
      fun i j => ?_⟩
    -- Lift `localMatrix v h` to `A : Matrix (Fin n) (Fin n) Ov`; `Valued.v (det A) = 1` implies `IsUnit det A`
    let Ov := v.adicCompletionIntegers K
    let A : Matrix (Fin n) (Fin n) Ov := fun r c =>
      ⟨localMatrix v h r c, (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K v).mpr (hh.2.1 r c)⟩
    have hA_map : A.map Subtype.val = localMatrix v h := by ext r c; rfl
    have hdet_val : (A.det : v.adicCompletion K) = (localMatrix v h).det := by
      have h1 := RingHom.map_det (Ov.subtype) A
      change (A.det : v.adicCompletion K) = (A.map Subtype.val).det at h1
      rw [h1, hA_map]
    have hdet_unit : IsUnit A.det := by
      rw [HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one, hdet_val, hh.2.2.2]
      rfl
    obtain ⟨u, hu⟩ := hdet_unit
    let B : Matrix (Fin n) (Fin n) Ov := ((u⁻¹ : Ovˣ) : Ov) • A.adjugate
    have hAB : A * B = 1 := by
      dsimp only [B]
      rw [Matrix.mul_smul, Matrix.mul_adjugate, ← hu, smul_smul, Units.inv_mul, one_smul]
    have hB_map : B.map Subtype.val = localMatrix v h⁻¹ := by
      have h1 : localMatrix v h * B.map Subtype.val = 1 := by
        rw [← hA_map]
        have hm : (A * B).map Ov.subtype = A.map Ov.subtype * B.map Ov.subtype := Matrix.map_mul
        change (A * B).map Subtype.val = A.map Subtype.val * B.map Subtype.val at hm
        rw [← hm, hAB]
        ext r c; simp [Matrix.one_apply]; split_ifs <;> rfl
      calc B.map Subtype.val = 1 * B.map Subtype.val := (one_mul _).symm
        _ = (localMatrix v h⁻¹ * localMatrix v h) * B.map Subtype.val := by rw [localMatrix_inv_mul]
        _ = localMatrix v h⁻¹ * (localMatrix v h * B.map Subtype.val) := Matrix.mul_assoc _ _ _
        _ = localMatrix v h⁻¹ := by rw [h1, mul_one]
    rw [← hB_map]
    exact (B i j).2

-- ### Part 4: Injection of Subspaces of `𝔽_q^n` into `Matrix (Fin n) (Fin n) 𝔽_q`

private lemma card_submodule_le_pow_sq {k : Type*} [Field k] [Fintype k] (n : ℕ) :
    Fintype.card (Submodule k (Fin n → k)) ≤ (Fintype.card k) ^ (n ^ 2) := by
  let toMat : Submodule k (Fin n → k) → Matrix (Fin n) (Fin n) k := fun V =>
    let r := Module.finrank k V
    let b := Module.finBasis k V
    Matrix.of fun i j => if hj : j.val < r then (b ⟨j.val, hj⟩).1 i else 0
  have hrange : ∀ V : Submodule k (Fin n → k), LinearMap.range (Matrix.mulVecLin (toMat V)) = V := by
    intro V
    let r := Module.finrank k V
    let b := Module.finBasis k V
    have hr_le : r ≤ n := by
      have h1 := Submodule.finrank_le V
      rwa [Module.finrank_fin_fun] at h1
    apply le_antisymm
    · rintro y ⟨x, rfl⟩
      have hexp : Matrix.mulVecLin (toMat V) x =
          ∑ j : Fin n, x j • (fun i => toMat V i j) := by
        ext i
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [hexp]
      refine V.sum_mem fun j _ => V.smul_mem (x j) ?_
      by_cases hj : j.val < r
      · have hcol : (fun i => toMat V i j) = (b ⟨j.val, hj⟩).1 := by
          ext i; simp [toMat, r, b, hj]
        rw [hcol]; exact (b ⟨j.val, hj⟩).2
      · have hcol : (fun i => toMat V i j) = 0 := by
          ext i; simp [toMat, r, hj]
        rw [hcol]; exact V.zero_mem
    · intro y hy
      have hrep := b.sum_repr ⟨y, hy⟩
      let x : Fin n → k := fun j => if hj : j.val < r then b.repr ⟨y, hy⟩ ⟨j.val, hj⟩ else 0
      refine ⟨x, ?_⟩
      ext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, toMat, Matrix.of_apply, x]
      have hsum_eq : (∑ j : Fin n, (if hj : j.val < r then (b ⟨j.val, hj⟩).1 i else 0) *
          (if hj : j.val < r then b.repr ⟨y, hy⟩ ⟨j.val, hj⟩ else 0)) =
          ∑ j : Fin r, (b.repr ⟨y, hy⟩ j) * (b j).1 i := by
        rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun j : Fin n => j.val < r))
          (Finset.subset_univ _)]
        · refine Finset.sum_bij (fun (j : Fin n) (hj : j ∈ Finset.univ.filter (fun j : Fin n => j.val < r)) =>
              (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin r))
            (fun _ _ => Finset.mem_univ _)
            (fun a _ c _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hr_le⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
            (fun j hj => by
              have hlt : j.val < r := (Finset.mem_filter.mp hj).2
              rw [dif_pos hlt, dif_pos hlt, mul_comm])
        · intro j _ hj
          have hnot : ¬ j.val < r := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          rw [dif_neg hnot, zero_mul]
      rw [hsum_eq]
      have hcoord := congrArg (fun v : V => v.1 i) hrep
      simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] using hcoord
  have hinj : Function.Injective toMat := fun V₁ V₂ h => by
    rw [← hrange V₁, ← hrange V₂, h]
  calc Fintype.card (Submodule k (Fin n → k))
      ≤ Fintype.card (Matrix (Fin n) (Fin n) k) := Fintype.card_le_of_injective toMat hinj
    _ = (Fintype.card k) ^ (n ^ 2) := by
      change Fintype.card (Fin n → Fin n → k) = (Fintype.card k) ^ (n ^ 2)
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ← pow_mul, sq]

-- ### Part 5: Column-Space Invariant on Hecke Double Cosets & Main Existence Theorem

private noncomputable def doubleCosetSubspace {K : Type} [Field K] [NumberField K] {n : ℕ}
    (v : HeightOneSpectrum (𝓞 K)) {k : ℕ} (h : GLA K n) (hh : IsInHeckeDoubleCosetAt v k h) :
    Submodule (v.adicCompletionIntegers K ⧸ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))
      (Fin n → (v.adicCompletionIntegers K ⧸ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))) :=
  let Ov := v.adicCompletionIntegers K
  let 𝔪 := IsLocalRing.maximalIdeal Ov
  let Mbar : Matrix (Fin n) (Fin n) (Ov ⧸ 𝔪) := fun i j =>
    Ideal.Quotient.mk 𝔪
      ⟨localMatrix v h i j, (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K v).mpr (hh.2.1 i j)⟩
  LinearMap.range (Matrix.mulVecLin Mbar)

private lemma hecke_mem_maximalCompact_of_subspace_eq {K : Type} [Field K] [NumberField K] {n : ℕ}
    (v : HeightOneSpectrum (𝓞 K)) {k : ℕ} {h₁ h₂ : GLA K n}
    (hh₁ : IsInHeckeDoubleCosetAt v k h₁) (hh₂ : IsInHeckeDoubleCosetAt v k h₂)
    (hW : doubleCosetSubspace v h₁ hh₁ = doubleCosetSubspace v h₂ hh₂) :
    IsInMaximalCompactAt v (h₁⁻¹ * h₂) := by
  let Ov := v.adicCompletionIntegers K
  let 𝔪 := IsLocalRing.maximalIdeal Ov
  have hint_dir : ∀ (a b : GLA K n) (ha : IsInHeckeDoubleCosetAt v k a)
      (hb : IsInHeckeDoubleCosetAt v k b),
      doubleCosetSubspace v b hb ≤ doubleCosetSubspace v a ha →
      ∀ i j, localMatrix v (a⁻¹ * b) i j ∈ Ov := by
    intro a b ha hb hle i j
    rw [HeightOneSpectrum.mem_adicCompletionIntegers]
    let Ma : Matrix (Fin n) (Fin n) Ov := fun r c =>
      ⟨localMatrix v a r c, (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K v).mpr (ha.2.1 r c)⟩
    let Mb : Matrix (Fin n) (Fin n) Ov := fun r c =>
      ⟨localMatrix v b r c, (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K v).mpr (hb.2.1 r c)⟩
    let Mabar : Matrix (Fin n) (Fin n) (Ov ⧸ 𝔪) := fun r c => Ideal.Quotient.mk 𝔪 (Ma r c)
    let Mbbar : Matrix (Fin n) (Fin n) (Ov ⧸ 𝔪) := fun r c => Ideal.Quotient.mk 𝔪 (Mb r c)
    let ej : Fin n → (Ov ⧸ 𝔪) := Pi.single j 1
    have hcol_mem : Matrix.mulVecLin Mbbar ej ∈ doubleCosetSubspace v a ha :=
      hle ⟨ej, rfl⟩
    obtain ⟨xbar, hxbar⟩ := hcol_mem
    let x : Fin n → Ov := fun l => Quotient.out (xbar l)
    have hx_mk : ∀ l, Ideal.Quotient.mk 𝔪 (x l) = xbar l := fun l => Quotient.out_eq (xbar l)
    -- Every coordinate of `Mb *ᵥ e_j - Ma *ᵥ x` lies in `𝔪`, hence has valuation `≤ exp (-1)`
    let diff : Fin n → Ov := fun r => Mb r j - ∑ l : Fin n, Ma r l * x l
    have hdiff_val : ∀ r : Fin n, Valued.v (diff r : v.adicCompletion K) ≤ WithZero.exp (-1 : ℤ) := by
      intro r
      rw [← mem_maxIdeal_iff_valued_le_exp_neg_one, ← Ideal.Quotient.eq_zero_iff_mem]
      have hxbar' : Matrix.mulVec Mabar xbar = Matrix.mulVec Mbbar ej := hxbar
      have h1 := congrFun hxbar' r
      simp only [Matrix.mulVec, dotProduct, Mabar, Mbbar, ej,
        Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte] at h1
      simp only [diff, map_sub, map_sum, map_mul]
      change Ideal.Quotient.mk 𝔪 (Mb r j) -
        ∑ l : Fin n, Ideal.Quotient.mk 𝔪 (Ma r l) * Ideal.Quotient.mk 𝔪 (x l) = 0
      simp_rw [hx_mk]
      rw [h1, sub_self]
    -- Now `localMatrix v (a⁻¹ * b) i j = x i + ∑ r, localMatrix v a⁻¹ i r * diff r`
    have hident : localMatrix v (a⁻¹ * b) i j =
        (x i : v.adicCompletion K) + ∑ r : Fin n, localMatrix v a⁻¹ i r * (diff r : v.adicCompletion K) := by
      have hmul_x : ∑ r : Fin n, localMatrix v a⁻¹ i r * (∑ l : Fin n, (Ma r l : v.adicCompletion K) * (x l : v.adicCompletion K)) =
          (x i : v.adicCompletion K) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        have hterm : ∀ l : Fin n, ∑ r : Fin n, localMatrix v a⁻¹ i r * ((Ma r l : v.adicCompletion K) * (x l : v.adicCompletion K)) =
            (if i = l then 1 else 0) * (x l : v.adicCompletion K) := by
          intro l
          have h1 : ∑ r : Fin n, localMatrix v a⁻¹ i r * ((Ma r l : v.adicCompletion K) * (x l : v.adicCompletion K)) =
              (∑ r : Fin n, localMatrix v a⁻¹ i r * localMatrix v a r l) * (x l : v.adicCompletion K) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => ?_; dsimp only [Ma]; ring
          rw [h1, ← Matrix.mul_apply, localMatrix_inv_mul, Matrix.one_apply]
        simp_rw [hterm]
        simp
      have hsum_diff : ∑ r : Fin n, localMatrix v a⁻¹ i r * (diff r : v.adicCompletion K) =
          (∑ r : Fin n, localMatrix v a⁻¹ i r * localMatrix v b r j) -
          ∑ r : Fin n, localMatrix v a⁻¹ i r * (∑ l : Fin n, (Ma r l : v.adicCompletion K) * (x l : v.adicCompletion K)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hd : (diff r : v.adicCompletion K) =
            localMatrix v b r j - ∑ l : Fin n, (Ma r l : v.adicCompletion K) * (x l : v.adicCompletion K) := by
          change Ov.subtype (Mb r j - ∑ l : Fin n, Ma r l * x l) = _
          rw [map_sub, map_sum]
          simp only [map_mul]
          rfl
        rw [hd, mul_sub]
      rw [hsum_diff, hmul_x, ← Matrix.mul_apply, ← localMatrix_mul]
      ring
    rw [hident]
    refine le_trans (Valuation.map_add _ _ _) (max_le
      ((HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K v).mp (x i).2) ?_)
    refine Valuation.map_sum_le _ fun r _ => ?_
    rw [map_mul]
    calc Valued.v (localMatrix v a⁻¹ i r) * Valued.v (diff r : v.adicCompletion K)
        ≤ WithZero.exp (1 : ℤ) * WithZero.exp (-1 : ℤ) :=
          mul_le_mul' (ha.2.2.1 i r) (hdiff_val r)
      _ = 1 := by rw [← WithZero.exp_add]; simp
  refine ⟨isSupportedAt_mul (isSupportedAt_inv hh₁.1) hh₂.1,
    hint_dir h₁ h₂ hh₁ hh₂ (le_of_eq hW.symm), fun i j => ?_⟩
  rw [mul_inv_rev, inv_inv]
  exact hint_dir h₂ h₁ hh₂ hh₁ (le_of_eq hW) i j

private lemma subspace_eq_of_mem_maximalCompact {K : Type} [Field K] [NumberField K] {n : ℕ}
    (v : HeightOneSpectrum (𝓞 K)) {k : ℕ} {h₁ h₂ : GLA K n}
    (hh₁ : IsInHeckeDoubleCosetAt v k h₁) (hh₂ : IsInHeckeDoubleCosetAt v k h₂)
    (hu : IsInMaximalCompactAt v (h₁⁻¹ * h₂)) :
    doubleCosetSubspace v h₁ hh₁ = doubleCosetSubspace v h₂ hh₂ := by
  let Ov := v.adicCompletionIntegers K
  let 𝔪 := IsLocalRing.maximalIdeal Ov
  have hle : ∀ (a b : GLA K n) (ha : IsInHeckeDoubleCosetAt v k a)
      (hb : IsInHeckeDoubleCosetAt v k b),
      (∀ i j, localMatrix v (a⁻¹ * b) i j ∈ Ov) →
      doubleCosetSubspace v b hb ≤ doubleCosetSubspace v a ha := by
    intro a b ha hb hint
    let Ubar : Matrix (Fin n) (Fin n) (Ov ⧸ 𝔪) := fun i j =>
      Ideal.Quotient.mk 𝔪 ⟨localMatrix v (a⁻¹ * b) i j, hint i j⟩
    let Mabar : Matrix (Fin n) (Fin n) (Ov ⧸ 𝔪) := fun i j =>
      Ideal.Quotient.mk 𝔪 ⟨localMatrix v a i j,
        (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K v).mpr (ha.2.1 i j)⟩
    let Mbbar : Matrix (Fin n) (Fin n) (Ov ⧸ 𝔪) := fun i j =>
      Ideal.Quotient.mk 𝔪 ⟨localMatrix v b i j,
        (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K v).mpr (hb.2.1 i j)⟩
    have hmul : Mbbar = Mabar * Ubar := by
      ext i j
      rw [Matrix.mul_apply]
      dsimp only [Mbbar, Mabar, Ubar]
      simp only [← map_mul]
      rw [← map_sum]
      congr 1
      apply Subtype.ext
      change localMatrix v b i j = Ov.subtype (∑ l : Fin n,
        (⟨localMatrix v a i l, (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K v).mpr (ha.2.1 i l)⟩ : Ov) *
        (⟨localMatrix v (a⁻¹ * b) l j, hint l j⟩ : Ov))
      rw [map_sum]
      simp only [map_mul]
      change localMatrix v b i j = ∑ l : Fin n, localMatrix v a i l * localMatrix v (a⁻¹ * b) l j
      rw [← Matrix.mul_apply, ← localMatrix_mul, mul_inv_cancel_left]
    rintro y ⟨x, rfl⟩
    refine ⟨Matrix.mulVecLin Ubar x, ?_⟩
    change Matrix.mulVecLin Mabar (Matrix.mulVecLin Ubar x) = Matrix.mulVecLin Mbbar x
    rw [hmul, Matrix.mulVecLin_mul, LinearMap.comp_apply]
  apply le_antisymm
  · apply hle h₂ h₁ hh₂ hh₁
    have hinv := (isInMaximalCompactAt_inv hu).2.1
    simpa only [mul_inv_rev, inv_inv] using hinv
  · exact hle h₁ h₂ hh₁ hh₂ hu.2.1

private lemma exists_heckeCosetReps_le {K : Type} [Field K] [NumberField K] (n : ℕ)
    (v : HeightOneSpectrum (𝓞 K)) (k : ℕ) :
    ∃ T : Finset (GLA K n),
      IsHeckeCosetReps v k T ∧ T.card ≤ (Ideal.absNorm v.asIdeal) ^ (n ^ 2) := by
  let Ov := v.adicCompletionIntegers K
  let 𝔪 := IsLocalRing.maximalIdeal Ov
  let _ : Field (Ov ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  have hfin : Finite (Ov ⧸ 𝔪) := finite_residueField v
  let _ : Fintype (Ov ⧸ 𝔪) := Fintype.ofFinite (Ov ⧸ 𝔪)
  let _ : Fintype (Submodule (Ov ⧸ 𝔪) (Fin n → (Ov ⧸ 𝔪))) := Fintype.ofFinite _
  let realized : Finset (Submodule (Ov ⧸ 𝔪) (Fin n → (Ov ⧸ 𝔪))) :=
    Finset.univ.filter fun V => ∃ (h : GLA K n) (hh : IsInHeckeDoubleCosetAt v k h),
      doubleCosetSubspace v h hh = V
  let pick : {V // V ∈ realized} → GLA K n := fun V =>
    Classical.choose (Finset.mem_filter.mp V.2).2
  have hpick_spec : ∀ V : {V // V ∈ realized},
      ∃ hh : IsInHeckeDoubleCosetAt v k (pick V), doubleCosetSubspace v (pick V) hh = V.1 :=
    fun V => Classical.choose_spec (Finset.mem_filter.mp V.2).2
  let T : Finset (GLA K n) := realized.attach.image pick
  refine ⟨T, ⟨?_, ?_⟩, ?_⟩
  · intro r hr
    rw [Finset.mem_image] at hr
    obtain ⟨V, _, rfl⟩ := hr
    exact (hpick_spec V).1
  · intro h hh
    let V0 : Submodule (Ov ⧸ 𝔪) (Fin n → (Ov ⧸ 𝔪)) := doubleCosetSubspace v h hh
    have hV0_mem : V0 ∈ realized :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hh, rfl⟩
    let r0 : GLA K n := pick ⟨V0, hV0_mem⟩
    obtain ⟨hr0_dc, hr0_W⟩ := hpick_spec ⟨V0, hV0_mem⟩
    refine ⟨r0, ⟨Finset.mem_image.mpr ⟨⟨V0, hV0_mem⟩, Finset.mem_attach _ _, rfl⟩,
      hecke_mem_maximalCompact_of_subspace_eq v hr0_dc hh hr0_W⟩, ?_⟩
    rintro r ⟨hrT, hr_comp⟩
    rw [Finset.mem_image] at hrT
    obtain ⟨V, _, rfl⟩ := hrT
    obtain ⟨hr_dc, hr_W⟩ := hpick_spec V
    have hW_eq : doubleCosetSubspace v (pick V) hr_dc = doubleCosetSubspace v h hh :=
      subspace_eq_of_mem_maximalCompact v hr_dc hh hr_comp
    have hV_eq : V = ⟨V0, hV0_mem⟩ := Subtype.ext (hr_W.symm.trans hW_eq)
    rw [hV_eq]
  · calc T.card
        ≤ realized.attach.card := Finset.card_image_le
      _ = realized.card := Finset.card_attach
      _ ≤ Fintype.card (Submodule (Ov ⧸ 𝔪) (Fin n → (Ov ⧸ 𝔪))) := Finset.card_le_univ _
      _ ≤ (Fintype.card (Ov ⧸ 𝔪)) ^ (n ^ 2) := by
        convert card_submodule_le_pow_sq (k := Ov ⧸ 𝔪) n
      _ = (Ideal.absNorm v.asIdeal) ^ (n ^ 2) := by
        rw [← Nat.card_eq_fintype_card, card_residueField_eq_absNorm v]

end GRHHeckeCosetsH1

theorem OMA.solution : OMA.R_wp_grand_riemann_hypothesis_R2_H2_R1.H1 := by
  intro K _ _ n _ _ v
  exact ⟨GRHHeckeCosetsH1.isHeckeCosetReps_zero v,
    fun k _ _ => GRHHeckeCosetsH1.exists_heckeCosetReps_le n v k⟩
