import OMAStatements.S_mo_275537

namespace OMA.Mo275537Proof

open MeasureTheory Finset
open scoped ENNReal NNReal
open OMA.S_mo_275537

lemma card_fin_bool (n : ℕ) : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
  simp

-- Pair opposite choices of the first sign. The parallelogram law
-- gives the second moment, and the triangle inequality bounds the fourth.
private lemma fourth (x y : ℂ) :
    ‖x+y‖^4 + ‖x-y‖^4 ≤ 2*‖x‖^4 + 12*‖x‖^2*‖y‖^2 + 2*‖y‖^4 := by
  have h := mul_nonneg
    (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2))
    (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2))
  linear_combination 2*h + (‖x+y‖^2+‖x-y‖^2-4*‖x‖*‖y‖) * parallelogram_law_with_norm ℝ x y

private noncomputable def W {n : ℕ} (z : Fin n → ℂ) (ε : Fin n → Bool) :=
  ∑ k, rademacherSign ε k • z k

private lemma moments {n : ℕ} (z : Fin n → ℂ) :
    (∑ ε, ‖W z ε‖^2) = 2^n * ∑ k, ‖z k‖^2 ∧
    (∑ ε, ‖W z ε‖^4) ≤ 3 * 2^n * (∑ k, ‖z k‖^2)^2 := by
  induction n with
  | zero => simp [W]
  | succ n ih =>
    let w (i : Fin n) := z i.succ
    obtain ⟨h2,h4⟩ := ih w
    have pair (p : ℕ) : (∑ ε, ‖W z ε‖^p) =
        ∑ ε, (‖W w ε + z 0‖^p + ‖W w ε - z 0‖^p) := by
      rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp,Fintype.sum_prod_type,
        Fintype.sum_bool,← sum_add_distrib]
      refine sum_congr rfl fun ε _ => ?_
      simp [W,w,Fin.consEquiv,Fin.sum_univ_succ,rademacherSign,sub_eq_add_neg,add_comm,apply_ite Complex.ofReal,ite_mul]
    rw [pair,pair,Fin.sum_univ_succ (fun k => ‖z k‖^2)]
    change _ = _ * (‖z 0‖^2 + ∑ k, ‖w k‖^2) ∧ _ ≤ _ * (‖z 0‖^2 + ∑ k, ‖w k‖^2)^2
    constructor
    · simp_rw [parallelogram_law_with_norm ℝ]
      rw [← mul_sum,sum_add_distrib,h2]
      simp [pow_succ];ring
    · refine le_trans (sum_le_sum fun ε _ => fourth (W w ε) (z 0)) ?_
      simp only [sum_add_distrib,← sum_mul,← mul_sum,sum_const,card_univ,nsmul_eq_mul,
        card_fin_bool,h2]
      rw [pow_succ (2:ℝ) n]
      nlinarith [mul_nonneg (show (0:ℝ) ≤ 2^n by positivity) (show 0 ≤ ‖z 0‖^4 by positivity)]

-- A pointwise polynomial bound replaces interpolation of moments.
lemma khintchine_complex {n : ℕ} (z : Fin n → ℂ) :
    Real.sqrt (∑ k : Fin n, ‖z k‖ ^ 2) ≤
      Real.sqrt 3 *
        ((∑ ε : Fin n → Bool, ‖∑ k : Fin n, rademacherSign ε k • z k‖) /
          (2 : ℝ) ^ n) := by
  let S := ∑ k, ‖z k‖^2
  let R := fun ε => ‖W z ε‖
  let a := Real.sqrt 3 * Real.sqrt S
  have hs : 0 ≤ S := by unfold S; positivity
  change Real.sqrt S ≤ Real.sqrt 3 * ((∑ ε, R ε) / 2^n)
  rcases hs.eq_or_lt with h|h
  · rw [← h,Real.sqrt_zero]
    unfold R; positivity
  have e : a^2 = 3*S := by unfold a; rw [mul_pow,
    Real.sq_sqrt (by norm_num),Real.sq_sqrt hs]
  obtain ⟨h2,h4⟩ := moments z
  change (∑ ε, R ε ^2) = 2^n * S at h2
  change (∑ ε, R ε ^4) ≤ 3*2^n * S^2 at h4
  have m : 0 ≤ ∑ ε, (R ε^4 - 3*a^2*R ε^2 + 2*a^3*R ε) := by
    refine sum_nonneg fun ε _ => ?_
    have hR : 0 ≤ R ε := norm_nonneg _
    have ha : 0 ≤ a := by unfold a; positivity
    nlinarith only [show 0 ≤ R ε*(R ε-a)^2*(R ε+2*a) by positivity]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,h2,pow_succ a 2,e] at m
  have key : (2:ℝ)^n*S ≤ a * ∑ ε, R ε := by
    apply le_of_mul_le_mul_left _ h
    linarith only [m,h4]
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr h)
  rw [← mul_assoc, mul_comm (Real.sqrt S) (Real.sqrt 3),← sq,Real.sq_sqrt hs,
    ← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
  exact key

lemma complexMeasure_withDensityᵥ_rnDeriv {K : Type*} [MeasurableSpace K]
    {n : ℕ} (μ : Fin n → ComplexMeasure K) :
    ∃ (ν : Measure K) (f : Fin n → K → ℂ),
      IsFiniteMeasure ν ∧
      (∀ k : Fin n, Integrable (f k) ν) ∧
      (∀ k : Fin n, ν.withDensityᵥ (f k) = μ k) := by
  let ν : Measure K :=
    ∑ k : Fin n, ((μ k).re.totalVariation + (μ k).im.totalVariation)
  have hfin : IsFiniteMeasure ν := inferInstance
  let f : Fin n → K → ℂ := fun k x =>
    ((μ k).re.rnDeriv ν x : ℂ) + Complex.I * ((μ k).im.rnDeriv ν x : ℂ)
  have hf_int : ∀ k : Fin n, Integrable (f k) ν := by
    intro k
    have hre : Integrable ((μ k).re.rnDeriv ν) ν := SignedMeasure.integrable_rnDeriv _ _
    have him : Integrable ((μ k).im.rnDeriv ν) ν := SignedMeasure.integrable_rnDeriv _ _
    exact (Complex.ofRealCLM.integrable_comp hre).add
      ((Complex.ofRealCLM.integrable_comp him).const_mul Complex.I)
  refine ⟨ν, f, hfin, hf_int, fun k => ?_⟩
  have hl : (μ k).re.totalVariation + (μ k).im.totalVariation ≤ ν :=
    single_le_sum (f := fun j => (μ j).re.totalVariation + (μ j).im.totalVariation)
      (fun _ _ => bot_le) (mem_univ k)
  have rn (σ : SignedMeasure K) (h : σ.totalVariation ≤ ν) :
      ν.withDensityᵥ (σ.rnDeriv ν) = σ := by
    apply SignedMeasure.withDensityᵥ_rnDeriv_eq
    rw [SignedMeasure.absolutelyContinuous_ennreal_iff,
        show ν.toENNRealVectorMeasure.ennrealToMeasure = ν from VectorMeasure.equivMeasure.right_inv ν]
    exact Measure.absolutelyContinuous_of_le h
  have hrn_re := rn (μ k).re ((le_add_of_nonneg_right bot_le).trans hl)
  have hrn_im := rn (μ k).im ((le_add_of_nonneg_left bot_le).trans hl)
  ext s hs
  rw [withDensityᵥ_apply (hf_int k) hs]
  apply Complex.ext
  · have hcomp := Complex.reCLM.integral_comp_comm ((hf_int k).integrableOn (s := s))
    change Complex.reCLM (∫ x in s, f k x ∂ν) = (μ k s).re
    rw [← hcomp]
    have hre_f : ∀ x, Complex.reCLM (f k x) = (μ k).re.rnDeriv ν x := fun x => by
      simp [f]
    simp_rw [hre_f]
    rw [← withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv _ _) hs, hrn_re]
    rfl
  · have hcomp := Complex.imCLM.integral_comp_comm ((hf_int k).integrableOn (s := s))
    change Complex.imCLM (∫ x in s, f k x ∂ν) = (μ k s).im
    rw [← hcomp]
    have him_f : ∀ x, Complex.imCLM (f k x) = (μ k).im.rnDeriv ν x := fun x => by
      simp [f]
    simp_rw [him_f]
    rw [← withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv _ _) hs, hrn_im]
    rfl

lemma withDensityᵥ_finset_sum {K : Type*} [MeasurableSpace K]
    {ν : Measure K} {ι : Type*} (s : Finset ι) {g : ι → K → ℂ}
    (hg : ∀ i ∈ s, Integrable (g i) ν) :
    ν.withDensityᵥ (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, ν.withDensityᵥ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact withDensityᵥ_zero
  | @insert a t hat ih =>
    have ha : Integrable (g a) ν := hg a (Finset.mem_insert_self a t)
    have ht : ∀ i ∈ t, Integrable (g i) ν := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have ht_sum : Integrable (fun x => ∑ i ∈ t, g i x) ν :=
      integrable_finsetSum t ht
    have hfun : (fun x => ∑ i ∈ insert a t, g i x) =
        g a + (fun x => ∑ i ∈ t, g i x) := by
      funext x
      simp [Finset.sum_insert hat]
    rw [hfun, withDensityᵥ_add ha ht_sum, ih ht, Finset.sum_insert hat]

lemma tvNorm_withDensityᵥ {K : Type*} [MeasurableSpace K]
    {ν : Measure K} {g : K → ℂ} (hg : Integrable g ν) :
    tvNorm (ν.withDensityᵥ g) = ∫ x, ‖g x‖ ∂ν := by
  unfold tvNorm
  rw [Measure.variation_withDensityᵥ hg, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => norm_nonneg (g x))
    hg.norm.aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun x => ?_
  exact (ofReal_norm (g x)).symm

lemma avg_le_sqrt_avg_sq {n : ℕ} (A : (Fin n → Bool) → ℝ) :
    (∑ ε : Fin n → Bool, A ε) / (2 : ℝ) ^ n ≤
      Real.sqrt ((∑ ε : Fin n → Bool, A ε ^ 2) / (2 : ℝ) ^ n) := by
  let N : ℝ := (2 : ℝ) ^ n
  have hN : 0 < N := by positivity
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n → Bool => (1 : ℝ)) A
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one,
    card_fin_bool] at hcs
  have hsq : ((∑ ε : Fin n → Bool, A ε) / N) ^ 2 ≤ (∑ ε : Fin n → Bool, A ε ^ 2) / N := by
    rw [div_pow]
    rw [div_le_div_iff₀ (pow_pos hN 2) hN]
    have hcs' : (∑ ε : Fin n → Bool, A ε) ^ 2 ≤ N * ∑ ε : Fin n → Bool, A ε ^ 2 := hcs
    nlinarith
  calc
    (∑ ε : Fin n → Bool, A ε) / N ≤ Real.sqrt (((∑ ε : Fin n → Bool, A ε) / N) ^ 2) :=
      Real.le_sqrt_of_sq_le le_rfl
    _ ≤ Real.sqrt ((∑ ε : Fin n → Bool, A ε ^ 2) / N) := Real.sqrt_le_sqrt hsq

lemma cotype2_complexMeasure {K : Type*} [MeasurableSpace K]
    (n : ℕ) (μ : Fin n → ComplexMeasure K) :
    Real.sqrt (∑ k : Fin n, tvNorm (μ k) ^ 2) ≤
      Real.sqrt 3 * Real.sqrt
        ((∑ ε : Fin n → Bool,
          tvNorm (∑ k : Fin n, rademacherSign ε k • μ k) ^ 2) /
          (2 : ℝ) ^ n) := by
  obtain ⟨ν, f, _, hf_int, hf_eq⟩ := complexMeasure_withDensityᵥ_rnDeriv μ
  have htv : ∀ k : Fin n, tvNorm (μ k) = ∫ x, ‖f k x‖ ∂ν := by
    intro k
    rw [← hf_eq k, tvNorm_withDensityᵥ (hf_int k)]
  have hsmul_int : ∀ (ε : Fin n → Bool) (k : Fin n),
      Integrable (fun x => rademacherSign ε k • f k x) ν :=
    fun ε k => (hf_int k).smul (rademacherSign ε k)
  have hsum_int : ∀ ε : Fin n → Bool,
      Integrable (fun x => ∑ k : Fin n, rademacherSign ε k • f k x) ν :=
    fun ε => integrable_finsetSum Finset.univ fun k _ => hsmul_int ε k
  have htv_sum : ∀ ε : Fin n → Bool,
      tvNorm (∑ k : Fin n, rademacherSign ε k • μ k) =
        ∫ x, ‖∑ k : Fin n, rademacherSign ε k • f k x‖ ∂ν := by
    intro ε
    have hlin : ∑ k : Fin n, rademacherSign ε k • μ k =
        ν.withDensityᵥ (fun x => ∑ k : Fin n, rademacherSign ε k • f k x) := by
      rw [withDensityᵥ_finset_sum Finset.univ fun k _ => hsmul_int ε k]
      refine sum_congr rfl fun k _ => ?_
      rw [withDensityᵥ_smul', hf_eq k]
    rw [hlin, tvNorm_withDensityᵥ (hsum_int ε)]
  let F : K → EuclideanSpace ℝ (Fin n) := fun x =>
    ∑ k : Fin n, ‖f k x‖ • EuclideanSpace.single k (1 : ℝ)
  have hF_norm : ∀ x : K, ‖F x‖ = Real.sqrt (∑ k : Fin n, ‖f k x‖ ^ 2) := by
    intro x
    rw [EuclideanSpace.norm_eq]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    have hcoord : (F x).ofLp k = ‖f k x‖ := by
      simp [F, Pi.single_apply]
    rw [hcoord, Real.norm_eq_abs, sq_abs]
  have hIntF_norm : ‖∫ x, F x ∂ν‖ = Real.sqrt (∑ k : Fin n, tvNorm (μ k) ^ 2) := by
    have hIntF : ∫ x, F x ∂ν =
        ∑ k : Fin n, (∫ x, ‖f k x‖ ∂ν) • EuclideanSpace.single k (1 : ℝ) := by
      dsimp only [F]
      rw [integral_finsetSum Finset.univ fun k _ => (hf_int k).norm.smul_const _]
      refine sum_congr rfl fun k _ => integral_smul_const _ _
    rw [hIntF, EuclideanSpace.norm_eq]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    have hcoord :
        (∑ j : Fin n, (∫ x, ‖f j x‖ ∂ν) • EuclideanSpace.single j (1 : ℝ)).ofLp k =
          ∫ x, ‖f k x‖ ∂ν := by
      simp [Pi.single_apply]
    rw [hcoord, Real.norm_eq_abs, sq_abs, htv k]
  have hrhs_int : Integrable (fun x =>
      Real.sqrt 3 *
        ((∑ ε : Fin n → Bool, ‖∑ k : Fin n, rademacherSign ε k • f k x‖) /
          (2 : ℝ) ^ n)) ν := by
    refine Integrable.const_mul ?_ (Real.sqrt 3)
    refine Integrable.div_const ?_ ((2 : ℝ) ^ n)
    exact integrable_finsetSum Finset.univ fun ε _ => (hsum_int ε).norm
  rw [← hIntF_norm]
  refine (norm_integral_le_of_norm_le hrhs_int (f := F) (ae_of_all _ fun x => ?_)).trans ?_
  · rw [hF_norm]
    exact khintchine_complex (fun k => f k x)
  rw [integral_const_mul,integral_div,
    integral_finsetSum univ fun ε _ => (hsum_int ε).norm]
  simp_rw [← htv_sum]
  exact mul_le_mul_of_nonneg_left (avg_le_sqrt_avg_sq _) (Real.sqrt_nonneg 3)

end OMA.Mo275537Proof

theorem OMA.solution : type_of% @OMA.S_mo_275537.main := by
  intro K _ _ _ _ _
  refine ⟨Real.sqrt 3, Real.sqrt_pos.mpr (by norm_num), fun n μ _ => ?_⟩
  exact OMA.Mo275537Proof.cotype2_complexMeasure n μ
