import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib
open Filter Finset Real
open scoped ArithmeticFunction.zeta BigOperators Classical Topology FourierTransform ComplexConjugate
open scoped ContDiff
open Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open Function MeasureTheory
open scoped MatrixGroups Pointwise Topology InnerProductSpace ComplexConjugate ContDiff
open scoped Interval
open Filter Finset Real
open scoped Topology Classical BigOperators FourierTransform ContDiff ArithmeticFunction.zeta
open scoped SchwartzMap
open MeasureTheory
open scoped Interval
open scoped NNReal ENNReal
theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  classical
  let a : ℝ := 1/4096
  let b : ℝ := 64
  let w (x t:ℝ) := smoothTransition (2048*x-1)*smoothTransition (2-x/24)*max (x-t) 0^5/120
  have ha : 0<a := by norm_num [a]
  have hab : a≤b := by norm_num [a,b]
  have hs : Continuous (smoothTransition : ℝ→ℝ) :=
    (show ContDiff ℝ 1 (smoothTransition : ℝ→ℝ) from smoothTransition.contDiff).continuous
  have hw : Continuous fun p : ℝ×ℝ => w p.1 p.2 :=
    (((hs.comp (by fun_prop : Continuous fun p : ℝ×ℝ => 2048*p.1-1)).mul
      (hs.comp (by fun_prop : Continuous fun p : ℝ×ℝ => 2-p.1/24))).mul
      (((continuous_fst.sub continuous_snd).max continuous_const).pow 5)).div_const _
  obtain ⟨T,hT⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hw.continuousOn : ContinuousOn (fun p : ℝ×ℝ => w p.1 p.2) (Set.Icc a b ×ˢ Set.Icc (0:ℝ) 64))
  let M := max 0 T
  have hM : 0≤M := le_max_left _ _
  have bound {x t:ℝ} (hx:x∈Set.Icc a b)(ht:t∈Set.Icc 0 64) : |w x t|≤M := by
    simpa only [Real.norm_eq_abs] using (hT (x,t) ⟨hx,ht⟩).trans (le_max_right 0 T)
  have hz (x:ℝ) (hx:x∉Set.Icc a b) (t:ℝ) : w x t=0 := by
    by_cases hx' : x<1/4096
    · simp only [w,smoothTransition.zero_of_nonpos (by linarith only [hx'] : 2048*x-1≤0),zero_mul,zero_div]
    · have hx'' : 64<x := lt_of_not_ge fun h => hx ⟨le_of_not_gt hx',h⟩
      simp only [w,smoothTransition.zero_of_nonpos (by linarith only [hx''] : 2-x/24≤0),mul_zero,zero_mul,zero_div]
  let K := (b-a)/a^2*(M*M)
  have hK : 0≤K := mul_nonneg (div_nonneg (sub_nonneg.mpr hab) (sq_nonneg _)) (mul_self_nonneg M)
  refine ⟨K,hK,?_⟩
  intro A B I J t s ht hst
  let D := ∫ x in Set.Ioi (0:ℝ),((w x t*w x s/x^2:ℝ):ℂ)
  let f (x:ℝ) := ((w x t*w x s/x^2:ℝ):ℂ)
  have hD : ‖D‖ ≤ K := by
    have eqi : D = ∫ x in Set.Icc a b,f x := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        (fun x hx => ha.trans_le hx.1)
      intro x hx
      simp only [f,hz x hx.2 t,zero_mul,zero_div,Complex.ofReal_zero]
    have h (x:ℝ)(hx:x∈Set.Icc a b) : ‖f x‖≤M*M/a^2 := by
      simp only [f,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg (sq_nonneg x)]
      exact div_le_div₀ (mul_self_nonneg M) (mul_le_mul (bound hx ht) (bound hx hst) (abs_nonneg _) hM)
        (sq_pos_of_pos ha) (pow_le_pow_left₀ ha.le hx.1 2)
    rw [eqi]
    exact (norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top h).trans_eq (by
      rw [Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
      dsimp only [K]; ring)
  have hEach (i:ℕ) : ‖∑ j∈range J,if A+(i:ℤ)=B+(j:ℤ) then D else 0‖≤‖D‖ := by
    by_cases h : ∃ j∈range J,A+(i:ℤ)=B+(j:ℤ)
    · obtain ⟨j,hj,hj'⟩ := h
      rw [sum_eq_single_of_mem j hj]
      · rw [if_pos hj']
      · intro k _ hk
        rw [if_neg (fun he => hk (by omega))]
    · rw [sum_eq_zero (fun j hj => if_neg fun hj' => h ⟨j,hj,hj'⟩)]
      simpa only [norm_zero] using norm_nonneg D
  change ‖∑ i∈range I,∑ j∈range J,if A+(i:ℤ)=B+(j:ℤ) then D else 0‖≤(I:ℝ)*K
  calc
    _ ≤ ∑ _i∈range I,‖D‖ := (norm_sum_le _ _).trans (sum_le_sum fun i _ => hEach i)
    _ = (I:ℝ)*‖D‖ := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _)
