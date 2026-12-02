import Mathlib

/-!
Quantitative Christoffel estimates for the real projective-line metric example.
The weighted measure below is the genuine continuous arcsine measure on the interval.
-/
open MeasureTheory Polynomial Finset Real
open Polynomial.Chebyshev
open scoped BigOperators
noncomputable section
namespace ChristoffelMetrics

def series (d : ℕ) (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ range (d+1), a k * (T ℝ k).eval x

def mass (k : ℕ) := if k = 0 then Real.pi else Real.pi / 2

lemma orth (i j : ℕ) :
    ∫ x, (T ℝ i).eval x * (T ℝ j).eval x ∂measureT =
      if i = j then mass i else 0 := by
  by_cases h : i = j
  · subst j
    rw [if_pos rfl]
    by_cases hz : i = 0
    · subst i; simpa [mass] using integral_eval_T_real_mul_self_measureT_zero
    · simpa [mass, hz] using integral_T_real_mul_self_measureT_of_ne_zero hz
  · simpa [h] using integral_eval_T_real_mul_eval_T_real_measureT_of_ne h

lemma coefficient (d : ℕ) (a : ℕ → ℝ) {j : ℕ} (hj : j ≤ d) :
    ∫ x, series d a x * (T ℝ j).eval x ∂measureT = a j * mass j := by
  simp only [series, Finset.sum_mul, mul_assoc]
  rw [MeasureTheory.integral_finsetSum]
  · simp_rw [MeasureTheory.integral_const_mul, orth]
    simp [mul_ite, Finset.mem_range, show j < d + 1 by omega]
  · intro i _
    apply integrable_measureT
    fun_prop

theorem parseval (d : ℕ) (a : ℕ → ℝ) :
    ∫ x, series d a x ^ 2 ∂measureT =
      ∑ j ∈ range (d+1), a j ^ 2 * mass j := by
  have he x : series d a x ^ 2 =
      ∑ j ∈ range (d+1), a j * (series d a x * (T ℝ j).eval x) := by
    conv_lhs => rw [pow_two]; arg 2; unfold series
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [he]
  rw [MeasureTheory.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [MeasureTheory.integral_const_mul, coefficient d a (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
    ring
  · intro i _
    apply integrable_measureT
    unfold series
    fun_prop

lemma chebyshev_growth (k : ℕ) (x : ℝ) (hx : |x| ≤ 3) :
    |(T ℝ k).eval x| ≤ 7^k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using hx.trans (by norm_num : (3:ℝ) ≤ 7)
  | more n h₀ h₁ =>
    rw [show ((n+2 : ℕ) : ℤ) = (n:ℤ)+2 by omega, T_add_two]
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X]
    calc
      _ ≤ |2*x*(T ℝ ((n:ℤ)+1)).eval x| + |(T ℝ n).eval x| := abs_sub _ _
      _ ≤ (2*3) * 7^(n+1) + 7^n := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
        apply add_le_add _ h₀
        apply mul_le_mul (show 2*|x| ≤ 2*3 by linarith) _ (abs_nonneg _) (by norm_num)
        simpa only [Nat.cast_add, Nat.cast_one] using h₁
      _ ≤ 7^(n+2) := by
        simp only [show n+2 = (n+1)+1 by omega, pow_succ]
        nlinarith [show 0 ≤ (7:ℝ)^n by positivity]

theorem evaluation_bound (d : ℕ) (a : ℕ → ℝ) (x : ℝ) (hx : |x| ≤ 3) :
    |series d a x| ≤ ((d+1:ℕ):ℝ) * 7^d *
      Real.sqrt ((2 / Real.pi) * ∫ t, series d a t ^ 2 ∂measureT) := by
  let I := ∫ t, series d a t ^ 2 ∂measureT
  have hI : 0 ≤ I := integral_nonneg (fun _ => sq_nonneg _)
  have hc (j : ℕ) (hj : j ∈ range (d+1)) :
      |a j| ≤ Real.sqrt ((2/Real.pi)*I) := by
    have hm (i : ℕ) : Real.pi/2 ≤ mass i := by
      unfold mass; split <;> linarith [Real.pi_pos]
    have hsum : a j ^ 2 * mass j ≤ I := by
      unfold I; rw [parseval]
      exact single_le_sum (f := fun i : ℕ => a i ^ 2 * mass i)
        (fun i _ => mul_nonneg (sq_nonneg _) (by linarith [hm i, Real.pi_pos])) hj
    apply (Real.le_sqrt (abs_nonneg _) (mul_nonneg (by positivity) hI)).2
    rw [sq_abs, div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
    nlinarith [mul_nonneg (sq_nonneg (a j)) (sub_nonneg.mpr (hm j))]
  calc
    |series d a x| ≤ ∑ j ∈ range (d+1), |a j * (T ℝ j).eval x| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _j ∈ range (d+1), Real.sqrt ((2/Real.pi)*I) * 7^d := by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul]
      exact mul_le_mul (hc j hj) ((chebyshev_growth j x hx).trans
        (pow_le_pow_right₀ (by norm_num) (by have := Finset.mem_range.mp hj; omega))) (abs_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by simp [I]; ring

def chebyshevSequence : Polynomial.Sequence ℝ :=
  ⟨fun n => T ℝ n, fun n => by simp [degree_T]⟩

lemma exists_expansion (p : ℝ[X]) (d : ℕ) (hd : p.natDegree ≤ d) :
    ∃ a : ℕ → ℝ, ∀ x, p.eval x = series d a x := by
  have hp : p ∈ Submodule.span ℝ (chebyshevSequence '' Set.Iic d) := by
    rw [chebyshevSequence.span_degreeLE (fun i _ =>
      isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr (chebyshevSequence.ne_zero i)))]
    exact Polynomial.mem_degreeLE.mpr (degree_le_natDegree.trans (by exact_mod_cast hd))
  clear hd
  induction hp using Submodule.span_induction with
  | mem p h =>
    obtain ⟨i, hi, rfl⟩ := h
    refine ⟨fun j => if j = i then 1 else 0, fun x => ?_⟩
    have hi' : i < d+1 := Nat.lt_succ_of_le hi
    simp [series, ite_mul, chebyshevSequence, hi']
  | zero =>
    exact ⟨fun _ => 0, by simp [series]⟩
  | add p q _ _ hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    exact ⟨fun k => a k + b k, by simp [ha, hb, series, add_mul, Finset.sum_add_distrib]⟩
  | smul c p _ hp =>
    obtain ⟨a, ha⟩ := hp
    exact ⟨fun k => c * a k, by simp [ha, series, mul_assoc, Finset.mul_sum]⟩

/-- Remez-type growth relative to the genuine arcsine measure for every real polynomial. -/
theorem polynomial_evaluation_bound (p : ℝ[X]) (d : ℕ) (hd : p.natDegree ≤ d)
    (x : ℝ) (hx : |x| ≤ 3) :
    |p.eval x| ≤ ((d+1:ℕ):ℝ) * 7^d *
      Real.sqrt ((2 / Real.pi) * ∫ t, p.eval t ^ 2 ∂measureT) := by
  obtain ⟨a, ha⟩ := exists_expansion p d hd
  simpa only [ha] using evaluation_bound d a x hx

/-- Squared section norm for an equal mixture of the arcsine probability on [-1,1]
and the uniform probability on [2,3]. Fiber norms in the common affine frame
are one on the first interval and ρ on the second. -/
def sectionNormSq (d : ℕ) (ρ : ℝ) (p : ℝ[X]) : ℝ :=
  (1/(2*Real.pi)) * ∫ t, p.eval t ^ 2 ∂measureT +
    (ρ^d)^2/2 * ∫ t in (2:ℝ)..3, p.eval t ^ 2

def outerCost (d : ℕ) (ρ x : ℝ) : ℝ :=
  sInf {c | ∃ p : ℝ[X], p.natDegree ≤ d ∧ p.eval x ≠ 0 ∧
    c = Real.sqrt (sectionNormSq d ρ p) / (ρ^d * |p.eval x|)}

theorem outerCost_lower (d : ℕ) (ρ : ℝ) (hρ : 0 < ρ) (x : ℝ)
    (hx : x ∈ Set.Icc (2:ℝ) 3) :
    (2 * ((d+1:ℕ):ℝ) * (7*ρ)^d)⁻¹ ≤ outerCost d ρ x := by
  apply le_csInf
  · exact ⟨_, 1, by simp, by simp, rfl⟩
  rintro c ⟨p, hd, hp, rfl⟩
  have hI : 0 ≤ ∫ t, p.eval t ^ 2 ∂measureT := integral_nonneg (fun _ => sq_nonneg _)
  have hJ : 0 ≤ ∫ t in (2:ℝ)..3, p.eval t ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)
  have hN : 0 ≤ sectionNormSq d ρ p := by unfold sectionNormSq; positivity
  have hdom : (2/Real.pi)*(∫ t, p.eval t ^ 2 ∂measureT) ≤ 4 * sectionNormSq d ρ p := by
    unfold sectionNormSq
    have := mul_nonneg (div_nonneg (sq_nonneg (ρ^d)) (by norm_num : (0:ℝ) ≤ 2)) hJ
    field_simp [Real.pi_ne_zero] at *
    nlinarith [Real.pi_pos]
  have hsqrt := Real.sqrt_le_sqrt hdom
  rw [Real.sqrt_mul (by norm_num: (0:ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num] at hsqrt
  have he := (polynomial_evaluation_bound p d hd x (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩)).trans
    (mul_le_mul_of_nonneg_left hsqrt (by positivity))
  have hden : 0 < ρ^d * |p.eval x| := mul_pos (pow_pos hρ _) (abs_pos.mpr hp)
  rw [le_div_iff₀ hden, inv_mul_eq_div, div_le_iff₀ (by positivity : 0 < 2 * ((d+1:ℕ):ℝ) * (7*ρ)^d)]
  rw [mul_pow]
  calc
    _ ≤ ρ^d * (((d+1:ℕ):ℝ)*7^d*(2*Real.sqrt (sectionNormSq d ρ p))) :=
      mul_le_mul_of_nonneg_left he (le_of_lt (pow_pos hρ _))
    _ = _ := by ring

private def admissible (d : ℕ) (ρ x : ℝ) : Set ℝ :=
  {c | ∃ p : ℝ[X], p.natDegree ≤ d ∧ p.eval x ≠ 0 ∧
    c = Real.sqrt (sectionNormSq d ρ p) / (ρ^d * |p.eval x|)}

private lemma adm_nonempty (d : ℕ) (ρ x : ℝ) : (admissible d ρ x).Nonempty :=
  ⟨_, 1, by simp, by simp, rfl⟩

private lemma adm_lower (d : ℕ) (ρ x : ℝ) (hρ : 0 < ρ) :
    0 ∈ lowerBounds (admissible d ρ x) := by
  rintro _ ⟨p, _, _, rfl⟩
  positivity

lemma outerCost_nonneg (d : ℕ) (ρ x : ℝ) (hρ : 0 < ρ) : 0 ≤ outerCost d ρ x :=
  le_csInf (adm_nonempty d ρ x) (adm_lower d ρ x hρ)

lemma outerCost_le_const (d : ℕ) (ρ x : ℝ) (hρ : 0 < ρ) :
    outerCost d ρ x ≤ Real.sqrt (sectionNormSq d ρ 1) / ρ^d := by
  apply csInf_le (show BddBelow (admissible d ρ x) from ⟨0, adm_lower d ρ x hρ⟩)
  exact ⟨1, by simp, by simp, by simp⟩

lemma outerCost_usc (d : ℕ) (ρ : ℝ) (hρ : 0 < ρ) :
    UpperSemicontinuous (outerCost d ρ) := by
  rw [upperSemicontinuous_iff_isOpen_preimage]
  intro b
  have he : (outerCost d ρ ⁻¹' Set.Iio b) =
      ⋃ (p : ℝ[X]) (_ : p.natDegree ≤ d),
        {x | p.eval x ≠ 0} ∩ {x | Real.sqrt (sectionNormSq d ρ p) < b*(ρ^d*|p.eval x|)} := by
    ext x
    change sInf (admissible d ρ x) < b ↔ _
    rw [csInf_lt_iff ⟨0, adm_lower d ρ x hρ⟩ (adm_nonempty d ρ x)]
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨p, hd, hn, rfl⟩, h⟩
      exact ⟨p, hd, hn, (div_lt_iff₀ (mul_pos (pow_pos hρ _) (abs_pos.mpr hn))).mp h⟩
    · rintro ⟨p, hd, hn, h⟩
      exact ⟨_, ⟨p, hd, hn, rfl⟩, (div_lt_iff₀ (mul_pos (pow_pos hρ _) (abs_pos.mpr hn))).mpr h⟩
  rw [he]
  apply isOpen_iUnion
  intro p
  apply isOpen_iUnion
  intro _
  apply IsOpen.inter (isOpen_ne_fun (by fun_prop) continuous_const)
  exact isOpen_lt continuous_const (by fun_prop)

def averageCost (d : ℕ) (ρ : ℝ) : ℝ :=
  (ρ^d/(2*Real.pi)) * ∫ t, outerCost d ρ t ∂measureT +
    (1/2:ℝ) * ∫ t in (2:ℝ)..3, outerCost d ρ t

/-- Average with respect to the same fixed absolutely continuous probability as in sectionNormSq. -/
theorem averageCost_lower (d : ℕ) (ρ : ℝ) (hρ : 0 < ρ) :
    (4 * ((d+1:ℕ):ℝ) * (7*ρ)^d)⁻¹ ≤ averageCost d ρ := by
  have hpos := fun x => outerCost_nonneg d ρ x hρ
  have hμ : IntervalIntegrable (outerCost d ρ) volume 2 3 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (2:ℝ) ≤ 3)]
    apply (integrableOn_const (C := Real.sqrt (sectionNormSq d ρ 1) / ρ^d) (isCompact_Icc.measure_lt_top.ne)).mono'
      (outerCost_usc d ρ hρ).measurable.aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun t => by simpa only [Real.norm_of_nonneg (hpos t)] using outerCost_le_const d ρ t hρ)
  have hJ := intervalIntegral.integral_mono_on (by norm_num : (2:ℝ) ≤ 3)
    (intervalIntegrable_const) hμ (fun x hx => outerCost_lower d ρ hρ x hx)
  rw [intervalIntegral.integral_const] at hJ
  simp only [show (3:ℝ) - 2 = 1 by norm_num, one_smul] at hJ
  have hI : 0 ≤ (ρ^d/(2*Real.pi)) * (∫ t, outerCost d ρ t ∂measureT) :=
    mul_nonneg (by positivity) (integral_nonneg hpos)
  unfold averageCost
  calc
    _ = (1/2:ℝ)*(2*((d+1:ℕ):ℝ)*(7*ρ)^d)⁻¹ := by ring
    _ ≤ _ := by linarith

/-- The projective-line average can grow at any prescribed exponential rate by changing
only the smooth metric. The variety, bundle, and absolutely continuous probability stay fixed. -/
theorem arbitrarily_large_rate (K : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ d : ℕ, 1 ≤ d → Real.exp ((d:ℝ)*K) ≤ averageCost d ρ := by
  let ρ := Real.exp (-K) / 56
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  refine ⟨ρ, hρ, fun d hd => ?_⟩
  have hn : (d+1:ℕ) ≤ 2^d := by
    clear hd
    induction d with
    | zero => norm_num
    | succ k ih => rw [pow_succ]; omega
  have hfour : (4:ℝ) ≤ 4^d := by
    simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hd)
  have hbound : 4*((d+1:ℕ):ℝ)*(7*ρ)^d ≤ (Real.exp (-K))^d := calc
    _ ≤ 4^d*(2:ℝ)^d*(7*ρ)^d := by gcongr; exact_mod_cast hn
    _ = _ := by rw [← mul_pow, ← mul_pow]; congr 1; dsimp [ρ]; ring
  have hr := inv_anti₀ (by positivity : 0 < 4*((d+1:ℕ):ℝ)*(7*ρ)^d) hbound
  calc
    _ = ((Real.exp (-K))^d)⁻¹ := by rw [Real.exp_neg, inv_pow, inv_inv, ← Real.exp_nat_mul]
    _ ≤ _ := hr.trans (averageCost_lower d ρ hρ)

end ChristoffelMetrics
#print axioms ChristoffelMetrics.arbitrarily_large_rate
#print axioms ChristoffelMetrics.outerCost_lower
#print axioms ChristoffelMetrics.polynomial_evaluation_bound
