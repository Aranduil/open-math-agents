import OMAReductions.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace PhaseLog

private def scale : ℕ := 10 ^ 200 * 10 ^ 200 * 10 ^ 200 * 10 ^ 105
private def fine : ℕ := scale * 1000000
private theorem mul_num_cast (x : ℕ) : ((x*1000000 : ℕ) : ℝ) = (x : ℝ)*1000000 := by
  push_cast
  norm_num

theorem fine_cast : (fine : ℝ) = (scale : ℝ)*1000000 := mul_num_cast scale
private def logLo : ℕ := 0x217e0323d8395d9c2153e89d7c96555c789a7e9e15c8bde4c9964ebf08411ed5aba593f8a3ae68d32750f5cd5e5811d7102f1a98eed6290aaffc392de672f67c42ec616422fd4a3ae839fd2e2482811c323d6efdec67196f322f65e2addc8b7b8b00c990f5572c7860037c61b5d988aefd8dc09635b5543111ab379e2adf973882eeb17ed60e7a4e1e1b6352a382868b6b5817b8cf6751bb7e140648d7768f69f509e3da4538b3330dc147221c9f5f07c3c7ceb3525f74beeb259d42267582f2800c9a693edbe54ea1e146007e3fb54bf381e2e51603017f46fda222a907a2547adb1542da9b92d1269095d077c3e6d2309e65f0b8e6d1db6921b7ec547f07d48bdd99524f2c5ce3e643f7fc6762a4d71d1c4d67e9def3c8a11c1eebac71daf59286d662ef8

end PhaseLog

open Finset Filter MeasureTheory
open scoped Topology Interval


namespace PhaseTail

private noncomputable def moment (f : ℂ → ℂ) : ℝ :=
  (∫ x in (-1/2 : ℝ)..(1/2 : ℝ), (f (x : ℂ)).re) -
  (∫ x in (0 : ℝ)..(1 : ℝ), (f ((x : ℂ) * Complex.I)).re)

private def factors (j : ℕ) (z : ℂ) : ℂ := ∏ i ∈ range j, ((i : ℂ) - z)

private noncomputable def potential (m k : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Ico 1 m, factors j z / ((j : ℂ) * (k.ascFactorial j : ℂ))

private theorem asc_pos {k : ℕ} (hk : 0 < k) (j : ℕ) :
    0 < k.ascFactorial j :=
  (Nat.pow_pos hk).trans_le (Nat.pow_succ_le_ascFactorial k j)

private theorem asc_ne {k : ℕ} (hk : 0 < k) (j : ℕ) :
    (k.ascFactorial j : ℂ) ≠ 0 := by exact_mod_cast (asc_pos hk j).ne'

private theorem factors_bound (j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖factors j z‖ ≤ (j.factorial : ℝ) := by
  induction j with
  | zero => simp [factors]
  | succ j ih =>
    rw [factors, prod_range_succ, ← factors, norm_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have ht := norm_sub_le (j : ℂ) z
    rw [Complex.norm_natCast] at ht
    simpa [mul_comm] using mul_le_mul ih (ht.trans (add_le_add_right hz _))
      (norm_nonneg _) (by positivity : 0 ≤ (j.factorial : ℝ))

private theorem geometric (m : ℕ) {k : ℕ} (hk : 0 < k) {z : ℂ}
    (hz : (k : ℂ) + z ≠ 0) :
    ((k : ℂ) + z)⁻¹ =
      (∑ j ∈ range m, factors j z / (k.ascFactorial (j+1) : ℂ)) +
      (factors m z / (k.ascFactorial m : ℂ)) / ((k : ℂ) + z) := by
  induction m with
  | zero => simp [factors]
  | succ m ih =>
    have hf : factors (m+1) z = factors m z * ((m : ℂ) - z) :=
      prod_range_succ _ _
    rw [sum_range_succ, Nat.ascFactorial_succ (k := m), hf]
    rw [ih]
    have hd : (k : ℂ) + (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : k + m ≠ 0)
    simp only [Nat.cast_mul, Nat.cast_add]
    push_cast
    field_simp [asc_ne hk, hz, hd]
    <;> ring

private theorem asc_step {k j : ℕ} (hk : 0 < k) (hj : 0 < j) :
    ((j : ℂ) * (k.ascFactorial j : ℂ))⁻¹ -
      ((j : ℂ) * ((k+1).ascFactorial j : ℂ))⁻¹ =
      (k.ascFactorial (j+1) : ℂ)⁻¹ := by
  have hs : (k : ℂ) * ((k+1).ascFactorial j : ℂ) =
      ((k : ℂ) + j) * (k.ascFactorial j : ℂ) := by
    exact_mod_cast Nat.succ_ascFactorial k j
  rw [Nat.ascFactorial_succ]
  push_cast
  field_simp [asc_ne hk, asc_ne (show 0 < k+1 by omega), (by exact_mod_cast hk.ne' : (k : ℂ) ≠ 0),
    (by exact_mod_cast hj.ne' : (j : ℂ) ≠ 0),
    (by exact_mod_cast (by omega : k + j ≠ 0) : (k : ℂ) + j ≠ 0)]
  linear_combination hs

private theorem potential_step (m : ℕ) (hm : 0 < m) {k : ℕ} (hk : 0 < k) {z : ℂ}
    (hz : (k : ℂ) + z ≠ 0) :
    ((k : ℂ) + z)⁻¹ - (k : ℂ)⁻¹ -
      (potential m k z - potential m (k+1) z) =
      (factors m z / (k.ascFactorial m : ℂ)) / ((k : ℂ) + z) := by
  rw [geometric m hk hz]
  have hr : insert 0 (Ico 1 m) = range m := by
    ext i
    simp only [mem_insert, mem_Ico, mem_range]
    omega
  rw [← hr, sum_insert (by simp), show factors 0 z / (k.ascFactorial (0+1) : ℂ) =
      (k : ℂ)⁻¹ by simp [factors, Nat.ascFactorial_succ] ]
  unfold potential
  rw [← sum_sub_distrib]
  have ht : ∑ j ∈ Ico 1 m, (factors j z / ((j : ℂ) * (k.ascFactorial j : ℂ)) -
      factors j z / ((j : ℂ) * ((k+1).ascFactorial j : ℂ))) =
      ∑ j ∈ Ico 1 m, factors j z / (k.ascFactorial (j+1) : ℂ) := by
    apply sum_congr rfl
    intro j hj
    simp only [div_eq_mul_inv, ← mul_sub, asc_step hk (mem_Ico.mp hj).1]
  rw [ht]
  ring

private theorem inverse_bound {k : ℕ} (hk : 2 ≤ k) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 < ‖(k : ℂ) + z‖ ∧ (k : ℝ) / 2 ≤ ‖(k : ℂ) + z‖ := by
  have ht : ‖(k : ℂ)‖ ≤ ‖(k : ℂ) + z‖ + ‖z‖ := by
    simpa only [add_sub_cancel_right] using norm_sub_le ((k : ℂ) + z) z
  rw [Complex.norm_natCast] at ht
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  constructor <;> linarith

private theorem remainder_bound (m : ℕ) (hm : 0 < m) {k : ℕ} (hk : 2 ≤ k)
    (hmk : m ≤ k) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖((k : ℂ) + z)⁻¹ - (k : ℂ)⁻¹ -
      (potential m k z - potential m (k+1) z)‖ ≤
    4 * (m.factorial : ℝ) / (k.ascFactorial (m+1) : ℝ) := by
  obtain ⟨hp, hb⟩ := inverse_bound hk hz
  rw [potential_step m hm (by omega) (norm_pos_iff.mp hp), norm_div, norm_div, Complex.norm_natCast]
  have ha : 0 < (k.ascFactorial m : ℝ) := by exact_mod_cast asc_pos (by omega : 0 < k) m
  have hmkR : (m : ℝ) ≤ k := by exact_mod_cast hmk
  rw [Nat.ascFactorial_succ, Nat.cast_mul, Nat.cast_add, div_div]
  have hden : 0 < ((k : ℝ) + m) * (k.ascFactorial m : ℝ) := by positivity
  calc
    _ ≤ (m.factorial : ℝ) / ((k.ascFactorial m : ℝ) * ‖(k : ℂ) + z‖) :=
      div_le_div_of_nonneg_right (factors_bound m hz) (by positivity)
    _ ≤ _ := by
      apply (div_le_div_iff₀ (mul_pos ha hp) hden).2
      have h := mul_le_mul_of_nonneg_right (show (k : ℝ) + m ≤ 4 * ‖(k : ℂ) + z‖ by
        linarith only [hmkR, hb]) (show 0 ≤ (m.factorial : ℝ) * (k.ascFactorial m : ℝ) by positivity)
      nlinarith only [h]

private def momentIntegrable (f : ℂ → ℂ) : Prop :=
  IntervalIntegrable (fun x : ℝ => (f (x : ℂ)).re) volume (-1/2 : ℝ) (1/2 : ℝ) ∧
  IntervalIntegrable (fun x : ℝ => (f ((x : ℂ) * Complex.I)).re) volume 0 1

private theorem momentIntegrable_continuous {f : ℂ → ℂ} (hf : Continuous f) :
    momentIntegrable f := by
  constructor
  · exact (Complex.continuous_re.comp (hf.comp Complex.continuous_ofReal)).intervalIntegrable _ _
  · exact (Complex.continuous_re.comp (hf.comp (Complex.continuous_ofReal.mul continuous_const))).intervalIntegrable _ _

private theorem momentIntegrable_sub {f g : ℂ → ℂ} (hf : momentIntegrable f) (hg : momentIntegrable g) :
    momentIntegrable (fun z => f z - g z) := by
  constructor
  · simpa only [Complex.sub_re] using hf.1.sub hg.1
  · simpa only [Complex.sub_re] using hf.2.sub hg.2

private theorem moment_sub {f g : ℂ → ℂ} (hf : momentIntegrable f) (hg : momentIntegrable g) :
    moment (fun z => f z - g z) = moment f - moment g := by
  unfold moment
  simp only [Complex.sub_re, intervalIntegral.integral_sub hf.1 hg.1,
    intervalIntegral.integral_sub hf.2 hg.2]
  ring

private theorem moment_const (z : ℂ) : moment (fun _ => z) = 0 := by
  norm_num [moment, intervalIntegral.integral_const]

private theorem moment_bound {f : ℂ → ℂ} {E : ℝ} (h : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖f z‖ ≤ E) :
    |moment f| ≤ 2 * E := by
  have left : |∫ x in (-1/2 : ℝ)..(1/2 : ℝ), (f (x : ℂ)).re| ≤ E := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x : ℝ => (f (x : ℂ)).re) (a := -1/2) (b := 1/2) (C := E) (by
        intro x hx
        have hx' : x ∈ Set.Ioc (-1/2 : ℝ) (1/2 : ℝ) := by
          rwa [Set.uIoc_of_le (by norm_num : (-1/2 : ℝ) ≤ 1/2)] at hx
        rw [Real.norm_eq_abs]
        apply (Complex.abs_re_le_norm _).trans
        apply h
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith only [hx'.1, hx'.2])
    norm_num [Real.norm_eq_abs] at hb ⊢
    exact hb
  have right : |∫ x in (0 : ℝ)..(1 : ℝ), (f ((x : ℂ) * Complex.I)).re| ≤ E := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x : ℝ => (f ((x : ℂ) * Complex.I)).re) (a := 0) (b := 1) (C := E) (by
        intro x hx
        obtain ⟨hx₀, hx₁⟩ := Set.mem_Ioc.mp
          (by simpa only [Set.uIoc_of_le zero_le_one] using hx : x ∈ Set.Ioc (0 : ℝ) 1)
        rw [Real.norm_eq_abs]
        apply (Complex.abs_re_le_norm _).trans
        apply h
        simpa only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
          abs_of_nonneg hx₀.le] using hx₁)
    simpa [Real.norm_eq_abs] using hb
  exact (abs_sub _ _).trans (by linarith only [left, right])

private noncomputable def defect (x : ℝ) : ℝ :=
  Real.log (1 + x/2) - Real.log (1 - x/2) - Real.arctan x

private theorem inverse_real (k : ℕ) (x : ℝ) :
    (((k : ℂ) + (x : ℂ))⁻¹).re = 1 / ((k : ℝ) + x) := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]

private theorem inverse_imag (k : ℕ) (x : ℝ) :
    (((k : ℂ) + (x : ℂ)*Complex.I)⁻¹).re = (k : ℝ) / ((k : ℝ)^2 + x^2) := by
  rw [Complex.inv_re, Complex.normSq_apply]
  simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, pow_two]

private theorem integrable_inverse {k : ℕ} (hk : 2 ≤ k) :
    momentIntegrable (fun z => ((k : ℂ) + z)⁻¹) := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  constructor
  · simp_rw [inverse_real]
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.div (continuous_const.add continuous_id).continuousOn
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (-1/2 : ℝ) ≤ 1/2)] at hx
    change (k : ℝ) + x ≠ 0
    exact ne_of_gt (by linarith only [hkR, hx.1])
  · simp_rw [inverse_imag]
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.div (by fun_prop)
    intro x _
    have : 0 < (k : ℝ) := by linarith
    positivity

private theorem moment_inverse {k : ℕ} (hk : 2 ≤ k) :
    moment (fun z => ((k : ℂ) + z)⁻¹) = defect (1/(k : ℝ)) := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (k : ℝ) := by linarith
  unfold moment defect
  simp_rw [inverse_real, inverse_imag]
  have hr : (∫ x in (-1/2 : ℝ)..(1/2 : ℝ), 1/((k : ℝ)+x)) =
      Real.log ((k : ℝ)+1/2) - Real.log ((k : ℝ)-1/2) := by
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => Real.log ((k : ℝ)+x)) (f' := fun x => 1/((k : ℝ)+x))
      (a := (-1/2 : ℝ)) (b := 1/2) (by
        intro x hx
        rw [Set.uIcc_of_le (by norm_num : (-1/2 : ℝ) ≤ 1/2)] at hx
        have hd : 0 < (k : ℝ) + x := by linarith only [hkR, hx.1]
        simpa [one_div] using ((hasDerivAt_id x).const_add (k : ℝ)).log hd.ne')
      (by simpa only [inverse_real] using (integrable_inverse hk).1)
    simpa only [neg_div, ← sub_eq_add_neg] using hh
  have hi : (∫ x in (0 : ℝ)..(1 : ℝ), (k : ℝ)/((k : ℝ)^2+x^2)) =
      Real.arctan (1/(k : ℝ)) := by
    have he (x : ℝ) : (k : ℝ)/((k : ℝ)^2+x^2) =
        (1/(k : ℝ)) * (1/(1+(x/(k : ℝ))^2)) := by
      have hn : 0 < (k : ℝ)^2+x^2 := by positivity
      have hn' : 0 < 1+(x/(k : ℝ))^2 := by positivity
      field_simp [hp.ne', hn.ne', hn'.ne']
      <;> ring
    simp_rw [he]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_div (fun y : ℝ => 1/(1+y^2)) hp.ne', smul_eq_mul,
      zero_div, integral_one_div_one_add_sq, Real.arctan_zero, sub_zero]
    field_simp
  rw [hr, hi]
  have h₁ : (k : ℝ)+1/2 = k * (1+1/(k : ℝ)/2) := by field_simp
  have h₂ : (k : ℝ)-1/2 = k * (1-1/(k : ℝ)/2) := by field_simp
  have hn : 0 < 1-1/(k : ℝ)/2 := by
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hkR
    linarith
  rw [h₁, h₂, Real.log_mul hp.ne' (by positivity), Real.log_mul hp.ne' hn.ne']
  ring

private theorem potential_continuous (m k : ℕ) : Continuous (potential m k) := by
  unfold potential factors
  fun_prop

private theorem step_moment (m : ℕ) (hm : 0 < m) {k : ℕ} (hk : 2 ≤ k) (hmk : m ≤ k) :
    |defect (1/(k : ℝ)) - (moment (potential m k) - moment (potential m (k+1)))| ≤
    8 * (m.factorial : ℝ) / (k.ascFactorial (m+1) : ℝ) := by
  have ha := integrable_inverse hk
  have hc := momentIntegrable_continuous (continuous_const (y := ((k : ℂ)⁻¹)))
  have hp := momentIntegrable_continuous (potential_continuous m k)
  have hq := momentIntegrable_continuous (potential_continuous m (k+1))
  have hh := moment_bound (fun _ hz => remainder_bound m hm hk hmk hz)
  rw [moment_sub (momentIntegrable_sub ha hc) (momentIntegrable_sub hp hq), moment_sub ha hc,
      moment_sub hp hq, moment_const, sub_zero, moment_inverse hk] at hh
  convert hh using 1 <;> ring


private theorem potential_bound (m : ℕ) {k : ℕ} (hk : 0 < k) :
    |moment (potential m k)| ≤ 2*(∑ j ∈ Ico 1 m, (j.factorial : ℝ))/(k : ℝ) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkP : (0 : ℝ) < k := by positivity
  have h := moment_bound (f := potential m k)
    (E := (∑ j ∈ Ico 1 m, (j.factorial : ℝ))/(k : ℝ)) (by
      intro z hz
      unfold potential
      refine (norm_sum_le _ _).trans ?_
      rw [sum_div]
      apply sum_le_sum
      intro j hj
      have hj1 := (mem_Ico.mp hj).1
      have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj1
      have hkj : k ≤ k.ascFactorial j := by
        exact (by simpa using Nat.pow_le_pow_right hk hj1 : k ≤ k^j).trans
          (Nat.pow_succ_le_ascFactorial k j)
      have hkjR : (k : ℝ) ≤ k.ascFactorial j := by exact_mod_cast hkj
      rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      have hmul : (k.ascFactorial j : ℝ) ≤ (j : ℝ)*(k.ascFactorial j : ℝ) :=
        le_mul_of_one_le_left (by positivity) hjR
      exact div_le_div₀ (by positivity) (factors_bound j hz) hkP (hkjR.trans hmul))
  simpa only [← mul_div_assoc] using h

private theorem potential_limit (m k : ℕ) (hk : 0 < k) :
    Tendsto (fun r : ℕ => moment (potential m (k+r))) atTop (𝓝 0) := by
  have hkInf : Tendsto (fun r : ℕ => ((k+r : ℕ) : ℝ)) atTop atTop := by
    have hh : Tendsto (fun r : ℕ => ((r+k : ℕ) : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat k)
    simpa only [Nat.add_comm] using hh
  have hlim : Tendsto (fun r : ℕ => 2*(∑ j ∈ Ico 1 m, (j.factorial : ℝ))/((k+r : ℕ) : ℝ))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hkInf
  have hneg := hlim.neg
  rw [neg_zero] at hneg
  exact hneg.squeeze hlim (fun r => (abs_le.mp (potential_bound m (by omega : 0 < k+r))).1)
    (fun r => (abs_le.mp (potential_bound m (by omega : 0 < k+r))).2)

private theorem asc_step_real {k j : ℕ} (hk : 0 < k) (hj : 0 < j) :
    ((j : ℝ) * (k.ascFactorial j : ℝ))⁻¹ -
      ((j : ℝ) * ((k+1).ascFactorial j : ℝ))⁻¹ =
      (k.ascFactorial (j+1) : ℝ)⁻¹ := by
  have h := congrArg Complex.re (asc_step hk hj)
  rw [← Complex.ofReal_natCast j, ← Complex.ofReal_natCast (k.ascFactorial j),
    ← Complex.ofReal_natCast ((k+1).ascFactorial j), ← Complex.ofReal_natCast (k.ascFactorial (j+1))] at h
  simpa only [← Complex.ofReal_mul, ← Complex.ofReal_inv, ← Complex.ofReal_sub,
    Complex.ofReal_re] using h

private theorem moment_tail (m k : ℕ) (hm : 0 < m) (hk : 2 ≤ k) (hmk : m ≤ k)
    {T : ℝ} (hT : Tendsto (fun r : ℕ => ∑ i ∈ range r, defect (1/((k+i : ℕ) : ℝ)))
      atTop (𝓝 T)) :
    |T - moment (potential m k)| ≤
      8*(m.factorial : ℝ)/((m : ℝ)*(k.ascFactorial m : ℝ)) := by
  let b (i : ℕ) : ℝ := 8*(m.factorial : ℝ)/((m : ℝ)*((k+i).ascFactorial m : ℝ))
  let p (i : ℕ) : ℝ := moment (potential m (k+i))
  have hs (i : ℕ) : |defect (1/((k+i : ℕ) : ℝ)) - (p i-p (i+1))| ≤ b i-b (i+1) := by
    have he := asc_step_real (k := k+i) (j := m) (by omega) hm
    simp only [div_eq_mul_inv, b, ← mul_sub, ← Nat.add_assoc]
    rw [he]
    exact step_moment m hm (by omega) (by omega)
  have hfin (r : ℕ) :
      |(∑ i ∈ range r, defect (1/((k+i : ℕ) : ℝ))) - (p 0-p r)| ≤ b 0 := by
    rw [← sum_range_sub' p, ← sum_sub_distrib]
    calc
      _ ≤ ∑ i ∈ range r, |defect (1/((k+i : ℕ) : ℝ)) - (p i-p (i+1))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ range r, (b i-b (i+1)) := sum_le_sum fun i _ => hs i
      _ ≤ b 0 := by rw [sum_range_sub']; apply sub_le_self; dsimp [b]; positivity
  have hconst : Tendsto (fun _ : ℕ => p 0) atTop (𝓝 (p 0)) := tendsto_const_nhds
  have hlim := (hT.sub (hconst.sub (potential_limit m k (by omega)))).abs
  simp only [sub_zero] at hlim
  simpa only [p, b, Nat.add_zero] using le_of_tendsto hlim (Eventually.of_forall hfin)

end PhaseTail

namespace PhaseTail

private theorem moment_add {f g : ℂ → ℂ} (hf : momentIntegrable f) (hg : momentIntegrable g) :
    moment (fun z => f z + g z) = moment f + moment g := by
  unfold moment
  simp only [Complex.add_re, intervalIntegral.integral_add hf.1 hg.1,
    intervalIntegral.integral_add hf.2 hg.2]
  ring

private theorem moment_mul (r : ℝ) (f : ℂ → ℂ) :
    moment (fun z => (r : ℂ)*f z) = r*moment f := by
  unfold moment
  simp only [Complex.re_ofReal_mul, intervalIntegral.integral_const_mul, mul_sub]

private theorem moment_sum {s : Finset ℕ} {f : ℕ → ℂ → ℂ}
    (hf : ∀ i ∈ s, momentIntegrable (f i)) :
    moment (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, moment (f i) := by
  unfold moment
  simp only [Complex.re_sum,
    intervalIntegral.integral_finsetSum (fun i hi => (hf i hi).1),
    intervalIntegral.integral_finsetSum (fun i hi => (hf i hi).2), sum_sub_distrib]

private def addHead (c : ℤ) : List ℤ → List ℤ
  | [] => [c]
  | d :: ds => (c+d) :: ds

private def mulLinear (j : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: as => (j*a) :: addHead (-a) (mulLinear j as)

private def coeffs : ℕ → List ℤ
  | 0 => [1]
  | j+1 => mulLinear j (coeffs j)

private def polynomial (z : ℂ) : List ℤ → ℂ
  | [] => 0
  | a :: as => (a : ℂ) + z*polynomial z as

private theorem polynomial_addHead (z : ℂ) (a : ℤ) (cs : List ℤ) :
    polynomial z (addHead a cs) = (a : ℂ) + polynomial z cs := by
  cases cs <;> simp [addHead, polynomial, add_assoc]

private theorem polynomial_mulLinear (z : ℂ) (j : ℤ) (cs : List ℤ) :
    polynomial z (mulLinear j cs) = ((j : ℂ)-z)*polynomial z cs := by
  induction cs with
  | nil => simp [mulLinear, polynomial]
  | cons a as ih =>
    rw [mulLinear, polynomial, polynomial_addHead, ih, polynomial]
    push_cast
    ring

private theorem polynomial_coeffs (z : ℂ) (j : ℕ) :
    polynomial z (coeffs j) = factors j z := by
  induction j with
  | zero => simp [coeffs, polynomial, factors]
  | succ j ih =>
    rw [coeffs, polynomial_mulLinear, ih]
    simp [factors, prod_range_succ, mul_comm]

private theorem length_addHead_of_ne (a : ℤ) {cs : List ℤ} (h : cs ≠ []) :
    (addHead a cs).length = cs.length := by cases cs <;> simp_all [addHead]

private theorem length_mulLinear (i : ℤ) (a : ℤ) (cs : List ℤ) :
    (mulLinear i (a :: cs)).length = (a :: cs).length+1 := by
  induction cs generalizing a with
  | nil => simp [mulLinear, addHead]
  | cons c cs ih =>
    rw [mulLinear, List.length_cons, length_addHead_of_ne _ (by simp [mulLinear]), ih]
    simp [Nat.add_assoc]

private theorem length_coeffs (j : ℕ) : (coeffs j).length = j+1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    cases h : coeffs j with
    | nil => simp [h] at ih
    | cons a cs => rw [coeffs, h, length_mulLinear, ← h, ih]

private theorem polynomial_continuous (cs : List ℤ) : Continuous (fun z => polynomial z cs) := by
  induction cs with
  | nil => exact continuous_const
  | cons a as ih => exact continuous_const.add (continuous_id.mul ih)

private def momentDen : ℕ := 0x1823a725a960faa3fb9799a1f9c990dbba47a3400e9eb6ab1d4d94673052371793839aaae8c851c772068373568d7b09d71243f6209a3ecea52eff442a32536d4cd6935653d5aa10851f0be6f3c89335cd1b4f6a741d9522dc9989bf64e35e4950086ec027661c6ebc03456c430832a6486a4d2dae88c7a048faa3b941192224bc7ed437d82faf12ee92391aab0f371107ff6f7592f060d26f3f6a16a140b891b745fc2b2e4490ac534fe6b77e672f1096915cc2737cb994a5e61c97de74aa920d49554955434f7ac30c445788beed92637f3d9695f9ec78fa89b7245b4aed206f21f8119784fa7e90dd98cd7572fc47ee49bfecabe2bef593ede6a3c7535d47e7f95b9703bdef6a0ae03606033068976e47a7da056a0c55fe4ab5ddf1762aee95f88be8f5f5206fc0b1317f88ecbd770436544e64fd228b97dba9430cada8646124b75f70713df459e2ca8f1ea03e2d9180254b052533f3f2b26540aad11f8f798bbfca2166becf003717e97feea8350d44ff71558a9952b9e83d413706f10eeea351c4b1f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private theorem momentDen_eq : momentDen = (480 : ℕ).factorial * 2^480 := by
  decide +kernel

private theorem denominator_pos : 0 < momentDen := by
  rw [momentDen_eq]
  exact Nat.mul_pos (Nat.factorial_pos _) (pow_pos (by decide) _)

private def weight (i : ℕ) : ℤ :=
  if i%2=0 then
    (momentDen/((i+1)*2^i) : ℕ) - (-1 : ℤ)^(i/2)*(momentDen/(i+1) : ℕ)
  else 0

set_option maxRecDepth 4096 in
private theorem weight_spec {i : ℕ} (hi : i < 480) :
    (weight i : ℝ)/(momentDen : ℝ) =
      if i%2=0 then 1/(((i : ℝ)+1)*2^i)-(-1 : ℝ)^(i/2)/((i : ℝ)+1) else 0 := by
  have h₁ : i+1 ∣ (480 : ℕ).factorial := Nat.dvd_factorial (by omega) (by omega)
  have h₂ : 2^i ∣ (2 : ℕ)^480 := pow_dvd_pow _ hi.le
  have h₃ : (i+1)*2^i ∣ momentDen := by rw [momentDen_eq]; exact Nat.mul_dvd_mul h₁ h₂
  have h₄ : i+1 ∣ momentDen := by rw [momentDen_eq]; exact h₁.trans (Nat.dvd_mul_right _ _)
  have cast_div (d : ℕ) (hd : 0 < d) (hh : d ∣ momentDen) :
      ((momentDen/d : ℕ) : ℝ) = (momentDen : ℝ)/d := by
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    apply (eq_div_iff hdR.ne').mpr
    exact_mod_cast Nat.div_mul_cancel hh
  have hp : (momentDen : ℝ) ≠ 0 := by exact_mod_cast denominator_pos.ne'
  by_cases h : i%2=0
  · have hc₃ := cast_div _ (by positivity : 0 < (i+1)*2^i) h₃
    have hc₄ := cast_div _ (by positivity : 0 < i+1) h₄
    simp only [weight, if_pos h, Int.cast_sub, Int.cast_natCast, Int.cast_mul,
      Int.cast_pow, Int.cast_neg, Int.cast_one, hc₃, hc₄, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
    generalize (momentDen : ℝ) = D at hp ⊢
    have hi' : (i : ℝ)+1 ≠ 0 := by positivity
    field_simp [hp, hi']
  · simp only [weight, if_neg h, Int.cast_zero, zero_div]

private theorem moment_power (i : ℕ) :
    moment (fun z => z^i) =
      if i%2=0 then 1/(((i : ℝ)+1)*2^i)-(-1 : ℝ)^(i/2)/((i : ℝ)+1) else 0 := by
  have hl (x : ℝ) : (((x : ℂ)^i).re) = x^i := by simp [← Complex.ofReal_pow]
  have hr (x : ℝ) : ((((x : ℂ)*Complex.I)^i).re) = x^i*(Complex.I^i).re := by
    rw [mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  unfold moment
  simp_rw [hl, hr, mul_comm _ (Complex.I^i).re]
  rw [intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  have hz : (0:ℝ)^(i+1) = 0 := zero_pow (by omega)
  rw [hz, one_pow, sub_zero]
  obtain ⟨j, h | h⟩ : ∃ j : ℕ, i = 2*j ∨ i = 2*j+1 := ⟨i/2, by omega⟩
  · have hmod : i%2=0 := by omega
    have hdiv : i/2=j := by omega
    have he : (Complex.I^i).re = (-1 : ℝ)^j := by
      rw [h, pow_mul, Complex.I_sq]
      rw [← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_pow,
        Complex.ofReal_re]
    have hos : Odd (i+1) := ⟨j, by omega⟩
    rw [if_pos hmod, hdiv, he, show (-1/2:ℝ) = -(1/2) by ring, hos.neg_pow, sub_neg_eq_add]
    simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow, pow_succ, one_mul]
    ring
  · have hmod : i%2≠0 := by omega
    have he : (Complex.I^i).re = 0 := by
      rw [h, pow_succ, pow_mul, Complex.I_sq]
      rw [← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_pow,
        Complex.re_ofReal_mul, Complex.I_re, mul_zero]
    have hes : Even (i+1) := ⟨j+1, by omega⟩
    rw [if_neg hmod, he, zero_mul, sub_zero, show (-1/2:ℝ) = -(1/2) by ring, hes.neg_pow, sub_self, zero_div]

private def evalMoment (i : ℕ) : List ℤ → ℤ
  | [] => 0
  | a :: as => a * weight i + evalMoment (i+1) as

set_option maxRecDepth 4096 in
private theorem evalMoment_spec (i : ℕ) (cs : List ℤ) (hi : i+cs.length ≤ 480) :
    (evalMoment i cs : ℝ)/(momentDen : ℝ) = moment (fun z => z^i*polynomial z cs) := by
  induction cs generalizing i with
  | nil => simp only [evalMoment, Int.cast_zero, zero_div, polynomial, mul_zero, moment_const]
  | cons a as ih =>
    have hc : i+1+as.length ≤ 480 := by simp only [List.length_cons] at hi; omega
    have hsplit (z : ℂ) : z^i*polynomial z (a::as) =
        (a : ℂ)*z^i + z^(i+1)*polynomial z as := by rw [polynomial, pow_succ]; ring
    simp_rw [hsplit]
    have hp : Continuous (fun z : ℂ => (a : ℂ)*z^i) := by fun_prop
    have hq : Continuous (fun z : ℂ => z^(i+1)*polynomial z as) :=
      (continuous_id.pow _).mul (polynomial_continuous _)
    rw [moment_add (momentIntegrable_continuous hp) (momentIntegrable_continuous hq),
      ← Complex.ofReal_intCast, moment_mul, ← ih _ hc, evalMoment]
    push_cast
    have hweight := weight_spec (i := i) (by omega)
    rw [← moment_power] at hweight
    rw [← hweight]
    ring

private theorem moment_potential (m k : ℕ) (hm : m ≤ 480) :
    moment (potential m k) =
      ∑ j ∈ Ico 1 m, (evalMoment 0 (coeffs j) : ℝ)/
        ((momentDen : ℝ)*(j : ℝ)*(k.ascFactorial j : ℝ)) := by
  unfold potential
  have hc (j : ℕ) : Continuous (fun z : ℂ => factors j z / ((j : ℂ)*(k.ascFactorial j : ℂ))) := by
    simp_rw [← polynomial_coeffs]
    exact (polynomial_continuous _).div_const _
  rw [moment_sum (fun j _ => momentIntegrable_continuous (hc j))]
  apply sum_congr rfl
  intro j hj
  have hw := evalMoment_spec 0 (coeffs j) (by rw [length_coeffs]; have := (mem_Ico.mp hj).2; omega)
  simp_rw [pow_zero, one_mul, polynomial_coeffs] at hw
  have he (z : ℂ) : factors j z / ((j : ℂ)*(k.ascFactorial j : ℂ)) =
      ((((j : ℝ)*(k.ascFactorial j : ℝ))⁻¹ : ℝ) : ℂ)*factors j z := by
    rw [Complex.ofReal_inv, Complex.ofReal_mul]
    push_cast
    rw [div_eq_mul_inv, mul_comm]
  simp_rw [he]
  rw [moment_mul, ← hw]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end PhaseTail

namespace PhaseTail

private def mterm (j : ℕ) (cs : List ℤ) : ℤ :=
  (PhaseLog.fine : ℤ) * evalMoment 0 cs / (momentDen*j*(5501 : ℕ).ascFactorial j : ℕ)

private def loop : ℕ → ℕ → List ℤ → ℤ
  | 0, _, _ => 0
  | n+1, j, cs => mterm j cs + loop n (j+1) (mulLinear j cs)

private def mchunk (j n : ℕ) : ℤ := loop n j (coeffs j)

private theorem mchunk_succ (j n : ℕ) :
    mchunk j (n+1) = mterm j (coeffs j) + mchunk (j+1) n := rfl

theorem mchunk_add (j m n : ℕ) :
    mchunk j (m+n) = mchunk j m + mchunk (j+m) n := by
  induction m generalizing j with
  | zero => simp only [Nat.zero_add, Nat.add_zero, mchunk, loop, zero_add]
  | succ m ih =>
    rw [Nat.succ_add, mchunk_succ, mchunk_succ, ih]
    rw [show j+1+m = j+(m+1) by omega, add_assoc]

private theorem int_floor_bounds {a b : ℤ} (hb : 0 < b) :
    ((a/b : ℤ) : ℝ) ≤ (a : ℝ)/b ∧ (a : ℝ)/b ≤ ((a/b : ℤ) : ℝ)+1 := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  constructor
  · apply (le_div_iff₀ hbR).mpr
    exact_mod_cast Int.ediv_mul_le a hb.ne'
  · apply (div_le_iff₀ hbR).mpr
    have h₁ := Int.emod_lt_of_pos a hb
    have h₂ := Int.emod_add_ediv_mul a b
    have h₃ : a ≤ (a/b+1)*b := by nlinarith only [h₁, h₂]
    exact_mod_cast h₃

private noncomputable def realTerm (j : ℕ) : ℝ :=
  (PhaseLog.fine : ℝ) * ((evalMoment 0 (coeffs j) : ℝ)/
    ((momentDen : ℝ)*(j : ℝ)*((5501 : ℕ).ascFactorial j : ℝ)))

private theorem mterm_bounds (j : ℕ) (hj : 0 < j) :
    (mterm j (coeffs j) : ℝ) ≤ realTerm j ∧
      realTerm j ≤ (mterm j (coeffs j) : ℝ)+1 := by
  let b : ℕ := momentDen*j*(5501 : ℕ).ascFactorial j
  have hb : 0 < b := Nat.mul_pos (Nat.mul_pos denominator_pos hj) (asc_pos (by decide) _)
  have h := int_floor_bounds (a := (PhaseLog.fine : ℤ)*evalMoment 0 (coeffs j))
    (b := (b : ℤ)) (by exact_mod_cast hb)
  simp only [Int.cast_mul, Int.cast_natCast] at h
  have he : (((PhaseLog.fine : ℝ) * (evalMoment 0 (coeffs j) : ℝ)) / (b : ℝ)) = realTerm j := by
    unfold b realTerm
    push_cast
    ring
  rw [he] at h
  exact h

private theorem mchunk_bounds (j n : ℕ) (hj : 0 < j) :
    (mchunk j n : ℝ) ≤ ∑ i ∈ Ico j (j+n), realTerm i ∧
      (∑ i ∈ Ico j (j+n), realTerm i) ≤ (mchunk j n : ℝ)+n := by
  induction n generalizing j with
  | zero => simp only [mchunk, loop, Nat.add_zero, Ico_self, sum_empty, Int.cast_zero, Nat.cast_zero, add_zero, le_refl, and_self]
  | succ n ih =>
    have hset : insert j (Ico (j+1) ((j+1)+n)) = Ico j (j+(n+1)) := by
      ext i
      simp only [mem_insert, mem_Ico]
      omega
    rw [← hset, sum_insert (by simp), mchunk_succ]
    push_cast
    obtain ⟨h₁,h₂⟩ := mterm_bounds j hj
    obtain ⟨hl,hu⟩ := ih (j+1) (by omega)
    constructor <;> linarith only [h₁,h₂,hl,hu]

private def momentLo : ℕ := 0x7301cd5ce3d4506545da20b64b477997024f45356f765f56078b7488857470099a116c46d8f15f39b088132da49a19aefbcfeaaf03e81c35aa9ef912b277ea44f11f9291ac432587cae5454ed93a9551e11410c7a9c7b36d21e37eefdb0a00cb8b84423a0741a151a2a269114919ae1878945a09b51ef87b8aaae6b03a63ca7753329a281bf1a35a58fdb0581d3b5e9c1c6a346677f8e098a76fff3c4462123b177829a0de0cbb2dc983ed54daff993335d18eb2f4a3e18501da88d787bf3971c28f0ce58947340287231a4c9b5e48c67b9bc5d579677e0adbece6e7709ded7f53037036598a6cf11d19e30adf5ee9e910485054667c95431b509a6df3837a55f11fc9239573865c73ba2f84f0add47a308ce41fc3943339c8249d494a4fa14c91b

end PhaseTail

namespace OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
def H1 : Prop :=
  (PhaseLog.logLo : ℝ) ≤ (PhaseLog.scale : ℝ)*Real.log (11001/2) ∧
    (PhaseLog.scale : ℝ)*Real.log (11001/2) ≤ ((PhaseLog.logLo+1 : ℕ) : ℝ)

def H2 : Prop :=
  (1000000 : ℤ)*(PhaseTail.momentLo : ℤ) ≤ PhaseTail.mchunk 1 479 ∧
    PhaseTail.mchunk 1 479 + 479 ≤ (1000000 : ℤ)*((PhaseTail.momentLo : ℤ)+1)

open Finset

set_option maxRecDepth 4096 in
private theorem moment_anchor (hint : H2) :
    (PhaseTail.momentLo : ℝ) ≤ (PhaseLog.scale : ℝ)*PhaseTail.moment (PhaseTail.potential 480 5501) ∧
      (PhaseLog.scale : ℝ)*PhaseTail.moment (PhaseTail.potential 480 5501) ≤ ((PhaseTail.momentLo+1 : ℕ) : ℝ) := by
  obtain ⟨hl, hu⟩ := PhaseTail.mchunk_bounds 1 479 (by decide)
  have he :
      (∑ i ∈ Ico 1 (1+479), PhaseTail.realTerm i) =
        (PhaseLog.fine : ℝ)*PhaseTail.moment (PhaseTail.potential 480 5501) := by
    rw [PhaseTail.moment_potential 480 5501 le_rfl, mul_sum]
    rfl
  rw [he] at hl hu
  have hn₁ : (1000000 : ℤ)*(PhaseTail.momentLo : ℤ) ≤ PhaseTail.mchunk 1 479 := hint.1
  have hn₂ : PhaseTail.mchunk 1 479+479 ≤ (1000000 : ℤ)*((PhaseTail.momentLo : ℤ)+1) := hint.2
  have h₁ : (1000000 : ℝ)*(PhaseTail.momentLo : ℝ) ≤ (PhaseTail.mchunk 1 479 : ℝ) := by exact_mod_cast hn₁
  have h₂ : (PhaseTail.mchunk 1 479 : ℝ)+479 ≤ (1000000 : ℝ)*((PhaseTail.momentLo : ℝ)+1) := by exact_mod_cast hn₂
  rw [PhaseLog.fine_cast] at hl hu
  push_cast at hu ⊢
  constructor <;> linarith only [hl, hu, h₁, h₂]


open Arxiv.«2607.05739»
private lemma log_step {D : ℝ → ℝ} (hd : ∀ x, D x = Real.log (1+x/2) - Real.log (1-x/2) - Real.arctan x) (k : ℕ) :
    Real.arctan (1/((k:ℝ)+1)) + D (1/((k:ℝ)+1)) =
      Real.log ((k:ℝ)+1+1/2) - Real.log ((k:ℝ)+1/2) := by
  have h₁ : 1+(1/((k:ℝ)+1))/2 = ((k:ℝ)+1+1/2)/((k:ℝ)+1) := by
    field_simp
  have h₂ : 1-(1/((k:ℝ)+1))/2 = ((k:ℝ)+1/2)/((k:ℝ)+1) := by
    field_simp
    ring
  rw [hd, h₁, h₂, Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity)]
  ring

private lemma finite_telescope {D : ℝ → ℝ} (hd : ∀ x, D x = Real.log (1+x/2) - Real.log (1-x/2) - Real.arctan x) (n : ℕ) :
    angleSum n + ∑ k ∈ Finset.range n, D (1/((k:ℝ)+1)) =
      Real.log ((n:ℝ)+1/2) - Real.log (1/2) := by
  induction n with
  | zero => simp [angleSum]
  | succ n ih =>
    have h : angleSum (n+1) = angleSum n + Real.arctan (1/((n:ℝ)+1)) := by
      unfold angleSum
      rw [Finset.sum_Icc_succ_top (by omega : 1≤n+1)]
      simp
    rw [h, Finset.sum_range_succ, Nat.cast_succ]
    linarith only [ih, log_step hd n]


private noncomputable def phaseConstant : ℝ :=
  -Real.log (1/2) - ∑' r : ℕ, PhaseTail.defect (1/((r : ℝ)+1))

private theorem defect_partial (r : ℕ) :
    ∑ i ∈ range r, PhaseTail.defect (1/((5501+i : ℕ) : ℝ)) =
      angleSum 5500 - Real.log (11001/2) -
        (angleSum (5500+r) - Real.log (((5500+r : ℕ) : ℝ)+1/2)) := by
  have h₁ := finite_telescope (D := PhaseTail.defect) (fun _ => rfl) 5500
  have h₂ := finite_telescope (D := PhaseTail.defect) (fun _ => rfl) (5500+r)
  rw [sum_range_add] at h₂
  have he (i : ℕ) : ((5500+i : ℕ) : ℝ)+1 = ((5501+i : ℕ) : ℝ) := by
    push_cast
    ring
  simp only [he] at h₂
  rw [show ((5500 : ℕ) : ℝ)+1/2 = 11001/2 by norm_num] at h₁
  linarith only [h₁,h₂]

private theorem centered_limit :
    Tendsto (fun n : ℕ => angleSum n - Real.log ((n : ℝ)+1/2)) atTop (𝓝 phaseConstant) := by
  have h₁ : Tendsto (fun n : ℕ => angleSum n - Real.log (n : ℝ)) atTop (𝓝 phaseConstant) :=
    ArctanPhase.explicit_limit
  have h₂ := (Real.tendsto_log_comp_add_sub_log (1/2)).comp tendsto_natCast_atTop_atTop
  have hh := h₁.sub h₂
  rw [sub_zero] at hh
  refine hh.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_def]
  ring

private theorem tail_anchor :
    |angleSum 5500 - Real.log (11001/2) - phaseConstant -
      PhaseTail.moment (PhaseTail.potential 480 5501)| ≤
      8*((480 : ℕ).factorial : ℝ)/((480 : ℝ)*((5501 : ℕ).ascFactorial 480 : ℝ)) := by
  apply PhaseTail.moment_tail 480 5501 (by decide) (by decide) (by decide)
  simp_rw [defect_partial]
  have hcomp : Tendsto (fun r : ℕ => angleSum (5500+r) -
      Real.log (((5500+r : ℕ) : ℝ)+1/2)) atTop (𝓝 phaseConstant) := by
    simpa only [Function.comp_def, Nat.add_comm] using centered_limit.comp (tendsto_add_atTop_nat 5500)
  exact tendsto_const_nhds.sub hcomp

set_option maxRecDepth 4096 in
private theorem tail_error :
    (PhaseLog.scale : ℝ) *
      |angleSum 5500 - Real.log (11001/2) - phaseConstant -
        PhaseTail.moment (PhaseTail.potential 480 5501)| ≤ 1 := by
  have hn : PhaseLog.scale * (8*(480 : ℕ).factorial) ≤ 480*(5501 : ℕ).ascFactorial 480 := by
    decide +kernel
  have hr : (PhaseLog.scale : ℝ) * (8*((480 : ℕ).factorial : ℝ)) ≤
      (480 : ℝ)*((5501 : ℕ).ascFactorial 480 : ℝ) := by exact_mod_cast hn
  have hp : 0 < ((5501 : ℕ).ascFactorial 480 : ℝ) := by
    exact_mod_cast PhaseTail.asc_pos (by decide : 0 < (5501 : ℕ)) 480
  have hb := mul_le_mul_of_nonneg_left tail_anchor (show 0 ≤ (PhaseLog.scale : ℝ) by positivity)
  refine hb.trans ?_
  rw [← mul_div_assoc]
  exact (div_le_one (by positivity)).mpr hr

private def L : ℕ := 0x22aa4d23e34475cfd1ca799d30ec8ecb63897f596bbdc6884a63cb4bf6d954e52036b53a06e12e667e58e049300782296ace16ce63e08dd93b4cc70113feb7171014d9d80283ee5154252d53a535f216dab5ceec7b3841fb091c112da679eed362d86f80be736c8341c4c79d4934d694b56b597cf3841c0aa9b60c259157aab6cc74195b084862edd4afd532da1fd8da147f049c2de6c2c76990a0f9a0952f63f14b8d5ce4fa98dd4aa6886a93ac52e96dfc9941156c733e049ea9b696c4008c750462f254335caae7f45a4af821334bbecee913e2514ef55e9b890961e5a9aea0b7667c895bcb2c1b40251663ea7df06ad5f7db1dcc810d15d4ad99f3b4e4899ac9041c04a4bed8906f48ea257600687616e3ea9fea85d4876136be661401fde0fbf174a31
private def C : ℕ := 0x12c49ff98094ad6cca2409a6e7c18b89fa7872453a5c36e11571d36e70cc186ef1cb137c921594c7e168b4221275d24b604e286793a7a1f8768719d82ecc7881ab08e2eee671184bfa80a9db5ce2babcf3dca9cadbd17c42d24f7ddd6b9e467fccda5243d97fdd0da7fa9e9f0b8e4d46ec3eace453a6dcfe2ebdc0bdbcd2cce0f219d64df074e779aa2ce85dd9fa1f68beb8e4742153ca57383ba1821aea0bdb7df97478849bc095ed8861aad89068ccf35315a8d3b6fcc24d52aef6e73f4c26d388f1752c86a76bccbe047f2be63b32feebd6850b287a09e3668dbdcf12072b53e63ba5bbcc8249b252254cf0cb4135ad8a801549d5edd4636606a83e542471b67f073c45898d114b7ca914a592c0c684cc208857eadec22b0e498f17d89bf042579c2308

set_option maxRecDepth 4096 in
private theorem anchor_to_constant (hlog : H1) (hmoment : H2)
    (ha : (L : ℝ) ≤ (PhaseLog.scale : ℝ)*angleSum 5500 ∧
      (PhaseLog.scale : ℝ)*angleSum 5500 ≤ ((L+672783 : ℕ) : ℝ)) :
    (C : ℝ) ≤ (PhaseLog.scale : ℝ)*phaseConstant ∧
      (PhaseLog.scale : ℝ)*phaseConstant ≤ ((C+696630 : ℕ) : ℝ) := by
  have hx₁ : C + (PhaseLog.logLo+1) + (PhaseTail.momentLo+1) + 1 ≤ L := by decide +kernel
  have hx₂ : L+672783+1 ≤ C+696630+PhaseLog.logLo+PhaseTail.momentLo := by decide +kernel
  have hx₁r : (C : ℝ) + ((PhaseLog.logLo : ℝ)+1) + ((PhaseTail.momentLo : ℝ)+1) + 1 ≤ L := by
    exact_mod_cast hx₁
  have hx₂r : (L : ℝ)+672783+1 ≤ (C : ℝ)+696630+PhaseLog.logLo+PhaseTail.momentLo := by
    exact_mod_cast hx₂
  have ht := tail_error
  rw [← abs_of_nonneg (show 0 ≤ (PhaseLog.scale : ℝ) by positivity), ← abs_mul] at ht
  obtain ⟨htl, htu⟩ := abs_le.mp ht
  obtain ⟨hll, hlu⟩ := hlog
  obtain ⟨hml, hmu⟩ := moment_anchor hmoment
  obtain ⟨hal, hau⟩ := ha
  push_cast at hau hlu hmu ⊢
  constructor <;> linarith only [hal, hau, hll, hlu, hml, hmu, htl, htu, hx₁r, hx₂r]

theorem main : H1 → H2 → OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro hlog hmoment
  exact anchor_to_constant hlog hmoment

end OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1

section

-- Credit: @bigdegenenergy

open Finset


namespace PhaseLogCertificate

def scale : ℕ := 10 ^ 200 * 10 ^ 200 * 10 ^ 200 * 10 ^ 105
def fine : ℕ := scale * 1000000

private theorem mul_num_cast (x : ℕ) : ((x*1000000 : ℕ) : ℝ) = (x : ℝ)*1000000 := by
  push_cast
  norm_num

theorem fine_cast : (fine : ℝ) = (scale : ℝ)*1000000 := mul_num_cast scale

private theorem fine_pos : 0 < fine := by unfold fine scale; positivity

private def term (a b i : ℕ) : ℕ :=
  (2*fine*a^(2*i+1)) / (b^(2*i+1)*(2*i+1))

private def chunk (a b start : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => chunk a b start n + term a b (start+n)

private theorem chunk_add (a b s m n : ℕ) :
    chunk a b s (m+n) = chunk a b s m + chunk a b (s+m) n := by
  induction n with
  | zero => simp [chunk]
  | succ j ih =>
    rw [Nat.add_succ, chunk, chunk, ih]
    simp only [Nat.add_assoc]

private theorem term_bounds (a b i : ℕ) (hb : 0 < b) :
    ((term a b i : ℕ) : ℝ) ≤
      (fine : ℝ) * (2*((a : ℝ)/b)^(2*i+1)/(2*(i:ℝ)+1)) ∧
    (fine : ℝ) * (2*((a : ℝ)/b)^(2*i+1)/(2*(i:ℝ)+1)) ≤
      (term a b i : ℝ)+1 := by
  let u := 2*fine*a^(2*i+1)
  let v := b^(2*i+1)*(2*i+1)
  have hv : 0 < v := by unfold v; positivity
  have hvr : (0 : ℝ) < v := by exact_mod_cast hv
  have he : (u : ℝ)/(v : ℝ) =
      (fine : ℝ) * (2*((a : ℝ)/b)^(2*i+1)/(2*(i:ℝ)+1)) := by
    simp only [u, v, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, div_pow]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_pow]
    ring
  rw [← he]
  change ((u/v : ℕ) : ℝ) ≤ (u : ℝ)/v ∧ (u : ℝ)/v ≤ ((u/v : ℕ) : ℝ)+1
  constructor
  · apply (le_div_iff₀ hvr).mpr
    exact_mod_cast Nat.div_mul_le_self u v
  · apply (div_le_iff₀ hvr).mpr
    exact_mod_cast (by simpa only [Nat.mul_comm] using (Nat.lt_mul_div_succ u hv).le : u ≤ (u/v+1)*v)

private theorem chunk_bounds (a b n : ℕ) (hb : 0 < b) :
    ((chunk a b 0 n : ℕ) : ℝ) ≤
      ∑ i ∈ range n, (fine : ℝ) * (2*((a : ℝ)/b)^(2*i+1)/(2*(i:ℝ)+1)) ∧
    (∑ i ∈ range n, (fine : ℝ) * (2*((a : ℝ)/b)^(2*i+1)/(2*(i:ℝ)+1))) ≤
      (chunk a b 0 n : ℝ)+n := by
  induction n with
  | zero => simp [chunk]
  | succ n ih =>
    rw [chunk, Nat.zero_add, sum_range_succ]
    push_cast
    obtain ⟨h₁, h₂⟩ := term_bounds a b n hb
    constructor <;> linarith only [ih.1, ih.2, h₁, h₂]

private theorem log_bounds (a b n : ℕ) (hab : a < b)
    (he : (fine : ℝ) * (2*((a : ℝ)/b)^(2*n+1)/(1-((a : ℝ)/b)^2)) ≤ 1) :
    ((chunk a b 0 n : ℕ) : ℝ) ≤
      (fine : ℝ) * Real.log ((1+(a : ℝ)/b)/(1-(a : ℝ)/b)) ∧
    (fine : ℝ) * Real.log ((1+(a : ℝ)/b)/(1-(a : ℝ)/b)) ≤
      ((chunk a b 0 n : ℕ) : ℝ)+n+1 := by
  let x := (a : ℝ)/b
  have hb : 0 < b := by omega
  have hx₀ : 0 ≤ x := by dsimp [x]; positivity
  have hx₁ : x < 1 := (div_lt_one (by exact_mod_cast hb)).mpr (by exact_mod_cast hab)
  have hf : 0 ≤ (fine : ℝ) := by positivity
  have h₁ := mul_le_mul_of_nonneg_left (Real.sum_range_le_log_div hx₀ hx₁ n) (show 0 ≤ (fine : ℝ)*2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (Real.log_div_le_sum_range_add hx₀ hx₁ n) (show 0 ≤ (fine : ℝ)*2 by positivity)
  have heq : ((fine : ℝ)*2) * (∑ i ∈ range n, x^(2*i+1)/(2*(i:ℝ)+1)) =
      ∑ i ∈ range n, (fine : ℝ)*(2*x^(2*i+1)/(2*(i:ℝ)+1)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [heq] at h₁
  rw [mul_add, heq] at h₂
  obtain ⟨hl, hu⟩ := chunk_bounds a b n hb
  change (fine : ℝ) * (2*x^(2*n+1)/(1-x^2)) ≤ 1 at he
  have herr : (fine : ℝ)*2*(x^(2*n+1)/(1-x^2)) ≤ 1 := by convert he using 1 <;> ring
  change _ ≤ (fine : ℝ)*Real.log ((1+x)/(1-x)) ∧
    (fine : ℝ)*Real.log ((1+x)/(1-x)) ≤ _
  constructor <;> linarith only [hl, hu, h₁, h₂, herr]

private def two0 : ℕ := 0x292134db4cd811a73592e340635a135e302ecf94c26a7df2cdf3e175f5265eaae38c0443f07a8375ea0c9fa2c1f7c01e30b107bb3c8b609ff2fd00036fd9a1751bbf34fc0029552cb3ba179d0be0f8ec0d7d4fc2fc06ddf23feae1fd47a3da74bb2692612e4bc9ad042afa0789535d683d55da91dd578ffea3f89a7f992648a08d1fa7d249413b22d943a39a1b3d6984abce92735d7c587e8217aea2a8ea835686b095e3d2983d0a87eb76a97eb8e60764b7dc2c51f2156d68d0994f834ddb46d60889b188e2b907f9cd625b041438b9a220c42e710814d8d6b9ef3923c90cb42e929564649883f17ec81d01c6d073d7a5b0818669f88b49abbec75dfafb282d7725b6a9708213ffd1b3128761707860b40e77a5e3083c58a514eb9d420ced289c995d4e6428b55
private theorem twoSpec0 : chunk 1 3 0 32 = two0 := by
  decide +kernel

private def two32 : ℕ := 0x4077db5b9e3cd0c3a7d8d9e6dbda95fa3745e5a76eecebd5b3320a15d237f32742b1c5e72f074e4fba78179eb33f7a3798f68cea63569cbfe05d0105f3f18b17c7b7929e14ef46c13700cdcc1b148a7f7cac68d2b9a13f50653c4be5c8ee843b87450d60578d102c83bd1229d2f7642c53346d013504b651e84217c369ae7a345853370628399cfffab00a99ce51cdb4e0bfbb74d4832810c01ebeb69c325b1c8b543ee734c38214ec026b29ba5a58db32c291a3b402ed60c677cc4bc57d7f6825fcd33a4f59ae3a85221f4a9ab2d1a38cc3b97e1c9ba68c0fc43e3485680d9e839e247654f3d1075677baa73f7f33a521fc96e3be505ec2ddcfcebf698c55812b9e7a17a19c9a06433d57a9784c82b2febd84310300b6a87583
private theorem twoSpec32 : chunk 1 3 32 32 = two32 := by
  decide +kernel

private def two64 : ℕ := 0xc03a0a36aec687a0beab27e8e930a2d053362b31c95b43078cedfb666fcacc7810d5eb3a10600b2a6d422784a2ecc3d81a96705b51fbf31f8ada460252e5942308f6743a21947ea40a3c7e24549b395d8a68ab95cc8a86c04122b0ca5327d2982a69f6387983c5a526af32837a23a75ee9ade85ab867e8d3eb45bb5858e2b3191b6d292e8905539b4f1d90494ed85b2e96337db36b884dca623853d6b707bbbf0f291dba10622786b9bd18745bf782577554c10a12bde024da3faf88b27574e4dcac630a050b465a96fdd2ac7397ff2b648aca8e35b5f59127ee1d3d5b8f1ed83f79ea304b0b6bbb6ced0bedb4fcdac98b68291dad325229a7cd71bb045a200c8a569c6a03d7446bdc5c259b76
private theorem twoSpec64 : chunk 1 3 64 32 = two64 := by
  decide +kernel

private def two96 : ℕ := 0x2f768e4300bc28d8558c590237f319e1a392dd4603a777100187d8319b3806d4096c2644177018789ee87ee49c75fa61fbc629864adfec10cb4b93827750aaa3b3a758973386ae85cb0ef32f0c5bee9efbc4abf008029ef9626a4f00dd49741f4058de66ee94d6fcdf61170b607e672d4f1e42fbde743eacd33260b0a60e3d92b71eaecb7ea1390e6b9d1ee1640ae3a89264e6c164d2d7525bb0b5730ad75bb93ab1c92924ef22e2f9e4976434b0a27cfcd661ca1434f35cde3844c6c7892bdae4de0d87014d8e488599a8af9ee2a0a3c98b8510190a88df2bb6f3cb6dfb7f31940e3394beef2f245c54d5c027d4348ae2442aba44b493fdbe44dc3f55aeaf57b
private theorem twoSpec96 : chunk 1 3 96 32 = two96 := by
  decide +kernel

private def two128 : ℕ := 0xd29be1800460b30288ed521322bc4eadfcb8c59b39cc1c31f23b8059ac1e313305601eec298f8a990f6bde597bee00ba256f44b46fbe38d4b6f5eeb953f3e0087511b72c2c0da49c69515ccf829c5343ee34290240e094ec12116236be1eedd261ef38684623dcdcf69af8f134ff536d666c954ac4bd54f7b65eb15f8d6dc826efa34d6d1bf213cea00d656aa7c37e266c6677ed764d7f0c827aabd5dcdd7f297d0ae0ce1f5a95d985d9bed4603f187280a99edd1c74c89c861114a2d4228e2853fe5700cd93f6e908762b64c8cf72b9e2660a2e16ecc5c611dc8b75beb22d607473ead54749b46366aa5e968ed2736dc82b2d8
private theorem twoSpec128 : chunk 1 3 128 32 = two128 := by
  decide +kernel

private def two160 : ℕ := 0x3e4336db4ff8ee19839e9aad3d21c46dda0a7fc95a4e07b94d866d857f5296d92bdb5f5baca569e74b23605102bafa9a72d21074a36248875e917c8eb1a63cd277d9e0c3164cf12accb36629fab63be7ee6bed026b949d2eb591c5cc425deb9c7d23a3956b02492fdd2bd798bc273b188c2d146c16609648c3bfc5bd95db4fd7238cab7ca5d0247d5b3ae5248da13e98af13b46a8ee811059f10b81b5a6153a7e36bfbbf7df1bf4ae0902fe217cffe964b1cabfe508c173f8281d07d617c2d3710526ab436bd5947daf458c66061cffc3b1b52c44bb7420bb9729bf5a536ad5938bec69dfd0431
private theorem twoSpec160 : chunk 1 3 160 32 = two160 := by
  decide +kernel

private def two192 : ℕ := 0x132ae2c2a1b203df82484e17ff5e97625876bd4ce2999014ac500376fc1a49c04a10a0721e4c7a30a00eb78868a81224b9962717fa32c14fc26294d3405848e3fce03adcabfd3da08a867515008bc4fa8e935c49e0428cb079642b6befc93980777fbbca663f2614b83c3c75ce3c57a68572ede9246dfea9914a3dbeac2ad8aed62500c4a61338743ba902a76ff0e87b5338c8136bea2dc6e7b621f338dea3d0a5287854defaab27209b973ec30da6df408f4dd17f1961ea5b96c4ead0da3e650b1b372a149cf71051e1c9c58a706ba91a099e9e79862897107d4
private theorem twoSpec192 : chunk 1 3 192 32 = two192 := by
  decide +kernel

private def two224 : ℕ := 0x61175170357343f37c268ce4bfd2a9e78c928ecdf18803eb608231a678566d41a23c19251d5346f8e1ac14e97fe342969e4ba0b0299ec29c73b090caa98312a4178e5901b82aaa909e96fd32efa0c467d65291346965d620f29a743d5a39df56c0182f8214c792853b3ae9a608605f50d38504d81cf20a96873fc061b317112dc82f5216be57d34b25036e1fae0d93d61c3adc12d89fd85f2e0f6f31101efec4aaaa3a1e0911696d36dbb68f51ab032440708c49322b08ebffabd4a9d49920c661d0c28c087ec799adfae2f44e1
private theorem twoSpec224 : chunk 1 3 224 32 = two224 := by
  decide +kernel

private def two256 : ℕ := 0x1f5fe2597b84ee3c17639ce8c495d05f1645b717cdc1a6efe13157aa046f4df0b355ffc5f837d5f7ca1b991b7e167f1874c65eae3f6ed39402a450bcf6c9394c0dfacb510cd2a408c6786fe8749746c243452233a6c99bc39f71fc5ca6fc265d9a73e18fa3c6b196a2c79fae20f2bbdc1a0dc8f03b553c427e31501d909ddb20e42adc5b9d217ca242895ad755eb43ede01d73633c1ec54037755dd61736e7163a78315e0acaf89cbba7e04176887d09d0d9e5209e0b1e3c49d6f8fef65a79429e
private theorem twoSpec256 : chunk 1 3 256 32 = two256 := by
  decide +kernel

private def two288 : ℕ := 0xa4c7649331509b4732ee2acbe7f19bf813f87ca00476a4ed326642e71caf8424eb5ecf1ce7506184194c99c3f82d3f7d7fa80b8cc53388f7941716544dee6151e454e7e523bbae08e6494f76963e1a6bd8c3cc2da76c817c44131c379c54e98dc546fb2251d1250132e1e5a826cd126b573110ece4a1705331c93cf06a593cdd05a647ad8c1af2d424ee95c6c4f12af22c9205acf88426db78058be736cecb309ced5d19114dcb63009344d83a052e387d387ae4
private theorem twoSpec288 : chunk 1 3 288 32 = two288 := by
  decide +kernel

private def two320 : ℕ := 0x36c30155e7a2940b9d7fb8c28e6742f60c2b38a4726d06e1d576a7ee9cd5dfb7f0cef9d891ad88a1b6f9f5d54d1c80cc1548d680a6614a1d88606f115d5e374812fe2612143b62a51e3b48aed9d605ae1713d657b7624d1dd177c6fea21ab875bf54fff74aaff6ef868c7aac658a98d6717b81a3c2c9322a76e8ef15e6ae36f4d98bcd545ab6b3456c1dbe7de490f505e2bec084eb53d6e247cc345e253f25808d494371a62cf6a
private theorem twoSpec320 : chunk 1 3 320 32 = two320 := by
  decide +kernel

private def two352 : ℕ := 0x1261e0b5833d2ffda6c628ea7de4c6f80ade8fb1772e3aa088b95c9214735a8b76e0c08d442ff6a8d02ffbfab0a1cffb9b672caac379ba8321ef1be44d2e8092d4481495a02f5b0929e91cb07852fd7aa7c2e3c54c07c63b25483d9dba2b4daad8b0c1802bc22f6a2c67a3367b685720823e53b901e1ba3a458bd02a87ba0a83cb8671e3311bd6743f71201c1b5e5f5532874900dbf9123a62f15e
private theorem twoSpec352 : chunk 1 3 352 32 = two352 := by
  decide +kernel

private def two384 : ℕ := 0x638c753fe01be49204d9da26fae44e28cc0e97efdeee1241e9d1cdbaabcfe787cbeebb1b21b6a08fee37e7263bb7704156ca67fa4be07255f7f6b85b59ab9aa9268b6b544723b5760d39a6f0792f17f78b8caa9cffb032a4564db757abe4963791ac5f201463e6b9945284734c0d255acc5cd4adee41ecd9cb9049a72fd2b6b216357a7379ac62b990ff65c59f86
private theorem twoSpec384 : chunk 1 3 384 32 = two384 := by
  decide +kernel

private def two416 : ℕ := 0x21edbd3fef3c117242a8b0433d033c4bdccc014eec01165887c3e30e567fda3f93929dc8f9923c19c0935ba726a74e84d02187e6cc2842134048feba7f3f808895177fbfa444ae3a71332db8d004c451aa545826b1759deab089ec7567b197e501a87f876691cb32a8b6935d4a427198ea66ffaeac130a5ef68e9f403a9ea76318f
private theorem twoSpec416 : chunk 1 3 416 32 = two416 := by
  decide +kernel

private def two448 : ℕ := 0xba1e2731efb01775395633893cc933a036d7a1c785ca1a8f5a2a71b6eabe6057ea62aac16be0d5cdd9732867f13fc7679760ea85964c7616138a1978f40dfd3fe14632e1875298761bb4967c3bcaed6fb8ed9d2ed043b13da64be474d8199284bb6fc20deb312f492929a9898d38a5fde719d24e9
private theorem twoSpec448 : chunk 1 3 448 32 = two448 := by
  decide +kernel

private def two480 : ℕ := 0x4022e7992b2fffdaf247f4d8f44e858433df11942faa2948ebb7afaf556457e42666992a920f90eccd33b93a12697c14b395bf2d25f89d9df7c547cbb200957788af42b0122f1ee1bdf7ec39dff7154f518b14714f3a7adc5f26f4c3a6e905b0838ea5018b97ed62
private theorem twoSpec480 : chunk 1 3 480 32 = two480 := by
  decide +kernel

private def two512 : ℕ := 0x163329508d2280ce9110db39c27a32e8c37fcba16fb06526a5a80b3cdd638a8d1ce7394a6564f68eaea1451999c6bc29453de2a309907464f558129db17bd3d3a49c8a0f00a55fed81ab73f3541c0a9f859cfef97161e98e109fb2f
private theorem twoSpec512 : chunk 1 3 512 32 = two512 := by
  decide +kernel

private def two544 : ℕ := 0x7b6d67b7ffc460dc4ad36efbb903bb7833e5f78a4c8544018094326cd50a9e7627bb351a537129402975c91008e829077483b6183bbb3e99b12f542d319aa343d13d1ccc878be5088eca973e8a9e6
private theorem twoSpec544 : chunk 1 3 544 32 = two544 := by
  decide +kernel

private def two576 : ℕ := 0x2b09cc083fb722e9c8bdc914f5426381e5854ac289c392cfe36bec03c88442051c5c2fdef14313fdff6339ac52eae474043e4327de104806d15f9bf0efb7cd6f717d
private theorem twoSpec576 : chunk 1 3 576 32 = two576 := by
  decide +kernel

private def two608 : ℕ := 0xf0db2b8852b0c13b945c3468fe2d0ba064f5c66266c9b58840908dbae9c1556e989bfa1b0fd3c9d3eb26145df300c937ac396fa828
private theorem twoSpec608 : chunk 1 3 608 32 = two608 := by
  decide +kernel

private def two640 : ℕ := 0x547a5481ed3345e42d8838dc62e971f1e94857d6b559183703925ca4f99fedd7007bf6fc53ee7c2fb
private theorem twoSpec640 : chunk 1 3 640 32 = two640 := by
  decide +kernel

private def two672 : ℕ := 0x1db4309faca6d14f09ac23f61c0938e4ce411b613953b75b7f4a0df7
private theorem twoSpec672 : chunk 1 3 672 32 = two672 := by
  decide +kernel

private def two704 : ℕ := 0xa77d45af6177a6b25176b7b6e885e4
private theorem twoSpec704 : chunk 1 3 704 32 = two704 := by
  decide +kernel

private def two736 : ℕ := 0x3b259
private theorem twoSpec736 : chunk 1 3 736 14 = two736 := by
  decide +kernel

private def twoTotal : ℕ := 0x292134db4cd811a73592e340635e1adbe5e8b361cea4fb806c61ab22f56d3df5a67cfefd605445590c250b561347e025cfad7337c6f33241b0edae0ea26b33f89990c4f0d85ecdb1ce8322535a9c69a72b700734fcfc1cdf127ffb4051f50c177b51bbf6bda9b38e20efa6384391164e75b3c0e13225ad58108774a7598a1bcad840b2418b4a59f53137bd079b9a7301c10c83872c4e4b1b2696e73fccdfeec2d01ca4dd706ddc8e829a1c985e0f9ead4fb0c847609d8efce48dc518f8caa4d15364214e3e0ef175fade0c44a97e8a158a459f8ce7a91bd58f5af5554cce331f567bb88041df5530a0aed88d1535783d932f51d6684486e7a125811fb4d713bdd961435fcb539f5d0ee1a61a11574a45761c15d96be835529e9991f5e379fc29847066750f3bf1a
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem twoTotalSpec : chunk 1 3 0 750 = twoTotal := by
  rw [show 750 = 32+718 by decide, chunk_add, twoSpec0]
  change two0 + chunk 1 3 32 718 = twoTotal
  rw [show 718 = 32+686 by decide, chunk_add, twoSpec32]
  change two0 + two32 + chunk 1 3 64 686 = twoTotal
  rw [show 686 = 32+654 by decide, chunk_add, twoSpec64]
  change two0 + two32 + two64 + chunk 1 3 96 654 = twoTotal
  rw [show 654 = 32+622 by decide, chunk_add, twoSpec96]
  change two0 + two32 + two64 + two96 + chunk 1 3 128 622 = twoTotal
  rw [show 622 = 32+590 by decide, chunk_add, twoSpec128]
  change two0 + two32 + two64 + two96 + two128 + chunk 1 3 160 590 = twoTotal
  rw [show 590 = 32+558 by decide, chunk_add, twoSpec160]
  change two0 + two32 + two64 + two96 + two128 + two160 + chunk 1 3 192 558 = twoTotal
  rw [show 558 = 32+526 by decide, chunk_add, twoSpec192]
  change two0 + two32 + two64 + two96 + two128 + two160 + two192 + chunk 1 3 224 526 = twoTotal
  rw [show 526 = 32+494 by decide, chunk_add, twoSpec224]
  change two0 + two32 + two64 + two96 + two128 + two160 + two192 + two224 + chunk 1 3 256 494 = twoTotal
  rw [show 494 = 32+462 by decide, chunk_add, twoSpec256]
  change two0 + two32 + two64 + two96 + two128 + two160 + two192 + two224 + two256 + chunk 1 3 288 462 = twoTotal
  rw [show 462 = 32+430 by decide, chunk_add, twoSpec288]
  change two0 + two32 + two64 + two96 + two128 + two160 + two192 + two224 + two256 + two288 + chunk 1 3 320 430 = twoTotal
  rw [show 430 = 32+398 by decide, chunk_add, twoSpec320]
  change two0 + two32 + two64 + two96 + two128 + two160 + two192 + two224 + two256 + two288 + two320 + chunk 1 3 352 398 = twoTotal
  rw [show 398 = 32+366 by decide, chunk_add, twoSpec352]
  change two0 + two32 + two64 + two96 + two128 + two160 + two192 + two224 + two256 + two288 + two320 + two352 + chunk 1 3 384 366 = twoTotal
  rw [show 366 = 32+334 by decide, chunk_add, twoSpec384]
  change two0 + two32 + two64 + two96 + two128 + two160 + two192 + two224 + two256 + two288 + two320 + two352 + two384 + chunk 1 3 416 334 = twoTotal
  rw [show 334 = 32+302 by decide, chunk_add, twoSpec416]
  change two0 + two32 + two64 + two96 + two128 + two160 + two192 + two224 + two256 + two288 + two320 + two352 + two384 + two416 + chunk 1 3 448 302 = twoTotal
  rw [show 302 = 32+270 by decide, chunk_add, twoSpec448]
  change two0 + two32 + two64 + two96 + two128 + two160 + two192 + two224 + two256 + two288 + two320 + two352 + two384 + two416 + two448 + chunk 1 3 480 270 = twoTotal
  rw [show 270 = 32+238 by decide, chunk_add, twoSpec480]
  change two0 + two32 + two64 + two96 + two128 + two160 + two192 + two224 + two256 + two288 + two320 + two352 + two384 + two416 + two448 + two480 + chunk 1 3 512 238 = twoTotal
  rw [show 238 = 32+206 by decide, chunk_add, twoSpec512]
  change two0 + two32 + two64 + two96 + two128 + two160 + two192 + two224 + two256 + two288 + two320 + two352 + two384 + two416 + two448 + two480 + two512 + chunk 1 3 544 206 = twoTotal
  rw [show 206 = 32+174 by decide, chunk_add, twoSpec544]
  change two0 + two32 + two64 + two96 + two128 + two160 + two192 + two224 + two256 + two288 + two320 + two352 + two384 + two416 + two448 + two480 + two512 + two544 + chunk 1 3 576 174 = twoTotal
  rw [show 174 = 32+142 by decide, chunk_add, twoSpec576]
  change two0 + two32 + two64 + two96 + two128 + two160 + two192 + two224 + two256 + two288 + two320 + two352 + two384 + two416 + two448 + two480 + two512 + two544 + two576 + chunk 1 3 608 142 = twoTotal
  rw [show 142 = 32+110 by decide, chunk_add, twoSpec608]
  change two0 + two32 + two64 + two96 + two128 + two160 + two192 + two224 + two256 + two288 + two320 + two352 + two384 + two416 + two448 + two480 + two512 + two544 + two576 + two608 + chunk 1 3 640 110 = twoTotal
  rw [show 110 = 32+78 by decide, chunk_add, twoSpec640]
  change two0 + two32 + two64 + two96 + two128 + two160 + two192 + two224 + two256 + two288 + two320 + two352 + two384 + two416 + two448 + two480 + two512 + two544 + two576 + two608 + two640 + chunk 1 3 672 78 = twoTotal
  rw [show 78 = 32+46 by decide, chunk_add, twoSpec672]
  change two0 + two32 + two64 + two96 + two128 + two160 + two192 + two224 + two256 + two288 + two320 + two352 + two384 + two416 + two448 + two480 + two512 + two544 + two576 + two608 + two640 + two672 + chunk 1 3 704 46 = twoTotal
  rw [show 46 = 32+14 by decide, chunk_add, twoSpec704]
  change two0 + two32 + two64 + two96 + two128 + two160 + two192 + two224 + two256 + two288 + two320 + two352 + two384 + two416 + two448 + two480 + two512 + two544 + two576 + two608 + two640 + two672 + two704 + chunk 1 3 736 14 = twoTotal
  rw [twoSpec736]
  decide +kernel

private def ratio0 : ℕ := 0x117e912217f080c918a7f12865e3a5b3785afdf2002a896d62efead666692206122aa625680ba0c5ad6563e1f40dbeca2299d7975a773212fbe35882c3846925f406d0410ccc53e0733bffbf29f9d68ff65dc5caaa05d5d6a65698234142ca50152705a6e02da343571b3f01ff6da0b714bc6919a1af395fae8d29e79df5d6573db81462252d802bf70859d51a12638fae93229f30aed03dd58a58eab2f4828bec7e19e1dde42516f04eded199bbfcb4e1e80782d1ccf22dcdeabb00f5b68735b5db540d39b60a8a0e05af8647aed739485e06371b0bb49eef1c1147c2da41c2a4b8736b6a323832c0f12b44dba38f532af0324e56fb77f9250db7edf220e664611c080442758ddd0f51199eb15c4dbc119bb206413374cf994c1d0df70d333350820f54070d5d4
private theorem ratioSpec0 : chunk 2809 19193 0 32 = ratio0 := by
  decide +kernel

private def ratio32 : ℕ := 0x19cd75d298842b9f35fa58ab16c395260db3892eba116247eb26c301a927927b39d5f59c51acad9f7e32314def9b81078afd2141d4fac7c94f1c5a30e65c3e120d7275da76063aa5924c848236ca0f212730a9ca0a1354c25ae9e5358d48c9b499a94f5415606f75ced5f58a02056dda72e9ad39e2ad2486c1bf35cf62f1d7dab1b0f4a046d6f75cbf78ff9d5147d445545ed5468d7168c94f8b5ec236809a9ac53a5d885dfa62bee2f70b79bc17ce8a1fbcb3747501bbeff8dabae413e315b0e5fffb61466db2330c17b7d3138336d9db80b1a1d27433974c14919899f1befccc61eedebd7c147cdb09dd0828941440b81e062dd69f0702d4d14028e998f4e7f95f610d784e68775bddb2bffe5dfd5af
private theorem ratioSpec32 : chunk 2809 19193 32 32 = ratio32 := by
  decide +kernel

private def ratio64 : ℕ := 0x4cdbcd5347fba3ceb4b5e36d541f8946739463b2a07963a86003f97127b738ab9ee4b34de2085cf5f4b608a76e8a62d270d4c7b091c17a34b855b887237121604de3bb5a735ceadd7bf15c723500139973f550c2a3d27c3519bf55c36c5fd37f74e1090bd9b56dfc960c6319a2cad45148273a22d5bbdaf776367f34e3b095d51bc6405cf66d84661e03320bf73239a488b67352075eda0179315ac0bf65ee820ef8331402cb24df607d42d295b1348a098046f1a04feab5c1d380794f20e5bb380869bc084a42371d797148b49562ba722952274940212e79cf8dfc9599994f79ed47b38439cb9ec59194b2c2dcae6e20b2f0a34e9173a0ce9a
private theorem ratioSpec64 : chunk 2809 19193 64 32 = ratio64 := by
  decide +kernel

private def ratio96 : ℕ := 0x12fa065e8a4697e8965c7d4902cc379275f039e1f764045e97c3f50422ca8eaaf11ff042e4569704234737e26e817135c1771d573b3171b0862548e2d5dc26f9bf221e55d6bfe9621fd07643d8defca9a7fd2c1ae97e678c64a0949a62e3c9b7d46523fbbc01f98f3c320483235485d1a59bfe9bc1690d30b0caa3f8f5ee829e63e4a8e97b5cd384e27799431fda8bf06e0ec9a656ab031e8b036e928e0ab3bb8823b8430d0001114d14c0f8485d6c7f3c92e91b4512d5c5c7f8e2c251e405afa7b980ebb0a3a38d3bc2910a2e5a41bb980c03b9baf1e7f7b4f4274b17559fa2f9f12987
private theorem ratioSpec96 : chunk 2809 19193 96 32 = ratio96 := by
  decide +kernel

private def ratio128 : ℕ := 0x5439510a20cb0c926572e01db1b1e630b5a66906c2bdeab70607bd12f5a21d2fb9050bbdce80f8c0196afea451180adc961af99993ffb6acad1d68b7b0a319f985cf6cbe31534830014ed736960d8e21e36f79c49e73db3441c0f163414af688dd2b9183ea253c7e386d719636af79ab65035719c3c4769973177ea2c5febdd0364369f81985b2c30906fdfd439de3fd96e4bf61c6238fdb8551bbd9169437683334e014a21b5e51c8a9cabe781229201c45e6ff2f8ca51aeaa3547de796dae599decd78c6931783869e6f10b62
private theorem ratioSpec128 : chunk 2809 19193 128 32 = ratio128 := by
  decide +kernel

private def ratio160 : ℕ := 0x18e83f7c3e6c83a4063ab785592a0386727bec38378efd86cf45f1dab6d2fdd7838c80fa3785e5f1f370049d281ad67d49155454b12af91e6023ce3a314f76e713f07ed13477f4f78539df83070c27a4ee11cc760387b485701aebf7f87556fce8878f63bd2c565d78fca4fa7cb07093b8ba3392c11bd60ff9b9725b7d3c96769e710523094c84559d9312def704107d9384639d64ab7c575e19a8023900631809923ab390180cb130ed6c3fc163ddd7a2fcb493df75821
private theorem ratioSpec160 : chunk 2809 19193 160 32 = ratio160 := by
  decide +kernel

private def ratio192 : ℕ := 0x7aba93b1423bf96d6f10b6b3f9684ae5da3fc110cd5aee505b844d1c0e2b608f3b64daca8f4d8a465d948f6297b51b3d7e9e772dc8a6ecc4a0e5729d854d78087d12007d633fdee54ce0959d3b785db435bc59a03405880f1c65a3fc1c55913531904f697bb1282d49ab70b01c80a453d00bf4dd85ea09b5c768db1b61faa815cb89bba56941462a9a57d647355cb484dece2c51a9a3e3150096f9853edb77b5bb
private theorem ratioSpec192 : chunk 2809 19193 192 32 = ratio192 := by
  decide +kernel

private def ratio224 : ℕ := 0x26debc2b9e7a9ababa9853e66e4c489293419dd9e5cb5e4bbe291e280e3fb888edf7a56f1e8fd96959e312926ad6a245db4bfe2b5133ae8b6da65a084f682b7ff20e82681f3400125efbfd8dd21db02a84ecf255e3493045b01206ea2fb5a5433dd3653055158591897c1cfd445ecb7ce641ac0065ce240fd5b6e2b6f71b5c4955a6ad5f9b8aff5eb61053
private theorem ratioSpec224 : chunk 2809 19193 224 32 = ratio224 := by
  decide +kernel

private def ratio256 : ℕ := 0xc90e4b605a55375757c88ef44a251c770970902ba4f5df28beac48dc2037a3ecda43cb9cf1b2b0cf783e7c5a9c95f5ff1fd54a97e320c2cc30a69136d4c1487a21e271ca7a5c466675e0c0497b7a4bec07f088c0698c063e9fd44017ce4be2bb876142afd92f4fa045a415ae95b63efee7e2294d4
private theorem ratioSpec256 : chunk 2809 19193 256 32 = ratio256 := by
  decide +kernel

private def ratio288 : ℕ := 0x42067263f8cca209e959cf4ddda58ce5b8f3051fdba288a435f339ce8903526bd198b00219d6272016ed0c7d63879802d70150c1f341fad025fe544009c4c45a196ac30b9cc067e9025ff29bf3ec74971cefea8bad84a85fc6708d398b6d9
private theorem ratioSpec288 : chunk 2809 19193 288 32 = ratio288 := by
  decide +kernel

private def ratio320 : ℕ := 0x15f3c3133848c7e36bf4e5da461c0591e9522082ffbe862d09ec3fb3dc656c498326546e12ae8c53648bd73499ae13344e8398f4f19dc9145fa6d0f88595fe5611d4dc6f6b699f72e
private theorem ratioSpec320 : chunk 2809 19193 320 32 = ratio320 := by
  decide +kernel

private def ratio352 : ℕ := 0x75f4833d5e26d951e9bff215159ea71ffce3a453316089f24e3d6bce9a769da2c7c344b172b7c1b5c52bff9eb564323dddad
private theorem ratioSpec352 : chunk 2809 19193 352 32 = ratio352 := by
  decide +kernel

private def ratio384 : ℕ := 0x27f122d13eb11a8e49238ecb8a3ce1ccd2f341391b76a268e4c79fd6
private theorem ratioSpec384 : chunk 2809 19193 384 32 = ratio384 := by
  decide +kernel

private def ratio416 : ℕ := 0xd9e9470fdc2
private theorem ratioSpec416 : chunk 2809 19193 416 14 = ratio416 := by
  decide +kernel

private def ratioTotal : ℕ := 0x117e912217f080c918a7f12865e3a5b3785afdf2002a89873065bd6eea94c13c0c83513c2ba0c6d360ee929c0574d4721e9158fabef4f8ab08ae36cd049941ea616225c81273c193abd93b91154362ba7459905e34a6d1641983f56241edee3c15eff4173fa4ffa63bd16606c64182329fff2d55ab41fbc8f5815990ff38ebafe8d650cb1642323c2c488bf06c390567d21ac5a1a70ec19d597a35e75f35a4b0c5e66ea0059615afa5691883d8835fac7ed62e673446574b78e975a6f5d6db88d9aebf7582b3862b532f132d1479231bb11d2dc937320f95a0b8233dc606573d81d4cb2845b85eb85a818b5f38f755e9d82520ef7e29b4cea32cb335623a6854c29eec42a8ab3407c5bed57e50717481d6a015edc973bb78ad247f48ee54795b6dcd274a6c48b55
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem ratioTotalSpec : chunk 2809 19193 0 430 = ratioTotal := by
  rw [show 430 = 32+398 by decide, chunk_add, ratioSpec0]
  change ratio0 + chunk 2809 19193 32 398 = ratioTotal
  rw [show 398 = 32+366 by decide, chunk_add, ratioSpec32]
  change ratio0 + ratio32 + chunk 2809 19193 64 366 = ratioTotal
  rw [show 366 = 32+334 by decide, chunk_add, ratioSpec64]
  change ratio0 + ratio32 + ratio64 + chunk 2809 19193 96 334 = ratioTotal
  rw [show 334 = 32+302 by decide, chunk_add, ratioSpec96]
  change ratio0 + ratio32 + ratio64 + ratio96 + chunk 2809 19193 128 302 = ratioTotal
  rw [show 302 = 32+270 by decide, chunk_add, ratioSpec128]
  change ratio0 + ratio32 + ratio64 + ratio96 + ratio128 + chunk 2809 19193 160 270 = ratioTotal
  rw [show 270 = 32+238 by decide, chunk_add, ratioSpec160]
  change ratio0 + ratio32 + ratio64 + ratio96 + ratio128 + ratio160 + chunk 2809 19193 192 238 = ratioTotal
  rw [show 238 = 32+206 by decide, chunk_add, ratioSpec192]
  change ratio0 + ratio32 + ratio64 + ratio96 + ratio128 + ratio160 + ratio192 + chunk 2809 19193 224 206 = ratioTotal
  rw [show 206 = 32+174 by decide, chunk_add, ratioSpec224]
  change ratio0 + ratio32 + ratio64 + ratio96 + ratio128 + ratio160 + ratio192 + ratio224 + chunk 2809 19193 256 174 = ratioTotal
  rw [show 174 = 32+142 by decide, chunk_add, ratioSpec256]
  change ratio0 + ratio32 + ratio64 + ratio96 + ratio128 + ratio160 + ratio192 + ratio224 + ratio256 + chunk 2809 19193 288 142 = ratioTotal
  rw [show 142 = 32+110 by decide, chunk_add, ratioSpec288]
  change ratio0 + ratio32 + ratio64 + ratio96 + ratio128 + ratio160 + ratio192 + ratio224 + ratio256 + ratio288 + chunk 2809 19193 320 110 = ratioTotal
  rw [show 110 = 32+78 by decide, chunk_add, ratioSpec320]
  change ratio0 + ratio32 + ratio64 + ratio96 + ratio128 + ratio160 + ratio192 + ratio224 + ratio256 + ratio288 + ratio320 + chunk 2809 19193 352 78 = ratioTotal
  rw [show 78 = 32+46 by decide, chunk_add, ratioSpec352]
  change ratio0 + ratio32 + ratio64 + ratio96 + ratio128 + ratio160 + ratio192 + ratio224 + ratio256 + ratio288 + ratio320 + ratio352 + chunk 2809 19193 384 46 = ratioTotal
  rw [show 46 = 32+14 by decide, chunk_add, ratioSpec384]
  change ratio0 + ratio32 + ratio64 + ratio96 + ratio128 + ratio160 + ratio192 + ratio224 + ratio256 + ratio288 + ratio320 + ratio352 + ratio384 + chunk 2809 19193 416 14 = ratioTotal
  rw [ratioSpec416]
  decide +kernel

def logLo : ℕ := 0x217e0323d8395d9c2153e89d7c96555c789a7e9e15c8bde4c9964ebf08411ed5aba593f8a3ae68d32750f5cd5e5811d7102f1a98eed6290aaffc392de672f67c42ec616422fd4a3ae839fd2e2482811c323d6efdec67196f322f65e2addc8b7b8b00c990f5572c7860037c61b5d988aefd8dc09635b5543111ab379e2adf973882eeb17ed60e7a4e1e1b6352a382868b6b5817b8cf6751bb7e140648d7768f69f509e3da4538b3330dc147221c9f5f07c3c7ceb3525f74beeb259d42267582f2800c9a693edbe54ea1e146007e3fb54bf381e2e51603017f46fda222a907a2547adb1542da9b92d1269095d077c3e6d2309e65f0b8e6d1db6921b7ec547f07d48bdd99524f2c5ce3e643f7fc6762a4d71d1c4d67e9def3c8a11c1eebac71daf59286d662ef8

private theorem small_tail (a b n : ℕ) (hab : a < b) (hn : 0 < n)
    (h : 2*fine*a^(2*n+1) ≤ b^(2*n-1)*(b^2-a^2)) :
    (fine : ℝ) * (2*((a : ℝ)/b)^(2*n+1)/(1-((a : ℝ)/b)^2)) ≤ 1 := by
  have hb : 0 < b := by omega
  have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
  have hs : a^2 ≤ b^2 := Nat.pow_le_pow_left hab.le _
  have haR : (a : ℝ) < b := by exact_mod_cast hab
  have hR : (2 : ℝ) * fine * (a : ℝ)^(2*n+1) ≤
      (b : ℝ)^(2*n-1)*((b : ℝ)^2-(a : ℝ)^2) := by
    exact_mod_cast h
  rw [show 2*n+1 = (2*n-1)+2 by omega, pow_add, div_pow]
  have hp : 0 < 1-((a : ℝ)/b)^2 := by
    have h₁ : (a : ℝ)/b < 1 := (div_lt_one hbR).mpr haR
    have h₀ : 0 ≤ (a : ℝ)/b := by positivity
    nlinarith only [h₁, h₀, mul_pos (show 0 < 1-(a : ℝ)/b by linarith)
      (show 0 < 1+(a : ℝ)/b by linarith)]
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hp).2
  have hbp : (b : ℝ)^(2*n-1) ≠ 0 := by positivity
  field_simp [hbR.ne', hbp]
  rw [show (a : ℝ)^(2*n+1) = (a : ℝ)^(2*n-1)*(a : ℝ)^2 by
    rw [← pow_add]; congr 1; omega] at hR
  nlinarith only [hR]

private theorem residue_two : 2*fine*1^(2*750+1) ≤ 3^(2*750-1)*(3^2-1^2) := by
  decide +kernel

private theorem residue_ratio : 2*fine*2809^(2*430+1) ≤ 19193^(2*430-1)*(19193^2-2809^2) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem log_anchor :
    (logLo : ℝ) ≤ (scale : ℝ)*Real.log (11001/2) ∧
      (scale : ℝ)*Real.log (11001/2) ≤ ((logLo+1 : ℕ) : ℝ) := by
  obtain ⟨h₂l, h₂u⟩ := log_bounds 1 3 750 (by decide)
    (small_tail 1 3 750 (by decide) (by decide) residue_two)
  obtain ⟨hfl, hfu⟩ := log_bounds 2809 19193 430 (by decide)
    (small_tail 2809 19193 430 (by decide) (by decide) residue_ratio)
  rw [twoTotalSpec] at h₂l h₂u
  rw [ratioTotalSpec] at hfl hfu
  norm_num only [Nat.cast_ofNat] at h₂l h₂u hfl hfu
  have el : Real.log (11001/2) = 12*Real.log 2 + Real.log (11001/8192) := by
    rw [show (11001/2 : ℝ) = (2:ℝ)^12*(11001/8192) by norm_num, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    norm_num
  have hl : 1000000*logLo ≤ 12*twoTotal+ratioTotal := by decide +kernel
  have hu : 12*(twoTotal+751)+(ratioTotal+431) ≤ 1000000*(logLo+1) := by decide +kernel
  have hrl : (1000000 : ℝ)*logLo ≤ 12*twoTotal+ratioTotal := by exact_mod_cast hl
  have hru : (12 : ℝ)*((twoTotal:ℝ)+751)+((ratioTotal:ℝ)+431) ≤
      (1000000 : ℝ)*((logLo:ℝ)+1) := by exact_mod_cast hu

  rw [fine_cast] at h₂l h₂u hfl hfu
  rw [el]
  push_cast
  constructor <;> linarith only [h₂l, h₂u, hfl, hfu, hrl, hru]

end PhaseLogCertificate

theorem omaChildProof0 : OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := PhaseLogCertificate.log_anchor

end

section

-- Credit: @bigdegenenergy

namespace OMA.P_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2

open PhaseTail


private def advance : ℕ → ℕ → List ℤ → List ℤ
  | 0, _, cs => cs
  | n+1, j, cs => advance n (j+1) (mulLinear j cs)

private theorem advance_coeffs (n j : ℕ) :
    advance n j (coeffs j) = coeffs (j+n) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
      change advance n (j+1) (coeffs (j+1)) = coeffs (j+(n+1))
      rw [ih, show j+1+n = j+(n+1) by omega]

-- Check the coefficient state at each block boundary and check each block sum.
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state1 : List ℤ := eval% (coeffs 1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state1_ok : coeffs 1 = state1 := by
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block1 : mchunk 1 4 = 0x6dade3fd36c5abfee45c7b021445246f2cab256d92519c07c178780dac92ded687227c16ce829b5d69ec0908bae923ed7fce58d2ab45cd5b0946fb3be626e76a697c9bee99fc4f073ff0ef4c577f3e11be7e8f65edc9643ac2351a0f9acef4678e7c203ed510a4f3bd8225d62d858c478a62e609b7d2e430708f6a98d614e4d50be57c108483c12715540883976f5faa2909ff37f3f2b5abe10ef6b07e0ecd2da830e7e59596dabad621e308b689821483b1f066a0ee4f95115a419abeeb0e00009d4e2664f50b516487174fafa5081e818701ba2033aac4ee95a92de175b8a7e79c9956be0e8eb552e56505e26d41d518ddfff7a431cb0cf43d06f698a7980b9665be6c0364e6a41d29c23148e246f998549a017e64fa6ab94ec92cae028809bcd3a74f := by
  change loop 4 1 (coeffs 1) = _
  calc
    loop 4 1 (coeffs 1) = loop 4 1 state1 :=
      congrArg (loop 4 1) state1_ok
    _ = 0x6dade3fd36c5abfee45c7b021445246f2cab256d92519c07c178780dac92ded687227c16ce829b5d69ec0908bae923ed7fce58d2ab45cd5b0946fb3be626e76a697c9bee99fc4f073ff0ef4c577f3e11be7e8f65edc9643ac2351a0f9acef4678e7c203ed510a4f3bd8225d62d858c478a62e609b7d2e430708f6a98d614e4d50be57c108483c12715540883976f5faa2909ff37f3f2b5abe10ef6b07e0ecd2da830e7e59596dabad621e308b689821483b1f066a0ee4f95115a419abeeb0e00009d4e2664f50b516487174fafa5081e818701ba2033aac4ee95a92de175b8a7e79c9956be0e8eb552e56505e26d41d518ddfff7a431cb0cf43d06f698a7980b9665be6c0364e6a41d29c23148e246f998549a017e64fa6ab94ec92cae028809bcd3a74f := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state5 : List ℤ := eval% (coeffs 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state5_ok : coeffs 5 = state5 := by
  calc
    coeffs 5 = advance 4 1 (coeffs 1) :=
      (advance_coeffs 4 1).symm
    _ = state5 := by
      calc
        advance 4 1 (coeffs 1) = advance 4 1 state1 :=
          congrArg (advance 4 1) state1_ok
        _ = state5 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block5 : mchunk 5 4 = 0x3370ba7cf0387ff30ecba75feca219487f601ef0171dac899d0ca88ab2b6577042b69864ebef17db588c28e42747e984b3e99622f27daa292a5d04ddc58a5577d2c8284c8f20947b17c11e2824eafa057dade1330d222163d5b6c2a6cd28f03edf40076bdc96ae287be7f83a36e48244f91e5768c48f3a8b605d430c9d4aba55930888fb4cdd58ebf2d08c43724362d0d66b127da830301434016cbacd4d2d817921d84aba05b3b9baee50c25b1db330dd739804dd102e51c0ffd213a0e80c34141ad8d1b1cc34d7831b97d0d858240d5b8e97f72130f1ea662be895a8d10739751cdd5ed298370b71141ee6cf90e42b22e60b2e3b04611467115415841d0bf5649ee10f7bd978f65f2143b2df67fc1975b7d39aebc70668c4123173f43e0e5b := by
  change loop 4 5 (coeffs 5) = _
  calc
    loop 4 5 (coeffs 5) = loop 4 5 state5 :=
      congrArg (loop 4 5) state5_ok
    _ = 0x3370ba7cf0387ff30ecba75feca219487f601ef0171dac899d0ca88ab2b6577042b69864ebef17db588c28e42747e984b3e99622f27daa292a5d04ddc58a5577d2c8284c8f20947b17c11e2824eafa057dade1330d222163d5b6c2a6cd28f03edf40076bdc96ae287be7f83a36e48244f91e5768c48f3a8b605d430c9d4aba55930888fb4cdd58ebf2d08c43724362d0d66b127da830301434016cbacd4d2d817921d84aba05b3b9baee50c25b1db330dd739804dd102e51c0ffd213a0e80c34141ad8d1b1cc34d7831b97d0d858240d5b8e97f72130f1ea662be895a8d10739751cdd5ed298370b71141ee6cf90e42b22e60b2e3b04611467115415841d0bf5649ee10f7bd978f65f2143b2df67fc1975b7d39aebc70668c4123173f43e0e5b := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state9 : List ℤ := eval% (coeffs 9)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state9_ok : coeffs 9 = state9 := by
  calc
    coeffs 9 = advance 4 5 (coeffs 5) :=
      (advance_coeffs 4 5).symm
    _ = state9 := by
      calc
        advance 4 5 (coeffs 5) = advance 4 5 state5 :=
          congrArg (advance 4 5) state5_ok
        _ = state9 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block9 : mchunk 9 4 = 0x3cbee5364fafa830a1e4bd5fda90228ae73ec797cd1745c4da07ec72b97900220692fe5badb4932355aef9672f99c3ff7af8a98bdab51ed17e6c8b2110511e3b05f901a0067f582bc634759533c13ab68ca9447630cc1008ac250437ad84de20d8910bee03bee347cb9b86468a0155e1bc70d5ee664f368a930aa0e1b3eda2eb40e025c8b7606559c16306a3b6b127a43b89a3fbaef9f7cedc1506084ff57cc2a99a39f8a3c1ea4ab749e1bb859c9cc2270fd046844525e08c4e7c0aed6377a660869e7960bb4c4d736279b8fde31e6f6aa8d8deb3707bbe77398ca47f0dd6ceff9f0d7db9afc6ee3fcb41b288ed40ef27c007534f5333e6a6431597389bd31c95e956e561308c19715e10053d44698b013c086e65ca563b6b6ec9 := by
  change loop 4 9 (coeffs 9) = _
  calc
    loop 4 9 (coeffs 9) = loop 4 9 state9 :=
      congrArg (loop 4 9) state9_ok
    _ = 0x3cbee5364fafa830a1e4bd5fda90228ae73ec797cd1745c4da07ec72b97900220692fe5badb4932355aef9672f99c3ff7af8a98bdab51ed17e6c8b2110511e3b05f901a0067f582bc634759533c13ab68ca9447630cc1008ac250437ad84de20d8910bee03bee347cb9b86468a0155e1bc70d5ee664f368a930aa0e1b3eda2eb40e025c8b7606559c16306a3b6b127a43b89a3fbaef9f7cedc1506084ff57cc2a99a39f8a3c1ea4ab749e1bb859c9cc2270fd046844525e08c4e7c0aed6377a660869e7960bb4c4d736279b8fde31e6f6aa8d8deb3707bbe77398ca47f0dd6ceff9f0d7db9afc6ee3fcb41b288ed40ef27c007534f5333e6a6431597389bd31c95e956e561308c19715e10053d44698b013c086e65ca563b6b6ec9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state13 : List ℤ := eval% (coeffs 13)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state13_ok : coeffs 13 = state13 := by
  calc
    coeffs 13 = advance 4 9 (coeffs 9) :=
      (advance_coeffs 4 9).symm
    _ = state13 := by
      calc
        advance 4 9 (coeffs 9) = advance 4 9 state9 :=
          congrArg (advance 4 9) state9_ok
        _ = state13 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block13 : mchunk 13 4 = 0x23a79bd806a61db6eafa2d07578ad19968fcefd5bc5a84afcc745597371a43e552519324d5f10b74d7dfa1d5a54e18b6b5d0ebc6208b2f6f0a14cf34fec0bc13c4f7313f7ae5d6ead59a0c9d566ca15b11c0a0cfbc32cb05ba635cfd7cd83c48e92b7e1516f21fee33623fc4346ebf04aea3ba2e88f390faaeb55b16019023e114dd081e728fb7e740f340005539b3e0f7f3bf21279db9a4c5273273ea6514f1be6301e80672b5688280530448650e0f2f6e6c8de9ad08529b7d16b24bee6e72385e60ddf12879e094a329f55495fc250f798870d03a68ba8e67d5bfdc913f46417adcb5167682eb85a1d56e56d3a6fd00f079a6bda9540941f8c4be3364fafbafd2f4e3301bfa1be3dcb5014582e470c87564a9be27c := by
  change loop 4 13 (coeffs 13) = _
  calc
    loop 4 13 (coeffs 13) = loop 4 13 state13 :=
      congrArg (loop 4 13) state13_ok
    _ = 0x23a79bd806a61db6eafa2d07578ad19968fcefd5bc5a84afcc745597371a43e552519324d5f10b74d7dfa1d5a54e18b6b5d0ebc6208b2f6f0a14cf34fec0bc13c4f7313f7ae5d6ead59a0c9d566ca15b11c0a0cfbc32cb05ba635cfd7cd83c48e92b7e1516f21fee33623fc4346ebf04aea3ba2e88f390faaeb55b16019023e114dd081e728fb7e740f340005539b3e0f7f3bf21279db9a4c5273273ea6514f1be6301e80672b5688280530448650e0f2f6e6c8de9ad08529b7d16b24bee6e72385e60ddf12879e094a329f55495fc250f798870d03a68ba8e67d5bfdc913f46417adcb5167682eb85a1d56e56d3a6fd00f079a6bda9540941f8c4be3364fafbafd2f4e3301bfa1be3dcb5014582e470c87564a9be27c := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state17 : List ℤ := eval% (coeffs 17)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state17_ok : coeffs 17 = state17 := by
  calc
    coeffs 17 = advance 4 13 (coeffs 13) :=
      (advance_coeffs 4 13).symm
    _ = state17 := by
      calc
        advance 4 13 (coeffs 13) = advance 4 13 state13 :=
          congrArg (advance 4 13) state13_ok
        _ = state17 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block17 : mchunk 17 4 = 0x53475cc562a538a3ee8812134b5515924afd71ef7e383ca8c8fee98a9da150793b098e1538de0e28011dd729bd1ec4d6e36303d8bb7884a86720adb55bd3b1b53c6ed0b60796c801717f8380642355d9ee6c472c4c698c7188332434d059115b75ac7533c648dd343b60ac84e111f3f2ce4537e4d340b5677dba6c7a3480587d7e3c2adccbe18561cb7fda37e52aa4057f4c80ac99eda03d99cc77fc8e6f78bdf97f7de553a54595df12070ee387cc67b9f069e643725431a3b98daafcf09d7806afea0861bbc3bf9e4c92bca52f8742f4e37e3c937ff6e333438a89ccb57bc327fd79067cff99af3e31b514d04990db37540f020ce01b21e122a661dc12e6ccb07b71508018f9938986c92cb0c87e35458c := by
  change loop 4 17 (coeffs 17) = _
  calc
    loop 4 17 (coeffs 17) = loop 4 17 state17 :=
      congrArg (loop 4 17) state17_ok
    _ = 0x53475cc562a538a3ee8812134b5515924afd71ef7e383ca8c8fee98a9da150793b098e1538de0e28011dd729bd1ec4d6e36303d8bb7884a86720adb55bd3b1b53c6ed0b60796c801717f8380642355d9ee6c472c4c698c7188332434d059115b75ac7533c648dd343b60ac84e111f3f2ce4537e4d340b5677dba6c7a3480587d7e3c2adccbe18561cb7fda37e52aa4057f4c80ac99eda03d99cc77fc8e6f78bdf97f7de553a54595df12070ee387cc67b9f069e643725431a3b98daafcf09d7806afea0861bbc3bf9e4c92bca52f8742f4e37e3c937ff6e333438a89ccb57bc327fd79067cff99af3e31b514d04990db37540f020ce01b21e122a661dc12e6ccb07b71508018f9938986c92cb0c87e35458c := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state21 : List ℤ := eval% (coeffs 21)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state21_ok : coeffs 21 = state21 := by
  calc
    coeffs 21 = advance 4 17 (coeffs 17) :=
      (advance_coeffs 4 17).symm
    _ = state21 := by
      calc
        advance 4 17 (coeffs 17) = advance 4 17 state17 :=
          congrArg (advance 4 17) state17_ok
        _ = state21 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block21 : mchunk 21 4 = 0x2220fab3103ec66d63ed06c18af7785382518ab10735cd855682084d14d254e6c42e719ffe914fd898e55d1900ab6602a6f813679ad11cfdb03ad4b2ec4ce3d8482144cb0afd138723bada03e197133e40f0fa01e7a2808c3c38d64ebfb8eb4514143666109038d0f90ae05a22beddcf12d83a8764f752c9ebf46141fbefb4b817081f859f3863ef5b48f1868747b5b1d28718af2dd25188bf3abd0c1706b797a05d10ca6991cf8a717928187ee8b2d80ff5fb78ea142b0b34b59a45c8717e732e6767974070743aa544e21b6c69121fae46748685c4c77163fe39e4d2d0808d42085eb1323b88621a8d2e8847a5e3fcd6581a9f9242fda378f4d58216e357eeb7194064cc27d1c6c08b0ccfc1cc := by
  change loop 4 21 (coeffs 21) = _
  calc
    loop 4 21 (coeffs 21) = loop 4 21 state21 :=
      congrArg (loop 4 21) state21_ok
    _ = 0x2220fab3103ec66d63ed06c18af7785382518ab10735cd855682084d14d254e6c42e719ffe914fd898e55d1900ab6602a6f813679ad11cfdb03ad4b2ec4ce3d8482144cb0afd138723bada03e197133e40f0fa01e7a2808c3c38d64ebfb8eb4514143666109038d0f90ae05a22beddcf12d83a8764f752c9ebf46141fbefb4b817081f859f3863ef5b48f1868747b5b1d28718af2dd25188bf3abd0c1706b797a05d10ca6991cf8a717928187ee8b2d80ff5fb78ea142b0b34b59a45c8717e732e6767974070743aa544e21b6c69121fae46748685c4c77163fe39e4d2d0808d42085eb1323b88621a8d2e8847a5e3fcd6581a9f9242fda378f4d58216e357eeb7194064cc27d1c6c08b0ccfc1cc := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state25 : List ℤ := eval% (coeffs 25)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state25_ok : coeffs 25 = state25 := by
  calc
    coeffs 25 = advance 4 21 (coeffs 21) :=
      (advance_coeffs 4 21).symm
    _ = state25 := by
      calc
        advance 4 21 (coeffs 21) = advance 4 21 state21 :=
          congrArg (advance 4 21) state21_ok
        _ = state25 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block25 : mchunk 25 4 = 0x1fdbaee1a67e9e65fac346ca157cfbe5d8d8eda174f28af26a86b87d8314916e14fb68e06431e0bfcfeaa5d7b191c4404de7caf0978806fa232346251995004b28030bfa246e50490d2370915ce86ddb577205c0fb33e8f186456d32f56b3ddc7cc9a415f5883e6d0e7a9fc86fb484b861f69281d42a8cb7a10347723586319c102002e379489e66eb87772a5914a6d66220d0f702d27cd8d3523f1e39d424d2881e70c4a483807f630988f5c16964480b451295df2775ca74001a179ead34fb207d3fd8df06e93cfea84d9e437ba167a7a25bc152f5035db167c7414acb8e183fc72b52093087c8dde2dbc22a658636b348857b9edc989ef8e4a7888b95db9c55d154e4a6afe61cc0f6 := by
  change loop 4 25 (coeffs 25) = _
  calc
    loop 4 25 (coeffs 25) = loop 4 25 state25 :=
      congrArg (loop 4 25) state25_ok
    _ = 0x1fdbaee1a67e9e65fac346ca157cfbe5d8d8eda174f28af26a86b87d8314916e14fb68e06431e0bfcfeaa5d7b191c4404de7caf0978806fa232346251995004b28030bfa246e50490d2370915ce86ddb577205c0fb33e8f186456d32f56b3ddc7cc9a415f5883e6d0e7a9fc86fb484b861f69281d42a8cb7a10347723586319c102002e379489e66eb87772a5914a6d66220d0f702d27cd8d3523f1e39d424d2881e70c4a483807f630988f5c16964480b451295df2775ca74001a179ead34fb207d3fd8df06e93cfea84d9e437ba167a7a25bc152f5035db167c7414acb8e183fc72b52093087c8dde2dbc22a658636b348857b9edc989ef8e4a7888b95db9c55d154e4a6afe61cc0f6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state29 : List ℤ := eval% (coeffs 29)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state29_ok : coeffs 29 = state29 := by
  calc
    coeffs 29 = advance 4 25 (coeffs 25) :=
      (advance_coeffs 4 25).symm
    _ = state29 := by
      calc
        advance 4 25 (coeffs 25) = advance 4 25 state25 :=
          congrArg (advance 4 25) state25_ok
        _ = state29 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block29 : mchunk 29 4 = 0x3af2316910088fe9865cdf051f0fd676afd97713c05918d97a792f306a757571fce51ae683e6573f0f0831a858da68fd5a49414ea83760df4638f97533fff2f7134afc4ecad97e77100f5a4f0e57eb0b17634b7e62e32ea3ecf3281494abf1f32eb818dbf4e62a78dc2f70efe10986666397572c235b91d7d21cdb82b53cf02f30487a9c75cbbd263044bbede453de4282a60aa2b34315f3c54d58f0536c85c518b0d2294511e729b2f19e1cac9215a79f56b2e2508c1b209061b7da1c5a5278290ea8a65f47cb50c7458948fd3719d5663998a05b12cc8d9580c91127a29aa6ded65b04b2eb6e2f94bf0725b204b4bcc08f242e93fd4ec1c68b0d551b7ecffce91c621e5c65 := by
  change loop 4 29 (coeffs 29) = _
  calc
    loop 4 29 (coeffs 29) = loop 4 29 state29 :=
      congrArg (loop 4 29) state29_ok
    _ = 0x3af2316910088fe9865cdf051f0fd676afd97713c05918d97a792f306a757571fce51ae683e6573f0f0831a858da68fd5a49414ea83760df4638f97533fff2f7134afc4ecad97e77100f5a4f0e57eb0b17634b7e62e32ea3ecf3281494abf1f32eb818dbf4e62a78dc2f70efe10986666397572c235b91d7d21cdb82b53cf02f30487a9c75cbbd263044bbede453de4282a60aa2b34315f3c54d58f0536c85c518b0d2294511e729b2f19e1cac9215a79f56b2e2508c1b209061b7da1c5a5278290ea8a65f47cb50c7458948fd3719d5663998a05b12cc8d9580c91127a29aa6ded65b04b2eb6e2f94bf0725b204b4bcc08f242e93fd4ec1c68b0d551b7ecffce91c621e5c65 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state33 : List ℤ := eval% (coeffs 33)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state33_ok : coeffs 33 = state33 := by
  calc
    coeffs 33 = advance 4 29 (coeffs 29) :=
      (advance_coeffs 4 29).symm
    _ = state33 := by
      calc
        advance 4 29 (coeffs 29) = advance 4 29 state29 :=
          congrArg (advance 4 29) state29_ok
        _ = state33 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block33 : mchunk 33 4 = 0xc3ca30d2445822717de127599f9773ebdf4b12cfa437bf0b144ea341e2d80af962152854844489dd64da501823c9885d0ab48dbfa9f44332eed416b2f1288af168d5b1988296a343ba574a4a7866a08457e0725f32f47cba9a0b124cfecedcbc9d24d5004fce0c7c35fa382b8e0a6f1f5ec515eca018bcd032cf7cbe01a1a97c06ae871164f9344268b15984b8ad6892484457e38e41fa1ea0920b6237c19d9c6a699b648cb889ed7bef7a8eebfc732ca4057f3b6db2243d028e5249611f121714b43f8d7e8bfc5df469b83748b3de2fb03cb6fb4a72bb10251cfce7a7609e0ee198344808e44dd81dcd0733ccf0f14066ad703b7c1fda9b5ccbecebd49d7b485141 := by
  change loop 4 33 (coeffs 33) = _
  calc
    loop 4 33 (coeffs 33) = loop 4 33 state33 :=
      congrArg (loop 4 33) state33_ok
    _ = 0xc3ca30d2445822717de127599f9773ebdf4b12cfa437bf0b144ea341e2d80af962152854844489dd64da501823c9885d0ab48dbfa9f44332eed416b2f1288af168d5b1988296a343ba574a4a7866a08457e0725f32f47cba9a0b124cfecedcbc9d24d5004fce0c7c35fa382b8e0a6f1f5ec515eca018bcd032cf7cbe01a1a97c06ae871164f9344268b15984b8ad6892484457e38e41fa1ea0920b6237c19d9c6a699b648cb889ed7bef7a8eebfc732ca4057f3b6db2243d028e5249611f121714b43f8d7e8bfc5df469b83748b3de2fb03cb6fb4a72bb10251cfce7a7609e0ee198344808e44dd81dcd0733ccf0f14066ad703b7c1fda9b5ccbecebd49d7b485141 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state37 : List ℤ := eval% (coeffs 37)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state37_ok : coeffs 37 = state37 := by
  calc
    coeffs 37 = advance 4 33 (coeffs 33) :=
      (advance_coeffs 4 33).symm
    _ = state37 := by
      calc
        advance 4 33 (coeffs 33) = advance 4 33 state33 :=
          congrArg (advance 4 33) state33_ok
        _ = state37 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block37 : mchunk 37 4 = 0x43bf0ca2e37b10d7ebe59a219473388da9c80c705b0a9e9c73c8cd7a2dbe732a191f87404b574345c4ec345cd24fd5caa68dd65d99f122b320d4682705a1d085dae6486d7591b884a91c8437487c1c7f93c99ccb687e548f8654810947c6ec727f0b8c9b7b2d0e2206cc56737aa5d3d99d430c66fc0d2e46030f6a007ed7a6c5ef8687c06aee79d6bd1f49e0ca1b3adb7ceda49a88a1732fc90a741c276b492536650e5953efe8addaac830fdb6a333c5d21df2cc3832c85a8f2b03a4022ac440cd108d2afe6e45b72643de9ca33b4eabca174976600d5138b3d949e5866358a380814a751cccaf0023b5aeaf8ec3992c600d90145406ba28a99ef3ce7eac := by
  change loop 4 37 (coeffs 37) = _
  calc
    loop 4 37 (coeffs 37) = loop 4 37 state37 :=
      congrArg (loop 4 37) state37_ok
    _ = 0x43bf0ca2e37b10d7ebe59a219473388da9c80c705b0a9e9c73c8cd7a2dbe732a191f87404b574345c4ec345cd24fd5caa68dd65d99f122b320d4682705a1d085dae6486d7591b884a91c8437487c1c7f93c99ccb687e548f8654810947c6ec727f0b8c9b7b2d0e2206cc56737aa5d3d99d430c66fc0d2e46030f6a007ed7a6c5ef8687c06aee79d6bd1f49e0ca1b3adb7ceda49a88a1732fc90a741c276b492536650e5953efe8addaac830fdb6a333c5d21df2cc3832c85a8f2b03a4022ac440cd108d2afe6e45b72643de9ca33b4eabca174976600d5138b3d949e5866358a380814a751cccaf0023b5aeaf8ec3992c600d90145406ba28a99ef3ce7eac := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state41 : List ℤ := eval% (coeffs 41)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state41_ok : coeffs 41 = state41 := by
  calc
    coeffs 41 = advance 4 37 (coeffs 37) :=
      (advance_coeffs 4 37).symm
    _ = state41 := by
      calc
        advance 4 37 (coeffs 37) = advance 4 37 state37 :=
          congrArg (advance 4 37) state37_ok
        _ = state41 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block41 : mchunk 41 4 = 0x24e233d3f2a0bd50052dd8d398802ef6cd5040aff8a4dbff413cfe34d02f5edbabc6c6abf82b7de9e169ee2dbc2bf4686ebdf15aeb956696815f99b4f5f8b16dbec1debef519e32dcf41afb4cad01d487a46b28338864156eb6882576600b97b77b2806b1aa831165f5e742b5b04ffaa056b482e1521b225cbd0df6f28b6110d75c9f2b1aa274659bd352ff4e92dea6f0b3d7023bafbcc86e45a090d8ac01afa164252a4a744372c11b4a00d3b16668bd60d4aa01697801983d7c618983868bdecf211031552a7b76ef43fa06c7914d48830367c1ee8646ff8e45bcbf067844558acfabc9f6f07cd4f322f48eb984bc22b90eba233c93941752495 := by
  change loop 4 41 (coeffs 41) = _
  calc
    loop 4 41 (coeffs 41) = loop 4 41 state41 :=
      congrArg (loop 4 41) state41_ok
    _ = 0x24e233d3f2a0bd50052dd8d398802ef6cd5040aff8a4dbff413cfe34d02f5edbabc6c6abf82b7de9e169ee2dbc2bf4686ebdf15aeb956696815f99b4f5f8b16dbec1debef519e32dcf41afb4cad01d487a46b28338864156eb6882576600b97b77b2806b1aa831165f5e742b5b04ffaa056b482e1521b225cbd0df6f28b6110d75c9f2b1aa274659bd352ff4e92dea6f0b3d7023bafbcc86e45a090d8ac01afa164252a4a744372c11b4a00d3b16668bd60d4aa01697801983d7c618983868bdecf211031552a7b76ef43fa06c7914d48830367c1ee8646ff8e45bcbf067844558acfabc9f6f07cd4f322f48eb984bc22b90eba233c93941752495 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state45 : List ℤ := eval% (coeffs 45)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state45_ok : coeffs 45 = state45 := by
  calc
    coeffs 45 = advance 4 41 (coeffs 41) :=
      (advance_coeffs 4 41).symm
    _ = state45 := by
      calc
        advance 4 41 (coeffs 41) = advance 4 41 state41 :=
          congrArg (advance 4 41) state41_ok
        _ = state45 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block45 : mchunk 45 4 = 0x1e2c80a8354eb60709efe44fb8f7534d67eda93c1bf97f80feef0048fd708c92fb3122b0df762744291e522c1e52f0679d2933b3f253e440aa8a2088ea2d63b76f5c8eec4be0a88b0d3e548b7804c78e34f69fa01e7ff310825f3cde25eae726eae1b175e3210b91f350d4b2387cdca7543be2b0b5f7ef8b20bd2cfe9965295e3332d836a09a0a1303273b501040c3009dd66e5eaaf22a7b98246aeec8152b5512971189792fe36d3622c2e04d2b57424637454815d1be5b7a1e668e9efbc1afdb5b77c188727515aa8faf5e8966cd4129ffe6999747fafa0cd31ca685c46e35fe1b178d7573b91340fb1d4a709c09645892a800beb3ece := by
  change loop 4 45 (coeffs 45) = _
  calc
    loop 4 45 (coeffs 45) = loop 4 45 state45 :=
      congrArg (loop 4 45) state45_ok
    _ = 0x1e2c80a8354eb60709efe44fb8f7534d67eda93c1bf97f80feef0048fd708c92fb3122b0df762744291e522c1e52f0679d2933b3f253e440aa8a2088ea2d63b76f5c8eec4be0a88b0d3e548b7804c78e34f69fa01e7ff310825f3cde25eae726eae1b175e3210b91f350d4b2387cdca7543be2b0b5f7ef8b20bd2cfe9965295e3332d836a09a0a1303273b501040c3009dd66e5eaaf22a7b98246aeec8152b5512971189792fe36d3622c2e04d2b57424637454815d1be5b7a1e668e9efbc1afdb5b77c188727515aa8faf5e8966cd4129ffe6999747fafa0cd31ca685c46e35fe1b178d7573b91340fb1d4a709c09645892a800beb3ece := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state49 : List ℤ := eval% (coeffs 49)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state49_ok : coeffs 49 = state49 := by
  calc
    coeffs 49 = advance 4 45 (coeffs 45) :=
      (advance_coeffs 4 45).symm
    _ = state49 := by
      calc
        advance 4 45 (coeffs 45) = advance 4 45 state45 :=
          congrArg (advance 4 45) state45_ok
        _ = state49 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block49 : mchunk 49 4 = 0x23b88a1309976ed2fd40f1e7fc66d3bb28788f407e00ef1169c835fcf4bb3c8fc3e5c0d371530ffaf881e30bd93073a66edf20f0f4e2483e36e8e08ae3ea391e4debeca2fe3855673105c561efc9ccfd4857e3965cc5e4193462dd8de779b4080998357999d86217afacb71b16c9be0759c871dd3eb3391defdb73680f72083a0867ddfa1db7a4d5c84b67ea19e2308c6b0f2b8f74dff998fa52ac81e39a8d592ded93b807c217d47898ece8f6a6d241f388aea89c13925cd35693f5b9647ab0421d2656d3bd59bbb83f2968d08f814d60da0d3dacfc823c263316a40295655b9c3ff66461282d9f967e528396bd1c22fc902a6f := by
  change loop 4 49 (coeffs 49) = _
  calc
    loop 4 49 (coeffs 49) = loop 4 49 state49 :=
      congrArg (loop 4 49) state49_ok
    _ = 0x23b88a1309976ed2fd40f1e7fc66d3bb28788f407e00ef1169c835fcf4bb3c8fc3e5c0d371530ffaf881e30bd93073a66edf20f0f4e2483e36e8e08ae3ea391e4debeca2fe3855673105c561efc9ccfd4857e3965cc5e4193462dd8de779b4080998357999d86217afacb71b16c9be0759c871dd3eb3391defdb73680f72083a0867ddfa1db7a4d5c84b67ea19e2308c6b0f2b8f74dff998fa52ac81e39a8d592ded93b807c217d47898ece8f6a6d241f388aea89c13925cd35693f5b9647ab0421d2656d3bd59bbb83f2968d08f814d60da0d3dacfc823c263316a40295655b9c3ff66461282d9f967e528396bd1c22fc902a6f := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state53 : List ℤ := eval% (coeffs 53)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state53_ok : coeffs 53 = state53 := by
  calc
    coeffs 53 = advance 4 49 (coeffs 49) :=
      (advance_coeffs 4 49).symm
    _ = state53 := by
      calc
        advance 4 49 (coeffs 49) = advance 4 49 state49 :=
          congrArg (advance 4 49) state49_ok
        _ = state53 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block53 : mchunk 53 4 = 0x3b4dd232ad9c75985f612a22393f3246af428858950fdce8ae0814a8933f89bc7485b463c2e1c9bbde5f5432c12f6fbfbccc79bde7d8e1bcabcf9d25fe62c4a70d6dbeaa3eded6719b21fa519d2b0016535a7a82ddf7986fa3980e33b81cf6075e6a9f07a8c99390b14ed5a7098b40990f698562091cd900108dd696fec02e91e36e455287bf4be5dfbda685bcc4873324c609d539bba9a2277adcdaebdbceede56694f2dd1241042065a0910e852c1a8e30b6192efe5d02829a8e6973ddd09ad08cd9936e35684b641f870cc78327d08394b2b29cef25964a418b05978aa23df624ad8fe79e5f5c009dc136fb2af2d8a := by
  change loop 4 53 (coeffs 53) = _
  calc
    loop 4 53 (coeffs 53) = loop 4 53 state53 :=
      congrArg (loop 4 53) state53_ok
    _ = 0x3b4dd232ad9c75985f612a22393f3246af428858950fdce8ae0814a8933f89bc7485b463c2e1c9bbde5f5432c12f6fbfbccc79bde7d8e1bcabcf9d25fe62c4a70d6dbeaa3eded6719b21fa519d2b0016535a7a82ddf7986fa3980e33b81cf6075e6a9f07a8c99390b14ed5a7098b40990f698562091cd900108dd696fec02e91e36e455287bf4be5dfbda685bcc4873324c609d539bba9a2277adcdaebdbceede56694f2dd1241042065a0910e852c1a8e30b6192efe5d02829a8e6973ddd09ad08cd9936e35684b641f870cc78327d08394b2b29cef25964a418b05978aa23df624ad8fe79e5f5c009dc136fb2af2d8a := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state57 : List ℤ := eval% (coeffs 57)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state57_ok : coeffs 57 = state57 := by
  calc
    coeffs 57 = advance 4 53 (coeffs 53) :=
      (advance_coeffs 4 53).symm
    _ = state57 := by
      calc
        advance 4 53 (coeffs 53) = advance 4 53 state53 :=
          congrArg (advance 4 53) state53_ok
        _ = state57 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block57 : mchunk 57 4 = 0x8675b52264fe078b0398c95051ff86c34183ab9ec4be5c1967561bc9e12f1ed85fa66b25273ed16ee88e850a5c086842cbe7e5532c2d6c75b97b8caad13836d9569ae029091980322846c5bb0236d0e8700bcdc24deb69d7931538456cff91d6ef9bef55b15aad33c98dbfbb5f911067897ae0d5574f50ce40ea49f9b7476dbfe6a3e6e4164a683468fe4869f050ee922a6fdea364bbd4136d8217990cf2d1752ee532b1bbcc79174660ca707f3771e74d2fd1bf10ab80fc5924b1d616497ac5293b25a8d1e21766b9ef7750c9a9f3587175bcbd3f116b31a589db4ff3aeaaaf63387d8d81a6d066f97807e4cc := by
  change loop 4 57 (coeffs 57) = _
  calc
    loop 4 57 (coeffs 57) = loop 4 57 state57 :=
      congrArg (loop 4 57) state57_ok
    _ = 0x8675b52264fe078b0398c95051ff86c34183ab9ec4be5c1967561bc9e12f1ed85fa66b25273ed16ee88e850a5c086842cbe7e5532c2d6c75b97b8caad13836d9569ae029091980322846c5bb0236d0e8700bcdc24deb69d7931538456cff91d6ef9bef55b15aad33c98dbfbb5f911067897ae0d5574f50ce40ea49f9b7476dbfe6a3e6e4164a683468fe4869f050ee922a6fdea364bbd4136d8217990cf2d1752ee532b1bbcc79174660ca707f3771e74d2fd1bf10ab80fc5924b1d616497ac5293b25a8d1e21766b9ef7750c9a9f3587175bcbd3f116b31a589db4ff3aeaaaf63387d8d81a6d066f97807e4cc := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state61 : List ℤ := eval% (coeffs 61)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state61_ok : coeffs 61 = state61 := by
  calc
    coeffs 61 = advance 4 57 (coeffs 57) :=
      (advance_coeffs 4 57).symm
    _ = state61 := by
      calc
        advance 4 57 (coeffs 57) = advance 4 57 state57 :=
          congrArg (advance 4 57) state57_ok
        _ = state61 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block61 : mchunk 61 4 = 0x196fa794c2823302cba053bc609624e39eb77edd88f393a63a50db3d3bdfa3eb7ac652a8a4f859bd31d3c05c5212aa466e15315fcec4960248fbfb548e7f7d5ad27a855760ca6759d6563407319229e62883cf616a4fe476de5e7416dbbd790e15f25f4bcad2aed10c119ddbc79217c9d2a3688ef64c455b7c72483aaab5f99c9360c92f231ca95c8372da84b3371e885551f5d5bf359a56d238f33018f9956bca4dde679794841a55689552012c7d95b55272346313084fc8ed4f1abbb620deeac93b501c6c1fe011390aa8e92354ecd3b189756835ae4820d0bd713829b1be2ff8aad2c9b8ff9a8861 := by
  change loop 4 61 (coeffs 61) = _
  calc
    loop 4 61 (coeffs 61) = loop 4 61 state61 :=
      congrArg (loop 4 61) state61_ok
    _ = 0x196fa794c2823302cba053bc609624e39eb77edd88f393a63a50db3d3bdfa3eb7ac652a8a4f859bd31d3c05c5212aa466e15315fcec4960248fbfb548e7f7d5ad27a855760ca6759d6563407319229e62883cf616a4fe476de5e7416dbbd790e15f25f4bcad2aed10c119ddbc79217c9d2a3688ef64c455b7c72483aaab5f99c9360c92f231ca95c8372da84b3371e885551f5d5bf359a56d238f33018f9956bca4dde679794841a55689552012c7d95b55272346313084fc8ed4f1abbb620deeac93b501c6c1fe011390aa8e92354ecd3b189756835ae4820d0bd713829b1be2ff8aad2c9b8ff9a8861 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state65 : List ℤ := eval% (coeffs 65)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state65_ok : coeffs 65 = state65 := by
  calc
    coeffs 65 = advance 4 61 (coeffs 61) :=
      (advance_coeffs 4 61).symm
    _ = state65 := by
      calc
        advance 4 61 (coeffs 61) = advance 4 61 state61 :=
          congrArg (advance 4 61) state61_ok
        _ = state65 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block65 : mchunk 65 4 = 0x64c5c9f2fdb5da13ddcf06c03958a748ff97e0de1e30df35987bd93791fcc5986ee9a4390363b4eb5f6d2a93923d8475249f7ccd4d62aafe03da5db554d02c3e0c11cb899d4c723b169b17afd50bda4dacec68cb524feb8c563feca9438504db4942feec29986d237d2a871461a0b5e252ab53f3a535a2d859e5d833f95ff75718e07c5678c64f369c3fea8fdb9783b5f098bc92c7a6d2b9e62ed576415ce4eec001cf5fdb19e3e52da1ec7cc9b4d137e3034c3cab9e1d9d87298343d04ad533feb5ec5cb889decb5d1bb24430e5f52d2d2a5a9d6679bb6354cddc9f2e0eb20e33406f801e76e := by
  change loop 4 65 (coeffs 65) = _
  calc
    loop 4 65 (coeffs 65) = loop 4 65 state65 :=
      congrArg (loop 4 65) state65_ok
    _ = 0x64c5c9f2fdb5da13ddcf06c03958a748ff97e0de1e30df35987bd93791fcc5986ee9a4390363b4eb5f6d2a93923d8475249f7ccd4d62aafe03da5db554d02c3e0c11cb899d4c723b169b17afd50bda4dacec68cb524feb8c563feca9438504db4942feec29986d237d2a871461a0b5e252ab53f3a535a2d859e5d833f95ff75718e07c5678c64f369c3fea8fdb9783b5f098bc92c7a6d2b9e62ed576415ce4eec001cf5fdb19e3e52da1ec7cc9b4d137e3034c3cab9e1d9d87298343d04ad533feb5ec5cb889decb5d1bb24430e5f52d2d2a5a9d6679bb6354cddc9f2e0eb20e33406f801e76e := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state69 : List ℤ := eval% (coeffs 69)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state69_ok : coeffs 69 = state69 := by
  calc
    coeffs 69 = advance 4 65 (coeffs 65) :=
      (advance_coeffs 4 65).symm
    _ = state69 := by
      calc
        advance 4 65 (coeffs 65) = advance 4 65 state65 :=
          congrArg (advance 4 65) state65_ok
        _ = state69 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block69 : mchunk 69 4 = 0x201a3b0b33f2af9750488caef86e09cb47f633bf0eb6b831879c2d275c210c3921c6e5bbb06cc733ad7a7a7d3d88c354994d4ebbfbc7f27ef21dde48b59fc64da0d1cd5e4a8a34df3633eff1469f56ebd1766d16d951b43a4c69922fae2cfb6bf6068401b4dd90f0f1888cd8ae74ed0674359c0126c885f31c94ab06d8d95d1639c5c8811a50f4b97b8c1b68e34493f00a8e91bded51d6fba3e3d9f5fdb766990056f2b444905f0e7277ab80693d4ee63247e488cc38ab08bd8fafada83fb7380c41da4596c43b236f956ad4e5bf13378d5c96f2a9bea3608f99f5d34fe8172afe91a3a := by
  change loop 4 69 (coeffs 69) = _
  calc
    loop 4 69 (coeffs 69) = loop 4 69 state69 :=
      congrArg (loop 4 69) state69_ok
    _ = 0x201a3b0b33f2af9750488caef86e09cb47f633bf0eb6b831879c2d275c210c3921c6e5bbb06cc733ad7a7a7d3d88c354994d4ebbfbc7f27ef21dde48b59fc64da0d1cd5e4a8a34df3633eff1469f56ebd1766d16d951b43a4c69922fae2cfb6bf6068401b4dd90f0f1888cd8ae74ed0674359c0126c885f31c94ab06d8d95d1639c5c8811a50f4b97b8c1b68e34493f00a8e91bded51d6fba3e3d9f5fdb766990056f2b444905f0e7277ab80693d4ee63247e488cc38ab08bd8fafada83fb7380c41da4596c43b236f956ad4e5bf13378d5c96f2a9bea3608f99f5d34fe8172afe91a3a := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state73 : List ℤ := eval% (coeffs 73)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state73_ok : coeffs 73 = state73 := by
  calc
    coeffs 73 = advance 4 69 (coeffs 69) :=
      (advance_coeffs 4 69).symm
    _ = state73 := by
      calc
        advance 4 69 (coeffs 69) = advance 4 69 state69 :=
          congrArg (advance 4 69) state69_ok
        _ = state73 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block73 : mchunk 73 4 = 0xcf55d607db44f3b04540f8e9be7c60aa9386f969119d3330f0a8dc28fec038c8b4ded969d1f5ab31d5fbe052c5be9fe576b4b669d8238d73599cba2a1ac15696fbebbe3869832a531d889e39885407ef9db60d704bfacbeceff0f43120fa76c33a1ddd47b7dc98b059bba1ee36f56bcbb5b76d13ad81644bcdf5a2f2e976c1f952ef00f7cafe49f0ec0e78051746f28317fb21c21fbd2709d281264a176ea21af832a9e0b623148411c6e68c913c1710efdae13b17526ae9f7b90d9877605ca63601af170d3e391a2c953d85bbfadd850dfb95a3ce5fe6b57b224b5f1ba215cd := by
  change loop 4 73 (coeffs 73) = _
  calc
    loop 4 73 (coeffs 73) = loop 4 73 state73 :=
      congrArg (loop 4 73) state73_ok
    _ = 0xcf55d607db44f3b04540f8e9be7c60aa9386f969119d3330f0a8dc28fec038c8b4ded969d1f5ab31d5fbe052c5be9fe576b4b669d8238d73599cba2a1ac15696fbebbe3869832a531d889e39885407ef9db60d704bfacbeceff0f43120fa76c33a1ddd47b7dc98b059bba1ee36f56bcbb5b76d13ad81644bcdf5a2f2e976c1f952ef00f7cafe49f0ec0e78051746f28317fb21c21fbd2709d281264a176ea21af832a9e0b623148411c6e68c913c1710efdae13b17526ae9f7b90d9877605ca63601af170d3e391a2c953d85bbfadd850dfb95a3ce5fe6b57b224b5f1ba215cd := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state77 : List ℤ := eval% (coeffs 77)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state77_ok : coeffs 77 = state77 := by
  calc
    coeffs 77 = advance 4 73 (coeffs 73) :=
      (advance_coeffs 4 73).symm
    _ = state77 := by
      calc
        advance 4 73 (coeffs 73) = advance 4 73 state73 :=
          congrArg (advance 4 73) state73_ok
        _ = state77 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block77 : mchunk 77 4 = 0x68a0137da6db9e985372b0e59cfabf167ded65e77d5931946d29799094900ef00ca56c5f82fbfaa1c39341bcf8bdbdf7ae1b109a2eb933002699fd01c69ceb7d57f33626937a4b131fcec8e1b7451a926ee322973e93ce8cf9c029e41fe81a49a5de0fd2d71fd4932c3ee6e67a49a56fc3607e75c2ea8e8c597edf4095b21cecd7ab0ee04184c6c028a38b1ae94a81d2b881b4c019cfbe8967875934533fa16d9d7dc9cdbc3fee18fda9de120da57e2148ceb8776701f2363a8159963531238d385f51a931ddbfab5ee944d243ee82ae6dd9ed196e480beff5b0512f85 := by
  change loop 4 77 (coeffs 77) = _
  calc
    loop 4 77 (coeffs 77) = loop 4 77 state77 :=
      congrArg (loop 4 77) state77_ok
    _ = 0x68a0137da6db9e985372b0e59cfabf167ded65e77d5931946d29799094900ef00ca56c5f82fbfaa1c39341bcf8bdbdf7ae1b109a2eb933002699fd01c69ceb7d57f33626937a4b131fcec8e1b7451a926ee322973e93ce8cf9c029e41fe81a49a5de0fd2d71fd4932c3ee6e67a49a56fc3607e75c2ea8e8c597edf4095b21cecd7ab0ee04184c6c028a38b1ae94a81d2b881b4c019cfbe8967875934533fa16d9d7dc9cdbc3fee18fda9de120da57e2148ceb8776701f2363a8159963531238d385f51a931ddbfab5ee944d243ee82ae6dd9ed196e480beff5b0512f85 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state81 : List ℤ := eval% (coeffs 81)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state81_ok : coeffs 81 = state81 := by
  calc
    coeffs 81 = advance 4 77 (coeffs 77) :=
      (advance_coeffs 4 77).symm
    _ = state81 := by
      calc
        advance 4 77 (coeffs 77) = advance 4 77 state77 :=
          congrArg (advance 4 77) state77_ok
        _ = state81 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block81 : mchunk 81 4 = 0x41351f404de56d414c660e65625aa8044f92b8a06df1520ae778853c11fd75497b102e82e1a3a9a4ad2afc7b8867275e80a777192446a6e3ed4ee8465063777af4fc2b513148d50c297f03ce1479c66f57a9835490acb51d0ddc65cc10d5b238441d3794b32e35a0df74683be4d94c53b621d6d4d74849b7b34c72a765b467b4b197bf9203ba18e0acfd24d1f723a207fab715272ec14f36eab696f811063b2d3319654f7b3e9e92a5aaaf0f3c2a2710e3deff2ed0b43df418eca5eff030cf828273fc3b8c4358803ca2105aadd12271381070785776559b971f := by
  change loop 4 81 (coeffs 81) = _
  calc
    loop 4 81 (coeffs 81) = loop 4 81 state81 :=
      congrArg (loop 4 81) state81_ok
    _ = 0x41351f404de56d414c660e65625aa8044f92b8a06df1520ae778853c11fd75497b102e82e1a3a9a4ad2afc7b8867275e80a777192446a6e3ed4ee8465063777af4fc2b513148d50c297f03ce1479c66f57a9835490acb51d0ddc65cc10d5b238441d3794b32e35a0df74683be4d94c53b621d6d4d74849b7b34c72a765b467b4b197bf9203ba18e0acfd24d1f723a207fab715272ec14f36eab696f811063b2d3319654f7b3e9e92a5aaaf0f3c2a2710e3deff2ed0b43df418eca5eff030cf828273fc3b8c4358803ca2105aadd12271381070785776559b971f := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state85 : List ℤ := eval% (coeffs 85)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state85_ok : coeffs 85 = state85 := by
  calc
    coeffs 85 = advance 4 81 (coeffs 81) :=
      (advance_coeffs 4 81).symm
    _ = state85 := by
      calc
        advance 4 81 (coeffs 81) = advance 4 81 state81 :=
          congrArg (advance 4 81) state81_ok
        _ = state85 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block85 : mchunk 85 4 = 0x31a6c2e2028edafa610b773e562b3afdd7d15308725c9a1fe1beb7028a48cf69519d1e710fa6319cfc3f4cecc1bd7d9072679d71aad09c75b100b8331519c679518742580ccd6e49c76e37db801ea321758f3cce535c9b3f4011312f01b79e39eb59c274a00d8d5a204a0235e25b5f63603798e22acb68cdb780b1ebe83af51b8b0e42e4b76ad60e100bbe3a4e93b9378de8abb2917d4ebea65af7bf76b0fcacdd3a0abdb19f6c03bf1abb5aaec0fb5ba8e7206ee9839e1f362df926ff72c020318b99ca36680f9dd82078e5da5c32ff3966cdb098e6b2 := by
  change loop 4 85 (coeffs 85) = _
  calc
    loop 4 85 (coeffs 85) = loop 4 85 state85 :=
      congrArg (loop 4 85) state85_ok
    _ = 0x31a6c2e2028edafa610b773e562b3afdd7d15308725c9a1fe1beb7028a48cf69519d1e710fa6319cfc3f4cecc1bd7d9072679d71aad09c75b100b8331519c679518742580ccd6e49c76e37db801ea321758f3cce535c9b3f4011312f01b79e39eb59c274a00d8d5a204a0235e25b5f63603798e22acb68cdb780b1ebe83af51b8b0e42e4b76ad60e100bbe3a4e93b9378de8abb2917d4ebea65af7bf76b0fcacdd3a0abdb19f6c03bf1abb5aaec0fb5ba8e7206ee9839e1f362df926ff72c020318b99ca36680f9dd82078e5da5c32ff3966cdb098e6b2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state89 : List ℤ := eval% (coeffs 89)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state89_ok : coeffs 89 = state89 := by
  calc
    coeffs 89 = advance 4 85 (coeffs 85) :=
      (advance_coeffs 4 85).symm
    _ = state89 := by
      calc
        advance 4 85 (coeffs 85) = advance 4 85 state85 :=
          congrArg (advance 4 85) state85_ok
        _ = state89 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block89 : mchunk 89 4 = 0x2dbca195c1185de3995346c47796e4ef587f03de15205a9dd438de4bc4b15ca96fe46c1e02eb86c296dd1adc0c0608ee08c8101ea26fb3ba6cdf43ff2991b758426a8d1731b78d419d4e4e488762cb2c4ea5d0d75d9e9ae582a158192a2b76a1096137c0a4688be406ff1bc87306b8bd11ac1e0d9c5f533daec9bc41dc5d0fcd2098b5c88dd2864cd855e62a0e90359e2253a1e101bc551c665fe0431c12a35fd3629643a64dae5de812d414ecbb31bbf8b38c7bf57edf38e1685ff51dd530206207360b6f7630077f7d0424807e54a69cf80b80 := by
  change loop 4 89 (coeffs 89) = _
  calc
    loop 4 89 (coeffs 89) = loop 4 89 state89 :=
      congrArg (loop 4 89) state89_ok
    _ = 0x2dbca195c1185de3995346c47796e4ef587f03de15205a9dd438de4bc4b15ca96fe46c1e02eb86c296dd1adc0c0608ee08c8101ea26fb3ba6cdf43ff2991b758426a8d1731b78d419d4e4e488762cb2c4ea5d0d75d9e9ae582a158192a2b76a1096137c0a4688be406ff1bc87306b8bd11ac1e0d9c5f533daec9bc41dc5d0fcd2098b5c88dd2864cd855e62a0e90359e2253a1e101bc551c665fe0431c12a35fd3629643a64dae5de812d414ecbb31bbf8b38c7bf57edf38e1685ff51dd530206207360b6f7630077f7d0424807e54a69cf80b80 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state93 : List ℤ := eval% (coeffs 93)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state93_ok : coeffs 93 = state93 := by
  calc
    coeffs 93 = advance 4 89 (coeffs 89) :=
      (advance_coeffs 4 89).symm
    _ = state93 := by
      calc
        advance 4 89 (coeffs 89) = advance 4 89 state89 :=
          congrArg (advance 4 89) state89_ok
        _ = state93 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block93 : mchunk 93 4 = 0x3283ce87b39458e5c9d85da305d513b20285dc2fd20050bb273a4beef639a0bf133e413c218e93490fd311562fdfa9bea910af72b8f9d12383960bf0641c0bd57ad80052b81276acb8f975427d7b9c26df65746e28fce9c51a1de0a7549793bf320e482635d7759c10efb4ea14eff8ddd9847856abe893648bb0b44fad7e86affd94b51a73365cbc246f3a7402c6ffaf629d2703b455e9e5589cd3e4a5a4dd94f28421e2e0e2cf64e25d0fda85afd90b5abe081fb5d930f3f798f4fa08c212d366e8c6efc81bc56be063680630535e07de := by
  change loop 4 93 (coeffs 93) = _
  calc
    loop 4 93 (coeffs 93) = loop 4 93 state93 :=
      congrArg (loop 4 93) state93_ok
    _ = 0x3283ce87b39458e5c9d85da305d513b20285dc2fd20050bb273a4beef639a0bf133e413c218e93490fd311562fdfa9bea910af72b8f9d12383960bf0641c0bd57ad80052b81276acb8f975427d7b9c26df65746e28fce9c51a1de0a7549793bf320e482635d7759c10efb4ea14eff8ddd9847856abe893648bb0b44fad7e86affd94b51a73365cbc246f3a7402c6ffaf629d2703b455e9e5589cd3e4a5a4dd94f28421e2e0e2cf64e25d0fda85afd90b5abe081fb5d930f3f798f4fa08c212d366e8c6efc81bc56be063680630535e07de := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state97 : List ℤ := eval% (coeffs 97)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state97_ok : coeffs 97 = state97 := by
  calc
    coeffs 97 = advance 4 93 (coeffs 93) :=
      (advance_coeffs 4 93).symm
    _ = state97 := by
      calc
        advance 4 93 (coeffs 93) = advance 4 93 state93 :=
          congrArg (advance 4 93) state93_ok
        _ = state97 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block97 : mchunk 97 4 = 0x4259e5a656c4bbf5e05e7a3411f642a5f290579c6d3654105267a7812c3774d2c400a767720a62f481c9a5fe55381b9384f660e4bd875dbb5fa14946eef7ae3b7818b81c8a1fa5837e9c702be26ed40e50190d4c59e5053fe6e548cfb197e2cf04e5795906ff73cec918a5fdce175c5a1ef5b27d04931e083da776c3e0a8613ad6d2136b18254d77ee7cf252a7aab9cd0b16476a2453349cf8a30de31b849c735492a54758f9126a5f1c21b775d5b01fc7edf3fbf9e78e94c02ccdabb1f443c11e85245dbdd20ffc11837f89f0f1 := by
  change loop 4 97 (coeffs 97) = _
  calc
    loop 4 97 (coeffs 97) = loop 4 97 state97 :=
      congrArg (loop 4 97) state97_ok
    _ = 0x4259e5a656c4bbf5e05e7a3411f642a5f290579c6d3654105267a7812c3774d2c400a767720a62f481c9a5fe55381b9384f660e4bd875dbb5fa14946eef7ae3b7818b81c8a1fa5837e9c702be26ed40e50190d4c59e5053fe6e548cfb197e2cf04e5795906ff73cec918a5fdce175c5a1ef5b27d04931e083da776c3e0a8613ad6d2136b18254d77ee7cf252a7aab9cd0b16476a2453349cf8a30de31b849c735492a54758f9126a5f1c21b775d5b01fc7edf3fbf9e78e94c02ccdabb1f443c11e85245dbdd20ffc11837f89f0f1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state101 : List ℤ := eval% (coeffs 101)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state101_ok : coeffs 101 = state101 := by
  calc
    coeffs 101 = advance 4 97 (coeffs 97) :=
      (advance_coeffs 4 97).symm
    _ = state101 := by
      calc
        advance 4 97 (coeffs 97) = advance 4 97 state97 :=
          congrArg (advance 4 97) state97_ok
        _ = state101 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block101 : mchunk 101 4 = 0x66dff4e65984d049219f3281e2ce0f00e10e9346a8efeb3793bc726c78de6cdcd204081a25ee41e3180a2a23379b20feb21a216d8c5b0109871dcbbbc22777c9811785b779e159fd76f74c40a0e7b0ce0dd08a3919c9cfee55ab90990aa96d6372c99ab7090c44c7b91b7d4fe687b505f3b48a6d22ac70448f7a5eb439744f75b593e6b02cac982ecf2b751b24eba67883555432d5d8d0c1eca1b6b6cbd05d5984f88fbe8380d48d664f2f3207dac85f7e352ccdc1a12e6d0d2c14aa0f1e2616e8a94d9d421b35ff58e8fc := by
  change loop 4 101 (coeffs 101) = _
  calc
    loop 4 101 (coeffs 101) = loop 4 101 state101 :=
      congrArg (loop 4 101) state101_ok
    _ = 0x66dff4e65984d049219f3281e2ce0f00e10e9346a8efeb3793bc726c78de6cdcd204081a25ee41e3180a2a23379b20feb21a216d8c5b0109871dcbbbc22777c9811785b779e159fd76f74c40a0e7b0ce0dd08a3919c9cfee55ab90990aa96d6372c99ab7090c44c7b91b7d4fe687b505f3b48a6d22ac70448f7a5eb439744f75b593e6b02cac982ecf2b751b24eba67883555432d5d8d0c1eca1b6b6cbd05d5984f88fbe8380d48d664f2f3207dac85f7e352ccdc1a12e6d0d2c14aa0f1e2616e8a94d9d421b35ff58e8fc := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state105 : List ℤ := eval% (coeffs 105)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state105_ok : coeffs 105 = state105 := by
  calc
    coeffs 105 = advance 4 101 (coeffs 101) :=
      (advance_coeffs 4 101).symm
    _ = state105 := by
      calc
        advance 4 101 (coeffs 101) = advance 4 101 state101 :=
          congrArg (advance 4 101) state101_ok
        _ = state105 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block105 : mchunk 105 4 = 0xbafd67bdaa0119333e4cdfaac08b669d0b376d75ee02a4373e79c879fa9fcd1eccb2f2096bc441ef42316acc6679f48e9dfa9cf1793d77a8e00ac98ce28fc960f82b75d66e3efd48d1e59e25cd20e4c871331dde016aa0a9599c93c9d1a3ebc9a5582e06892b7d03ee228c53937073ad7c0c746c01e4d30ef243126656be658314ada0c96c1d11908ff95056022853c60044db7677d499513419d2880a4b54d58f4370f9d12bb08e75ea30be6898b239a02b68d25fc13fb24fdd0a0854043408fb96a7ae1d9cd047 := by
  change loop 4 105 (coeffs 105) = _
  calc
    loop 4 105 (coeffs 105) = loop 4 105 state105 :=
      congrArg (loop 4 105) state105_ok
    _ = 0xbafd67bdaa0119333e4cdfaac08b669d0b376d75ee02a4373e79c879fa9fcd1eccb2f2096bc441ef42316acc6679f48e9dfa9cf1793d77a8e00ac98ce28fc960f82b75d66e3efd48d1e59e25cd20e4c871331dde016aa0a9599c93c9d1a3ebc9a5582e06892b7d03ee228c53937073ad7c0c746c01e4d30ef243126656be658314ada0c96c1d11908ff95056022853c60044db7677d499513419d2880a4b54d58f4370f9d12bb08e75ea30be6898b239a02b68d25fc13fb24fdd0a0854043408fb96a7ae1d9cd047 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state109 : List ℤ := eval% (coeffs 109)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state109_ok : coeffs 109 = state109 := by
  calc
    coeffs 109 = advance 4 105 (coeffs 105) :=
      (advance_coeffs 4 105).symm
    _ = state109 := by
      calc
        advance 4 105 (coeffs 105) = advance 4 105 state105 :=
          congrArg (advance 4 105) state105_ok
        _ = state109 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block109 : mchunk 109 4 = 0x18bef6555ee800ba458fbf1a3a3ed94868fec87cd359a35046a03d058c7fa779e3f63462b33108eb627412542c14372478799d7b0cf98ffd2103784061a203d5d64ffb202674a7c32fcaa40640c0c63de352591387c32501b4366a37505c5581fccd5bdbbd902aadbba98008825e1559a5735b728498de94501941fc9e747acf510ab67f607d3008546c02e060ad37ba23862b643892fa4b7372a4d92e4b36e8efde20dbd75f60353f2d321cfccbeffeedbf3cb6e0d9778c8976f785f73576753e058c55b7e := by
  change loop 4 109 (coeffs 109) = _
  calc
    loop 4 109 (coeffs 109) = loop 4 109 state109 :=
      congrArg (loop 4 109) state109_ok
    _ = 0x18bef6555ee800ba458fbf1a3a3ed94868fec87cd359a35046a03d058c7fa779e3f63462b33108eb627412542c14372478799d7b0cf98ffd2103784061a203d5d64ffb202674a7c32fcaa40640c0c63de352591387c32501b4366a37505c5581fccd5bdbbd902aadbba98008825e1559a5735b728498de94501941fc9e747acf510ab67f607d3008546c02e060ad37ba23862b643892fa4b7372a4d92e4b36e8efde20dbd75f60353f2d321cfccbeffeedbf3cb6e0d9778c8976f785f73576753e058c55b7e := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state113 : List ℤ := eval% (coeffs 113)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state113_ok : coeffs 113 = state113 := by
  calc
    coeffs 113 = advance 4 109 (coeffs 109) :=
      (advance_coeffs 4 109).symm
    _ = state113 := by
      calc
        advance 4 109 (coeffs 109) = advance 4 109 state109 :=
          congrArg (advance 4 109) state109_ok
        _ = state113 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block113 : mchunk 113 4 = 0x3caea98e6ea835834a969811b4118c046cb08102bf172625529036634add8542fd0763466ae72921a796afedb556340f0a65f2a64d4a0f4af905a4ad7f8223ec6713231e522becb8171c0409e8974936168a69f79b6822ea9b45a3e7625576f00da9761e284da1022a043b08822da95e77a81a081b211ee05bd8d4e24f9a40e42e8907a578ed4c9da43dcce6ae7aeacf6da64b482b9c129da3f1e238a3ec548098922b37077e262fe31f1f90e0cbd4a90087d8bc2cf90d951ec9c3f97faaff00f031b := by
  change loop 4 113 (coeffs 113) = _
  calc
    loop 4 113 (coeffs 113) = loop 4 113 state113 :=
      congrArg (loop 4 113) state113_ok
    _ = 0x3caea98e6ea835834a969811b4118c046cb08102bf172625529036634add8542fd0763466ae72921a796afedb556340f0a65f2a64d4a0f4af905a4ad7f8223ec6713231e522becb8171c0409e8974936168a69f79b6822ea9b45a3e7625576f00da9761e284da1022a043b08822da95e77a81a081b211ee05bd8d4e24f9a40e42e8907a578ed4c9da43dcce6ae7aeacf6da64b482b9c129da3f1e238a3ec548098922b37077e262fe31f1f90e0cbd4a90087d8bc2cf90d951ec9c3f97faaff00f031b := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state117 : List ℤ := eval% (coeffs 117)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state117_ok : coeffs 117 = state117 := by
  calc
    coeffs 117 = advance 4 113 (coeffs 113) :=
      (advance_coeffs 4 113).symm
    _ = state117 := by
      calc
        advance 4 113 (coeffs 113) = advance 4 113 state113 :=
          congrArg (advance 4 113) state113_ok
        _ = state117 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block117 : mchunk 117 4 = 0xab6655c75d5854335496c70125d8fa7b01ef9f4478f2defaf4d4cf7f435d134f2f775df8d15f6c1e3bb22afed801cf7c4c3bf31f73e0b27854bacfde17fdb2302733c379bcd4e1971b7e7c46df09a580e621e6efde88c7c51b7865c1f10f8902a6f5a514b00543d0e7d3c4733fa451a34219221de738f5fedf62e022bbdb30cdbe6b20202dd2030a92e0cefcdc80890d08ca3162efec11525c320e4af360c627d657186e27825b170af1cb6fb527c51ae7dfabac891bcddbd19f2474f6b4889 := by
  change loop 4 117 (coeffs 117) = _
  calc
    loop 4 117 (coeffs 117) = loop 4 117 state117 :=
      congrArg (loop 4 117) state117_ok
    _ = 0xab6655c75d5854335496c70125d8fa7b01ef9f4478f2defaf4d4cf7f435d134f2f775df8d15f6c1e3bb22afed801cf7c4c3bf31f73e0b27854bacfde17fdb2302733c379bcd4e1971b7e7c46df09a580e621e6efde88c7c51b7865c1f10f8902a6f5a514b00543d0e7d3c4733fa451a34219221de738f5fedf62e022bbdb30cdbe6b20202dd2030a92e0cefcdc80890d08ca3162efec11525c320e4af360c627d657186e27825b170af1cb6fb527c51ae7dfabac891bcddbd19f2474f6b4889 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state121 : List ℤ := eval% (coeffs 121)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state121_ok : coeffs 121 = state121 := by
  calc
    coeffs 121 = advance 4 117 (coeffs 117) :=
      (advance_coeffs 4 117).symm
    _ = state121 := by
      calc
        advance 4 117 (coeffs 117) = advance 4 117 state117 :=
          congrArg (advance 4 117) state117_ok
        _ = state121 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block121 : mchunk 121 4 = 0x22ad21d1620b45b2843b8ee52225f556aeec29e017adc735da50f8424e7b424ae6b9a30c4b730e5b7361fc1c2c09e47f8092190060402b9cd26c976dbd73017516c73073779f7f6d937e9b6177fe29e8236a36b577438dc721a00519110b0b9c44878a81f109e1736f7fd6100a260059d1bc69b5b2a35ef05c4593cb925f11069d833280be11129fed48a8cffb8867f9fc2ec8ea9cbf688a0beb32312cd9e1f9b15d8b16425d76363070221c6733d2f1374c3488e18f9e8f21ae9da7e0 := by
  change loop 4 121 (coeffs 121) = _
  calc
    loop 4 121 (coeffs 121) = loop 4 121 state121 :=
      congrArg (loop 4 121) state121_ok
    _ = 0x22ad21d1620b45b2843b8ee52225f556aeec29e017adc735da50f8424e7b424ae6b9a30c4b730e5b7361fc1c2c09e47f8092190060402b9cd26c976dbd73017516c73073779f7f6d937e9b6177fe29e8236a36b577438dc721a00519110b0b9c44878a81f109e1736f7fd6100a260059d1bc69b5b2a35ef05c4593cb925f11069d833280be11129fed48a8cffb8867f9fc2ec8ea9cbf688a0beb32312cd9e1f9b15d8b16425d76363070221c6733d2f1374c3488e18f9e8f21ae9da7e0 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state125 : List ℤ := eval% (coeffs 125)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state125_ok : coeffs 125 = state125 := by
  calc
    coeffs 125 = advance 4 121 (coeffs 121) :=
      (advance_coeffs 4 121).symm
    _ = state125 := by
      calc
        advance 4 121 (coeffs 121) = advance 4 121 state121 :=
          congrArg (advance 4 121) state121_ok
        _ = state125 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block125 : mchunk 125 4 = 0x80086b21ffd62a15c5eb520189e045f56711f9a0107fd50187eab5525225dc2e71060d4242cc170ad89c21df17204099c9b9e037565532f171e185c3885d9f02956413b2f1c0c9458fe2daa5bfa184bddbf4f96b0c561f98ea9ffded3d7ea7c3792f59b0aea8e68c49c6e739601ba63c78965b3fda941f18977ea2dd646c76ea75ed6acca0d3a53ce75600ace9db725f8e73f151e8ba4d6c114d24495219089a10864258d8ba203816e55889ad6ec61eb6c1ca7e1de6cd35c216 := by
  change loop 4 125 (coeffs 125) = _
  calc
    loop 4 125 (coeffs 125) = loop 4 125 state125 :=
      congrArg (loop 4 125) state125_ok
    _ = 0x80086b21ffd62a15c5eb520189e045f56711f9a0107fd50187eab5525225dc2e71060d4242cc170ad89c21df17204099c9b9e037565532f171e185c3885d9f02956413b2f1c0c9458fe2daa5bfa184bddbf4f96b0c561f98ea9ffded3d7ea7c3792f59b0aea8e68c49c6e739601ba63c78965b3fda941f18977ea2dd646c76ea75ed6acca0d3a53ce75600ace9db725f8e73f151e8ba4d6c114d24495219089a10864258d8ba203816e55889ad6ec61eb6c1ca7e1de6cd35c216 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state129 : List ℤ := eval% (coeffs 129)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state129_ok : coeffs 129 = state129 := by
  calc
    coeffs 129 = advance 4 125 (coeffs 125) :=
      (advance_coeffs 4 125).symm
    _ = state129 := by
      calc
        advance 4 125 (coeffs 125) = advance 4 125 state125 :=
          congrArg (advance 4 125) state125_ok
        _ = state129 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block129 : mchunk 129 4 = 0x218d65d94783584e6358313ba246b380ab2ece1c0eb179364d58c97a00f63293ccaf23ce995a091f9653def62a24c92ccdfb31e3cae977d5b7718433a58a7b0825f1d0da5910609f83367b7126fe4be465b421a5f2ba163e13136dc8d6c299cec7a8243e85f032c852928c370c1fd191fa8ef247237613553917f45deef7be4ca2974400b88765d4cdced49b61c5ebcf2bb1a39711bdd5ab575ca6f76b43f594365401455b79975f783b8b7d850a90048b01c07d71c00df := by
  change loop 4 129 (coeffs 129) = _
  calc
    loop 4 129 (coeffs 129) = loop 4 129 state129 :=
      congrArg (loop 4 129) state129_ok
    _ = 0x218d65d94783584e6358313ba246b380ab2ece1c0eb179364d58c97a00f63293ccaf23ce995a091f9653def62a24c92ccdfb31e3cae977d5b7718433a58a7b0825f1d0da5910609f83367b7126fe4be465b421a5f2ba163e13136dc8d6c299cec7a8243e85f032c852928c370c1fd191fa8ef247237613553917f45deef7be4ca2974400b88765d4cdced49b61c5ebcf2bb1a39711bdd5ab575ca6f76b43f594365401455b79975f783b8b7d850a90048b01c07d71c00df := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state133 : List ℤ := eval% (coeffs 133)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state133_ok : coeffs 133 = state133 := by
  calc
    coeffs 133 = advance 4 129 (coeffs 129) :=
      (advance_coeffs 4 129).symm
    _ = state133 := by
      calc
        advance 4 129 (coeffs 129) = advance 4 129 state129 :=
          congrArg (advance 4 129) state129_ok
        _ = state133 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block133 : mchunk 133 4 = 0x9f1ae21727870f0892ccde4dda6972ce90987a93918aadb58c2967b17fbc8b2515223c94c64a8e2af9bec1c5095fd7caecaddee9734a66a4f91c8237f8c3b694a014fd26a633cd85ca7fb6b537868c6357337a2ea8c7e0aff7d1160253768d690e9baa744438d2242f9585419e9efb870e80d487cdc526afb952829159c752282bd78e285a12eb4c8e5a5c698fba6efb43ca942a4b8d0853ca38f1fb7d017d6e53c7aa3687700699acdb60b9c55c0853b5802871c := by
  change loop 4 133 (coeffs 133) = _
  calc
    loop 4 133 (coeffs 133) = loop 4 133 state133 :=
      congrArg (loop 4 133) state133_ok
    _ = 0x9f1ae21727870f0892ccde4dda6972ce90987a93918aadb58c2967b17fbc8b2515223c94c64a8e2af9bec1c5095fd7caecaddee9734a66a4f91c8237f8c3b694a014fd26a633cd85ca7fb6b537868c6357337a2ea8c7e0aff7d1160253768d690e9baa744438d2242f9585419e9efb870e80d487cdc526afb952829159c752282bd78e285a12eb4c8e5a5c698fba6efb43ca942a4b8d0853ca38f1fb7d017d6e53c7aa3687700699acdb60b9c55c0853b5802871c := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state137 : List ℤ := eval% (coeffs 137)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state137_ok : coeffs 137 = state137 := by
  calc
    coeffs 137 = advance 4 133 (coeffs 133) :=
      (advance_coeffs 4 133).symm
    _ = state137 := by
      calc
        advance 4 133 (coeffs 133) = advance 4 133 state133 :=
          congrArg (advance 4 133) state133_ok
        _ = state137 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block137 : mchunk 137 4 = 0x351f7de4cf54cf8ea122cb5a0c03b71f18d087fda4d6a4b08eac7ee680fe4667cc7dea632873e5386f69dca91a760eda598692853e1972c120c170db3897c4a7be59be47d1ab414d0d318a0efcf50e65fb0d310461b115540fe623b7d7cb7a26357ce41c7d245d2fd69e740ac6e8267f4dd8f8ce2f40dbf227f532216898bab9b433dfcb6e28a96efa86efa8fce626762fe3bc0f68c6148c8697a3470cc9e60519378a08f2adf8804212a2fdbca3578835d1 := by
  change loop 4 137 (coeffs 137) = _
  calc
    loop 4 137 (coeffs 137) = loop 4 137 state137 :=
      congrArg (loop 4 137) state137_ok
    _ = 0x351f7de4cf54cf8ea122cb5a0c03b71f18d087fda4d6a4b08eac7ee680fe4667cc7dea632873e5386f69dca91a760eda598692853e1972c120c170db3897c4a7be59be47d1ab414d0d318a0efcf50e65fb0d310461b115540fe623b7d7cb7a26357ce41c7d245d2fd69e740ac6e8267f4dd8f8ce2f40dbf227f532216898bab9b433dfcb6e28a96efa86efa8fce626762fe3bc0f68c6148c8697a3470cc9e60519378a08f2adf8804212a2fdbca3578835d1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state141 : List ℤ := eval% (coeffs 141)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state141_ok : coeffs 141 = state141 := by
  calc
    coeffs 141 = advance 4 137 (coeffs 137) :=
      (advance_coeffs 4 137).symm
    _ = state141 := by
      calc
        advance 4 137 (coeffs 137) = advance 4 137 state137 :=
          congrArg (advance 4 137) state137_ok
        _ = state141 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block141 : mchunk 141 4 = 0x13e8ccd3f160b74e201c427e5858b6879c1cd0fa44f3020d50e56c7bc9db799cdb9639d051d3faffde102b4c60590357a1a17e44c07af8baaef89e896b9b870730a2ca1ad81df91c4f92cab961d40afee488e388d3de68391ff88d4c11098840bc462583453033274bf79eb429bd8e6c714685c7baa9c18731475a0276042df3b8df7dd20c9fb8c3515152159b9b07714dbd2f6ee76105506a1782d3b344c3cff935d2b1ce5b1702a5d5b7be886c930 := by
  change loop 4 141 (coeffs 141) = _
  calc
    loop 4 141 (coeffs 141) = loop 4 141 state141 :=
      congrArg (loop 4 141) state141_ok
    _ = 0x13e8ccd3f160b74e201c427e5858b6879c1cd0fa44f3020d50e56c7bc9db799cdb9639d051d3faffde102b4c60590357a1a17e44c07af8baaef89e896b9b870730a2ca1ad81df91c4f92cab961d40afee488e388d3de68391ff88d4c11098840bc462583453033274bf79eb429bd8e6c714685c7baa9c18731475a0276042df3b8df7dd20c9fb8c3515152159b9b07714dbd2f6ee76105506a1782d3b344c3cff935d2b1ce5b1702a5d5b7be886c930 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state145 : List ℤ := eval% (coeffs 145)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state145_ok : coeffs 145 = state145 := by
  calc
    coeffs 145 = advance 4 141 (coeffs 141) :=
      (advance_coeffs 4 141).symm
    _ = state145 := by
      calc
        advance 4 141 (coeffs 141) = advance 4 141 state141 :=
          congrArg (advance 4 141) state141_ok
        _ = state145 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block145 : mchunk 145 4 = 0x858c662b58ec6fc06513e3be8f41b992835e4afc039472ad371337beaa10cb83533117fd87606c8533484b8cc61759390ff01ddad8662734be2a75d06490b435c12704de312f8c1751057b626bcf9703432f7dc551f37f26e4caf46818ad8f3323a79d2ef909c2b7a45d79a8bbfd17a61b45128516615f771ed4b99a6e53cc0849d6e592a18fe22bf2625d5e75503ecc8f011e900a6e14c382e4298c510522eaaa0ea631db5ba3e90810b6b09 := by
  change loop 4 145 (coeffs 145) = _
  calc
    loop 4 145 (coeffs 145) = loop 4 145 state145 :=
      congrArg (loop 4 145) state145_ok
    _ = 0x858c662b58ec6fc06513e3be8f41b992835e4afc039472ad371337beaa10cb83533117fd87606c8533484b8cc61759390ff01ddad8662734be2a75d06490b435c12704de312f8c1751057b626bcf9703432f7dc551f37f26e4caf46818ad8f3323a79d2ef909c2b7a45d79a8bbfd17a61b45128516615f771ed4b99a6e53cc0849d6e592a18fe22bf2625d5e75503ecc8f011e900a6e14c382e4298c510522eaaa0ea631db5ba3e90810b6b09 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state149 : List ℤ := eval% (coeffs 149)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state149_ok : coeffs 149 = state149 := by
  calc
    coeffs 149 = advance 4 145 (coeffs 145) :=
      (advance_coeffs 4 145).symm
    _ = state149 := by
      calc
        advance 4 145 (coeffs 145) = advance 4 145 state145 :=
          congrArg (advance 4 145) state145_ok
        _ = state149 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block149 : mchunk 149 4 = 0x3e6d9c0f074b94c68c9773ca4f4d8380d52befa2d4f0bdb23c773776a9ffe13faa528b143520efdbe6bf39204e03fc95f191e7237ae666291e6b5b690e102d4afac4fa5d53a8567765b53e5d1940b631fe32040280b7ae0c8ee73fe67200c7aded044abff3f82c4ec3632c568f8f81f9cc7496491f813c09aaaef6fc751490f95fb483f4a815eb7ac3e3d8edde0ddf29994feea8037d6bfc8dfe107f1177cde04016437289b168e65925 := by
  change loop 4 149 (coeffs 149) = _
  calc
    loop 4 149 (coeffs 149) = loop 4 149 state149 :=
      congrArg (loop 4 149) state149_ok
    _ = 0x3e6d9c0f074b94c68c9773ca4f4d8380d52befa2d4f0bdb23c773776a9ffe13faa528b143520efdbe6bf39204e03fc95f191e7237ae666291e6b5b690e102d4afac4fa5d53a8567765b53e5d1940b631fe32040280b7ae0c8ee73fe67200c7aded044abff3f82c4ec3632c568f8f81f9cc7496491f813c09aaaef6fc751490f95fb483f4a815eb7ac3e3d8edde0ddf29994feea8037d6bfc8dfe107f1177cde04016437289b168e65925 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state153 : List ℤ := eval% (coeffs 153)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state153_ok : coeffs 153 = state153 := by
  calc
    coeffs 153 = advance 4 149 (coeffs 149) :=
      (advance_coeffs 4 149).symm
    _ = state153 := by
      calc
        advance 4 149 (coeffs 149) = advance 4 149 state149 :=
          congrArg (advance 4 149) state149_ok
        _ = state153 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block153 : mchunk 153 4 = 0x2070847177bb6248750f064f9eba77d9e4ac0698ef2e8f91ab35629b14b62458cfe7dc1c5d8e78889b6b3f5a15581371322f4c5d7364999425e079ada049e2d8b8f28b21262dea029999d58c46ae082a100fdc8e551895a1f753460707877feeed6d596b1a6e60da93b3cc7d28c14dbd15f5f4a9e2b40bfcd9a23e3399871091797d23230dc016d4203500db6ec738bc376911557937eff5db0b2ee6f13c619f087241590a0717e := by
  change loop 4 153 (coeffs 153) = _
  calc
    loop 4 153 (coeffs 153) = loop 4 153 state153 :=
      congrArg (loop 4 153) state153_ok
    _ = 0x2070847177bb6248750f064f9eba77d9e4ac0698ef2e8f91ab35629b14b62458cfe7dc1c5d8e78889b6b3f5a15581371322f4c5d7364999425e079ada049e2d8b8f28b21262dea029999d58c46ae082a100fdc8e551895a1f753460707877feeed6d596b1a6e60da93b3cc7d28c14dbd15f5f4a9e2b40bfcd9a23e3399871091797d23230dc016d4203500db6ec738bc376911557937eff5db0b2ee6f13c619f087241590a0717e := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state157 : List ℤ := eval% (coeffs 157)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state157_ok : coeffs 157 = state157 := by
  calc
    coeffs 157 = advance 4 153 (coeffs 153) :=
      (advance_coeffs 4 153).symm
    _ = state157 := by
      calc
        advance 4 153 (coeffs 153) = advance 4 153 state153 :=
          congrArg (advance 4 153) state153_ok
        _ = state157 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block157 : mchunk 157 4 = 0x12af0780ba20c419b8ed5f60c6c672ccfbca533fb287fe249ccb53b1d898cc01dfc51ce89612eab0c46cc221bc8fad1f0d228bd9b270b7ed84479e7bf9adcd28c805add0f0f77369d477d08f140a538986f9f319ae518d7a85b9c30896972fbc708a3b1c19d92443b38dc897794cbda86196e63c89366c31285cbff103fdf5e38a8777fb78b17df6940cdedf9e7062d368a4dbf0aa6bb34ff6afc7a2a2ee62d13896bb577b := by
  change loop 4 157 (coeffs 157) = _
  calc
    loop 4 157 (coeffs 157) = loop 4 157 state157 :=
      congrArg (loop 4 157) state157_ok
    _ = 0x12af0780ba20c419b8ed5f60c6c672ccfbca533fb287fe249ccb53b1d898cc01dfc51ce89612eab0c46cc221bc8fad1f0d228bd9b270b7ed84479e7bf9adcd28c805add0f0f77369d477d08f140a538986f9f319ae518d7a85b9c30896972fbc708a3b1c19d92443b38dc897794cbda86196e63c89366c31285cbff103fdf5e38a8777fb78b17df6940cdedf9e7062d368a4dbf0aa6bb34ff6afc7a2a2ee62d13896bb577b := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state161 : List ℤ := eval% (coeffs 161)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state161_ok : coeffs 161 = state161 := by
  calc
    coeffs 161 = advance 4 157 (coeffs 157) :=
      (advance_coeffs 4 157).symm
    _ = state161 := by
      calc
        advance 4 157 (coeffs 157) = advance 4 157 state157 :=
          congrArg (advance 4 157) state157_ok
        _ = state161 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block161 : mchunk 161 4 = 0xbe50d3123a894d89795dfe6cc4b84188e6e1121fcd6eb14280ff23a53235a51092d66faaf8b7a2411d7793e00cf235080358cb3470790d10670827bc3960b25b3c0e08c1434359398cfef944460733e7919bf2e4ee80a88736213e34dc0dce99f622bbabdb489aa005a0aa3361e5c85bea7782f704a5229c68d15158c9334ff649085d0bdaa6b01c0b6568940df3eed709ca54e97d34c980a632c2a3537d2a46ee70 := by
  change loop 4 161 (coeffs 161) = _
  calc
    loop 4 161 (coeffs 161) = loop 4 161 state161 :=
      congrArg (loop 4 161) state161_ok
    _ = 0xbe50d3123a894d89795dfe6cc4b84188e6e1121fcd6eb14280ff23a53235a51092d66faaf8b7a2411d7793e00cf235080358cb3470790d10670827bc3960b25b3c0e08c1434359398cfef944460733e7919bf2e4ee80a88736213e34dc0dce99f622bbabdb489aa005a0aa3361e5c85bea7782f704a5229c68d15158c9334ff649085d0bdaa6b01c0b6568940df3eed709ca54e97d34c980a632c2a3537d2a46ee70 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state165 : List ℤ := eval% (coeffs 165)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state165_ok : coeffs 165 = state165 := by
  calc
    coeffs 165 = advance 4 161 (coeffs 161) :=
      (advance_coeffs 4 161).symm
    _ = state165 := by
      calc
        advance 4 161 (coeffs 161) = advance 4 161 state161 :=
          congrArg (advance 4 161) state161_ok
        _ = state165 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block165 : mchunk 165 4 = 0x859435a650de8d71995cac6a93ef866af7b1d3636b2c8896ed0aaca08823971f7eca7cc04d83cc8df30953c573e710ffb91f0a1c0c7d5c22981121264100f14f01637a496bdfb3d6b4c397a71fb1f36e44f6c583025b71e3c01039e9896f246dda44756d3b7da888602af900544100d18931d65e1c4b9cac27da2ac12a1f944c71d4e946e1a6809ef8cab2a94337b7c6b17cce3209bd299cbc9f60d2e16d39e := by
  change loop 4 165 (coeffs 165) = _
  calc
    loop 4 165 (coeffs 165) = loop 4 165 state165 :=
      congrArg (loop 4 165) state165_ok
    _ = 0x859435a650de8d71995cac6a93ef866af7b1d3636b2c8896ed0aaca08823971f7eca7cc04d83cc8df30953c573e710ffb91f0a1c0c7d5c22981121264100f14f01637a496bdfb3d6b4c397a71fb1f36e44f6c583025b71e3c01039e9896f246dda44756d3b7da888602af900544100d18931d65e1c4b9cac27da2ac12a1f944c71d4e946e1a6809ef8cab2a94337b7c6b17cce3209bd299cbc9f60d2e16d39e := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state169 : List ℤ := eval% (coeffs 169)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state169_ok : coeffs 169 = state169 := by
  calc
    coeffs 169 = advance 4 165 (coeffs 165) :=
      (advance_coeffs 4 165).symm
    _ = state169 := by
      calc
        advance 4 165 (coeffs 165) = advance 4 165 state165 :=
          congrArg (advance 4 165) state165_ok
        _ = state169 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block169 : mchunk 169 4 = 0x671bfce15dfc2145164bc4d5f1055953ef357d147c58f90464912973f9e914bb6babd974f09e8f056199e0030dee29006a1b2df4988637db721ac67a40e17df73f739432a593aaa8023689379fe0bca35632773a427e94b8330e51c83189766257d6b1366e251d6a92c8e55609cfbe65281bdb3271e59d4c030973cdf9d7206c04c528a7b1a6b6f55f4581a906904f59589d2010d790464acdf6411f1c := by
  change loop 4 169 (coeffs 169) = _
  calc
    loop 4 169 (coeffs 169) = loop 4 169 state169 :=
      congrArg (loop 4 169) state169_ok
    _ = 0x671bfce15dfc2145164bc4d5f1055953ef357d147c58f90464912973f9e914bb6babd974f09e8f056199e0030dee29006a1b2df4988637db721ac67a40e17df73f739432a593aaa8023689379fe0bca35632773a427e94b8330e51c83189766257d6b1366e251d6a92c8e55609cfbe65281bdb3271e59d4c030973cdf9d7206c04c528a7b1a6b6f55f4581a906904f59589d2010d790464acdf6411f1c := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state173 : List ℤ := eval% (coeffs 173)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state173_ok : coeffs 173 = state173 := by
  calc
    coeffs 173 = advance 4 169 (coeffs 169) :=
      (advance_coeffs 4 169).symm
    _ = state173 := by
      calc
        advance 4 169 (coeffs 169) = advance 4 169 state169 :=
          congrArg (advance 4 169) state169_ok
        _ = state173 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block173 : mchunk 173 4 = 0x5752d4af34b3ccf78ce354825feae5d0db65a1fcc6cb295485a53008a4fcfa637050feffa8ee4c0e6bd5d8c6eb56bb3a702cbe1a6e8b9cec3d77a7dfdbf2b86d1a72c8deb8720a3de579a22a5c7c9c80459c70ec7d1ac86f8cf81b34ffe542e680efcac14e6de8b48832a509c61de7a41b3a47024f555552e561fa20fa1c26f0572dae95ff358056705fde7bc62bfc13633a97e707a8977a3a432 := by
  change loop 4 173 (coeffs 173) = _
  calc
    loop 4 173 (coeffs 173) = loop 4 173 state173 :=
      congrArg (loop 4 173) state173_ok
    _ = 0x5752d4af34b3ccf78ce354825feae5d0db65a1fcc6cb295485a53008a4fcfa637050feffa8ee4c0e6bd5d8c6eb56bb3a702cbe1a6e8b9cec3d77a7dfdbf2b86d1a72c8deb8720a3de579a22a5c7c9c80459c70ec7d1ac86f8cf81b34ffe542e680efcac14e6de8b48832a509c61de7a41b3a47024f555552e561fa20fa1c26f0572dae95ff358056705fde7bc62bfc13633a97e707a8977a3a432 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state177 : List ℤ := eval% (coeffs 177)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state177_ok : coeffs 177 = state177 := by
  calc
    coeffs 177 = advance 4 173 (coeffs 173) :=
      (advance_coeffs 4 173).symm
    _ = state177 := by
      calc
        advance 4 173 (coeffs 173) = advance 4 173 state173 :=
          congrArg (advance 4 173) state173_ok
        _ = state177 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block177 : mchunk 177 4 = 0x50f56f3953179dce19cbad62278e85407f6ec7a68b92dcece1165616e8407027238654139731ceb7ada171f25271431d1590fc1f215c17c7fc44035459cdce3b84c2fdeec366ed9ef0e6ee18d8aff59d4cd57dfe5f8b1087c50a5b33cef3b294b6f80287b332b2579e1a190d673835acb621b60df23f1c5f4cb0b10368cbd6dbf8a1fa36ee10d613221176d1c210d31f6f9b9b29228cbcd6 := by
  change loop 4 177 (coeffs 177) = _
  calc
    loop 4 177 (coeffs 177) = loop 4 177 state177 :=
      congrArg (loop 4 177) state177_ok
    _ = 0x50f56f3953179dce19cbad62278e85407f6ec7a68b92dcece1165616e8407027238654139731ceb7ada171f25271431d1590fc1f215c17c7fc44035459cdce3b84c2fdeec366ed9ef0e6ee18d8aff59d4cd57dfe5f8b1087c50a5b33cef3b294b6f80287b332b2579e1a190d673835acb621b60df23f1c5f4cb0b10368cbd6dbf8a1fa36ee10d613221176d1c210d31f6f9b9b29228cbcd6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state181 : List ℤ := eval% (coeffs 181)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state181_ok : coeffs 181 = state181 := by
  calc
    coeffs 181 = advance 4 177 (coeffs 177) :=
      (advance_coeffs 4 177).symm
    _ = state181 := by
      calc
        advance 4 177 (coeffs 177) = advance 4 177 state177 :=
          congrArg (advance 4 177) state177_ok
        _ = state181 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block181 : mchunk 181 4 = 0x51fda3aa85f5d3befd3076304acbbd73e80b2f1f3045c4a11f3f2dbee4fab10e271284c6c2acde81fc70667c2b46365a1e5e83ebf2b0411fece747a26df9ee11f98378dc20bd42f01f21c7d5bd57964ef95d0b59c4d2ade11352cf7d120c6e83ee557775863f746a0d2ef0c1f67de15cc39d587dcc85ec8aca9358e5059e615914f323812a66ee9463be7d84934e0da4c230519edca := by
  change loop 4 181 (coeffs 181) = _
  calc
    loop 4 181 (coeffs 181) = loop 4 181 state181 :=
      congrArg (loop 4 181) state181_ok
    _ = 0x51fda3aa85f5d3befd3076304acbbd73e80b2f1f3045c4a11f3f2dbee4fab10e271284c6c2acde81fc70667c2b46365a1e5e83ebf2b0411fece747a26df9ee11f98378dc20bd42f01f21c7d5bd57964ef95d0b59c4d2ade11352cf7d120c6e83ee557775863f746a0d2ef0c1f67de15cc39d587dcc85ec8aca9358e5059e615914f323812a66ee9463be7d84934e0da4c230519edca := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state185 : List ℤ := eval% (coeffs 185)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state185_ok : coeffs 185 = state185 := by
  calc
    coeffs 185 = advance 4 181 (coeffs 181) :=
      (advance_coeffs 4 181).symm
    _ = state185 := by
      calc
        advance 4 181 (coeffs 181) = advance 4 181 state181 :=
          congrArg (advance 4 181) state181_ok
        _ = state185 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block185 : mchunk 185 4 = 0x5a85498f6e0ac3d76f80681b50c47a28781865d75ae805e090695be813ecc2cced7b637e55e161a2e5c1d1a249982fa5189750418539a4657c61fec44efc00092abad6a96a62c6276478f189727f0478b816f0a76849575431df0ea29658c1d9496a8de705217c25effa9d09b51243496127982ff9f49b618c36bbe33559e2c4710bb6ed32b347fbaad87647474a703b371136 := by
  change loop 4 185 (coeffs 185) = _
  calc
    loop 4 185 (coeffs 185) = loop 4 185 state185 :=
      congrArg (loop 4 185) state185_ok
    _ = 0x5a85498f6e0ac3d76f80681b50c47a28781865d75ae805e090695be813ecc2cced7b637e55e161a2e5c1d1a249982fa5189750418539a4657c61fec44efc00092abad6a96a62c6276478f189727f0478b816f0a76849575431df0ea29658c1d9496a8de705217c25effa9d09b51243496127982ff9f49b618c36bbe33559e2c4710bb6ed32b347fbaad87647474a703b371136 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state189 : List ℤ := eval% (coeffs 189)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state189_ok : coeffs 189 = state189 := by
  calc
    coeffs 189 = advance 4 185 (coeffs 185) :=
      (advance_coeffs 4 185).symm
    _ = state189 := by
      calc
        advance 4 185 (coeffs 185) = advance 4 185 state185 :=
          congrArg (advance 4 185) state185_ok
        _ = state189 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block189 : mchunk 189 4 = 0x6cbbc31ff25de52483bc2abebe9d9c6f40a31ace678120779d3d3e4a768c75bdcb669b5b23de1120d6a1eaa2c3cdc7256e76080e67522e89ed3e961d2ba8912174a8911f771cc571d356e346ec5d90abeb8719dab0b875c581b288b92125f57b8d978c2efe7d6d4646544d68c79a4bf8de1edab68eeefab24aa9c89e452b12910b280b76cd6876834d67dee2de250778c := by
  change loop 4 189 (coeffs 189) = _
  calc
    loop 4 189 (coeffs 189) = loop 4 189 state189 :=
      congrArg (loop 4 189) state189_ok
    _ = 0x6cbbc31ff25de52483bc2abebe9d9c6f40a31ace678120779d3d3e4a768c75bdcb669b5b23de1120d6a1eaa2c3cdc7256e76080e67522e89ed3e961d2ba8912174a8911f771cc571d356e346ec5d90abeb8719dab0b875c581b288b92125f57b8d978c2efe7d6d4646544d68c79a4bf8de1edab68eeefab24aa9c89e452b12910b280b76cd6876834d67dee2de250778c := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state193 : List ℤ := eval% (coeffs 193)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state193_ok : coeffs 193 = state193 := by
  calc
    coeffs 193 = advance 4 189 (coeffs 189) :=
      (advance_coeffs 4 189).symm
    _ = state193 := by
      calc
        advance 4 189 (coeffs 189) = advance 4 189 state189 :=
          congrArg (advance 4 189) state189_ok
        _ = state193 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block193 : mchunk 193 4 = 0x8dd71bdc11568bcd6258664dcf737dfa6b44f8a83945683a01f6fe6d64df6c8f7c1efc215c3e65e9957105678fe7538d082f812a2be37c939c8525ebbe60aa6621235dc4ecfaa09fbd8cb29d9d80f1e35a73299e5da6a91849548c8f2789c0985c57385ff15a5d01c56c082488b07a2ea6a613c7c92a292030000551295ac5dae2698eba7548b9a17238222fdb42 := by
  change loop 4 193 (coeffs 193) = _
  calc
    loop 4 193 (coeffs 193) = loop 4 193 state193 :=
      congrArg (loop 4 193) state193_ok
    _ = 0x8dd71bdc11568bcd6258664dcf737dfa6b44f8a83945683a01f6fe6d64df6c8f7c1efc215c3e65e9957105678fe7538d082f812a2be37c939c8525ebbe60aa6621235dc4ecfaa09fbd8cb29d9d80f1e35a73299e5da6a91849548c8f2789c0985c57385ff15a5d01c56c082488b07a2ea6a613c7c92a292030000551295ac5dae2698eba7548b9a17238222fdb42 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state197 : List ℤ := eval% (coeffs 197)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state197_ok : coeffs 197 = state197 := by
  calc
    coeffs 197 = advance 4 193 (coeffs 193) :=
      (advance_coeffs 4 193).symm
    _ = state197 := by
      calc
        advance 4 193 (coeffs 193) = advance 4 193 state193 :=
          congrArg (advance 4 193) state193_ok
        _ = state197 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block197 : mchunk 197 4 = 0xc8937f77775d2f0ca350c8db9e3c4d29c7ad5e61dbaef8dd0ba10ce0a9ee0bb2b3877b56ed8ce5ec26e93870c9da9b152c9980965e1e80097b12546e85733528d40d24564289ceae8f20f6b81bccfe24a8cae497bf5bb70de01a04b37263c760f85bbba87462341aeac579db1c2cda17bd6b962553ffeb578707495c2e6206242f34fe0129fdc6529718ffd := by
  change loop 4 197 (coeffs 197) = _
  calc
    loop 4 197 (coeffs 197) = loop 4 197 state197 :=
      congrArg (loop 4 197) state197_ok
    _ = 0xc8937f77775d2f0ca350c8db9e3c4d29c7ad5e61dbaef8dd0ba10ce0a9ee0bb2b3877b56ed8ce5ec26e93870c9da9b152c9980965e1e80097b12546e85733528d40d24564289ceae8f20f6b81bccfe24a8cae497bf5bb70de01a04b37263c760f85bbba87462341aeac579db1c2cda17bd6b962553ffeb578707495c2e6206242f34fe0129fdc6529718ffd := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state201 : List ℤ := eval% (coeffs 201)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state201_ok : coeffs 201 = state201 := by
  calc
    coeffs 201 = advance 4 197 (coeffs 197) :=
      (advance_coeffs 4 197).symm
    _ = state201 := by
      calc
        advance 4 197 (coeffs 197) = advance 4 197 state197 :=
          congrArg (advance 4 197) state197_ok
        _ = state201 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block201 : mchunk 201 4 = 0x132f14cf6ba3ef47574f42329e074160863e31ebb28f2989108d94dd870dc55fb2a3e541db70a9d1eabac1827c46028afabfba0e2905431793b0061c7774a8f109947a070466a403f3e52f29c8d665088d933ee0f59236592afded53d523ef071f43cd138a2d9348fd74e828ad33d84bc6edd7f4c144512253fe1b6b6e9db5852988c12c0ec290338ab := by
  change loop 4 201 (coeffs 201) = _
  calc
    loop 4 201 (coeffs 201) = loop 4 201 state201 :=
      congrArg (loop 4 201) state201_ok
    _ = 0x132f14cf6ba3ef47574f42329e074160863e31ebb28f2989108d94dd870dc55fb2a3e541db70a9d1eabac1827c46028afabfba0e2905431793b0061c7774a8f109947a070466a403f3e52f29c8d665088d933ee0f59236592afded53d523ef071f43cd138a2d9348fd74e828ad33d84bc6edd7f4c144512253fe1b6b6e9db5852988c12c0ec290338ab := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state205 : List ℤ := eval% (coeffs 205)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state205_ok : coeffs 205 = state205 := by
  calc
    coeffs 205 = advance 4 201 (coeffs 201) :=
      (advance_coeffs 4 201).symm
    _ = state205 := by
      calc
        advance 4 201 (coeffs 201) = advance 4 201 state201 :=
          congrArg (advance 4 201) state201_ok
        _ = state205 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block205 : mchunk 205 4 = 0x1fb7a93274806a4d113bbc30ccb63bff98e280db0dc62bbe3f8a8bfdde9718a173c31bfcc18295b2edb81e4b6a68fcc6dd91d56b69a1131e6a2759c4ebc0894fd8d64bda8da9e3912f71eb8b707d9d624f6f24f5b073b45e2f3635f3eec71941c6f7fc9cf8a41576a0325867e8118b46b411791bc9e0c901c4f0b454b09cd368aa79a15c7dceb1 := by
  change loop 4 205 (coeffs 205) = _
  calc
    loop 4 205 (coeffs 205) = loop 4 205 state205 :=
      congrArg (loop 4 205) state205_ok
    _ = 0x1fb7a93274806a4d113bbc30ccb63bff98e280db0dc62bbe3f8a8bfdde9718a173c31bfcc18295b2edb81e4b6a68fcc6dd91d56b69a1131e6a2759c4ebc0894fd8d64bda8da9e3912f71eb8b707d9d624f6f24f5b073b45e2f3635f3eec71941c6f7fc9cf8a41576a0325867e8118b46b411791bc9e0c901c4f0b454b09cd368aa79a15c7dceb1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state209 : List ℤ := eval% (coeffs 209)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state209_ok : coeffs 209 = state209 := by
  calc
    coeffs 209 = advance 4 205 (coeffs 205) :=
      (advance_coeffs 4 205).symm
    _ = state209 := by
      calc
        advance 4 205 (coeffs 205) = advance 4 205 state205 :=
          congrArg (advance 4 205) state205_ok
        _ = state209 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block209 : mchunk 209 4 = 0x3890e15675e532e462557c52153d9d0bdec84416804a608aa9db409feb9e22248c944bca46aaf0faaf36aa6ac0855691346ea04f4948835a7823cdc7089ac30e3a79030dd8f19954116425c523425cd5fe0e7ae1572884f5f782afd97009f2dd3472ddd3c2c0eb67999e3511dab50e4ff618c40a13a9a5442973514ee23da67bece95d253 := by
  change loop 4 209 (coeffs 209) = _
  calc
    loop 4 209 (coeffs 209) = loop 4 209 state209 :=
      congrArg (loop 4 209) state209_ok
    _ = 0x3890e15675e532e462557c52153d9d0bdec84416804a608aa9db409feb9e22248c944bca46aaf0faaf36aa6ac0855691346ea04f4948835a7823cdc7089ac30e3a79030dd8f19954116425c523425cd5fe0e7ae1572884f5f782afd97009f2dd3472ddd3c2c0eb67999e3511dab50e4ff618c40a13a9a5442973514ee23da67bece95d253 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state213 : List ℤ := eval% (coeffs 213)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state213_ok : coeffs 213 = state213 := by
  calc
    coeffs 213 = advance 4 209 (coeffs 209) :=
      (advance_coeffs 4 209).symm
    _ = state213 := by
      calc
        advance 4 209 (coeffs 209) = advance 4 209 state209 :=
          congrArg (advance 4 209) state209_ok
        _ = state213 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block213 : mchunk 213 4 = 0x6ca799d26ff65dc3c775328ab7f30f5c835b073c7a318827ce808aa4be82440aa8a8a26a1c5f8c99bec0245a77f26298553fe553d772c40531125f4fc874196dda5e68394db42b517505a3c98aa7be62f450b1bc33e6e06efc4a2dd5b71ea4c891d07f64258941c8f615ae84da1b8bf0d20b1cafaf3f19dfef8e1e0a2c3bf9a171ac := by
  change loop 4 213 (coeffs 213) = _
  calc
    loop 4 213 (coeffs 213) = loop 4 213 state213 :=
      congrArg (loop 4 213) state213_ok
    _ = 0x6ca799d26ff65dc3c775328ab7f30f5c835b073c7a318827ce808aa4be82440aa8a8a26a1c5f8c99bec0245a77f26298553fe553d772c40531125f4fc874196dda5e68394db42b517505a3c98aa7be62f450b1bc33e6e06efc4a2dd5b71ea4c891d07f64258941c8f615ae84da1b8bf0d20b1cafaf3f19dfef8e1e0a2c3bf9a171ac := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state217 : List ℤ := eval% (coeffs 217)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state217_ok : coeffs 217 = state217 := by
  calc
    coeffs 217 = advance 4 213 (coeffs 213) :=
      (advance_coeffs 4 213).symm
    _ = state217 := by
      calc
        advance 4 213 (coeffs 213) = advance 4 213 state213 :=
          congrArg (advance 4 213) state213_ok
        _ = state217 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block217 : mchunk 217 4 = 0xe0766478eb0c28d567796b1ace79b64709ed9a91cbb366e57e2c4b09aa11a5793e97c0f8fba49c107976a096d6ade15894a838dd8d20c57c14071fbff1a2f06914e2f81f5e39bdbb7281ce619a54857a95c3802269e60f2a690949f9d6e154dfff959eb472d225651f027ed1b7a6e7e0f80c6fb8d6059fd30cf10a76b1e2c37 := by
  change loop 4 217 (coeffs 217) = _
  calc
    loop 4 217 (coeffs 217) = loop 4 217 state217 :=
      congrArg (loop 4 217) state217_ok
    _ = 0xe0766478eb0c28d567796b1ace79b64709ed9a91cbb366e57e2c4b09aa11a5793e97c0f8fba49c107976a096d6ade15894a838dd8d20c57c14071fbff1a2f06914e2f81f5e39bdbb7281ce619a54857a95c3802269e60f2a690949f9d6e154dfff959eb472d225651f027ed1b7a6e7e0f80c6fb8d6059fd30cf10a76b1e2c37 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state221 : List ℤ := eval% (coeffs 221)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state221_ok : coeffs 221 = state221 := by
  calc
    coeffs 221 = advance 4 217 (coeffs 217) :=
      (advance_coeffs 4 217).symm
    _ = state221 := by
      calc
        advance 4 217 (coeffs 217) = advance 4 217 state217 :=
          congrArg (advance 4 217) state217_ok
        _ = state221 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block221 : mchunk 221 4 = 0x1f2002d0e560661649995d6b662adadc8cd82e90cf928bbf7d82105a33bbb9328fd202d9feccded406b1385ca2657e51375542f5d013364356d57ff904f146d91a11e512c932186bab1a31be15577a9a609bd740ccb6d323beaa1314803617aa647844488a5864e0250c87958f40f5b7571ac2579d7437637b77219e100 := by
  change loop 4 221 (coeffs 221) = _
  calc
    loop 4 221 (coeffs 221) = loop 4 221 state221 :=
      congrArg (loop 4 221) state221_ok
    _ = 0x1f2002d0e560661649995d6b662adadc8cd82e90cf928bbf7d82105a33bbb9328fd202d9feccded406b1385ca2657e51375542f5d013364356d57ff904f146d91a11e512c932186bab1a31be15577a9a609bd740ccb6d323beaa1314803617aa647844488a5864e0250c87958f40f5b7571ac2579d7437637b77219e100 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state225 : List ℤ := eval% (coeffs 225)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state225_ok : coeffs 225 = state225 := by
  calc
    coeffs 225 = advance 4 221 (coeffs 221) :=
      (advance_coeffs 4 221).symm
    _ = state225 := by
      calc
        advance 4 221 (coeffs 221) = advance 4 221 state221 :=
          congrArg (advance 4 221) state221_ok
        _ = state225 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block225 : mchunk 225 4 = 0x4a10049613a03cb41462137c9a68a2c7bd459b1eb82f25ced80a226c58f6847a85dcd48fcd7d66177ec05a2686ddf6bcdcf6cfa2d5f00186bdb7ad18005d2c289ce17c3d217813f7e0f64c740a5a51b15e76378f826b15a79711782aee5deedcf3b87615578571e77226ffbe453bf99c3c4ff4e9ceada014480dee := by
  change loop 4 225 (coeffs 225) = _
  calc
    loop 4 225 (coeffs 225) = loop 4 225 state225 :=
      congrArg (loop 4 225) state225_ok
    _ = 0x4a10049613a03cb41462137c9a68a2c7bd459b1eb82f25ced80a226c58f6847a85dcd48fcd7d66177ec05a2686ddf6bcdcf6cfa2d5f00186bdb7ad18005d2c289ce17c3d217813f7e0f64c740a5a51b15e76378f826b15a79711782aee5deedcf3b87615578571e77226ffbe453bf99c3c4ff4e9ceada014480dee := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state229 : List ℤ := eval% (coeffs 229)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state229_ok : coeffs 229 = state229 := by
  calc
    coeffs 229 = advance 4 225 (coeffs 225) :=
      (advance_coeffs 4 225).symm
    _ = state229 := by
      calc
        advance 4 225 (coeffs 225) = advance 4 225 state225 :=
          congrArg (advance 4 225) state225_ok
        _ = state229 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block229 : mchunk 229 4 = 0xbcc40700c8b80deaf9d35fe67bb56a6e0f214150b8e73352a4efc96cacac8f650902a05a63616c0400e13314d3dc70f5b6ff49333f24bb17f6e24ba98dfd218709abc78b795a7a1ebfb0ecfa33373d0b48228b9b27e35cc132ee4409362ff215c52266fe1de96e687836803a26920233a1ca4eb80d407afff := by
  change loop 4 229 (coeffs 229) = _
  calc
    loop 4 229 (coeffs 229) = loop 4 229 state229 :=
      congrArg (loop 4 229) state229_ok
    _ = 0xbcc40700c8b80deaf9d35fe67bb56a6e0f214150b8e73352a4efc96cacac8f650902a05a63616c0400e13314d3dc70f5b6ff49333f24bb17f6e24ba98dfd218709abc78b795a7a1ebfb0ecfa33373d0b48228b9b27e35cc132ee4409362ff215c52266fe1de96e687836803a26920233a1ca4eb80d407afff := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state233 : List ℤ := eval% (coeffs 233)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state233_ok : coeffs 233 = state233 := by
  calc
    coeffs 233 = advance 4 229 (coeffs 229) :=
      (advance_coeffs 4 229).symm
    _ = state233 := by
      calc
        advance 4 229 (coeffs 229) = advance 4 229 state229 :=
          congrArg (advance 4 229) state229_ok
        _ = state233 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block233 : mchunk 233 4 = 0x202adbe0aeedd7a706eafade45dde6f52c466af7403e6a2c0c2af8bfab86f35633294c95ece38ca723fa201a666b7277d074e3d8bfd6ab65e6e095d80e6d9d050c5816e0712a3f63ade8363f5be66d879cefde6ea40737a9e5ad67875db0a55a5ccd3c7dc3ced77ca7022777065fdbe33c78450827834 := by
  change loop 4 233 (coeffs 233) = _
  calc
    loop 4 233 (coeffs 233) = loop 4 233 state233 :=
      congrArg (loop 4 233) state233_ok
    _ = 0x202adbe0aeedd7a706eafade45dde6f52c466af7403e6a2c0c2af8bfab86f35633294c95ece38ca723fa201a666b7277d074e3d8bfd6ab65e6e095d80e6d9d050c5816e0712a3f63ade8363f5be66d879cefde6ea40737a9e5ad67875db0a55a5ccd3c7dc3ced77ca7022777065fdbe33c78450827834 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state237 : List ℤ := eval% (coeffs 237)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state237_ok : coeffs 237 = state237 := by
  calc
    coeffs 237 = advance 4 233 (coeffs 233) :=
      (advance_coeffs 4 233).symm
    _ = state237 := by
      calc
        advance 4 233 (coeffs 233) = advance 4 233 state233 :=
          congrArg (advance 4 233) state233_ok
        _ = state237 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block237 : mchunk 237 4 = 0x5db5fc7df53d755cf104dc62181fa7aae6cd7b157c1bcff3355b9614dea84304dffecbfb674c3f0721789bd99c2ac94b684fffdcbc4d6e94fe90dc60df49ea81ca4a042ce1f14d87d978379556427daa3a43d88da84844032a615180208c024c52c30cfd5d4b45f50273722420c73a5e3f399390 := by
  change loop 4 237 (coeffs 237) = _
  calc
    loop 4 237 (coeffs 237) = loop 4 237 state237 :=
      congrArg (loop 4 237) state237_ok
    _ = 0x5db5fc7df53d755cf104dc62181fa7aae6cd7b157c1bcff3355b9614dea84304dffecbfb674c3f0721789bd99c2ac94b684fffdcbc4d6e94fe90dc60df49ea81ca4a042ce1f14d87d978379556427daa3a43d88da84844032a615180208c024c52c30cfd5d4b45f50273722420c73a5e3f399390 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state241 : List ℤ := eval% (coeffs 241)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state241_ok : coeffs 241 = state241 := by
  calc
    coeffs 241 = advance 4 237 (coeffs 237) :=
      (advance_coeffs 4 237).symm
    _ = state241 := by
      calc
        advance 4 237 (coeffs 237) = advance 4 237 state237 :=
          congrArg (advance 4 237) state237_ok
        _ = state241 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block241 : mchunk 241 4 = 0x1235996c48a5c4459ce08875fffe551e1e00e9e9a58384dbf4837e532e284046ff84f2e5b56711c75f2173df99d265b0d5998431629b6008eda020f0de0ddb93792b32fa49076fe61b0b5aa041f02b961a2ccf60f8ecfdde9a9991ecec6ffe7f42e292f3868d8f60e5d1c67deab89502cfc7 := by
  change loop 4 241 (coeffs 241) = _
  calc
    loop 4 241 (coeffs 241) = loop 4 241 state241 :=
      congrArg (loop 4 241) state241_ok
    _ = 0x1235996c48a5c4459ce08875fffe551e1e00e9e9a58384dbf4837e532e284046ff84f2e5b56711c75f2173df99d265b0d5998431629b6008eda020f0de0ddb93792b32fa49076fe61b0b5aa041f02b961a2ccf60f8ecfdde9a9991ecec6ffe7f42e292f3868d8f60e5d1c67deab89502cfc7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state245 : List ℤ := eval% (coeffs 245)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state245_ok : coeffs 245 = state245 := by
  calc
    coeffs 245 = advance 4 241 (coeffs 241) :=
      (advance_coeffs 4 241).symm
    _ = state245 := by
      calc
        advance 4 241 (coeffs 241) = advance 4 241 state241 :=
          congrArg (advance 4 241) state241_ok
        _ = state245 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block245 : mchunk 245 4 = 0x3c59a43539fe74f7d550c5057dad094871721e1961cf7c15744a5ee5ee823dcbb1fc126388275c4bd27ba564e5d4dc4512d7e550777703d31a6627760f8a488576965417ec36c4a00000732a5f7936e4c8cb1d18745692b46fbd990b19227756582cd1bdc4adc6051982b083a371520 := by
  change loop 4 245 (coeffs 245) = _
  calc
    loop 4 245 (coeffs 245) = loop 4 245 state245 :=
      congrArg (loop 4 245) state245_ok
    _ = 0x3c59a43539fe74f7d550c5057dad094871721e1961cf7c15744a5ee5ee823dcbb1fc126388275c4bd27ba564e5d4dc4512d7e550777703d31a6627760f8a488576965417ec36c4a00000732a5f7936e4c8cb1d18745692b46fbd990b19227756582cd1bdc4adc6051982b083a371520 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state249 : List ℤ := eval% (coeffs 249)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state249_ok : coeffs 249 = state249 := by
  calc
    coeffs 249 = advance 4 245 (coeffs 245) :=
      (advance_coeffs 4 245).symm
    _ = state249 := by
      calc
        advance 4 245 (coeffs 245) = advance 4 245 state245 :=
          congrArg (advance 4 245) state245_ok
        _ = state249 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block249 : mchunk 249 4 = 0xd4fb8ef62082de4d969ea2abf3af8a15e78135d13dd77954bbfa331c00169f67851362a6a5a19cde4cf3ebef39071419b1385fff5257ee3dec533093a17c4b56fa139341d48cad50c970c8302f9f482dc0552bc14c4c92fb2211d3bc559df6420f315b8ca11b6543b8deb24fa5 := by
  change loop 4 249 (coeffs 249) = _
  calc
    loop 4 249 (coeffs 249) = loop 4 249 state249 :=
      congrArg (loop 4 249) state249_ok
    _ = 0xd4fb8ef62082de4d969ea2abf3af8a15e78135d13dd77954bbfa331c00169f67851362a6a5a19cde4cf3ebef39071419b1385fff5257ee3dec533093a17c4b56fa139341d48cad50c970c8302f9f482dc0552bc14c4c92fb2211d3bc559df6420f315b8ca11b6543b8deb24fa5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state253 : List ℤ := eval% (coeffs 253)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state253_ok : coeffs 253 = state253 := by
  calc
    coeffs 253 = advance 4 249 (coeffs 249) :=
      (advance_coeffs 4 249).symm
    _ = state253 := by
      calc
        advance 4 249 (coeffs 249) = advance 4 249 state249 :=
          congrArg (advance 4 249) state249_ok
        _ = state253 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block253 : mchunk 253 4 = 0x31f86363ddf07047b66034c16dc441a5a4251f4bd11bcdf62fc121c6497d7673406661d38a19624532e07ad88e84d31099ff3d341abe81d163a26150e71c423c357602ea837da3bc8aa752f4672b5d4d6187c475f9260748e8b1d623bf650a80bb06c7fec06c668c844ee7 := by
  change loop 4 253 (coeffs 253) = _
  calc
    loop 4 253 (coeffs 253) = loop 4 253 state253 :=
      congrArg (loop 4 253) state253_ok
    _ = 0x31f86363ddf07047b66034c16dc441a5a4251f4bd11bcdf62fc121c6497d7673406661d38a19624532e07ad88e84d31099ff3d341abe81d163a26150e71c423c357602ea837da3bc8aa752f4672b5d4d6187c475f9260748e8b1d623bf650a80bb06c7fec06c668c844ee7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state257 : List ℤ := eval% (coeffs 257)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state257_ok : coeffs 257 = state257 := by
  calc
    coeffs 257 = advance 4 253 (coeffs 253) :=
      (advance_coeffs 4 253).symm
    _ = state257 := by
      calc
        advance 4 253 (coeffs 253) = advance 4 253 state253 :=
          congrArg (advance 4 253) state253_ok
        _ = state257 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block257 : mchunk 257 4 = 0xc754bb7655d88e8b7e42d97758cb94dfc262642047088c8a9d9d5483040507643f3417ccc6e549059c84384ce97e51dd3a291eb5e1d69f4dd4fb96d1e2a475dd401d07d10bc78fce9c0c8821f0b310ee3515dde0bffd785e72bc8986131dfad62487b047bc89b82af := by
  change loop 4 257 (coeffs 257) = _
  calc
    loop 4 257 (coeffs 257) = loop 4 257 state257 :=
      congrArg (loop 4 257) state257_ok
    _ = 0xc754bb7655d88e8b7e42d97758cb94dfc262642047088c8a9d9d5483040507643f3417ccc6e549059c84384ce97e51dd3a291eb5e1d69f4dd4fb96d1e2a475dd401d07d10bc78fce9c0c8821f0b310ee3515dde0bffd785e72bc8986131dfad62487b047bc89b82af := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state261 : List ℤ := eval% (coeffs 261)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state261_ok : coeffs 261 = state261 := by
  calc
    coeffs 261 = advance 4 257 (coeffs 257) :=
      (advance_coeffs 4 257).symm
    _ = state261 := by
      calc
        advance 4 257 (coeffs 257) = advance 4 257 state257 :=
          congrArg (advance 4 257) state257_ok
        _ = state261 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block261 : mchunk 261 4 = 0x34c139b6d2e8339717da53a26512e4bd686bc6b701f001d7a8986fff106c06867f8a70fd05096f52774fb77a3cdcf7a369b8ece610b4eac55e02fea73d7cf618551cb4191c7a3f6db637f522d2427d5845689c017d968f4c5faab3652552e00e3e7e3968500aa := by
  change loop 4 261 (coeffs 261) = _
  calc
    loop 4 261 (coeffs 261) = loop 4 261 state261 :=
      congrArg (loop 4 261) state261_ok
    _ = 0x34c139b6d2e8339717da53a26512e4bd686bc6b701f001d7a8986fff106c06867f8a70fd05096f52774fb77a3cdcf7a369b8ece610b4eac55e02fea73d7cf618551cb4191c7a3f6db637f522d2427d5845689c017d968f4c5faab3652552e00e3e7e3968500aa := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state265 : List ℤ := eval% (coeffs 265)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state265_ok : coeffs 265 = state265 := by
  calc
    coeffs 265 = advance 4 261 (coeffs 261) :=
      (advance_coeffs 4 261).symm
    _ = state265 := by
      calc
        advance 4 261 (coeffs 261) = advance 4 261 state261 :=
          congrArg (advance 4 261) state261_ok
        _ = state265 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block265 : mchunk 265 4 = 0xecea7f3e30ec17ef55946fbeb665aa915561416a5413d30be9fc0d6e1c42e571915e95e1cb70ee87c5c0e6e2744b4370af0c1cb4160610685db7e3cbdac789d47e439ecad85b665683cfb570fdc606ff3f242cd7ce79e9592031938d1f6e8190dd44e001 := by
  change loop 4 265 (coeffs 265) = _
  calc
    loop 4 265 (coeffs 265) = loop 4 265 state265 :=
      congrArg (loop 4 265) state265_ok
    _ = 0xecea7f3e30ec17ef55946fbeb665aa915561416a5413d30be9fc0d6e1c42e571915e95e1cb70ee87c5c0e6e2744b4370af0c1cb4160610685db7e3cbdac789d47e439ecad85b665683cfb570fdc606ff3f242cd7ce79e9592031938d1f6e8190dd44e001 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state269 : List ℤ := eval% (coeffs 269)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state269_ok : coeffs 269 = state269 := by
  calc
    coeffs 269 = advance 4 265 (coeffs 265) :=
      (advance_coeffs 4 265).symm
    _ = state269 := by
      calc
        advance 4 265 (coeffs 265) = advance 4 265 state265 :=
          congrArg (advance 4 265) state265_ok
        _ = state269 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block269 : mchunk 269 4 = 0x46751a5e068dcd05fe652cfec85b7b60c7caf4e45c26e2e1869ca848d485095a0f14b2b14f57e0d82ffef2b0bdcd839f0e35d5430fc84e62e3b1fefd458c6039c45c9b1824ecc87e5eba5c5a3b6bad1f660a74b7884a7b0d3dd51185716854027c69 := by
  change loop 4 269 (coeffs 269) = _
  calc
    loop 4 269 (coeffs 269) = loop 4 269 state269 :=
      congrArg (loop 4 269) state269_ok
    _ = 0x46751a5e068dcd05fe652cfec85b7b60c7caf4e45c26e2e1869ca848d485095a0f14b2b14f57e0d82ffef2b0bdcd839f0e35d5430fc84e62e3b1fefd458c6039c45c9b1824ecc87e5eba5c5a3b6bad1f660a74b7884a7b0d3dd51185716854027c69 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state273 : List ℤ := eval% (coeffs 273)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state273_ok : coeffs 273 = state273 := by
  calc
    coeffs 273 = advance 4 269 (coeffs 269) :=
      (advance_coeffs 4 269).symm
    _ = state273 := by
      calc
        advance 4 269 (coeffs 269) = advance 4 269 state269 :=
          congrArg (advance 4 269) state269_ok
        _ = state273 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block273 : mchunk 273 4 = 0x162e6575b02713d322fcfcea3c36ecc19bed0a087ae3aec718e08073bd0d7437bd995b98322bd60ee9479b6b10f5cd30667bd5bc94eedcd0b7e57079b52ce8ea2e714dd3a130a87794c4ca8195c737f23c50b3ff823db45894f8a24b4fbe03a0 := by
  change loop 4 273 (coeffs 273) = _
  calc
    loop 4 273 (coeffs 273) = loop 4 273 state273 :=
      congrArg (loop 4 273) state273_ok
    _ = 0x162e6575b02713d322fcfcea3c36ecc19bed0a087ae3aec718e08073bd0d7437bd995b98322bd60ee9479b6b10f5cd30667bd5bc94eedcd0b7e57079b52ce8ea2e714dd3a130a87794c4ca8195c737f23c50b3ff823db45894f8a24b4fbe03a0 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state277 : List ℤ := eval% (coeffs 277)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state277_ok : coeffs 277 = state277 := by
  calc
    coeffs 277 = advance 4 273 (coeffs 273) :=
      (advance_coeffs 4 273).symm
    _ = state277 := by
      calc
        advance 4 273 (coeffs 273) = advance 4 273 state273 :=
          congrArg (advance 4 273) state273_ok
        _ = state277 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block277 : mchunk 277 4 = 0x762bac2b11afb193c8d086e6169fa9f5b1bd7dd13b155002381c5d2abfcfa498a5b58106b0cdb3476c7127197aaea858d51c162ed1caa051e20c64cd4b084b41c7a8f6019e3fb9e102693d1493d8907bcee9d5e78742ef5a7acb1fcc35f := by
  change loop 4 277 (coeffs 277) = _
  calc
    loop 4 277 (coeffs 277) = loop 4 277 state277 :=
      congrArg (loop 4 277) state277_ok
    _ = 0x762bac2b11afb193c8d086e6169fa9f5b1bd7dd13b155002381c5d2abfcfa498a5b58106b0cdb3476c7127197aaea858d51c162ed1caa051e20c64cd4b084b41c7a8f6019e3fb9e102693d1493d8907bcee9d5e78742ef5a7acb1fcc35f := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state281 : List ℤ := eval% (coeffs 281)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state281_ok : coeffs 281 = state281 := by
  calc
    coeffs 281 = advance 4 277 (coeffs 277) :=
      (advance_coeffs 4 277).symm
    _ = state281 := by
      calc
        advance 4 277 (coeffs 277) = advance 4 277 state277 :=
          congrArg (advance 4 277) state277_ok
        _ = state281 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block281 : mchunk 281 4 = 0x29948d12e8c3cc58f25a9b7c93f3a02f1120a8b22667d1fa953b9c3a248ef668a9313183e39f9a65f3501484fb414e9c355670feb193a38c92fedfc5290760e038ead0c472040d73e3800d04e4425dca31d75bc8e42f1ca703da212 := by
  change loop 4 281 (coeffs 281) = _
  calc
    loop 4 281 (coeffs 281) = loop 4 281 state281 :=
      congrArg (loop 4 281) state281_ok
    _ = 0x29948d12e8c3cc58f25a9b7c93f3a02f1120a8b22667d1fa953b9c3a248ef668a9313183e39f9a65f3501484fb414e9c355670feb193a38c92fedfc5290760e038ead0c472040d73e3800d04e4425dca31d75bc8e42f1ca703da212 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state285 : List ℤ := eval% (coeffs 285)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state285_ok : coeffs 285 = state285 := by
  calc
    coeffs 285 = advance 4 281 (coeffs 281) :=
      (advance_coeffs 4 281).symm
    _ = state285 := by
      calc
        advance 4 281 (coeffs 281) = advance 4 281 state281 :=
          congrArg (advance 4 281) state281_ok
        _ = state285 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block285 : mchunk 285 4 = 0xf72c1900d906a017a368d17774e8a4fe244914b7ec35e2dd56a0a3ffe6b6452bef96f8c14e16bddef1dd75f828902a7ef8d7302207c217632ac21333afda5e8ed8812953e80d2a4c00d788d6138b8edf3c3dd38cf8d24013d3 := by
  change loop 4 285 (coeffs 285) = _
  calc
    loop 4 285 (coeffs 285) = loop 4 285 state285 :=
      congrArg (loop 4 285) state285_ok
    _ = 0xf72c1900d906a017a368d17774e8a4fe244914b7ec35e2dd56a0a3ffe6b6452bef96f8c14e16bddef1dd75f828902a7ef8d7302207c217632ac21333afda5e8ed8812953e80d2a4c00d788d6138b8edf3c3dd38cf8d24013d3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state289 : List ℤ := eval% (coeffs 289)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state289_ok : coeffs 289 = state289 := by
  calc
    coeffs 289 = advance 4 285 (coeffs 285) :=
      (advance_coeffs 4 285).symm
    _ = state289 := by
      calc
        advance 4 285 (coeffs 285) = advance 4 285 state285 :=
          congrArg (advance 4 285) state285_ok
        _ = state289 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block289 : mchunk 289 4 = 0x60e293bb08074e9abc25a1dafdebe8fb4cc13a48bb901fe845b6d19f02ed2b246eca116811a85c02e525990aca54d7d4319da99bfcfe650d1f2058dc9a3084455e3c503360bb947afaaccfc8a5d989ead2a00d74d14e64 := by
  change loop 4 289 (coeffs 289) = _
  calc
    loop 4 289 (coeffs 289) = loop 4 289 state289 :=
      congrArg (loop 4 289) state289_ok
    _ = 0x60e293bb08074e9abc25a1dafdebe8fb4cc13a48bb901fe845b6d19f02ed2b246eca116811a85c02e525990aca54d7d4319da99bfcfe650d1f2058dc9a3084455e3c503360bb947afaaccfc8a5d989ead2a00d74d14e64 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state293 : List ℤ := eval% (coeffs 293)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state293_ok : coeffs 293 = state293 := by
  calc
    coeffs 293 = advance 4 289 (coeffs 289) :=
      (advance_coeffs 4 289).symm
    _ = state293 := by
      calc
        advance 4 289 (coeffs 289) = advance 4 289 state289 :=
          congrArg (advance 4 289) state289_ok
        _ = state293 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block293 : mchunk 293 4 = 0x2808f0140fb59c5af8cb9bc631ce306a367e128caaaed394239ed3cd423cdb379df6f712590e099452cf17873b90d77794143f4b113c45e52deb72b45ffcc91159823cd9ca6c45476f19447bd9e6d9464175d00fb3 := by
  change loop 4 293 (coeffs 293) = _
  calc
    loop 4 293 (coeffs 293) = loop 4 293 state293 :=
      congrArg (loop 4 293) state293_ok
    _ = 0x2808f0140fb59c5af8cb9bc631ce306a367e128caaaed394239ed3cd423cdb379df6f712590e099452cf17873b90d77794143f4b113c45e52deb72b45ffcc91159823cd9ca6c45476f19447bd9e6d9464175d00fb3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state297 : List ℤ := eval% (coeffs 297)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state297_ok : coeffs 297 = state297 := by
  calc
    coeffs 297 = advance 4 293 (coeffs 293) :=
      (advance_coeffs 4 293).symm
    _ = state297 := by
      calc
        advance 4 293 (coeffs 293) = advance 4 293 state293 :=
          congrArg (advance 4 293) state293_ok
        _ = state297 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block297 : mchunk 297 4 = 0x116d3cec67a930da971ce4b05ff4c7ebc8149d7140a5ef0e4b42032dd0351ff773716f74e786aca83d4f3bf4bc3efc87e3db45c8b33b9568bef5e619ec9f73ab8278ac40d138e034382edfe1228fd64da6dc97 := by
  change loop 4 297 (coeffs 297) = _
  calc
    loop 4 297 (coeffs 297) = loop 4 297 state297 :=
      congrArg (loop 4 297) state297_ok
    _ = 0x116d3cec67a930da971ce4b05ff4c7ebc8149d7140a5ef0e4b42032dd0351ff773716f74e786aca83d4f3bf4bc3efc87e3db45c8b33b9568bef5e619ec9f73ab8278ac40d138e034382edfe1228fd64da6dc97 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state301 : List ℤ := eval% (coeffs 301)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state301_ok : coeffs 301 = state301 := by
  calc
    coeffs 301 = advance 4 297 (coeffs 297) :=
      (advance_coeffs 4 297).symm
    _ = state301 := by
      calc
        advance 4 297 (coeffs 297) = advance 4 297 state297 :=
          congrArg (advance 4 297) state297_ok
        _ = state301 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block301 : mchunk 301 4 = 0x7fc1d0203fe29df20ef0da03c2c06377f6c95e07800729ac6d9dac6b0d33661898f02420b453729e04b55b3145c3998977f696388404c33836d600a15454a12f6a279aaa0df53818ff56d255b27e9bbe7 := by
  change loop 4 301 (coeffs 301) = _
  calc
    loop 4 301 (coeffs 301) = loop 4 301 state301 :=
      congrArg (loop 4 301) state301_ok
    _ = 0x7fc1d0203fe29df20ef0da03c2c06377f6c95e07800729ac6d9dac6b0d33661898f02420b453729e04b55b3145c3998977f696388404c33836d600a15454a12f6a279aaa0df53818ff56d255b27e9bbe7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state305 : List ℤ := eval% (coeffs 305)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state305_ok : coeffs 305 = state305 := by
  calc
    coeffs 305 = advance 4 301 (coeffs 301) :=
      (advance_coeffs 4 301).symm
    _ = state305 := by
      calc
        advance 4 301 (coeffs 301) = advance 4 301 state301 :=
          congrArg (advance 4 301) state301_ok
        _ = state305 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block305 : mchunk 305 4 = 0x3d92d9d23ca836bde6d74b6de4939a12feeb93c327765363016facbdfb533191dc436d24a518e15dfb8b1772847b4bd5abea6044da32c29334557c436edeface31020987506b2127b10d9ce95b844 := by
  change loop 4 305 (coeffs 305) = _
  calc
    loop 4 305 (coeffs 305) = loop 4 305 state305 :=
      congrArg (loop 4 305) state305_ok
    _ = 0x3d92d9d23ca836bde6d74b6de4939a12feeb93c327765363016facbdfb533191dc436d24a518e15dfb8b1772847b4bd5abea6044da32c29334557c436edeface31020987506b2127b10d9ce95b844 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state309 : List ℤ := eval% (coeffs 309)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state309_ok : coeffs 309 = state309 := by
  calc
    coeffs 309 = advance 4 305 (coeffs 305) :=
      (advance_coeffs 4 305).symm
    _ = state309 := by
      calc
        advance 4 305 (coeffs 305) = advance 4 305 state305 :=
          congrArg (advance 4 305) state305_ok
        _ = state309 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block309 : mchunk 309 4 = 0x1f317791d1beac0fb86f145443a22277ece9ced246534508729a833204ae8701c627d93b521d971fc00c36e3acaa3771e9463e0655301c9a5f5c44cae106a304d40d266e4bd0e315f6bc452be := by
  change loop 4 309 (coeffs 309) = _
  calc
    loop 4 309 (coeffs 309) = loop 4 309 state309 :=
      congrArg (loop 4 309) state309_ok
    _ = 0x1f317791d1beac0fb86f145443a22277ece9ced246534508729a833204ae8701c627d93b521d971fc00c36e3acaa3771e9463e0655301c9a5f5c44cae106a304d40d266e4bd0e315f6bc452be := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state313 : List ℤ := eval% (coeffs 313)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state313_ok : coeffs 313 = state313 := by
  calc
    coeffs 313 = advance 4 309 (coeffs 309) :=
      (advance_coeffs 4 309).symm
    _ = state313 := by
      calc
        advance 4 309 (coeffs 309) = advance 4 309 state309 :=
          congrArg (advance 4 309) state309_ok
        _ = state313 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block313 : mchunk 313 4 = 0x10996011e6699641cf2b6575c9ffe9923d71ec338a7cbceaa7899c0d1d3d3dc39bc220c33c68473a225f2db29e22ddf1d0bec65b8e32faeb4f50709ee3b4fd206172e05ed7d773f061904 := by
  change loop 4 313 (coeffs 313) = _
  calc
    loop 4 313 (coeffs 313) = loop 4 313 state313 :=
      congrArg (loop 4 313) state313_ok
    _ = 0x10996011e6699641cf2b6575c9ffe9923d71ec338a7cbceaa7899c0d1d3d3dc39bc220c33c68473a225f2db29e22ddf1d0bec65b8e32faeb4f50709ee3b4fd206172e05ed7d773f061904 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state317 : List ℤ := eval% (coeffs 317)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state317_ok : coeffs 317 = state317 := by
  calc
    coeffs 317 = advance 4 313 (coeffs 313) :=
      (advance_coeffs 4 313).symm
    _ = state317 := by
      calc
        advance 4 313 (coeffs 313) = advance 4 313 state313 :=
          congrArg (advance 4 313) state313_ok
        _ = state317 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block317 : mchunk 317 4 = 0x945ab4ddb2f04abe825e4ac153edda5703002e411631a8909d5a4ba2e5511a05cd9feea674c5180353d7330d8127d57bafedd4b1a40104a5c244b96986d4185d0552aabd4642ce5e := by
  change loop 4 317 (coeffs 317) = _
  calc
    loop 4 317 (coeffs 317) = loop 4 317 state317 :=
      congrArg (loop 4 317) state317_ok
    _ = 0x945ab4ddb2f04abe825e4ac153edda5703002e411631a8909d5a4ba2e5511a05cd9feea674c5180353d7330d8127d57bafedd4b1a40104a5c244b96986d4185d0552aabd4642ce5e := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state321 : List ℤ := eval% (coeffs 321)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state321_ok : coeffs 321 = state321 := by
  calc
    coeffs 321 = advance 4 317 (coeffs 317) :=
      (advance_coeffs 4 317).symm
    _ = state321 := by
      calc
        advance 4 317 (coeffs 317) = advance 4 317 state317 :=
          congrArg (advance 4 317) state317_ok
        _ = state321 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block321 : mchunk 321 4 = 0x56eed22a0b46c7ab4c9305a05698e905ac39c0ae2cd48b59e412f80003bd53377a014d9c38cb6650fa26ea73cb734918749aa0008c361ef32743531daba2482a184717155bb7 := by
  change loop 4 321 (coeffs 321) = _
  calc
    loop 4 321 (coeffs 321) = loop 4 321 state321 :=
      congrArg (loop 4 321) state321_ok
    _ = 0x56eed22a0b46c7ab4c9305a05698e905ac39c0ae2cd48b59e412f80003bd53377a014d9c38cb6650fa26ea73cb734918749aa0008c361ef32743531daba2482a184717155bb7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state325 : List ℤ := eval% (coeffs 325)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state325_ok : coeffs 325 = state325 := by
  calc
    coeffs 325 = advance 4 321 (coeffs 321) :=
      (advance_coeffs 4 321).symm
    _ = state325 := by
      calc
        advance 4 321 (coeffs 321) = advance 4 321 state321 :=
          congrArg (advance 4 321) state321_ok
        _ = state325 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block325 : mchunk 325 4 = 0x3567b2be114ef1509621c42c6994138786f6407044e1ff35afc11f81f3e4f1101131128e74e3b18bcb88bdce79e3418b5f0b6b978dd48a4ca430855777bde5d6e0bc55ba := by
  change loop 4 325 (coeffs 325) = _
  calc
    loop 4 325 (coeffs 325) = loop 4 325 state325 :=
      congrArg (loop 4 325) state325_ok
    _ = 0x3567b2be114ef1509621c42c6994138786f6407044e1ff35afc11f81f3e4f1101131128e74e3b18bcb88bdce79e3418b5f0b6b978dd48a4ca430855777bde5d6e0bc55ba := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state329 : List ℤ := eval% (coeffs 329)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state329_ok : coeffs 329 = state329 := by
  calc
    coeffs 329 = advance 4 325 (coeffs 325) :=
      (advance_coeffs 4 325).symm
    _ = state329 := by
      calc
        advance 4 325 (coeffs 325) = advance 4 325 state325 :=
          congrArg (advance 4 325) state325_ok
        _ = state329 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block329 : mchunk 329 4 = 0x225fb21f63f2d00239dc92836e9ee3d45eb0bfba59fb2e592ac49f3be9a38041003c45e6727de472f3173d9f5649f7ffcd9fedfee3513b8f40fae4c5a75dce750451 := by
  change loop 4 329 (coeffs 329) = _
  calc
    loop 4 329 (coeffs 329) = loop 4 329 state329 :=
      congrArg (loop 4 329) state329_ok
    _ = 0x225fb21f63f2d00239dc92836e9ee3d45eb0bfba59fb2e592ac49f3be9a38041003c45e6727de472f3173d9f5649f7ffcd9fedfee3513b8f40fae4c5a75dce750451 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state333 : List ℤ := eval% (coeffs 333)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state333_ok : coeffs 333 = state333 := by
  calc
    coeffs 333 = advance 4 329 (coeffs 329) :=
      (advance_coeffs 4 329).symm
    _ = state333 := by
      calc
        advance 4 329 (coeffs 329) = advance 4 329 state329 :=
          congrArg (advance 4 329) state329_ok
        _ = state333 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block333 : mchunk 333 4 = 0x172a99c1b927b818abd8a80092e1857f809d8f10103f9dba71479c5770a671520df69d22f5090ed1ae1171a4da657e7654552b064ce98aca2f15ab5d4c6418c9 := by
  change loop 4 333 (coeffs 333) = _
  calc
    loop 4 333 (coeffs 333) = loop 4 333 state333 :=
      congrArg (loop 4 333) state333_ok
    _ = 0x172a99c1b927b818abd8a80092e1857f809d8f10103f9dba71479c5770a671520df69d22f5090ed1ae1171a4da657e7654552b064ce98aca2f15ab5d4c6418c9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state337 : List ℤ := eval% (coeffs 337)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state337_ok : coeffs 337 = state337 := by
  calc
    coeffs 337 = advance 4 333 (coeffs 333) :=
      (advance_coeffs 4 333).symm
    _ = state337 := by
      calc
        advance 4 333 (coeffs 333) = advance 4 333 state333 :=
          congrArg (advance 4 333) state333_ok
        _ = state337 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block337 : mchunk 337 4 = 0x1056bd5fc2209bac2c3af7ad98729765d253282f50c353dfc501b2147b677c9bd2f9adea6eb215f952e24f2485ebb0aba0b22b0c7ae3302fb02ae201d668 := by
  change loop 4 337 (coeffs 337) = _
  calc
    loop 4 337 (coeffs 337) = loop 4 337 state337 :=
      congrArg (loop 4 337) state337_ok
    _ = 0x1056bd5fc2209bac2c3af7ad98729765d253282f50c353dfc501b2147b677c9bd2f9adea6eb215f952e24f2485ebb0aba0b22b0c7ae3302fb02ae201d668 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state341 : List ℤ := eval% (coeffs 341)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state341_ok : coeffs 341 = state341 := by
  calc
    coeffs 341 = advance 4 337 (coeffs 337) :=
      (advance_coeffs 4 337).symm
    _ = state341 := by
      calc
        advance 4 337 (coeffs 337) = advance 4 337 state337 :=
          congrArg (advance 4 337) state337_ok
        _ = state341 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block341 : mchunk 341 4 = 0xc0d5bae0cabaad546032991ef5c8b002fed7507f283334c916e349fb0e2ac462eadd29c48928eda26d7bfc6534b27b45cf2bce552a2f0e1d8d685dd := by
  change loop 4 341 (coeffs 341) = _
  calc
    loop 4 341 (coeffs 341) = loop 4 341 state341 :=
      congrArg (loop 4 341) state341_ok
    _ = 0xc0d5bae0cabaad546032991ef5c8b002fed7507f283334c916e349fb0e2ac462eadd29c48928eda26d7bfc6534b27b45cf2bce552a2f0e1d8d685dd := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state345 : List ℤ := eval% (coeffs 345)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state345_ok : coeffs 345 = state345 := by
  calc
    coeffs 345 = advance 4 341 (coeffs 341) :=
      (advance_coeffs 4 341).symm
    _ = state345 := by
      calc
        advance 4 341 (coeffs 341) = advance 4 341 state341 :=
          congrArg (advance 4 341) state341_ok
        _ = state345 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block345 : mchunk 345 4 = 0x94afa10800556527e6d3d8eb162ab511c0c64a71caf964214e34de6637ddf9f3f444924fc88176c7f069a4ad625175966e11d68e18dc03480cf := by
  change loop 4 345 (coeffs 345) = _
  calc
    loop 4 345 (coeffs 345) = loop 4 345 state345 :=
      congrArg (loop 4 345) state345_ok
    _ = 0x94afa10800556527e6d3d8eb162ab511c0c64a71caf964214e34de6637ddf9f3f444924fc88176c7f069a4ad625175966e11d68e18dc03480cf := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state349 : List ℤ := eval% (coeffs 349)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state349_ok : coeffs 349 = state349 := by
  calc
    coeffs 349 = advance 4 345 (coeffs 345) :=
      (advance_coeffs 4 345).symm
    _ = state349 := by
      calc
        advance 4 345 (coeffs 345) = advance 4 345 state345 :=
          congrArg (advance 4 345) state345_ok
        _ = state349 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block349 : mchunk 349 4 = 0x77c5cdf703eb9b2ba80df28d8ae2abbd47b7d21caef328807dfffa1185f4bda6dfbd9aa95f2ae2a80314c2fcde42b1ff69828aa7bc79a5c := by
  change loop 4 349 (coeffs 349) = _
  calc
    loop 4 349 (coeffs 349) = loop 4 349 state349 :=
      congrArg (loop 4 349) state349_ok
    _ = 0x77c5cdf703eb9b2ba80df28d8ae2abbd47b7d21caef328807dfffa1185f4bda6dfbd9aa95f2ae2a80314c2fcde42b1ff69828aa7bc79a5c := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state353 : List ℤ := eval% (coeffs 353)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state353_ok : coeffs 353 = state353 := by
  calc
    coeffs 353 = advance 4 349 (coeffs 349) :=
      (advance_coeffs 4 349).symm
    _ = state353 := by
      calc
        advance 4 349 (coeffs 349) = advance 4 349 state349 :=
          congrArg (advance 4 349) state349_ok
        _ = state353 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block353 : mchunk 353 4 = 0x64be5003a6d1a7a24f2e671bfbb7c70401cd8b107abf97a26b0b22dc65bde465cb2aa057943f73005cd490a2d0cb70a0695fe59e66f := by
  change loop 4 353 (coeffs 353) = _
  calc
    loop 4 353 (coeffs 353) = loop 4 353 state353 :=
      congrArg (loop 4 353) state353_ok
    _ = 0x64be5003a6d1a7a24f2e671bfbb7c70401cd8b107abf97a26b0b22dc65bde465cb2aa057943f73005cd490a2d0cb70a0695fe59e66f := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state357 : List ℤ := eval% (coeffs 357)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state357_ok : coeffs 357 = state357 := by
  calc
    coeffs 357 = advance 4 353 (coeffs 353) :=
      (advance_coeffs 4 353).symm
    _ = state357 := by
      calc
        advance 4 353 (coeffs 353) = advance 4 353 state353 :=
          congrArg (advance 4 353) state353_ok
        _ = state357 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block357 : mchunk 357 4 = 0x586f2d9dc16ca7f0542ab50680a5b5aee42934110a13a97b557b3464ef7d0e1622dc02d1357b0eaf2671e0d8352985c814acdb2 := by
  change loop 4 357 (coeffs 357) = _
  calc
    loop 4 357 (coeffs 357) = loop 4 357 state357 :=
      congrArg (loop 4 357) state357_ok
    _ = 0x586f2d9dc16ca7f0542ab50680a5b5aee42934110a13a97b557b3464ef7d0e1622dc02d1357b0eaf2671e0d8352985c814acdb2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state361 : List ℤ := eval% (coeffs 361)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state361_ok : coeffs 361 = state361 := by
  calc
    coeffs 361 = advance 4 357 (coeffs 357) :=
      (advance_coeffs 4 357).symm
    _ = state361 := by
      calc
        advance 4 357 (coeffs 357) = advance 4 357 state357 :=
          congrArg (advance 4 357) state357_ok
        _ = state361 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block361 : mchunk 361 4 = 0x50f97f464aee5c70d6f21908a4bc1054f070ece60cd403ebe3c17d2b4e31fde618135d43cc839a36ad5634a07311afe4055 := by
  change loop 4 361 (coeffs 361) = _
  calc
    loop 4 361 (coeffs 361) = loop 4 361 state361 :=
      congrArg (loop 4 361) state361_ok
    _ = 0x50f97f464aee5c70d6f21908a4bc1054f070ece60cd403ebe3c17d2b4e31fde618135d43cc839a36ad5634a07311afe4055 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state365 : List ℤ := eval% (coeffs 365)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state365_ok : coeffs 365 = state365 := by
  calc
    coeffs 365 = advance 4 361 (coeffs 361) :=
      (advance_coeffs 4 361).symm
    _ = state365 := by
      calc
        advance 4 361 (coeffs 361) = advance 4 361 state361 :=
          congrArg (advance 4 361) state361_ok
        _ = state365 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block365 : mchunk 365 4 = 0x4d4d0adf2af4d038e6f606bb7cf4b9e7dd2eb1ea3d2515ce4a1edf8dd1dfe502881e7fcb82ab558ce4bd72fcb1e28e7 := by
  change loop 4 365 (coeffs 365) = _
  calc
    loop 4 365 (coeffs 365) = loop 4 365 state365 :=
      congrArg (loop 4 365) state365_ok
    _ = 0x4d4d0adf2af4d038e6f606bb7cf4b9e7dd2eb1ea3d2515ce4a1edf8dd1dfe502881e7fcb82ab558ce4bd72fcb1e28e7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state369 : List ℤ := eval% (coeffs 369)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state369_ok : coeffs 369 = state369 := by
  calc
    coeffs 369 = advance 4 365 (coeffs 365) :=
      (advance_coeffs 4 365).symm
    _ = state369 := by
      calc
        advance 4 365 (coeffs 365) = advance 4 365 state365 :=
          congrArg (advance 4 365) state365_ok
        _ = state369 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block369 : mchunk 369 4 = 0x4ce5fe2df432c61fe3aad6f90de8e375edc83036aeed23c1ef6378f74e34684322e8d8b7c5fba52269962b87a33 := by
  change loop 4 369 (coeffs 369) = _
  calc
    loop 4 369 (coeffs 369) = loop 4 369 state369 :=
      congrArg (loop 4 369) state369_ok
    _ = 0x4ce5fe2df432c61fe3aad6f90de8e375edc83036aeed23c1ef6378f74e34684322e8d8b7c5fba52269962b87a33 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state373 : List ℤ := eval% (coeffs 373)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state373_ok : coeffs 373 = state373 := by
  calc
    coeffs 373 = advance 4 369 (coeffs 369) :=
      (advance_coeffs 4 369).symm
    _ = state373 := by
      calc
        advance 4 369 (coeffs 369) = advance 4 369 state369 :=
          congrArg (advance 4 369) state369_ok
        _ = state373 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block373 : mchunk 373 4 = 0x4fada0900dd41541fcaf9053d49e75b26c1f76b0fc0c70f7458e0e9450c40dde5f24570819fe8be4ecf1693 := by
  change loop 4 373 (coeffs 373) = _
  calc
    loop 4 373 (coeffs 373) = loop 4 373 state373 :=
      congrArg (loop 4 373) state373_ok
    _ = 0x4fada0900dd41541fcaf9053d49e75b26c1f76b0fc0c70f7458e0e9450c40dde5f24570819fe8be4ecf1693 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state377 : List ℤ := eval% (coeffs 377)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state377_ok : coeffs 377 = state377 := by
  calc
    coeffs 377 = advance 4 373 (coeffs 373) :=
      (advance_coeffs 4 373).symm
    _ = state377 := by
      calc
        advance 4 373 (coeffs 373) = advance 4 373 state373 :=
          congrArg (advance 4 373) state373_ok
        _ = state377 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block377 : mchunk 377 4 = 0x55f36269003bd02063f84f2805bbc2acd49555d070c6ff1bb22f99ebd7696c072c3fdad6ff55183abfa := by
  change loop 4 377 (coeffs 377) = _
  calc
    loop 4 377 (coeffs 377) = loop 4 377 state377 :=
      congrArg (loop 4 377) state377_ok
    _ = 0x55f36269003bd02063f84f2805bbc2acd49555d070c6ff1bb22f99ebd7696c072c3fdad6ff55183abfa := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state381 : List ℤ := eval% (coeffs 381)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state381_ok : coeffs 381 = state381 := by
  calc
    coeffs 381 = advance 4 377 (coeffs 377) :=
      (advance_coeffs 4 377).symm
    _ = state381 := by
      calc
        advance 4 377 (coeffs 377) = advance 4 377 state377 :=
          congrArg (advance 4 377) state377_ok
        _ = state381 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block381 : mchunk 381 4 = 0x607b8a9eaf99ed7fd458a0c7961cf208dcd05c61a7ab89e05b2f00e57ab067db0491c0f5da2b1cb := by
  change loop 4 381 (coeffs 381) = _
  calc
    loop 4 381 (coeffs 381) = loop 4 381 state381 :=
      congrArg (loop 4 381) state381_ok
    _ = 0x607b8a9eaf99ed7fd458a0c7961cf208dcd05c61a7ab89e05b2f00e57ab067db0491c0f5da2b1cb := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state385 : List ℤ := eval% (coeffs 385)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state385_ok : coeffs 385 = state385 := by
  calc
    coeffs 385 = advance 4 381 (coeffs 381) :=
      (advance_coeffs 4 381).symm
    _ = state385 := by
      calc
        advance 4 381 (coeffs 381) = advance 4 381 state381 :=
          congrArg (advance 4 381) state381_ok
        _ = state385 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block385 : mchunk 385 4 = 0x70a742a4eabd37e78b7381bb89d1c5cd3167a6641407297232b5c8e657f1d8ed34bb144f3f3 := by
  change loop 4 385 (coeffs 385) = _
  calc
    loop 4 385 (coeffs 385) = loop 4 385 state385 :=
      congrArg (loop 4 385) state385_ok
    _ = 0x70a742a4eabd37e78b7381bb89d1c5cd3167a6641407297232b5c8e657f1d8ed34bb144f3f3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state389 : List ℤ := eval% (coeffs 389)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state389_ok : coeffs 389 = state389 := by
  calc
    coeffs 389 = advance 4 385 (coeffs 385) :=
      (advance_coeffs 4 385).symm
    _ = state389 := by
      calc
        advance 4 385 (coeffs 385) = advance 4 385 state385 :=
          congrArg (advance 4 385) state385_ok
        _ = state389 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block389 : mchunk 389 4 = 0x88c1772666e7027a76d2e81e98de534ffbd741ae957d096f574b4b7114de73099eec4af := by
  change loop 4 389 (coeffs 389) = _
  calc
    loop 4 389 (coeffs 389) = loop 4 389 state389 :=
      congrArg (loop 4 389) state389_ok
    _ = 0x88c1772666e7027a76d2e81e98de534ffbd741ae957d096f574b4b7114de73099eec4af := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state393 : List ℤ := eval% (coeffs 393)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state393_ok : coeffs 393 = state393 := by
  calc
    coeffs 393 = advance 4 389 (coeffs 389) :=
      (advance_coeffs 4 389).symm
    _ = state393 := by
      calc
        advance 4 389 (coeffs 389) = advance 4 389 state389 :=
          congrArg (advance 4 389) state389_ok
        _ = state393 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block393 : mchunk 393 4 = 0xac87f2d1e1f7ec084243263619851851ebebb4ae9250dfd1775e7661334a7e149b0 := by
  change loop 4 393 (coeffs 393) = _
  calc
    loop 4 393 (coeffs 393) = loop 4 393 state393 :=
      congrArg (loop 4 393) state393_ok
    _ = 0xac87f2d1e1f7ec084243263619851851ebebb4ae9250dfd1775e7661334a7e149b0 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state397 : List ℤ := eval% (coeffs 397)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state397_ok : coeffs 397 = state397 := by
  calc
    coeffs 397 = advance 4 393 (coeffs 393) :=
      (advance_coeffs 4 393).symm
    _ = state397 := by
      calc
        advance 4 393 (coeffs 393) = advance 4 393 state393 :=
          congrArg (advance 4 393) state393_ok
        _ = state397 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block397 : mchunk 397 4 = 0xe21d2f713ffd43819ef9062f7a4cc761c39b4b50260a92794c539c92b516839 := by
  change loop 4 397 (coeffs 397) = _
  calc
    loop 4 397 (coeffs 397) = loop 4 397 state397 :=
      congrArg (loop 4 397) state397_ok
    _ = 0xe21d2f713ffd43819ef9062f7a4cc761c39b4b50260a92794c539c92b516839 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state401 : List ℤ := eval% (coeffs 401)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state401_ok : coeffs 401 = state401 := by
  calc
    coeffs 401 = advance 4 397 (coeffs 397) :=
      (advance_coeffs 4 397).symm
    _ = state401 := by
      calc
        advance 4 397 (coeffs 397) = advance 4 397 state397 :=
          congrArg (advance 4 397) state397_ok
        _ = state401 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block401 : mchunk 401 4 = 0x133b6e59ffedd8fa894807598be60c7571b6cdeb670512588e1d3e1e7e23 := by
  change loop 4 401 (coeffs 401) = _
  calc
    loop 4 401 (coeffs 401) = loop 4 401 state401 :=
      congrArg (loop 4 401) state401_ok
    _ = 0x133b6e59ffedd8fa894807598be60c7571b6cdeb670512588e1d3e1e7e23 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state405 : List ℤ := eval% (coeffs 405)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state405_ok : coeffs 405 = state405 := by
  calc
    coeffs 405 = advance 4 401 (coeffs 401) :=
      (advance_coeffs 4 401).symm
    _ = state405 := by
      calc
        advance 4 401 (coeffs 401) = advance 4 401 state401 :=
          congrArg (advance 4 401) state401_ok
        _ = state405 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block405 : mchunk 405 4 = 0x1b2aa084a644e8cf4a97537012ec7f4bcb4d6f56f7079546f6677193 := by
  change loop 4 405 (coeffs 405) = _
  calc
    loop 4 405 (coeffs 405) = loop 4 405 state405 :=
      congrArg (loop 4 405) state405_ok
    _ = 0x1b2aa084a644e8cf4a97537012ec7f4bcb4d6f56f7079546f6677193 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state409 : List ℤ := eval% (coeffs 409)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state409_ok : coeffs 409 = state409 := by
  calc
    coeffs 409 = advance 4 405 (coeffs 405) :=
      (advance_coeffs 4 405).symm
    _ = state409 := by
      calc
        advance 4 405 (coeffs 405) = advance 4 405 state405 :=
          congrArg (advance 4 405) state405_ok
        _ = state409 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block409 : mchunk 409 4 = 0x27d0d122f28de3d841a00093d32f2da449ed4ed3df3270e1d2f4 := by
  change loop 4 409 (coeffs 409) = _
  calc
    loop 4 409 (coeffs 409) = loop 4 409 state409 :=
      congrArg (loop 4 409) state409_ok
    _ = 0x27d0d122f28de3d841a00093d32f2da449ed4ed3df3270e1d2f4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state413 : List ℤ := eval% (coeffs 413)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state413_ok : coeffs 413 = state413 := by
  calc
    coeffs 413 = advance 4 409 (coeffs 409) :=
      (advance_coeffs 4 409).symm
    _ = state413 := by
      calc
        advance 4 409 (coeffs 409) = advance 4 409 state409 :=
          congrArg (advance 4 409) state409_ok
        _ = state413 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block413 : mchunk 413 4 = 0x3c85eaa16eacbd89215c6bf206b7f314d822438f0a03e38d := by
  change loop 4 413 (coeffs 413) = _
  calc
    loop 4 413 (coeffs 413) = loop 4 413 state413 :=
      congrArg (loop 4 413) state413_ok
    _ = 0x3c85eaa16eacbd89215c6bf206b7f314d822438f0a03e38d := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state417 : List ℤ := eval% (coeffs 417)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state417_ok : coeffs 417 = state417 := by
  calc
    coeffs 417 = advance 4 413 (coeffs 413) :=
      (advance_coeffs 4 413).symm
    _ = state417 := by
      calc
        advance 4 413 (coeffs 413) = advance 4 413 state413 :=
          congrArg (advance 4 413) state413_ok
        _ = state417 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block417 : mchunk 417 4 = 0x5f6202eed8260131e2144af9e27f35e354ef37cb6f2c := by
  change loop 4 417 (coeffs 417) = _
  calc
    loop 4 417 (coeffs 417) = loop 4 417 state417 :=
      congrArg (loop 4 417) state417_ok
    _ = 0x5f6202eed8260131e2144af9e27f35e354ef37cb6f2c := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state421 : List ℤ := eval% (coeffs 421)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state421_ok : coeffs 421 = state421 := by
  calc
    coeffs 421 = advance 4 417 (coeffs 417) :=
      (advance_coeffs 4 417).symm
    _ = state421 := by
      calc
        advance 4 417 (coeffs 417) = advance 4 417 state417 :=
          congrArg (advance 4 417) state417_ok
        _ = state421 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block421 : mchunk 421 4 = 0x9bca4b7712ee8f265ca60a17f2610854253ebb6c := by
  change loop 4 421 (coeffs 421) = _
  calc
    loop 4 421 (coeffs 421) = loop 4 421 state421 :=
      congrArg (loop 4 421) state421_ok
    _ = 0x9bca4b7712ee8f265ca60a17f2610854253ebb6c := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state425 : List ℤ := eval% (coeffs 425)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state425_ok : coeffs 425 = state425 := by
  calc
    coeffs 425 = advance 4 421 (coeffs 421) :=
      (advance_coeffs 4 421).symm
    _ = state425 := by
      calc
        advance 4 421 (coeffs 421) = advance 4 421 state421 :=
          congrArg (advance 4 421) state421_ok
        _ = state425 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block425 : mchunk 425 4 = 0x1079dd146b087a1ad1fae67a04b702eddebfe := by
  change loop 4 425 (coeffs 425) = _
  calc
    loop 4 425 (coeffs 425) = loop 4 425 state425 :=
      congrArg (loop 4 425) state425_ok
    _ = 0x1079dd146b087a1ad1fae67a04b702eddebfe := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state429 : List ℤ := eval% (coeffs 429)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state429_ok : coeffs 429 = state429 := by
  calc
    coeffs 429 = advance 4 425 (coeffs 425) :=
      (advance_coeffs 4 425).symm
    _ = state429 := by
      calc
        advance 4 425 (coeffs 425) = advance 4 425 state425 :=
          congrArg (advance 4 425) state425_ok
        _ = state429 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block429 : mchunk 429 4 = 0x1cdf7e563cbc9fe43a851f2dddf9a63fb := by
  change loop 4 429 (coeffs 429) = _
  calc
    loop 4 429 (coeffs 429) = loop 4 429 state429 :=
      congrArg (loop 4 429) state429_ok
    _ = 0x1cdf7e563cbc9fe43a851f2dddf9a63fb := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state433 : List ℤ := eval% (coeffs 433)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state433_ok : coeffs 433 = state433 := by
  calc
    coeffs 433 = advance 4 429 (coeffs 429) :=
      (advance_coeffs 4 429).symm
    _ = state433 := by
      calc
        advance 4 429 (coeffs 429) = advance 4 429 state429 :=
          congrArg (advance 4 429) state429_ok
        _ = state433 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block433 : mchunk 433 4 = 0x3461f0c56c7504f94064c75249099 := by
  change loop 4 433 (coeffs 433) = _
  calc
    loop 4 433 (coeffs 433) = loop 4 433 state433 :=
      congrArg (loop 4 433) state433_ok
    _ = 0x3461f0c56c7504f94064c75249099 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state437 : List ℤ := eval% (coeffs 437)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state437_ok : coeffs 437 = state437 := by
  calc
    coeffs 437 = advance 4 433 (coeffs 433) :=
      (advance_coeffs 4 433).symm
    _ = state437 := by
      calc
        advance 4 433 (coeffs 433) = advance 4 433 state433 :=
          congrArg (advance 4 433) state433_ok
        _ = state437 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block437 : mchunk 437 4 = 0x625a55d175453a04c296a49bf := by
  change loop 4 437 (coeffs 437) = _
  calc
    loop 4 437 (coeffs 437) = loop 4 437 state437 :=
      congrArg (loop 4 437) state437_ok
    _ = 0x625a55d175453a04c296a49bf := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state441 : List ℤ := eval% (coeffs 441)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state441_ok : coeffs 441 = state441 := by
  calc
    coeffs 441 = advance 4 437 (coeffs 437) :=
      (advance_coeffs 4 437).symm
    _ = state441 := by
      calc
        advance 4 437 (coeffs 437) = advance 4 437 state437 :=
          congrArg (advance 4 437) state437_ok
        _ = state441 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block441 : mchunk 441 4 = 0xbf0caec71eb2d1b4103f5 := by
  change loop 4 441 (coeffs 441) = _
  calc
    loop 4 441 (coeffs 441) = loop 4 441 state441 :=
      congrArg (loop 4 441) state441_ok
    _ = 0xbf0caec71eb2d1b4103f5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state445 : List ℤ := eval% (coeffs 445)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state445_ok : coeffs 445 = state445 := by
  calc
    coeffs 445 = advance 4 441 (coeffs 441) :=
      (advance_coeffs 4 441).symm
    _ = state445 := by
      calc
        advance 4 441 (coeffs 441) = advance 4 441 state441 :=
          congrArg (advance 4 441) state441_ok
        _ = state445 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block445 : mchunk 445 4 = 0x17fd0230b1d51b07a1 := by
  change loop 4 445 (coeffs 445) = _
  calc
    loop 4 445 (coeffs 445) = loop 4 445 state445 :=
      congrArg (loop 4 445) state445_ok
    _ = 0x17fd0230b1d51b07a1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state449 : List ℤ := eval% (coeffs 449)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state449_ok : coeffs 449 = state449 := by
  calc
    coeffs 449 = advance 4 445 (coeffs 445) :=
      (advance_coeffs 4 445).symm
    _ = state449 := by
      calc
        advance 4 445 (coeffs 445) = advance 4 445 state445 :=
          congrArg (advance 4 445) state445_ok
        _ = state449 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block449 : mchunk 449 4 = 0x31d32f68375625 := by
  change loop 4 449 (coeffs 449) = _
  calc
    loop 4 449 (coeffs 449) = loop 4 449 state449 :=
      congrArg (loop 4 449) state449_ok
    _ = 0x31d32f68375625 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state453 : List ℤ := eval% (coeffs 453)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state453_ok : coeffs 453 = state453 := by
  calc
    coeffs 453 = advance 4 449 (coeffs 449) :=
      (advance_coeffs 4 449).symm
    _ = state453 := by
      calc
        advance 4 449 (coeffs 449) = advance 4 449 state449 :=
          congrArg (advance 4 449) state449_ok
        _ = state453 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block453 : mchunk 453 4 = 0x6af632a6cd := by
  change loop 4 453 (coeffs 453) = _
  calc
    loop 4 453 (coeffs 453) = loop 4 453 state453 :=
      congrArg (loop 4 453) state453_ok
    _ = 0x6af632a6cd := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state457 : List ℤ := eval% (coeffs 457)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state457_ok : coeffs 457 = state457 := by
  calc
    coeffs 457 = advance 4 453 (coeffs 453) :=
      (advance_coeffs 4 453).symm
    _ = state457 := by
      calc
        advance 4 453 (coeffs 453) = advance 4 453 state453 :=
          congrArg (advance 4 453) state453_ok
        _ = state457 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block457 : mchunk 457 4 = 0xed403c := by
  change loop 4 457 (coeffs 457) = _
  calc
    loop 4 457 (coeffs 457) = loop 4 457 state457 :=
      congrArg (loop 4 457) state457_ok
    _ = 0xed403c := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state461 : List ℤ := eval% (coeffs 461)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state461_ok : coeffs 461 = state461 := by
  calc
    coeffs 461 = advance 4 457 (coeffs 457) :=
      (advance_coeffs 4 457).symm
    _ = state461 := by
      calc
        advance 4 457 (coeffs 457) = advance 4 457 state457 :=
          congrArg (advance 4 457) state457_ok
        _ = state461 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block461 : mchunk 461 4 = 0x21e := by
  change loop 4 461 (coeffs 461) = _
  calc
    loop 4 461 (coeffs 461) = loop 4 461 state461 :=
      congrArg (loop 4 461) state461_ok
    _ = 0x21e := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state465 : List ℤ := eval% (coeffs 465)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state465_ok : coeffs 465 = state465 := by
  calc
    coeffs 465 = advance 4 461 (coeffs 461) :=
      (advance_coeffs 4 461).symm
    _ = state465 := by
      calc
        advance 4 461 (coeffs 461) = advance 4 461 state461 :=
          congrArg (advance 4 461) state461_ok
        _ = state465 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block465 : mchunk 465 4 = 0x0 := by
  change loop 4 465 (coeffs 465) = _
  calc
    loop 4 465 (coeffs 465) = loop 4 465 state465 :=
      congrArg (loop 4 465) state465_ok
    _ = 0x0 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state469 : List ℤ := eval% (coeffs 469)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state469_ok : coeffs 469 = state469 := by
  calc
    coeffs 469 = advance 4 465 (coeffs 465) :=
      (advance_coeffs 4 465).symm
    _ = state469 := by
      calc
        advance 4 465 (coeffs 465) = advance 4 465 state465 :=
          congrArg (advance 4 465) state465_ok
        _ = state469 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block469 : mchunk 469 4 = 0x0 := by
  change loop 4 469 (coeffs 469) = _
  calc
    loop 4 469 (coeffs 469) = loop 4 469 state469 :=
      congrArg (loop 4 469) state469_ok
    _ = 0x0 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state473 : List ℤ := eval% (coeffs 473)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state473_ok : coeffs 473 = state473 := by
  calc
    coeffs 473 = advance 4 469 (coeffs 469) :=
      (advance_coeffs 4 469).symm
    _ = state473 := by
      calc
        advance 4 469 (coeffs 469) = advance 4 469 state469 :=
          congrArg (advance 4 469) state469_ok
        _ = state473 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block473 : mchunk 473 4 = 0x0 := by
  change loop 4 473 (coeffs 473) = _
  calc
    loop 4 473 (coeffs 473) = loop 4 473 state473 :=
      congrArg (loop 4 473) state473_ok
    _ = 0x0 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state477 : List ℤ := eval% (coeffs 477)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def state477_ok : coeffs 477 = state477 := by
  calc
    coeffs 477 = advance 4 473 (coeffs 473) :=
      (advance_coeffs 4 473).symm
    _ = state477 := by
      calc
        advance 4 473 (coeffs 473) = advance 4 473 state473 :=
          congrArg (advance 4 473) state473_ok
        _ = state477 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private def block477 : mchunk 477 3 = 0x0 := by
  change loop 3 477 (coeffs 477) = _
  calc
    loop 3 477 (coeffs 477) = loop 3 477 state477 :=
      congrArg (loop 3 477) state477_ok
    _ = 0x0 := by decide +kernel

private theorem tail477 : mchunk 477 3 = 0x0 := block477

private theorem tail473 : mchunk 473 7 = 0x0 := by
  calc
    mchunk 473 7 = mchunk 473 4 + mchunk 477 3 :=
      PhaseTail.mchunk_add 473 4 3
    _ = 0x0 + 0x0 := congrArg₂ (· + ·) block473 tail477
    _ = 0x0 := by decide +kernel

private theorem tail469 : mchunk 469 11 = 0x0 := by
  calc
    mchunk 469 11 = mchunk 469 4 + mchunk 473 7 :=
      PhaseTail.mchunk_add 469 4 7
    _ = 0x0 + 0x0 := congrArg₂ (· + ·) block469 tail473
    _ = 0x0 := by decide +kernel

private theorem tail465 : mchunk 465 15 = 0x0 := by
  calc
    mchunk 465 15 = mchunk 465 4 + mchunk 469 11 :=
      PhaseTail.mchunk_add 465 4 11
    _ = 0x0 + 0x0 := congrArg₂ (· + ·) block465 tail469
    _ = 0x0 := by decide +kernel

private theorem tail461 : mchunk 461 19 = 0x21e := by
  calc
    mchunk 461 19 = mchunk 461 4 + mchunk 465 15 :=
      PhaseTail.mchunk_add 461 4 15
    _ = 0x21e + 0x0 := congrArg₂ (· + ·) block461 tail465
    _ = 0x21e := by decide +kernel

private theorem tail457 : mchunk 457 23 = 0xed425a := by
  calc
    mchunk 457 23 = mchunk 457 4 + mchunk 461 19 :=
      PhaseTail.mchunk_add 457 4 19
    _ = 0xed403c + 0x21e := congrArg₂ (· + ·) block457 tail461
    _ = 0xed425a := by decide +kernel

private theorem tail453 : mchunk 453 27 = 0x6af71fe927 := by
  calc
    mchunk 453 27 = mchunk 453 4 + mchunk 457 23 :=
      PhaseTail.mchunk_add 453 4 23
    _ = 0x6af632a6cd + 0xed425a := congrArg₂ (· + ·) block453 tail457
    _ = 0x6af71fe927 := by decide +kernel

private theorem tail449 : mchunk 449 31 = 0x31d39a5f573f4c := by
  calc
    mchunk 449 31 = mchunk 449 4 + mchunk 453 27 :=
      PhaseTail.mchunk_add 449 4 27
    _ = 0x31d32f68375625 + 0x6af71fe927 := congrArg₂ (· + ·) block449 tail453
    _ = 0x31d39a5f573f4c := by decide +kernel

private theorem tail445 : mchunk 445 35 = 0x17fd34044c347246ed := by
  calc
    mchunk 445 35 = mchunk 445 4 + mchunk 449 31 :=
      PhaseTail.mchunk_add 445 4 31
    _ = 0x17fd0230b1d51b07a1 + 0x31d39a5f573f4c := congrArg₂ (· + ·) block445 tail449
    _ = 0x17fd34044c347246ed := by decide +kernel

private theorem tail441 : mchunk 441 39 = 0xbf0e2e9a5ef794fb34ae2 := by
  calc
    mchunk 441 39 = mchunk 441 4 + mchunk 445 35 :=
      PhaseTail.mchunk_add 441 4 35
    _ = 0xbf0caec71eb2d1b4103f5 + 0x17fd34044c347246ed := congrArg₂ (· + ·) block441 tail445
    _ = 0xbf0e2e9a5ef794fb34ae2 := by decide +kernel

private theorem tail437 : mchunk 437 43 = 0x625b14dfa3df98fc5791d94a1 := by
  calc
    mchunk 437 43 = mchunk 437 4 + mchunk 441 39 :=
      PhaseTail.mchunk_add 437 4 39
    _ = 0x625a55d175453a04c296a49bf + 0xbf0e2e9a5ef794fb34ae2 := congrArg₂ (· + ·) block437 tail441
    _ = 0x625b14dfa3df98fc5791d94a1 := by decide +kernel

private theorem tail433 : mchunk 433 47 = 0x346253208154a8d8d9611ee42253a := by
  calc
    mchunk 433 47 = mchunk 433 4 + mchunk 437 43 :=
      PhaseTail.mchunk_add 433 4 43
    _ = 0x3461f0c56c7504f94064c75249099 + 0x625b14dfa3df98fc5791d94a1 := congrArg₂ (· + ·) block433 tail437
    _ = 0x346253208154a8d8d9611ee42253a := by decide +kernel

private theorem tail429 : mchunk 429 51 = 0x1cdfb2b88fdd2138e35df88efcddc8935 := by
  calc
    mchunk 429 51 = mchunk 429 4 + mchunk 433 47 :=
      PhaseTail.mchunk_add 429 4 47
    _ = 0x1cdf7e563cbc9fe43a851f2dddf9a63fb + 0x346253208154a8d8d9611ee42253a := congrArg₂ (· + ·) block429 tail433
    _ = 0x1cdfb2b88fdd2138e35df88efcddc8935 := by decide +kernel

private theorem tail425 : mchunk 425 55 = 0x1079f9f41dc109f7f333c9d7fd45ffcba7533 := by
  calc
    mchunk 425 55 = mchunk 425 4 + mchunk 429 51 :=
      PhaseTail.mchunk_add 425 4 51
    _ = 0x1079dd146b087a1ad1fae67a04b702eddebfe + 0x1cdfb2b88fdd2138e35df88efcddc8935 := congrArg₂ (· + ·) block425 tail429
    _ = 0x1079f9f41dc109f7f333c9d7fd45ffcba7533 := by decide +kernel

private theorem tail421 : mchunk 421 59 = 0x9bcb5316b2306b36fc253d548fe0dcb421f9309f := by
  calc
    mchunk 421 59 = mchunk 421 4 + mchunk 425 55 :=
      PhaseTail.mchunk_add 421 4 55
    _ = 0x9bca4b7712ee8f265ca60a17f2610854253ebb6c + 0x1079f9f41dc109f7f333c9d7fd45ffcba7533 := congrArg₂ (· + ·) block421 tail425
    _ = 0x9bcb5316b2306b36fc253d548fe0dcb421f9309f := by decide +kernel

private theorem tail417 : mchunk 417 63 = 0x5f629eba2b3cb3624d4b471f1fd3c5c431a359c49fcb := by
  calc
    mchunk 417 63 = mchunk 417 4 + mchunk 421 59 :=
      PhaseTail.mchunk_add 417 4 59
    _ = 0x5f6202eed8260131e2144af9e27f35e354ef37cb6f2c + 0x9bcb5316b2306b36fc253d548fe0dcb421f9309f := congrArg₂ (· + ·) block417 tail421
    _ = 0x5f629eba2b3cb3624d4b471f1fd3c5c431a359c49fcb := by decide +kernel

private theorem tail413 : mchunk 413 67 = 0x3c864a040d66e8c5d4beb93d4dd712e89de6753263c88358 := by
  calc
    mchunk 413 67 = mchunk 413 4 + mchunk 417 63 :=
      PhaseTail.mchunk_add 413 4 63
    _ = 0x3c85eaa16eacbd89215c6bf206b7f314d822438f0a03e38d + 0x5f629eba2b3cb3624d4b471f1fd3c5c431a359c49fcb := congrArg₂ (· + ·) block413 tail417
    _ = 0x3c864a040d66e8c5d4beb93d4dd712e89de6753263c88358 := by decide +kernel

private theorem tail409 : mchunk 409 71 = 0x27d10da93c91f13f2a65d5528c6c7b7b5cd5ecba5464d4aa564c := by
  calc
    mchunk 409 71 = mchunk 409 4 + mchunk 413 67 :=
      PhaseTail.mchunk_add 409 4 67
    _ = 0x27d0d122f28de3d841a00093d32f2da449ed4ed3df3270e1d2f4 + 0x3c864a040d66e8c5d4beb93d4dd712e89de6753263c88358 := congrArg₂ (· + ·) block409 tail413
    _ = 0x27d10da93c91f13f2a65d5528c6c7b7b5cd5ecba5464d4aa564c := by decide +kernel

private theorem tail405 : mchunk 405 75 = 0x1b2ac855b3ee25613bd67dd5e83f0bb846c8cc2ce3c1e9abcb11c7df := by
  calc
    mchunk 405 75 = mchunk 405 4 + mchunk 409 71 :=
      PhaseTail.mchunk_add 405 4 71
    _ = 0x1b2aa084a644e8cf4a97537012ec7f4bcb4d6f56f7079546f6677193 + 0x27d10da93c91f13f2a65d5528c6c7b7b5cd5ecba5464d4aa564c := congrArg₂ (· + ·) block405 tail409
    _ = 0x1b2ac855b3ee25613bd67dd5e83f0bb846c8cc2ce3c1e9abcb11c7df := by decide +kernel

private theorem tail401 : mchunk 401 79 = 0x133b8984c8438ce8aea9433009bbf4b47d6f14b43331f61a77c909304602 := by
  calc
    mchunk 401 79 = mchunk 401 4 + mchunk 405 75 :=
      PhaseTail.mchunk_add 401 4 75
    _ = 0x133b6e59ffedd8fa894807598be60c7571b6cdeb670512588e1d3e1e7e23 + 0x1b2ac855b3ee25613bd67dd5e83f0bb846c8cc2ce3c1e9abcb11c7df := congrArg₂ (· + ·) block401 tail405
    _ = 0x133b8984c8438ce8aea9433009bbf4b47d6f14b43331f61a77c909304602 := by decide +kernel

private theorem tail397 : mchunk 397 83 = 0xe21e6329d849c7ba6d83f0c3ad4d63210ee32241714dc598adfb1923481ae3b := by
  calc
    mchunk 397 83 = mchunk 397 4 + mchunk 401 79 :=
      PhaseTail.mchunk_add 397 4 79
    _ = 0xe21d2f713ffd43819ef9062f7a4cc761c39b4b50260a92794c539c92b516839 + 0x133b8984c8438ce8aea9433009bbf4b47d6f14b43331f61a77c909304602 := congrArg₂ (· + ·) block397 tail401
    _ = 0xe21e6329d849c7ba6d83f0c3ad4d63210ee32241714dc598adfb1923481ae3b := by decide +kernel

private theorem tail393 : mchunk 393 87 = 0xac88d4f04521c45209fd93ba0a48c59f4f0cc391b492511f3cf7245c4c6dc62f7eb := by
  calc
    mchunk 393 87 = mchunk 393 4 + mchunk 397 83 :=
      PhaseTail.mchunk_add 393 4 83
    _ = 0xac87f2d1e1f7ec084243263619851851ebebb4ae9250dfd1775e7661334a7e149b0 + 0xe21e6329d849c7ba6d83f0c3ad4d63210ee32241714dc598adfb1923481ae3b := congrArg₂ (· + ·) block393 tail397
    _ = 0xac88d4f04521c45209fd93ba0a48c59f4f0cc391b492511f3cf7245c4c6dc62f7eb := by decide +kernel

private theorem tail389 : mchunk 389 91 = 0x88c223af3bd7479c3b24f21c2c985d98c17690bb590ebe01a86a8868393abf77651bc9a := by
  calc
    mchunk 389 91 = mchunk 389 4 + mchunk 393 87 :=
      PhaseTail.mchunk_add 389 4 87
    _ = 0x88c1772666e7027a76d2e81e98de534ffbd741ae957d096f574b4b7114de73099eec4af + 0xac88d4f04521c45209fd93ba0a48c59f4f0cc391b492511f3cf7245c4c6dc62f7eb := congrArg₂ (· + ·) block389 tail393
    _ = 0x88c223af3bd7479c3b24f21c2c985d98c17690bb590ebe01a86a8868393abf77651bc9a := by decide +kernel

private theorem tail385 : mchunk 385 95 = 0x70a7cb670e6c73bed30fbce07bedf2658f0067daa4c28280f0b77150e05a1227f432796b08d := by
  calc
    mchunk 385 95 = mchunk 385 4 + mchunk 389 91 :=
      PhaseTail.mchunk_add 385 4 91
    _ = 0x70a742a4eabd37e78b7381bb89d1c5cd3167a6641407297232b5c8e657f1d8ed34bb144f3f3 + 0x88c223af3bd7479c3b24f21c2c985d98c17690bb590ebe01a86a8868393abf77651bc9a := congrArg₂ (· + ·) block385 tail389
    _ = 0x70a7cb670e6c73bed30fbce07bedf2658f0067daa4c28280f0b77150e05a1227f432796b08d := by decide +kernel

private theorem tail381 : mchunk 381 99 = 0x607bfb467b00fbec481773d752fd6df6cf35eb620f862ea2ddaff19cec01483516b9b5285396258 := by
  calc
    mchunk 381 99 = mchunk 381 4 + mchunk 385 95 :=
      PhaseTail.mchunk_add 381 4 95
    _ = 0x607b8a9eaf99ed7fd458a0c7961cf208dcd05c61a7ab89e05b2f00e57ab067db0491c0f5da2b1cb + 0x70a7cb670e6c73bed30fbce07bedf2658f0067daa4c28280f0b77150e05a1227f432796b08d := congrArg₂ (· + ·) block381 tail385
    _ = 0x607bfb467b00fbec481773d752fd6df6cf35eb620f862ea2ddaff19cec01483516b9b5285396258 := by decide +kernel

private theorem tail377 : mchunk 377 103 = 0x55f3c2e4fb824b215fe4973f799315aa428c25065c290ea1e0d2779bc90658087474f190b47d6bd0e52 := by
  calc
    mchunk 377 103 = mchunk 377 4 + mchunk 381 99 :=
      PhaseTail.mchunk_add 377 4 99
    _ = 0x55f36269003bd02063f84f2805bbc2acd49555d070c6ff1bb22f99ebd7696c072c3fdad6ff55183abfa + 0x607bfb467b00fbec481773d752fd6df6cf35eb620f862ea2ddaff19cec01483516b9b5285396258 := congrArg₂ (· + ·) block377 tail381
    _ = 0x55f3c2e4fb824b215fe4973f799315aa428c25065c290ea1e0d2779bc90658087474f190b47d6bd0e52 := by decide +kernel

private theorem tail373 : mchunk 373 107 = 0x4fadf683d0b910c447d0f0386bddef4581c9b93d2112cd20542fef66c85fd6e4b72ccb7d0b8f406258c24e5 := by
  calc
    mchunk 373 107 = mchunk 373 4 + mchunk 377 103 :=
      PhaseTail.mchunk_add 373 4 103
    _ = 0x4fada0900dd41541fcaf9053d49e75b26c1f76b0fc0c70f7458e0e9450c40dde5f24570819fe8be4ecf1693 + 0x55f3c2e4fb824b215fe4973f799315aa428c25065c290ea1e0d2779bc90658087474f190b47d6bd0e52 := congrArg₂ (· + ·) block373 tail377
    _ = 0x4fadf683d0b910c447d0f0386bddef4581c9b93d2112cd20542fef66c85fd6e4b72ccb7d0b8f406258c24e5 := by decide +kernel

private theorem tail369 : mchunk 369 111 = 0x4ce64ddbeab696d8f46f1ec9fe214f53dd0db200682a44d4bc83cd273d9b30a2f9cd8fe49178b0b1a9f88449f18 := by
  calc
    mchunk 369 111 = mchunk 369 4 + mchunk 373 107 :=
      PhaseTail.mchunk_add 369 4 107
    _ = 0x4ce5fe2df432c61fe3aad6f90de8e375edc83036aeed23c1ef6378f74e34684322e8d8b7c5fba52269962b87a33 + 0x4fadf683d0b910c447d0f0386bddef4581c9b93d2112cd20542fef66c85fd6e4b72ccb7d0b8f406258c24e5 := congrArg₂ (· + ·) block369 tail373
    _ = 0x4ce64ddbeab696d8f46f1ec9fe214f53dd0db200682a44d4bc83cd273d9b30a2f9cd8fe49178b0b1a9f88449f18 := by decide +kernel

private theorem tail365 : mchunk 365 115 = 0x4d4d57c578d0baef7dcefb2a9bbeb8092c828ef7ef257df88ef39c119f07229db8c17999128fe705956f1cf5362c7ff := by
  calc
    mchunk 365 115 = mchunk 365 4 + mchunk 369 111 :=
      PhaseTail.mchunk_add 365 4 111
    _ = 0x4d4d0adf2af4d038e6f606bb7cf4b9e7dd2eb1ea3d2515ce4a1edf8dd1dfe502881e7fcb82ab558ce4bd72fcb1e28e7 + 0x4ce64ddbeab696d8f46f1ec9fe214f53dd0db200682a44d4bc83cd273d9b30a2f9cd8fe49178b0b1a9f88449f18 := congrArg₂ (· + ·) block365 tail369
    _ = 0x4d4d57c578d0baef7dcefb2a9bbeb8092c828ef7ef257df88ef39c119f07229db8c17999128fe705956f1cf5362c7ff := by decide +kernel

private theorem tail361 : mchunk 361 119 = 0x50f9cc93a2b3d54191e196d79fe6ac13a87a19689bcbf31161ba0c1eea439ced3ab11605461cacc6945bca0f9006e610854 := by
  calc
    mchunk 361 119 = mchunk 361 4 + mchunk 365 115 :=
      PhaseTail.mchunk_add 361 4 115
    _ = 0x50f97f464aee5c70d6f21908a4bc1054f070ece60cd403ebe3c17d2b4e31fde618135d43cc839a36ad5634a07311afe4055 + 0x4d4d57c578d0baef7dcefb2a9bbeb8092c828ef7ef257df88ef39c119f07229db8c17999128fe705956f1cf5362c7ff := congrArg₂ (· + ·) block361 tail365
    _ = 0x50f9cc93a2b3d54191e196d79fe6ac13a87a19689bcbf31161ba0c1eea439ced3ab11605461cacc6945bca0f9006e610854 := by decide +kernel

private theorem tail357 : mchunk 357 123 = 0x586f7e978e004aa4296c46e8177d5595903cdc8b237c4547488c961efb9bf859bfc93d824b8054cbd3387533ff3915cefabd606 := by
  calc
    mchunk 357 123 = mchunk 357 4 + mchunk 361 119 :=
      PhaseTail.mchunk_add 357 4 119
    _ = 0x586f2d9dc16ca7f0542ab50680a5b5aee42934110a13a97b557b3464ef7d0e1622dc02d1357b0eaf2671e0d8352985c814acdb2 + 0x50f9cc93a2b3d54191e196d79fe6ac13a87a19689bcbf31161ba0c1eea439ced3ab11605461cacc6945bca0f9006e610854 := congrArg₂ (· + ·) block357 tail361
    _ = 0x586f7e978e004aa4296c46e8177d5595903cdc8b237c4547488c961efb9bf859bfc93d824b8054cbd3387533ff3915cefabd606 := by decide +kernel

private theorem tail353 : mchunk 353 127 = 0x64bea873256935a299d29088429fde8157631b4d574abb1eb0526b68fbdce001c3846020d1c1be80b1a063db45ff6fd97f2ee05bc75 := by
  calc
    mchunk 353 127 = mchunk 353 4 + mchunk 357 123 :=
      PhaseTail.mchunk_add 353 4 123
    _ = 0x64be5003a6d1a7a24f2e671bfbb7c70401cd8b107abf97a26b0b22dc65bde465cb2aa057943f73005cd490a2d0cb70a0695fe59e66f + 0x586f7e978e004aa4296c46e8177d5595903cdc8b237c4547488c961efb9bf859bfc93d824b8054cbd3387533ff3915cefabd606 := congrArg₂ (· + ·) block353 tail357
    _ = 0x64bea873256935a299d29088429fde8157631b4d574abb1eb0526b68fbdce001c3846020d1c1be80b1a063db45ff6fd97f2ee05bc75 := by decide +kernel

private theorem tail349 : mchunk 349 131 = 0x77c632b5ac5ec094ddb08c601b6aee5d2639297fca407fcb391eaa63f15db983bfbf5e2dbf4bb469c195749d421df7fed95c09d69cd56d1 := by
  calc
    mchunk 349 131 = mchunk 349 4 + mchunk 353 127 :=
      PhaseTail.mchunk_add 349 4 127
    _ = 0x77c5cdf703eb9b2ba80df28d8ae2abbd47b7d21caef328807dfffa1185f4bda6dfbd9aa95f2ae2a80314c2fcde42b1ff69828aa7bc79a5c + 0x64bea873256935a299d29088429fde8157631b4d574abb1eb0526b68fbdce001c3846020d1c1be80b1a063db45ff6fd97f2ee05bc75 := congrArg₂ (· + ·) block349 tail353
    _ = 0x77c632b5ac5ec094ddb08c601b6aee5d2639297fca407fcb391eaa63f15db983bfbf5e2dbf4bb469c195749d421df7fed95c09d69cd56d1 := by decide +kernel

private theorem tail345 : mchunk 345 135 = 0x94b018ce330b1186a768b69ba28ad07caf2370aaf4792e61ce001784e241eb51adc8520f26af3613a4d36642d6eeb7b46610afea22b2a01d7a0 := by
  calc
    mchunk 345 135 = mchunk 345 4 + mchunk 349 131 :=
      PhaseTail.mchunk_add 345 4 131
    _ = 0x94afa10800556527e6d3d8eb162ab511c0c64a71caf964214e34de6637ddf9f3f444924fc88176c7f069a4ad625175966e11d68e18dc03480cf + 0x77c632b5ac5ec094ddb08c601b6aee5d2639297fca407fcb391eaa63f15db983bfbf5e2dbf4bb469c195749d421df7fed95c09d69cd56d1 := congrArg₂ (· + ·) block345 tail349
    _ = 0x94b018ce330b1186a768b69ba28ad07caf2370aaf4792e61ce001784e241eb51adc8520f26af3613a4d36642d6eeb7b46610afea22b2a01d7a0 := by decide +kernel

private theorem tail341 : mchunk 341 139 = 0xc0d64f90e388e05f71b94087ac64528dcf53ffa298de2942454517fb25afa6a4d62ed78cdb381451a38fa1389af5523486e03465da1930d02d85d7d := by
  calc
    mchunk 341 139 = mchunk 341 4 + mchunk 345 135 :=
      PhaseTail.mchunk_add 341 4 135
    _ = 0xc0d5bae0cabaad546032991ef5c8b002fed7507f283334c916e349fb0e2ac462eadd29c48928eda26d7bfc6534b27b45cf2bce552a2f0e1d8d685dd + 0x94b018ce330b1186a768b69ba28ad07caf2370aaf4792e61ce001784e241eb51adc8520f26af3613a4d36642d6eeb7b46610afea22b2a01d7a0 := congrArg₂ (· + ·) block341 tail345
    _ = 0xc0d64f90e388e05f71b94087ac64528dcf53ffa298de2942454517fb25afa6a4d62ed78cdb381451a38fa1389af5523486e03465da1930d02d85d7d := by decide +kernel

private theorem tail337 : mchunk 337 143 = 0x1056c96d2719a9e4ba40eec92c7b122c177c052490bd7d6da795d668cce72ef6cd63fb4d5c2ae3acd427695d7fff3a5af5d5737a7e298dd14337e4da33e5 := by
  calc
    mchunk 337 143 = mchunk 337 4 + mchunk 341 139 :=
      PhaseTail.mchunk_add 337 4 139
    _ = 0x1056bd5fc2209bac2c3af7ad98729765d253282f50c353dfc501b2147b677c9bd2f9adea6eb215f952e24f2485ebb0aba0b22b0c7ae3302fb02ae201d668 + 0xc0d64f90e388e05f71b94087ac64528dcf53ffa298de2942454517fb25afa6a4d62ed78cdb381451a38fa1389af5523486e03465da1930d02d85d7d := congrArg₂ (· + ·) block337 tail341
    _ = 0x1056c96d2719a9e4ba40eec92c7b122c177c052490bd7d6da795d668cce72ef6cd63fb4d5c2ae3acd427695d7fff3a5af5d5737a7e298dd14337e4da33e5 := by decide +kernel

private theorem tail333 : mchunk 333 147 = 0x172aaa188294df3255bd624181aab1fa92c9a68c15642e77eeb543ed470f3e393ced6a86f0566afc91be45cc43c2fe758eb020dbc06408f3bce6ee95313e4cae := by
  calc
    mchunk 333 147 = mchunk 333 4 + mchunk 337 143 :=
      PhaseTail.mchunk_add 333 4 143
    _ = 0x172a99c1b927b818abd8a80092e1857f809d8f10103f9dba71479c5770a671520df69d22f5090ed1ae1171a4da657e7654552b064ce98aca2f15ab5d4c6418c9 + 0x1056c96d2719a9e4ba40eec92c7b122c177c052490bd7d6da795d668cce72ef6cd63fb4d5c2ae3acd427695d7fff3a5af5d5737a7e298dd14337e4da33e5 := congrArg₂ (· + ·) block333 tail337
    _ = 0x172aaa188294df3255bd624181aab1fa92c9a68c15642e77eeb543ed470f3e393ced6a86f0566afc91be45cc43c2fe758eb020dbc06408f3bce6ee95313e4cae := by decide +kernel

private theorem tail329 : mchunk 329 151 = 0x225fc94a0e0b5297190ee840d0e0657f10ab5284008743bd593c8df12d90c7503e7582d3dd04d4c95e13cf5d9c163bc2cc157caf042cfbf349eea1ac95f2ffb350ff := by
  calc
    mchunk 329 151 = mchunk 329 4 + mchunk 333 147 :=
      PhaseTail.mchunk_add 329 4 147
    _ = 0x225fb21f63f2d00239dc92836e9ee3d45eb0bfba59fb2e592ac49f3be9a38041003c45e6727de472f3173d9f5649f7ffcd9fedfee3513b8f40fae4c5a75dce750451 + 0x172aaa188294df3255bd624181aab1fa92c9a68c15642e77eeb543ed470f3e393ced6a86f0566afc91be45cc43c2fe758eb020dbc06408f3bce6ee95313e4cae := congrArg₂ (· + ·) block329 tail333
    _ = 0x225fc94a0e0b5297190ee840d0e0657f10ab5284008743bd593c8df12d90c7503e7582d3dd04d4c95e13cf5d9c163bc2cc157caf042cfbf349eea1ac95f2ffb350ff := by decide +kernel

private theorem tail325 : mchunk 325 155 = 0x3567d51dda98ff5be8b8dd3b51d4e467ec75511b9765ffbcf37e78be81d61ea0d8815103f7b78e90a0521be24940dda19ace37ad0a838e79a023cf46196a7bc9e06fa6b9 := by
  calc
    mchunk 325 155 = mchunk 325 4 + mchunk 329 151 :=
      PhaseTail.mchunk_add 325 4 151
    _ = 0x3567b2be114ef1509621c42c6994138786f6407044e1ff35afc11f81f3e4f1101131128e74e3b18bcb88bdce79e3418b5f0b6b978dd48a4ca430855777bde5d6e0bc55ba + 0x225fc94a0e0b5297190ee840d0e0657f10ab5284008743bd593c8df12d90c7503e7582d3dd04d4c95e13cf5d9c163bc2cc157caf042cfbf349eea1ac95f2ffb350ff := congrArg₂ (· + ·) block325 tail329
    _ = 0x3567d51dda98ff5be8b8dd3b51d4e467ec75511b9765ffbcf37e78be81d61ea0d8815103f7b78e90a0521be24940dda19ace37ad0a838e79a023cf46196a7bc9e06fa6b9 := by decide +kernel

private theorem tail321 : mchunk 321 159 = 0x56ef0791e064a2444beeee5933d43ada90a1ad237df022bfe3cfeb7e7c7bd50d98a2261d89cf5e0888b78ac5e7559259523c3acec3e32976b5bcf3417ae861949410f7850270 := by
  calc
    mchunk 321 159 = mchunk 321 4 + mchunk 325 155 :=
      PhaseTail.mchunk_add 321 4 155
    _ = 0x56eed22a0b46c7ab4c9305a05698e905ac39c0ae2cd48b59e412f80003bd53377a014d9c38cb6650fa26ea73cb734918749aa0008c361ef32743531daba2482a184717155bb7 + 0x3567d51dda98ff5be8b8dd3b51d4e467ec75511b9765ffbcf37e78be81d61ea0d8815103f7b78e90a0521be24940dda19ace37ad0a838e79a023cf46196a7bc9e06fa6b9 := congrArg₂ (· + ·) block321 tail325
    _ = 0x56ef0791e064a2444beeee5933d43ada90a1ad237df022bfe3cfeb7e7c7bd50d98a2261d89cf5e0888b78ac5e7559259523c3acec3e32976b5bcf3417ae861949410f7850270 := by decide +kernel

private theorem tail317 : mchunk 317 163 = 0x945b0bccba822b2324a296b042470e2b3ddabee2c3552680c01a2f72d0cf9681a2ad87489ae2a1d2b1dfbbc50bedbcd1424726eddecfc888ebbb6f267a15934566e73ece3dc7d0ce := by
  calc
    mchunk 317 163 = mchunk 317 4 + mchunk 321 159 :=
      PhaseTail.mchunk_add 317 4 159
    _ = 0x945ab4ddb2f04abe825e4ac153edda5703002e411631a8909d5a4ba2e5511a05cd9feea674c5180353d7330d8127d57bafedd4b1a40104a5c244b96986d4185d0552aabd4642ce5e + 0x56ef0791e064a2444beeee5933d43ada90a1ad237df022bfe3cfeb7e7c7bd50d98a2261d89cf5e0888b78ac5e7559259523c3acec3e32976b5bcf3417ae861949410f7850270 := congrArg₂ (· + ·) block317 tail321
    _ = 0x945b0bccba822b2324a296b042470e2b3ddabee2c3552680c01a2f72d0cf9681a2ad87489ae2a1d2b1dfbbc50bedbcd1424726eddecfc888ebbb6f267a15934566e73ece3dc7d0ce := by decide +kernel

private theorem tail313 : mchunk 313 167 = 0x10996957972661e9f1dd97bff36aedb6ae54a011366ae91ff9f1a80ec0346ad0952a3aee14dcd0e84c7c58d099df2eb0ac8bda8000a1d8d84bd8ff5a9aa764c1baa736cd4bc457ccde9d2 := by
  calc
    mchunk 313 167 = mchunk 313 4 + mchunk 317 163 :=
      PhaseTail.mchunk_add 313 4 163
    _ = 0x10996011e6699641cf2b6575c9ffe9923d71ec338a7cbceaa7899c0d1d3d3dc39bc220c33c68473a225f2db29e22ddf1d0bec65b8e32faeb4f50709ee3b4fd206172e05ed7d773f061904 + 0x945b0bccba822b2324a296b042470e2b3ddabee2c3552680c01a2f72d0cf9681a2ad87489ae2a1d2b1dfbbc50bedbcd1424726eddecfc888ebbb6f267a15934566e73ece3dc7d0ce := congrArg₂ (· + ·) block313 tail317
    _ = 0x10996957972661e9f1dd97bff36aedb6ae54a011366ae91ff9f1a80ec0346ad0952a3aee14dcd0e84c7c58d099df2eb0ac8bda8000a1d8d84bd8ff5a9aa764c1baa736cd4bc457ccde9d2 := by decide +kernel

private theorem tail309 : mchunk 309 171 = 0x1f31882b3b1643361a590631db6215e2daa07d26e6647b735bba7d23acbd473630f86e658d0babfc90f48360057ad15117f6ea922fb01d3c383490a3e0613dac38cee115829e2eda4e8923c90 := by
  calc
    mchunk 309 171 = mchunk 309 4 + mchunk 313 167 :=
      PhaseTail.mchunk_add 309 4 167
    _ = 0x1f317791d1beac0fb86f145443a22277ece9ced246534508729a833204ae8701c627d93b521d971fc00c36e3acaa3771e9463e0655301c9a5f5c44cae106a304d40d266e4bd0e315f6bc452be + 0x10996957972661e9f1dd97bff36aedb6ae54a011366ae91ff9f1a80ec0346ad0952a3aee14dcd0e84c7c58d099df2eb0ac8bda8000a1d8d84bd8ff5a9aa764c1baa736cd4bc457ccde9d2 := congrArg₂ (· + ·) block309 tail313
    _ = 0x1f31882b3b1643361a590631db6215e2daa07d26e6647b735bba7d23acbd473630f86e658d0babfc90f48360057ad15117f6ea922fb01d3c383490a3e0613dac38cee115829e2eda4e8923c90 := by decide +kernel

private theorem tail305 : mchunk 305 175 = 0x3d92f903c4d371d42a0d65c6eac5757514ce6e63a49d39c77ce308787876de4f23799e1d137e6e69a787a86707db51507d3b783bc4c4f2435191b477ff82db2f6eae42563180a3c5dfe7eb727f4d4 := by
  calc
    mchunk 305 175 = mchunk 305 4 + mchunk 309 171 :=
      PhaseTail.mchunk_add 305 4 171
    _ = 0x3d92d9d23ca836bde6d74b6de4939a12feeb93c327765363016facbdfb533191dc436d24a518e15dfb8b1772847b4bd5abea6044da32c29334557c436edeface31020987506b2127b10d9ce95b844 + 0x1f31882b3b1643361a590631db6215e2daa07d26e6647b735bba7d23acbd473630f86e658d0babfc90f48360057ad15117f6ea922fb01d3c383490a3e0613dac38cee115829e2eda4e8923c90 := congrArg₂ (· + ·) block305 tail309
    _ = 0x3d92f903c4d371d42a0d65c6eac5757514ce6e63a49d39c77ce308787876de4f23799e1d137e6e69a787a86707db51507d3b783bc4c4f2435191b477ff82db2f6eae42563180a3c5dfe7eb727f4d4 := by decide +kernel

private theorem tail301 : mchunk 301 179 = 0x7fc20db338e662c580c5041128874e3d6c3e72d5ee6ace49a765294e15abde8f773f479a5270861c731f02b8ee2aa164c9471373fc4087fd2919523308cca0b245570958504b6999a31cb23d9df11b0bb := by
  calc
    mchunk 301 179 = mchunk 301 4 + mchunk 305 175 :=
      PhaseTail.mchunk_add 301 4 175
    _ = 0x7fc1d0203fe29df20ef0da03c2c06377f6c95e07800729ac6d9dac6b0d33661898f02420b453729e04b55b3145c3998977f696388404c33836d600a15454a12f6a279aaa0df53818ff56d255b27e9bbe7 + 0x3d92f903c4d371d42a0d65c6eac5757514ce6e63a49d39c77ce308787876de4f23799e1d137e6e69a787a86707db51507d3b783bc4c4f2435191b477ff82db2f6eae42563180a3c5dfe7eb727f4d4 := congrArg₂ (· + ·) block301 tail305
    _ = 0x7fc20db338e662c580c5041128874e3d6c3e72d5ee6ace49a765294e15abde8f773f479a5270861c731f02b8ee2aa164c9471373fc4087fd2919523308cca0b245570958504b6999a31cb23d9df11b0bb := by decide +kernel

private theorem tail297 : mchunk 297 183 = 0x116d44e888846468fd493cbcb035da743cf8743527d34df4f8269da422ca0152315a66e8dc0051cf45b10326ac6a8b6a8df1925d2472d52cc775b8ab81c2a4384c83d09641ce6538eec87a12edb3b02cb88d52 := by
  calc
    mchunk 297 183 = mchunk 297 4 + mchunk 301 179 :=
      PhaseTail.mchunk_add 297 4 179
    _ = 0x116d3cec67a930da971ce4b05ff4c7ebc8149d7140a5ef0e4b42032dd0351ff773716f74e786aca83d4f3bf4bc3efc87e3db45c8b33b9568bef5e619ec9f73ab8278ac40d138e034382edfe1228fd64da6dc97 + 0x7fc20db338e662c580c5041128874e3d6c3e72d5ee6ace49a765294e15abde8f773f479a5270861c731f02b8ee2aa164c9471373fc4087fd2919523308cca0b245570958504b6999a31cb23d9df11b0bb := congrArg₂ (· + ·) block297 tail301
    _ = 0x116d44e888846468fd493cbcb035da743cf8743527d34df4f8269da422ca0152315a66e8dc0051cf45b10326ac6a8b6a8df1925d2472d52cc775b8ab81c2a4384c83d09641ce6538eec87a12edb3b02cb88d52 := by decide +kernel

private theorem tail293 : mchunk 293 187 = 0x28090181549e24df5d34990f6e8ae0a010f24f851ee3fb677193cbf3dfe0fe019f49286cbff6e594a49e5d383eb783e21f7ecd3ca3996a5803183a2a18a84ad3fdba895d9b028715d452334453f9c6f9f1a2889d05 := by
  calc
    mchunk 293 187 = mchunk 293 4 + mchunk 297 183 :=
      PhaseTail.mchunk_add 293 4 183
    _ = 0x2808f0140fb59c5af8cb9bc631ce306a367e128caaaed394239ed3cd423cdb379df6f712590e099452cf17873b90d77794143f4b113c45e52deb72b45ffcc91159823cd9ca6c45476f19447bd9e6d9464175d00fb3 + 0x116d44e888846468fd493cbcb035da743cf8743527d34df4f8269da422ca0152315a66e8dc0051cf45b10326ac6a8b6a8df1925d2472d52cc775b8ab81c2a4384c83d09641ce6538eec87a12edb3b02cb88d52 := congrArg₂ (· + ·) block293 tail297
    _ = 0x28090181549e24df5d34990f6e8ae0a010f24f851ee3fb677193cbf3dfe0fe019f49286cbff6e594a49e5d383eb783e21f7ecd3ca3996a5803183a2a18a84ad3fdba895d9b028715d452334453f9c6f9f1a2889d05 := by decide +kernel

private theorem tail289 : mchunk 289 191 = 0x60e2bbc40988a338e104ff0f96fb57862d614b3b0b153ecc411e4332cee10b056ccbb0b13a151bf9caba3da9278d168bb57fc91aca3b08a689785bf4d45a9ceda9104dedea192f7d81c2a41ad91ddde49999ff1759eb69 := by
  calc
    mchunk 289 191 = mchunk 289 4 + mchunk 293 187 :=
      PhaseTail.mchunk_add 289 4 187
    _ = 0x60e293bb08074e9abc25a1dafdebe8fb4cc13a48bb901fe845b6d19f02ed2b246eca116811a85c02e525990aca54d7d4319da99bfcfe650d1f2058dc9a3084455e3c503360bb947afaaccfc8a5d989ead2a00d74d14e64 + 0x28090181549e24df5d34990f6e8ae0a010f24f851ee3fb677193cbf3dfe0fe019f49286cbff6e594a49e5d383eb783e21f7ecd3ca3996a5803183a2a18a84ad3fdba895d9b028715d452334453f9c6f9f1a2889d05 := congrArg₂ (· + ·) block289 tail293
    _ = 0x60e2bbc40988a338e104ff0f96fb57862d614b3b0b153ecc411e4332cee10b056ccbb0b13a151bf9caba3da9278d168bb57fc91aca3b08a689785bf4d45a9ceda9104dedea192f7d81c2a41ad91ddde49999ff1759eb69 := by decide +kernel

private theorem tail285 : mchunk 285 195 = 0xf72c79e394caa9a046a1b27c73f83bf97bcf42193770edf2956ce51e29e9140cfa9c658cfec7f7f40dd740b26639520c0f62e5a1d0dce19e33689cac0bcf32e9756ed26435fb146530550a98b7a667fd1a226d26f7e999ff3c := by
  calc
    mchunk 285 195 = mchunk 285 4 + mchunk 289 191 :=
      PhaseTail.mchunk_add 285 4 191
    _ = 0xf72c1900d906a017a368d17774e8a4fe244914b7ec35e2dd56a0a3ffe6b6452bef96f8c14e16bddef1dd75f828902a7ef8d7302207c217632ac21333afda5e8ed8812953e80d2a4c00d788d6138b8edf3c3dd38cf8d24013d3 + 0x60e2bbc40988a338e104ff0f96fb57862d614b3b0b153ecc411e4332cee10b056ccbb0b13a151bf9caba3da9278d168bb57fc91aca3b08a689785bf4d45a9ceda9104dedea192f7d81c2a41ad91ddde49999ff1759eb69 := congrArg₂ (· + ·) block285 tail289
    _ = 0xf72c79e394caa9a046a1b27c73f83bf97bcf42193770edf2956ce51e29e9140cfa9c658cfec7f7f40dd740b26639520c0f62e5a1d0dce19e33689cac0bcf32e9756ed26435fb146530550a98b7a667fd1a226d26f7e999ff3c := by decide +kernel

private theorem tail281 : mchunk 281 199 = 0x29949c85b06205a59cf49fe6af1b676e94e0406f1a896571a41ac590f2e0d9073a72012da9f86a5272cf55626f4c74ffca7731f4dfedc09a6118c2fbb2d2219d2c19681b5f2a50d394c6600a34ebe94498572d6b0b018c259d7a14e := by
  calc
    mchunk 281 199 = mchunk 281 4 + mchunk 285 195 :=
      PhaseTail.mchunk_add 281 4 195
    _ = 0x29948d12e8c3cc58f25a9b7c93f3a02f1120a8b22667d1fa953b9c3a248ef668a9313183e39f9a65f3501484fb414e9c355670feb193a38c92fedfc5290760e038ead0c472040d73e3800d04e4425dca31d75bc8e42f1ca703da212 + 0xf72c79e394caa9a046a1b27c73f83bf97bcf42193770edf2956ce51e29e9140cfa9c658cfec7f7f40dd740b26639520c0f62e5a1d0dce19e33689cac0bcf32e9756ed26435fb146530550a98b7a667fd1a226d26f7e999ff3c := congrArg₂ (· + ·) block281 tail285
    _ = 0x29949c85b06205a59cf49fe6af1b676e94e0406f1a896571a41ac590f2e0d9073a72012da9f86a5272cf55626f4c74ffca7731f4dfedc09a6118c2fbb2d2219d2c19681b5f2a50d394c6600a34ebe94498572d6b0b018c259d7a14e := by decide +kernel

private theorem tail277 : mchunk 277 203 = 0x762bd5bfae3561f5ce7623dab6865911192c12b17b846a8b9d8e0145856097797ebcbb78b1fb5d3fd6c399e8d01117a54a1be0a603bf803fa2a6c5e60e03fe13e946221b065b190b533cd1daf3e2c567b82e6e3eb4adfa5c06f0bd464ad := by
  calc
    mchunk 277 203 = mchunk 277 4 + mchunk 281 199 :=
      PhaseTail.mchunk_add 277 4 199
    _ = 0x762bac2b11afb193c8d086e6169fa9f5b1bd7dd13b155002381c5d2abfcfa498a5b58106b0cdb3476c7127197aaea858d51c162ed1caa051e20c64cd4b084b41c7a8f6019e3fb9e102693d1493d8907bcee9d5e78742ef5a7acb1fcc35f + 0x29949c85b06205a59cf49fe6af1b676e94e0406f1a896571a41ac590f2e0d9073a72012da9f86a5272cf55626f4c74ffca7731f4dfedc09a6118c2fbb2d2219d2c19681b5f2a50d394c6600a34ebe94498572d6b0b018c259d7a14e := congrArg₂ (· + ·) block277 tail281
    _ = 0x762bd5bfae3561f5ce7623dab6865911192c12b17b846a8b9d8e0145856097797ebcbb78b1fb5d3fd6c399e8d01117a54a1be0a603bf803fa2a6c5e60e03fe13e946221b065b190b533cd1daf3e2c567b82e6e3eb4adfa5c06f0bd464ad := by decide +kernel

private theorem tail273 : mchunk 273 207 = 0x162e6cd86d830eb6791c59d19e74982a017e1b9b3c0ec67f5f893a4c9d21cc8dc710f383fde3612e9f1b98d74a945a3177f62a5e52f93d0cafe96aa4218b49ca6e528c68035258dd46557fb562e4e73068a72f8269219fa3749e62ba5b92684d := by
  calc
    mchunk 273 207 = mchunk 273 4 + mchunk 277 203 :=
      PhaseTail.mchunk_add 273 4 203
    _ = 0x162e6575b02713d322fcfcea3c36ecc19bed0a087ae3aec718e08073bd0d7437bd995b98322bd60ee9479b6b10f5cd30667bd5bc94eedcd0b7e57079b52ce8ea2e714dd3a130a87794c4ca8195c737f23c50b3ff823db45894f8a24b4fbe03a0 + 0x762bd5bfae3561f5ce7623dab6865911192c12b17b846a8b9d8e0145856097797ebcbb78b1fb5d3fd6c399e8d01117a54a1be0a603bf803fa2a6c5e60e03fe13e946221b065b190b533cd1daf3e2c567b82e6e3eb4adfa5c06f0bd464ad := congrArg₂ (· + ·) block273 tail277
    _ = 0x162e6cd86d830eb6791c59d19e74982a017e1b9b3c0ec67f5f893a4c9d21cc8dc710f383fde3612e9f1b98d74a945a3177f62a5e52f93d0cafe96aa4218b49ca6e528c68035258dd46557fb562e4e73068a72f8269219fa3749e62ba5b92684d := by decide +kernel

private theorem tail269 : mchunk 269 211 = 0x4675308c73663a890d1ba61b222d19d55ff4f66277c21ef04d1c07d20ed1a67bdba279c242dbdebb912d91cc56a4ce3368674d393a26a15c20beaee6b03081c50e27096ab154cbd0b797a2afbb2110044d3add5eb7cce42edd788623d422af94e4b6 := by
  calc
    mchunk 269 211 = mchunk 269 4 + mchunk 273 207 :=
      PhaseTail.mchunk_add 269 4 207
    _ = 0x46751a5e068dcd05fe652cfec85b7b60c7caf4e45c26e2e1869ca848d485095a0f14b2b14f57e0d82ffef2b0bdcd839f0e35d5430fc84e62e3b1fefd458c6039c45c9b1824ecc87e5eba5c5a3b6bad1f660a74b7884a7b0d3dd51185716854027c69 + 0x162e6cd86d830eb6791c59d19e74982a017e1b9b3c0ec67f5f893a4c9d21cc8dc710f383fde3612e9f1b98d74a945a3177f62a5e52f93d0cafe96aa4218b49ca6e528c68035258dd46557fb562e4e73068a72f8269219fa3749e62ba5b92684d := congrArg₂ (· + ·) block269 tail273
    _ = 0x4675308c73663a890d1ba61b222d19d55ff4f66277c21ef04d1c07d20ed1a67bdba279c242dbdebb912d91cc56a4ce3368674d393a26a15c20beaee6b03081c50e27096ab154cbd0b797a2afbb2110044d3add5eb7cce42edd788623d422af94e4b6 := by decide +kernel

private theorem tail265 : mchunk 265 215 = 0xeceac5b361788b55901d7cda5c80ccbe6f36a15f4a764ace08ec5a8a2414f44337da718445333163a47c781006179a157d3f851b633f4a8eff14048a89ae3a050008acf1e1c617ab4fa06d08a075c2204f287a12abd8a12604607105a59255b38cd9c4b7 := by
  calc
    mchunk 265 215 = mchunk 265 4 + mchunk 269 211 :=
      PhaseTail.mchunk_add 265 4 211
    _ = 0xecea7f3e30ec17ef55946fbeb665aa915561416a5413d30be9fc0d6e1c42e571915e95e1cb70ee87c5c0e6e2744b4370af0c1cb4160610685db7e3cbdac789d47e439ecad85b665683cfb570fdc606ff3f242cd7ce79e9592031938d1f6e8190dd44e001 + 0x4675308c73663a890d1ba61b222d19d55ff4f66277c21ef04d1c07d20ed1a67bdba279c242dbdebb912d91cc56a4ce3368674d393a26a15c20beaee6b03081c50e27096ab154cbd0b797a2afbb2110044d3add5eb7cce42edd788623d422af94e4b6 := congrArg₂ (· + ·) block265 tail269
    _ = 0xeceac5b361788b55901d7cda5c80ccbe6f36a15f4a764ace08ec5a8a2414f44337da718445333163a47c781006179a157d3f851b633f4a8eff14048a89ae3a050008acf1e1c617ab4fa06d08a075c2204f287a12abd8a12604607105a59255b38cd9c4b7 := by decide +kernel

private theorem tail261 : mchunk 261 219 = 0x34c148857f4369aea08faca43ce08a857537adaa6c05f67f0d45508dd614a8c7cecea47aac21b3a5aa65f1c2045df804e35a44ba0906a0f952abee987dc59eb338bd0419a7495d8a17b2aa1cd913075fa18aa0f40537ba09e9bd13ab2c633a6763d97235ec561 := by
  calc
    mchunk 261 219 = mchunk 261 4 + mchunk 265 215 :=
      PhaseTail.mchunk_add 261 4 215
    _ = 0x34c139b6d2e8339717da53a26512e4bd686bc6b701f001d7a8986fff106c06867f8a70fd05096f52774fb77a3cdcf7a369b8ece610b4eac55e02fea73d7cf618551cb4191c7a3f6db637f522d2427d5845689c017d968f4c5faab3652552e00e3e7e3968500aa + 0xeceac5b361788b55901d7cda5c80ccbe6f36a15f4a764ace08ec5a8a2414f44337da718445333163a47c781006179a157d3f851b633f4a8eff14048a89ae3a050008acf1e1c617ab4fa06d08a075c2204f287a12abd8a12604607105a59255b38cd9c4b7 := congrArg₂ (· + ·) block261 tail265
    _ = 0x34c148857f4369aea08faca43ce08a857537adaa6c05f67f0d45508dd614a8c7cecea47aac21b3a5aa65f1c2045df804e35a44ba0906a0f952abee987dc59eb338bd0419a7495d8a17b2aa1cd913075fa18aa0f40537ba09e9bd13ab2c633a6763d97235ec561 := by decide +kernel

private theorem tail257 : mchunk 257 223 = 0xc754f0379e5e0dcee7f17a07056fd1c04ce7d957f4b2f890941c61c85492dd78e7fbe69b6b5ff5275029e2b2db40563b322e02102690a85475f4e97dd13cf3a2ded0408e0fe13717f9969fd49acfea013c757f6b60f17d962cc6734326c927395eef14212ebfa4810 := by
  calc
    mchunk 257 223 = mchunk 257 4 + mchunk 261 219 :=
      PhaseTail.mchunk_add 257 4 219
    _ = 0xc754bb7655d88e8b7e42d97758cb94dfc262642047088c8a9d9d5483040507643f3417ccc6e549059c84384ce97e51dd3a291eb5e1d69f4dd4fb96d1e2a475dd401d07d10bc78fce9c0c8821f0b310ee3515dde0bffd785e72bc8986131dfad62487b047bc89b82af + 0x34c148857f4369aea08faca43ce08a857537adaa6c05f67f0d45508dd614a8c7cecea47aac21b3a5aa65f1c2045df804e35a44ba0906a0f952abee987dc59eb338bd0419a7495d8a17b2aa1cd913075fa18aa0f40537ba09e9bd13ab2c633a6763d97235ec561 := congrArg₂ (· + ·) block257 tail261
    _ = 0xc754f0379e5e0dcee7f17a07056fd1c04ce7d957f4b2f890941c61c85492dd78e7fbe69b6b5ff5275029e2b2db40563b322e02102690a85475f4e97dd13cf3a2ded0408e0fe13717f9969fd49acfea013c757f6b60f17d962cc6734326c927395eef14212ebfa4810 := by decide +kernel

private theorem tail253 : mchunk 253 227 = 0x31f86fd92cf3ea2d973d23408564b1fca141241a4eb14d415f4a2b080f99fbbc6e3df053488318fb3232efdb2cb000c49f62f056fadf843a6e27a8b035b41f5004b030d7878684ba9e18d28dd128a6fa6027d83d511cbd58008b38f026993ced4d7a5dedb1ae79787e96f7 := by
  calc
    mchunk 253 227 = mchunk 253 4 + mchunk 257 223 :=
      PhaseTail.mchunk_add 253 4 223
    _ = 0x31f86363ddf07047b66034c16dc441a5a4251f4bd11bcdf62fc121c6497d7673406661d38a19624532e07ad88e84d31099ff3d341abe81d163a26150e71c423c357602ea837da3bc8aa752f4672b5d4d6187c475f9260748e8b1d623bf650a80bb06c7fec06c668c844ee7 + 0xc754f0379e5e0dcee7f17a07056fd1c04ce7d957f4b2f890941c61c85492dd78e7fbe69b6b5ff5275029e2b2db40563b322e02102690a85475f4e97dd13cf3a2ded0408e0fe13717f9969fd49acfea013c757f6b60f17d962cc6734326c927395eef14212ebfa4810 := congrArg₂ (· + ·) block253 tail257
    _ = 0x31f86fd92cf3ea2d973d23408564b1fca141241a4eb14d415f4a2b080f99fbbc6e3df053488318fb3232efdb2cb000c49f62f056fadf843a6e27a8b035b41f5004b030d7878684ba9e18d28dd128a6fa6027d83d511cbd58008b38f026993ced4d7a5dedb1ae79787e96f7 := by decide +kernel

private theorem tail249 : mchunk 249 231 = 0xd4fbc0ee905c0b4180cc39e916f00f7a997dd71261f1c806093b92662b1eaf0180cfd0e495f4e56165ef1e2228e240c9b1fcff6242aee91d708d9ebb4a2c810b196397f2056434d74e2b6649022d1956674f8be92489e417df69d4478e8e1cdb4c1ea906ff0916f2325730e69c := by
  calc
    mchunk 249 231 = mchunk 249 4 + mchunk 253 227 :=
      PhaseTail.mchunk_add 249 4 227
    _ = 0xd4fb8ef62082de4d969ea2abf3af8a15e78135d13dd77954bbfa331c00169f67851362a6a5a19cde4cf3ebef39071419b1385fff5257ee3dec533093a17c4b56fa139341d48cad50c970c8302f9f482dc0552bc14c4c92fb2211d3bc559df6420f315b8ca11b6543b8deb24fa5 + 0x31f86fd92cf3ea2d973d23408564b1fca141241a4eb14d415f4a2b080f99fbbc6e3df053488318fb3232efdb2cb000c49f62f056fadf843a6e27a8b035b41f5004b030d7878684ba9e18d28dd128a6fa6027d83d511cbd58008b38f026993ced4d7a5dedb1ae79787e96f7 := congrArg₂ (· + ·) block249 tail253
    _ = 0xd4fbc0ee905c0b4180cc39e916f00f7a997dd71261f1c806093b92662b1eaf0180cfd0e495f4e56165ef1e2228e240c9b1fcff6242aee91d708d9ebb4a2c810b196397f2056434d74e2b6649022d1956674f8be92489e417df69d4478e8e1cdb4c1ea906ff0916f2325730e69c := by decide +kernel

private theorem tail245 : mchunk 245 235 = 0x3c59b184f60d5dfd9604dd12414b9ab77269c7b13f40a23490cabf79a7a8a07d9cec2a708535a5ab20d1bbc3d7b6fed336e48070476d27fe08f7fe7ee975fd283ea705ae25b5e4f6434de80d15ddc7079a60838d6d1524fd0dff1701b666f03f39fa867faf3e35f5aaf1d3a9167fbbc := by
  calc
    mchunk 245 235 = mchunk 245 4 + mchunk 249 231 :=
      PhaseTail.mchunk_add 245 4 231
    _ = 0x3c59a43539fe74f7d550c5057dad094871721e1961cf7c15744a5ee5ee823dcbb1fc126388275c4bd27ba564e5d4dc4512d7e550777703d31a6627760f8a488576965417ec36c4a00000732a5f7936e4c8cb1d18745692b46fbd990b19227756582cd1bdc4adc6051982b083a371520 + 0xd4fbc0ee905c0b4180cc39e916f00f7a997dd71261f1c806093b92662b1eaf0180cfd0e495f4e56165ef1e2228e240c9b1fcff6242aee91d708d9ebb4a2c810b196397f2056434d74e2b6649022d1956674f8be92489e417df69d4478e8e1cdb4c1ea906ff0916f2325730e69c := congrArg₂ (· + ·) block245 tail249
    _ = 0x3c59b184f60d5dfd9604dd12414b9ab77269c7b13f40a23490cabf79a7a8a07d9cec2a708535a5ab20d1bbc3d7b6fed336e48070476d27fe08f7fe7ee975fd283ea705ae25b5e4f6434de80d15ddc7079a60838d6d1524fd0dff1701b666f03f39fa867faf3e35f5aaf1d3a9167fbbc := by decide +kernel

private theorem tail241 : mchunk 241 239 = 0x12359d31e3be13a672c061d64dcf7932d7ac611041fe98cffea6c75fda1fdac1898cccb4780e1a1ab97c25ecb58ea32c4586b79faaa2647fc02001805df5ca2ad8fdb6e4b9625241795abed52070fcf3f69d49070125d4afece962ccdde019e5b1e686932ef58a54c931212d07f3266acb83 := by
  calc
    mchunk 241 239 = mchunk 241 4 + mchunk 245 235 :=
      PhaseTail.mchunk_add 241 4 235
    _ = 0x1235996c48a5c4459ce08875fffe551e1e00e9e9a58384dbf4837e532e284046ff84f2e5b56711c75f2173df99d265b0d5998431629b6008eda020f0de0ddb93792b32fa49076fe61b0b5aa041f02b961a2ccf60f8ecfdde9a9991ecec6ffe7f42e292f3868d8f60e5d1c67deab89502cfc7 + 0x3c59b184f60d5dfd9604dd12414b9ab77269c7b13f40a23490cabf79a7a8a07d9cec2a708535a5ab20d1bbc3d7b6fed336e48070476d27fe08f7fe7ee975fd283ea705ae25b5e4f6434de80d15ddc7079a60838d6d1524fd0dff1701b666f03f39fa867faf3e35f5aaf1d3a9167fbbc := congrArg₂ (· + ·) block241 tail245
    _ = 0x12359d31e3be13a672c061d64dcf7932d7ac611041fe98cffea6c75fda1fdac1898cccb4780e1a1ab97c25ecb58ea32c4586b79faaa2647fc02001805df5ca2ad8fdb6e4b9625241795abed52070fcf3f69d49070125d4afece962ccdde019e5b1e686932ef58a54c931212d07f3266acb83 := by decide +kernel

private theorem tail237 : mchunk 237 243 = 0x5db60eb3926f591b04ab4f2279f5f57a600052c1dd2c11f1ce2b94bba6081d24bac055883400b7153b935555c2177eda0b7c456373ed193763109c80e0ca48779474dd2a98d606ea2bb9b0f015179e1b3737cf2af14f4528ff113e698358e02c6ca8bee3e3de74ea8cc83b5541f4425165a45f13 := by
  calc
    mchunk 237 243 = mchunk 237 4 + mchunk 241 239 :=
      PhaseTail.mchunk_add 237 4 239
    _ = 0x5db5fc7df53d755cf104dc62181fa7aae6cd7b157c1bcff3355b9614dea84304dffecbfb674c3f0721789bd99c2ac94b684fffdcbc4d6e94fe90dc60df49ea81ca4a042ce1f14d87d978379556427daa3a43d88da84844032a615180208c024c52c30cfd5d4b45f50273722420c73a5e3f399390 + 0x12359d31e3be13a672c061d64dcf7932d7ac611041fe98cffea6c75fda1fdac1898cccb4780e1a1ab97c25ecb58ea32c4586b79faaa2647fc02001805df5ca2ad8fdb6e4b9625241795abed52070fcf3f69d49070125d4afece962ccdde019e5b1e686932ef58a54c931212d07f3266acb83 := congrArg₂ (· + ·) block237 tail241
    _ = 0x5db60eb3926f591b04ab4f2279f5f57a600052c1dd2c11f1ce2b94bba6081d24bac055883400b7153b935555c2177eda0b7c456373ed193763109c80e0ca48779474dd2a98d606ea2bb9b0f015179e1b3737cf2af14f4528ff113e698358e02c6ca8bee3e3de74ea8cc83b5541f4425165a45f13 := by decide +kernel

private theorem tail233 : mchunk 233 247 = 0x202ae1bc0fd910cdfc7cab28fad00e948b9e10f7456a87fecd4a15a264d2adb6b4fb9841f23c0fe72f6b73d39bc0ce9948628490842ce2a4b8740c091835ab11b0df9027befce8f10e56d8faf6f56ed916d191e220f9e6bed9fff77871973d8fead003484fbd15ba8e50d0438a153002809d5b626d747 := by
  calc
    mchunk 233 247 = mchunk 233 4 + mchunk 237 243 :=
      PhaseTail.mchunk_add 233 4 243
    _ = 0x202adbe0aeedd7a706eafade45dde6f52c466af7403e6a2c0c2af8bfab86f35633294c95ece38ca723fa201a666b7277d074e3d8bfd6ab65e6e095d80e6d9d050c5816e0712a3f63ade8363f5be66d879cefde6ea40737a9e5ad67875db0a55a5ccd3c7dc3ced77ca7022777065fdbe33c78450827834 + 0x5db60eb3926f591b04ab4f2279f5f57a600052c1dd2c11f1ce2b94bba6081d24bac055883400b7153b935555c2177eda0b7c456373ed193763109c80e0ca48779474dd2a98d606ea2bb9b0f015179e1b3737cf2af14f4528ff113e698358e02c6ca8bee3e3de74ea8cc83b5541f4425165a45f13 := congrArg₂ (· + ·) block233 tail237
    _ = 0x202ae1bc0fd910cdfc7cab28fad00e948b9e10f7456a87fecd4a15a264d2adb6b4fb9841f23c0fe72f6b73d39bc0ce9948628490842ce2a4b8740c091835ab11b0df9027befce8f10e56d8faf6f56ed916d191e220f9e6bed9fff77871973d8fead003484fbd15ba8e50d0438a153002809d5b626d747 := by decide +kernel

private theorem tail229 : mchunk 229 251 = 0xbcc4272baa741dc40aa15c6326de653e1db5cceec9de78bd2cee96b6c24ef437b6b95555fba35e4010c8628047b00cb685989195c3b53f44d987041d9a0639bcb4bd786b0982391ba8a1fb510c323400b6fba26cb9c57dbb19ad1e092da863ad02b251ce2131be258df10e8af6d58c48d1cccf5568a2e8746 := by
  calc
    mchunk 229 251 = mchunk 229 4 + mchunk 233 247 :=
      PhaseTail.mchunk_add 229 4 247
    _ = 0xbcc40700c8b80deaf9d35fe67bb56a6e0f214150b8e73352a4efc96cacac8f650902a05a63616c0400e13314d3dc70f5b6ff49333f24bb17f6e24ba98dfd218709abc78b795a7a1ebfb0ecfa33373d0b48228b9b27e35cc132ee4409362ff215c52266fe1de96e687836803a26920233a1ca4eb80d407afff + 0x202ae1bc0fd910cdfc7cab28fad00e948b9e10f7456a87fecd4a15a264d2adb6b4fb9841f23c0fe72f6b73d39bc0ce9948628490842ce2a4b8740c091835ab11b0df9027befce8f10e56d8faf6f56ed916d191e220f9e6bed9fff77871973d8fead003484fbd15ba8e50d0438a153002809d5b626d747 := congrArg₂ (· + ·) block229 tail233
    _ = 0xbcc4272baa741dc40aa15c6326de653e1db5cceec9de78bd2cee96b6c24ef437b6b95555fba35e4010c8628047b00cb685989195c3b53f44d987041d9a0639bcb4bd786b0982391ba8a1fb510c323400b6fba26cb9c57dbb19ad1e092da863ad02b251ce2131be258df10e8af6d58c48d1cccf5568a2e8746 := by decide +kernel

private theorem tail225 : mchunk 225 255 = 0x4a1010625612f75b563e5426b02ed535a3997cfa14fe126cbf95f53b4261f09f75204ffb62d2c5d1b4a45b330d05fb37ddc237fc5f095dc211abfab0709f05c9007d4788f8fec490048806fe2a0f627481b642ff3c91e143eeed29c5c03e81b779f346407ca253fa8e09589d5624a909951482069ba2f69e769534 := by
  calc
    mchunk 225 255 = mchunk 225 4 + mchunk 229 251 :=
      PhaseTail.mchunk_add 225 4 251
    _ = 0x4a10049613a03cb41462137c9a68a2c7bd459b1eb82f25ced80a226c58f6847a85dcd48fcd7d66177ec05a2686ddf6bcdcf6cfa2d5f00186bdb7ad18005d2c289ce17c3d217813f7e0f64c740a5a51b15e76378f826b15a79711782aee5deedcf3b87615578571e77226ffbe453bf99c3c4ff4e9ceada014480dee + 0xbcc4272baa741dc40aa15c6326de653e1db5cceec9de78bd2cee96b6c24ef437b6b95555fba35e4010c8628047b00cb685989195c3b53f44d987041d9a0639bcb4bd786b0982391ba8a1fb510c323400b6fba26cb9c57dbb19ad1e092da863ad02b251ce2131be258df10e8af6d58c48d1cccf5568a2e8746 := congrArg₂ (· + ·) block225 tail229
    _ = 0x4a1010625612f75b563e5426b02ed535a3997cfa14fe126cbf95f53b4261f09f75204ffb62d2c5d1b4a45b330d05fb37ddc237fc5f095dc211abfab0709f05c9007d4788f8fec490048806fe2a0f627481b642ff3c91e143eeed29c5c03e81b779f346407ca253fa8e09589d5624a909951482069ba2f69e769534 := by decide +kernel

private theorem tail221 : mchunk 221 259 = 0x1f200771e6668b77790f12cf4b6d45df7a2b88ca67622d0f5ea8dc53930f6d58aedbfa2c03cc9501330e53a6e818af219708c0d1f392fc33ecb1a113c49c4de30a6e751a9daaa7fb9763320695c75d3b56c31f5c30e6c6ecdcbe520352d273ae4c93bbe7bebc6caa4a4c307624cacb19a1ab5ba8e594a11daae10907634 := by
  calc
    mchunk 221 259 = mchunk 221 4 + mchunk 225 255 :=
      PhaseTail.mchunk_add 221 4 255
    _ = 0x1f2002d0e560661649995d6b662adadc8cd82e90cf928bbf7d82105a33bbb9328fd202d9feccded406b1385ca2657e51375542f5d013364356d57ff904f146d91a11e512c932186bab1a31be15577a9a609bd740ccb6d323beaa1314803617aa647844488a5864e0250c87958f40f5b7571ac2579d7437637b77219e100 + 0x4a1010625612f75b563e5426b02ed535a3997cfa14fe126cbf95f53b4261f09f75204ffb62d2c5d1b4a45b330d05fb37ddc237fc5f095dc211abfab0709f05c9007d4788f8fec490048806fe2a0f627481b642ff3c91e143eeed29c5c03e81b779f346407ca253fa8e09589d5624a909951482069ba2f69e769534 := congrArg₂ (· + ·) block221 tail225
    _ = 0x1f200771e6668b77790f12cf4b6d45df7a2b88ca67622d0f5ea8dc53930f6d58aedbfa2c03cc9501330e53a6e818af219708c0d1f392fc33ecb1a113c49c4de30a6e751a9daaa7fb9763320695c75d3b56c31f5c30e6c6ecdcbe520352d273ae4c93bbe7bebc6caa4a4c307624cacb19a1ab5ba8e594a11daae10907634 := by decide +kernel

private theorem tail217 : mchunk 217 263 = 0xe0768398f27e0f3bf2f0e429e14901b44fcd14bd547dce47ab3ba9b286653888abf06fd4f5d09fdd0e77d3a52a54c97143c9cfe64df2b90f103b0c7192b6b50562c6028dd3545b661a7d65c4cc5b1b41f2fed6e5894240112ff626b828e4a7b27343eb482eb9e4218bacc91de81d0cabc326116431ae8567ae0eb557baea26b := by
  calc
    mchunk 217 263 = mchunk 217 4 + mchunk 221 259 :=
      PhaseTail.mchunk_add 217 4 259
    _ = 0xe0766478eb0c28d567796b1ace79b64709ed9a91cbb366e57e2c4b09aa11a5793e97c0f8fba49c107976a096d6ade15894a838dd8d20c57c14071fbff1a2f06914e2f81f5e39bdbb7281ce619a54857a95c3802269e60f2a690949f9d6e154dfff959eb472d225651f027ed1b7a6e7e0f80c6fb8d6059fd30cf10a76b1e2c37 + 0x1f200771e6668b77790f12cf4b6d45df7a2b88ca67622d0f5ea8dc53930f6d58aedbfa2c03cc9501330e53a6e818af219708c0d1f392fc33ecb1a113c49c4de30a6e751a9daaa7fb9763320695c75d3b56c31f5c30e6c6ecdcbe520352d273ae4c93bbe7bebc6caa4a4c307624cacb19a1ab5ba8e594a11daae10907634 := congrArg₂ (· + ·) block217 tail221
    _ = 0xe0768398f27e0f3bf2f0e429e14901b44fcd14bd547dce47ab3ba9b286653888abf06fd4f5d09fdd0e77d3a52a54c97143c9cfe64df2b90f103b0c7192b6b50562c6028dd3545b661a7d65c4cc5b1b41f2fed6e5894240112ff626b828e4a7b27343eb482eb9e4218bacc91de81d0cabc326116431ae8567ae0eb557baea26b := by decide +kernel

private theorem tail213 : mchunk 213 267 = 0x6ca7a7d9d82feceba868f1b9c635ad7113764c394b7d5d6fab650558791d6c70fc312d29235cdbf6c8bdf541f52cb53da1d6f990747128e45ca35053793b329945aebe65addd0886babc057161040b28a604d0ec21553903204b40d5198a2756dc4ba698643dc4b49457c73fa6ad6a72a2d5d8e210555cfad7e498eb179175501417 := by
  calc
    mchunk 213 267 = mchunk 213 4 + mchunk 217 263 :=
      PhaseTail.mchunk_add 213 4 263
    _ = 0x6ca799d26ff65dc3c775328ab7f30f5c835b073c7a318827ce808aa4be82440aa8a8a26a1c5f8c99bec0245a77f26298553fe553d772c40531125f4fc874196dda5e68394db42b517505a3c98aa7be62f450b1bc33e6e06efc4a2dd5b71ea4c891d07f64258941c8f615ae84da1b8bf0d20b1cafaf3f19dfef8e1e0a2c3bf9a171ac + 0xe0768398f27e0f3bf2f0e429e14901b44fcd14bd547dce47ab3ba9b286653888abf06fd4f5d09fdd0e77d3a52a54c97143c9cfe64df2b90f103b0c7192b6b50562c6028dd3545b661a7d65c4cc5b1b41f2fed6e5894240112ff626b828e4a7b27343eb482eb9e4218bacc91de81d0cabc326116431ae8567ae0eb557baea26b := congrArg₂ (· + ·) block213 tail217
    _ = 0x6ca7a7d9d82feceba868f1b9c635ad7113764c394b7d5d6fab650558791d6c70fc312d29235cdbf6c8bdf541f52cb53da1d6f990747128e45ca35053793b329945aebe65addd0886babc057161040b28a604d0ec21553903204b40d5198a2756dc4ba698643dc4b49457c73fa6ad6a72a2d5d8e210555cfad7e498eb179175501417 := by decide +kernel

private theorem tail209 : mchunk 209 271 = 0x3890e820f062d067612436d8a459396f399f554de50df5427fb23b563bf3a9b6635b5b8d597d83307cf616f69fd975e3ffc27a6cb8e18aa18ab213913d9ffaa1eda29768c4d7f431e1ec9170e39972e63ec10541a437470b4b12e1de24174475d6e84b987d2a71ab75e97e57572908baccbfee377137c6497f42fecd2bcc57f5043e5e66a := by
  calc
    mchunk 209 271 = mchunk 209 4 + mchunk 213 267 :=
      PhaseTail.mchunk_add 209 4 267
    _ = 0x3890e15675e532e462557c52153d9d0bdec84416804a608aa9db409feb9e22248c944bca46aaf0faaf36aa6ac0855691346ea04f4948835a7823cdc7089ac30e3a79030dd8f19954116425c523425cd5fe0e7ae1572884f5f782afd97009f2dd3472ddd3c2c0eb67999e3511dab50e4ff618c40a13a9a5442973514ee23da67bece95d253 + 0x6ca7a7d9d82feceba868f1b9c635ad7113764c394b7d5d6fab650558791d6c70fc312d29235cdbf6c8bdf541f52cb53da1d6f990747128e45ca35053793b329945aebe65addd0886babc057161040b28a604d0ec21553903204b40d5198a2756dc4ba698643dc4b49457c73fa6ad6a72a2d5d8e210555cfad7e498eb179175501417 := congrArg₂ (· + ·) block209 tail213
    _ = 0x3890e820f062d067612436d8a459396f399f554de50df5427fb23b563bf3a9b6635b5b8d597d83307cf616f69fd975e3ffc27a6cb8e18aa18ab213913d9ffaa1eda29768c4d7f431e1ec9170e39972e63ec10541a437470b4b12e1de24174475d6e84b987d2a71ab75e97e57572908baccbfee377137c6497f42fecd2bcc57f5043e5e66a := by decide +kernel

private theorem tail205 : mchunk 205 275 = 0x1fb7acbb830279533e4232431023c6452c797475031b0a0f1edeb3f9024c7c60ae5e8232773b6b4ac5eb261acbd866c474f015679147deac82d172700cf99d29d8806ab4b7206fdeaeb509aa3994ab9be69d88e1c0c7cea1a3a6eaa51ce4fb833b3f5a0b7d5d9d49474d0fc67ff700b9449d25e7c8c4401541554c48e089a6256ff8f1a063b51b := by
  calc
    mchunk 205 275 = mchunk 205 4 + mchunk 209 271 :=
      PhaseTail.mchunk_add 205 4 271
    _ = 0x1fb7a93274806a4d113bbc30ccb63bff98e280db0dc62bbe3f8a8bfdde9718a173c31bfcc18295b2edb81e4b6a68fcc6dd91d56b69a1131e6a2759c4ebc0894fd8d64bda8da9e3912f71eb8b707d9d624f6f24f5b073b45e2f3635f3eec71941c6f7fc9cf8a41576a0325867e8118b46b411791bc9e0c901c4f0b454b09cd368aa79a15c7dceb1 + 0x3890e820f062d067612436d8a459396f399f554de50df5427fb23b563bf3a9b6635b5b8d597d83307cf616f69fd975e3ffc27a6cb8e18aa18ab213913d9ffaa1eda29768c4d7f431e1ec9170e39972e63ec10541a437470b4b12e1de24174475d6e84b987d2a71ab75e97e57572908baccbfee377137c6497f42fecd2bcc57f5043e5e66a := congrArg₂ (· + ·) block205 tail209
    _ = 0x1fb7acbb830279533e4232431023c6452c797475031b0a0f1edeb3f9024c7c60ae5e8232773b6b4ac5eb261acbd866c474f015679147deac82d172700cf99d29d8806ab4b7206fdeaeb509aa3994ab9be69d88e1c0c7cea1a3a6eaa51ce4fb833b3f5a0b7d5d9d49474d0fc67ff700b9449d25e7c8c4401541554c48e089a6256ff8f1a063b51b := by decide +kernel

private theorem tail201 : mchunk 201 279 = 0x132f16cae66fa7777ee47616c12b7262c2a284b349d679bac12e86cb724d55847a69f027c393d145a16f6de12ea7af48812c015d2a5bbc2c119ace498e9ba9c0a367178f0b11ef75fae31a15197108a1d84cfd4ace205265a7e8078e43ce40d56efc00c77fce4b1ed7497c9d7e30404b36f96c3e93a2cdae97ff6f80c362438dc3eb182b9ddc966edc6 := by
  calc
    mchunk 201 279 = mchunk 201 4 + mchunk 205 275 :=
      PhaseTail.mchunk_add 201 4 275
    _ = 0x132f14cf6ba3ef47574f42329e074160863e31ebb28f2989108d94dd870dc55fb2a3e541db70a9d1eabac1827c46028afabfba0e2905431793b0061c7774a8f109947a070466a403f3e52f29c8d665088d933ee0f59236592afded53d523ef071f43cd138a2d9348fd74e828ad33d84bc6edd7f4c144512253fe1b6b6e9db5852988c12c0ec290338ab + 0x1fb7acbb830279533e4232431023c6452c797475031b0a0f1edeb3f9024c7c60ae5e8232773b6b4ac5eb261acbd866c474f015679147deac82d172700cf99d29d8806ab4b7206fdeaeb509aa3994ab9be69d88e1c0c7cea1a3a6eaa51ce4fb833b3f5a0b7d5d9d49474d0fc67ff700b9449d25e7c8c4401541554c48e089a6256ff8f1a063b51b := congrArg₂ (· + ·) block201 tail205
    _ = 0x132f16cae66fa7777ee47616c12b7262c2a284b349d679bac12e86cb724d55847a69f027c393d145a16f6de12ea7af48812c015d2a5bbc2c119ace498e9ba9c0a367178f0b11ef75fae31a15197108a1d84cfd4ace205265a7e8078e43ce40d56efc00c77fce4b1ed7497c9d7e30404b36f96c3e93a2cdae97ff6f80c362438dc3eb182b9ddc966edc6 := by decide +kernel

private theorem tail197 : mchunk 197 283 = 0xc89392a68e28157c4ac847c014530e553a102104606242b3855bce0f30b97e00090bf5c0ddb4a97ff82ed9e037bbc9bcdbe201c25f7baa65373e660953bcc3c47dcdc7bd5a18d9c07e96f19b35e21795b16cbce4bca6852e327fac9b79f20b2f39312aa47529b3e935e4512498ca5847fdb6cd1ec03e7efa54b5e15b9de2c98672c2c1ec4229642f2d87dc3 := by
  calc
    mchunk 197 283 = mchunk 197 4 + mchunk 201 279 :=
      PhaseTail.mchunk_add 197 4 279
    _ = 0xc8937f77775d2f0ca350c8db9e3c4d29c7ad5e61dbaef8dd0ba10ce0a9ee0bb2b3877b56ed8ce5ec26e93870c9da9b152c9980965e1e80097b12546e85733528d40d24564289ceae8f20f6b81bccfe24a8cae497bf5bb70de01a04b37263c760f85bbba87462341aeac579db1c2cda17bd6b962553ffeb578707495c2e6206242f34fe0129fdc6529718ffd + 0x132f16cae66fa7777ee47616c12b7262c2a284b349d679bac12e86cb724d55847a69f027c393d145a16f6de12ea7af48812c015d2a5bbc2c119ace498e9ba9c0a367178f0b11ef75fae31a15197108a1d84cfd4ace205265a7e8078e43ce40d56efc00c77fce4b1ed7497c9d7e30404b36f96c3e93a2cdae97ff6f80c362438dc3eb182b9ddc966edc6 := congrArg₂ (· + ·) block197 tail201
    _ = 0xc89392a68e28157c4ac847c014530e553a102104606242b3855bce0f30b97e00090bf5c0ddb4a97ff82ed9e037bbc9bcdbe201c25f7baa65373e660953bcc3c47dcdc7bd5a18d9c07e96f19b35e21795b16cbce4bca6852e327fac9b79f20b2f39312aa47529b3e935e4512498ca5847fdb6cd1ec03e7efa54b5e15b9de2c98672c2c1ec4229642f2d87dc3 := by decide +kernel

private theorem tail193 : mchunk 193 287 = 0x8dd728654a80f4afe3b02afa53ef7f3f9c2a4c493b55ae40262236c321c05f9b13fefcb21b9a73c4e00904ea7d855708c4cb4ee84bffa28b572b795fa4c13fa1ed5fa5a1c97676414b28ba870c9aa5417bec84b52974f4e2b1a76fb7225378377d0a2bf30404a45460aa9b82cdc2c3bb4c2a93a335fc152417efaa9c87707fb90f01f5e6a1677dc4087b15085905 := by
  calc
    mchunk 193 287 = mchunk 193 4 + mchunk 197 283 :=
      PhaseTail.mchunk_add 193 4 283
    _ = 0x8dd71bdc11568bcd6258664dcf737dfa6b44f8a83945683a01f6fe6d64df6c8f7c1efc215c3e65e9957105678fe7538d082f812a2be37c939c8525ebbe60aa6621235dc4ecfaa09fbd8cb29d9d80f1e35a73299e5da6a91849548c8f2789c0985c57385ff15a5d01c56c082488b07a2ea6a613c7c92a292030000551295ac5dae2698eba7548b9a17238222fdb42 + 0xc89392a68e28157c4ac847c014530e553a102104606242b3855bce0f30b97e00090bf5c0ddb4a97ff82ed9e037bbc9bcdbe201c25f7baa65373e660953bcc3c47dcdc7bd5a18d9c07e96f19b35e21795b16cbce4bca6852e327fac9b79f20b2f39312aa47529b3e935e4512498ca5847fdb6cd1ec03e7efa54b5e15b9de2c98672c2c1ec4229642f2d87dc3 := congrArg₂ (· + ·) block193 tail197
    _ = 0x8dd728654a80f4afe3b02afa53ef7f3f9c2a4c493b55ae40262236c321c05f9b13fefcb21b9a73c4e00904ea7d855708c4cb4ee84bffa28b572b795fa4c13fa1ed5fa5a1c97676414b28ba870c9aa5417bec84b52974f4e2b1a76fb7225378377d0a2bf30404a45460aa9b82cdc2c3bb4c2a93a335fc152417efaa9c87707fb90f01f5e6a1677dc4087b15085905 := by decide +kernel

private theorem tail189 : mchunk 189 291 = 0x6cbbcbfd64e439cc930728f9c14d41ae389714910c45b42cf82140ac99f8a7d9d1604c9b13a932da7dde38a3541c6efdc3e6945b1c40b349e7674b8fe33e8b6d88a2aff57176e2093abaf7f97806017595db31997903c85cd100b3d3982167a0c51b03ffa13c9d8690999373715278d50a5a8f7938292e120bfc0a1d3fd4db0813239c66ecc6e099c5441f6a8f758d091 := by
  calc
    mchunk 189 291 = mchunk 189 4 + mchunk 193 287 :=
      PhaseTail.mchunk_add 189 4 287
    _ = 0x6cbbc31ff25de52483bc2abebe9d9c6f40a31ace678120779d3d3e4a768c75bdcb669b5b23de1120d6a1eaa2c3cdc7256e76080e67522e89ed3e961d2ba8912174a8911f771cc571d356e346ec5d90abeb8719dab0b875c581b288b92125f57b8d978c2efe7d6d4646544d68c79a4bf8de1edab68eeefab24aa9c89e452b12910b280b76cd6876834d67dee2de250778c + 0x8dd728654a80f4afe3b02afa53ef7f3f9c2a4c493b55ae40262236c321c05f9b13fefcb21b9a73c4e00904ea7d855708c4cb4ee84bffa28b572b795fa4c13fa1ed5fa5a1c97676414b28ba870c9aa5417bec84b52974f4e2b1a76fb7225378377d0a2bf30404a45460aa9b82cdc2c3bb4c2a93a335fc152417efaa9c87707fb90f01f5e6a1677dc4087b15085905 := congrArg₂ (· + ·) block189 tail193
    _ = 0x6cbbcbfd64e439cc930728f9c14d41ae389714910c45b42cf82140ac99f8a7d9d1604c9b13a932da7dde38a3541c6efdc3e6945b1c40b349e7674b8fe33e8b6d88a2aff57176e2093abaf7f97806017595db31997903c85cd100b3d3982167a0c51b03ffa13c9d8690999373715278d50a5a8f7938292e120bfc0a1d3fd4db0813239c66ecc6e099c5441f6a8f758d091 := by decide +kernel

private theorem tail185 : mchunk 185 295 = 0x5a85505b2aca9a25b31d314bc354163d4c334960cc3116a4ebac2b6a27f78c6c77f900945aab12dd78ef79802d2264e6df872c7fee7f562987969d3ac3b4fe3d1371af3395621d3ed299853521fe9bf9182e4a051b62eee46e64dbb2a195fb5b5fe49a38b5617639b9d306134e497a5e88b4e8d5a2ec2ee41f17dca2f5fbb6c1bebc381f6c79b6c818e2129b894119328fe1c7 := by
  calc
    mchunk 185 295 = mchunk 185 4 + mchunk 189 291 :=
      PhaseTail.mchunk_add 185 4 291
    _ = 0x5a85498f6e0ac3d76f80681b50c47a28781865d75ae805e090695be813ecc2cced7b637e55e161a2e5c1d1a249982fa5189750418539a4657c61fec44efc00092abad6a96a62c6276478f189727f0478b816f0a76849575431df0ea29658c1d9496a8de705217c25effa9d09b51243496127982ff9f49b618c36bbe33559e2c4710bb6ed32b347fbaad87647474a703b371136 + 0x6cbbcbfd64e439cc930728f9c14d41ae389714910c45b42cf82140ac99f8a7d9d1604c9b13a932da7dde38a3541c6efdc3e6945b1c40b349e7674b8fe33e8b6d88a2aff57176e2093abaf7f97806017595db31997903c85cd100b3d3982167a0c51b03ffa13c9d8690999373715278d50a5a8f7938292e120bfc0a1d3fd4db0813239c66ecc6e099c5441f6a8f758d091 := congrArg₂ (· + ·) block185 tail189
    _ = 0x5a85505b2aca9a25b31d314bc354163d4c334960cc3116a4ebac2b6a27f78c6c77f900945aab12dd78ef79802d2264e6df872c7fee7f562987969d3ac3b4fe3d1371af3395621d3ed299853521fe9bf9182e4a051b62eee46e64dbb2a195fb5b5fe49a38b5617639b9d306134e497a5e88b4e8d5a2ec2ee41f17dca2f5fbb6c1bebc381f6c79b6c818e2129b894119328fe1c7 := by decide +kernel

private theorem tail181 : mchunk 181 299 = 0x51fda952dafb866ba6d2d1621de079a9296f03e264dbd16430a97c79a7b1538d9fd94c4652b6242cad9e3e0b22de392c44acf1e465784007e249e01bd7cd9a4d49674a133bb07c4640f5b4ff55aae86ee31c9cdca972ff97424116635fc7989d4e0b2d73cfe2ffc024928c5f26df16415b4341091b1346b98d819ad6836890b8d05f3f6cede8e55bff2aff12b477c638d3c37a9cf91 := by
  calc
    mchunk 181 299 = mchunk 181 4 + mchunk 185 295 :=
      PhaseTail.mchunk_add 181 4 295
    _ = 0x51fda3aa85f5d3befd3076304acbbd73e80b2f1f3045c4a11f3f2dbee4fab10e271284c6c2acde81fc70667c2b46365a1e5e83ebf2b0411fece747a26df9ee11f98378dc20bd42f01f21c7d5bd57964ef95d0b59c4d2ade11352cf7d120c6e83ee557775863f746a0d2ef0c1f67de15cc39d587dcc85ec8aca9358e5059e615914f323812a66ee9463be7d84934e0da4c230519edca + 0x5a85505b2aca9a25b31d314bc354163d4c334960cc3116a4ebac2b6a27f78c6c77f900945aab12dd78ef79802d2264e6df872c7fee7f562987969d3ac3b4fe3d1371af3395621d3ed299853521fe9bf9182e4a051b62eee46e64dbb2a195fb5b5fe49a38b5617639b9d306134e497a5e88b4e8d5a2ec2ee41f17dca2f5fbb6c1bebc381f6c79b6c818e2129b894119328fe1c7 := congrArg₂ (· + ·) block181 tail185
    _ = 0x51fda952dafb866ba6d2d1621de079a9296f03e264dbd16430a97c79a7b1538d9fd94c4652b6242cad9e3e0b22de392c44acf1e465784007e249e01bd7cd9a4d49674a133bb07c4640f5b4ff55aae86ee31c9cdca972ff97424116635fc7989d4e0b2d73cfe2ffc024928c5f26df16415b4341091b1346b98d819ad6836890b8d05f3f6cede8e55bff2aff12b477c638d3c37a9cf91 := by decide +kernel

private theorem tail177 : mchunk 177 303 = 0x50f574592daccb7dd23267cf54a4a71e87095a3d7bd1033a9e2c992180080aa238bf2e112bf633e30fe43ccc3651f54af923c069f07a5e1f80448178f7cf8bb85e67d28538082159f8ab522833ffeaf7fb5c6c302958db1ef503cf57e059e8913081d7686609ef55ce161b568ffe281aa785cbc2264fae10811c49db82793f1281ad873ce207a4f1b06736c47201fe66ebff28655a368c67 := by
  calc
    mchunk 177 303 = mchunk 177 4 + mchunk 181 299 :=
      PhaseTail.mchunk_add 177 4 299
    _ = 0x50f56f3953179dce19cbad62278e85407f6ec7a68b92dcece1165616e8407027238654139731ceb7ada171f25271431d1590fc1f215c17c7fc44035459cdce3b84c2fdeec366ed9ef0e6ee18d8aff59d4cd57dfe5f8b1087c50a5b33cef3b294b6f80287b332b2579e1a190d673835acb621b60df23f1c5f4cb0b10368cbd6dbf8a1fa36ee10d613221176d1c210d31f6f9b9b29228cbcd6 + 0x51fda952dafb866ba6d2d1621de079a9296f03e264dbd16430a97c79a7b1538d9fd94c4652b6242cad9e3e0b22de392c44acf1e465784007e249e01bd7cd9a4d49674a133bb07c4640f5b4ff55aae86ee31c9cdca972ff97424116635fc7989d4e0b2d73cfe2ffc024928c5f26df16415b4341091b1346b98d819ad6836890b8d05f3f6cede8e55bff2aff12b477c638d3c37a9cf91 := congrArg₂ (· + ·) block177 tail181
    _ = 0x50f574592daccb7dd23267cf54a4a71e87095a3d7bd1033a9e2c992180080aa238bf2e112bf633e30fe43ccc3651f54af923c069f07a5e1f80448178f7cf8bb85e67d28538082159f8ab522833ffeaf7fb5c6c302958db1ef503cf57e059e8913081d7686609ef55ce161b568ffe281aa785cbc2264fae10811c49db82793f1281ad873ce207a4f1b06736c47201fe66ebff28655a368c67 := by decide +kernel

private theorem tail173 : mchunk 173 307 = 0x5752d9be8bf95fd2599b31a58667db1b25d78a6d5c6f011195d8d9eb6e8f1263f0fb228b9bcf5ecdcf1409c52f237e9f8f816dacaa923bf3e3599fe4240a47ea132e4ec5359a5dbe678f41b5119f1fc0444bf0a243ddcb051aaa0a853cdac0ec1f78ddc96be46f15272801eb27d350a3fdbbf17aac1177b7e0430232beb9df17eb1ed6b0d7a94e76eaaef98239984333832106a6fa2eed1da3099 := by
  calc
    mchunk 173 307 = mchunk 173 4 + mchunk 177 303 :=
      PhaseTail.mchunk_add 173 4 303
    _ = 0x5752d4af34b3ccf78ce354825feae5d0db65a1fcc6cb295485a53008a4fcfa637050feffa8ee4c0e6bd5d8c6eb56bb3a702cbe1a6e8b9cec3d77a7dfdbf2b86d1a72c8deb8720a3de579a22a5c7c9c80459c70ec7d1ac86f8cf81b34ffe542e680efcac14e6de8b48832a509c61de7a41b3a47024f555552e561fa20fa1c26f0572dae95ff358056705fde7bc62bfc13633a97e707a8977a3a432 + 0x50f574592daccb7dd23267cf54a4a71e87095a3d7bd1033a9e2c992180080aa238bf2e112bf633e30fe43ccc3651f54af923c069f07a5e1f80448178f7cf8bb85e67d28538082159f8ab522833ffeaf7fb5c6c302958db1ef503cf57e059e8913081d7686609ef55ce161b568ffe281aa785cbc2264fae10811c49db82793f1281ad873ce207a4f1b06736c47201fe66ebff28655a368c67 := congrArg₂ (· + ·) block173 tail177
    _ = 0x5752d9be8bf95fd2599b31a58667db1b25d78a6d5c6f011195d8d9eb6e8f1263f0fb228b9bcf5ecdcf1409c52f237e9f8f816dacaa923bf3e3599fe4240a47ea132e4ec5359a5dbe678f41b5119f1fc0444bf0a243ddcb051aaa0a853cdac0ec1f78ddc96be46f15272801eb27d350a3fdbbf17aac1177b7e0430232beb9df17eb1ed6b0d7a94e76eaaef98239984333832106a6fa2eed1da3099 := by decide +kernel

private theorem tail169 : mchunk 169 311 = 0x671c02568b980a04ac48ea6fa41fb1ba6ce72f71f4ffcecb54a242d18787cba45cd21884a2c748c25786bcf44e8a7bf2a20526ecaf61028495da04afdadfc037e3f235658a7ffe01a8126fb093fc0dbd482e7b7f0188b8f60fbea372d231ca3003e5732dfc01b428d9ba37c889ee70e25d261b0e30fd480d1a84f1d229fa4c57a2b6a7599f11c46ff42cf053f62872f2dcd05842e7fab5edbcc81b4fb5 := by
  calc
    mchunk 169 311 = mchunk 169 4 + mchunk 173 307 :=
      PhaseTail.mchunk_add 169 4 307
    _ = 0x671bfce15dfc2145164bc4d5f1055953ef357d147c58f90464912973f9e914bb6babd974f09e8f056199e0030dee29006a1b2df4988637db721ac67a40e17df73f739432a593aaa8023689379fe0bca35632773a427e94b8330e51c83189766257d6b1366e251d6a92c8e55609cfbe65281bdb3271e59d4c030973cdf9d7206c04c528a7b1a6b6f55f4581a906904f59589d2010d790464acdf6411f1c + 0x5752d9be8bf95fd2599b31a58667db1b25d78a6d5c6f011195d8d9eb6e8f1263f0fb228b9bcf5ecdcf1409c52f237e9f8f816dacaa923bf3e3599fe4240a47ea132e4ec5359a5dbe678f41b5119f1fc0444bf0a243ddcb051aaa0a853cdac0ec1f78ddc96be46f15272801eb27d350a3fdbbf17aac1177b7e0430232beb9df17eb1ed6b0d7a94e76eaaef98239984333832106a6fa2eed1da3099 := congrArg₂ (· + ·) block169 tail173
    _ = 0x671c02568b980a04ac48ea6fa41fb1ba6ce72f71f4ffcecb54a242d18787cba45cd21884a2c748c25786bcf44e8a7bf2a20526ecaf61028495da04afdadfc037e3f235658a7ffe01a8126fb093fc0dbd482e7b7f0188b8f60fbea372d231ca3003e5732dfc01b428d9ba37c889ee70e25d261b0e30fd480d1a84f1d229fa4c57a2b6a7599f11c46ff42cf053f62872f2dcd05842e7fab5edbcc81b4fb5 := by decide +kernel

private theorem tail165 : mchunk 165 315 = 0x85943c181103f62b19fcf72f229680acf2cd7a31de23a7e6e9f761eaac50af97fb84c28d6f0c16ba6795793ddfb655e860de343c5eec2718a8396a83e14beefcfd66f8888f360c7eb4a3b22846acfcae05d29a05ea1361fc4b9f9ae573a65190f6e775ab92b088487b6d869bf7bd8970703ffc307dfc7fbbfc5afc69793cb6ec169a63724c1c1a901511b1ec123cf72938abfbff0f41581c67fe3c9f6322353 := by
  calc
    mchunk 165 315 = mchunk 165 4 + mchunk 169 311 :=
      PhaseTail.mchunk_add 165 4 311
    _ = 0x859435a650de8d71995cac6a93ef866af7b1d3636b2c8896ed0aaca08823971f7eca7cc04d83cc8df30953c573e710ffb91f0a1c0c7d5c22981121264100f14f01637a496bdfb3d6b4c397a71fb1f36e44f6c583025b71e3c01039e9896f246dda44756d3b7da888602af900544100d18931d65e1c4b9cac27da2ac12a1f944c71d4e946e1a6809ef8cab2a94337b7c6b17cce3209bd299cbc9f60d2e16d39e + 0x671c02568b980a04ac48ea6fa41fb1ba6ce72f71f4ffcecb54a242d18787cba45cd21884a2c748c25786bcf44e8a7bf2a20526ecaf61028495da04afdadfc037e3f235658a7ffe01a8126fb093fc0dbd482e7b7f0188b8f60fbea372d231ca3003e5732dfc01b428d9ba37c889ee70e25d261b0e30fd480d1a84f1d229fa4c57a2b6a7599f11c46ff42cf053f62872f2dcd05842e7fab5edbcc81b4fb5 := congrArg₂ (· + ·) block165 tail169
    _ = 0x85943c181103f62b19fcf72f229680acf2cd7a31de23a7e6e9f761eaac50af97fb84c28d6f0c16ba6795793ddfb655e860de343c5eec2718a8396a83e14beefcfd66f8888f360c7eb4a3b22846acfcae05d29a05ea1361fc4b9f9ae573a65190f6e775ab92b088487b6d869bf7bd8970703ffc307dfc7fbbfc5afc69793cb6ec169a63724c1c1a901511b1ec123cf72938abfbff0f41581c67fe3c9f6322353 := by decide +kernel

private theorem tail161 : mchunk 161 319 = 0xbe50db6b7e4ace99b8c0b00c942b33b24eebe14ca511cf24bb7d9244a8544fd59dcfef6344e07931dee33a596486130368b7514253bcd2ff2979b23fd008f06ffafdd897b2cbe22cedc6e48e8129b8526166d342182107286c4102eed5bc25d45b3bcb1a52a353cb0e2531ea3a4f87d7c30e89fb04682a7c30cd111e78f9e78a14771e7580ddd4ddcd0e69e52912affad93ce8743cf4ba74bbb489233747207911c3 := by
  calc
    mchunk 161 319 = mchunk 161 4 + mchunk 165 315 :=
      PhaseTail.mchunk_add 161 4 315
    _ = 0xbe50d3123a894d89795dfe6cc4b84188e6e1121fcd6eb14280ff23a53235a51092d66faaf8b7a2411d7793e00cf235080358cb3470790d10670827bc3960b25b3c0e08c1434359398cfef944460733e7919bf2e4ee80a88736213e34dc0dce99f622bbabdb489aa005a0aa3361e5c85bea7782f704a5229c68d15158c9334ff649085d0bdaa6b01c0b6568940df3eed709ca54e97d34c980a632c2a3537d2a46ee70 + 0x85943c181103f62b19fcf72f229680acf2cd7a31de23a7e6e9f761eaac50af97fb84c28d6f0c16ba6795793ddfb655e860de343c5eec2718a8396a83e14beefcfd66f8888f360c7eb4a3b22846acfcae05d29a05ea1361fc4b9f9ae573a65190f6e775ab92b088487b6d869bf7bd8970703ffc307dfc7fbbfc5afc69793cb6ec169a63724c1c1a901511b1ec123cf72938abfbff0f41581c67fe3c9f6322353 := congrArg₂ (· + ·) block161 tail165
    _ = 0xbe50db6b7e4ace99b8c0b00c942b33b24eebe14ca511cf24bb7d9244a8544fd59dcfef6344e07931dee33a596486130368b7514253bcd2ff2979b23fd008f06ffafdd897b2cbe22cedc6e48e8129b8526166d342182107286c4102eed5bc25d45b3bcb1a52a353cb0e2531ea3a4f87d7c30e89fb04682a7c30cd111e78f9e78a14771e7580ddd4ddcd0e69e52912affad93ce8743cf4ba74bbb489233747207911c3 := by decide +kernel

private theorem tail157 : mchunk 157 323 = 0x12af083f0afc2f9803bbf91987767f6126fe058e9e694ac9ae9a786d562b10aa3414f28666024df5a4e5f4009fca068393358f4269c1fa41411a9da573600cf8d0f61dcbeed00b1ca059fd7cdaeee20ab0b2457b1524cf92a6c0eb74d79a1e922cb00f7755a43e9656e193a59e7ea7e2b11ebdff97c0673590873c21d10f145c846f020fefcff37771e1bcacacda47fc7b54d6c9e754278ceb6a3c5e577786087fb734693e := by
  calc
    mchunk 157 323 = mchunk 157 4 + mchunk 161 319 :=
      PhaseTail.mchunk_add 157 4 319
    _ = 0x12af0780ba20c419b8ed5f60c6c672ccfbca533fb287fe249ccb53b1d898cc01dfc51ce89612eab0c46cc221bc8fad1f0d228bd9b270b7ed84479e7bf9adcd28c805add0f0f77369d477d08f140a538986f9f319ae518d7a85b9c30896972fbc708a3b1c19d92443b38dc897794cbda86196e63c89366c31285cbff103fdf5e38a8777fb78b17df6940cdedf9e7062d368a4dbf0aa6bb34ff6afc7a2a2ee62d13896bb577b + 0xbe50db6b7e4ace99b8c0b00c942b33b24eebe14ca511cf24bb7d9244a8544fd59dcfef6344e07931dee33a596486130368b7514253bcd2ff2979b23fd008f06ffafdd897b2cbe22cedc6e48e8129b8526166d342182107286c4102eed5bc25d45b3bcb1a52a353cb0e2531ea3a4f87d7c30e89fb04682a7c30cd111e78f9e78a14771e7580ddd4ddcd0e69e52912affad93ce8743cf4ba74bbb489233747207911c3 := congrArg₂ (· + ·) block157 tail161
    _ = 0x12af083f0afc2f9803bbf91987767f6126fe058e9e694ac9ae9a786d562b10aa3414f28666024df5a4e5f4009fca068393358f4269c1fa41411a9da573600cf8d0f61dcbeed00b1ca059fd7cdaeee20ab0b2457b1524cf92a6c0eb74d79a1e922cb00f7755a43e9656e193a59e7ea7e2b11ebdff97c0673590873c21d10f145c846f020fefcff37771e1bcacacda47fc7b54d6c9e754278ceb6a3c5e577786087fb734693e := by decide +kernel

private theorem tail153 : mchunk 153 327 = 0x2070859c683f52f83808868b5e4c10514ca21908cf8779783fe1fd84bc3cf9bb80f27f5dacb6dee8c04a99a874981d6dd2978590cc58c03045848dbf4a243a0eb9c21830880aa8ef9a4b9f91e685d5d8fe308799797046f4444c7073163ecd688f567c361b65d634d79d31eb41fba7a500741fbbce940578e015973c0d492da26ac2eb69fde115d11f6c77f98a920389dbe8d90ac6a48e6b1d83fd9d9502471680d2c9547d4dabc := by
  calc
    mchunk 153 327 = mchunk 153 4 + mchunk 157 323 :=
      PhaseTail.mchunk_add 153 4 323
    _ = 0x2070847177bb6248750f064f9eba77d9e4ac0698ef2e8f91ab35629b14b62458cfe7dc1c5d8e78889b6b3f5a15581371322f4c5d7364999425e079ada049e2d8b8f28b21262dea029999d58c46ae082a100fdc8e551895a1f753460707877feeed6d596b1a6e60da93b3cc7d28c14dbd15f5f4a9e2b40bfcd9a23e3399871091797d23230dc016d4203500db6ec738bc376911557937eff5db0b2ee6f13c619f087241590a0717e + 0x12af083f0afc2f9803bbf91987767f6126fe058e9e694ac9ae9a786d562b10aa3414f28666024df5a4e5f4009fca068393358f4269c1fa41411a9da573600cf8d0f61dcbeed00b1ca059fd7cdaeee20ab0b2457b1524cf92a6c0eb74d79a1e922cb00f7755a43e9656e193a59e7ea7e2b11ebdff97c0673590873c21d10f145c846f020fefcff37771e1bcacacda47fc7b54d6c9e754278ceb6a3c5e577786087fb734693e := congrArg₂ (· + ·) block153 tail157
    _ = 0x2070859c683f52f83808868b5e4c10514ca21908cf8779783fe1fd84bc3cf9bb80f27f5dacb6dee8c04a99a874981d6dd2978590cc58c03045848dbf4a243a0eb9c21830880aa8ef9a4b9f91e685d5d8fe308799797046f4444c7073163ecd688f567c361b65d634d79d31eb41fba7a500741fbbce940578e015973c0d492da26ac2eb69fde115d11f6c77f98a920389dbe8d90ac6a48e6b1d83fd9d9502471680d2c9547d4dabc := by decide +kernel

private theorem tail149 : mchunk 149 331 = 0x3e6d9e160fa55b4a81c6f74ad7b639659631046cf6814aaab40ebb74c9d82d0379ee43235d16caa754adc524f79e83df7368c44cf33f72eeaa6e5fc156ec21ed3e65e5f9752b5ef810443801d339d49a5b8f93e5893145a39356842b3907f911d9dad3b55bbb8e0520c679d062ae361986eee650617cf8f2eb0684fdce8851cdf28eaaa0d6cc8b58d540eae4a58d77d2b9888c66910e1866d6e4c2575151a7306487ab7fb646b0bb33e1 := by
  calc
    mchunk 149 331 = mchunk 149 4 + mchunk 153 327 :=
      PhaseTail.mchunk_add 149 4 327
    _ = 0x3e6d9c0f074b94c68c9773ca4f4d8380d52befa2d4f0bdb23c773776a9ffe13faa528b143520efdbe6bf39204e03fc95f191e7237ae666291e6b5b690e102d4afac4fa5d53a8567765b53e5d1940b631fe32040280b7ae0c8ee73fe67200c7aded044abff3f82c4ec3632c568f8f81f9cc7496491f813c09aaaef6fc751490f95fb483f4a815eb7ac3e3d8edde0ddf29994feea8037d6bfc8dfe107f1177cde04016437289b168e65925 + 0x2070859c683f52f83808868b5e4c10514ca21908cf8779783fe1fd84bc3cf9bb80f27f5dacb6dee8c04a99a874981d6dd2978590cc58c03045848dbf4a243a0eb9c21830880aa8ef9a4b9f91e685d5d8fe308799797046f4444c7073163ecd688f567c361b65d634d79d31eb41fba7a500741fbbce940578e015973c0d492da26ac2eb69fde115d11f6c77f98a920389dbe8d90ac6a48e6b1d83fd9d9502471680d2c9547d4dabc := congrArg₂ (· + ·) block149 tail153
    _ = 0x3e6d9e160fa55b4a81c6f74ad7b639659631046cf6814aaab40ebb74c9d82d0379ee43235d16caa754adc524f79e83df7368c44cf33f72eeaa6e5fc156ec21ed3e65e5f9752b5ef810443801d339d49a5b8f93e5893145a39356842b3907f911d9dad3b55bbb8e0520c679d062ae361986eee650617cf8f2eb0684fdce8851cdf28eaaa0d6cc8b58d540eae4a58d77d2b9888c66910e1866d6e4c2575151a7306487ab7fb646b0bb33e1 := by decide +kernel

private theorem tail145 : mchunk 145 335 = 0x858c6a1232cdd0babac88bdafeb6670de6f4a45f13db42154bbde2ff95c81820d6014f9c6b92a2569ff2c0d7a269a8b2f82e151164aaf668b55960774a8cc9a48345d8c48f8f236a06f4fc66af4fb436e079237e4b31d7b9f9252d9d80f042c3a338bacca64518735d3dcbb5239a1dd0fea6aaf404c6658eee63e84ad6a3a8f0cef3c4bb8c39ef98bb17eab283fe8925667e4a2893347dd4646a96fa9d2a97ffc481ac7a56139f4d731c69eea := by
  calc
    mchunk 145 335 = mchunk 145 4 + mchunk 149 331 :=
      PhaseTail.mchunk_add 145 4 331
    _ = 0x858c662b58ec6fc06513e3be8f41b992835e4afc039472ad371337beaa10cb83533117fd87606c8533484b8cc61759390ff01ddad8662734be2a75d06490b435c12704de312f8c1751057b626bcf9703432f7dc551f37f26e4caf46818ad8f3323a79d2ef909c2b7a45d79a8bbfd17a61b45128516615f771ed4b99a6e53cc0849d6e592a18fe22bf2625d5e75503ecc8f011e900a6e14c382e4298c510522eaaa0ea631db5ba3e90810b6b09 + 0x3e6d9e160fa55b4a81c6f74ad7b639659631046cf6814aaab40ebb74c9d82d0379ee43235d16caa754adc524f79e83df7368c44cf33f72eeaa6e5fc156ec21ed3e65e5f9752b5ef810443801d339d49a5b8f93e5893145a39356842b3907f911d9dad3b55bbb8e0520c679d062ae361986eee650617cf8f2eb0684fdce8851cdf28eaaa0d6cc8b58d540eae4a58d77d2b9888c66910e1866d6e4c2575151a7306487ab7fb646b0bb33e1 := congrArg₂ (· + ·) block145 tail149
    _ = 0x858c6a1232cdd0babac88bdafeb6670de6f4a45f13db42154bbde2ff95c81820d6014f9c6b92a2569ff2c0d7a269a8b2f82e151164aaf668b55960774a8cc9a48345d8c48f8f236a06f4fc66af4fb436e079237e4b31d7b9f9252d9d80f042c3a338bacca64518735d3dcbb5239a1dd0fea6aaf404c6658eee63e84ad6a3a8f0cef3c4bb8c39ef98bb17eab283fe8925667e4a2893347dd4646a96fa9d2a97ffc481ac7a56139f4d731c69eea := by decide +kernel

private theorem tail141 : mchunk 141 339 = 0x13e8cd597dcac980edecfd3920e491865283dee1399761212c2781c787be7932a3ae5aa65323976b70b281ec5319dafa0b4a313cee900a1f59ef073ec4fbfe51bd6c6e9e1df6bdabdeb634c056d071ae343d1a694d01e68451d04745363725c1ac88e9267deaffcd91101211678943900b6456c66154b58bf7ace8f0d9ec78ca5c886ea10064744f8b40ead0b385b9f54c4654d565ab2de39e9557381ddbbe6d23cdd27650079158b9750531a4d681a := by
  calc
    mchunk 141 339 = mchunk 141 4 + mchunk 145 335 :=
      PhaseTail.mchunk_add 141 4 335
    _ = 0x13e8ccd3f160b74e201c427e5858b6879c1cd0fa44f3020d50e56c7bc9db799cdb9639d051d3faffde102b4c60590357a1a17e44c07af8baaef89e896b9b870730a2ca1ad81df91c4f92cab961d40afee488e388d3de68391ff88d4c11098840bc462583453033274bf79eb429bd8e6c714685c7baa9c18731475a0276042df3b8df7dd20c9fb8c3515152159b9b07714dbd2f6ee76105506a1782d3b344c3cff935d2b1ce5b1702a5d5b7be886c930 + 0x858c6a1232cdd0babac88bdafeb6670de6f4a45f13db42154bbde2ff95c81820d6014f9c6b92a2569ff2c0d7a269a8b2f82e151164aaf668b55960774a8cc9a48345d8c48f8f236a06f4fc66af4fb436e079237e4b31d7b9f9252d9d80f042c3a338bacca64518735d3dcbb5239a1dd0fea6aaf404c6658eee63e84ad6a3a8f0cef3c4bb8c39ef98bb17eab283fe8925667e4a2893347dd4646a96fa9d2a97ffc481ac7a56139f4d731c69eea := congrArg₂ (· + ·) block141 tail145
    _ = 0x13e8cd597dcac980edecfd3920e491865283dee1399761212c2781c787be7932a3ae5aa65323976b70b281ec5319dafa0b4a313cee900a1f59ef073ec4fbfe51bd6c6e9e1df6bdabdeb634c056d071ae343d1a694d01e68451d04745363725c1ac88e9267deaffcd91101211678943900b6456c66154b58bf7ace8f0d9ec78ca5c886ea10064744f8b40ead0b385b9f54c4654d565ab2de39e9557381ddbbe6d23cdd27650079158b9750531a4d681a := by decide +kernel

private theorem tail137 : mchunk 137 343 = 0x351f7f235c2a676b4dbada38dbd7492d61e8ed25e2c4b84a04be91a8f91abee3b411149e0e1e4a6aa8e093b44294d40bf7363339e12d41aa2163667a290bb0f77e3eda1e9895232c790c47fa604113d3022814483357aa242e4e68d4dc3fcd89a7d8fee50bb6c50e869b4d1bc8093cf7e211f98474ad4207734df19c3727c8587bc08593f512b97541cbe85d0b9331ae8b8310d3ce136ae73975dd30623d67e2d51e5c45cfd55d80bb282e950cf671d59deb := by
  calc
    mchunk 137 343 = mchunk 137 4 + mchunk 141 339 :=
      PhaseTail.mchunk_add 137 4 339
    _ = 0x351f7de4cf54cf8ea122cb5a0c03b71f18d087fda4d6a4b08eac7ee680fe4667cc7dea632873e5386f69dca91a760eda598692853e1972c120c170db3897c4a7be59be47d1ab414d0d318a0efcf50e65fb0d310461b115540fe623b7d7cb7a26357ce41c7d245d2fd69e740ac6e8267f4dd8f8ce2f40dbf227f532216898bab9b433dfcb6e28a96efa86efa8fce626762fe3bc0f68c6148c8697a3470cc9e60519378a08f2adf8804212a2fdbca3578835d1 + 0x13e8cd597dcac980edecfd3920e491865283dee1399761212c2781c787be7932a3ae5aa65323976b70b281ec5319dafa0b4a313cee900a1f59ef073ec4fbfe51bd6c6e9e1df6bdabdeb634c056d071ae343d1a694d01e68451d04745363725c1ac88e9267deaffcd91101211678943900b6456c66154b58bf7ace8f0d9ec78ca5c886ea10064744f8b40ead0b385b9f54c4654d565ab2de39e9557381ddbbe6d23cdd27650079158b9750531a4d681a := congrArg₂ (· + ·) block137 tail141
    _ = 0x351f7f235c2a676b4dbada38dbd7492d61e8ed25e2c4b84a04be91a8f91abee3b411149e0e1e4a6aa8e093b44294d40bf7363339e12d41aa2163667a290bb0f77e3eda1e9895232c790c47fa604113d3022814483357aa242e4e68d4dc3fcd89a7d8fee50bb6c50e869b4d1bc8093cf7e211f98474ad4207734df19c3727c8587bc08593f512b97541cbe85d0b9331ae8b8310d3ce136ae73975dd30623d67e2d51e5c45cfd55d80bb282e950cf671d59deb := by decide +kernel

private theorem tail133 : mchunk 133 347 = 0x9f1ae5691f7944cb39439329880d008c052b50b2205d0be1d7ae07fd68d71ab6c11077d5d7946f0cde656c53129b1bf439ee9e5cd67e04b7cd37244e2f2b59255b24750a93d5b70f1cb27e45fc0632676870aa512a0c63e5727358e73a03db2d0b7444f1d42722df9be66dab5370b807a25052a8ed5d6dfa8d72f9c638e1159aa85d15e4626c2a9db9f1b0864e403fb476e57ce27c9a453500e76592dad483922a45d7886d34639702b36c6c484559231c9d82507 := by
  calc
    mchunk 133 347 = mchunk 133 4 + mchunk 137 343 :=
      PhaseTail.mchunk_add 133 4 343
    _ = 0x9f1ae21727870f0892ccde4dda6972ce90987a93918aadb58c2967b17fbc8b2515223c94c64a8e2af9bec1c5095fd7caecaddee9734a66a4f91c8237f8c3b694a014fd26a633cd85ca7fb6b537868c6357337a2ea8c7e0aff7d1160253768d690e9baa744438d2242f9585419e9efb870e80d487cdc526afb952829159c752282bd78e285a12eb4c8e5a5c698fba6efb43ca942a4b8d0853ca38f1fb7d017d6e53c7aa3687700699acdb60b9c55c0853b5802871c + 0x351f7f235c2a676b4dbada38dbd7492d61e8ed25e2c4b84a04be91a8f91abee3b411149e0e1e4a6aa8e093b44294d40bf7363339e12d41aa2163667a290bb0f77e3eda1e9895232c790c47fa604113d3022814483357aa242e4e68d4dc3fcd89a7d8fee50bb6c50e869b4d1bc8093cf7e211f98474ad4207734df19c3727c8587bc08593f512b97541cbe85d0b9331ae8b8310d3ce136ae73975dd30623d67e2d51e5c45cfd55d80bb282e950cf671d59deb := congrArg₂ (· + ·) block133 tail137
    _ = 0x9f1ae5691f7944cb39439329880d008c052b50b2205d0be1d7ae07fd68d71ab6c11077d5d7946f0cde656c53129b1bf439ee9e5cd67e04b7cd37244e2f2b59255b24750a93d5b70f1cb27e45fc0632676870aa512a0c63e5727358e73a03db2d0b7444f1d42722df9be66dab5370b807a25052a8ed5d6dfa8d72f9c638e1159aa85d15e4626c2a9db9f1b0864e403fb476e57ce27c9a453500e76592dad483922a45d7886d34639702b36c6c484559231c9d82507 := by decide +kernel

private theorem tail129 : mchunk 129 351 = 0x218d66786268c16ddc9cfc74e5d9dd08b82f5a213a022b56aa64ab51aefe2ffca3c9da8fa9d1def72ac2ebd48f911c3f6917261db987d4ac35763c00dcaec937514af6357d856b3358ed8a8dd97c91e06be6890e636467681f77533b4a1b8108cb835149fa35249c79b56bd2f28d7ce56b46f9e973c8bc429685eeeb61f1848583acdea9159d4a3739f972555376721d6bf1580df73ab827f1a1dbf852a9886f0ad7936fa1511fccac9f22803876fc4cd05ae39a0f425e6 := by
  calc
    mchunk 129 351 = mchunk 129 4 + mchunk 133 347 :=
      PhaseTail.mchunk_add 129 4 347
    _ = 0x218d65d94783584e6358313ba246b380ab2ece1c0eb179364d58c97a00f63293ccaf23ce995a091f9653def62a24c92ccdfb31e3cae977d5b7718433a58a7b0825f1d0da5910609f83367b7126fe4be465b421a5f2ba163e13136dc8d6c299cec7a8243e85f032c852928c370c1fd191fa8ef247237613553917f45deef7be4ca2974400b88765d4cdced49b61c5ebcf2bb1a39711bdd5ab575ca6f76b43f594365401455b79975f783b8b7d850a90048b01c07d71c00df + 0x9f1ae5691f7944cb39439329880d008c052b50b2205d0be1d7ae07fd68d71ab6c11077d5d7946f0cde656c53129b1bf439ee9e5cd67e04b7cd37244e2f2b59255b24750a93d5b70f1cb27e45fc0632676870aa512a0c63e5727358e73a03db2d0b7444f1d42722df9be66dab5370b807a25052a8ed5d6dfa8d72f9c638e1159aa85d15e4626c2a9db9f1b0864e403fb476e57ce27c9a453500e76592dad483922a45d7886d34639702b36c6c484559231c9d82507 := congrArg₂ (· + ·) block129 tail133
    _ = 0x218d66786268c16ddc9cfc74e5d9dd08b82f5a213a022b56aa64ab51aefe2ffca3c9da8fa9d1def72ac2ebd48f911c3f6917261db987d4ac35763c00dcaec937514af6357d856b3358ed8a8dd97c91e06be6890e636467681f77533b4a1b8108cb835149fa35249c79b56bd2f28d7ce56b46f9e973c8bc429685eeeb61f1848583acdea9159d4a3739f972555376721d6bf1580df73ab827f1a1dbf852a9886f0ad7936fa1511fccac9f22803876fc4cd05ae39a0f425e6 := by decide +kernel

private theorem tail125 : mchunk 125 355 = 0x80086d3ad63db03c52022fcb59a7945304e285230621e8a1aaa01ff89cdaf71e5405d77ee07511a7f68b948b45dd8992db7dd6c8c8b70e89ef2c491aec1daccd81f788c7a124211de6961034984a6255a513002974e705cf31167fe4b2b25c65313fe668e3bd862f9c10aed4b6d8d5655064b1f44a32b6552342cc45c35b2d098e35c3076ebe3696bbf9744c8100c796f595c810fe3b2cdfbccfa3636fd88dc4a90d330651f11a4d28e223539f96c9a626869783cc206e29e7fc := by
  calc
    mchunk 125 355 = mchunk 125 4 + mchunk 129 351 :=
      PhaseTail.mchunk_add 125 4 351
    _ = 0x80086b21ffd62a15c5eb520189e045f56711f9a0107fd50187eab5525225dc2e71060d4242cc170ad89c21df17204099c9b9e037565532f171e185c3885d9f02956413b2f1c0c9458fe2daa5bfa184bddbf4f96b0c561f98ea9ffded3d7ea7c3792f59b0aea8e68c49c6e739601ba63c78965b3fda941f18977ea2dd646c76ea75ed6acca0d3a53ce75600ace9db725f8e73f151e8ba4d6c114d24495219089a10864258d8ba203816e55889ad6ec61eb6c1ca7e1de6cd35c216 + 0x218d66786268c16ddc9cfc74e5d9dd08b82f5a213a022b56aa64ab51aefe2ffca3c9da8fa9d1def72ac2ebd48f911c3f6917261db987d4ac35763c00dcaec937514af6357d856b3358ed8a8dd97c91e06be6890e636467681f77533b4a1b8108cb835149fa35249c79b56bd2f28d7ce56b46f9e973c8bc429685eeeb61f1848583acdea9159d4a3739f972555376721d6bf1580df73ab827f1a1dbf852a9886f0ad7936fa1511fccac9f22803876fc4cd05ae39a0f425e6 := congrArg₂ (· + ·) block125 tail129
    _ = 0x80086d3ad63db03c52022fcb59a7945304e285230621e8a1aaa01ff89cdaf71e5405d77ee07511a7f68b948b45dd8992db7dd6c8c8b70e89ef2c491aec1daccd81f788c7a124211de6961034984a6255a513002974e705cf31167fe4b2b25c65313fe668e3bd862f9c10aed4b6d8d5655064b1f44a32b6552342cc45c35b2d098e35c3076ebe3696bbf9744c8100c796f595c810fe3b2cdfbccfa3636fd88dc4a90d330651f11a4d28e223539f96c9a626869783cc206e29e7fc := by decide +kernel

private theorem tail121 : mchunk 121 359 = 0x22ad22516a788088c1ebcb372455c0b056807ce4fa32ea3bfc3999ecee9b3ae7c1b0c160514a8d3be873a412b79e6fc55e1babdbde16f465897b215ce9bc1c613473fdf56f28470eb79fb9480e0e5e806dcc8c5a8a43b73c08a5d44a278af04ef6e3efb330f04a572d0605ac1ad4d510aa91cf061755533a8efbe8eed52b56c9f8b03c0ef3d41a0eab7f3f8bf4fcb47afcf65fe032877988471811edfc7d456989eb4fbf4f907c88218a6f4549572690ce15daaf6827225b421cc78fdc := by
  calc
    mchunk 121 359 = mchunk 121 4 + mchunk 125 355 :=
      PhaseTail.mchunk_add 121 4 355
    _ = 0x22ad21d1620b45b2843b8ee52225f556aeec29e017adc735da50f8424e7b424ae6b9a30c4b730e5b7361fc1c2c09e47f8092190060402b9cd26c976dbd73017516c73073779f7f6d937e9b6177fe29e8236a36b577438dc721a00519110b0b9c44878a81f109e1736f7fd6100a260059d1bc69b5b2a35ef05c4593cb925f11069d833280be11129fed48a8cffb8867f9fc2ec8ea9cbf688a0beb32312cd9e1f9b15d8b16425d76363070221c6733d2f1374c3488e18f9e8f21ae9da7e0 + 0x80086d3ad63db03c52022fcb59a7945304e285230621e8a1aaa01ff89cdaf71e5405d77ee07511a7f68b948b45dd8992db7dd6c8c8b70e89ef2c491aec1daccd81f788c7a124211de6961034984a6255a513002974e705cf31167fe4b2b25c65313fe668e3bd862f9c10aed4b6d8d5655064b1f44a32b6552342cc45c35b2d098e35c3076ebe3696bbf9744c8100c796f595c810fe3b2cdfbccfa3636fd88dc4a90d330651f11a4d28e223539f96c9a626869783cc206e29e7fc := congrArg₂ (· + ·) block121 tail125
    _ = 0x22ad22516a788088c1ebcb372455c0b056807ce4fa32ea3bfc3999ecee9b3ae7c1b0c160514a8d3be873a412b79e6fc55e1babdbde16f465897b215ce9bc1c613473fdf56f28470eb79fb9480e0e5e806dcc8c5a8a43b73c08a5d44a278af04ef6e3efb330f04a572d0605ac1ad4d510aa91cf061755533a8efbe8eed52b56c9f8b03c0ef3d41a0eab7f3f8bf4fcb47afcf65fe032877988471811edfc7d456989eb4fbf4f907c88218a6f4549572690ce15daaf6827225b421cc78fdc := by decide +kernel

private theorem tail117 : mchunk 117 363 = 0xab6657f22f7d6adadc9f531fe28c6cc05dfaa4ac80c12e9e23788f42dcfbe238e325da13dd757132e485e9861242faf6333849012e9e7059c4012875ca1380cbe8f9d6c0fcb438899fef67c0da9e2661cc09edcca74e706956ec264c4e542b7b55fa9482ef0076dfec7937439fff13508f6a2cc704295774349689127a6a1e2073d7bfab3192f247d481b9b4d079485cd411e13255ea147ad3ca92bc747fa5efaaadb10cdc7e501012ba4d885c1c19b05a48b88de6c6c45e43c4d896c32d865 := by
  calc
    mchunk 117 363 = mchunk 117 4 + mchunk 121 359 :=
      PhaseTail.mchunk_add 117 4 359
    _ = 0xab6655c75d5854335496c70125d8fa7b01ef9f4478f2defaf4d4cf7f435d134f2f775df8d15f6c1e3bb22afed801cf7c4c3bf31f73e0b27854bacfde17fdb2302733c379bcd4e1971b7e7c46df09a580e621e6efde88c7c51b7865c1f10f8902a6f5a514b00543d0e7d3c4733fa451a34219221de738f5fedf62e022bbdb30cdbe6b20202dd2030a92e0cefcdc80890d08ca3162efec11525c320e4af360c627d657186e27825b170af1cb6fb527c51ae7dfabac891bcddbd19f2474f6b4889 + 0x22ad22516a788088c1ebcb372455c0b056807ce4fa32ea3bfc3999ecee9b3ae7c1b0c160514a8d3be873a412b79e6fc55e1babdbde16f465897b215ce9bc1c613473fdf56f28470eb79fb9480e0e5e806dcc8c5a8a43b73c08a5d44a278af04ef6e3efb330f04a572d0605ac1ad4d510aa91cf061755533a8efbe8eed52b56c9f8b03c0ef3d41a0eab7f3f8bf4fcb47afcf65fe032877988471811edfc7d456989eb4fbf4f907c88218a6f4549572690ce15daaf6827225b421cc78fdc := congrArg₂ (· + ·) block117 tail121
    _ = 0xab6657f22f7d6adadc9f531fe28c6cc05dfaa4ac80c12e9e23788f42dcfbe238e325da13dd757132e485e9861242faf6333849012e9e7059c4012875ca1380cbe8f9d6c0fcb438899fef67c0da9e2661cc09edcca74e706956ec264c4e542b7b55fa9482ef0076dfec7937439fff13508f6a2cc704295774349689127a6a1e2073d7bfab3192f247d481b9b4d079485cd411e13255ea147ad3ca92bc747fa5efaaadb10cdc7e501012ba4d885c1c19b05a48b88de6c6c45e43c4d896c32d865 := by decide +kernel

private theorem tail113 : mchunk 113 367 = 0x3caeaa39d50027b2c80172ee5364abe6f91d4160b9bbd2a613bed486c36cc81ff8e99c2990c13cff1d07e2d23b3fba214d60e8d9859310799775fe7180aa99b67a93ef074c02adb4cb548da9d7ff0a10b4b0cbc3a555ef91e9b60d3e4e7bc33e61d4f17422e223f12a7b1af4fb64ecfe76bb6a97854de5e485304916e623535e98a7281950acf7cf373014bb30349f9fe6eea81c3d7d44f38e065d0c6e7f10f518381ae1b52f330c616f2fa39b195d051ca1891675b19b7be58e223d448395c41db80 := by
  calc
    mchunk 113 367 = mchunk 113 4 + mchunk 117 363 :=
      PhaseTail.mchunk_add 113 4 363
    _ = 0x3caea98e6ea835834a969811b4118c046cb08102bf172625529036634add8542fd0763466ae72921a796afedb556340f0a65f2a64d4a0f4af905a4ad7f8223ec6713231e522becb8171c0409e8974936168a69f79b6822ea9b45a3e7625576f00da9761e284da1022a043b08822da95e77a81a081b211ee05bd8d4e24f9a40e42e8907a578ed4c9da43dcce6ae7aeacf6da64b482b9c129da3f1e238a3ec548098922b37077e262fe31f1f90e0cbd4a90087d8bc2cf90d951ec9c3f97faaff00f031b + 0xab6657f22f7d6adadc9f531fe28c6cc05dfaa4ac80c12e9e23788f42dcfbe238e325da13dd757132e485e9861242faf6333849012e9e7059c4012875ca1380cbe8f9d6c0fcb438899fef67c0da9e2661cc09edcca74e706956ec264c4e542b7b55fa9482ef0076dfec7937439fff13508f6a2cc704295774349689127a6a1e2073d7bfab3192f247d481b9b4d079485cd411e13255ea147ad3ca92bc747fa5efaaadb10cdc7e501012ba4d885c1c19b05a48b88de6c6c45e43c4d896c32d865 := congrArg₂ (· + ·) block113 tail117
    _ = 0x3caeaa39d50027b2c80172ee5364abe6f91d4160b9bbd2a613bed486c36cc81ff8e99c2990c13cff1d07e2d23b3fba214d60e8d9859310799775fe7180aa99b67a93ef074c02adb4cb548da9d7ff0a10b4b0cbc3a555ef91e9b60d3e4e7bc33e61d4f17422e223f12a7b1af4fb64ecfe76bb6a97854de5e485304916e623535e98a7281950acf7cf373014bb30349f9fe6eea81c3d7d44f38e065d0c6e7f10f518381ae1b52f330c616f2fa39b195d051ca1891675b19b7be58e223d448395c41db80 := by decide +kernel

private theorem tail109 : mchunk 109 371 = 0x18bef6920d923a8f45b771e23bb1c79bcdaaaf75f09b040a0272e3194b542e3d50be545b9ccd327c23b1117133f7095fb833bec86de26982b413f1d7d7a0755680e9b19aba63af0f327858d1954e7015e25c69c8388ee8a70a25fc21066993d078909a3d92819ed09dcd7132fd790a550a6059e9400376199dff2681cebd91b5745e151807a549590163d21790c1f2ea5825cb4b273b1688f0b7986734a843576eef15f40f7a41ea6e603e7e6bfb939a071c41d382628e023b12736b8557b3b9c19b50736fe := by
  calc
    mchunk 109 371 = mchunk 109 4 + mchunk 113 367 :=
      PhaseTail.mchunk_add 109 4 367
    _ = 0x18bef6555ee800ba458fbf1a3a3ed94868fec87cd359a35046a03d058c7fa779e3f63462b33108eb627412542c14372478799d7b0cf98ffd2103784061a203d5d64ffb202674a7c32fcaa40640c0c63de352591387c32501b4366a37505c5581fccd5bdbbd902aadbba98008825e1559a5735b728498de94501941fc9e747acf510ab67f607d3008546c02e060ad37ba23862b643892fa4b7372a4d92e4b36e8efde20dbd75f60353f2d321cfccbeffeedbf3cb6e0d9778c8976f785f73576753e058c55b7e + 0x3caeaa39d50027b2c80172ee5364abe6f91d4160b9bbd2a613bed486c36cc81ff8e99c2990c13cff1d07e2d23b3fba214d60e8d9859310799775fe7180aa99b67a93ef074c02adb4cb548da9d7ff0a10b4b0cbc3a555ef91e9b60d3e4e7bc33e61d4f17422e223f12a7b1af4fb64ecfe76bb6a97854de5e485304916e623535e98a7281950acf7cf373014bb30349f9fe6eea81c3d7d44f38e065d0c6e7f10f518381ae1b52f330c616f2fa39b195d051ca1891675b19b7be58e223d448395c41db80 := congrArg₂ (· + ·) block109 tail113
    _ = 0x18bef6920d923a8f45b771e23bb1c79bcdaaaf75f09b040a0272e3194b542e3d50be545b9ccd327c23b1117133f7095fb833bec86de26982b413f1d7d7a0755680e9b19aba63af0f327858d1954e7015e25c69c8388ee8a70a25fc21066993d078909a3d92819ed09dcd7132fd790a550a6059e9400376199dff2681cebd91b5745e151807a549590163d21790c1f2ea5825cb4b273b1688f0b7986734a843576eef15f40f7a41ea6e603e7e6bfb939a071c41d382628e023b12736b8557b3b9c19b50736fe := by decide +kernel

private theorem tail105 : mchunk 105 375 = 0xbafd6949996a3a0c61f5d40637a98a5827b12a5098fa0340eeba68a128d161d40f96c7155109fbbc15592d07779107ce0e909874b529fe8706a2f4ce21ad46daff80dde50958a8ef0cd6914d52adfe1d58347c03c80724324827046c3165fc303e95358f92cf562c080f96306a83a3850cb1c5120783670f29a4ac464926826eedc8f80f4d6e920ae48ee06c3f49ccd21f7380f8d4894bc4e582619383d1c8201378e7e8c28af1861a08d7a46c8098f95965094423de77d878bd2db97b3aec5e76d243c7d2a40745 := by
  calc
    mchunk 105 375 = mchunk 105 4 + mchunk 109 371 :=
      PhaseTail.mchunk_add 105 4 371
    _ = 0xbafd67bdaa0119333e4cdfaac08b669d0b376d75ee02a4373e79c879fa9fcd1eccb2f2096bc441ef42316acc6679f48e9dfa9cf1793d77a8e00ac98ce28fc960f82b75d66e3efd48d1e59e25cd20e4c871331dde016aa0a9599c93c9d1a3ebc9a5582e06892b7d03ee228c53937073ad7c0c746c01e4d30ef243126656be658314ada0c96c1d11908ff95056022853c60044db7677d499513419d2880a4b54d58f4370f9d12bb08e75ea30be6898b239a02b68d25fc13fb24fdd0a0854043408fb96a7ae1d9cd047 + 0x18bef6920d923a8f45b771e23bb1c79bcdaaaf75f09b040a0272e3194b542e3d50be545b9ccd327c23b1117133f7095fb833bec86de26982b413f1d7d7a0755680e9b19aba63af0f327858d1954e7015e25c69c8388ee8a70a25fc21066993d078909a3d92819ed09dcd7132fd790a550a6059e9400376199dff2681cebd91b5745e151807a549590163d21790c1f2ea5825cb4b273b1688f0b7986734a843576eef15f40f7a41ea6e603e7e6bfb939a071c41d382628e023b12736b8557b3b9c19b50736fe := congrArg₂ (· + ·) block105 tail109
    _ = 0xbafd6949996a3a0c61f5d40637a98a5827b12a5098fa0340eeba68a128d161d40f96c7155109fbbc15592d07779107ce0e909874b529fe8706a2f4ce21ad46daff80dde50958a8ef0cd6914d52adfe1d58347c03c80724324827046c3165fc303e95358f92cf562c080f96306a83a3850cb1c5120783670f29a4ac464926826eedc8f80f4d6e920ae48ee06c3f49ccd21f7380f8d4894bc4e582619383d1c8201378e7e8c28af1861a08d7a46c8098f95965094423de77d878bd2db97b3aec5e76d243c7d2a40745 := by decide +kernel

private theorem tail101 : mchunk 101 379 = 0x66dff5a156ee19e28bd93ee3d8a215388a98eb6e5a1a3bd08dbfb35b33470e05a365dc29bcb557342205e63890c828764321ef7c1cf375beb11c52c2651c45eb2e5e60b6fabf3f06cfa03b4d7778fe20bbcea7914e45d3b65ccfc2e131add994d8c5caf59e41d45a8871a957f61de57077580f79d471824c12e16dddde2095bedc16559df5a4a77c3dbd7fffb3cc12b7cd2226524959c99675ed7b9c4e31f0dd56c0afd1fc68bd4ff140b54c10b26ccbfece262726aa7290eba3ed22cc4bdf922395ac14145efdd1fcf041 := by
  calc
    mchunk 101 379 = mchunk 101 4 + mchunk 105 375 :=
      PhaseTail.mchunk_add 101 4 375
    _ = 0x66dff4e65984d049219f3281e2ce0f00e10e9346a8efeb3793bc726c78de6cdcd204081a25ee41e3180a2a23379b20feb21a216d8c5b0109871dcbbbc22777c9811785b779e159fd76f74c40a0e7b0ce0dd08a3919c9cfee55ab90990aa96d6372c99ab7090c44c7b91b7d4fe687b505f3b48a6d22ac70448f7a5eb439744f75b593e6b02cac982ecf2b751b24eba67883555432d5d8d0c1eca1b6b6cbd05d5984f88fbe8380d48d664f2f3207dac85f7e352ccdc1a12e6d0d2c14aa0f1e2616e8a94d9d421b35ff58e8fc + 0xbafd6949996a3a0c61f5d40637a98a5827b12a5098fa0340eeba68a128d161d40f96c7155109fbbc15592d07779107ce0e909874b529fe8706a2f4ce21ad46daff80dde50958a8ef0cd6914d52adfe1d58347c03c80724324827046c3165fc303e95358f92cf562c080f96306a83a3850cb1c5120783670f29a4ac464926826eedc8f80f4d6e920ae48ee06c3f49ccd21f7380f8d4894bc4e582619383d1c8201378e7e8c28af1861a08d7a46c8098f95965094423de77d878bd2db97b3aec5e76d243c7d2a40745 := congrArg₂ (· + ·) block101 tail105
    _ = 0x66dff5a156ee19e28bd93ee3d8a215388a98eb6e5a1a3bd08dbfb35b33470e05a365dc29bcb557342205e63890c828764321ef7c1cf375beb11c52c2651c45eb2e5e60b6fabf3f06cfa03b4d7778fe20bbcea7914e45d3b65ccfc2e131add994d8c5caf59e41d45a8871a957f61de57077580f79d471824c12e16dddde2095bedc16559df5a4a77c3dbd7fffb3cc12b7cd2226524959c99675ed7b9c4e31f0dd56c0afd1fc68bd4ff140b54c10b26ccbfece262726aa7290eba3ed22cc4bdf922395ac14145efdd1fcf041 := by decide +kernel

private theorem tail97 : mchunk 97 383 = 0x4259e60d36ba5d4cce785cbfeb35267e94a590270621c26a6ca3780eebead0060b0ead0ad7e68cb13720da205b1e54244d1ed727df76d9d8531707f80b4a70a0945ea34ae8805c7e3ddb76fb82aa2185c9172e08288c968e2cb8ff2c815ac400b2bf0e31ccca696d0aed00863fc0b4503cdb22f45ca297dcaf29c2d6c2163f18f767d2472e7aeb6d93246e90652ab980d728ff37467986e6526ca459090038c18683829e19a8e466c7d971a8b68afc307a5abffac80db5bb6a9f5e9755e1668d6a64b681537e241070815186e132 := by
  calc
    mchunk 97 383 = mchunk 97 4 + mchunk 101 379 :=
      PhaseTail.mchunk_add 97 4 379
    _ = 0x4259e5a656c4bbf5e05e7a3411f642a5f290579c6d3654105267a7812c3774d2c400a767720a62f481c9a5fe55381b9384f660e4bd875dbb5fa14946eef7ae3b7818b81c8a1fa5837e9c702be26ed40e50190d4c59e5053fe6e548cfb197e2cf04e5795906ff73cec918a5fdce175c5a1ef5b27d04931e083da776c3e0a8613ad6d2136b18254d77ee7cf252a7aab9cd0b16476a2453349cf8a30de31b849c735492a54758f9126a5f1c21b775d5b01fc7edf3fbf9e78e94c02ccdabb1f443c11e85245dbdd20ffc11837f89f0f1 + 0x66dff5a156ee19e28bd93ee3d8a215388a98eb6e5a1a3bd08dbfb35b33470e05a365dc29bcb557342205e63890c828764321ef7c1cf375beb11c52c2651c45eb2e5e60b6fabf3f06cfa03b4d7778fe20bbcea7914e45d3b65ccfc2e131add994d8c5caf59e41d45a8871a957f61de57077580f79d471824c12e16dddde2095bedc16559df5a4a77c3dbd7fffb3cc12b7cd2226524959c99675ed7b9c4e31f0dd56c0afd1fc68bd4ff140b54c10b26ccbfece262726aa7290eba3ed22cc4bdf922395ac14145efdd1fcf041 := congrArg₂ (· + ·) block97 tail101
    _ = 0x4259e60d36ba5d4cce785cbfeb35267e94a590270621c26a6ca3780eebead0060b0ead0ad7e68cb13720da205b1e54244d1ed727df76d9d8531707f80b4a70a0945ea34ae8805c7e3ddb76fb82aa2185c9172e08288c968e2cb8ff2c815ac400b2bf0e31ccca696d0aed00863fc0b4503cdb22f45ca297dcaf29c2d6c2163f18f767d2472e7aeb6d93246e90652ab980d728ff37467986e6526ca459090038c18683829e19a8e466c7d971a8b68afc307a5abffac80db5bb6a9f5e9755e1668d6a64b681537e241070815186e132 := by decide +kernel

private theorem tail93 : mchunk 93 387 = 0x3283ceca0d7a661c8435aa717e31d39d37ac5ac4779077c148fcb65b99b1afaafe0e4747303b9e20f65fc28d50b9ca19c764d3bfd7d0f902fa6fe4437b2403e0c548a0e716b5c1953955f38058f297a98986fa37402af1eda6b46ed40d96c0408cd248d8f4e5a768db5921f501f07f1d9a38c893870b87c12e4890fed7415d7213d3ce11db08a3ea9f5aa807273590148d56a7dadd55212bd223ba371249369df2bce36964656d7e8b4176a25f2181c1e5ba389a10992bbc054eb064a820aa29484f545a2cd246bf5e877876b1a4e4e910 := by
  calc
    mchunk 93 387 = mchunk 93 4 + mchunk 97 383 :=
      PhaseTail.mchunk_add 93 4 383
    _ = 0x3283ce87b39458e5c9d85da305d513b20285dc2fd20050bb273a4beef639a0bf133e413c218e93490fd311562fdfa9bea910af72b8f9d12383960bf0641c0bd57ad80052b81276acb8f975427d7b9c26df65746e28fce9c51a1de0a7549793bf320e482635d7759c10efb4ea14eff8ddd9847856abe893648bb0b44fad7e86affd94b51a73365cbc246f3a7402c6ffaf629d2703b455e9e5589cd3e4a5a4dd94f28421e2e0e2cf64e25d0fda85afd90b5abe081fb5d930f3f798f4fa08c212d366e8c6efc81bc56be063680630535e07de + 0x4259e60d36ba5d4cce785cbfeb35267e94a590270621c26a6ca3780eebead0060b0ead0ad7e68cb13720da205b1e54244d1ed727df76d9d8531707f80b4a70a0945ea34ae8805c7e3ddb76fb82aa2185c9172e08288c968e2cb8ff2c815ac400b2bf0e31ccca696d0aed00863fc0b4503cdb22f45ca297dcaf29c2d6c2163f18f767d2472e7aeb6d93246e90652ab980d728ff37467986e6526ca459090038c18683829e19a8e466c7d971a8b68afc307a5abffac80db5bb6a9f5e9755e1668d6a64b681537e241070815186e132 := congrArg₂ (· + ·) block93 tail97
    _ = 0x3283ceca0d7a661c8435aa717e31d39d37ac5ac4779077c148fcb65b99b1afaafe0e4747303b9e20f65fc28d50b9ca19c764d3bfd7d0f902fa6fe4437b2403e0c548a0e716b5c1953955f38058f297a98986fa37402af1eda6b46ed40d96c0408cd248d8f4e5a768db5921f501f07f1d9a38c893870b87c12e4890fed7415d7213d3ce11db08a3ea9f5aa807273590148d56a7dadd55212bd223ba371249369df2bce36964656d7e8b4176a25f2181c1e5ba389a10992bbc054eb064a820aa29484f545a2cd246bf5e877876b1a4e4e910 := by decide +kernel

private theorem tail89 : mchunk 89 391 = 0x2dbca1c844e727f113b96348ad41566d8a52a115c17b1f1564b09f94c167b8432194171c1132cdf2d27b3bd26bc8963ec29229e6074373923dd846f99975fad3666e6ddc7a587458530fe381dd564b85413d7a60e498d225ad9345bfde9a4aaea021784d76b164d8eca684a3cc28adbf022b3ba7d527e6c4ba517d7024ee0ea461f627dc61a09827e0f9d0c969383cc557e3b66e58642ff9bb810c153fccda721c993436633117c24d8052a02e31d41b1a354e61afb779497a941bfa6c8594c882b15f53beca8a3451c3c38307f6cb5841dcf490 := by
  calc
    mchunk 89 391 = mchunk 89 4 + mchunk 93 387 :=
      PhaseTail.mchunk_add 89 4 387
    _ = 0x2dbca195c1185de3995346c47796e4ef587f03de15205a9dd438de4bc4b15ca96fe46c1e02eb86c296dd1adc0c0608ee08c8101ea26fb3ba6cdf43ff2991b758426a8d1731b78d419d4e4e488762cb2c4ea5d0d75d9e9ae582a158192a2b76a1096137c0a4688be406ff1bc87306b8bd11ac1e0d9c5f533daec9bc41dc5d0fcd2098b5c88dd2864cd855e62a0e90359e2253a1e101bc551c665fe0431c12a35fd3629643a64dae5de812d414ecbb31bbf8b38c7bf57edf38e1685ff51dd530206207360b6f7630077f7d0424807e54a69cf80b80 + 0x3283ceca0d7a661c8435aa717e31d39d37ac5ac4779077c148fcb65b99b1afaafe0e4747303b9e20f65fc28d50b9ca19c764d3bfd7d0f902fa6fe4437b2403e0c548a0e716b5c1953955f38058f297a98986fa37402af1eda6b46ed40d96c0408cd248d8f4e5a768db5921f501f07f1d9a38c893870b87c12e4890fed7415d7213d3ce11db08a3ea9f5aa807273590148d56a7dadd55212bd223ba371249369df2bce36964656d7e8b4176a25f2181c1e5ba389a10992bbc054eb064a820aa29484f545a2cd246bf5e877876b1a4e4e910 := congrArg₂ (· + ·) block89 tail93
    _ = 0x2dbca1c844e727f113b96348ad41566d8a52a115c17b1f1564b09f94c167b8432194171c1132cdf2d27b3bd26bc8963ec29229e6074373923dd846f99975fad3666e6ddc7a587458530fe381dd564b85413d7a60e498d225ad9345bfde9a4aaea021784d76b164d8eca684a3cc28adbf022b3ba7d527e6c4ba517d7024ee0ea461f627dc61a09827e0f9d0c969383cc557e3b66e58642ff9bb810c153fccda721c993436633117c24d8052a02e31d41b1a354e61afb779497a941bfa6c8594c882b15f53beca8a3451c3c38307f6cb5841dcf490 := by decide +kernel

private theorem tail85 : mchunk 85 395 = 0x31a6c30fbf30a33f483368520f8e83ab1927c092c4fdafe15cddcc673ae8642ab9556192a3bd4dae2f0d3fbf3cf94ffc3afddc343cfa827cf4744a70ed60c012c78215be7b3b4ac41fe2902e900224fecbdac20f90d6fc23d8e356dc94fd5e1885a47114c185dad0d1aedb2288e0032f88e557e4560710a2df6776a639b86540791ce746ad92b26fb0a3e61b486482a0c625710a7533bd170a8af17af7bd11ecaa147cda4ad3a266f0327da82f139b89dabb3b891ed1ffceeda742a1938eba8cb720624ce7c7635ca2aaad379e1fb607303225f275db42 := by
  calc
    mchunk 85 395 = mchunk 85 4 + mchunk 89 391 :=
      PhaseTail.mchunk_add 85 4 391
    _ = 0x31a6c2e2028edafa610b773e562b3afdd7d15308725c9a1fe1beb7028a48cf69519d1e710fa6319cfc3f4cecc1bd7d9072679d71aad09c75b100b8331519c679518742580ccd6e49c76e37db801ea321758f3cce535c9b3f4011312f01b79e39eb59c274a00d8d5a204a0235e25b5f63603798e22acb68cdb780b1ebe83af51b8b0e42e4b76ad60e100bbe3a4e93b9378de8abb2917d4ebea65af7bf76b0fcacdd3a0abdb19f6c03bf1abb5aaec0fb5ba8e7206ee9839e1f362df926ff72c020318b99ca36680f9dd82078e5da5c32ff3966cdb098e6b2 + 0x2dbca1c844e727f113b96348ad41566d8a52a115c17b1f1564b09f94c167b8432194171c1132cdf2d27b3bd26bc8963ec29229e6074373923dd846f99975fad3666e6ddc7a587458530fe381dd564b85413d7a60e498d225ad9345bfde9a4aaea021784d76b164d8eca684a3cc28adbf022b3ba7d527e6c4ba517d7024ee0ea461f627dc61a09827e0f9d0c969383cc557e3b66e58642ff9bb810c153fccda721c993436633117c24d8052a02e31d41b1a354e61afb779497a941bfa6c8594c882b15f53beca8a3451c3c38307f6cb5841dcf490 := congrArg₂ (· + ·) block85 tail89
    _ = 0x31a6c30fbf30a33f483368520f8e83ab1927c092c4fdafe15cddcc673ae8642ab9556192a3bd4dae2f0d3fbf3cf94ffc3afddc343cfa827cf4744a70ed60c012c78215be7b3b4ac41fe2902e900224fecbdac20f90d6fc23d8e356dc94fd5e1885a47114c185dad0d1aedb2288e0032f88e557e4560710a2df6776a639b86540791ce746ad92b26fb0a3e61b486482a0c625710a7533bd170a8af17af7bd11ecaa147cda4ad3a266f0327da82f139b89dabb3b891ed1ffceeda742a1938eba8cb720624ce7c7635ca2aaad379e1fb607303225f275db42 := by decide +kernel

private theorem tail81 : mchunk 81 399 = 0x41351f71f4a87d007d094dad95c2fa13de1663b995b1e4cfe5286698efc9dc846374593c37053c486a78aaaa95a6e69b79f773542222db20e7d1653ac4ade86855bc3e18b35e938764c9c7edf709f4ff59ce82206b6ec4ade4d889a4f42c8ecd417b501a579f4a62654f390d93b46edc9625065dbca02e0dba5d1586cd2b0dee69fd000b20a15f8e3faf94829b09bd505f39b5ed543259ac1e73ae029bf7b624f02b51f98fbb78dd794d15ff6ea7cf3ff77a89098befc712eaec74dd97737116112e88f2aca5a56804056cfd587e5a0f57c677a8899c48117261 := by
  calc
    mchunk 81 399 = mchunk 81 4 + mchunk 85 395 :=
      PhaseTail.mchunk_add 81 4 395
    _ = 0x41351f404de56d414c660e65625aa8044f92b8a06df1520ae778853c11fd75497b102e82e1a3a9a4ad2afc7b8867275e80a777192446a6e3ed4ee8465063777af4fc2b513148d50c297f03ce1479c66f57a9835490acb51d0ddc65cc10d5b238441d3794b32e35a0df74683be4d94c53b621d6d4d74849b7b34c72a765b467b4b197bf9203ba18e0acfd24d1f723a207fab715272ec14f36eab696f811063b2d3319654f7b3e9e92a5aaaf0f3c2a2710e3deff2ed0b43df418eca5eff030cf828273fc3b8c4358803ca2105aadd12271381070785776559b971f + 0x31a6c30fbf30a33f483368520f8e83ab1927c092c4fdafe15cddcc673ae8642ab9556192a3bd4dae2f0d3fbf3cf94ffc3afddc343cfa827cf4744a70ed60c012c78215be7b3b4ac41fe2902e900224fecbdac20f90d6fc23d8e356dc94fd5e1885a47114c185dad0d1aedb2288e0032f88e557e4560710a2df6776a639b86540791ce746ad92b26fb0a3e61b486482a0c625710a7533bd170a8af17af7bd11ecaa147cda4ad3a266f0327da82f139b89dabb3b891ed1ffceeda742a1938eba8cb720624ce7c7635ca2aaad379e1fb607303225f275db42 := congrArg₂ (· + ·) block81 tail85
    _ = 0x41351f71f4a87d007d094dad95c2fa13de1663b995b1e4cfe5286698efc9dc846374593c37053c486a78aaaa95a6e69b79f773542222db20e7d1653ac4ade86855bc3e18b35e938764c9c7edf709f4ff59ce82206b6ec4ade4d889a4f42c8ecd417b501a579f4a62654f390d93b46edc9625065dbca02e0dba5d1586cd2b0dee69fd000b20a15f8e3faf94829b09bd505f39b5ed543259ac1e73ae029bf7b624f02b51f98fbb78dd794d15ff6ea7cf3ff77a89098befc712eaec74dd97737116112e88f2aca5a56804056cfd587e5a0f57c677a8899c48117261 := by decide +kernel

private theorem tail77 : mchunk 77 403 = 0x68a013bedbfb108cfbefb162a6486cac40e779c593bceb2a1f0e4975bcf6a7dfd681f0c2f75536d8c8cf8a277168688d5501ac14262c872249751de99802264205db9e7c4fb863c67e625046810d088978d821f10d15eef86884d7c8f871bf3dd26cdd14526feeeacb89494bc982b30377cf5b0be7f0ec48f9acecfaf2c7a3ba02b8fd4a3e84d1e0ca03195a98df046dc23f051f5385abdd99e10552c6eda4099533eebde791e7a8b922bb8b5abb7d8ff09df86ee18afbc22a486c8121a60124abd067ba6066b258048eacd6495b8006ec33fc7134bfb47991f862a1e6 := by
  calc
    mchunk 77 403 = mchunk 77 4 + mchunk 81 399 :=
      PhaseTail.mchunk_add 77 4 399
    _ = 0x68a0137da6db9e985372b0e59cfabf167ded65e77d5931946d29799094900ef00ca56c5f82fbfaa1c39341bcf8bdbdf7ae1b109a2eb933002699fd01c69ceb7d57f33626937a4b131fcec8e1b7451a926ee322973e93ce8cf9c029e41fe81a49a5de0fd2d71fd4932c3ee6e67a49a56fc3607e75c2ea8e8c597edf4095b21cecd7ab0ee04184c6c028a38b1ae94a81d2b881b4c019cfbe8967875934533fa16d9d7dc9cdbc3fee18fda9de120da57e2148ceb8776701f2363a8159963531238d385f51a931ddbfab5ee944d243ee82ae6dd9ed196e480beff5b0512f85 + 0x41351f71f4a87d007d094dad95c2fa13de1663b995b1e4cfe5286698efc9dc846374593c37053c486a78aaaa95a6e69b79f773542222db20e7d1653ac4ade86855bc3e18b35e938764c9c7edf709f4ff59ce82206b6ec4ade4d889a4f42c8ecd417b501a579f4a62654f390d93b46edc9625065dbca02e0dba5d1586cd2b0dee69fd000b20a15f8e3faf94829b09bd505f39b5ed543259ac1e73ae029bf7b624f02b51f98fbb78dd794d15ff6ea7cf3ff77a89098befc712eaec74dd97737116112e88f2aca5a56804056cfd587e5a0f57c677a8899c48117261 := congrArg₂ (· + ·) block77 tail81
    _ = 0x68a013bedbfb108cfbefb162a6486cac40e779c593bceb2a1f0e4975bcf6a7dfd681f0c2f75536d8c8cf8a277168688d5501ac14262c872249751de99802264205db9e7c4fb863c67e625046810d088978d821f10d15eef86884d7c8f871bf3dd26cdd14526feeeacb89494bc982b30377cf5b0be7f0ec48f9acecfaf2c7a3ba02b8fd4a3e84d1e0ca03195a98df046dc23f051f5385abdd99e10552c6eda4099533eebde791e7a8b922bb8b5abb7d8ff09df86ee18afbc22a486c8121a60124abd067ba6066b258048eacd6495b8006ec33fc7134bfb47991f862a1e6 := by decide +kernel

private theorem tail73 : mchunk 73 407 = 0xcf55d6707b58b28c405185e5ae2dc350dbf3a5a9f916f8c4ad9406480d09ae85ab86b94053e66e292b32b91b9548c756df1d43bed9cfa1998623dc738fdf402efe12003e4521a6a2d5ec64b7eaa44e70aabe96e9241cbcfa05dfec99a5d23fbbabdd1b1a24b9ad02c9aa8cb9c03eb795386a708b7cdc7033bee1ebec9663bcec1a92bafa83fb942f70e058cf1a604d1bf6ff8f845ec2465d582d03e3f873f4e1e5d6b375ea11d26ba3ae8f45b3f7a26bab58712bb54ad9cb82b4cfc2bfccddc7dc02d3c2dda5f37a9347958a4aa7b3ce697b9c90025c57ea3ad6c4f11404b7b3 := by
  calc
    mchunk 73 407 = mchunk 73 4 + mchunk 77 403 :=
      PhaseTail.mchunk_add 73 4 403
    _ = 0xcf55d607db44f3b04540f8e9be7c60aa9386f969119d3330f0a8dc28fec038c8b4ded969d1f5ab31d5fbe052c5be9fe576b4b669d8238d73599cba2a1ac15696fbebbe3869832a531d889e39885407ef9db60d704bfacbeceff0f43120fa76c33a1ddd47b7dc98b059bba1ee36f56bcbb5b76d13ad81644bcdf5a2f2e976c1f952ef00f7cafe49f0ec0e78051746f28317fb21c21fbd2709d281264a176ea21af832a9e0b623148411c6e68c913c1710efdae13b17526ae9f7b90d9877605ca63601af170d3e391a2c953d85bbfadd850dfb95a3ce5fe6b57b224b5f1ba215cd + 0x68a013bedbfb108cfbefb162a6486cac40e779c593bceb2a1f0e4975bcf6a7dfd681f0c2f75536d8c8cf8a277168688d5501ac14262c872249751de99802264205db9e7c4fb863c67e625046810d088978d821f10d15eef86884d7c8f871bf3dd26cdd14526feeeacb89494bc982b30377cf5b0be7f0ec48f9acecfaf2c7a3ba02b8fd4a3e84d1e0ca03195a98df046dc23f051f5385abdd99e10552c6eda4099533eebde791e7a8b922bb8b5abb7d8ff09df86ee18afbc22a486c8121a60124abd067ba6066b258048eacd6495b8006ec33fc7134bfb47991f862a1e6 := congrArg₂ (· + ·) block73 tail77
    _ = 0xcf55d6707b58b28c405185e5ae2dc350dbf3a5a9f916f8c4ad9406480d09ae85ab86b94053e66e292b32b91b9548c756df1d43bed9cfa1998623dc738fdf402efe12003e4521a6a2d5ec64b7eaa44e70aabe96e9241cbcfa05dfec99a5d23fbbabdd1b1a24b9ad02c9aa8cb9c03eb795386a708b7cdc7033bee1ebec9663bcec1a92bafa83fb942f70e058cf1a604d1bf6ff8f845ec2465d582d03e3f873f4e1e5d6b375ea11d26ba3ae8f45b3f7a26bab58712bb54ad9cb82b4cfc2bfccddc7dc02d3c2dda5f37a9347958a4aa7b3ce697b9c90025c57ea3ad6c4f11404b7b3 := by decide +kernel

private theorem tail69 : mchunk 69 411 = 0x201a3b182950169f05d3b572fd8668262ad268cccdf112d1190bb972356170b9f261ce1668d85b38ebe15d0ff0b4550dedd9c429ed9c2e6c8f17f7e117dd8d869ec5d04e2baa38c3884e5a1ea565a26a7bbb5421853b22cc8e3561d00c2bc506532a7fbc72af42933d235d05491db8a278211554ad6f8eaaea5bae42c6f81bdfa0019742c37ca461bb455e5ff14a20e1b093637d5d4acf4190083fcb8087a4d8879640d2a1fb966d1394d23aa426434171c20b4381bfbdc4123d4c65d38cb364090fb6c356f1775149f4a27e1a386bdc37d7d3d941786c60b55f7476fd54663c3edd1ed := by
  calc
    mchunk 69 411 = mchunk 69 4 + mchunk 73 407 :=
      PhaseTail.mchunk_add 69 4 407
    _ = 0x201a3b0b33f2af9750488caef86e09cb47f633bf0eb6b831879c2d275c210c3921c6e5bbb06cc733ad7a7a7d3d88c354994d4ebbfbc7f27ef21dde48b59fc64da0d1cd5e4a8a34df3633eff1469f56ebd1766d16d951b43a4c69922fae2cfb6bf6068401b4dd90f0f1888cd8ae74ed0674359c0126c885f31c94ab06d8d95d1639c5c8811a50f4b97b8c1b68e34493f00a8e91bded51d6fba3e3d9f5fdb766990056f2b444905f0e7277ab80693d4ee63247e488cc38ab08bd8fafada83fb7380c41da4596c43b236f956ad4e5bf13378d5c96f2a9bea3608f99f5d34fe8172afe91a3a + 0xcf55d6707b58b28c405185e5ae2dc350dbf3a5a9f916f8c4ad9406480d09ae85ab86b94053e66e292b32b91b9548c756df1d43bed9cfa1998623dc738fdf402efe12003e4521a6a2d5ec64b7eaa44e70aabe96e9241cbcfa05dfec99a5d23fbbabdd1b1a24b9ad02c9aa8cb9c03eb795386a708b7cdc7033bee1ebec9663bcec1a92bafa83fb942f70e058cf1a604d1bf6ff8f845ec2465d582d03e3f873f4e1e5d6b375ea11d26ba3ae8f45b3f7a26bab58712bb54ad9cb82b4cfc2bfccddc7dc02d3c2dda5f37a9347958a4aa7b3ce697b9c90025c57ea3ad6c4f11404b7b3 := congrArg₂ (· + ·) block69 tail73
    _ = 0x201a3b182950169f05d3b572fd8668262ad268cccdf112d1190bb972356170b9f261ce1668d85b38ebe15d0ff0b4550dedd9c429ed9c2e6c8f17f7e117dd8d869ec5d04e2baa38c3884e5a1ea565a26a7bbb5421853b22cc8e3561d00c2bc506532a7fbc72af42933d235d05491db8a278211554ad6f8eaaea5bae42c6f81bdfa0019742c37ca461bb455e5ff14a20e1b093637d5d4acf4190083fcb8087a4d8879640d2a1fb966d1394d23aa426434171c20b4381bfbdc4123d4c65d38cb364090fb6c356f1775149f4a27e1a386bdc37d7d3d941786c60b55f7476fd54663c3edd1ed := by decide +kernel

private theorem tail65 : mchunk 65 415 = 0x64c5ca1317f0f23d2de5a5c60d0e1a4686000708f099ac03898eaa509db637cdd05a5e2b6531cb5437c8637f739a9465d8f48abb2726d4eba008ca446cc80d55e99f5228631cc066c0d3db382365f8f3128ed3470da40d119162b93778e6d4e77508053f541829962c6d1a5184fdbb2b7063f66bc64af785c974831e550e3a1e10fc5bf67a5d91fa18e44c4b20f5e3a73ab99e435b0a501730fe1706499cb06f47a6a7e7715ab687293859905e870bdc09468dae6da9611f46e747560d973b078b695065c840a2224e93038e25887347659636d53e4d94a4cd3a3d548d83290b87a6abbefb95b := by
  calc
    mchunk 65 415 = mchunk 65 4 + mchunk 69 411 :=
      PhaseTail.mchunk_add 65 4 411
    _ = 0x64c5c9f2fdb5da13ddcf06c03958a748ff97e0de1e30df35987bd93791fcc5986ee9a4390363b4eb5f6d2a93923d8475249f7ccd4d62aafe03da5db554d02c3e0c11cb899d4c723b169b17afd50bda4dacec68cb524feb8c563feca9438504db4942feec29986d237d2a871461a0b5e252ab53f3a535a2d859e5d833f95ff75718e07c5678c64f369c3fea8fdb9783b5f098bc92c7a6d2b9e62ed576415ce4eec001cf5fdb19e3e52da1ec7cc9b4d137e3034c3cab9e1d9d87298343d04ad533feb5ec5cb889decb5d1bb24430e5f52d2d2a5a9d6679bb6354cddc9f2e0eb20e33406f801e76e + 0x201a3b182950169f05d3b572fd8668262ad268cccdf112d1190bb972356170b9f261ce1668d85b38ebe15d0ff0b4550dedd9c429ed9c2e6c8f17f7e117dd8d869ec5d04e2baa38c3884e5a1ea565a26a7bbb5421853b22cc8e3561d00c2bc506532a7fbc72af42933d235d05491db8a278211554ad6f8eaaea5bae42c6f81bdfa0019742c37ca461bb455e5ff14a20e1b093637d5d4acf4190083fcb8087a4d8879640d2a1fb966d1394d23aa426434171c20b4381bfbdc4123d4c65d38cb364090fb6c356f1775149f4a27e1a386bdc37d7d3d941786c60b55f7476fd54663c3edd1ed := congrArg₂ (· + ·) block65 tail69
    _ = 0x64c5ca1317f0f23d2de5a5c60d0e1a4686000708f099ac03898eaa509db637cdd05a5e2b6531cb5437c8637f739a9465d8f48abb2726d4eba008ca446cc80d55e99f5228631cc066c0d3db382365f8f3128ed3470da40d119162b93778e6d4e77508053f541829962c6d1a5184fdbb2b7063f66bc64af785c974831e550e3a1e10fc5bf67a5d91fa18e44c4b20f5e3a73ab99e435b0a501730fe1706499cb06f47a6a7e7715ab687293859905e870bdc09468dae6da9611f46e747560d973b078b695065c840a2224e93038e25887347659636d53e4d94a4cd3a3d548d83290b87a6abbefb95b := by decide +kernel

private theorem tail61 : mchunk 61 419 = 0x196fa79b0eded4344aaf778f3ef081446f992345e8f4043543eb9b75d4ca48f55629cf85aa9e3c7384f0759fce98e23da7be77bd5e0d41b4bb694a0e8f0c21a19efb5ab5fabf89e008223a733ecfdd685ee35e92933d18e7b89f452ff1e90c85a45fadc31b5302c64d94373e8e63bce2227f1b45fc8bac17e121c09741fe2b81e4446b1032e268c4294bfa26417be33a64b030496acf7e8c82ddf4a328db05d06418e55c11ff02916b13fdc494b2169b9dc32ff4f77be336a383610f2a2a963fc43cebc8d301263c95432ccdd2538dcf2c38bdebc1991b9c05aa07be0bcd8707082b3b8b4423bb8a41bc := by
  calc
    mchunk 61 419 = mchunk 61 4 + mchunk 65 415 :=
      PhaseTail.mchunk_add 61 4 415
    _ = 0x196fa794c2823302cba053bc609624e39eb77edd88f393a63a50db3d3bdfa3eb7ac652a8a4f859bd31d3c05c5212aa466e15315fcec4960248fbfb548e7f7d5ad27a855760ca6759d6563407319229e62883cf616a4fe476de5e7416dbbd790e15f25f4bcad2aed10c119ddbc79217c9d2a3688ef64c455b7c72483aaab5f99c9360c92f231ca95c8372da84b3371e885551f5d5bf359a56d238f33018f9956bca4dde679794841a55689552012c7d95b55272346313084fc8ed4f1abbb620deeac93b501c6c1fe011390aa8e92354ecd3b189756835ae4820d0bd713829b1be2ff8aad2c9b8ff9a8861 + 0x64c5ca1317f0f23d2de5a5c60d0e1a4686000708f099ac03898eaa509db637cdd05a5e2b6531cb5437c8637f739a9465d8f48abb2726d4eba008ca446cc80d55e99f5228631cc066c0d3db382365f8f3128ed3470da40d119162b93778e6d4e77508053f541829962c6d1a5184fdbb2b7063f66bc64af785c974831e550e3a1e10fc5bf67a5d91fa18e44c4b20f5e3a73ab99e435b0a501730fe1706499cb06f47a6a7e7715ab687293859905e870bdc09468dae6da9611f46e747560d973b078b695065c840a2224e93038e25887347659636d53e4d94a4cd3a3d548d83290b87a6abbefb95b := congrArg₂ (· + ·) block61 tail65
    _ = 0x196fa79b0eded4344aaf778f3ef081446f992345e8f4043543eb9b75d4ca48f55629cf85aa9e3c7384f0759fce98e23da7be77bd5e0d41b4bb694a0e8f0c21a19efb5ab5fabf89e008223a733ecfdd685ee35e92933d18e7b89f452ff1e90c85a45fadc31b5302c64d94373e8e63bce2227f1b45fc8bac17e121c09741fe2b81e4446b1032e268c4294bfa26417be33a64b030496acf7e8c82ddf4a328db05d06418e55c11ff02916b13fdc494b2169b9dc32ff4f77be336a383610f2a2a963fc43cebc8d301263c95432ccdd2538dcf2c38bdebc1991b9c05aa07be0bcd8707082b3b8b4423bb8a41bc := by decide +kernel

private theorem tail57 : mchunk 57 423 = 0x8675b53bd4a5a299e26cfd9b017716023204f00e5de1a2025b5a510dccca94ad29ef607b510e571986caf88f4c7e081164ca22faeaa529d3c6bd41663a82456862bc81c80474362ce7d0a5c3247144273fe936213149fc6ad02e1ffe0c44c1c8d8a874fa1108704f1c908608f3c84ef5ed37c2f7d66a96cacc9661dad9080501e4cf68c85ab578674b670c933c4b14d3a653190814ec1d7e3d00a41beae7749e09eb0315d4b1d52945635bdb9335367bff466d5cd3db75f3d507e87999aa89ef53d1656d0ecde039bb15b3e60cd6c12ac5038be977cf56f33ea577559db668bb30bf8495ace25bab1d33922688 := by
  calc
    mchunk 57 423 = mchunk 57 4 + mchunk 61 419 :=
      PhaseTail.mchunk_add 57 4 419
    _ = 0x8675b52264fe078b0398c95051ff86c34183ab9ec4be5c1967561bc9e12f1ed85fa66b25273ed16ee88e850a5c086842cbe7e5532c2d6c75b97b8caad13836d9569ae029091980322846c5bb0236d0e8700bcdc24deb69d7931538456cff91d6ef9bef55b15aad33c98dbfbb5f911067897ae0d5574f50ce40ea49f9b7476dbfe6a3e6e4164a683468fe4869f050ee922a6fdea364bbd4136d8217990cf2d1752ee532b1bbcc79174660ca707f3771e74d2fd1bf10ab80fc5924b1d616497ac5293b25a8d1e21766b9ef7750c9a9f3587175bcbd3f116b31a589db4ff3aeaaaf63387d8d81a6d066f97807e4cc + 0x196fa79b0eded4344aaf778f3ef081446f992345e8f4043543eb9b75d4ca48f55629cf85aa9e3c7384f0759fce98e23da7be77bd5e0d41b4bb694a0e8f0c21a19efb5ab5fabf89e008223a733ecfdd685ee35e92933d18e7b89f452ff1e90c85a45fadc31b5302c64d94373e8e63bce2227f1b45fc8bac17e121c09741fe2b81e4446b1032e268c4294bfa26417be33a64b030496acf7e8c82ddf4a328db05d06418e55c11ff02916b13fdc494b2169b9dc32ff4f77be336a383610f2a2a963fc43cebc8d301263c95432ccdd2538dcf2c38bdebc1991b9c05aa07be0bcd8707082b3b8b4423bb8a41bc := congrArg₂ (· + ·) block57 tail61
    _ = 0x8675b53bd4a5a299e26cfd9b017716023204f00e5de1a2025b5a510dccca94ad29ef607b510e571986caf88f4c7e081164ca22faeaa529d3c6bd41663a82456862bc81c80474362ce7d0a5c3247144273fe936213149fc6ad02e1ffe0c44c1c8d8a874fa1108704f1c908608f3c84ef5ed37c2f7d66a96cacc9661dad9080501e4cf68c85ab578674b670c933c4b14d3a653190814ec1d7e3d00a41beae7749e09eb0315d4b1d52945635bdb9335367bff466d5cd3db75f3d507e87999aa89ef53d1656d0ecde039bb15b3e60cd6c12ac5038be977cf56f33ea577559db668bb30bf8495ace25bab1d33922688 := by decide +kernel

private theorem tail53 : mchunk 53 427 = 0x3b4dd23b14f7c955a9bb53c0600f0bf6c6b3e87bb55eddce8c2234ce48e49a99412eff3661d7d170ef44c5cb2ddef8b484acfad4347b116b56223a626a36db0ab59215306aa6f2f1e2655d201a355c489a6ebcf6dc8afa82b837d4e0bafef5e822b6bb953350e331c1d5da98d293a1284bee74c0dc99087d77374343c8264c3f73ee9570d4b5d86b8b152cfa73355066e977570f9eed3a23763cb4bebbe610ac93ddded37bc272616b82f32564bae9d3c1841dd9236532cfc051eda6c45c58346b357888ab4bbf1c50fd8aa878de66315100c55eed27e42dc736fa3981e21797d18b3942f396a8b6cec37be8ce6415412 := by
  calc
    mchunk 53 427 = mchunk 53 4 + mchunk 57 423 :=
      PhaseTail.mchunk_add 53 4 423
    _ = 0x3b4dd232ad9c75985f612a22393f3246af428858950fdce8ae0814a8933f89bc7485b463c2e1c9bbde5f5432c12f6fbfbccc79bde7d8e1bcabcf9d25fe62c4a70d6dbeaa3eded6719b21fa519d2b0016535a7a82ddf7986fa3980e33b81cf6075e6a9f07a8c99390b14ed5a7098b40990f698562091cd900108dd696fec02e91e36e455287bf4be5dfbda685bcc4873324c609d539bba9a2277adcdaebdbceede56694f2dd1241042065a0910e852c1a8e30b6192efe5d02829a8e6973ddd09ad08cd9936e35684b641f870cc78327d08394b2b29cef25964a418b05978aa23df624ad8fe79e5f5c009dc136fb2af2d8a + 0x8675b53bd4a5a299e26cfd9b017716023204f00e5de1a2025b5a510dccca94ad29ef607b510e571986caf88f4c7e081164ca22faeaa529d3c6bd41663a82456862bc81c80474362ce7d0a5c3247144273fe936213149fc6ad02e1ffe0c44c1c8d8a874fa1108704f1c908608f3c84ef5ed37c2f7d66a96cacc9661dad9080501e4cf68c85ab578674b670c933c4b14d3a653190814ec1d7e3d00a41beae7749e09eb0315d4b1d52945635bdb9335367bff466d5cd3db75f3d507e87999aa89ef53d1656d0ecde039bb15b3e60cd6c12ac5038be977cf56f33ea577559db668bb30bf8495ace25bab1d33922688 := congrArg₂ (· + ·) block53 tail57
    _ = 0x3b4dd23b14f7c955a9bb53c0600f0bf6c6b3e87bb55eddce8c2234ce48e49a99412eff3661d7d170ef44c5cb2ddef8b484acfad4347b116b56223a626a36db0ab59215306aa6f2f1e2655d201a355c489a6ebcf6dc8afa82b837d4e0bafef5e822b6bb953350e331c1d5da98d293a1284bee74c0dc99087d77374343c8264c3f73ee9570d4b5d86b8b152cfa73355066e977570f9eed3a23763cb4bebbe610ac93ddded37bc272616b82f32564bae9d3c1841dd9236532cfc051eda6c45c58346b357888ab4bbf1c50fd8aa878de66315100c55eed27e42dc736fa3981e21797d18b3942f396a8b6cec37be8ce6415412 := by decide +kernel

private theorem tail49 : mchunk 49 431 = 0x23b88a16be7492844cbd8742981c0fc129694eace93f76ccbfb612e5b6de8974522f6a678443036115fefa1acd7cd0594cceac393fb1f5817e99f740460ddf44f1599d4e5759a86ddb74f480161f9efeebada82003b1b386fd1285b96af70213b98793fbc5441b6ae4baea373427679483028461fd9a852bb96bfb3f82e63c768acca1f15ca0fbe313a8eea2cb3500339e6431fe0c556a92e9264eb94765d944ec4e9e8145a0050c34c012ffaed604983f374be4b4556fef09a9c0f1be83551c87e2a99d8714e2466cfb1b2de0682bd4eec07052bd08d82af8b15980760508f3ba616fe179dbc1cecfe8ddf082f4daafe2d17e81 := by
  calc
    mchunk 49 431 = mchunk 49 4 + mchunk 53 427 :=
      PhaseTail.mchunk_add 49 4 427
    _ = 0x23b88a1309976ed2fd40f1e7fc66d3bb28788f407e00ef1169c835fcf4bb3c8fc3e5c0d371530ffaf881e30bd93073a66edf20f0f4e2483e36e8e08ae3ea391e4debeca2fe3855673105c561efc9ccfd4857e3965cc5e4193462dd8de779b4080998357999d86217afacb71b16c9be0759c871dd3eb3391defdb73680f72083a0867ddfa1db7a4d5c84b67ea19e2308c6b0f2b8f74dff998fa52ac81e39a8d592ded93b807c217d47898ece8f6a6d241f388aea89c13925cd35693f5b9647ab0421d2656d3bd59bbb83f2968d08f814d60da0d3dacfc823c263316a40295655b9c3ff66461282d9f967e528396bd1c22fc902a6f + 0x3b4dd23b14f7c955a9bb53c0600f0bf6c6b3e87bb55eddce8c2234ce48e49a99412eff3661d7d170ef44c5cb2ddef8b484acfad4347b116b56223a626a36db0ab59215306aa6f2f1e2655d201a355c489a6ebcf6dc8afa82b837d4e0bafef5e822b6bb953350e331c1d5da98d293a1284bee74c0dc99087d77374343c8264c3f73ee9570d4b5d86b8b152cfa73355066e977570f9eed3a23763cb4bebbe610ac93ddded37bc272616b82f32564bae9d3c1841dd9236532cfc051eda6c45c58346b357888ab4bbf1c50fd8aa878de66315100c55eed27e42dc736fa3981e21797d18b3942f396a8b6cec37be8ce6415412 := congrArg₂ (· + ·) block49 tail53
    _ = 0x23b88a16be7492844cbd8742981c0fc129694eace93f76ccbfb612e5b6de8974522f6a678443036115fefa1acd7cd0594cceac393fb1f5817e99f740460ddf44f1599d4e5759a86ddb74f480161f9efeebada82003b1b386fd1285b96af70213b98793fbc5441b6ae4baea373427679483028461fd9a852bb96bfb3f82e63c768acca1f15ca0fbe313a8eea2cb3500339e6431fe0c556a92e9264eb94765d944ec4e9e8145a0050c34c012ffaed604983f374be4b4556fef09a9c0f1be83551c87e2a99d8714e2466cfb1b2de0682bd4eec07052bd08d82af8b15980760508f3ba616fe179dbc1cecfe8ddf082f4daafe2d17e81 := by decide +kernel

private theorem tail45 : mchunk 45 435 = 0x1e2c80aa70d75772f1390c9484cfc776e9aea54eb28e6a4f92e66d14f8d1baee6919b9f6026ccdbc6d4e883d7e42921474f63948bf3ea7d4a5a978a0d3ccd7bbd03a833b617a7d7082d8db692f540f8f96f08f8ed95a7510bd7a754df71342bd9a51d2b17b9a4b4e47928b60842b801a96b25bf8e62035aafa657fba3024dd5661969f9f4d642928cd36f9814acfad2d5126719891354a5c5d7b141d5a7a16e988f4a5d83e19cb81902313a3992c873d33978ecc09467ca6bf75657f3997d0cbc390c98a069d0eee1bddd3c55918801f3082a3e8834f0025dd609f5610da063d5e6ba6c91b8ab72adeb73a376f29e86c87e052feebcbd4f := by
  calc
    mchunk 45 435 = mchunk 45 4 + mchunk 49 431 :=
      PhaseTail.mchunk_add 45 4 431
    _ = 0x1e2c80a8354eb60709efe44fb8f7534d67eda93c1bf97f80feef0048fd708c92fb3122b0df762744291e522c1e52f0679d2933b3f253e440aa8a2088ea2d63b76f5c8eec4be0a88b0d3e548b7804c78e34f69fa01e7ff310825f3cde25eae726eae1b175e3210b91f350d4b2387cdca7543be2b0b5f7ef8b20bd2cfe9965295e3332d836a09a0a1303273b501040c3009dd66e5eaaf22a7b98246aeec8152b5512971189792fe36d3622c2e04d2b57424637454815d1be5b7a1e668e9efbc1afdb5b77c188727515aa8faf5e8966cd4129ffe6999747fafa0cd31ca685c46e35fe1b178d7573b91340fb1d4a709c09645892a800beb3ece + 0x23b88a16be7492844cbd8742981c0fc129694eace93f76ccbfb612e5b6de8974522f6a678443036115fefa1acd7cd0594cceac393fb1f5817e99f740460ddf44f1599d4e5759a86ddb74f480161f9efeebada82003b1b386fd1285b96af70213b98793fbc5441b6ae4baea373427679483028461fd9a852bb96bfb3f82e63c768acca1f15ca0fbe313a8eea2cb3500339e6431fe0c556a92e9264eb94765d944ec4e9e8145a0050c34c012ffaed604983f374be4b4556fef09a9c0f1be83551c87e2a99d8714e2466cfb1b2de0682bd4eec07052bd08d82af8b15980760508f3ba616fe179dbc1cecfe8ddf082f4daafe2d17e81 := congrArg₂ (· + ·) block45 tail49
    _ = 0x1e2c80aa70d75772f1390c9484cfc776e9aea54eb28e6a4f92e66d14f8d1baee6919b9f6026ccdbc6d4e883d7e42921474f63948bf3ea7d4a5a978a0d3ccd7bbd03a833b617a7d7082d8db692f540f8f96f08f8ed95a7510bd7a754df71342bd9a51d2b17b9a4b4e47928b60842b801a96b25bf8e62035aafa657fba3024dd5661969f9f4d642928cd36f9814acfad2d5126719891354a5c5d7b141d5a7a16e988f4a5d83e19cb81902313a3992c873d33978ecc09467ca6bf75657f3997d0cbc390c98a069d0eee1bddd3c55918801f3082a3e8834f0025dd609f5610da063d5e6ba6c91b8ab72adeb73a376f29e86c87e052feebcbd4f := by decide +kernel

private theorem tail41 : mchunk 41 439 = 0x24e233d5d568c7f712a35002ac10f83f1a4cb81e938f30ea6a23a32dfe96302b38e2759289c71d4a0836c9f49114784052e712a23af8fb22754a16ff50903b7afb8f5a7bf8c216e3e6e986bcf85dd3db6f87ab7ca78f3a44810fd3633da80e5ae8e6ac44bfc55c2e1903290fd42db5b2482349d7804771b42dd43a1ecf0e0cb07817c817c391404e9377c281bc9d8283b83842f8cd62e60ff7aeaed362715ccfbde3c13d368e94aff35158263d47a0c568d5be7350106cda183f90848f8ec0b1866f1dbf4e5f4057d8c52e822a56512a19b8386f2712a2f82dd45e29c67179a6664d5e928629745f07dda1f6d70bef391e2f726ab1ce693031e1e4 := by
  calc
    mchunk 41 439 = mchunk 41 4 + mchunk 45 435 :=
      PhaseTail.mchunk_add 41 4 435
    _ = 0x24e233d3f2a0bd50052dd8d398802ef6cd5040aff8a4dbff413cfe34d02f5edbabc6c6abf82b7de9e169ee2dbc2bf4686ebdf15aeb956696815f99b4f5f8b16dbec1debef519e32dcf41afb4cad01d487a46b28338864156eb6882576600b97b77b2806b1aa831165f5e742b5b04ffaa056b482e1521b225cbd0df6f28b6110d75c9f2b1aa274659bd352ff4e92dea6f0b3d7023bafbcc86e45a090d8ac01afa164252a4a744372c11b4a00d3b16668bd60d4aa01697801983d7c618983868bdecf211031552a7b76ef43fa06c7914d48830367c1ee8646ff8e45bcbf067844558acfabc9f6f07cd4f322f48eb984bc22b90eba233c93941752495 + 0x1e2c80aa70d75772f1390c9484cfc776e9aea54eb28e6a4f92e66d14f8d1baee6919b9f6026ccdbc6d4e883d7e42921474f63948bf3ea7d4a5a978a0d3ccd7bbd03a833b617a7d7082d8db692f540f8f96f08f8ed95a7510bd7a754df71342bd9a51d2b17b9a4b4e47928b60842b801a96b25bf8e62035aafa657fba3024dd5661969f9f4d642928cd36f9814acfad2d5126719891354a5c5d7b141d5a7a16e988f4a5d83e19cb81902313a3992c873d33978ecc09467ca6bf75657f3997d0cbc390c98a069d0eee1bddd3c55918801f3082a3e8834f0025dd609f5610da063d5e6ba6c91b8ab72adeb73a376f29e86c87e052feebcbd4f := congrArg₂ (· + ·) block41 tail45
    _ = 0x24e233d5d568c7f712a35002ac10f83f1a4cb81e938f30ea6a23a32dfe96302b38e2759289c71d4a0836c9f49114784052e712a23af8fb22754a16ff50903b7afb8f5a7bf8c216e3e6e986bcf85dd3db6f87ab7ca78f3a44810fd3633da80e5ae8e6ac44bfc55c2e1903290fd42db5b2482349d7804771b42dd43a1ecf0e0cb07817c817c391404e9377c281bc9d8283b83842f8cd62e60ff7aeaed362715ccfbde3c13d368e94aff35158263d47a0c568d5be7350106cda183f90848f8ec0b1866f1dbf4e5f4057d8c52e822a56512a19b8386f2712a2f82dd45e29c67179a6664d5e928629745f07dda1f6d70bef391e2f726ab1ce693031e1e4 := by decide +kernel

private theorem tail37 : mchunk 37 443 = 0x43bf0ca5319e4e3542721992bea838b86ad79061ffd62085acbbdc20cff8a60a028289f3d97e9c6e615e08fd55bc7513b7d55a62c8624cd6d0641a4e5a43407ae3ea001d2e876044353df275b714884f19a6da8260f90c59ff48255158c422a6598c724a0997d26e032219550ad864d6e01e678b7e41cbbe078685435c1b48b2e06752c7ec6afb52f6334eca019762f746c5ccd60c25a2bc9f38d51ba256365b5d7adb55322bfc814395ce0f107fb5a0319beb8350df13baa9f97ddbc41bb48d05bd13eb16d8c0505858436756869d0d6206873901845c05fc67c42135ac18269f1faf0db6a2b41864d2a0db76c6590036bfcc932837924da780824006090 := by
  calc
    mchunk 37 443 = mchunk 37 4 + mchunk 41 439 :=
      PhaseTail.mchunk_add 37 4 439
    _ = 0x43bf0ca2e37b10d7ebe59a219473388da9c80c705b0a9e9c73c8cd7a2dbe732a191f87404b574345c4ec345cd24fd5caa68dd65d99f122b320d4682705a1d085dae6486d7591b884a91c8437487c1c7f93c99ccb687e548f8654810947c6ec727f0b8c9b7b2d0e2206cc56737aa5d3d99d430c66fc0d2e46030f6a007ed7a6c5ef8687c06aee79d6bd1f49e0ca1b3adb7ceda49a88a1732fc90a741c276b492536650e5953efe8addaac830fdb6a333c5d21df2cc3832c85a8f2b03a4022ac440cd108d2afe6e45b72643de9ca33b4eabca174976600d5138b3d949e5866358a380814a751cccaf0023b5aeaf8ec3992c600d90145406ba28a99ef3ce7eac + 0x24e233d5d568c7f712a35002ac10f83f1a4cb81e938f30ea6a23a32dfe96302b38e2759289c71d4a0836c9f49114784052e712a23af8fb22754a16ff50903b7afb8f5a7bf8c216e3e6e986bcf85dd3db6f87ab7ca78f3a44810fd3633da80e5ae8e6ac44bfc55c2e1903290fd42db5b2482349d7804771b42dd43a1ecf0e0cb07817c817c391404e9377c281bc9d8283b83842f8cd62e60ff7aeaed362715ccfbde3c13d368e94aff35158263d47a0c568d5be7350106cda183f90848f8ec0b1866f1dbf4e5f4057d8c52e822a56512a19b8386f2712a2f82dd45e29c67179a6664d5e928629745f07dda1f6d70bef391e2f726ab1ce693031e1e4 := congrArg₂ (· + ·) block37 tail41
    _ = 0x43bf0ca5319e4e3542721992bea838b86ad79061ffd62085acbbdc20cff8a60a028289f3d97e9c6e615e08fd55bc7513b7d55a62c8624cd6d0641a4e5a43407ae3ea001d2e876044353df275b714884f19a6da8260f90c59ff48255158c422a6598c724a0997d26e032219550ad864d6e01e678b7e41cbbe078685435c1b48b2e06752c7ec6afb52f6334eca019762f746c5ccd60c25a2bc9f38d51ba256365b5d7adb55322bfc814395ce0f107fb5a0319beb8350df13baa9f97ddbc41bb48d05bd13eb16d8c0505858436756869d0d6206873901845c05fc67c42135ac18269f1faf0db6a2b41864d2a0db76c6590036bfcc932837924da780824006090 := by decide +kernel

private theorem tail33 : mchunk 33 447 = 0xc3ca30d68048ecc497c60aadc6b90d17c9ce9e5651b0c52b11b0ab9cae95cd06619f88f4ac6d291afcc416fe39aa1832667bdefb2749e95f74f8e41ff76a2fd70d09b946c136a516a2cd4e8dcc45c7dfc928f750cd6224e0a99bd7ecf35131d22966ff65e895311ccf775f0bc02c04700c4b635aa1ff358816ec389e7a09fdb1c863123f6b6e60c12f610eb41be2553261ba8757fa9ec77f62ec372c2b4eef568fcd011a64663f409eaf42a32559541dac00d93e8770dc72107f8df400b6efd3566f885dda5d3b0f61f5bd3cce3814a518a687d16adb2ea03d62bd476ddce0223c59b6b1fadf3eb387f848ba1a1afef7d313003ee81ca3cde04511c64ca59f48b1d1 := by
  calc
    mchunk 33 447 = mchunk 33 4 + mchunk 37 443 :=
      PhaseTail.mchunk_add 33 4 443
    _ = 0xc3ca30d2445822717de127599f9773ebdf4b12cfa437bf0b144ea341e2d80af962152854844489dd64da501823c9885d0ab48dbfa9f44332eed416b2f1288af168d5b1988296a343ba574a4a7866a08457e0725f32f47cba9a0b124cfecedcbc9d24d5004fce0c7c35fa382b8e0a6f1f5ec515eca018bcd032cf7cbe01a1a97c06ae871164f9344268b15984b8ad6892484457e38e41fa1ea0920b6237c19d9c6a699b648cb889ed7bef7a8eebfc732ca4057f3b6db2243d028e5249611f121714b43f8d7e8bfc5df469b83748b3de2fb03cb6fb4a72bb10251cfce7a7609e0ee198344808e44dd81dcd0733ccf0f14066ad703b7c1fda9b5ccbecebd49d7b485141 + 0x43bf0ca5319e4e3542721992bea838b86ad79061ffd62085acbbdc20cff8a60a028289f3d97e9c6e615e08fd55bc7513b7d55a62c8624cd6d0641a4e5a43407ae3ea001d2e876044353df275b714884f19a6da8260f90c59ff48255158c422a6598c724a0997d26e032219550ad864d6e01e678b7e41cbbe078685435c1b48b2e06752c7ec6afb52f6334eca019762f746c5ccd60c25a2bc9f38d51ba256365b5d7adb55322bfc814395ce0f107fb5a0319beb8350df13baa9f97ddbc41bb48d05bd13eb16d8c0505858436756869d0d6206873901845c05fc67c42135ac18269f1faf0db6a2b41864d2a0db76c6590036bfcc932837924da780824006090 := congrArg₂ (· + ·) block33 tail37
    _ = 0xc3ca30d68048ecc497c60aadc6b90d17c9ce9e5651b0c52b11b0ab9cae95cd06619f88f4ac6d291afcc416fe39aa1832667bdefb2749e95f74f8e41ff76a2fd70d09b946c136a516a2cd4e8dcc45c7dfc928f750cd6224e0a99bd7ecf35131d22966ff65e895311ccf775f0bc02c04700c4b635aa1ff358816ec389e7a09fdb1c863123f6b6e60c12f610eb41be2553261ba8757fa9ec77f62ec372c2b4eef568fcd011a64663f409eaf42a32559541dac00d93e8770dc72107f8df400b6efd3566f885dda5d3b0f61f5bd3cce3814a518a687d16adb2ea03d62bd476ddce0223c59b6b1fadf3eb387f848ba1a1afef7d313003ee81ca3cde04511c64ca59f48b1d1 := by decide +kernel

private theorem tail29 : mchunk 29 451 = 0x3af23169d3d2c0c006a5cbc9b6d5e1247692842b8a27b72fcc29f45b7c26210eab7ae7ece585e033bb755ac3559e7ffb93f359810eb33fda6d82e2d4a8f8d7170ab52c25d7e337bdd145ff65b1253998e3a9135e2c0c25f4ba554cf53e47c9e022094aae1e4d29dec4c4a20cb080e57223c35b9c2fa6f532741c110acc2928cdaa52784e3e2ecf659bb31caf13b4ecf69e885fd514fd9d4bbfec206fb658bcf143ffc17fd4dee8441757dd5d4b41584ac4b006fffc8cf45f17d2944c2cd9e06c29c59879b5b753aea1a2c4585f2cd7123471ad4573b9545f005bf7b1650557ee4cb33b26ef4524e18f9e45d939fcfd76daaa232667104f00aea7b122fbc3e1c335c201670e36 := by
  calc
    mchunk 29 451 = mchunk 29 4 + mchunk 33 447 :=
      PhaseTail.mchunk_add 29 4 447
    _ = 0x3af2316910088fe9865cdf051f0fd676afd97713c05918d97a792f306a757571fce51ae683e6573f0f0831a858da68fd5a49414ea83760df4638f97533fff2f7134afc4ecad97e77100f5a4f0e57eb0b17634b7e62e32ea3ecf3281494abf1f32eb818dbf4e62a78dc2f70efe10986666397572c235b91d7d21cdb82b53cf02f30487a9c75cbbd263044bbede453de4282a60aa2b34315f3c54d58f0536c85c518b0d2294511e729b2f19e1cac9215a79f56b2e2508c1b209061b7da1c5a5278290ea8a65f47cb50c7458948fd3719d5663998a05b12cc8d9580c91127a29aa6ded65b04b2eb6e2f94bf0725b204b4bcc08f242e93fd4ec1c68b0d551b7ecffce91c621e5c65 + 0xc3ca30d68048ecc497c60aadc6b90d17c9ce9e5651b0c52b11b0ab9cae95cd06619f88f4ac6d291afcc416fe39aa1832667bdefb2749e95f74f8e41ff76a2fd70d09b946c136a516a2cd4e8dcc45c7dfc928f750cd6224e0a99bd7ecf35131d22966ff65e895311ccf775f0bc02c04700c4b635aa1ff358816ec389e7a09fdb1c863123f6b6e60c12f610eb41be2553261ba8757fa9ec77f62ec372c2b4eef568fcd011a64663f409eaf42a32559541dac00d93e8770dc72107f8df400b6efd3566f885dda5d3b0f61f5bd3cce3814a518a687d16adb2ea03d62bd476ddce0223c59b6b1fadf3eb387f848ba1a1afef7d313003ee81ca3cde04511c64ca59f48b1d1 := congrArg₂ (· + ·) block29 tail33
    _ = 0x3af23169d3d2c0c006a5cbc9b6d5e1247692842b8a27b72fcc29f45b7c26210eab7ae7ece585e033bb755ac3559e7ffb93f359810eb33fda6d82e2d4a8f8d7170ab52c25d7e337bdd145ff65b1253998e3a9135e2c0c25f4ba554cf53e47c9e022094aae1e4d29dec4c4a20cb080e57223c35b9c2fa6f532741c110acc2928cdaa52784e3e2ecf659bb31caf13b4ecf69e885fd514fd9d4bbfec206fb658bcf143ffc17fd4dee8441757dd5d4b41584ac4b006fffc8cf45f17d2944c2cd9e06c29c59879b5b753aea1a2c4585f2cd7123471ad4573b9545f005bf7b1650557ee4cb33b26ef4524e18f9e45d939fcfd76daaa232667104f00aea7b122fbc3e1c335c201670e36 := by decide +kernel

private theorem tail25 : mchunk 25 455 = 0x1fdbaee1e170cfcfce96078a1c22c7af8faecec5eb850f1df4ae6fad4f3e85c9912189ef0facc8acb570860b6d071f03a3864aec2b7b607b31d685ff8717e31fd0fbe3112f237c6ee506a84f2e2e6d4108973f59dedcfc4fb2519327afc08ad1bb116df61791891b2cc7c9a7347926c5127777f3f7ede853d0aa3ca4a9a242a6dc492bb1239b16b529b6468ff4c7c38575d5bdeda15adcade84fdc69f9c045423e772db5e88341ff37e87139d8c141a556866ae0a3d77cca708d0e76b67fc9474d57204508cc81b6b45fa14ce51e65c006cf32d38766b0a325211ba04b2785c9a4cc834055e3c2efcd2800a3ba03cc0fed4582f27986bbc55ff4f6893a3d8cbf519536a7dc71e783cf2c := by
  calc
    mchunk 25 455 = mchunk 25 4 + mchunk 29 451 :=
      PhaseTail.mchunk_add 25 4 451
    _ = 0x1fdbaee1a67e9e65fac346ca157cfbe5d8d8eda174f28af26a86b87d8314916e14fb68e06431e0bfcfeaa5d7b191c4404de7caf0978806fa232346251995004b28030bfa246e50490d2370915ce86ddb577205c0fb33e8f186456d32f56b3ddc7cc9a415f5883e6d0e7a9fc86fb484b861f69281d42a8cb7a10347723586319c102002e379489e66eb87772a5914a6d66220d0f702d27cd8d3523f1e39d424d2881e70c4a483807f630988f5c16964480b451295df2775ca74001a179ead34fb207d3fd8df06e93cfea84d9e437ba167a7a25bc152f5035db167c7414acb8e183fc72b52093087c8dde2dbc22a658636b348857b9edc989ef8e4a7888b95db9c55d154e4a6afe61cc0f6 + 0x3af23169d3d2c0c006a5cbc9b6d5e1247692842b8a27b72fcc29f45b7c26210eab7ae7ece585e033bb755ac3559e7ffb93f359810eb33fda6d82e2d4a8f8d7170ab52c25d7e337bdd145ff65b1253998e3a9135e2c0c25f4ba554cf53e47c9e022094aae1e4d29dec4c4a20cb080e57223c35b9c2fa6f532741c110acc2928cdaa52784e3e2ecf659bb31caf13b4ecf69e885fd514fd9d4bbfec206fb658bcf143ffc17fd4dee8441757dd5d4b41584ac4b006fffc8cf45f17d2944c2cd9e06c29c59879b5b753aea1a2c4585f2cd7123471ad4573b9545f005bf7b1650557ee4cb33b26ef4524e18f9e45d939fcfd76daaa232667104f00aea7b122fbc3e1c335c201670e36 := congrArg₂ (· + ·) block25 tail29
    _ = 0x1fdbaee1e170cfcfce96078a1c22c7af8faecec5eb850f1df4ae6fad4f3e85c9912189ef0facc8acb570860b6d071f03a3864aec2b7b607b31d685ff8717e31fd0fbe3112f237c6ee506a84f2e2e6d4108973f59dedcfc4fb2519327afc08ad1bb116df61791891b2cc7c9a7347926c5127777f3f7ede853d0aa3ca4a9a242a6dc492bb1239b16b529b6468ff4c7c38575d5bdeda15adcade84fdc69f9c045423e772db5e88341ff37e87139d8c141a556866ae0a3d77cca708d0e76b67fc9474d57204508cc81b6b45fa14ce51e65c006cf32d38766b0a325211ba04b2785c9a4cc834055e3c2efcd2800a3ba03cc0fed4582f27986bbc55ff4f6893a3d8cbf519536a7dc71e783cf2c := by decide +kernel

private theorem tail21 : mchunk 21 459 = 0x2220fab3301a754f455dd691598d7fdd9e74526096e49c4b4207176b0980c494136cf7698fb2d9c7a89225c5b61bec0e13ff326b3e5767e9dbb6352e1e2369d7cf3927eadbf8f69852de5672c69dbb8d6f1f6742f039bfe61b15d29e720a7e6cc3d4c137cba1a6c7109c69754f86a7764751614c776ecabde3e24995cc99f15cc0aa622c7b818fa07ee4083bb0fdfc41c74edc34a3a80f76609599b9ff5694019a1d560ca808fd4059fc6a17b6d12411e8b73d1e409a95ebd88d171038fe8ce9e4e730de8dc7947fae1163d220c8b36c9364da468c93fa44eb64ea87f7f19c2d8d2fe47ad7080ba27070f17814cde4a0905be6af7f888095f27b914776d84e77f156cd241dbd086e9cfcf45390f8 := by
  calc
    mchunk 21 459 = mchunk 21 4 + mchunk 25 455 :=
      PhaseTail.mchunk_add 21 4 455
    _ = 0x2220fab3103ec66d63ed06c18af7785382518ab10735cd855682084d14d254e6c42e719ffe914fd898e55d1900ab6602a6f813679ad11cfdb03ad4b2ec4ce3d8482144cb0afd138723bada03e197133e40f0fa01e7a2808c3c38d64ebfb8eb4514143666109038d0f90ae05a22beddcf12d83a8764f752c9ebf46141fbefb4b817081f859f3863ef5b48f1868747b5b1d28718af2dd25188bf3abd0c1706b797a05d10ca6991cf8a717928187ee8b2d80ff5fb78ea142b0b34b59a45c8717e732e6767974070743aa544e21b6c69121fae46748685c4c77163fe39e4d2d0808d42085eb1323b88621a8d2e8847a5e3fcd6581a9f9242fda378f4d58216e357eeb7194064cc27d1c6c08b0ccfc1cc + 0x1fdbaee1e170cfcfce96078a1c22c7af8faecec5eb850f1df4ae6fad4f3e85c9912189ef0facc8acb570860b6d071f03a3864aec2b7b607b31d685ff8717e31fd0fbe3112f237c6ee506a84f2e2e6d4108973f59dedcfc4fb2519327afc08ad1bb116df61791891b2cc7c9a7347926c5127777f3f7ede853d0aa3ca4a9a242a6dc492bb1239b16b529b6468ff4c7c38575d5bdeda15adcade84fdc69f9c045423e772db5e88341ff37e87139d8c141a556866ae0a3d77cca708d0e76b67fc9474d57204508cc81b6b45fa14ce51e65c006cf32d38766b0a325211ba04b2785c9a4cc834055e3c2efcd2800a3ba03cc0fed4582f27986bbc55ff4f6893a3d8cbf519536a7dc71e783cf2c := congrArg₂ (· + ·) block21 tail25
    _ = 0x2220fab3301a754f455dd691598d7fdd9e74526096e49c4b4207176b0980c494136cf7698fb2d9c7a89225c5b61bec0e13ff326b3e5767e9dbb6352e1e2369d7cf3927eadbf8f69852de5672c69dbb8d6f1f6742f039bfe61b15d29e720a7e6cc3d4c137cba1a6c7109c69754f86a7764751614c776ecabde3e24995cc99f15cc0aa622c7b818fa07ee4083bb0fdfc41c74edc34a3a80f76609599b9ff5694019a1d560ca808fd4059fc6a17b6d12411e8b73d1e409a95ebd88d171038fe8ce9e4e730de8dc7947fae1163d220c8b36c9364da468c93fa44eb64ea87f7f19c2d8d2fe47ad7080ba27070f17814cde4a0905be6af7f888095f27b914776d84e77f156cd241dbd086e9cfcf45390f8 := by decide +kernel

private theorem tail17 : mchunk 17 463 = 0x53475cc584c633571ea2876290b2ec23a48af1cd1cac8f095fe385d5dfa867e4448a52a94c4b059190d0b0f165b0ea9c997eefe6cf77b713a578159f3789e6e35a923a8dd6cfefec4d787a18b701ac4cb50a02b9bb88f3b4786ce41aeb6ee3f9e7b6f3a08a1d9e6c0702534bf1ae5d681dcbdf5b1a9216b3f52937381862a2134ad61c398c8be78e470169d8640eac41304a7cee613c7c723d748772ef051277f8d611e6edc29ba2871b044f3d84367f70c18df82c29914fe4542396d57db4883fae76f246a2f49e2c14273c5340eb1515ac31a926e4d129bfd784ceb81a664b1fef15340a2f7e2a1539c0b740ba82534c21f3a29d3c01d160ab26f7ce8e78142753bfc8716fc6b7a743d19b4dc57288d684 := by
  calc
    mchunk 17 463 = mchunk 17 4 + mchunk 21 459 :=
      PhaseTail.mchunk_add 17 4 459
    _ = 0x53475cc562a538a3ee8812134b5515924afd71ef7e383ca8c8fee98a9da150793b098e1538de0e28011dd729bd1ec4d6e36303d8bb7884a86720adb55bd3b1b53c6ed0b60796c801717f8380642355d9ee6c472c4c698c7188332434d059115b75ac7533c648dd343b60ac84e111f3f2ce4537e4d340b5677dba6c7a3480587d7e3c2adccbe18561cb7fda37e52aa4057f4c80ac99eda03d99cc77fc8e6f78bdf97f7de553a54595df12070ee387cc67b9f069e643725431a3b98daafcf09d7806afea0861bbc3bf9e4c92bca52f8742f4e37e3c937ff6e333438a89ccb57bc327fd79067cff99af3e31b514d04990db37540f020ce01b21e122a661dc12e6ccb07b71508018f9938986c92cb0c87e35458c + 0x2220fab3301a754f455dd691598d7fdd9e74526096e49c4b4207176b0980c494136cf7698fb2d9c7a89225c5b61bec0e13ff326b3e5767e9dbb6352e1e2369d7cf3927eadbf8f69852de5672c69dbb8d6f1f6742f039bfe61b15d29e720a7e6cc3d4c137cba1a6c7109c69754f86a7764751614c776ecabde3e24995cc99f15cc0aa622c7b818fa07ee4083bb0fdfc41c74edc34a3a80f76609599b9ff5694019a1d560ca808fd4059fc6a17b6d12411e8b73d1e409a95ebd88d171038fe8ce9e4e730de8dc7947fae1163d220c8b36c9364da468c93fa44eb64ea87f7f19c2d8d2fe47ad7080ba27070f17814cde4a0905be6af7f888095f27b914776d84e77f156cd241dbd086e9cfcf45390f8 := congrArg₂ (· + ·) block17 tail21
    _ = 0x53475cc584c633571ea2876290b2ec23a48af1cd1cac8f095fe385d5dfa867e4448a52a94c4b059190d0b0f165b0ea9c997eefe6cf77b713a578159f3789e6e35a923a8dd6cfefec4d787a18b701ac4cb50a02b9bb88f3b4786ce41aeb6ee3f9e7b6f3a08a1d9e6c0702534bf1ae5d681dcbdf5b1a9216b3f52937381862a2134ad61c398c8be78e470169d8640eac41304a7cee613c7c723d748772ef051277f8d611e6edc29ba2871b044f3d84367f70c18df82c29914fe4542396d57db4883fae76f246a2f49e2c14273c5340eb1515ac31a926e4d129bfd784ceb81a664b1fef15340a2f7e2a1539c0b740ba82534c21f3a29d3c01d160ab26f7ce8e78142753bfc8716fc6b7a743d19b4dc57288d684 := by decide +kernel

private theorem tail13 : mchunk 13 467 = 0x23a79bd80bda93834346903cc974fa0f92081e97f6a333cc9e3f1e87cd187c42b04c19a31a39b09f6ca4522ebe5b23c5cc2bfa6fea231e6d770c4aa639183d6db86fcfadb08efa93b3070b9c1b4428fc9d30bb9487836b31561bec38c45f0a8a97e26c54b56d8f283c0419aaf4dee4396dbea0050ad04ef0605e7c8140e2b7549663323fa73d19aad9bbfe7939a9ca7e7e34a9e53aa26173ab3afa3b0e3c5d68ed53530f86001686f15c7cbe70d6be542346aff5e0b921321e3fafc74a33b0aba5b63c267523614fb90d593f37573e98d4ad972221952bd520d622d2788eb7932cfc8319c875743ec644cd50f827430874fc21cbf26b73436bcc84db496fad6b2cbbdc64729136186af3b16cbff7218a7d51bbd24b900 := by
  calc
    mchunk 13 467 = mchunk 13 4 + mchunk 17 463 :=
      PhaseTail.mchunk_add 13 4 463
    _ = 0x23a79bd806a61db6eafa2d07578ad19968fcefd5bc5a84afcc745597371a43e552519324d5f10b74d7dfa1d5a54e18b6b5d0ebc6208b2f6f0a14cf34fec0bc13c4f7313f7ae5d6ead59a0c9d566ca15b11c0a0cfbc32cb05ba635cfd7cd83c48e92b7e1516f21fee33623fc4346ebf04aea3ba2e88f390faaeb55b16019023e114dd081e728fb7e740f340005539b3e0f7f3bf21279db9a4c5273273ea6514f1be6301e80672b5688280530448650e0f2f6e6c8de9ad08529b7d16b24bee6e72385e60ddf12879e094a329f55495fc250f798870d03a68ba8e67d5bfdc913f46417adcb5167682eb85a1d56e56d3a6fd00f079a6bda9540941f8c4be3364fafbafd2f4e3301bfa1be3dcb5014582e470c87564a9be27c + 0x53475cc584c633571ea2876290b2ec23a48af1cd1cac8f095fe385d5dfa867e4448a52a94c4b059190d0b0f165b0ea9c997eefe6cf77b713a578159f3789e6e35a923a8dd6cfefec4d787a18b701ac4cb50a02b9bb88f3b4786ce41aeb6ee3f9e7b6f3a08a1d9e6c0702534bf1ae5d681dcbdf5b1a9216b3f52937381862a2134ad61c398c8be78e470169d8640eac41304a7cee613c7c723d748772ef051277f8d611e6edc29ba2871b044f3d84367f70c18df82c29914fe4542396d57db4883fae76f246a2f49e2c14273c5340eb1515ac31a926e4d129bfd784ceb81a664b1fef15340a2f7e2a1539c0b740ba82534c21f3a29d3c01d160ab26f7ce8e78142753bfc8716fc6b7a743d19b4dc57288d684 := congrArg₂ (· + ·) block13 tail17
    _ = 0x23a79bd80bda93834346903cc974fa0f92081e97f6a333cc9e3f1e87cd187c42b04c19a31a39b09f6ca4522ebe5b23c5cc2bfa6fea231e6d770c4aa639183d6db86fcfadb08efa93b3070b9c1b4428fc9d30bb9487836b31561bec38c45f0a8a97e26c54b56d8f283c0419aaf4dee4396dbea0050ad04ef0605e7c8140e2b7549663323fa73d19aad9bbfe7939a9ca7e7e34a9e53aa26173ab3afa3b0e3c5d68ed53530f86001686f15c7cbe70d6be542346aff5e0b921321e3fafc74a33b0aba5b63c267523614fb90d593f37573e98d4ad972221952bd520d622d2788eb7932cfc8319c875743ec644cd50f827430874fc21cbf26b73436bcc84db496fad6b2cbbdc64729136186af3b16cbff7218a7d51bbd24b900 := by decide +kernel

private theorem tail9 : mchunk 9 471 = 0x3cbee53651ea21ee22a266980ec48b8eb3d61738c637c7ae59721faf835cf20a8364861fd8b954bd875294712664092266de5bc83777de787d0ebd07e7c1e2e5698a8576e2065526a13d653e6ef1ab704e5d8705fa9f1bc1f49d3aeac2e69ce464d6fc96ad3d0a0d16f25f390dc1977c6bbec431fd2b208ae3b7a5d0b9f38ab354ee513e00c6987dbbd6d83e644ce78bcf2440a396dd426d2fbf2c1f8aa92c665a7dffcf32971f7bafa9e323f4b2648e0e1d3c2bc67990dfea5a0e1e0f4772a2d529d9841b16b00fdab4afcdf973f4035e1e4cc840bb55309952df61d11b38fc2727f8f6ec7f8f1fdc5298f675518dc437427b83d6a2f6036569cccb6f589b6a4a8051bc13fc49dfb8872366c3f3a4a1cd3b7a870d9f71f89027c9 := by
  calc
    mchunk 9 471 = mchunk 9 4 + mchunk 13 467 :=
      PhaseTail.mchunk_add 9 4 467
    _ = 0x3cbee5364fafa830a1e4bd5fda90228ae73ec797cd1745c4da07ec72b97900220692fe5badb4932355aef9672f99c3ff7af8a98bdab51ed17e6c8b2110511e3b05f901a0067f582bc634759533c13ab68ca9447630cc1008ac250437ad84de20d8910bee03bee347cb9b86468a0155e1bc70d5ee664f368a930aa0e1b3eda2eb40e025c8b7606559c16306a3b6b127a43b89a3fbaef9f7cedc1506084ff57cc2a99a39f8a3c1ea4ab749e1bb859c9cc2270fd046844525e08c4e7c0aed6377a660869e7960bb4c4d736279b8fde31e6f6aa8d8deb3707bbe77398ca47f0dd6ceff9f0d7db9afc6ee3fcb41b288ed40ef27c007534f5333e6a6431597389bd31c95e956e561308c19715e10053d44698b013c086e65ca563b6b6ec9 + 0x23a79bd80bda93834346903cc974fa0f92081e97f6a333cc9e3f1e87cd187c42b04c19a31a39b09f6ca4522ebe5b23c5cc2bfa6fea231e6d770c4aa639183d6db86fcfadb08efa93b3070b9c1b4428fc9d30bb9487836b31561bec38c45f0a8a97e26c54b56d8f283c0419aaf4dee4396dbea0050ad04ef0605e7c8140e2b7549663323fa73d19aad9bbfe7939a9ca7e7e34a9e53aa26173ab3afa3b0e3c5d68ed53530f86001686f15c7cbe70d6be542346aff5e0b921321e3fafc74a33b0aba5b63c267523614fb90d593f37573e98d4ad972221952bd520d622d2788eb7932cfc8319c875743ec644cd50f827430874fc21cbf26b73436bcc84db496fad6b2cbbdc64729136186af3b16cbff7218a7d51bbd24b900 := congrArg₂ (· + ·) block9 tail13
    _ = 0x3cbee53651ea21ee22a266980ec48b8eb3d61738c637c7ae59721faf835cf20a8364861fd8b954bd875294712664092266de5bc83777de787d0ebd07e7c1e2e5698a8576e2065526a13d653e6ef1ab704e5d8705fa9f1bc1f49d3aeac2e69ce464d6fc96ad3d0a0d16f25f390dc1977c6bbec431fd2b208ae3b7a5d0b9f38ab354ee513e00c6987dbbd6d83e644ce78bcf2440a396dd426d2fbf2c1f8aa92c665a7dffcf32971f7bafa9e323f4b2648e0e1d3c2bc67990dfea5a0e1e0f4772a2d529d9841b16b00fdab4afcdf973f4035e1e4cc840bb55309952df61d11b38fc2727f8f6ec7f8f1fdc5298f675518dc437427b83d6a2f6036569cccb6f589b6a4a8051bc13fc49dfb8872366c3f3a4a1cd3b7a870d9f71f89027c9 := by decide +kernel

private theorem tail5 : mchunk 5 475 = 0x3370ba7cf0753ed8451d9181dac4bbaf176ee37ba5d182a0d5d2e052610fc98ff239f556f6727c617864e238e4cf3c19250ffa2c14e48884f2947cbc3e076434daafea2f748a1f008ea3247d4b8c376abc1cd2de7d707eeadbb161c28f1d8d79ca02ee08c0fb85251295354443fb74a4322c190040faf94f925a6e2d282e71fb63c27c860032473d30d152dbefff39a914cf5f6533ff5454d79849fd3a7cecad98ac8177206031b98a20e7e1d6cd5d1401684a696b1e4b8decc64ba480d26642322a204454a15eb10736ae80e832d8bd29880beb248f10372e6ca3ead96a5a18d6edf897cebf5f0468009e75ef6d36c4195b5cbbff3ba38feae7f70b878275c2300e39aae623f9481b353ffcbf20833cdc7bc73f8d9441e34b1fd0e5ecce3624 := by
  calc
    mchunk 5 475 = mchunk 5 4 + mchunk 9 471 :=
      PhaseTail.mchunk_add 5 4 471
    _ = 0x3370ba7cf0387ff30ecba75feca219487f601ef0171dac899d0ca88ab2b6577042b69864ebef17db588c28e42747e984b3e99622f27daa292a5d04ddc58a5577d2c8284c8f20947b17c11e2824eafa057dade1330d222163d5b6c2a6cd28f03edf40076bdc96ae287be7f83a36e48244f91e5768c48f3a8b605d430c9d4aba55930888fb4cdd58ebf2d08c43724362d0d66b127da830301434016cbacd4d2d817921d84aba05b3b9baee50c25b1db330dd739804dd102e51c0ffd213a0e80c34141ad8d1b1cc34d7831b97d0d858240d5b8e97f72130f1ea662be895a8d10739751cdd5ed298370b71141ee6cf90e42b22e60b2e3b04611467115415841d0bf5649ee10f7bd978f65f2143b2df67fc1975b7d39aebc70668c4123173f43e0e5b + 0x3cbee53651ea21ee22a266980ec48b8eb3d61738c637c7ae59721faf835cf20a8364861fd8b954bd875294712664092266de5bc83777de787d0ebd07e7c1e2e5698a8576e2065526a13d653e6ef1ab704e5d8705fa9f1bc1f49d3aeac2e69ce464d6fc96ad3d0a0d16f25f390dc1977c6bbec431fd2b208ae3b7a5d0b9f38ab354ee513e00c6987dbbd6d83e644ce78bcf2440a396dd426d2fbf2c1f8aa92c665a7dffcf32971f7bafa9e323f4b2648e0e1d3c2bc67990dfea5a0e1e0f4772a2d529d9841b16b00fdab4afcdf973f4035e1e4cc840bb55309952df61d11b38fc2727f8f6ec7f8f1fdc5298f675518dc437427b83d6a2f6036569cccb6f589b6a4a8051bc13fc49dfb8872366c3f3a4a1cd3b7a870d9f71f89027c9 := congrArg₂ (· + ·) block5 tail9
    _ = 0x3370ba7cf0753ed8451d9181dac4bbaf176ee37ba5d182a0d5d2e052610fc98ff239f556f6727c617864e238e4cf3c19250ffa2c14e48884f2947cbc3e076434daafea2f748a1f008ea3247d4b8c376abc1cd2de7d707eeadbb161c28f1d8d79ca02ee08c0fb85251295354443fb74a4322c190040faf94f925a6e2d282e71fb63c27c860032473d30d152dbefff39a914cf5f6533ff5454d79849fd3a7cecad98ac8177206031b98a20e7e1d6cd5d1401684a696b1e4b8decc64ba480d26642322a204454a15eb10736ae80e832d8bd29880beb248f10372e6ca3ead96a5a18d6edf897cebf5f0468009e75ef6d36c4195b5cbbff3ba38feae7f70b878275c2300e39aae623f9481b353ffcbf20833cdc7bc73f8d9441e34b1fd0e5ecce3624 := by decide +kernel

private theorem tail1 : mchunk 1 479 = 0x6dade3fd6a36667bd4d1b9da5962b5f1076fe11ca9c07f836749faae8265bf28e83245a6c0bc90b4605e856a334e0626649d94ebd055c7871e2b83c0d8bb6426a784002374ac3936b47b0e4ce622628f0a0ac6d0a9e637193fa598fa7680562a1d99adb89f1392fc7e7daafb401ac18bce5e5aade9fefd30b18a63e8686f53023413ee0be8463dad15864fc0c840b286190938e108c21511150e4b0555a7172ae2add4932e435c31f68214c240aa69f65a7f4d7aa25699fe7c788d28abb159a4816fb468971f2b95b9287600b6dbb69f69b9da7749bbb6b01324b9650fe25c92c106f36f94fc874d21a4c40a4a6de04b084b36bbbd8d27c8f378aa86838f8f171de8342e3373204f034dbb79641786f657751d3e5ae0c1aa46e30b0ff92258efa9a1dd73 := by
  calc
    mchunk 1 479 = mchunk 1 4 + mchunk 5 475 :=
      PhaseTail.mchunk_add 1 4 475
    _ = 0x6dade3fd36c5abfee45c7b021445246f2cab256d92519c07c178780dac92ded687227c16ce829b5d69ec0908bae923ed7fce58d2ab45cd5b0946fb3be626e76a697c9bee99fc4f073ff0ef4c577f3e11be7e8f65edc9643ac2351a0f9acef4678e7c203ed510a4f3bd8225d62d858c478a62e609b7d2e430708f6a98d614e4d50be57c108483c12715540883976f5faa2909ff37f3f2b5abe10ef6b07e0ecd2da830e7e59596dabad621e308b689821483b1f066a0ee4f95115a419abeeb0e00009d4e2664f50b516487174fafa5081e818701ba2033aac4ee95a92de175b8a7e79c9956be0e8eb552e56505e26d41d518ddfff7a431cb0cf43d06f698a7980b9665be6c0364e6a41d29c23148e246f998549a017e64fa6ab94ec92cae028809bcd3a74f + 0x3370ba7cf0753ed8451d9181dac4bbaf176ee37ba5d182a0d5d2e052610fc98ff239f556f6727c617864e238e4cf3c19250ffa2c14e48884f2947cbc3e076434daafea2f748a1f008ea3247d4b8c376abc1cd2de7d707eeadbb161c28f1d8d79ca02ee08c0fb85251295354443fb74a4322c190040faf94f925a6e2d282e71fb63c27c860032473d30d152dbefff39a914cf5f6533ff5454d79849fd3a7cecad98ac8177206031b98a20e7e1d6cd5d1401684a696b1e4b8decc64ba480d26642322a204454a15eb10736ae80e832d8bd29880beb248f10372e6ca3ead96a5a18d6edf897cebf5f0468009e75ef6d36c4195b5cbbff3ba38feae7f70b878275c2300e39aae623f9481b353ffcbf20833cdc7bc73f8d9441e34b1fd0e5ecce3624 := congrArg₂ (· + ·) block1 tail5
    _ = 0x6dade3fd6a36667bd4d1b9da5962b5f1076fe11ca9c07f836749faae8265bf28e83245a6c0bc90b4605e856a334e0626649d94ebd055c7871e2b83c0d8bb6426a784002374ac3936b47b0e4ce622628f0a0ac6d0a9e637193fa598fa7680562a1d99adb89f1392fc7e7daafb401ac18bce5e5aade9fefd30b18a63e8686f53023413ee0be8463dad15864fc0c840b286190938e108c21511150e4b0555a7172ae2add4932e435c31f68214c240aa69f65a7f4d7aa25699fe7c788d28abb159a4816fb468971f2b95b9287600b6dbb69f69b9da7749bbb6b01324b9650fe25c92c106f36f94fc874d21a4c40a4a6de04b084b36bbbd8d27c8f378aa86838f8f171de8342e3373204f034dbb79641786f657751d3e5ae0c1aa46e30b0ff92258efa9a1dd73 := by decide +kernel


end OMA.P_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2

theorem omaChildProof1 : OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2
  rw [OMA.P_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2.tail1]
  decide +kernel

end

theorem OMA.solution : OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1_H3_R1_H2_R1.H2 :=
  OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.main _root_.omaChildProof0 _root_.omaChildProof1
