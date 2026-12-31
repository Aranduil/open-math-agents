import OMAReductions.R_mo_365621_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @ordinarybob

-- Credit: @bigdegenenergy

namespace OMA.P_mo_365621_R1_H2_R1_H2_R1_H2

open MeasureTheory
open scoped BigOperators

private def arcCutoff (N : ℕ) : ℕ :=
  Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt N)))

private noncomputable def geomSum (N : ℕ) (β : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 N,
    Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ))

private lemma arcCutoff_pow_sixteen_le (N : ℕ) : arcCutoff N ^ 16 ≤ N := by
  unfold arcCutoff
  set a1 := Nat.sqrt N
  set a2 := Nat.sqrt a1
  set a3 := Nat.sqrt a2
  set a4 := Nat.sqrt a3
  have h4 : a4 ^ 2 ≤ a3 := by simpa [sq] using Nat.sqrt_le a3
  have h3 : a3 ^ 2 ≤ a2 := by simpa [sq] using Nat.sqrt_le a2
  have h2 : a2 ^ 2 ≤ a1 := by simpa [sq] using Nat.sqrt_le a1
  have h1 : a1 ^ 2 ≤ N := by simpa [sq] using Nat.sqrt_le N
  calc a4 ^ 16 = (((a4 ^ 2) ^ 2) ^ 2) ^ 2 := by ring
    _ ≤ ((a3 ^ 2) ^ 2) ^ 2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.pow_le_pow_left h4 2) 2) 2
    _ ≤ (a2 ^ 2) ^ 2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left h3 2) 2
    _ ≤ a1 ^ 2 := Nat.pow_le_pow_left h2 2
    _ ≤ N := h1

private lemma one_le_arcCutoff (N : ℕ) (hN : 1 ≤ N) : 1 ≤ arcCutoff N := by
  unfold arcCutoff
  have h1 : 1 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
  have h2 : 1 ≤ Nat.sqrt (Nat.sqrt N) := Nat.le_sqrt.mpr (by omega)
  have h3 : 1 ≤ Nat.sqrt (Nat.sqrt (Nat.sqrt N)) := Nat.le_sqrt.mpr (by omega)
  exact Nat.le_sqrt.mpr (by omega)

private lemma two_mul_arcCutoff_le (N : ℕ) (hN : 16 ≤ N) : 2 * arcCutoff N ≤ N := by
  have h16 : arcCutoff N ^ 16 ≤ N := arcCutoff_pow_sixteen_le N
  by_cases hQ : arcCutoff N ≤ 1
  · omega
  · have hQ2 : 2 ≤ arcCutoff N := by omega
    have hsq : 2 * arcCutoff N ≤ arcCutoff N ^ 2 := by nlinarith
    have hpow : arcCutoff N ^ 2 ≤ arcCutoff N ^ 16 :=
      Nat.pow_le_pow_right (by omega) (by norm_num)
    omega

private lemma norm_exp_two_pi_I (x : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))‖ = 1 := by
  have harg : 2 * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma norm_geomSum_le (N : ℕ) (β : ℝ) : ‖geomSum N β‖ ≤ (N : ℝ) := by
  unfold geomSum
  calc ‖∑ m ∈ Finset.Icc 1 N, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ))‖
      ≤ ∑ m ∈ Finset.Icc 1 N, ‖Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ))‖ :=
        norm_sum_le _ _
    _ = ∑ _m ∈ Finset.Icc 1 N, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        have harg : 2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ) =
            2 * Real.pi * Complex.I * (((m : ℝ) * β : ℝ) : ℂ) := by
          push_cast
          ring
        rw [harg, norm_exp_two_pi_I]
    _ = (N : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]

private lemma norm_geomSum_neg (N : ℕ) (β : ℝ) : ‖geomSum N (-β)‖ = ‖geomSum N β‖ := by
  have hconj : geomSum N (-β) = starRingEnd ℂ (geomSum N β) := by
    unfold geomSum
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
    push_cast
    ring
  rw [hconj, Complex.norm_conj]

private lemma mul_geomSum_eq (N : ℕ) (β : ℝ) :
    (Complex.exp (2 * Real.pi * Complex.I * (β : ℂ)) - 1) * geomSum N β =
      Complex.exp (2 * Real.pi * Complex.I * ((N + 1 : ℕ) : ℂ) * (β : ℂ)) -
        Complex.exp (2 * Real.pi * Complex.I * (β : ℂ)) := by
  induction N with
  | zero =>
    unfold geomSum
    simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hstep : geomSum (k + 1) β =
        Complex.exp (2 * Real.pi * Complex.I * ((k + 1 : ℕ) : ℂ) * (β : ℂ)) + geomSum k β := by
      unfold geomSum
      rw [hsplit, Finset.sum_insert (by simp)]
    rw [hstep, mul_add, ih]
    have hexp :
        Complex.exp (2 * Real.pi * Complex.I * (β : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((k + 1 : ℕ) : ℂ) * (β : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ((k + 1 + 1 : ℕ) : ℂ) * (β : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    linear_combination hexp

private lemma norm_geomSum_le_half_inv (N : ℕ) {β : ℝ} (hβ0 : 0 < β) (hβhalf : β ≤ 1 / 2) :
    ‖geomSum N β‖ ≤ (1 / 2 : ℝ) * β⁻¹ := by
  have hmul : ‖Complex.exp (2 * Real.pi * Complex.I * (β : ℂ)) - 1‖ * ‖geomSum N β‖ ≤ 2 := by
    rw [← norm_mul, mul_geomSum_eq]
    have h1 : ‖Complex.exp (2 * Real.pi * Complex.I * ((N + 1 : ℕ) : ℂ) * (β : ℂ))‖ = 1 := by
      have harg : 2 * Real.pi * Complex.I * ((N + 1 : ℕ) : ℂ) * (β : ℂ) =
          2 * Real.pi * Complex.I * ((((N + 1 : ℕ) : ℝ) * β : ℝ) : ℂ) := by
        push_cast; ring
      rw [harg, norm_exp_two_pi_I]
    have h2 : ‖Complex.exp (2 * Real.pi * Complex.I * (β : ℂ))‖ = 1 := norm_exp_two_pi_I β
    calc ‖Complex.exp (2 * Real.pi * Complex.I * ((N + 1 : ℕ) : ℂ) * (β : ℂ)) -
            Complex.exp (2 * Real.pi * Complex.I * (β : ℂ))‖
        ≤ ‖Complex.exp (2 * Real.pi * Complex.I * ((N + 1 : ℕ) : ℂ) * (β : ℂ))‖ +
            ‖Complex.exp (2 * Real.pi * Complex.I * (β : ℂ))‖ := norm_sub_le _ _
      _ = 2 := by linarith
  have hdenom : 4 * β ≤ ‖Complex.exp (2 * Real.pi * Complex.I * (β : ℂ)) - 1‖ := by
    have harg : 2 * Real.pi * Complex.I * (β : ℂ) = Complex.I * ((2 * Real.pi * β : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg, Complex.norm_exp_I_mul_ofReal_sub_one]
    have hhalf : (2 * Real.pi * β) / 2 = Real.pi * β := by ring
    rw [hhalf]
    have hsin_ge : 2 * β ≤ Real.sin (Real.pi * β) := by
      have h1 := Real.mul_le_sin (x := Real.pi * β) (by positivity)
        (by nlinarith [Real.pi_pos])
      have h2 : 2 / Real.pi * (Real.pi * β) = 2 * β := by
        field_simp [Real.pi_ne_zero]
      linarith
    have hsin_nonneg : 0 ≤ Real.sin (Real.pi * β) := by linarith
    rw [Real.norm_of_nonneg (by linarith)]
    linarith
  have h4β_pos : 0 < 4 * β := by positivity
  have hprod : (4 * β) * ‖geomSum N β‖ ≤ 2 :=
    le_trans (mul_le_mul_of_nonneg_right hdenom (norm_nonneg _)) hmul
  rw [show (1 / 2 : ℝ) * β⁻¹ = 2 / (4 * β) by field_simp [hβ0.ne']; ring]
  exact (le_div_iff₀' h4β_pos).mpr hprod

end OMA.P_mo_365621_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_365621_R1_H2_R1_H2_R1.H2 := by
  intro N hN16
  set Q : ℕ := OMA.P_mo_365621_R1_H2_R1_H2_R1_H2.arcCutoff N
  set W : ℝ := (Q : ℝ) / (N : ℝ)
  set δ : ℝ := 1 / (2 * (N : ℝ))
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hQ1 : 1 ≤ Q := OMA.P_mo_365621_R1_H2_R1_H2_R1_H2.one_le_arcCutoff N (by omega)
  have hQpos : (0 : ℝ) < (Q : ℝ) := by positivity
  have hδpos : 0 < δ := by unfold δ; positivity
  have hδleW : δ ≤ W := by
    unfold δ W
    rw [div_le_div_iff₀ (by positivity) hNpos]
    have h1Q : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
    nlinarith
  have hWhalf : W ≤ 1 / 2 := by
    unfold W
    rw [div_le_div_iff₀ hNpos (by norm_num)]
    have h2Q : (2 : ℝ) * (Q : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast OMA.P_mo_365621_R1_H2_R1_H2_R1_H2.two_mul_arcCutoff_le N hN16
    linarith
  let f : ℝ → ℝ := fun β => ‖OMA.P_mo_365621_R1_H2_R1_H2_R1_H2.geomSum N β‖
  have hf_cont : Continuous f := by
    unfold f OMA.P_mo_365621_R1_H2_R1_H2_R1_H2.geomSum
    fun_prop
  change ∫ β in Set.Icc (-W) W, f β ≤ 1 + Real.log (2 * (Q : ℝ))
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -W ≤ W)]
  have hsplit1 : (∫ β in (-W)..W, f β) = (∫ β in (-W)..(-δ), f β) + (∫ β in (-δ)..W, f β) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)).symm
  have hsplit2 : (∫ β in (-δ)..W, f β) = (∫ β in (-δ)..δ, f β) + (∫ β in δ..W, f β) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)).symm
  rw [hsplit1, hsplit2]
  have hsym : (∫ β in (-W)..(-δ), f β) = ∫ β in δ..W, f β := by
    have hneg := intervalIntegral.integral_comp_neg (f := f) (a := δ) (b := W)
    have heq : (∫ β in δ..W, f (-β)) = ∫ β in δ..W, f β :=
      intervalIntegral.integral_congr fun β _ =>
        OMA.P_mo_365621_R1_H2_R1_H2_R1_H2.norm_geomSum_neg N β
    linarith
  have hmid : (∫ β in (-δ)..δ, f β) ≤ 1 := by
    have hmono : (∫ β in (-δ)..δ, f β) ≤ ∫ _β in (-δ)..δ, (N : ℝ) :=
      intervalIntegral.integral_mono_on (by linarith)
        (hf_cont.intervalIntegrable _ _) intervalIntegrable_const
        fun β _ => OMA.P_mo_365621_R1_H2_R1_H2_R1_H2.norm_geomSum_le N β
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hval : (δ - -δ) * (N : ℝ) = 1 := by
      unfold δ
      field_simp [hNpos.ne']
      ring
    linarith
  have htail : (∫ β in δ..W, f β) ≤ (1 / 2 : ℝ) * Real.log (2 * (Q : ℝ)) := by
    have hinv_int : IntervalIntegrable (fun β : ℝ => (1 / 2 : ℝ) * β⁻¹) MeasureTheory.volume δ W := by
      refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_const.mul (ContinuousOn.inv₀ continuousOn_id fun β hβ => ?_)
      rw [Set.uIcc_of_le hδleW] at hβ
      linarith [hβ.1]
    have hmono : (∫ β in δ..W, f β) ≤ ∫ β in δ..W, (1 / 2 : ℝ) * β⁻¹ := by
      refine intervalIntegral.integral_mono_on hδleW
        (hf_cont.intervalIntegrable _ _) hinv_int fun β hβ => ?_
      exact OMA.P_mo_365621_R1_H2_R1_H2_R1_H2.norm_geomSum_le_half_inv N
        (lt_of_lt_of_le hδpos hβ.1) (le_trans hβ.2 hWhalf)
    rw [intervalIntegral.integral_const_mul,
      integral_inv_of_pos hδpos (lt_of_lt_of_le hδpos hδleW)] at hmono
    have hratio : W / δ = 2 * (Q : ℝ) := by
      unfold W δ
      field_simp [hNpos.ne']
    rw [hratio] at hmono
    exact hmono
  linarith
