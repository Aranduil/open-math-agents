import OMAStatements.S_boyd_mahler_rational_multiplier_congruence

-- Reduction boyd-mahler-rational-multiplier-congruence.R1 of Congruence for the rational multiplier in Boyd's conjecture on Mahler measures of elliptic curves
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_boyd_mahler_rational_multiplier_congruence_R1

open MeasureTheory
open scoped BigOperators

open OMA.S_boyd_mahler_rational_multiplier_congruence

section Helpers

private lemma discriminant_E (k : ℕ) : (E k).Δ = 4096 * (k : ℚ) ^ 2 * ((k : ℚ) ^ 2 - 16) := by
  simp [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

private lemma c4_E (k : ℕ) : (E k).c₄ = 16 * ((k : ℚ) ^ 4 - 16 * (k : ℚ) ^ 2 + 16) := by
  simp [E, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

private lemma discriminant_E_ne_zero {k : ℕ} (hk : 0 < k) (hk4 : k ≠ 4) : (E k).Δ ≠ 0 := by
  rw [discriminant_E]
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hk)
  have hk2 : (k : ℚ) ^ 2 - 16 ≠ 0 := by
    intro h
    have hfac : ((k : ℚ) - 4) * ((k : ℚ) + 4) = 0 := by nlinarith
    rcases mul_eq_zero.mp hfac with ha | hb
    · exact hk4 (Nat.cast_injective (R := ℚ) (by push_cast; linarith))
    · have hnn : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
      linarith
  positivity

private lemma P_exp_eq (k : ℕ) (s t : ℝ) :
    P k (Complex.exp (s * Complex.I)) (Complex.exp (t * Complex.I)) =
      (((k : ℝ) + 2 * Real.cos s + 2 * Real.cos t : ℝ) : ℂ) := by
  unfold P
  rw [← Complex.exp_neg, ← Complex.exp_neg]
  have hs : Complex.exp ((s : ℂ) * Complex.I) + Complex.exp (-((s : ℂ) * Complex.I)) =
      2 * (Real.cos s : ℂ) := by
    rw [Complex.exp_mul_I, ← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      Complex.ofReal_cos]
    ring
  have ht : Complex.exp ((t : ℂ) * Complex.I) + Complex.exp (-((t : ℂ) * Complex.I)) =
      2 * (Real.cos t : ℂ) := by
    rw [Complex.exp_mul_I, ← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      Complex.ofReal_cos]
    ring
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_ofNat]
  linear_combination hs + ht

private lemma norm_P_exp_eq_of_gt_four {k : ℕ} (hk : 4 < k) (s t : ℝ) :
    ‖P k (Complex.exp (s * Complex.I)) (Complex.exp (t * Complex.I))‖ =
      (k : ℝ) + 2 * Real.cos s + 2 * Real.cos t := by
  rw [P_exp_eq, Complex.norm_real, Real.norm_eq_abs]
  have hk5 : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hcs : -1 ≤ Real.cos s := Real.neg_one_le_cos s
  have hct : -1 ≤ Real.cos t := Real.neg_one_le_cos t
  exact abs_of_nonneg (by linarith)

private noncomputable def mahlerIntegrand (k : ℕ) (s t : ℝ) : ℝ :=
  Real.log ((k : ℝ) + 2 * Real.cos s + 2 * Real.cos t)

private lemma mahlerIntegrand_nonneg {k : ℕ} (hk : 4 < k) (s t : ℝ) :
    0 ≤ mahlerIntegrand k s t := by
  have hk5 : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hcs := Real.neg_one_le_cos s
  have hct := Real.neg_one_le_cos t
  exact Real.log_nonneg (by linarith)

private lemma mahlerIntegrand_continuous {k : ℕ} (hk : 4 < k) :
    Continuous (fun p : ℝ × ℝ => mahlerIntegrand k p.1 p.2) := by
  have hk5 : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  unfold mahlerIntegrand
  have h1 : Continuous (fun p : ℝ × ℝ => (k : ℝ) + 2 * Real.cos p.1 + 2 * Real.cos p.2) := by
    fun_prop
  refine h1.log fun p => ?_
  have hcs := Real.neg_one_le_cos p.1
  have hct := Real.neg_one_le_cos p.2
  linarith

private lemma mahlerIntegrand_ge_log_five {k : ℕ} (hk : 4 < k) {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) (ht : t ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
    Real.log 5 ≤ mahlerIntegrand k s t := by
  have hk5 : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hcs : 0 ≤ Real.cos s := Real.cos_nonneg_of_mem_Icc ⟨by linarith only [hs.1, hpi], hs.2⟩
  have hct : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc ⟨by linarith only [ht.1, hpi], ht.2⟩
  unfold mahlerIntegrand
  exact Real.log_le_log (by norm_num) (by linarith only [hk5, hcs, hct])

private lemma mahlerInner_lower {k : ℕ} (hk : 4 < k) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
    (Real.pi / 2) * Real.log 5 ≤
      ∫ t in (0 : ℝ)..(2 * Real.pi), mahlerIntegrand k s t := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h0_le : (0 : ℝ) ≤ Real.pi / 2 := by linarith only [hpi]
  have hpi2_le : Real.pi / 2 ≤ 2 * Real.pi := by linarith only [hpi]
  have hct_cont : Continuous (fun t : ℝ => mahlerIntegrand k s t) :=
    Continuous.comp (g := fun p : ℝ × ℝ => mahlerIntegrand k p.1 p.2) (f := fun t : ℝ => (s, t))
      (mahlerIntegrand_continuous hk) (Continuous.prodMk continuous_const continuous_id)
  have hsplit : (∫ t in (0 : ℝ)..(2 * Real.pi), mahlerIntegrand k s t) =
      (∫ t in (0 : ℝ)..(Real.pi / 2), mahlerIntegrand k s t) +
      (∫ t in (Real.pi / 2)..(2 * Real.pi), mahlerIntegrand k s t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hct_cont.intervalIntegrable _ _) (hct_cont.intervalIntegrable _ _)).symm
  have htail : 0 ≤ ∫ t in (Real.pi / 2)..(2 * Real.pi), mahlerIntegrand k s t :=
    intervalIntegral.integral_nonneg hpi2_le (fun t _ => mahlerIntegrand_nonneg hk s t)
  have hmono : (∫ _ in (0 : ℝ)..(Real.pi / 2), Real.log 5) ≤
      ∫ t in (0 : ℝ)..(Real.pi / 2), mahlerIntegrand k s t :=
    intervalIntegral.integral_mono_on h0_le
      intervalIntegrable_const (hct_cont.intervalIntegrable 0 (Real.pi / 2))
      (fun t ht => mahlerIntegrand_ge_log_five hk hs ht)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
  rw [hsplit]
  exact hmono.trans (le_add_of_nonneg_right htail)

private lemma mahlerMeasure_pos_of_gt_four {k : ℕ} (hk : 4 < k) : 0 < mahlerMeasure k := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h0_le : (0 : ℝ) ≤ Real.pi / 2 := by linarith only [hpi]
  have hpi2_le : Real.pi / 2 ≤ 2 * Real.pi := by linarith only [hpi]
  have h0_le2 : (0 : ℝ) ≤ 2 * Real.pi := by linarith only [hpi]
  have hinner_cont : Continuous (fun s : ℝ =>
      ∫ t in (0 : ℝ)..(2 * Real.pi), mahlerIntegrand k s t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (mahlerIntegrand_continuous hk) 0 (2 * Real.pi)
  have houter_split :
      (∫ s in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..(2 * Real.pi), mahlerIntegrand k s t) =
      (∫ s in (0 : ℝ)..(Real.pi / 2), ∫ t in (0 : ℝ)..(2 * Real.pi), mahlerIntegrand k s t) +
      (∫ s in (Real.pi / 2)..(2 * Real.pi), ∫ t in (0 : ℝ)..(2 * Real.pi), mahlerIntegrand k s t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hinner_cont.intervalIntegrable _ _) (hinner_cont.intervalIntegrable _ _)).symm
  have houter_tail : 0 ≤ ∫ s in (Real.pi / 2)..(2 * Real.pi),
      ∫ t in (0 : ℝ)..(2 * Real.pi), mahlerIntegrand k s t :=
    intervalIntegral.integral_nonneg hpi2_le fun s _ =>
      intervalIntegral.integral_nonneg h0_le2 fun t _ => mahlerIntegrand_nonneg hk s t
  have houter_head : (Real.pi / 2) * ((Real.pi / 2) * Real.log 5) ≤
      ∫ s in (0 : ℝ)..(Real.pi / 2), ∫ t in (0 : ℝ)..(2 * Real.pi), mahlerIntegrand k s t := by
    have hmono : (∫ _ in (0 : ℝ)..(Real.pi / 2), (Real.pi / 2) * Real.log 5) ≤
        ∫ s in (0 : ℝ)..(Real.pi / 2), ∫ t in (0 : ℝ)..(2 * Real.pi), mahlerIntegrand k s t :=
      intervalIntegral.integral_mono_on h0_le
        intervalIntegrable_const (hinner_cont.intervalIntegrable 0 (Real.pi / 2))
        (fun s hs => mahlerInner_lower hk hs)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    exact hmono
  have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hdouble_pos : 0 < ∫ s in (0 : ℝ)..(2 * Real.pi),
      ∫ t in (0 : ℝ)..(2 * Real.pi), mahlerIntegrand k s t := by
    have hprod_pos : 0 < (Real.pi / 2) * ((Real.pi / 2) * Real.log 5) := by positivity
    rw [houter_split]
    exact lt_of_lt_of_le hprod_pos (houter_head.trans (le_add_of_nonneg_right houter_tail))
  have hrew : mahlerMeasure k = (1 / (2 * Real.pi) ^ 2) *
      ∫ s in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..(2 * Real.pi), mahlerIntegrand k s t := by
    unfold mahlerMeasure
    congr 1
    refine intervalIntegral.integral_congr fun s _ => ?_
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [norm_P_exp_eq_of_gt_four hk]
    rfl
  rw [hrew]
  have hcoeff_pos : 0 < 1 / (2 * Real.pi) ^ 2 := by positivity
  exact mul_pos hcoeff_pos hdouble_pos

private lemma multiplier_ne_zero_of_gt_four {k : ℕ} (hk : 4 < k) {L : ℂ → ℂ} {r : ℚ}
    (hr : (mahlerMeasure k : ℂ) = (r : ℂ) * deriv L 0) :
    r ≠ 0 ∧ deriv L 0 ≠ 0 := by
  have hm : (mahlerMeasure k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (mahlerMeasure_pos_of_gt_four hk))
  constructor
  · intro h0
    apply hm
    rw [hr, h0]
    simp
  · intro h0
    apply hm
    rw [hr, h0]
    simp

private lemma newform_add_one (E : WeierstrassCurve ℚ) (c : ℚ) (t : ℝ) :
    newform E (((c + 1 : ℚ) : ℂ) + (t : ℂ) * Complex.I) =
      newform E ((c : ℂ) + (t : ℂ) * Complex.I) := by
  unfold newform
  congr 1
  ext n
  congr 1
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (((c + 1 : ℚ) : ℂ) + (t : ℂ) * Complex.I) =
      2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I) +
        (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

private lemma newform_conj_neg_real (E : WeierstrassCurve ℚ) (c : ℚ) (t : ℝ) :
    newform E (((-c : ℚ) : ℂ) + (t : ℂ) * Complex.I) =
      starRingEnd ℂ (newform E ((c : ℂ) + (t : ℂ) * Complex.I)) := by
  unfold newform
  rw [Complex.conj_tsum]
  congr 1
  ext n
  rw [map_mul, map_intCast, ← Complex.exp_conj]
  congr 2
  simp only [map_mul, map_add, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_natCast, Rat.cast_neg]
  have hc : starRingEnd ℂ (c : ℂ) = (c : ℂ) := by
    rw [← Complex.ofReal_ratCast, Complex.conj_ofReal]
  rw [hc]
  ring

private lemma integralFromInfinity_add_one (E : WeierstrassCurve ℚ) (c : ℚ) :
    integralFromInfinity (newform E) (c + 1) = integralFromInfinity (newform E) c := by
  unfold integralFromInfinity
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [newform_add_one]

private lemma integralFromInfinity_neg (E : WeierstrassCurve ℚ) (c : ℚ) :
    integralFromInfinity (newform E) (-c) =
      -starRingEnd ℂ (integralFromInfinity (newform E) c) := by
  unfold integralFromInfinity
  rw [map_neg, neg_neg, ← integral_conj]
  have hfun : (fun t : ℝ => newform E (((-c : ℚ) : ℂ) + (t : ℂ) * Complex.I) * Complex.I) =
      fun t : ℝ => -(starRingEnd ℂ (newform E ((c : ℂ) + (t : ℂ) * Complex.I) * Complex.I)) := by
    ext t
    rw [newform_conj_neg_real, map_mul, Complex.conj_I]
    ring
  rw [hfun, integral_neg, neg_neg]

private lemma modularSymbol_add_one (E : WeierstrassCurve ℚ) (Ω : ℝ) (c : ℚ) :
    modularSymbol E Ω (c + 1) = modularSymbol E Ω c := by
  unfold modularSymbol
  rw [integralFromInfinity_add_one]

private lemma modularSymbol_neg (E : WeierstrassCurve ℚ) (Ω : ℝ) (c : ℚ) :
    modularSymbol E Ω (-c) = -modularSymbol E Ω c := by
  unfold modularSymbol
  rw [integralFromInfinity_neg]
  have hconj : 2 * (Real.pi : ℂ) * Complex.I * (-starRingEnd ℂ (integralFromInfinity (newform E) c)) =
      starRingEnd ℂ (2 * (Real.pi : ℂ) * Complex.I * integralFromInfinity (newform E) c) := by
    simp [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  rw [hconj, Complex.conj_im]
  ring

private lemma modularSymbol_zero (E : WeierstrassCurve ℚ) (Ω : ℝ) :
    modularSymbol E Ω 0 = 0 := by
  have h := modularSymbol_neg E Ω 0
  rw [neg_zero] at h
  linarith

private lemma modularSymbol_one_sub (E : WeierstrassCurve ℚ) (Ω : ℝ) (c : ℚ) :
    modularSymbol E Ω (1 - c) = -modularSymbol E Ω c := by
  have h1 : (1 - c : ℚ) = -c + 1 := by ring
  rw [h1, modularSymbol_add_one, modularSymbol_neg]

private lemma modularSymbol_sub_div (E : WeierstrassCurve ℚ) (Ω : ℝ) {p a : ℕ}
    (hp : 0 < p) (ha : a ≤ p) :
    modularSymbol E Ω (((p - a : ℕ) : ℚ) / p) = -modularSymbol E Ω ((a : ℚ) / p) := by
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hp)
  have hdiv : (((p - a : ℕ) : ℚ) / p) = 1 - (a : ℚ) / p := by
    rw [Nat.cast_sub ha, sub_div, div_self hpq]
  rw [hdiv, modularSymbol_one_sub]

private def sExtend (p : ℕ) (s : ℕ → ℚ) (a : ℕ) : ℚ :=
  if a ≤ (p - 1) / 2 then s a else -s (p - a)

private lemma sExtend_spec {k p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) {Ω : ℝ} {s : ℕ → ℚ}
    (hs : ∀ a ∈ Finset.Icc 1 ((p - 1) / 2),
      (s a : ℝ) = modularSymbol (E k) Ω ((a : ℚ) / p) ∧ ¬ p ∣ (s a).den) :
    ∀ a ∈ Finset.Icc 1 (p - 1),
      (sExtend p s a : ℝ) = modularSymbol (E k) Ω ((a : ℚ) / p) ∧ ¬ p ∣ (sExtend p s a).den := by
  have hp_odd : p % 2 = 1 := by
    rcases (Fact.out : p.Prime).eq_two_or_odd with rfl | hodd'
    · omega
    · exact hodd'
  intro a ha
  rw [Finset.mem_Icc] at ha
  unfold sExtend
  split_ifs with hle
  · exact hs a (Finset.mem_Icc.mpr ⟨ha.1, hle⟩)
  · have hpa_mem : p - a ∈ Finset.Icc 1 ((p - 1) / 2) := by
      rw [Finset.mem_Icc]
      omega
    obtain ⟨hval, hden⟩ := hs (p - a) hpa_mem
    constructor
    · rw [Rat.cast_neg, hval, modularSymbol_sub_div (E k) Ω (by omega) (by omega), neg_neg]
    · simpa [Rat.neg_den] using hden

private lemma half_Icc_disjoint (p : ℕ) (hp : 5 ≤ p) (hp_odd : p % 2 = 1) :
    Finset.Icc 1 (p - 1) =
      Finset.Icc 1 ((p - 1) / 2) ∪
        (Finset.Icc 1 ((p - 1) / 2)).image (fun a => p - a) := by
  ext x
  simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_image]
  constructor
  · intro hx
    by_cases hle : x ≤ (p - 1) / 2
    · left; exact ⟨hx.1, hle⟩
    · right
      refine ⟨p - x, ⟨?_, ?_⟩, ?_⟩ <;> omega
  · rintro (⟨h1, h2⟩ | ⟨a, ⟨ha1, ha2⟩, rfl⟩) <;> omega

private lemma symbolSum_eq_two_mul_half {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {s : ℕ → ℚ} (hodd : ∀ a ∈ Finset.Icc 1 ((p - 1) / 2), s (p - a) = -s a) :
    symbolSum p s =
      2 * ∑ a ∈ Finset.Icc 1 ((p - 1) / 2), (a : ZMod p)⁻¹ * (s a : ZMod p) := by
  have hp_odd : p % 2 = 1 := by
    rcases (Fact.out : p.Prime).eq_two_or_odd with rfl | hodd'
    · omega
    · exact hodd'
  unfold symbolSum
  rw [half_Icc_disjoint p hp5 hp_odd, Finset.sum_union]
  · have himg : ∑ a ∈ (Finset.Icc 1 ((p - 1) / 2)).image (fun a => p - a),
        (a : ZMod p)⁻¹ * (s a : ZMod p) =
        ∑ a ∈ Finset.Icc 1 ((p - 1) / 2), (a : ZMod p)⁻¹ * (s a : ZMod p) := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun a ha => ?_
        have ha_bounds := Finset.mem_Icc.mp ha
        have hsub : ((p - a : ℕ) : ZMod p) = -(a : ZMod p) := by
          rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
        rw [hsub, hodd a ha, Rat.cast_neg, inv_neg, neg_mul_neg]
      · intro a ha b hb hab
        dsimp only at hab
        have ha' := Finset.mem_Icc.mp ha
        have hb' := Finset.mem_Icc.mp hb
        omega
    rw [himg, two_mul]
  · rw [Finset.disjoint_left]
    intro x hx hxi
    rw [Finset.mem_Icc] at hx
    rw [Finset.mem_image] at hxi
    rcases hxi with ⟨a, ha, rfl⟩
    rw [Finset.mem_Icc] at ha
    omega

private lemma symbolSum_of_modularSymbol_eq_two_mul_half {k p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {Ω : ℝ} {s : ℕ → ℚ}
    (hs : ∀ a ∈ Finset.Icc 1 (p - 1), (s a : ℝ) = modularSymbol (E k) Ω ((a : ℚ) / p)) :
    symbolSum p s =
      2 * ∑ a ∈ Finset.Icc 1 ((p - 1) / 2), (a : ZMod p)⁻¹ * (s a : ZMod p) := by
  refine symbolSum_eq_two_mul_half hp5 fun a ha => ?_
  have ha' := Finset.mem_Icc.mp ha
  have hpa : p - a ∈ Finset.Icc 1 (p - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have ha_full : a ∈ Finset.Icc 1 (p - 1) := Finset.mem_Icc.mpr ⟨ha'.1, by omega⟩
  apply Rat.cast_injective (α := ℝ)
  rw [Rat.cast_neg, hs (p - a) hpa, hs a ha_full,
    modularSymbol_sub_div (E k) Ω (by omega) (by omega)]

private lemma two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  omega

private lemma two_mul_inv_zmod {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 :=
  mul_inv_cancel₀ (two_ne_zero_zmod hp5)

end Helpers

def H1 : Prop :=
  ∀ k : ℕ, 0 < k → k ≠ 4 →
  ∀ W : WeierstrassCurve ℤ, IsGlobalMinimalModel W (E k) →
  ∀ Λ : PeriodPair, IsNeronPeriodLattice W Λ →
  ∀ Ω : ℝ, IsMinusPeriod Λ Ω →
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ¬ (p : ℤ) ∣ W.Δ → ¬ p ∣ k →
    ∀ a ∈ Finset.Icc 1 ((p - 1) / 2),
      ∃ q : ℚ, (q : ℝ) = modularSymbol (E k) Ω ((a : ℚ) / p) ∧ ¬ p ∣ q.den

def H2 : Prop :=
  ∀ k : ℕ, 0 < k → k ≠ 4 → (k ≤ 3 ∨ 16 ∣ k) →
  ∀ W : WeierstrassCurve ℤ, IsGlobalMinimalModel W (E k) →
  ∀ Λ : PeriodPair, IsNeronPeriodLattice W Λ →
  ∀ Ω : ℝ, IsMinusPeriod Λ Ω →
  ∀ L : ℂ → ℂ, IsEntireLFunction (E k) L →
  ∀ r : ℚ, (mahlerMeasure k : ℂ) = r * deriv L 0 →
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ¬ (p : ℤ) ∣ W.Δ → ¬ p ∣ k →
  ∀ s : ℕ → ℚ,
    (∀ a ∈ Finset.Icc 1 ((p - 1) / 2),
      (s a : ℝ) = modularSymbol (E k) Ω ((a : ℚ) / p) ∧ ¬ p ∣ (s a).den) →
    4 * (r.num : ZMod p) *
        (∑ a ∈ Finset.Icc 1 ((p - 1) / 2), (a : ZMod p)⁻¹ * (s a : ZMod p)) =
      (r.den : ZMod p) * k * truncatedMahler k p

def H3 : Prop :=
  ∀ k : ℕ, 4 < k → ¬ 16 ∣ k →
  ∀ W : WeierstrassCurve ℤ, IsGlobalMinimalModel W (E k) →
  ∀ Λ : PeriodPair, IsNeronPeriodLattice W Λ →
  ∀ Ω : ℝ, IsMinusPeriod Λ Ω →
  ∀ L : ℂ → ℂ, IsEntireLFunction (E k) L →
  ∀ r : ℚ, r ≠ 0 → deriv L 0 ≠ 0 → (mahlerMeasure k : ℂ) = r * deriv L 0 →
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ¬ (p : ℤ) ∣ W.Δ → ¬ p ∣ k →
  ∀ s : ℕ → ℚ,
    (∀ a ∈ Finset.Icc 1 ((p - 1) / 2),
      (s a : ℝ) = modularSymbol (E k) Ω ((a : ℚ) / p) ∧ ¬ p ∣ (s a).den) →
    2 * (r.num : ZMod p) *
        (∑ a ∈ Finset.Icc 1 ((p - 1) / 2), (a : ZMod p)⁻¹ * (s a : ZMod p)) =
      (r.den : ZMod p) * k * truncatedMahler k p

theorem main : H1 → H2 → H3 → type_of% @OMA.S_boyd_mahler_rational_multiplier_congruence.main := by
  intro h1 h2 h3 k hk hk4 W hW Λ hΛ Ω hΩ L hL r hr p _ hp5 hpΔ hpk
  have hhalf_exists := h1 k hk hk4 W hW Λ hΛ Ω hΩ p hp5 hpΔ hpk
  let s : ℕ → ℚ := fun a =>
    if ha : a ∈ Finset.Icc 1 ((p - 1) / 2) then Classical.choose (hhalf_exists a ha) else 0
  have hs : ∀ a ∈ Finset.Icc 1 ((p - 1) / 2),
      (s a : ℝ) = modularSymbol (E k) Ω ((a : ℚ) / p) ∧ ¬ p ∣ (s a).den := by
    intro a ha
    simp only [s, dif_pos ha]
    exact Classical.choose_spec (hhalf_exists a ha)
  refine ⟨sExtend p s, sExtend_spec hp5 hs, ?_⟩
  have hsum : symbolSum p (sExtend p s) =
      2 * ∑ a ∈ Finset.Icc 1 ((p - 1) / 2), (a : ZMod p)⁻¹ * (s a : ZMod p) := by
    have h1 := symbolSum_eq_two_mul_half (s := sExtend p s) hp5 fun a ha => by
      have ha' := Finset.mem_Icc.mp ha
      have hnot : ¬ p - a ≤ (p - 1) / 2 := by omega
      have hpa : p - (p - a) = a := by omega
      simp [sExtend, ha'.2, hnot, hpa]
    rw [h1]
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' := Finset.mem_Icc.mp ha
    simp [sExtend, ha'.2]
  rw [hsum]
  by_cases hcase : k ≤ 3 ∨ 16 ∣ k
  · have hcong := h2 k hk hk4 hcase W hW Λ hΛ Ω hΩ L hL r hr p hp5 hpΔ hpk s hs
    have hpf : periodFactor k p = 2⁻¹ := if_pos hcase
    rw [hpf]
    have hmul : (2 : ZMod p) * ((r.num : ZMod p) *
        (2 * ∑ a ∈ Finset.Icc 1 ((p - 1) / 2), (a : ZMod p)⁻¹ * (s a : ZMod p))) =
        (2 : ZMod p) * ((r.den : ZMod p) * (2 : ZMod p)⁻¹ * (k : ZMod p) * truncatedMahler k p) := by
      have hlhs : (2 : ZMod p) * ((r.num : ZMod p) *
          (2 * ∑ a ∈ Finset.Icc 1 ((p - 1) / 2), (a : ZMod p)⁻¹ * (s a : ZMod p))) =
          4 * (r.num : ZMod p) *
            (∑ a ∈ Finset.Icc 1 ((p - 1) / 2), (a : ZMod p)⁻¹ * (s a : ZMod p)) := by
        ring
      have hrhs : (2 : ZMod p) * ((r.den : ZMod p) * (2 : ZMod p)⁻¹ * (k : ZMod p) * truncatedMahler k p) =
          (r.den : ZMod p) * (k : ZMod p) * truncatedMahler k p := by
        calc (2 : ZMod p) * ((r.den : ZMod p) * (2 : ZMod p)⁻¹ * (k : ZMod p) * truncatedMahler k p)
            = ((2 : ZMod p) * (2 : ZMod p)⁻¹) * ((r.den : ZMod p) * (k : ZMod p) * truncatedMahler k p) := by
              ring
          _ = 1 * ((r.den : ZMod p) * (k : ZMod p) * truncatedMahler k p) := by
              rw [two_mul_inv_zmod hp5]
          _ = (r.den : ZMod p) * (k : ZMod p) * truncatedMahler k p := one_mul _
      rw [hlhs, hrhs]
      exact hcong
    exact mul_left_cancel₀ (two_ne_zero_zmod hp5) hmul
  · have hgt4 : 4 < k := by omega
    have hndvd : ¬ 16 ∣ k := fun h => hcase (Or.inr h)
    obtain ⟨hr_ne, hdL_ne⟩ := multiplier_ne_zero_of_gt_four hgt4 hr
    have hcong := h3 k hgt4 hndvd W hW Λ hΛ Ω hΩ L hL r hr_ne hdL_ne hr p hp5 hpΔ hpk s hs
    have hpf : periodFactor k p = 1 := if_neg hcase
    rw [hpf]
    calc (r.num : ZMod p) * (2 * ∑ a ∈ Finset.Icc 1 ((p - 1) / 2), (a : ZMod p)⁻¹ * (s a : ZMod p))
        = 2 * (r.num : ZMod p) * ∑ a ∈ Finset.Icc 1 ((p - 1) / 2), (a : ZMod p)⁻¹ * (s a : ZMod p) := by
          ring
      _ = (r.den : ZMod p) * (k : ZMod p) * truncatedMahler k p := hcong
      _ = (r.den : ZMod p) * 1 * (k : ZMod p) * truncatedMahler k p := by ring

private theorem main_implies_H2
    (hmain : type_of% @OMA.S_boyd_mahler_rational_multiplier_congruence.main) : H2 := by
  intro k hk hk4 hcase W hW Λ hΛ Ω hΩ L hL r hr p _ hp5 hpΔ hpk s hs
  obtain ⟨s', hs', hcong⟩ := hmain k hk hk4 W hW Λ hΛ Ω hΩ L hL r hr p hp5 hpΔ hpk
  have hsum : symbolSum p s' =
      2 * ∑ a ∈ Finset.Icc 1 ((p - 1) / 2), (a : ZMod p)⁻¹ * (s a : ZMod p) := by
    rw [symbolSum_of_modularSymbol_eq_two_mul_half hp5 (fun a ha => (hs' a ha).1)]
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha_full : a ∈ Finset.Icc 1 (p - 1) := by
      have ha' := Finset.mem_Icc.mp ha
      exact Finset.mem_Icc.mpr ⟨ha'.1, by omega⟩
    have heq : s' a = s a := Rat.cast_injective (α := ℝ) ((hs' a ha_full).1.trans (hs a ha).1.symm)
    rw [heq]
  have hpf : periodFactor k p = 2⁻¹ := if_pos hcase
  rw [hsum, hpf] at hcong
  have hmul := congrArg (fun x : ZMod p => (2 : ZMod p) * x) hcong
  have hlhs : (2 : ZMod p) * ((r.num : ZMod p) *
      (2 * ∑ a ∈ Finset.Icc 1 ((p - 1) / 2), (a : ZMod p)⁻¹ * (s a : ZMod p))) =
      4 * (r.num : ZMod p) *
        (∑ a ∈ Finset.Icc 1 ((p - 1) / 2), (a : ZMod p)⁻¹ * (s a : ZMod p)) := by
    ring
  have hrhs : (2 : ZMod p) * ((r.den : ZMod p) * (2 : ZMod p)⁻¹ * (k : ZMod p) * truncatedMahler k p) =
      (r.den : ZMod p) * (k : ZMod p) * truncatedMahler k p := by
    calc (2 : ZMod p) * ((r.den : ZMod p) * (2 : ZMod p)⁻¹ * (k : ZMod p) * truncatedMahler k p)
        = ((2 : ZMod p) * (2 : ZMod p)⁻¹) * ((r.den : ZMod p) * (k : ZMod p) * truncatedMahler k p) := by
          ring
      _ = 1 * ((r.den : ZMod p) * (k : ZMod p) * truncatedMahler k p) := by
          rw [two_mul_inv_zmod hp5]
      _ = (r.den : ZMod p) * (k : ZMod p) * truncatedMahler k p := one_mul _
  rw [← hlhs, ← hrhs]
  exact hmul

private theorem main_implies_H3
    (hmain : type_of% @OMA.S_boyd_mahler_rational_multiplier_congruence.main) : H3 := by
  intro k hgt4 hndvd W hW Λ hΛ Ω hΩ L hL r _ _ hr p _ hp5 hpΔ hpk s hs
  obtain ⟨s', hs', hcong⟩ := hmain k (by omega) (by omega) W hW Λ hΛ Ω hΩ L hL r hr p hp5 hpΔ hpk
  have hsum : symbolSum p s' =
      2 * ∑ a ∈ Finset.Icc 1 ((p - 1) / 2), (a : ZMod p)⁻¹ * (s a : ZMod p) := by
    rw [symbolSum_of_modularSymbol_eq_two_mul_half hp5 (fun a ha => (hs' a ha).1)]
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha_full : a ∈ Finset.Icc 1 (p - 1) := by
      have ha' := Finset.mem_Icc.mp ha
      exact Finset.mem_Icc.mpr ⟨ha'.1, by omega⟩
    have heq : s' a = s a := Rat.cast_injective (α := ℝ) ((hs' a ha_full).1.trans (hs a ha).1.symm)
    rw [heq]
  have hnot : ¬ (k ≤ 3 ∨ 16 ∣ k) := by
    rintro (h3 | h16)
    · omega
    · exact hndvd h16
  rw [hsum] at hcong
  have hpf : periodFactor k p = 1 := if_neg hnot
  rw [hpf] at hcong
  calc 2 * (r.num : ZMod p) * ∑ a ∈ Finset.Icc 1 ((p - 1) / 2), (a : ZMod p)⁻¹ * (s a : ZMod p)
      = (r.num : ZMod p) * (2 * ∑ a ∈ Finset.Icc 1 ((p - 1) / 2), (a : ZMod p)⁻¹ * (s a : ZMod p)) := by
        ring
    _ = (r.den : ZMod p) * 1 * (k : ZMod p) * truncatedMahler k p := hcong
    _ = (r.den : ZMod p) * (k : ZMod p) * truncatedMahler k p := by ring

end OMA.R_boyd_mahler_rational_multiplier_congruence_R1
