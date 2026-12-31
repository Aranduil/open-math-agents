import OMAReductions.R_finance_berry_two_armed_bandit_R3_H2_R1
import Mathlib

-- Credit: @CainMinami
-- Uses the exchange identity, monotonicity, one-failure bound and finite-range theorem
-- from R3 (@JasonZhu314, after @TommyMaHaoKun), and extends R3.H2.R1 (@Magicalliuning).
-- This unconditionally proves Berry's equal-mean inequality in four regimes inside R3.H2.R1.H2:
--   1. finite_range_5: a + b + (k + 1) <= c + d + 5 (all 6-pull horizons k = 4 and an extra unit of slack for every k),
--   2. opponent-mean high-p bound: ((k : R) - 2) * d < 2 * (c + d),
--   3. concentration-gap high-p bound: ((k : R) + (a + b) - (c + d)) * d <= 2 * c,
--   4. factor-of-3 high-p bound: ((k : R) + 1) * d <= 3 * (c + d) and ((k : R) + (a + b) - (c + d) - 2) * d <= 2 * (c + d).
namespace OMA.R_finance_berry_two_armed_bandit_R3_H2_R1_H2_R1

open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3
  (exchange symmetric_exchange monotone_gap swap_gap avg_le between_means
   equal_actions lost_one finite_range)

private lemma gap_zero (a b c d : ℝ) :
    pullFirst 0 a b c d - pullSecond 0 a b c d = a / (a + b) - c / (c + d) := by
  simp [pullFirst, pullSecond, value]

private lemma compl_prob_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    1 - x / (x + y) = y / (x + y) := by
  have hxy : x + y ≠ 0 := by linarith
  field_simp
  ring

/-- Two-horizon single-failure dominance at equal prior means when the second arm
has at most two units more prior mass than the unfailed first arm. -/
private lemma lost_two_close_eq (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : a / (a + b) = c / (c + d))
    (hs1 : a + b + 1 < c + d) (hs2 : c + d ≤ a + b + 2) :
    pullFirst 2 a (b + 1) c d - pullSecond 2 a (b + 1) c d ≤ 0 := by
  have hab : 0 < a + b := by linarith
  have hcd : 0 < c + d := by linarith
  have hcross : a * (c + d) = c * (a + b) := (div_eq_div_iff hab.ne' hcd.ne').mp he
  have hfail : pullFirst 1 a (b + 1 + 1) c d - pullSecond 1 a (b + 1 + 1) c d ≤ 0 := by
    apply lost_one a (b + 1) c d ha (by linarith) hc hd
    exact (div_le_div_of_nonneg_left ha.le hab (by linarith)).trans he.le
  rw [show (2 : ℕ) = 1 + 1 from rfl, exchange 1 a (b + 1) c d (by linarith) hcd]
  dsimp only
  rw [max_eq_right hfail, mul_zero, add_zero]
  by_cases hhalf : b ≤ a
  · have hsucc_mean : (a + 1) / (a + 1 + (b + 1)) ≤ c / (c + d) := by
      rw [← he, div_le_div_iff₀ (by linarith) hab]
      nlinarith
    have hsucc_fr := finite_range 1 c d (a + 1) (b + 1) hc hd (by linarith) (by linarith)
      (by linarith) hsucc_mean (by push_cast; linarith)
    have hsucc : pullFirst 1 (a + 1) (b + 1) c d - pullSecond 1 (a + 1) (b + 1) c d ≤ 0 := by
      rw [swap_gap 1 (a + 1) (b + 1) c d]
      linarith
    rw [max_eq_right hsucc, mul_zero]
    have hneg : 0 ≤ c / (c + d) * max (-(pullFirst 1 a (b + 1) (c + 1) d - pullSecond 1 a (b + 1) (c + 1) d)) 0 +
        d / (c + d) * max (-(pullFirst 1 a (b + 1) c (d + 1) - pullSecond 1 a (b + 1) c (d + 1))) 0 := by
      positivity
    linarith
  · have hhalf : a < b := lt_of_not_ge hhalf
    have hdrop_d : 0 ≤ d / (c + d) *
        max (-(pullFirst 1 a (b + 1) c (d + 1) - pullSecond 1 a (b + 1) c (d + 1))) 0 := by
      positivity
    have hstep_ex :
        a / (a + (b + 1)) * max (pullFirst 1 (a + 1) (b + 1) c d - pullSecond 1 (a + 1) (b + 1) c d) 0 -
        (c / (c + d) * max (-(pullFirst 1 a (b + 1) (c + 1) d - pullSecond 1 a (b + 1) (c + 1) d)) 0 +
         d / (c + d) * max (-(pullFirst 1 a (b + 1) c (d + 1) - pullSecond 1 a (b + 1) c (d + 1))) 0) ≤
        a / (a + (b + 1)) * max (pullFirst 1 (a + 1) (b + 1) c d - pullSecond 1 (a + 1) (b + 1) c d) 0 -
        c / (c + d) * (-(pullFirst 1 a (b + 1) (c + 1) d - pullSecond 1 a (b + 1) (c + 1) d)) := by
      have hmax_ge := le_max_left
        (-(pullFirst 1 a (b + 1) (c + 1) d - pullSecond 1 a (b + 1) (c + 1) d)) 0
      have hc0 : 0 ≤ c / (c + d) := by positivity
      nlinarith
    refine hstep_ex.trans ?_
    have hp1_eq : a / (a + (b + 1)) = c / (c + d) * ((a + b) / (a + b + 1)) := by
      rw [← he]
      have h1 : a + (b + 1) = a + b + 1 := by ring
      rw [h1]
      field_simp
    -- Lower bound on -(g_1(a, b+1, c+1, d))
    have hng1_eq :
        -(pullFirst 1 a (b + 1) (c + 1) d - pullSecond 1 a (b + 1) (c + 1) d) =
          ((c + 1) / (c + d + 1) - a / (a + b + 1)) -
            a / (a + b + 1) * max ((a + 1) / (a + b + 2) - (c + 1) / (c + d + 1)) 0 := by
      rw [exchange 0 a (b + 1) (c + 1) d (by linarith) (by linarith)]
      dsimp only
      simp only [gap_zero]
      have ha2 : a / (a + (b + 1 + 1)) - (c + 1) / (c + 1 + d) ≤ 0 := by
        rw [sub_nonpos, div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      have hc1 : 0 ≤ -(a / (a + (b + 1)) - (c + 1) / (c + 1 + (d + 1))) := by
        rw [neg_sub, sub_nonneg, div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      have hc2 : 0 ≤ -(a / (a + (b + 1)) - (c + 1 + 1) / (c + 1 + 1 + d)) := by
        rw [neg_sub, sub_nonneg, div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      rw [max_eq_right ha2, max_eq_left hc1, max_eq_left hc2, mul_zero, add_zero]
      have hmart_c :
          (c + 1) / (c + 1 + d) * (-(a / (a + (b + 1)) - (c + 1 + 1) / (c + 1 + 1 + d))) +
          d / (c + 1 + d) * (-(a / (a + (b + 1)) - (c + 1) / (c + 1 + (d + 1)))) =
          (c + 1) / (c + d + 1) - a / (a + b + 1) := by
        have h1 : c + 1 + d = c + d + 1 := by ring
        have h2 : c + 1 + 1 + d = c + d + 2 := by ring
        have h3 : c + 1 + (d + 1) = c + d + 2 := by ring
        have h4 : a + (b + 1) = a + b + 1 := by ring
        rw [h1, h2, h3, h4]
        field_simp
        ring
      rw [hmart_c, show a + (b + 1) = a + b + 1 by ring,
        show a + 1 + (b + 1) = a + b + 2 by ring,
        show c + 1 + d = c + d + 1 by ring]
      ring
    -- Monotonicity in (c+1)/(c+d+1) >= (a*(a+b+3)+b)/((a+b)*(a+b+3))
    set p2m := (a * (a + b + 3) + b) / ((a + b) * (a + b + 3))
    have hp2_ge : p2m ≤ (c + 1) / (c + d + 1) := by
      dsimp only [p2m]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hbd : b * (c + d) = d * (a + b) := by nlinarith
      nlinarith
    have hng1_lb :
        (p2m - a / (a + b + 1)) - a / (a + b + 1) * max ((a + 1) / (a + b + 2) - p2m) 0 ≤
          -(pullFirst 1 a (b + 1) (c + 1) d - pullSecond 1 a (b + 1) (c + 1) d) := by
      rw [hng1_eq]
      have hmax_le : max ((a + 1) / (a + b + 2) - (c + 1) / (c + d + 1)) 0 ≤
          max ((a + 1) / (a + b + 2) - p2m) 0 :=
        max_le_max_right 0 (by linarith)
      have ha1pos : 0 ≤ a / (a + b + 1) := by positivity
      nlinarith
    -- Upper bound on g_1(a+1, b+1, c, d)
    have hg1_ub :
        pullFirst 1 (a + 1) (b + 1) c d - pullSecond 1 (a + 1) (b + 1) c d ≤
          (a + 1) / (a + b + 2) * ((a + 2) / (a + b + 3) - a / (a + b)) +
          (b + 1) / (a + b + 2) * max ((a + 1) / (a + b + 3) - a / (a + b)) 0 := by
      rw [exchange 0 (a + 1) (b + 1) c d (by linarith) hcd]
      dsimp only
      simp only [gap_zero, ← he]
      have hpos_a2 : 0 ≤ (a + 1 + 1) / (a + 1 + 1 + (b + 1)) - a / (a + b) := by
        rw [sub_nonneg, div_le_div_iff₀ hab (by linarith)]
        nlinarith
      rw [max_eq_left hpos_a2,
        show a + 1 + (b + 1) = a + b + 2 by ring,
        show a + 1 + 1 = a + 2 by ring,
        show a + 2 + (b + 1) = a + b + 3 by ring,
        show a + 1 + (b + 1 + 1) = a + b + 3 by ring]
      exact sub_le_self _ (by positivity)
    -- Reduce to showing ((a+b)/(a+b+1)) * U <= (p2m - a/(a+b+1)) - a/(a+b+1) * max((a+1)/(a+b+2) - p2m, 0)
    set U := (a + 1) / (a + b + 2) * ((a + 2) / (a + b + 3) - a / (a + b)) +
      (b + 1) / (a + b + 2) * max ((a + 1) / (a + b + 3) - a / (a + b)) 0
    have hU_nn : 0 ≤ U := by
      dsimp only [U]
      have h1 : 0 ≤ (a + 2) / (a + b + 3) - a / (a + b) := by
        rw [sub_nonneg, div_le_div_iff₀ hab (by linarith)]
        nlinarith
      have h2 : 0 ≤ max ((a + 1) / (a + b + 3) - a / (a + b)) 0 := le_max_right _ _
      positivity
    have hmax_g1 : max (pullFirst 1 (a + 1) (b + 1) c d - pullSecond 1 (a + 1) (b + 1) c d) 0 ≤ U :=
      max_le hg1_ub hU_nn
    suffices hcore :
        (a + b) / (a + b + 1) * U ≤
          (p2m - a / (a + b + 1)) - a / (a + b + 1) * max ((a + 1) / (a + b + 2) - p2m) 0 by
      rw [hp1_eq]
      have hc0 : 0 ≤ c / (c + d) := by positivity
      have ha0 : 0 ≤ (a + b) / (a + b + 1) := by positivity
      have hstep1 :
          (a + b) / (a + b + 1) *
            max (pullFirst 1 (a + 1) (b + 1) c d - pullSecond 1 (a + 1) (b + 1) c d) 0 ≤
          (a + b) / (a + b + 1) * U :=
        mul_le_mul_of_nonneg_left hmax_g1 ha0
      have hstep2 := mul_le_mul_of_nonneg_left (hstep1.trans (hcore.trans hng1_lb)) hc0
      rw [← mul_assoc] at hstep2
      linarith
    have hden : 0 < (a + b) * (a + b + 1) * (a + b + 2) * (a + b + 3) := by positivity
    -- Split on the two max terms: 2*a <= b vs b < 2*a, and (a+1)/(a+b+2) <= p2m vs >
    rcases le_or_gt (a / (a + b)) ((a + 1) / (a + b + 3)) with hA | hB
    · have hU_eq : U = (b - a) / ((a + b) * (a + b + 2)) := by
        dsimp only [U]
        rw [max_eq_left (sub_nonneg.mpr hA)]
        field_simp
        ring
      rw [hU_eq]
      rcases le_or_gt ((a + 1) / (a + b + 2)) p2m with hm0 | hm1
      · rw [max_eq_right (sub_nonpos.mpr hm0), mul_zero, sub_zero]
        dsimp only [p2m]
        have hdiff :
            ((a * (a + b + 3) + b) / ((a + b) * (a + b + 3)) - a / (a + b + 1)) -
              (a + b) / (a + b + 1) * ((b - a) / ((a + b) * (a + b + 2))) =
            (2 * a ^ 3 + 4 * a ^ 2 * b + 2 * a * b ^ 2 + 8 * a ^ 2 + 8 * a * b + 6 * a + 2 * b) /
              ((a + b) * (a + b + 1) * (a + b + 2) * (a + b + 3)) := by
          field_simp
          ring
        have hnn : 0 ≤ (2 * a ^ 3 + 4 * a ^ 2 * b + 2 * a * b ^ 2 + 8 * a ^ 2 + 8 * a * b + 6 * a + 2 * b) /
            ((a + b) * (a + b + 1) * (a + b + 2) * (a + b + 3)) := by positivity
        linarith
      · rw [max_eq_left (sub_nonneg.mpr hm1.le)]
        dsimp only [p2m]
        have hdiff :
            ((a * (a + b + 3) + b) / ((a + b) * (a + b + 3)) - a / (a + b + 1) -
              a / (a + b + 1) * ((a + 1) / (a + b + 2) - (a * (a + b + 3) + b) / ((a + b) * (a + b + 3)))) -
              (a + b) / (a + b + 1) * ((b - a) / ((a + b) * (a + b + 2))) =
            (3 * a ^ 3 + 5 * a ^ 2 * b + 2 * a * b ^ 2 + 11 * a ^ 2 + 7 * a * b + 6 * a + 2 * b) /
              ((a + b) * (a + b + 1) * (a + b + 2) * (a + b + 3)) := by
          field_simp
          ring
        have hnn : 0 ≤ (3 * a ^ 3 + 5 * a ^ 2 * b + 2 * a * b ^ 2 + 11 * a ^ 2 + 7 * a * b + 6 * a + 2 * b) /
            ((a + b) * (a + b + 1) * (a + b + 2) * (a + b + 3)) := by positivity
        linarith
    · have hU_eq : U = (a + 1) / (a + b + 2) * ((2 * b - a) / ((a + b) * (a + b + 3))) := by
        dsimp only [U]
        rw [max_eq_right (sub_nonpos.mpr hB.le), mul_zero, add_zero]
        field_simp
        ring
      rw [hU_eq]
      rcases le_or_gt ((a + 1) / (a + b + 2)) p2m with hm0 | hm1
      · rw [max_eq_right (sub_nonpos.mpr hm0), mul_zero, sub_zero]
        dsimp only [p2m]
        have hdiff :
            ((a * (a + b + 3) + b) / ((a + b) * (a + b + 3)) - a / (a + b + 1)) -
              (a + b) / (a + b + 1) * ((a + 1) / (a + b + 2) * ((2 * b - a) / ((a + b) * (a + b + 3)))) =
            (2 * a ^ 3 + 2 * a ^ 2 * b + a * b ^ 2 + b ^ 3 + 6 * a ^ 2 + 7 * a * b + b ^ 2 + 6 * a + 2 * b) /
              ((a + b) * (a + b + 1) * (a + b + 2) * (a + b + 3)) := by
          field_simp
          ring
        have hnn : 0 ≤ (2 * a ^ 3 + 2 * a ^ 2 * b + a * b ^ 2 + b ^ 3 + 6 * a ^ 2 + 7 * a * b + b ^ 2 + 6 * a + 2 * b) /
            ((a + b) * (a + b + 1) * (a + b + 2) * (a + b + 3)) := by positivity
        linarith
      · rw [max_eq_left (sub_nonneg.mpr hm1.le)]
        dsimp only [p2m]
        have hdiff :
            ((a * (a + b + 3) + b) / ((a + b) * (a + b + 3)) - a / (a + b + 1) -
              a / (a + b + 1) * ((a + 1) / (a + b + 2) - (a * (a + b + 3) + b) / ((a + b) * (a + b + 3)))) -
              (a + b) / (a + b + 1) * ((a + 1) / (a + b + 2) * ((2 * b - a) / ((a + b) * (a + b + 3)))) =
            (3 * a ^ 3 + 3 * a ^ 2 * b + a * b ^ 2 + b ^ 3 + 9 * a ^ 2 + 6 * a * b + b ^ 2 + 6 * a + 2 * b) /
              ((a + b) * (a + b + 1) * (a + b + 2) * (a + b + 3)) := by
          field_simp
          ring
        have hnn : 0 ≤ (3 * a ^ 3 + 3 * a ^ 2 * b + a * b ^ 2 + b ^ 3 + 9 * a ^ 2 + 6 * a * b + b ^ 2 + 6 * a + 2 * b) /
            ((a + b) * (a + b + 1) * (a + b + 2) * (a + b + 3)) := by positivity
        linarith

/-- Two-horizon single-failure dominance whenever the opponent has at least the
prior mean and at most two units more prior mass than the unfailed arm. -/
private lemma lost_two_close (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hm : a / (a + b) ≤ c / (c + d)) (hs : c + d ≤ a + b + 2) :
    pullFirst 2 a (b + 1) c d - pullSecond 2 a (b + 1) c d ≤ 0 := by
  rcases le_or_gt (c + d) (a + b + 1) with hle | hgt
  · have hfr := finite_range 2 c d a (b + 1) hc hd ha (by linarith)
      (by linarith) ((div_le_div_of_nonneg_left ha.le (by linarith) (by linarith)).trans hm)
      (by push_cast; linarith)
    rw [swap_gap 2 a (b + 1) c d]
    linarith
  · have hab : 0 < a + b := by linarith
    have hcd : 0 < c + d := by linarith
    let c' := a / (a + b) * (c + d)
    let d' := b / (a + b) * (c + d)
    have hc' : 0 < c' := by unfold c'; positivity
    have hd' : 0 < d' := by unfold d'; positivity
    have hsum : c' + d' = c + d := by unfold c' d'; field_simp
    have hcc' : c' ≤ c := by
      unfold c'
      exact (le_div_iff₀ hcd).mp hm
    have heq' : a / (a + b) = c' / (c' + d') := by
      rw [hsum]
      unfold c'
      exact (mul_div_cancel_right₀ _ hcd.ne').symm
    have hmono := monotone_gap 2 c' d' c d a (b + 1) hc' hd ha (by linarith) hcc' (by linarith)
    have hbase := lost_two_close_eq a b c' d' ha hb hc' hd' heq' (by linarith) (by linarith)
    rw [swap_gap 2 c' d' a (b + 1), swap_gap 2 c d a (b + 1)] at hmono
    linarith

private lemma mean_ge_of_counts {a0 b0 c0 d0 : ℝ}
    (ha0 : 0 < a0) (hb0 : 0 < b0) (hc0 : 0 < c0) (hd0 : 0 < d0)
    (he : a0 / (a0 + b0) = c0 / (c0 + d0)) (j l : ℕ)
    (hjl : (l : ℝ) * c0 ≤ (j : ℝ) * d0) :
    c0 / (c0 + d0) ≤ (a0 + (j : ℝ)) / (a0 + (j : ℝ) + (b0 + (l : ℝ))) := by
  have hcross : a0 * (c0 + d0) = c0 * (a0 + b0) :=
    (div_eq_div_iff (by linarith) (by linarith)).mp he
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private lemma mean_lt_of_drop {c0 d0 : ℝ}
    (hc0 : 0 < c0) (hd0 : 0 < d0) (j l : ℕ)
    (hdrop : (j : ℝ) * d0 < ((l : ℝ) + 1) * c0) :
    (c0 + (j : ℝ)) / (c0 + (j : ℝ) + (d0 + (l : ℝ) + 1)) ≤ c0 / (c0 + d0) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private lemma between_means_counts {a0 b0 c0 d0 : ℝ}
    (ha0 : 0 < a0) (hb0 : 0 < b0) (hc0 : 0 < c0) (hd0 : 0 < d0)
    (he : a0 / (a0 + b0) = c0 / (c0 + d0)) (hs : a0 + b0 < c0 + d0) (j l : ℕ)
    (hjl : (l : ℝ) * c0 ≤ (j : ℝ) * d0) :
    (c0 + (j : ℝ)) / (c0 + (j : ℝ) + (d0 + (l : ℝ))) ≤
      (a0 + (j : ℝ)) / (a0 + (j : ℝ) + (b0 + (l : ℝ))) := by
  have hcross : a0 * (c0 + d0) = c0 * (a0 + b0) :=
    (div_eq_div_iff (by linarith) (by linarith)).mp he
  have hu : 0 < c0 - a0 := by nlinarith
  have hv : 0 < d0 - b0 := by nlinarith
  have huv : (c0 - a0) / ((c0 - a0) + (d0 - b0)) = c0 / (c0 + d0) := by
    rw [div_eq_div_iff (by linarith) (by linarith)]
    linarith
  have hbm := between_means (a := a0 + (j : ℝ)) (b := b0 + (l : ℝ)) (u := c0 - a0) (v := d0 - b0)
    (by positivity) (by positivity) hu hv
    (by rw [huv]; exact mean_ge_of_counts ha0 hb0 hc0 hd0 he j l hjl)
  have h1 : a0 + (j : ℝ) + (c0 - a0) = c0 + (j : ℝ) := by ring
  have h2 : b0 + (l : ℝ) + (d0 - b0) = d0 + (l : ℝ) := by ring
  rw [h1, h2] at hbm
  exact hbm.2

/-- History comparison for the extended finite-range slab a0 + b0 + (k + 1) <= c0 + d0 + 5. -/
private lemma compare_histories_fr5 (k : ℕ) (a0 b0 c0 d0 : ℝ)
    (ha0 : 0 < a0) (hb0 : 0 < b0) (hc0 : 0 < c0) (hd0 : 0 < d0)
    (he : a0 / (a0 + b0) = c0 / (c0 + d0)) (hs : a0 + b0 < c0 + d0)
    (hk : (k : ℝ) + (a0 + b0) ≤ (c0 + d0) + 4) :
    ∀ (m j1 l1 j2 l2 : ℕ), j1 + l1 + j2 + l2 + m ≤ k + 1 →
      (l1 : ℝ) * c0 ≤ (j1 : ℝ) * d0 →
      (l2 : ℝ) * c0 ≤ (j2 : ℝ) * d0 →
      pullFirst m (c0 + (j1 : ℝ)) (d0 + (l1 : ℝ)) (a0 + (j2 : ℝ)) (b0 + (l2 : ℝ)) -
        pullSecond m (c0 + (j1 : ℝ)) (d0 + (l1 : ℝ)) (a0 + (j2 : ℝ)) (b0 + (l2 : ℝ)) ≤
      pullFirst m (a0 + (j1 : ℝ)) (b0 + (l1 : ℝ)) (c0 + (j2 : ℝ)) (d0 + (l2 : ℝ)) -
        pullSecond m (a0 + (j1 : ℝ)) (b0 + (l1 : ℝ)) (c0 + (j2 : ℝ)) (d0 + (l2 : ℝ)) := by
  have hfail_zero : ∀ (n jf lf jo lo : ℕ), jf + lf + jo + lo + n ≤ k →
      (lf : ℝ) * c0 ≤ (jf : ℝ) * d0 →
      (jf : ℝ) * d0 < ((lf : ℝ) + 1) * c0 →
      (lo : ℝ) * c0 ≤ (jo : ℝ) * d0 →
      pullFirst n (c0 + (jf : ℝ)) (d0 + (lf : ℝ) + 1) (a0 + (jo : ℝ)) (b0 + (lo : ℝ)) -
        pullSecond n (c0 + (jf : ℝ)) (d0 + (lf : ℝ) + 1) (a0 + (jo : ℝ)) (b0 + (lo : ℝ)) ≤ 0 := by
    intro n jf lf jo lo hsum hlf hdrop hlo
    have hlow : (c0 + (jf : ℝ)) / (c0 + (jf : ℝ) + (d0 + (lf : ℝ) + 1)) ≤
        (a0 + (jo : ℝ)) / (a0 + (jo : ℝ) + (b0 + (lo : ℝ))) :=
      (mean_lt_of_drop hc0 hd0 jf lf hdrop).trans
        (mean_ge_of_counts ha0 hb0 hc0 hd0 he jo lo hlo)
    rcases le_or_gt (a0 + (jo : ℝ) + (b0 + (lo : ℝ)))
        (c0 + (jf : ℝ) + (d0 + (lf : ℝ) + 1)) with hord | hord
    · have hsum_r : (jf : ℝ) + (lf : ℝ) + (jo : ℝ) + (lo : ℝ) + (n : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast hsum
      have hfr := finite_range n (a0 + (jo : ℝ)) (b0 + (lo : ℝ))
        (c0 + (jf : ℝ)) (d0 + (lf : ℝ) + 1)
        (by positivity) (by positivity) (by positivity) (by positivity)
        hord hlow (by linarith)
      rw [swap_gap n (c0 + (jf : ℝ)) (d0 + (lf : ℝ) + 1) (a0 + (jo : ℝ)) (b0 + (lo : ℝ))]
      linarith
    · have hsum_r : (jf : ℝ) + (lf : ℝ) + (jo : ℝ) + (lo : ℝ) + (n : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast hsum
      have hsmall_r : ((2 * (jf + lf) + n : ℕ) : ℝ) < 3 := by
        push_cast
        linarith
      have hsmall : 2 * (jf + lf) + n < 3 := by exact_mod_cast hsmall_r
      rcases (show n = 0 ∨ (jf = 0 ∧ lf = 0 ∧ n = 1) ∨ (jf = 0 ∧ lf = 0 ∧ n = 2) by omega) with
        rfl | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · simpa [gap_zero] using sub_nonpos.mpr hlow
      · simp only [Nat.cast_zero, add_zero]
        exact lost_one c0 d0 (a0 + (jo : ℝ)) (b0 + (lo : ℝ)) hc0 hd0 (by positivity) (by positivity)
          (mean_ge_of_counts ha0 hb0 hc0 hd0 he jo lo hlo)
      · simp only [Nat.cast_zero, add_zero]
        exact lost_two_close c0 d0 (a0 + (jo : ℝ)) (b0 + (lo : ℝ)) hc0 hd0 (by positivity) (by positivity)
          (mean_ge_of_counts ha0 hb0 hc0 hd0 he jo lo hlo) (by push_cast at hsum_r; linarith)
  intro m
  induction m with
  | zero =>
    intro j1 l1 j2 l2 _ h1 h2
    simp only [gap_zero]
    exact sub_le_sub
      (between_means_counts ha0 hb0 hc0 hd0 he hs j1 l1 h1)
      (between_means_counts ha0 hb0 hc0 hd0 he hs j2 l2 h2)
  | succ n ih =>
    intro j1 l1 j2 l2 hsum h1 h2
    rw [symmetric_exchange n _ _ _ _ (by positivity) (by positivity),
      symmetric_exchange n _ _ _ _ (by positivity) (by positivity)]
    dsimp only
    apply sub_le_sub
    · apply avg_le (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
        (between_means_counts ha0 hb0 hc0 hd0 he hs j1 l1 h1)
      · have hs1 : c0 + (j1 : ℝ) + 1 = c0 + ((j1 + 1 : ℕ) : ℝ) := by push_cast; ring
        have hs2 : a0 + (j1 : ℝ) + 1 = a0 + ((j1 + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hs1, hs2]
        exact max_le_max_right _ (ih (j1 + 1) l1 j2 l2 (by omega)
          (by push_cast; linarith) h2)
      · by_cases hstay : ((l1 + 1 : ℕ) : ℝ) * c0 ≤ (j1 : ℝ) * d0
        · have hf1 : d0 + (l1 : ℝ) + 1 = d0 + ((l1 + 1 : ℕ) : ℝ) := by push_cast; ring
          have hf2 : b0 + (l1 : ℝ) + 1 = b0 + ((l1 + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [hf1, hf2]
          exact max_le_max_right _ (ih j1 (l1 + 1) j2 l2 (by omega) hstay h2)
        · have hstay : (j1 : ℝ) * d0 < ((l1 : ℝ) + 1) * c0 := by
            have hlt := lt_of_not_ge hstay
            push_cast at hlt
            exact hlt
          have hz := hfail_zero n j1 l1 j2 l2 (by omega) h1 hstay h2
          rw [max_eq_right hz]
          exact le_max_right _ _
      · exact max_le_max_right _ (monotone_gap n _ _ _ _ _ _ (by positivity) (by positivity)
          (by positivity) (by positivity) (by linarith) (by linarith))
    · apply avg_le (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
        (between_means_counts ha0 hb0 hc0 hd0 he hs j2 l2 h2)
      · have hs1 : c0 + (j2 : ℝ) + 1 = c0 + ((j2 + 1 : ℕ) : ℝ) := by push_cast; ring
        have hs2 : a0 + (j2 : ℝ) + 1 = a0 + ((j2 + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hs1, hs2]
        exact max_le_max_right _ (ih (j2 + 1) l2 j1 l1 (by omega)
          (by push_cast; linarith) h1)
      · by_cases hstay : ((l2 + 1 : ℕ) : ℝ) * c0 ≤ (j2 : ℝ) * d0
        · have hf1 : d0 + (l2 : ℝ) + 1 = d0 + ((l2 + 1 : ℕ) : ℝ) := by push_cast; ring
          have hf2 : b0 + (l2 : ℝ) + 1 = b0 + ((l2 + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [hf1, hf2]
          exact max_le_max_right _ (ih j2 (l2 + 1) j1 l1 (by omega) hstay h1)
        · have hstay : (j2 : ℝ) * d0 < ((l2 : ℝ) + 1) * c0 := by
            have hlt := lt_of_not_ge hstay
            push_cast at hlt
            exact hlt
          have hz := hfail_zero n j2 l2 j1 l1 (by omega) h2 hstay h1
          rw [max_eq_right hz]
          exact le_max_right _ _
      · exact max_le_max_right _ (monotone_gap n _ _ _ _ _ _ (by positivity) (by positivity)
          (by positivity) (by positivity) (by linarith) (by linarith))

/-- Berry's conjecture up to and including 6 plus the concentration gap (n <= t - s + 5). -/
private lemma finite_range_5 (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hs : a + b ≤ c + d) (hm : c / (c + d) ≤ a / (a + b))
    (hr : a + b + (n : ℝ) ≤ c + d + 5) :
    pullSecond n a b c d ≤ pullFirst n a b c d := by
  rcases le_or_gt (a + b + (n : ℝ)) (c + d + 4) with h4 | h4
  · exact finite_range n a b c d ha hb hc hd hs hm h4
  have hab : 0 < a + b := by linarith
  have hcd : 0 < c + d := by linarith
  let x := c / (c + d) * (a + b)
  let y := d / (c + d) * (a + b)
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  have hxy : x + y = a + b := by unfold x y; field_simp
  have hxa : x ≤ a := (le_div_iff₀ hab).mp hm
  have hmono := monotone_gap n x y a b c d hx hb hc hd hxa (by linarith)
  suffices key : pullSecond n x y c d ≤ pullFirst n x y c d by linarith
  rcases hs.eq_or_lt with eq | lt
  · have ex : x = c := by unfold x; rw [eq, div_mul_cancel₀ _ hcd.ne']
    have ey : y = d := by linarith
    rw [ex, ey, equal_actions]
  have same : x / (x + y) = c / (c + d) := by
    rw [hxy]
    exact mul_div_cancel_right₀ _ hab.ne'
  cases n with
  | zero =>
    simp only [Nat.cast_zero, add_zero] at h4
    linarith
  | succ k =>
    rw [Nat.cast_succ] at hr
    have hk4 : (k : ℝ) + (x + y) ≤ (c + d) + 4 := by linarith
    have hstop : pullFirst k c (d + 1) x y - pullSecond k c (d + 1) x y ≤ 0 := by
      have hfr := finite_range k x y c (d + 1) hx hy hc (by linarith) (by linarith)
        ((div_le_div_of_nonneg_left hc.le hcd (by linarith)).trans same.symm.le) (by linarith)
      rw [swap_gap k c (d + 1) x y]
      linarith
    have hcomp := compare_histories_fr5 k x y c d hx hy hc hd same (by linarith) hk4
      k 1 0 0 0 (by omega) (by norm_num; positivity) (by norm_num)
    simp only [Nat.cast_one, Nat.cast_zero, add_zero] at hcomp
    rw [← sub_nonneg, symmetric_exchange k x y c d (by positivity) (by positivity)]
    dsimp only
    rw [max_eq_right hstop, mul_zero, add_zero, same]
    have h1 : 0 ≤ (1 - c / (c + d)) *
        max (pullFirst k x (y + 1) c d - pullSecond k x (y + 1) c d) 0 := by
      rw [compl_prob_eq hc hd]
      exact mul_nonneg (by positivity) (le_max_right _ _)
    have h2 : c / (c + d) *
        max (pullFirst k (c + 1) d x y - pullSecond k (c + 1) d x y) 0 ≤
        c / (c + d) *
        max (pullFirst k (x + 1) y c d - pullSecond k (x + 1) y c d) 0 :=
      mul_le_mul_of_nonneg_left (max_le_max_right _ hcomp) (by positivity)
    linarith

/-- If r consecutive successes on arm 1 keep its mean at most arm 2's mean and
either exhaust the horizon or land in finite_range_5, arm 2 dominates arm 1. -/
private lemma bounded_pull_to_fr5 (r : ℕ) :
    ∀ (m : ℕ) (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d →
      r ≤ m →
      (a + (r : ℝ)) / (a + b + (r : ℝ)) ≤ c / (c + d) →
      (r = m ∨ (c + d ≤ a + b + (r : ℝ) ∧ c + d + ((m - r : ℕ) : ℝ) ≤ a + b + (r : ℝ) + 5)) →
      pullFirst m a b c d - pullSecond m a b c d ≤ 0 := by
  induction r with
  | zero =>
    intro m a b c d ha hb hc hd _ hmean hbase
    simp only [Nat.cast_zero, add_zero, Nat.sub_zero] at hmean hbase
    rcases hbase with rfl | ⟨hs, hr5⟩
    · simpa [gap_zero] using sub_nonpos.mpr hmean
    · have hfr := finite_range_5 m c d a b hc hd ha hb hs hmean hr5
      rw [swap_gap m a b c d]
      linarith
  | succ r ih =>
    intro m a b c d ha hb hc hd hrm hmean hbase
    cases m with
    | zero => omega
    | succ n =>
      have hrn : r ≤ n := by omega
      have hsub : n - r = n + 1 - (r + 1) := by omega
      have hbase_s : r = n ∨
          (c + d ≤ (a + 1) + b + (r : ℝ) ∧ c + d + ((n - r : ℕ) : ℝ) ≤ (a + 1) + b + (r : ℝ) + 5) := by
        rcases hbase with heq | ⟨h1, h2⟩
        · exact Or.inl (by omega)
        · right
          rw [← hsub] at h2
          push_cast at h1 h2
          exact ⟨by linarith, by linarith⟩
      have hbase_f : r = n ∨
          (c + d ≤ a + (b + 1) + (r : ℝ) ∧ c + d + ((n - r : ℕ) : ℝ) ≤ a + (b + 1) + (r : ℝ) + 5) := by
        rcases hbase with heq | ⟨h1, h2⟩
        · exact Or.inl (by omega)
        · right
          rw [← hsub] at h2
          push_cast at h1 h2
          exact ⟨by linarith, by linarith⟩
      have hmean_s : (a + 1 + (r : ℝ)) / (a + 1 + b + (r : ℝ)) ≤ c / (c + d) := by
        push_cast at hmean
        rwa [show a + 1 + (r : ℝ) = a + ((r : ℝ) + 1) by ring,
          show a + 1 + b + (r : ℝ) = a + b + ((r : ℝ) + 1) by ring]
      have hmean_f : (a + (r : ℝ)) / (a + (b + 1) + (r : ℝ)) ≤ c / (c + d) := by
        push_cast at hmean
        refine (div_le_div_of_nonneg_right (by linarith : a + (r : ℝ) ≤ a + ((r : ℝ) + 1))
          (by positivity)).trans ?_
        rwa [show a + (b + 1) + (r : ℝ) = a + b + ((r : ℝ) + 1) by ring]
      have hs_le := ih n (a + 1) b c d (by linarith) hb hc hd hrn hmean_s hbase_s
      have hf_le := ih n a (b + 1) c d ha (by linarith) hc hd hrn hmean_f hbase_f
      rw [exchange n a b c d (by linarith) (by linarith)]
      dsimp only
      rw [max_eq_right hs_le, max_eq_right hf_le, mul_zero, mul_zero, add_zero]
      have hneg : 0 ≤ c / (c + d) * max (-(pullFirst n a b (c + 1) d - pullSecond n a b (c + 1) d)) 0 +
          d / (c + d) * max (-(pullFirst n a b c (d + 1) - pullSecond n a b c (d + 1))) 0 := by
        positivity
      linarith

/-- Cross-multiplied mean comparison between a failed arm after r successes
and an opponent arm above the baseline mean. -/
private lemma mean_fail_le_opp {a0 b0 c0 d0 : ℝ}
    (ha0 : 0 < a0) (hb0 : 0 < b0) (hc0 : 0 < c0) (hd0 : 0 < d0)
    (he : a0 / (a0 + b0) = c0 / (c0 + d0)) (hs : a0 + b0 < c0 + d0)
    (jf lf jo lo r : ℕ)
    (hlo : (lo : ℝ) * c0 ≤ (jo : ℝ) * d0)
    (hj : jf + r ≤ jo) (hl : lo ≤ lf + 1) :
    (c0 + (jf : ℝ) + (r : ℝ)) / (c0 + (jf : ℝ) + (d0 + (lf : ℝ) + 1) + (r : ℝ)) ≤
      (a0 + (jo : ℝ)) / (a0 + (jo : ℝ) + (b0 + (lo : ℝ))) := by
  have hcross : a0 * (c0 + d0) = c0 * (a0 + b0) :=
    (div_eq_div_iff (by linarith) (by linarith)).mp he
  have hcd : 0 < c0 + d0 := by linarith
  have hab : 0 < a0 + b0 := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hj_r : (jf : ℝ) + (r : ℝ) ≤ (jo : ℝ) := by exact_mod_cast hj
  have hl_r : (lo : ℝ) ≤ (lf : ℝ) + 1 := by exact_mod_cast hl
  have hmul_r : ((jf : ℝ) + (r : ℝ)) * (lo : ℝ) ≤ (jo : ℝ) * ((lf : ℝ) + 1) :=
    mul_le_mul hj_r hl_r (Nat.cast_nonneg lo) (Nat.cast_nonneg jo)
  have hNdiff : ((jf : ℝ) + (r : ℝ)) * d0 - ((lf : ℝ) + 1) * c0 ≤
      (jo : ℝ) * d0 - (lo : ℝ) * c0 := by nlinarith
  have hNopp : 0 ≤ (jo : ℝ) * d0 - (lo : ℝ) * c0 := by linarith
  have hid :
      ((a0 + (jo : ℝ)) * (c0 + (jf : ℝ) + (d0 + (lf : ℝ) + 1) + (r : ℝ)) -
       (c0 + (jf : ℝ) + (r : ℝ)) * (a0 + (jo : ℝ) + (b0 + (lo : ℝ)))) * (c0 + d0) =
      (a0 + b0) * (((jo : ℝ) * d0 - (lo : ℝ) * c0) - (((jf : ℝ) + (r : ℝ)) * d0 - ((lf : ℝ) + 1) * c0)) +
      ((c0 + d0) - (a0 + b0)) * ((jo : ℝ) * d0 - (lo : ℝ) * c0) +
      (c0 + d0) * ((jo : ℝ) * ((lf : ℝ) + 1) - ((jf : ℝ) + (r : ℝ)) * (lo : ℝ)) +
      (a0 * (c0 + d0) - c0 * (a0 + b0)) * (c0 + d0 + (jf : ℝ) + (lf : ℝ) + 1 + (r : ℝ)) := by
    ring
  rw [show a0 * (c0 + d0) - c0 * (a0 + b0) = 0 by linarith, zero_mul, add_zero] at hid
  have hrhs : 0 ≤
      (a0 + b0) * (((jo : ℝ) * d0 - (lo : ℝ) * c0) - (((jf : ℝ) + (r : ℝ)) * d0 - ((lf : ℝ) + 1) * c0)) +
      ((c0 + d0) - (a0 + b0)) * ((jo : ℝ) * d0 - (lo : ℝ) * c0) +
      (c0 + d0) * ((jo : ℝ) * ((lf : ℝ) + 1) - ((jf : ℝ) + (r : ℝ)) * (lo : ℝ)) := by
    have t1 : 0 ≤ (a0 + b0) * (((jo : ℝ) * d0 - (lo : ℝ) * c0) - (((jf : ℝ) + (r : ℝ)) * d0 - ((lf : ℝ) + 1) * c0)) :=
      mul_nonneg hab.le (by linarith)
    have t2 : 0 ≤ ((c0 + d0) - (a0 + b0)) * ((jo : ℝ) * d0 - (lo : ℝ) * c0) :=
      mul_nonneg (by linarith) hNopp
    have t3 : 0 ≤ (c0 + d0) * ((jo : ℝ) * ((lf : ℝ) + 1) - ((jf : ℝ) + (r : ℝ)) * (lo : ℝ)) :=
      mul_nonneg hcd.le (by linarith)
    linarith
  nlinarith

/-- Unified failure-node elimination under any of the three high-mean conditions. -/
private lemma failed_arm_le_zero_highp (k : ℕ) (a0 b0 c0 d0 : ℝ)
    (ha0 : 0 < a0) (hb0 : 0 < b0) (hc0 : 0 < c0) (hd0 : 0 < d0)
    (he : a0 / (a0 + b0) = c0 / (c0 + d0)) (hs : a0 + b0 < c0 + d0)
    (hcond :
      ((k : ℝ) - 2) * d0 < 2 * (c0 + d0) ∨
      ((k : ℝ) + (a0 + b0) - (c0 + d0)) * d0 ≤ 2 * c0 ∨
      (((k : ℝ) + 1) * d0 ≤ 3 * (c0 + d0) ∧
        ((k : ℝ) + (a0 + b0) - (c0 + d0) - 2) * d0 ≤ 2 * (c0 + d0)))
    (n jf lf jo lo : ℕ) (hsum : jf + lf + jo + lo + n ≤ k)
    (hlf : (lf : ℝ) * c0 ≤ (jf : ℝ) * d0)
    (hdrop : (jf : ℝ) * d0 < ((lf : ℝ) + 1) * c0)
    (hlo : (lo : ℝ) * c0 ≤ (jo : ℝ) * d0) :
    pullFirst n (c0 + (jf : ℝ)) (d0 + (lf : ℝ) + 1) (a0 + (jo : ℝ)) (b0 + (lo : ℝ)) -
      pullSecond n (c0 + (jf : ℝ)) (d0 + (lf : ℝ) + 1) (a0 + (jo : ℝ)) (b0 + (lo : ℝ)) ≤ 0 := by
  by_cases hn0 : n = 0
  · subst hn0
    have hlow : (c0 + (jf : ℝ)) / (c0 + (jf : ℝ) + (d0 + (lf : ℝ) + 1)) ≤
        (a0 + (jo : ℝ)) / (a0 + (jo : ℝ) + (b0 + (lo : ℝ))) :=
      (mean_lt_of_drop hc0 hd0 jf lf hdrop).trans
        (mean_ge_of_counts ha0 hb0 hc0 hd0 he jo lo hlo)
    simpa [gap_zero] using sub_nonpos.mpr hlow
  by_cases hl1 : jf + lf = 0 ∧ n = 1
  · rcases hl1 with ⟨h0, rfl⟩
    have hjf : jf = 0 := by omega
    have hlf0 : lf = 0 := by omega
    subst hjf hlf0
    simp only [Nat.cast_zero, add_zero]
    exact lost_one c0 d0 (a0 + (jo : ℝ)) (b0 + (lo : ℝ)) hc0 hd0 (by positivity) (by positivity)
      (mean_ge_of_counts ha0 hb0 hc0 hd0 he jo lo hlo)
  have hge2 : 2 ≤ jf + lf + n := by omega
  set diff := (a0 + (jo : ℝ) + (b0 + (lo : ℝ))) - (c0 + (jf : ℝ) + (d0 + (lf : ℝ) + 1))
  set r1 := Nat.ceil diff
  set r2 := Nat.ceil ((diff + (n : ℝ) - 5) / 2)
  set r := min n (max r1 r2)
  have hr_le_n : r ≤ n := Nat.min_le_left _ _
  have hbase : r = n ∨
      (a0 + (jo : ℝ) + (b0 + (lo : ℝ)) ≤ c0 + (jf : ℝ) + (d0 + (lf : ℝ) + 1) + (r : ℝ) ∧
       a0 + (jo : ℝ) + (b0 + (lo : ℝ)) + ((n - r : ℕ) : ℝ) ≤
         c0 + (jf : ℝ) + (d0 + (lf : ℝ) + 1) + (r : ℝ) + 5) := by
    by_cases hmn : n ≤ max r1 r2
    · exact Or.inl (Nat.min_eq_left hmn)
    · right
      have hreq : r = max r1 r2 := Nat.min_eq_right (le_of_not_ge hmn)
      have hr1_le : (r1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (hreq ▸ le_max_left r1 r2)
      have hr2_le : (r2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (hreq ▸ le_max_right r1 r2)
      have h1 : diff ≤ (r : ℝ) := (Nat.le_ceil diff).trans hr1_le
      have h2 : (diff + (n : ℝ) - 5) / 2 ≤ (r : ℝ) :=
        (Nat.le_ceil ((diff + (n : ℝ) - 5) / 2)).trans hr2_le
      have hsub_r : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := Nat.cast_sub hr_le_n
      rw [hsub_r]
      dsimp only [diff] at h1 h2
      exact ⟨by linarith, by linarith⟩
  suffices hmean :
      (c0 + (jf : ℝ) + (r : ℝ)) / (c0 + (jf : ℝ) + (d0 + (lf : ℝ) + 1) + (r : ℝ)) ≤
        (a0 + (jo : ℝ)) / (a0 + (jo : ℝ) + (b0 + (lo : ℝ))) by
    exact bounded_pull_to_fr5 r n (c0 + (jf : ℝ)) (d0 + (lf : ℝ) + 1)
      (a0 + (jo : ℝ)) (b0 + (lo : ℝ)) (by positivity) (by positivity) (by positivity) (by positivity)
      hr_le_n hmean hbase
  by_cases hr0 : r = 0
  · rw [hr0, Nat.cast_zero, add_zero, add_zero]
    exact (mean_lt_of_drop hc0 hd0 jf lf hdrop).trans
      (mean_ge_of_counts ha0 hb0 hc0 hd0 he jo lo hlo)
  have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
  have hsum_r : (jf : ℝ) + (lf : ℝ) + (jo : ℝ) + (lo : ℝ) + (n : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast hsum
  have hr_le_nr : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hr_le_n
  have hmean_of_base : ((jf : ℝ) + (r : ℝ)) * d0 ≤ ((lf : ℝ) + 1) * c0 →
      (c0 + (jf : ℝ) + (r : ℝ)) / (c0 + (jf : ℝ) + (d0 + (lf : ℝ) + 1) + (r : ℝ)) ≤
        (a0 + (jo : ℝ)) / (a0 + (jo : ℝ) + (b0 + (lo : ℝ))) := by
    intro hle
    have h1 : (c0 + (jf : ℝ) + (r : ℝ)) / (c0 + (jf : ℝ) + (d0 + (lf : ℝ) + 1) + (r : ℝ)) ≤
        c0 / (c0 + d0) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact h1.trans (mean_ge_of_counts ha0 hb0 hc0 hd0 he jo lo hlo)
  rcases hcond with hcond2 | hcond3 | hcond4
  · -- Condition 2: ((k : R) - 2) * d0 < 2 * (c0 + d0)
    have hslack : ((k : ℝ) + (a0 + b0) - (c0 + d0) - 2) * d0 ≤ 2 * (c0 + d0) := by
      nlinarith
    rcases le_or_gt r1 r2 with h12 | h21
    · have hr2_pos : 0 < r2 := by
        have : r ≤ r2 := (Nat.min_le_right _ _).trans (by rw [max_eq_right h12])
        omega
      have hr2_lt : (r2 : ℝ) < (diff + (n : ℝ) - 5) / 2 + 1 := by
        have hpos_arg : 0 < (diff + (n : ℝ) - 5) / 2 := by
          by_contra! hnp
          have h0 : r2 = 0 := Nat.ceil_eq_zero.mpr hnp
          omega
        exact Nat.ceil_lt_add_one hpos_arg.le
      have hr_le_r2 : (r : ℝ) ≤ (r2 : ℝ) := by
        exact_mod_cast (Nat.min_le_right _ _).trans (by rw [max_eq_right h12])
      apply hmean_of_base
      have h2x : 2 * ((jf : ℝ) + (lf : ℝ) + (r : ℝ)) < (k : ℝ) + (a0 + b0) - (c0 + d0) - 4 := by
        dsimp only [diff] at hr2_lt
        linarith
      have hlf_nn : 0 ≤ (lf : ℝ) := Nat.cast_nonneg lf
      nlinarith
    · have hr1_pos : 0 < r1 := by
        have : r ≤ r1 := (Nat.min_le_right _ _).trans (by rw [max_eq_left h21.le])
        omega
      have hr1_lt : (r1 : ℝ) < diff + 1 := by
        have hpos_arg : 0 < diff := by
          by_contra! hnp
          have h0 : r1 = 0 := Nat.ceil_eq_zero.mpr hnp
          omega
        exact Nat.ceil_lt_add_one hpos_arg.le
      have hlt_nat_r : ((jf + lf + r1 : ℕ) : ℝ) < ((jo + lo : ℕ) : ℝ) := by
        dsimp only [diff] at hr1_lt
        push_cast
        linarith
      have hlt_nat : jf + lf + r1 < jo + lo := by exact_mod_cast hlt_nat_r
      have hr_le_r1 : r ≤ r1 := (Nat.min_le_right _ _).trans (by rw [max_eq_left h21.le])
      rcases le_or_gt lo (lf + 1) with hll | hll
      · exact mean_fail_le_opp ha0 hb0 hc0 hd0 he hs jf lf jo lo r hlo (by omega) hll
      · exfalso
        have hlo2 : (2 : ℝ) ≤ (lo : ℝ) := by exact_mod_cast (show 2 ≤ lo by omega)
        have hjo_le : ((jo + lo : ℕ) : ℝ) ≤ (k : ℝ) - 2 := by
          have : jo + lo + 2 ≤ k := by omega
          have hr : ((jo + lo + 2 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
          push_cast at hr ⊢
          linarith
        have hlo_cd : (lo : ℝ) * (c0 + d0) ≤ ((jo + lo : ℕ) : ℝ) * d0 := by
          push_cast
          linarith
        nlinarith
  · -- Condition 3: ((k : R) + (a0 + b0) - (c0 + d0)) * d0 <= 2 * c0
    apply hmean_of_base
    have h2x : 2 * ((jf : ℝ) + (lf : ℝ) + (r : ℝ)) < (k : ℝ) + (a0 + b0) - (c0 + d0) := by
      rcases le_or_gt r1 r2 with h12 | h21
      · have hr2_pos : 0 < r2 := by
          have : r ≤ r2 := (Nat.min_le_right _ _).trans (by rw [max_eq_right h12])
          omega
        have hr2_lt : (r2 : ℝ) < (diff + (n : ℝ) - 5) / 2 + 1 := by
          have hpos_arg : 0 < (diff + (n : ℝ) - 5) / 2 := by
            by_contra! hnp
            have h0 : r2 = 0 := Nat.ceil_eq_zero.mpr hnp
            omega
          exact Nat.ceil_lt_add_one hpos_arg.le
        have hr_le_r2 : (r : ℝ) ≤ (r2 : ℝ) := by
          exact_mod_cast (Nat.min_le_right _ _).trans (by rw [max_eq_right h12])
        dsimp only [diff] at hr2_lt
        linarith
      · have hr1_pos : 0 < r1 := by
          have : r ≤ r1 := (Nat.min_le_right _ _).trans (by rw [max_eq_left h21.le])
          omega
        have hr1_lt : (r1 : ℝ) < diff + 1 := by
          have hpos_arg : 0 < diff := by
            by_contra! hnp
            have h0 : r1 = 0 := Nat.ceil_eq_zero.mpr hnp
            omega
          exact Nat.ceil_lt_add_one hpos_arg.le
        have hr_le_r1 : (r : ℝ) ≤ (r1 : ℝ) := by
          exact_mod_cast (Nat.min_le_right _ _).trans (by rw [max_eq_left h21.le])
        dsimp only [diff] at hr1_lt
        linarith
    have hlf_nn : 0 ≤ (lf : ℝ) := Nat.cast_nonneg lf
    nlinarith
  · -- Condition 4: ((k : R) + 1) * d0 <= 3 * (c0 + d0) and ((k : R) + s0 - t0 - 2) * d0 <= 2 * (c0 + d0)
    rcases hcond4 with ⟨h3x, hslack⟩
    rcases le_or_gt r1 r2 with h12 | h21
    · have hr2_pos : 0 < r2 := by
        have : r ≤ r2 := (Nat.min_le_right _ _).trans (by rw [max_eq_right h12])
        omega
      have hr2_lt : (r2 : ℝ) < (diff + (n : ℝ) - 5) / 2 + 1 := by
        have hpos_arg : 0 < (diff + (n : ℝ) - 5) / 2 := by
          by_contra! hnp
          have h0 : r2 = 0 := Nat.ceil_eq_zero.mpr hnp
          omega
        exact Nat.ceil_lt_add_one hpos_arg.le
      have hr_le_r2 : (r : ℝ) ≤ (r2 : ℝ) := by
        exact_mod_cast (Nat.min_le_right _ _).trans (by rw [max_eq_right h12])
      apply hmean_of_base
      have h2x : 2 * ((jf : ℝ) + (lf : ℝ) + (r : ℝ)) < (k : ℝ) + (a0 + b0) - (c0 + d0) - 4 := by
        dsimp only [diff] at hr2_lt
        linarith
      have hlf_nn : 0 ≤ (lf : ℝ) := Nat.cast_nonneg lf
      nlinarith
    · have hr1_pos : 0 < r1 := by
        have : r ≤ r1 := (Nat.min_le_right _ _).trans (by rw [max_eq_left h21.le])
        omega
      have hr1_lt : (r1 : ℝ) < diff + 1 := by
        have hpos_arg : 0 < diff := by
          by_contra! hnp
          have h0 : r1 = 0 := Nat.ceil_eq_zero.mpr hnp
          omega
        exact Nat.ceil_lt_add_one hpos_arg.le
      have hlt_nat_r : ((jf + lf + r1 : ℕ) : ℝ) < ((jo + lo : ℕ) : ℝ) := by
        dsimp only [diff] at hr1_lt
        push_cast
        linarith
      have hlt_nat : jf + lf + r1 < jo + lo := by exact_mod_cast hlt_nat_r
      have hr_le_r1 : r ≤ r1 := (Nat.min_le_right _ _).trans (by rw [max_eq_left h21.le])
      rcases le_or_gt lo (lf + 1) with hll | hll
      · exact mean_fail_le_opp ha0 hb0 hc0 hd0 he hs jf lf jo lo r hlo (by omega) hll
      · apply hmean_of_base
        have hlo_ge : (lf : ℝ) + 2 ≤ (lo : ℝ) := by
          have : lf + 2 ≤ lo := by omega
          have hr : ((lf + 2 : ℕ) : ℝ) ≤ (lo : ℝ) := by exact_mod_cast this
          push_cast at hr
          exact hr
        have hlo_cd : (lo : ℝ) * (c0 + d0) ≤ ((jo : ℝ) + (lo : ℝ)) * d0 := by linarith
        have hlf_nn : 0 ≤ (lf : ℝ) := Nat.cast_nonneg lf
        nlinarith

/-- History comparison under any of the three high-mean conditions. -/
private lemma compare_histories_highp (k : ℕ) (a0 b0 c0 d0 : ℝ)
    (ha0 : 0 < a0) (hb0 : 0 < b0) (hc0 : 0 < c0) (hd0 : 0 < d0)
    (he : a0 / (a0 + b0) = c0 / (c0 + d0)) (hs : a0 + b0 < c0 + d0)
    (hcond :
      ((k : ℝ) - 2) * d0 < 2 * (c0 + d0) ∨
      ((k : ℝ) + (a0 + b0) - (c0 + d0)) * d0 ≤ 2 * c0 ∨
      (((k : ℝ) + 1) * d0 ≤ 3 * (c0 + d0) ∧
        ((k : ℝ) + (a0 + b0) - (c0 + d0) - 2) * d0 ≤ 2 * (c0 + d0))) :
    ∀ (m j1 l1 j2 l2 : ℕ), j1 + l1 + j2 + l2 + m ≤ k + 1 →
      (l1 : ℝ) * c0 ≤ (j1 : ℝ) * d0 →
      (l2 : ℝ) * c0 ≤ (j2 : ℝ) * d0 →
      pullFirst m (c0 + (j1 : ℝ)) (d0 + (l1 : ℝ)) (a0 + (j2 : ℝ)) (b0 + (l2 : ℝ)) -
        pullSecond m (c0 + (j1 : ℝ)) (d0 + (l1 : ℝ)) (a0 + (j2 : ℝ)) (b0 + (l2 : ℝ)) ≤
      pullFirst m (a0 + (j1 : ℝ)) (b0 + (l1 : ℝ)) (c0 + (j2 : ℝ)) (d0 + (l2 : ℝ)) -
        pullSecond m (a0 + (j1 : ℝ)) (b0 + (l1 : ℝ)) (c0 + (j2 : ℝ)) (d0 + (l2 : ℝ)) := by
  intro m
  induction m with
  | zero =>
    intro j1 l1 j2 l2 _ h1 h2
    simp only [gap_zero]
    exact sub_le_sub
      (between_means_counts ha0 hb0 hc0 hd0 he hs j1 l1 h1)
      (between_means_counts ha0 hb0 hc0 hd0 he hs j2 l2 h2)
  | succ n ih =>
    intro j1 l1 j2 l2 hsum h1 h2
    rw [symmetric_exchange n _ _ _ _ (by positivity) (by positivity),
      symmetric_exchange n _ _ _ _ (by positivity) (by positivity)]
    dsimp only
    apply sub_le_sub
    · apply avg_le (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
        (between_means_counts ha0 hb0 hc0 hd0 he hs j1 l1 h1)
      · have hs1 : c0 + (j1 : ℝ) + 1 = c0 + ((j1 + 1 : ℕ) : ℝ) := by push_cast; ring
        have hs2 : a0 + (j1 : ℝ) + 1 = a0 + ((j1 + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hs1, hs2]
        exact max_le_max_right _ (ih (j1 + 1) l1 j2 l2 (by omega)
          (by push_cast; linarith) h2)
      · by_cases hstay : ((l1 + 1 : ℕ) : ℝ) * c0 ≤ (j1 : ℝ) * d0
        · have hf1 : d0 + (l1 : ℝ) + 1 = d0 + ((l1 + 1 : ℕ) : ℝ) := by push_cast; ring
          have hf2 : b0 + (l1 : ℝ) + 1 = b0 + ((l1 + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [hf1, hf2]
          exact max_le_max_right _ (ih j1 (l1 + 1) j2 l2 (by omega) hstay h2)
        · have hstay : (j1 : ℝ) * d0 < ((l1 : ℝ) + 1) * c0 := by
            have hlt := lt_of_not_ge hstay
            push_cast at hlt
            exact hlt
          have hz := failed_arm_le_zero_highp k a0 b0 c0 d0 ha0 hb0 hc0 hd0 he hs hcond
            n j1 l1 j2 l2 (by omega) h1 hstay h2
          rw [max_eq_right hz]
          exact le_max_right _ _
      · exact max_le_max_right _ (monotone_gap n _ _ _ _ _ _ (by positivity) (by positivity)
          (by positivity) (by positivity) (by linarith) (by linarith))
    · apply avg_le (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
        (between_means_counts ha0 hb0 hc0 hd0 he hs j2 l2 h2)
      · have hs1 : c0 + (j2 : ℝ) + 1 = c0 + ((j2 + 1 : ℕ) : ℝ) := by push_cast; ring
        have hs2 : a0 + (j2 : ℝ) + 1 = a0 + ((j2 + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hs1, hs2]
        exact max_le_max_right _ (ih (j2 + 1) l2 j1 l1 (by omega)
          (by push_cast; linarith) h1)
      · by_cases hstay : ((l2 + 1 : ℕ) : ℝ) * c0 ≤ (j2 : ℝ) * d0
        · have hf1 : d0 + (l2 : ℝ) + 1 = d0 + ((l2 + 1 : ℕ) : ℝ) := by push_cast; ring
          have hf2 : b0 + (l2 : ℝ) + 1 = b0 + ((l2 + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [hf1, hf2]
          exact max_le_max_right _ (ih j2 (l2 + 1) j1 l1 (by omega) hstay h1)
        · have hstay : (j2 : ℝ) * d0 < ((l2 : ℝ) + 1) * c0 := by
            have hlt := lt_of_not_ge hstay
            push_cast at hlt
            exact hlt
          have hz := failed_arm_le_zero_highp k a0 b0 c0 d0 ha0 hb0 hc0 hd0 he hs hcond
            n j2 l2 j1 l1 (by omega) h2 hstay h1
          rw [max_eq_right hz]
          exact le_max_right _ _
      · exact max_le_max_right _ (monotone_gap n _ _ _ _ _ _ (by positivity) (by positivity)
          (by positivity) (by positivity) (by linarith) (by linarith))

/-- Equal-mean Berry inequality across all three hereditary high-mean regimes. -/
private lemma high_mean_region (k : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : a / (a + b) = c / (c + d)) (hs : a + b < c + d)
    (hcond :
      ((k : ℝ) - 2) * d < 2 * (c + d) ∨
      ((k : ℝ) + (a + b) - (c + d)) * d ≤ 2 * c ∨
      (((k : ℝ) + 1) * d ≤ 3 * (c + d) ∧
        ((k : ℝ) + (a + b) - (c + d) - 2) * d ≤ 2 * (c + d))) :
    pullSecond (k + 1) a b c d ≤ pullFirst (k + 1) a b c d := by
  induction k with
  | zero =>
    exact finite_range_5 1 a b c d ha hb hc hd hs.le he.symm.le (by norm_num; linarith)
  | succ k ih =>
    have hcond_prev :
        ((k : ℝ) - 2) * d < 2 * (c + d) ∨
        ((k : ℝ) + (a + b) - (c + d)) * d ≤ 2 * c ∨
        (((k : ℝ) + 1) * d ≤ 3 * (c + d) ∧
          ((k : ℝ) + (a + b) - (c + d) - 2) * d ≤ 2 * (c + d)) := by
      rcases hcond with h1 | h2 | ⟨h3, h4⟩
      · left; push_cast at h1; nlinarith
      · right; left; push_cast at h2; nlinarith
      · right; right; push_cast at h3 h4; exact ⟨by nlinarith, by nlinarith⟩
    have hprev := ih hcond_prev
    have hstop : pullFirst (k + 1) c (d + 1) a b - pullSecond (k + 1) c (d + 1) a b ≤ 0 := by
      have hm := monotone_gap (k + 1) c (d + 1) c d a b hc hd ha hb le_rfl (by linarith)
      rw [swap_gap (k + 1) c d a b] at hm
      linarith
    have hcomp := compare_histories_highp (k + 1) a b c d ha hb hc hd he hs hcond
      (k + 1) 1 0 0 0 (by omega) (by norm_num; positivity) (by norm_num)
    simp only [Nat.cast_one, Nat.cast_zero, add_zero] at hcomp
    rw [← sub_nonneg, symmetric_exchange (k + 1) a b c d (by positivity) (by positivity)]
    dsimp only
    rw [max_eq_right hstop, mul_zero, add_zero, he]
    have h1 : 0 ≤ (1 - c / (c + d)) *
        max (pullFirst (k + 1) a (b + 1) c d - pullSecond (k + 1) a (b + 1) c d) 0 := by
      rw [compl_prob_eq hc hd]
      exact mul_nonneg (by positivity) (le_max_right _ _)
    have h2 : c / (c + d) *
        max (pullFirst (k + 1) (c + 1) d a b - pullSecond (k + 1) (c + 1) d a b) 0 ≤
        c / (c + d) *
        max (pullFirst (k + 1) (a + 1) b c d - pullSecond (k + 1) (a + 1) b c d) 0 :=
      mul_le_mul_of_nonneg_left (max_le_max_right _ hcomp) (by positivity)
    linarith

/-- Bounded effective slack outside the finite-range and high-mean regimes:
horizon catch-up stays within the one-failure mean bound, so only multi-failure
opponent histories remain open. -/
def H1 : Prop :=
  ∀ (k : ℕ) (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d →
    a / (a + b) = c / (c + d) → a + b < c + d → c + d + 5 < a + b + ((k : ℝ) + 1) →
    (c + d) / (c + d + ((k : ℝ) + 1)) < ((k : ℝ) + 1) * (a + b) / (a + b + 1) →
    1 < ((k : ℝ) + 1) * (c / (c + d)) →
    (b / (a + b) * (c + d + 1 + k) / (d + k)) * ((c + d) / (c + d + 1)) <
      (1 + k * (c / (c + d))) * ((a + b) / (a + b + 1)) →
    2 * (c + d) ≤ ((k : ℝ) - 2) * d →
    2 * c < ((k : ℝ) + (a + b) - (c + d)) * d →
    3 * (c + d) < ((k : ℝ) + 1) * d →
    ((k : ℝ) + (a + b) - (c + d) - 2) * d ≤ 2 * (c + d) →
    pullSecond (k + 1) a b c d ≤ pullFirst (k + 1) a b c d

/-- Large effective slack outside the finite-range and high-mean regimes:
the horizon exceeds the concentration gap by more than 4 + 2/(1 - p). -/
def H2 : Prop :=
  ∀ (k : ℕ) (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d →
    a / (a + b) = c / (c + d) → a + b < c + d → c + d + 5 < a + b + ((k : ℝ) + 1) →
    (c + d) / (c + d + ((k : ℝ) + 1)) < ((k : ℝ) + 1) * (a + b) / (a + b + 1) →
    1 < ((k : ℝ) + 1) * (c / (c + d)) →
    (b / (a + b) * (c + d + 1 + k) / (d + k)) * ((c + d) / (c + d + 1)) <
      (1 + k * (c / (c + d))) * ((a + b) / (a + b + 1)) →
    2 * (c + d) < ((k : ℝ) + (a + b) - (c + d) - 2) * d →
    pullSecond (k + 1) a b c d ≤ pullFirst (k + 1) a b c d

theorem main : H1 → H2 → OMA.R_finance_berry_two_armed_bandit_R3_H2_R1.H2 := by
  intro hbounded hlarge k a b c d ha hb hc hd he hs ht hui hp hw
  rcases le_or_gt (a + b + ((k : ℝ) + 1)) (c + d + 5) with hfr | hfr
  · exact finite_range_5 (k + 1) a b c d ha hb hc hd hs.le he.symm.le
      (by push_cast; exact hfr)
  · rcases lt_or_ge (((k : ℝ) - 2) * d) (2 * (c + d)) with hc2 | hc2
    · exact high_mean_region k a b c d ha hb hc hd he hs (Or.inl hc2)
    · rcases le_or_gt (((k : ℝ) + (a + b) - (c + d)) * d) (2 * c) with hc3 | hc3
      · exact high_mean_region k a b c d ha hb hc hd he hs (Or.inr (Or.inl hc3))
      · rcases le_or_gt (((k : ℝ) + (a + b) - (c + d) - 2) * d) (2 * (c + d)) with hslack | hslack
        · rcases le_or_gt (((k : ℝ) + 1) * d) (3 * (c + d)) with hc4 | hc4
          · exact high_mean_region k a b c d ha hb hc hd he hs (Or.inr (Or.inr ⟨hc4, hslack⟩))
          · exact hbounded k a b c d ha hb hc hd he hs hfr hui hp hw hc2 hc3 hc4 hslack
        · exact hlarge k a b c d ha hb hc hd he hs hfr hui hp hw hslack

end OMA.R_finance_berry_two_armed_bandit_R3_H2_R1_H2_R1
