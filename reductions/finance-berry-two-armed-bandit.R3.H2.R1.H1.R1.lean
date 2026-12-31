import OMAReductions.R_finance_berry_two_armed_bandit_R3_H2_R1
import Mathlib

-- Credit: @CainMinami
-- Uses the exchange identity and monotonicity lemmas from R3 (@JasonZhu314, after @TommyMaHaoKun)
-- and the unit-weight region setup from R3.H2.R1 (@Magicalliuning).
-- This proves the equal-mean Berry inequality in the unit-weight regime (k+1)*p <= 1 whenever
-- the quadratic no-switch bound holds, covering every horizon through k <= 16 (18 pulls)
-- and all sufficiently large concentrations.
namespace OMA.R_finance_berry_two_armed_bandit_R3_H2_R1_H1_R1

open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3
  (symmetric_exchange monotone_gap swap_gap avg_le between_means)

private lemma compl_prob_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    1 - x / (x + y) = y / (x + y) := by
  have hxy : x + y ≠ 0 := by linarith
  field_simp
  ring

private lemma martingale_mean {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x / (x + y) * ((x + 1) / (x + 1 + y)) +
      (1 - x / (x + y)) * (x / (x + (y + 1))) = x / (x + y) := by
  rw [compl_prob_eq hx hy, show x + 1 + y = x + y + 1 by ring,
    show x + (y + 1) = x + y + 1 by ring]
  have h1 : x + y ≠ 0 := by linarith
  have h2 : x + y + 1 ≠ 0 := by linarith
  field_simp
  ring

private lemma value_ge_stay (n : ℕ) (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (n : ℝ) * (a / (a + b)) ≤ value n a b c d := by
  induction n generalizing a b c d with
  | zero => simp [value]
  | succ n ih =>
    change (↑(n + 1) : ℝ) * (a / (a + b)) ≤ max (pullFirst n a b c d) (pullSecond n a b c d)
    refine le_trans ?_ (le_max_left _ _)
    unfold pullFirst
    have h1 := ih (a + 1) b c d (by linarith) hb
    have h2 := ih a (b + 1) c d ha (by linarith)
    have hstep :
        a / (a + b) * (1 + (n : ℝ) * ((a + 1) / (a + 1 + b))) +
        b / (a + b) * ((n : ℝ) * (a / (a + (b + 1)))) ≤
        a / (a + b) * (1 + value n (a + 1) b c d) +
        b / (a + b) * value n a (b + 1) c d := by
      have hp : 0 ≤ a / (a + b) := by positivity
      have hq : 0 ≤ b / (a + b) := by positivity
      nlinarith
    refine le_trans ?_ hstep
    rw [← compl_prob_eq ha hb, Nat.cast_succ]
    have hm := martingale_mean ha hb
    nlinarith

private lemma pullFirst_ge_stay (n : ℕ) (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ((n : ℝ) + 1) * (a / (a + b)) ≤ pullFirst n a b c d := by
  unfold pullFirst
  have h1 := value_ge_stay n (a + 1) b c d (by linarith) hb
  have h2 := value_ge_stay n a (b + 1) c d ha (by linarith)
  have hstep :
      a / (a + b) * (1 + (n : ℝ) * ((a + 1) / (a + 1 + b))) +
      b / (a + b) * ((n : ℝ) * (a / (a + (b + 1)))) ≤
      a / (a + b) * (1 + value n (a + 1) b c d) +
      b / (a + b) * value n a (b + 1) c d := by
    have hp : 0 ≤ a / (a + b) := by positivity
    have hq : 0 ≤ b / (a + b) := by positivity
    nlinarith
  refine le_trans ?_ hstep
  rw [← compl_prob_eq ha hb]
  have hm := martingale_mean ha hb
  nlinarith

private lemma shifted_le_right {p x y : ℝ} (hp1 : p < 1) (hpx : p ≤ x) (hy1 : y ≤ 1) :
    y ≤ x + (1 - x) * ((y - p) / (1 - p)) := by
  have h1p : 0 < 1 - p := by linarith
  have hdiff :
      x + (1 - x) * ((y - p) / (1 - p)) - y = (x - p) * (1 - y) / (1 - p) := by
    field_simp
    ring
  have hnn : 0 ≤ (x - p) * (1 - y) / (1 - p) := div_nonneg (mul_nonneg (by linarith) (by linarith)) h1p.le
  linarith

private lemma shifted_le_left {p x y : ℝ} (hp1 : p < 1) (hx1 : x ≤ 1) (hpy : p ≤ y) :
    x ≤ x + (1 - x) * ((y - p) / (1 - p)) := by
  have hnn : 0 ≤ (1 - x) * ((y - p) / (1 - p)) :=
    mul_nonneg (by linarith) (div_nonneg (by linarith) (by linarith))
  linarith

/-- Shifted union upper bound when both arms stay above the baseline mean p
through all remaining observations. -/
private lemma value_le_shifted (n : ℕ) (a b x y p : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y)
    (hp1 : p < 1)
    (hpa : p ≤ a / (a + b + (n : ℝ)))
    (hpx : p ≤ x / (x + y + (n : ℝ))) :
    value n a b x y ≤
      (n : ℝ) * (a / (a + b) + (1 - a / (a + b)) * ((x / (x + y) - p) / (1 - p))) := by
  induction n generalizing a b x y with
  | zero => simp [value]
  | succ n ih =>
    change max (pullFirst n a b x y) (pullSecond n a b x y) ≤ _
    have hab : 0 < a + b := by linarith
    have hxy : 0 < x + y := by linarith
    have hpa0 : p ≤ a / (a + b) :=
      hpa.trans (div_le_div_of_nonneg_left ha.le hab (by linarith [Nat.cast_nonneg (α := ℝ) (n + 1)]))
    have hpx0 : p ≤ x / (x + y) :=
      hpx.trans (div_le_div_of_nonneg_left hx.le hxy (by linarith [Nat.cast_nonneg (α := ℝ) (n + 1)]))
    have ha1 : a / (a + b) ≤ 1 := (div_le_one hab).mpr (by linarith)
    have hx1 : x / (x + y) ≤ 1 := (div_le_one hxy).mpr (by linarith)
    have hpa_s : p ≤ (a + 1) / (a + 1 + b + (n : ℝ)) := by
      rw [show a + 1 + b + (n : ℝ) = a + b + (↑(n + 1) : ℝ) by push_cast; ring]
      exact hpa.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
    have hpa_f : p ≤ a / (a + (b + 1) + (n : ℝ)) := by
      rwa [show a + (b + 1) + (n : ℝ) = a + b + (↑(n + 1) : ℝ) by push_cast; ring]
    have hpx_same : p ≤ x / (x + y + (n : ℝ)) := by
      refine hpx.trans (div_le_div_of_nonneg_left hx.le (by positivity) ?_)
      push_cast
      linarith
    have hpa_same : p ≤ a / (a + b + (n : ℝ)) := by
      refine hpa.trans (div_le_div_of_nonneg_left ha.le (by positivity) ?_)
      push_cast
      linarith
    have hpx_s : p ≤ (x + 1) / (x + 1 + y + (n : ℝ)) := by
      rw [show x + 1 + y + (n : ℝ) = x + y + (↑(n + 1) : ℝ) by push_cast; ring]
      exact hpx.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
    have hpx_f : p ≤ x / (x + (y + 1) + (n : ℝ)) := by
      rwa [show x + (y + 1) + (n : ℝ) = x + y + (↑(n + 1) : ℝ) by push_cast; ring]
    apply max_le
    · unfold pullFirst
      rw [← compl_prob_eq ha hb]
      have h1 := ih (a + 1) b x y (by linarith) hb hx hy hpa_s hpx_same
      have h2 := ih a (b + 1) x y ha (by linarith) hx hy hpa_f hpx_same
      have hm1 : 0 ≤ a / (a + b) := by positivity
      have hm0 : 0 ≤ 1 - a / (a + b) := by linarith
      have hcomb :
          a / (a + b) * (1 + value n (a + 1) b x y) +
          (1 - a / (a + b)) * value n a (b + 1) x y ≤
          a / (a + b) * (1 + (n : ℝ) * ((a + 1) / (a + 1 + b) +
            (1 - (a + 1) / (a + 1 + b)) * ((x / (x + y) - p) / (1 - p)))) +
          (1 - a / (a + b)) * ((n : ℝ) * (a / (a + (b + 1)) +
            (1 - a / (a + (b + 1))) * ((x / (x + y) - p) / (1 - p)))) := by
        nlinarith
      have hmart := martingale_mean ha hb
      have halg :
          a / (a + b) * (1 + (n : ℝ) * ((a + 1) / (a + 1 + b) +
            (1 - (a + 1) / (a + 1 + b)) * ((x / (x + y) - p) / (1 - p)))) +
          (1 - a / (a + b)) * ((n : ℝ) * (a / (a + (b + 1)) +
            (1 - a / (a + (b + 1))) * ((x / (x + y) - p) / (1 - p)))) =
          a / (a + b) + (n : ℝ) * (a / (a + b) +
            (1 - a / (a + b)) * ((x / (x + y) - p) / (1 - p))) := by
        linear_combination (n : ℝ) * (1 - (x / (x + y) - p) / (1 - p)) * hmart
      have hle := shifted_le_left hp1 ha1 hpx0
      rw [Nat.cast_succ]
      linarith
    · unfold pullSecond
      rw [← compl_prob_eq hx hy]
      have h1 := ih a b (x + 1) y ha hb (by linarith) hy hpa_same hpx_s
      have h2 := ih a b x (y + 1) ha hb hx (by linarith) hpa_same hpx_f
      have hm1 : 0 ≤ x / (x + y) := by positivity
      have hm0 : 0 ≤ 1 - x / (x + y) := by linarith
      have hcomb :
          x / (x + y) * (1 + value n a b (x + 1) y) +
          (1 - x / (x + y)) * value n a b x (y + 1) ≤
          x / (x + y) * (1 + (n : ℝ) * (a / (a + b) +
            (1 - a / (a + b)) * (((x + 1) / (x + 1 + y) - p) / (1 - p)))) +
          (1 - x / (x + y)) * ((n : ℝ) * (a / (a + b) +
            (1 - a / (a + b)) * ((x / (x + (y + 1)) - p) / (1 - p)))) := by
        nlinarith
      have hmart := martingale_mean hx hy
      have halg :
          x / (x + y) * (1 + (n : ℝ) * (a / (a + b) +
            (1 - a / (a + b)) * (((x + 1) / (x + 1 + y) - p) / (1 - p)))) +
          (1 - x / (x + y)) * ((n : ℝ) * (a / (a + b) +
            (1 - a / (a + b)) * ((x / (x + (y + 1)) - p) / (1 - p)))) =
          x / (x + y) + (n : ℝ) * (a / (a + b) +
            (1 - a / (a + b)) * ((x / (x + y) - p) / (1 - p))) := by
        linear_combination (n : ℝ) * ((1 - a / (a + b)) / (1 - p)) * hmart
      have hle := shifted_le_right hp1 hpa0 hx1
      rw [Nat.cast_succ]
      linarith

private lemma excess_ratio_le {c d d' : ℝ} (hc : 0 < c) (hd : 0 < d) (hdd' : d + 1 ≤ d') :
    ((c + 1) / (c + 1 + d') - c / (c + d)) / (1 - c / (c + d)) ≤
      d / ((c + d) * (c + d + 2)) := by
  have hcd : 0 < c + d := by linarith
  have hcd2 : 0 < c + d + 2 := by linarith
  have hcd' : 0 < c + 1 + d' := by linarith
  rw [compl_prob_eq hc hd]
  have hid :
      ((c + 1) / (c + 1 + d') - c / (c + d)) / (d / (c + d)) =
        (d - c * (d' - d)) / (d * (c + 1 + d')) := by
    field_simp
    ring
  rw [hid]
  by_cases hnum : 0 ≤ d - c * (d' - d)
  · have hstep1 : (d - c * (d' - d)) / (d * (c + 1 + d')) ≤ (d - c) / (d * (c + d + 2)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : d - c * (d' - d) ≤ d - c := by nlinarith
      have h2 : d * (c + d + 2) ≤ d * (c + 1 + d') := by nlinarith
      exact mul_le_mul h1 h2 (by positivity) (by linarith)
    have hstep2 : (d - c) / (d * (c + d + 2)) ≤ d / ((c + d) * (c + d + 2)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (sq_nonneg c) hcd2.le]
    exact hstep1.trans hstep2
  · have hle0 : (d - c * (d' - d)) / (d * (c + 1 + d')) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    exact hle0.trans (by positivity)

/-- Under the quadratic no-switch bound, once arm 1 has at least one success
and arm 2 has at least one failure, staying on arm 1 is optimal. -/
private lemma no_switch_failed (k : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : a / (a + b) = c / (c + d))
    (hp : ((k : ℝ) + 1) * (c / (c + d)) ≤ 1)
    (hquad : ∀ x : ℝ, 0 ≤ x → x + 1 ≤ (k : ℝ) →
      c * d * ((k : ℝ) - 1 - x) * (b + x) ≤
        (c + d) * (c + d + 2) * ((c + d + 1) * (a + 1) - c * (a + b + 1 + x))) :
    ∀ (m : ℕ) (A B d' : ℝ), a + 1 ≤ A → b ≤ B → d + 1 ≤ d' →
      (B - b) + (d' - d) + (m : ℝ) ≤ (k : ℝ) + 1 →
      value m A B c d' ≤ (m : ℝ) * (A / (A + B)) := by
  intro m
  induction m with
  | zero =>
    intro A B d' _ _ _ _
    simp [value]
  | succ r ih =>
    intro A B d' hA hB hd' hsum
    have hApos : 0 < A := by linarith
    have hBpos : 0 < B := by linarith
    have hd'pos : 0 < d' := by linarith
    have hAB : 0 < A + B := by linarith
    have hcd' : 0 < c + d' := by linarith
    change max (pullFirst r A B c d') (pullSecond r A B c d') ≤ _
    apply max_le
    · unfold pullFirst
      rw [← compl_prob_eq hApos hBpos]
      have h1 := ih (A + 1) B d' (by linarith) hB hd' (by push_cast at hsum; linarith)
      have h2 := ih A (B + 1) d' hA (by linarith) hd' (by push_cast at hsum; linarith)
      have hm1 : 0 ≤ A / (A + B) := by positivity
      have hm0 : 0 ≤ 1 - A / (A + B) := by rw [compl_prob_eq hApos hBpos]; positivity
      have hcomb :
          A / (A + B) * (1 + value r (A + 1) B c d') +
          (1 - A / (A + B)) * value r A (B + 1) c d' ≤
          A / (A + B) * (1 + (r : ℝ) * ((A + 1) / (A + 1 + B))) +
          (1 - A / (A + B)) * ((r : ℝ) * (A / (A + (B + 1)))) := by
        nlinarith
      have hmart := martingale_mean hApos hBpos
      rw [Nat.cast_succ]
      nlinarith
    · unfold pullSecond
      rw [← compl_prob_eq hc hd'pos]
      have hfail := ih A B (d' + 1) hA hB (by linarith) (by push_cast at hsum; linarith)
      set p := c / (c + d)
      have hp1 : p < 1 := by
        dsimp only [p]
        rw [div_lt_one (by linarith)]
        linarith
      have hpa_k : p ≤ (a + 1) / (a + b + ((k : ℝ) + 1)) := by
        rw [← he, div_le_div_iff₀ (by linarith) (by positivity)]
        have hpk : ((k : ℝ) + 1) * a ≤ a + b := by
          have hp' : ((k : ℝ) + 1) * a / (a + b) ≤ 1 := by
            rw [mul_div_assoc, he]
            exact hp
          have hle := (div_le_iff₀ (by linarith : 0 < a + b)).mp hp'
          linarith
        nlinarith
      have hpc_k : p ≤ (c + 1) / (c + d + ((k : ℝ) + 1)) := by
        dsimp only [p]
        rw [div_le_div_iff₀ (by linarith) (by positivity)]
        have hpk : ((k : ℝ) + 1) * c ≤ c + d := by
          have hp' : ((k : ℝ) + 1) * c / (c + d) ≤ 1 := by
            rw [mul_div_assoc]
            exact hp
          have hle := (div_le_iff₀ (by linarith : 0 < c + d)).mp hp'
          linarith
        nlinarith
      have hpa_r : p ≤ A / (A + B + (r : ℝ)) := by
        have h1 : (a + 1) / (a + 1 + B + (r : ℝ)) ≤ A / (A + B + (r : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have h2 : (a + 1) / (a + b + ((k : ℝ) + 1)) ≤ (a + 1) / (a + 1 + B + (r : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by push_cast at hsum; linarith)
        exact hpa_k.trans (h2.trans h1)
      have hpc_r : p ≤ (c + 1) / (c + 1 + d' + (r : ℝ)) := by
        refine hpc_k.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
        push_cast at hsum
        linarith
      have hsucc := value_le_shifted r A B (c + 1) d' p hApos hBpos (by linarith) hd'pos
        hp1 hpa_r hpc_r
      have hmc0 : 0 ≤ c / (c + d') := by positivity
      have hmd0 : 0 ≤ 1 - c / (c + d') := by rw [compl_prob_eq hc hd'pos]; positivity
      have hcomb :
          c / (c + d') * (1 + value r A B (c + 1) d') +
          (1 - c / (c + d')) * value r A B c (d' + 1) ≤
          c / (c + d') * (1 + (r : ℝ) * (A / (A + B) +
            (1 - A / (A + B)) * (((c + 1) / (c + 1 + d') - p) / (1 - p)))) +
          (1 - c / (c + d')) * ((r : ℝ) * (A / (A + B))) := by
        nlinarith
      have hmargin :
          c / (c + d') * ((r : ℝ) * (1 - A / (A + B)) *
            (((c + 1) / (c + 1 + d') - p) / (1 - p))) ≤
            A / (A + B) - c / (c + d') := by
        have hx0 : 0 ≤ B - b := by linarith
        have hxk : (B - b) + 1 ≤ (k : ℝ) := by push_cast at hsum; linarith
        have hrk : (r : ℝ) ≤ (k : ℝ) - 1 - (B - b) := by push_cast at hsum; linarith
        have hq := hquad (B - b) hx0 hxk
        have hrat := excess_ratio_le hc hd hd'
        have hm1_ge : (a + 1) / (a + 1 + B) ≤ A / (A + B) := by
          rw [div_le_div_iff₀ (by positivity) hAB]
          nlinarith
        have h1m1_le : 1 - A / (A + B) ≤ B / (a + 1 + B) := by
          have : 1 - (a + 1) / (a + 1 + B) = B / (a + 1 + B) := by
            have : 0 < a + 1 + B := by linarith
            field_simp
            ring
          linarith
        have hm2_le : c / (c + d') ≤ c / (c + d + 1) :=
          div_le_div_of_nonneg_left hc.le (by positivity) (by linarith)
        have h1m1_nn : 0 ≤ 1 - A / (A + B) := by rw [compl_prob_eq hApos hBpos]; positivity
        have hstep1 :
            c / (c + d') * ((r : ℝ) * (1 - A / (A + B)) *
              (((c + 1) / (c + 1 + d') - p) / (1 - p))) ≤
            c / (c + d + 1) * (((k : ℝ) - 1 - (B - b)) * (B / (a + 1 + B)) *
              (d / ((c + d) * (c + d + 2)))) := by
          have hA1 : (r : ℝ) * (1 - A / (A + B)) * (((c + 1) / (c + 1 + d') - p) / (1 - p)) ≤
              (r : ℝ) * (1 - A / (A + B)) * (d / ((c + d) * (c + d + 2))) :=
            mul_le_mul_of_nonneg_left hrat (by positivity)
          have hA2 : (r : ℝ) * (1 - A / (A + B)) ≤ ((k : ℝ) - 1 - (B - b)) * (B / (a + 1 + B)) :=
            mul_le_mul hrk h1m1_le h1m1_nn (by linarith)
          have hA3 : (r : ℝ) * (1 - A / (A + B)) * (d / ((c + d) * (c + d + 2))) ≤
              ((k : ℝ) - 1 - (B - b)) * (B / (a + 1 + B)) * (d / ((c + d) * (c + d + 2))) :=
            mul_le_mul_of_nonneg_right hA2 (by positivity)
          have hA4 : 0 ≤ ((k : ℝ) - 1 - (B - b)) * (B / (a + 1 + B)) *
              (d / ((c + d) * (c + d + 2))) := by
            have : 0 ≤ (k : ℝ) - 1 - (B - b) := by linarith
            positivity
          exact (mul_le_mul_of_nonneg_left (hA1.trans hA3) hmc0).trans
            (mul_le_mul_of_nonneg_right hm2_le hA4)
        have hstep2 :
            c / (c + d + 1) * (((k : ℝ) - 1 - (B - b)) * (B / (a + 1 + B)) *
              (d / ((c + d) * (c + d + 2)))) ≤
            (a + 1) / (a + 1 + B) - c / (c + d + 1) := by
          have hd1 : 0 < c + d + 1 := by linarith
          have hd2 : 0 < c + d + 2 := by linarith
          have hcd0 : 0 < c + d := by linarith
          have haB : 0 < a + 1 + B := by linarith
          have hsub :
              (a + 1) / (a + 1 + B) - c / (c + d + 1) -
                c / (c + d + 1) * (((k : ℝ) - 1 - (B - b)) * (B / (a + 1 + B)) *
                  (d / ((c + d) * (c + d + 2)))) =
              ((c + d) * (c + d + 2) * ((c + d + 1) * (a + 1) - c * (a + 1 + B)) -
                c * d * ((k : ℝ) - 1 - (B - b)) * B) /
                ((c + d) * (c + d + 1) * (c + d + 2) * (a + 1 + B)) := by
            field_simp
          have hnum : 0 ≤ (c + d) * (c + d + 2) * ((c + d + 1) * (a + 1) - c * (a + 1 + B)) -
              c * d * ((k : ℝ) - 1 - (B - b)) * B := by
            have hB1 : b + (B - b) = B := by ring
            have hB2 : a + b + 1 + (B - b) = a + 1 + B := by ring
            rw [hB1, hB2] at hq
            linarith
          have hdiv : 0 ≤ ((c + d) * (c + d + 2) * ((c + d + 1) * (a + 1) - c * (a + 1 + B)) -
              c * d * ((k : ℝ) - 1 - (B - b)) * B) /
              ((c + d) * (c + d + 1) * (c + d + 2) * (a + 1 + B)) :=
            div_nonneg hnum (by positivity)
          linarith
        linarith
      rw [Nat.cast_succ]
      linarith

/-- Unconditional history comparison when both arms stay above the extra mass mean u/(u+v)
for all remaining observations. -/
private lemma compare_above (n : ℕ) :
    ∀ (a b c d u v : ℝ), 0 < a → 0 < b → 0 < c → 0 < d → 0 < u → 0 < v →
    u / (u + v) ≤ a / (a + b + (n : ℝ)) →
    u / (u + v) ≤ c / (c + d + (n : ℝ)) →
    pullFirst n (a + u) (b + v) c d - pullSecond n (a + u) (b + v) c d ≤
      pullFirst n a b (c + u) (d + v) - pullSecond n a b (c + u) (d + v) := by
  induction n with
  | zero =>
    intro a b c d u v ha hb hc hd hu hv hma hmc
    simp only [Nat.cast_zero, add_zero] at hma hmc
    simpa [pullFirst, pullSecond, value] using
      sub_le_sub (between_means ha hb hu hv hma).2 (between_means hc hd hu hv hmc).2
  | succ n ih =>
    intro a b c d u v ha hb hc hd hu hv hma hmc
    have hma0 : u / (u + v) ≤ a / (a + b) :=
      hma.trans (div_le_div_of_nonneg_left ha.le (by positivity)
        (by linarith [Nat.cast_nonneg (α := ℝ) (n + 1)]))
    have hmc0 : u / (u + v) ≤ c / (c + d) :=
      hmc.trans (div_le_div_of_nonneg_left hc.le (by positivity)
        (by linarith [Nat.cast_nonneg (α := ℝ) (n + 1)]))
    have hma_s : u / (u + v) ≤ (a + 1) / (a + 1 + b + (n : ℝ)) := by
      rw [show a + 1 + b + (n : ℝ) = a + b + (↑(n + 1) : ℝ) by push_cast; ring]
      exact hma.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
    have hma_f : u / (u + v) ≤ a / (a + (b + 1) + (n : ℝ)) := by
      rwa [show a + (b + 1) + (n : ℝ) = a + b + (↑(n + 1) : ℝ) by push_cast; ring]
    have hmc_s : u / (u + v) ≤ (c + 1) / (c + 1 + d + (n : ℝ)) := by
      rw [show c + 1 + d + (n : ℝ) = c + d + (↑(n + 1) : ℝ) by push_cast; ring]
      exact hmc.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
    have hmc_f : u / (u + v) ≤ c / (c + (d + 1) + (n : ℝ)) := by
      rwa [show c + (d + 1) + (n : ℝ) = c + d + (↑(n + 1) : ℝ) by push_cast; ring]
    have hma_same : u / (u + v) ≤ a / (a + b + (n : ℝ)) := by
      refine hma.trans (div_le_div_of_nonneg_left ha.le (by positivity) ?_)
      push_cast; linarith
    have hmc_same : u / (u + v) ≤ c / (c + d + (n : ℝ)) := by
      refine hmc.trans (div_le_div_of_nonneg_left hc.le (by positivity) ?_)
      push_cast; linarith
    rw [symmetric_exchange n _ _ _ _ (by positivity) (by positivity),
      symmetric_exchange n a b (c + u) (d + v) (by positivity) (by positivity)]
    dsimp only
    apply sub_le_sub
    · apply avg_le (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
        (between_means ha hb hu hv hma0).2
      · rw [show a + u + 1 = a + 1 + u by ring]
        exact max_le_max_right _ (ih (a + 1) b c d u v (by linarith) hb hc hd hu hv hma_s hmc_same)
      · rw [show b + v + 1 = b + 1 + v by ring]
        exact max_le_max_right _ (ih a (b + 1) c d u v ha (by linarith) hc hd hu hv hma_f hmc_same)
      · exact max_le_max_right _ (monotone_gap n _ _ _ _ _ _ ha hb (by positivity) (by positivity)
          (by linarith) (by linarith))
    · apply avg_le (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
        (between_means hc hd hu hv hmc0).2
      · rw [show c + u + 1 = c + 1 + u by ring]
        exact max_le_max_right _ (ih (c + 1) d a b u v (by linarith) hd ha hb hu hv hmc_s hma_same)
      · rw [show d + v + 1 = d + 1 + v by ring]
        exact max_le_max_right _ (ih c (d + 1) a b u v hc (by linarith) ha hb hu hv hmc_f hma_same)
      · exact max_le_max_right _ (monotone_gap n _ _ _ _ _ _ hc hd (by positivity) (by positivity)
          (by linarith) (by linarith))

/-- One-sided history comparison: arm 1 stays above p, arm 2 starts at mean p,
and a failure on arm 2 is dominated by no_switch_failed. -/
private lemma compare_one_above (k : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : a / (a + b) = c / (c + d)) (hs : a + b < c + d)
    (hp : ((k : ℝ) + 1) * (c / (c + d)) ≤ 1)
    (hquad : ∀ x : ℝ, 0 ≤ x → x + 1 ≤ (k : ℝ) →
      c * d * ((k : ℝ) - 1 - x) * (b + x) ≤
        (c + d) * (c + d + 2) * ((c + d + 1) * (a + 1) - c * (a + b + 1 + x))) :
    ∀ (m : ℕ) (x y : ℝ), a + 1 ≤ x → b ≤ y → (y - b) + (m : ℝ) ≤ (k : ℝ) →
      pullFirst m (x + (c - a)) (y + (d - b)) a b - pullSecond m (x + (c - a)) (y + (d - b)) a b ≤
        pullFirst m x y c d - pullSecond m x y c d := by
  have hab : 0 < a + b := by linarith
  have hcd : 0 < c + d := by linarith
  have hca : a < c := by
    have h1 : a = a / (a + b) * (a + b) := (div_mul_cancel₀ a hab.ne').symm
    have h2 : c = c / (c + d) * (c + d) := (div_mul_cancel₀ c hcd.ne').symm
    rw [h1, h2, he]
    exact mul_lt_mul_of_pos_left hs (by positivity)
  have hdb : b < d := by
    have he2 : b / (a + b) = d / (c + d) := by
      rw [← compl_prob_eq ha hb, ← compl_prob_eq hc hd, he]
    have h1 : b = b / (a + b) * (a + b) := (div_mul_cancel₀ b hab.ne').symm
    have h2 : d = d / (c + d) * (c + d) := (div_mul_cancel₀ d hcd.ne').symm
    rw [h1, h2, he2]
    exact mul_lt_mul_of_pos_left hs (by positivity)
  have hu : 0 < c - a := by linarith
  have hv : 0 < d - b := by linarith
  have huv : (c - a) / ((c - a) + (d - b)) = a / (a + b) := by
    rw [div_eq_div_iff (by linarith) hab.ne']
    have hcross : a * (c + d) = c * (a + b) := (div_eq_div_iff hab.ne' hcd.ne').mp he
    linarith
  have hpa_k : a / (a + b) ≤ (a + 1) / (a + b + ((k : ℝ) + 1)) := by
    rw [div_le_div_iff₀ hab (by positivity)]
    have hpk : ((k : ℝ) + 1) * a ≤ a + b := by
      have hp' : ((k : ℝ) + 1) * a / (a + b) ≤ 1 := by
        rw [mul_div_assoc, he]
        exact hp
      have hle := (div_le_iff₀ hab).mp hp'
      linarith
    nlinarith
  intro m
  induction m with
  | zero =>
    intro x y hx hy hsum
    have hxpos : 0 < x := by linarith
    have hypos : 0 < y := by linarith
    have hmx : (c - a) / ((c - a) + (d - b)) ≤ x / (x + y) := by
      rw [huv]
      have h1 : (a + 1) / (a + 1 + y) ≤ x / (x + y) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have h2 : (a + 1) / (a + b + ((k : ℝ) + 1)) ≤ (a + 1) / (a + 1 + y) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by simp at hsum; linarith)
      exact hpa_k.trans (h2.trans h1)
    have hbm := (between_means hxpos hypos hu hv hmx).2
    simpa [pullFirst, pullSecond, value, he] using hbm
  | succ n ih =>
    intro x y hx hy hsum
    have hxpos : 0 < x := by linarith
    have hypos : 0 < y := by linarith
    have hmx : (c - a) / ((c - a) + (d - b)) ≤ x / (x + y) := by
      rw [huv]
      have h1 : (a + 1) / (a + 1 + y) ≤ x / (x + y) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have h2 : (a + 1) / (a + b + ((k : ℝ) + 1)) ≤ (a + 1) / (a + 1 + y) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by push_cast at hsum; linarith)
      exact hpa_k.trans (h2.trans h1)
    rw [symmetric_exchange n _ _ _ _ (by positivity) (by positivity),
      symmetric_exchange n x y c d (by positivity) (by positivity)]
    dsimp only
    apply sub_le_sub
    · apply avg_le (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
        (between_means hxpos hypos hu hv hmx).2
      · rw [show x + (c - a) + 1 = (x + 1) + (c - a) by ring]
        exact max_le_max_right _ (ih (x + 1) y (by linarith) hy (by push_cast at hsum; linarith))
      · rw [show y + (d - b) + 1 = (y + 1) + (d - b) by ring]
        exact max_le_max_right _ (ih x (y + 1) hx (by linarith) (by push_cast at hsum; linarith))
      · exact max_le_max_right _ (monotone_gap n _ _ _ _ _ _ hxpos hypos hc hd
          (by linarith) (by linarith))
    · rw [← he]
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply max_le_max_right
        have hcomp := compare_above n (a + 1) b x y (c - a) (d - b)
          (by linarith) hb hxpos hypos hu hv
          (by
            rw [huv]
            refine hpa_k.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
            push_cast at hsum
            linarith)
          (by
            rw [huv]
            have h1 : (a + 1) / (a + 1 + y + (n : ℝ)) ≤ x / (x + y + (n : ℝ)) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
            have h2 : (a + 1) / (a + b + ((k : ℝ) + 1)) ≤ (a + 1) / (a + 1 + y + (n : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (by push_cast at hsum; linarith)
            exact hpa_k.trans (h2.trans h1))
        rwa [show a + 1 + (c - a) = c + 1 by ring, show b + (d - b) = d by ring] at hcomp
      · apply mul_le_mul_of_nonneg_left _ (by rw [compl_prob_eq ha hb]; positivity)
        have hval := no_switch_failed k a b c d ha hb hc hd he hp hquad
          (n + 1) x y (d + 1) hx hy le_rfl (by push_cast at hsum ⊢; linarith)
        have hstay := pullFirst_ge_stay n x y c (d + 1) hxpos hypos
        have hps : pullSecond n x y c (d + 1) ≤ value (n + 1) x y c (d + 1) := le_max_right _ _
        have hgap : pullFirst n c (d + 1) x y - pullSecond n c (d + 1) x y ≤ 0 := by
          rw [swap_gap n c (d + 1) x y]
          push_cast at hval
          linarith
        rw [max_eq_right hgap]
        exact le_max_right _ _

private lemma unit_weight_region (k : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : a / (a + b) = c / (c + d)) (hs : a + b < c + d)
    (hp : ((k : ℝ) + 1) * (c / (c + d)) ≤ 1)
    (hquad : ∀ x : ℝ, 0 ≤ x → x + 1 ≤ (k : ℝ) →
      c * d * ((k : ℝ) - 1 - x) * (b + x) ≤
        (c + d) * (c + d + 2) * ((c + d + 1) * (a + 1) - c * (a + b + 1 + x))) :
    pullSecond (k + 1) a b c d ≤ pullFirst (k + 1) a b c d := by
  induction k with
  | zero =>
    have hprev : pullSecond 0 a b c d ≤ pullFirst 0 a b c d := by
      simpa [pullFirst, pullSecond, value] using he.ge
    have hstop : pullFirst 0 c (d + 1) a b - pullSecond 0 c (d + 1) a b ≤ 0 := by
      have hm := monotone_gap 0 c (d + 1) c d a b hc hd ha hb le_rfl (by linarith)
      rw [swap_gap 0 c d a b] at hm
      linarith
    have hcomp := compare_one_above 0 a b c d ha hb hc hd he hs hp hquad 0 (a + 1) b
      le_rfl le_rfl (by norm_num)
    rw [show a + 1 + (c - a) = c + 1 by ring, show b + (d - b) = d by ring] at hcomp
    rw [← sub_nonneg, symmetric_exchange 0 a b c d (by positivity) (by positivity)]
    dsimp only
    rw [max_eq_right hstop, mul_zero, add_zero, he]
    have h1 : 0 ≤ (1 - c / (c + d)) * max (pullFirst 0 a (b + 1) c d - pullSecond 0 a (b + 1) c d) 0 := by
      rw [compl_prob_eq hc hd]
      exact mul_nonneg (by positivity) (le_max_right _ _)
    have h2 : c / (c + d) * max (pullFirst 0 (c + 1) d a b - pullSecond 0 (c + 1) d a b) 0 ≤
        c / (c + d) * max (pullFirst 0 (a + 1) b c d - pullSecond 0 (a + 1) b c d) 0 :=
      mul_le_mul_of_nonneg_left (max_le_max_right _ hcomp) (by positivity)
    linarith
  | succ k ih =>
    have hp_prev : ((k : ℝ) + 1) * (c / (c + d)) ≤ 1 := by
      have : ((k : ℝ) + 1) * (c / (c + d)) ≤ ((↑(k + 1) : ℝ) + 1) * (c / (c + d)) :=
        mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity)
      exact this.trans hp
    have hquad_prev : ∀ x : ℝ, 0 ≤ x → x + 1 ≤ (k : ℝ) →
        c * d * ((k : ℝ) - 1 - x) * (b + x) ≤
          (c + d) * (c + d + 2) * ((c + d + 1) * (a + 1) - c * (a + b + 1 + x)) := by
      intro x hx0 hxk
      have h1 := hquad x hx0 (by push_cast; linarith)
      have h2 : c * d * ((k : ℝ) - 1 - x) * (b + x) ≤
          c * d * ((↑(k + 1) : ℝ) - 1 - x) * (b + x) := by
        have hbx : 0 ≤ b + x := by linarith
        have hcdbx : 0 ≤ c * d * (b + x) := by positivity
        have hkstep : (k : ℝ) - 1 - x ≤ (↑(k + 1) : ℝ) - 1 - x := by push_cast; linarith
        nlinarith
      exact h2.trans h1
    have hprev := ih hp_prev hquad_prev
    have hstop : pullFirst (k + 1) c (d + 1) a b - pullSecond (k + 1) c (d + 1) a b ≤ 0 := by
      have hm := monotone_gap (k + 1) c (d + 1) c d a b hc hd ha hb le_rfl (by linarith)
      rw [swap_gap (k + 1) c d a b] at hm
      linarith
    have hcomp := compare_one_above (k + 1) a b c d ha hb hc hd he hs hp hquad
      (k + 1) (a + 1) b le_rfl le_rfl (by simp)
    rw [show a + 1 + (c - a) = c + 1 by ring, show b + (d - b) = d by ring] at hcomp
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

private lemma quad_of_vertex {k : ℕ} {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : a / (a + b) = c / (c + d))
    (hp : ((k : ℝ) + 1) * (c / (c + d)) ≤ 1)
    (hv : d * (b + (k : ℝ) - 1) ≤ (c + d) * (c + d + 2)) :
    ∀ x : ℝ, 0 ≤ x → x + 1 ≤ (k : ℝ) →
      c * d * ((k : ℝ) - 1 - x) * (b + x) ≤
        (c + d) * (c + d + 2) * ((c + d + 1) * (a + 1) - c * (a + b + 1 + x)) := by
  intro x _ hxk
  have hcross : a * (c + d) = c * (a + b) :=
    (div_eq_div_iff (by linarith) (by linarith)).mp he
  have hpk : ((k : ℝ) + 1) * c ≤ c + d := by
    have hp' : ((k : ℝ) + 1) * c / (c + d) ≤ 1 := by
      rw [mul_div_assoc]
      exact hp
    have hle := (div_le_iff₀ (by linarith : 0 < c + d)).mp hp'
    linarith
  have hend : 0 ≤ (c + d + 1) * (a + 1) - c * (a + b + (k : ℝ)) := by nlinarith
  have hT : 0 ≤ (c + d) * (c + d + 2) := by positivity
  have hslope : 0 ≤ (c + d) * (c + d + 2) - d * (b + x) := by nlinarith
  have hid :
      (c + d) * (c + d + 2) * ((c + d + 1) * (a + 1) - c * (a + b + 1 + x)) -
        c * d * ((k : ℝ) - 1 - x) * (b + x) =
      (c + d) * (c + d + 2) * ((c + d + 1) * (a + 1) - c * (a + b + (k : ℝ))) +
        c * ((k : ℝ) - 1 - x) * ((c + d) * (c + d + 2) - d * (b + x)) := by
    ring
  have hnn : 0 ≤ (c + d) * (c + d + 2) * ((c + d + 1) * (a + 1) - c * (a + b + (k : ℝ))) +
      c * ((k : ℝ) - 1 - x) * ((c + d) * (c + d + 2) - d * (b + x)) := by
    nlinarith [mul_nonneg hT hend, mul_nonneg (mul_nonneg hc.le (by linarith : 0 ≤ (k : ℝ) - 1 - x)) hslope]
  linarith

private lemma quad_of_disc {k : ℕ} {a b c d : ℝ}
    (hc : 0 < c) (hd : 0 < d)
    (hdisc : c * ((c + d) * (c + d + 2) + d * (b + (k : ℝ) - 1)) ^ 2 ≤
      4 * d * (c + d) * (c + d + 2) * (a + 1) * (d + 1)) :
    ∀ x : ℝ, 0 ≤ x → x + 1 ≤ (k : ℝ) →
      c * d * ((k : ℝ) - 1 - x) * (b + x) ≤
        (c + d) * (c + d + 2) * ((c + d + 1) * (a + 1) - c * (a + b + 1 + x)) := by
  intro x _ _
  have hid :
      4 * c * d * ((c + d) * (c + d + 2) * ((c + d + 1) * (a + 1) - c * (a + b + 1 + x)) -
        c * d * ((k : ℝ) - 1 - x) * (b + x)) =
      c * (4 * d * (c + d) * (c + d + 2) * (a + 1) * (d + 1) -
        c * ((c + d) * (c + d + 2) + d * (b + (k : ℝ) - 1)) ^ 2) +
      (c * (2 * d * x - ((c + d) * (c + d + 2) + d * ((k : ℝ) - 1 - b)))) ^ 2 := by
    ring
  have hsq : 0 ≤ (c * (2 * d * x - ((c + d) * (c + d + 2) + d * ((k : ℝ) - 1 - b)))) ^ 2 :=
    sq_nonneg _
  have h4cd : 0 < 4 * c * d := by positivity
  nlinarith

/-- Separated concentrations outside the quadratic no-switch region:
after one pull of arm 1, arm 1 still has mass at most arm 2. -/
def H1 : Prop :=
  ∀ (k : ℕ) (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d →
    a / (a + b) = c / (c + d) → a + b + 1 ≤ c + d → c + d + 4 < a + b + ((k : ℝ) + 1) →
    (c + d) / (c + d + ((k : ℝ) + 1)) < ((k : ℝ) + 1) * (a + b) / (a + b + 1) →
    ((k : ℝ) + 1) * (c / (c + d)) ≤ 1 →
    (c + d) / (c + d + 1) < (1 + k * (c / (c + d))) * ((a + b) / (a + b + 1)) →
    (c + d) * (c + d + 2) < d * (b + (k : ℝ) - 1) →
    4 * d * (c + d) * (c + d + 2) * (a + 1) * (d + 1) <
      c * ((c + d) * (c + d + 2) + d * (b + (k : ℝ) - 1)) ^ 2 →
    pullSecond (k + 1) a b c d ≤ pullFirst (k + 1) a b c d

/-- Close concentrations outside the quadratic no-switch region:
one pull of arm 1 reverses the mass ordering between the two arms. -/
def H2 : Prop :=
  ∀ (k : ℕ) (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d →
    a / (a + b) = c / (c + d) → a + b < c + d → c + d < a + b + 1 →
    c + d + 4 < a + b + ((k : ℝ) + 1) →
    (c + d) / (c + d + ((k : ℝ) + 1)) < ((k : ℝ) + 1) * (a + b) / (a + b + 1) →
    ((k : ℝ) + 1) * (c / (c + d)) ≤ 1 →
    (c + d) / (c + d + 1) < (1 + k * (c / (c + d))) * ((a + b) / (a + b + 1)) →
    (c + d) * (c + d + 2) < d * (b + (k : ℝ) - 1) →
    4 * d * (c + d) * (c + d + 2) * (a + 1) * (d + 1) <
      c * ((c + d) * (c + d + 2) + d * (b + (k : ℝ) - 1)) ^ 2 →
    pullSecond (k + 1) a b c d ≤ pullFirst (k + 1) a b c d

theorem main : H1 → H2 → OMA.R_finance_berry_two_armed_bandit_R3_H2_R1.H1 := by
  intro hsep_case hclose_case k a b c d ha hb hc hd he hs ht hui hp hw
  rcases le_or_gt (d * (b + (k : ℝ) - 1)) ((c + d) * (c + d + 2)) with hv | hv
  · exact unit_weight_region k a b c d ha hb hc hd he hs hp
      (quad_of_vertex ha hb hc hd he hp hv)
  · rcases le_or_gt
        (c * ((c + d) * (c + d + 2) + d * (b + (k : ℝ) - 1)) ^ 2)
        (4 * d * (c + d) * (c + d + 2) * (a + 1) * (d + 1)) with hdisc | hdisc
    · exact unit_weight_region k a b c d ha hb hc hd he hs hp
        (quad_of_disc hc hd hdisc)
    · rcases le_or_gt (a + b + 1) (c + d) with hsep | hclose
      · exact hsep_case k a b c d ha hb hc hd he hsep ht hui hp hw hv hdisc
      · exact hclose_case k a b c d ha hb hc hd he hs hclose ht hui hp hw hv hdisc

end OMA.R_finance_berry_two_armed_bandit_R3_H2_R1_H1_R1
