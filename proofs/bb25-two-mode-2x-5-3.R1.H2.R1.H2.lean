import OMAReductions.R_bb25_two_mode_2x_5_3_R1_H2_R1
import Mathlib

-- Credit: @GusEllerm

-- Credit: @GusEllerm
namespace BB25H2

open Finset

-- =========================================================================
-- Part 1: Exact fixed-point constants and elementary Real.log bounds
-- =========================================================================

private def S128 : ℕ := 340282366920938463463374607431768211456
private def S112 : ℕ := 5192296858534827628530496329220096
private def S68 : ℕ := 295147905179352825856
private def S72 : ℕ := 4722366482869645213696
private def SHIFT44 : ℕ := 17592186044416

private def LN2_LO : ℕ := 235865763225513294137944142764154484381
private def LN2_HI : ℕ := 235865763225513294137944142764154484424
private def LN3_LO : ℕ := 373838389916413667603494184660470824087
private def LN3_HI : ℕ := 373838389916413667603494184660470824161

private def ALPHA112 : ℕ := 3275974577425231393004560296940021
private def ALPHA68 : ℕ := 186217595081940964576
private def TWO3_68 : ℕ := 537310401901970502002
private def ALPHA72 : ℕ := 2979481521311055433220
private def INV3_72 : ℕ := 4298483215215764016022
private def MARGIN56 : ℕ := 4296
private def MARGIN55_72 : ℕ := 131072

private lemma S112_eq_mul : S112 = S68 * SHIFT44 := by decide
private lemma S72_eq_mul : S72 = S68 * 16 := by decide
private lemma S112_eq_pow : S112 = 2 ^ 112 := by decide
private lemma S68_eq_pow : S68 = 2 ^ 68 := by decide
private lemma S72_eq_pow : S72 = 2 ^ 72 := by decide
private lemma S128_eq_pow : S128 = 2 ^ 128 := by decide

private lemma S128_pos : (0 : ℝ) < S128 := by unfold S128; positivity
private lemma S112_pos : (0 : ℝ) < S112 := by unfold S112; positivity
private lemma S68_pos : (0 : ℝ) < S68 := by unfold S68; positivity
private lemma S72_pos : (0 : ℝ) < S72 := by unfold S72; positivity
private lemma four_alpha68_ge : 2 * S68 + S68 / 2 ≤ 4 * ALPHA68 := by decide
private lemma half_S68_mul : (S68 / 2) * 2 = S68 := by decide
private lemma forty_div_S68_le : (40 : ℝ) / S68 ≤ 1 / 100 := by unfold S68; norm_num
private lemma atanh8_rem_le : 2 * (1 / 16 : ℝ) ^ 17 / (17 * (15 / 16)) ≤ 1 / S68 := by
  unfold S68; norm_num

-- Elementary atanh series bounds via monotonicity on [0, t]
private lemma log_atanh_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (m : ℕ) :
    2 * ∑ j ∈ Finset.range m, t ^ (2 * j + 1) / (2 * j + 1 : ℝ) ≤
      Real.log ((1 + t) / (1 - t)) ∧
    Real.log ((1 + t) / (1 - t)) ≤
      2 * ∑ j ∈ Finset.range m, t ^ (2 * j + 1) / (2 * j + 1 : ℝ) +
      2 * t ^ (2 * m + 1) / ((2 * m + 1 : ℝ) * (1 - t ^ 2)) := by
  have h1mt : 0 < 1 - t ^ 2 := by nlinarith
  let P : ℝ → ℝ := fun x => 2 * ∑ j ∈ Finset.range m, x ^ (2 * j + 1) / (2 * j + 1 : ℝ)
  let f : ℝ → ℝ := fun x => Real.log ((1 + x) / (1 - x)) - P x
  have hf_deriv : ∀ x ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt f (2 * x ^ (2 * m) / (1 - x ^ 2)) x := by
    intro x hx
    have hx0 : 0 ≤ x := hx.1
    have hx1 : x < 1 := lt_of_le_of_lt hx.2 ht1
    have h1px : 1 + x ≠ 0 := by linarith
    have h1mx : 1 - x ≠ 0 := by linarith
    have h1mx2 : 1 - x ^ 2 ≠ 0 := by nlinarith
    have hlog : HasDerivAt (fun y => Real.log ((1 + y) / (1 - y)))
        (2 / (1 - x ^ 2)) x := by
      have hdiv : HasDerivAt (fun y => (1 + y) / (1 - y))
          ((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2) x :=
        ((hasDerivAt_id x).const_add 1).div ((hasDerivAt_id x).const_sub 1) h1mx
      refine (hdiv.log (div_ne_zero h1px h1mx)).congr_deriv ?_
      field_simp [h1px, h1mx, h1mx2]
      ring
    have hsum : HasDerivAt (fun y => ∑ j ∈ Finset.range m, y ^ (2 * j + 1) / (2 * j + 1 : ℝ))
        (∑ j ∈ Finset.range m, x ^ (2 * j)) x := by
      have hterm : ∀ j ∈ Finset.range m,
          HasDerivAt (fun y => y ^ (2 * j + 1) / (2 * j + 1 : ℝ)) (x ^ (2 * j)) x := by
        intro j _
        have hd := (hasDerivAt_pow (2 * j + 1) x).div_const (2 * j + 1 : ℝ)
        refine hd.congr_deriv ?_
        have hnz : (2 * j + 1 : ℝ) ≠ 0 := by positivity
        push_cast
        exact mul_div_cancel_left₀ (x ^ (2 * j)) hnz
      simpa using HasDerivAt.fun_sum hterm
    have hP : HasDerivAt P (2 * ∑ j ∈ Finset.range m, x ^ (2 * j)) x := hsum.const_mul 2
    refine (hlog.sub hP).congr_deriv ?_
    have hgeom : (∑ j ∈ Finset.range m, x ^ (2 * j)) * (1 - x ^ 2) = 1 - x ^ (2 * m) := by
      have h1 : ∀ j, x ^ (2 * j) = (x ^ 2) ^ j := fun j => by rw [← pow_mul]
      simp_rw [h1]
      rw [geom_sum_mul_neg, ← pow_mul]
    rw [eq_div_iff h1mx2, sub_mul, div_mul_cancel₀ _ h1mx2]
    linear_combination -2 * hgeom
  have hf_cont : ContinuousOn f (Set.Icc 0 t) :=
    fun x hx => (hf_deriv x hx).continuousAt.continuousWithinAt
  have hf0 : f 0 = 0 := by
    simp [f, P]
  constructor
  · have hmono : MonotoneOn f (Set.Icc 0 t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hf_cont
      · intro x hx
        exact (hf_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [(hf_deriv x (interior_subset hx)).deriv]
        rw [interior_Icc] at hx
        have hx0 : 0 ≤ x := le_of_lt hx.1
        have hx1 : x < 1 := lt_of_lt_of_le hx.2 (le_of_lt ht1)
        have : 0 < 1 - x ^ 2 := by nlinarith
        positivity
    have hle := hmono (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0
    linarith
  · let c : ℝ := 2 / ((2 * m + 1 : ℝ) * (1 - t ^ 2))
    let g : ℝ → ℝ := fun x => f x - c * x ^ (2 * m + 1)
    have hg_deriv : ∀ x ∈ Set.Icc (0 : ℝ) t,
        HasDerivAt g (2 * x ^ (2 * m) / (1 - x ^ 2) - 2 * x ^ (2 * m) / (1 - t ^ 2)) x := by
      intro x hx
      have hd1 := hf_deriv x hx
      have hd2 := (hasDerivAt_pow (2 * m + 1) x).const_mul c
      refine (hd1.sub hd2).congr_deriv ?_
      have hnz1 : (2 * m + 1 : ℝ) ≠ 0 := by positivity
      have hnz2 : 1 - t ^ 2 ≠ 0 := ne_of_gt h1mt
      dsimp only [c]
      push_cast
      field_simp [hnz1, hnz2]
    have hg_cont : ContinuousOn g (Set.Icc 0 t) :=
      fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt
    have hanti : AntitoneOn g (Set.Icc 0 t) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hg_cont
      · intro x hx
        exact (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [(hg_deriv x (interior_subset hx)).deriv]
        rw [interior_Icc] at hx
        have hx0 : 0 ≤ x := le_of_lt hx.1
        have hxt : x ≤ t := le_of_lt hx.2
        have h1mx2 : 0 < 1 - x ^ 2 := by nlinarith
        have hle_den : 1 - t ^ 2 ≤ 1 - x ^ 2 := by nlinarith
        have hdiv : 2 * x ^ (2 * m) / (1 - x ^ 2) ≤ 2 * x ^ (2 * m) / (1 - t ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) h1mt hle_den
        linarith
    have hle := hanti (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0
    have hg0 : g 0 = 0 := by simp [g, hf0]
    rw [hg0] at hle
    dsimp [g, f, c, P] at hle
    have hmul : 2 / ((2 * m + 1 : ℝ) * (1 - t ^ 2)) * t ^ (2 * m + 1) =
        2 * t ^ (2 * m + 1) / ((2 * m + 1 : ℝ) * (1 - t ^ 2)) := by ring
    linarith

private def atanhInvSum (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => atanhInvSum d m + (2 * S128) / ((2 * m + 1) * d ^ (2 * m + 1))

private lemma atanhInvSum_bounds (d m : ℕ) (hd : 2 ≤ d) :
    (atanhInvSum d m : ℝ) / S128 ≤
      2 * ∑ j ∈ Finset.range m, ((1 : ℝ) / d) ^ (2 * j + 1) / (2 * j + 1 : ℝ) ∧
    2 * ∑ j ∈ Finset.range m, ((1 : ℝ) / d) ^ (2 * j + 1) / (2 * j + 1 : ℝ) ≤
      ((atanhInvSum d m + m : ℕ) : ℝ) / S128 := by
  have hS : (0 : ℝ) < S128 := by unfold S128; positivity
  induction m with
  | zero => simp [atanhInvSum]
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hterm_eq : 2 * (((1 : ℝ) / d) ^ (2 * m + 1) / (2 * m + 1 : ℝ)) =
        (2 * (S128 : ℝ)) / (((2 * m + 1) * d ^ (2 * m + 1) : ℕ) : ℝ) / S128 := by
      have hd0 : (d : ℝ) ≠ 0 := by positivity
      have hm0 : (2 * m + 1 : ℝ) ≠ 0 := by positivity
      push_cast
      rw [one_div_pow]
      field_simp [ne_of_gt hS, hd0, hm0]
    let D : ℕ := (2 * m + 1) * d ^ (2 * m + 1)
    have hD_pos : 0 < D := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    have hD_r : (0 : ℝ) < D := by exact_mod_cast hD_pos
    have hdiv_lo : ((2 * S128 / D : ℕ) : ℝ) ≤ (2 * (S128 : ℝ)) / D := by
      rw [le_div_iff₀ hD_r]
      exact_mod_cast Nat.div_mul_le_self (2 * S128) D
    have hdiv_hi : (2 * (S128 : ℝ)) / D ≤ ((2 * S128 / D + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ hD_r]
      have hlt : 2 * S128 < (2 * S128 / D + 1) * D := by
        have := Nat.lt_div_mul_add hD_pos (a := 2 * S128)
        linarith
      exact_mod_cast hlt.le
    have hstep_lo : ((2 * S128 / D : ℕ) : ℝ) / S128 ≤
        2 * (((1 : ℝ) / d) ^ (2 * m + 1) / (2 * m + 1 : ℝ)) := by
      rw [hterm_eq]
      exact div_le_div_of_nonneg_right hdiv_lo hS.le
    have hstep_hi : 2 * (((1 : ℝ) / d) ^ (2 * m + 1) / (2 * m + 1 : ℝ)) ≤
        ((2 * S128 / D + 1 : ℕ) : ℝ) / S128 := by
      rw [hterm_eq]
      exact div_le_div_of_nonneg_right hdiv_hi hS.le
    constructor
    · simp only [atanhInvSum, Nat.cast_add, add_div]
      linarith [ih.1]
    · simp only [atanhInvSum, Nat.cast_add, add_div]
      push_cast [D] at ih hstep_hi ⊢
      rw [add_div] at ih hstep_hi
      linarith [ih.2, hstep_hi]

private lemma atanhInv_log_bounds (d m : ℕ) (hd : 2 ≤ d) :
    (atanhInvSum d m : ℝ) / S128 ≤ Real.log (((d : ℝ) + 1) / ((d : ℝ) - 1)) ∧
    Real.log (((d : ℝ) + 1) / ((d : ℝ) - 1)) ≤
      ((atanhInvSum d m + m +
        (2 * S128 * d * d) / ((2 * m + 1) * d ^ (2 * m + 1) * (d * d - 1)) + 1 : ℕ) : ℝ) / S128 := by
  have hd_r : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have ht0 : (0 : ℝ) ≤ 1 / d := by positivity
  have ht1 : (1 : ℝ) / d < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hrat : (1 + (1 : ℝ) / d) / (1 - (1 : ℝ) / d) = ((d : ℝ) + 1) / ((d : ℝ) - 1) := by
    have hd0 : (d : ℝ) ≠ 0 := by linarith
    have hdm1 : (d : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hd0, hdm1]
  have hmain := log_atanh_bounds ht0 ht1 m
  rw [hrat] at hmain
  have hsum := atanhInvSum_bounds d m hd
  have hS : (0 : ℝ) < S128 := by unfold S128; positivity
  constructor
  · linarith [hmain.1, hsum.1]
  · let D : ℕ := (2 * m + 1) * d ^ (2 * m + 1) * (d * d - 1)
    have hd2 : 1 ≤ d * d := by nlinarith
    have hd2_gt : 0 < d * d - 1 := by
      have : 4 ≤ d * d := by nlinarith
      omega
    have hD_pos : 0 < D := Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) hd2_gt
    have hD_r : (0 : ℝ) < D := by exact_mod_cast hD_pos
    have hrem_eq : 2 * ((1 : ℝ) / d) ^ (2 * m + 1) / ((2 * m + 1 : ℝ) * (1 - ((1 : ℝ) / d) ^ 2)) =
        ((2 * S128 * d * d : ℕ) : ℝ) / (D : ℝ) / S128 := by
      have hd0 : (d : ℝ) ≠ 0 := by linarith
      have hm0 : (2 * m + 1 : ℝ) ≠ 0 := by positivity
      have hd2_1 : (d : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
      have hDc : (D : ℝ) = (2 * m + 1 : ℝ) * (d : ℝ) ^ (2 * m + 1) * ((d : ℝ) * d - 1) := by
        dsimp [D]
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hd2]
        push_cast; ring
      rw [hDc]
      push_cast
      rw [one_div_pow, one_div_pow]
      field_simp [ne_of_gt hS, hd0, hm0, hd2_1]
    have hdiv_hi : ((2 * S128 * d * d : ℕ) : ℝ) / D ≤ ((2 * S128 * d * d / D + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ hD_r]
      have hlt : 2 * S128 * d * d < (2 * S128 * d * d / D + 1) * D := by
        have := Nat.lt_div_mul_add hD_pos (a := 2 * S128 * d * d)
        linarith
      exact_mod_cast hlt.le
    have hrem_hi : 2 * ((1 : ℝ) / d) ^ (2 * m + 1) / ((2 * m + 1 : ℝ) * (1 - ((1 : ℝ) / d) ^ 2)) ≤
        ((2 * S128 * d * d / D + 1 : ℕ) : ℝ) / S128 := by
      rw [hrem_eq]
      exact div_le_div_of_nonneg_right hdiv_hi hS.le
    have hcast : ((atanhInvSum d m + m + (2 * S128 * d * d) / D + 1 : ℕ) : ℝ) / S128 =
        ((atanhInvSum d m + m : ℕ) : ℝ) / S128 + ((2 * S128 * d * d / D + 1 : ℕ) : ℝ) / S128 := by
      push_cast; ring
    rw [hcast]
    linarith [hmain.2, hsum.2, hrem_hi]

private lemma ln2_cert :
    atanhInvSum 3 42 = LN2_LO ∧
    atanhInvSum 3 42 + 42 +
      (2 * S128 * 3 * 3) / ((2 * 42 + 1) * 3 ^ (2 * 42 + 1) * (3 * 3 - 1)) + 1 = LN2_HI := by
  decide +kernel

private lemma ln32_cert :
    atanhInvSum 5 30 + LN2_LO = LN3_LO ∧
    atanhInvSum 5 30 + 30 +
      (2 * S128 * 5 * 5) / ((2 * 30 + 1) * 5 ^ (2 * 30 + 1) * (5 * 5 - 1)) + 1 + LN2_HI = LN3_HI := by
  decide +kernel

private lemma ln2_bounds : (LN2_LO : ℝ) / S128 ≤ Real.log 2 ∧ Real.log 2 ≤ (LN2_HI : ℝ) / S128 := by
  have h := atanhInv_log_bounds 3 42 (by decide)
  have h2 : (((3 : ℕ) : ℝ) + 1) / (((3 : ℕ) : ℝ) - 1) = 2 := by norm_num
  rw [h2, ln2_cert.2, ln2_cert.1] at h
  exact h

private lemma ln3_bounds : (LN3_LO : ℝ) / S128 ≤ Real.log 3 ∧ Real.log 3 ≤ (LN3_HI : ℝ) / S128 := by
  have h := atanhInv_log_bounds 5 30 (by decide)
  have h32 : (((5 : ℕ) : ℝ) + 1) / (((5 : ℕ) : ℝ) - 1) = 3 / 2 := by norm_num
  rw [h32, Real.log_div (by norm_num) (by norm_num)] at h
  have h2 := ln2_bounds
  have hlo : (LN3_LO : ℝ) = (atanhInvSum 5 30 : ℝ) + LN2_LO := by
    exact_mod_cast ln32_cert.1.symm
  have hhi : (LN3_HI : ℝ) =
      ((atanhInvSum 5 30 + 30 +
        (2 * S128 * 5 * 5) / ((2 * 30 + 1) * 5 ^ (2 * 30 + 1) * (5 * 5 - 1)) + 1 : ℕ) : ℝ) + LN2_HI := by
    exact_mod_cast ln32_cert.2.symm
  constructor
  · rw [hlo, add_div]; linarith [h.1, h2.1]
  · rw [hhi, add_div]; linarith [h.2, h2.2]

private lemma ln3_ge : (10986 / 10000 : ℝ) ≤ Real.log 3 := by
  have h := ln3_bounds.1
  have hcert : 10986 * S128 ≤ 10000 * LN3_LO := by decide
  have hcert_r : (10986 : ℝ) * S128 ≤ 10000 * LN3_LO := by exact_mod_cast hcert
  have hS : (0 : ℝ) < S128 := by unfold S128; positivity
  have : (10986 / 10000 : ℝ) ≤ (LN3_LO : ℝ) / S128 := by
    rw [div_le_div_iff₀ (by norm_num) hS]; linarith
  linarith

private lemma ln3_pos : (0 : ℝ) < Real.log 3 := lt_of_lt_of_le (by norm_num) ln3_ge

private noncomputable def α : ℝ := Real.log 2 / Real.log 3

private lemma alpha_scale_bounds {A S : ℕ} (hS : 0 < S)
    (hlo : A * LN3_HI ≤ S * LN2_LO) (hhi : S * LN2_HI ≤ (A + 1) * LN3_LO) :
    (A : ℝ) / S ≤ α ∧ α ≤ ((A + 1 : ℕ) : ℝ) / S := by
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have h128 : (0 : ℝ) < S128 := by unfold S128; positivity
  have h2 := ln2_bounds
  have h3 := ln3_bounds
  have hlo_r : (A : ℝ) * LN3_HI ≤ (S : ℝ) * LN2_LO := by exact_mod_cast hlo
  have hhi_r : (S : ℝ) * LN2_HI ≤ ((A + 1 : ℕ) : ℝ) * LN3_LO := by exact_mod_cast hhi
  constructor
  · rw [α, div_le_div_iff₀ hSr ln3_pos]
    have h1 : (A : ℝ) * Real.log 3 ≤ (A : ℝ) * ((LN3_HI : ℝ) / S128) :=
      mul_le_mul_of_nonneg_left h3.2 (Nat.cast_nonneg A)
    have h2' : (S : ℝ) * ((LN2_LO : ℝ) / S128) ≤ (S : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left h2.1 (Nat.cast_nonneg S)
    have hmid : (A : ℝ) * ((LN3_HI : ℝ) / S128) ≤ (S : ℝ) * ((LN2_LO : ℝ) / S128) := by
      rw [← mul_div_assoc, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hlo_r h128.le
    linarith
  · rw [α, div_le_div_iff₀ ln3_pos hSr]
    have h1 : Real.log 2 * (S : ℝ) ≤ ((LN2_HI : ℝ) / S128) * (S : ℝ) :=
      mul_le_mul_of_nonneg_right h2.2 (Nat.cast_nonneg S)
    have h2' : ((A + 1 : ℕ) : ℝ) * ((LN3_LO : ℝ) / S128) ≤ ((A + 1 : ℕ) : ℝ) * Real.log 3 :=
      mul_le_mul_of_nonneg_left h3.1 (Nat.cast_nonneg (A + 1))
    have hmid : ((LN2_HI : ℝ) / S128) * (S : ℝ) ≤ ((A + 1 : ℕ) : ℝ) * ((LN3_LO : ℝ) / S128) := by
      rw [div_mul_eq_mul_div, ← mul_div_assoc, mul_comm (LN2_HI : ℝ)]
      exact div_le_div_of_nonneg_right hhi_r h128.le
    linarith

private lemma alpha112_bounds : (ALPHA112 : ℝ) / S112 ≤ α ∧ α ≤ ((ALPHA112 + 1 : ℕ) : ℝ) / S112 :=
  alpha_scale_bounds (by decide) (by decide) (by decide)

private lemma alpha68_bounds : (ALPHA68 : ℝ) / S68 ≤ α ∧ α ≤ ((ALPHA68 + 1 : ℕ) : ℝ) / S68 :=
  alpha_scale_bounds (by decide) (by decide) (by decide)

private lemma alpha72_bounds : (ALPHA72 : ℝ) / S72 ≤ α ∧ α ≤ ((ALPHA72 + 1 : ℕ) : ℝ) / S72 :=
  alpha_scale_bounds (by decide) (by decide) (by decide)

private lemma inv3_72_bounds :
    (INV3_72 : ℝ) / S72 ≤ 1 / Real.log 3 ∧ 1 / Real.log 3 ≤ ((INV3_72 + 1 : ℕ) : ℝ) / S72 := by
  have hS : (0 : ℝ) < S72 := by unfold S72; positivity
  have h128 : (0 : ℝ) < S128 := by unfold S128; positivity
  have h3 := ln3_bounds
  have hlo : (INV3_72 : ℝ) * LN3_HI ≤ (S72 : ℝ) * S128 := by exact_mod_cast (by decide : INV3_72 * LN3_HI ≤ S72 * S128)
  have hhi : (S72 : ℝ) * S128 ≤ ((INV3_72 + 1 : ℕ) : ℝ) * LN3_LO := by
    exact_mod_cast (by decide : S72 * S128 ≤ (INV3_72 + 1) * LN3_LO)
  constructor
  · rw [div_le_div_iff₀ hS ln3_pos, one_mul]
    have h1 : (INV3_72 : ℝ) * Real.log 3 ≤ (INV3_72 : ℝ) * ((LN3_HI : ℝ) / S128) :=
      mul_le_mul_of_nonneg_left h3.2 (Nat.cast_nonneg _)
    have h2 : (INV3_72 : ℝ) * ((LN3_HI : ℝ) / S128) ≤ S72 := by
      rw [← mul_div_assoc, div_le_iff₀ h128]; linarith
    linarith
  · rw [div_le_div_iff₀ ln3_pos hS, one_mul]
    have h1 : ((INV3_72 + 1 : ℕ) : ℝ) * ((LN3_LO : ℝ) / S128) ≤ ((INV3_72 + 1 : ℕ) : ℝ) * Real.log 3 :=
      mul_le_mul_of_nonneg_left h3.1 (Nat.cast_nonneg _)
    have h2 : (S72 : ℝ) ≤ ((INV3_72 + 1 : ℕ) : ℝ) * ((LN3_LO : ℝ) / S128) := by
      rw [← mul_div_assoc, le_div_iff₀ h128]; linarith
    linarith

private lemma two3_68_bounds :
    (TWO3_68 : ℝ) / S68 ≤ 2 / Real.log 3 ∧ 2 / Real.log 3 ≤ ((TWO3_68 + 1 : ℕ) : ℝ) / S68 := by
  have hS : (0 : ℝ) < S68 := S68_pos
  have h128 : (0 : ℝ) < S128 := by unfold S128; positivity
  have h3 := ln3_bounds
  have hlo : (TWO3_68 : ℝ) * LN3_HI ≤ 2 * (S68 : ℝ) * S128 := by
    exact_mod_cast (by decide : TWO3_68 * LN3_HI ≤ 2 * S68 * S128)
  have hhi : 2 * (S68 : ℝ) * S128 ≤ ((TWO3_68 + 1 : ℕ) : ℝ) * LN3_LO := by
    exact_mod_cast (by decide : 2 * S68 * S128 ≤ (TWO3_68 + 1) * LN3_LO)
  constructor
  · rw [div_le_div_iff₀ hS ln3_pos]
    have h1 : (TWO3_68 : ℝ) * Real.log 3 ≤ (TWO3_68 : ℝ) * ((LN3_HI : ℝ) / S128) :=
      mul_le_mul_of_nonneg_left h3.2 (Nat.cast_nonneg _)
    have h2 : (TWO3_68 : ℝ) * ((LN3_HI : ℝ) / S128) ≤ 2 * S68 := by
      rw [← mul_div_assoc, div_le_iff₀ h128]; linarith
    linarith
  · rw [div_le_div_iff₀ ln3_pos hS]
    have h1 : ((TWO3_68 + 1 : ℕ) : ℝ) * ((LN3_LO : ℝ) / S128) ≤ ((TWO3_68 + 1 : ℕ) : ℝ) * Real.log 3 :=
      mul_le_mul_of_nonneg_left h3.1 (Nat.cast_nonneg _)
    have h2 : 2 * (S68 : ℝ) ≤ ((TWO3_68 + 1 : ℕ) : ℝ) * ((LN3_LO : ℝ) / S128) := by
      rw [← mul_div_assoc, le_div_iff₀ h128]; linarith
    linarith

-- Elementary tangent bound on log(1 + t) for t >= -1/10
private lemma log_one_add_tangent {t : ℝ} (ht : -(1 / 10 : ℝ) ≤ t) :
    t - (56 / 100 : ℝ) * t ^ 2 ≤ Real.log (1 + t) ∧ Real.log (1 + t) ≤ t := by
  have h1pt : 0 < 1 + t := by linarith
  refine ⟨?_, ?_⟩
  · let g : ℝ → ℝ := fun x => Real.log (1 + x) - (x - (56 / 100 : ℝ) * x ^ 2)
    have hgd : ∀ x, -(1 / 10 : ℝ) ≤ x →
        HasDerivAt g (x * ((12 / 100 : ℝ) + (112 / 100 : ℝ) * x) / (1 + x)) x := by
      intro x hx
      have hpos : 1 + x ≠ 0 := by linarith
      have hd1 : HasDerivAt (fun y => Real.log (1 + y)) (1 / (1 + x)) x := by
        simpa using ((hasDerivAt_id x).const_add 1).log hpos
      have hd2 : HasDerivAt (fun y => y - (56 / 100 : ℝ) * y ^ 2) (1 - (112 / 100 : ℝ) * x) x := by
        have hp := (hasDerivAt_pow 2 x).const_mul (56 / 100 : ℝ)
        refine ((hasDerivAt_id x).sub hp).congr_deriv ?_
        ring
      refine (hd1.sub hd2).congr_deriv ?_
      field_simp [hpos]
      ring
    have hg0 : g 0 = 0 := by simp [g]
    by_cases ht0 : 0 ≤ t
    · have hmono : MonotoneOn g (Set.Icc 0 t) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        · exact fun x hx => (hgd x (by linarith [hx.1])).continuousAt.continuousWithinAt
        · exact fun x hx => (hgd x (by linarith [(interior_subset hx).1])).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [(hgd x (by linarith [(interior_subset hx).1])).deriv]
          rw [interior_Icc] at hx
          have hx0 : 0 ≤ x := le_of_lt hx.1
          positivity
      have := hmono (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0
      dsimp [g] at this hg0; linarith
    · push Not at ht0
      have hanti : AntitoneOn g (Set.Icc t 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc t 0)
        · exact fun x hx => (hgd x (by linarith [hx.1])).continuousAt.continuousWithinAt
        · exact fun x hx => (hgd x (by linarith [(interior_subset hx).1])).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [(hgd x (by linarith [(interior_subset hx).1])).deriv]
          rw [interior_Icc] at hx
          have hx1 : -(1 / 10 : ℝ) ≤ x := by linarith [hx.1]
          have hx0 : x ≤ 0 := le_of_lt hx.2
          have hnum : x * ((12 / 100 : ℝ) + (112 / 100 : ℝ) * x) ≤ 0 := by nlinarith
          exact div_nonpos_of_nonpos_of_nonneg hnum (by linarith)
      have := hanti (Set.left_mem_Icc.mpr ht0.le) (Set.right_mem_Icc.mpr ht0.le) ht0.le
      dsimp [g] at this hg0; linarith
  · have := Real.log_le_sub_one_of_pos h1pt
    linarith

-- =========================================================================
-- Part 2: Kernel checker functions (exact Nat arithmetic)
-- =========================================================================

private def bitLen (n : ℕ) : ℕ :=
  let r1 := if n ≥ 4294967296 then 32 else 0
  let n1 := if n ≥ 4294967296 then n / 4294967296 else n
  let r2 := if n1 ≥ 65536 then 16 else 0
  let n2 := if n1 ≥ 65536 then n1 / 65536 else n1
  let r3 := if n2 ≥ 256 then 8 else 0
  let n3 := if n2 ≥ 256 then n2 / 256 else n2
  let r4 := if n3 ≥ 16 then 4 else 0
  let n4 := if n3 ≥ 16 then n3 / 16 else n3
  let r5 := if n4 ≥ 4 then 2 else 0
  let n5 := if n4 ≥ 4 then n4 / 4 else n4
  let r := r1 + r2 + r3 + r4 + r5
  if n5 ≥ 2 then r + 2 else if n5 ≥ 1 then r + 1 else r

private def fracAlpha68 (k : ℕ) : ℕ :=
  (((k + 4) * ALPHA112) % S112) / SHIFT44

private def atanh8_acc (anum den : ℕ) : ℕ :=
  let u := (anum * S68) / den
  let u2 := (u * u) / S68
  let pw3 := (u * u2) / S68
  let pw5 := (pw3 * u2) / S68
  let pw7 := (pw5 * u2) / S68
  let pw9 := (pw7 * u2) / S68
  let pw11 := (pw9 * u2) / S68
  let pw13 := (pw11 * u2) / S68
  let pw15 := (pw13 * u2) / S68
  u + pw3 / 3 + pw5 / 5 + pw7 / 7 + pw9 / 9 + pw11 / 11 + pw13 / 13 + pw15 / 15

private def atanh8_68 (anum den : ℕ) : ℕ :=
  (atanh8_acc anum den * TWO3_68) / S68

private def log3_68_eval (N e an ad : ℕ) (d2pos : Bool) (d2abs : ℕ) (d3pos : Bool) (d3abs : ℕ) : ℕ :=
  let lhs := N * ad
  let rhs := 2 ^ e * an
  let neg := lhs < rhs
  let anum := if neg then rhs - lhs else lhs - rhs
  let diff := atanh8_68 anum (lhs + rhs)
  let base2 := if d2pos then (e + d2abs) * ALPHA68 else (e - d2abs) * ALPHA68
  let base := if d3pos then base2 + d3abs * S68 else base2 - d3abs * S68
  if neg then base - diff else base + diff

private def log3_68 (N : ℕ) : ℕ :=
  let e := bitLen N - 1
  let p2 := 2 ^ e
  let n16 := N * 16
  if n16 < 17 * p2 then log3_68_eval N e 1 1 true 0 true 0
  else if n16 < 19 * p2 then log3_68_eval N e 9 8 false 3 true 2
  else if n16 < 23 * p2 then log3_68_eval N e 4 3 true 2 false 1
  else if n16 < 26 * p2 then log3_68_eval N e 3 2 false 1 true 1
  else if n16 < 30 * p2 then log3_68_eval N e 16 9 true 4 false 2
  else log3_68_eval N e 2 1 true 1 true 0

private def checkPointExact (k : ℕ) : Bool :=
  let fa := fracAlpha68 k
  let chk (p : ℕ) : Bool :=
    let l3 := log3_68 (3 * k + p) % S68
    let rem := if fa ≥ l3 then fa - l3 else fa + S68 - l3
    rem < S68 - MARGIN56 && rem > 200
  chk 9 && chk 11

private def cfLoop : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ × ℕ × ℕ)
  | 0, _, _, _, p1, _, q1, q0 => (p1, q1, q0)
  | fuel + 1, a, b, p0, p1, q0, q1, L =>
    if b == 0 then (p1, q1, q0)
    else
      let q := a / b
      let p2 := q * p1 + p0
      let q2 := q * q1 + q0
      if q2 ≥ L then
        if q1 > 0 && q2 * q1 > L * L then (p1, q1, q0) else (p2, q2, q1)
      else
        cfLoop fuel b (a - q * b) p1 p2 q1 q2 L

private def cfFast (b72 L : ℕ) : (ℕ × ℕ × ℕ) :=
  let lhs14 := b72 * 301994
  let rhs14 := 190537 * S72
  let lhs13 := 111202 * S72
  let rhs13 := b72 * 176251
  if lhs14 > rhs14 && lhs13 > rhs13 then
    cfLoop 22 (lhs13 - rhs13) (lhs14 - rhs14) 111202 190537 176251 301994 L
  else
    cfLoop 45 b72 S72 0 1 1 0 L

-- 3-term atanh delta-log with explicit 7th-power remainder bound (sound for all u <= 1/16)
private def deltaLog3_68 (num0 num1 : ℕ) : Bool × ℕ × ℕ :=
  let neg := num1 < num0
  let dn := if neg then num0 - num1 else num1 - num0
  let u := (dn * S68) / (num1 + num0)
  let u2 := (u * u) / S68
  let pw3 := (u * u2) / S68
  let pw5 := (pw3 * u2) / S68
  let rem7 := ((pw5 + 3) * (u2 + 3)) / S68 + 3
  let dlog := ((u + pw3 / 3 + pw5 / 5) * TWO3_68) / S68
  (neg, dlog, rem7)

private def checkPointDelta (M log3M errM k : ℕ) : Bool :=
  let num1 := 3 * M + 10
  let numk := 3 * k + 10
  let (neg, dlk, rem7) := deltaLog3_68 num1 numk
  let lk := (if neg then log3M - dlk else log3M + dlk) % S68
  let fa := fracAlpha68 k
  let rem := if fa ≥ lk then fa - lk else fa + S68 - lk
  let tol := (2 * S68) / numk + rem7 + errM + 60 + MARGIN56
  if (if numk < num1 then num1 - numk else numk - num1) * 16 ≤ num1 + numk &&
     rem < S68 - tol && rem > tol && dlk ≤ log3M then true
  else checkPointExact k

private def checkMultiples : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _, _ => false
  | fuel + 1, M, log3M, errM, K, L, Q, u =>
    if u ≥ L then true
    else checkPointDelta M log3M errM (K + u) &&
         checkMultiples fuel M log3M errM K L Q (u + Q)

private def checkYs : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _, _, _, _ => true
  | j + 1, M, log3M, errM, K, L, Q, invP, uCur, multFuel =>
    let ok := if uCur < L then checkMultiples multFuel M log3M errM K L Q uCur else true
    let uNext := if uCur ≥ invP then uCur - invP else uCur + Q - invP
    ok && checkYs j M log3M errM K L Q invP uNext multFuel

private def checkIntervalWithLog (K L M0 log3M0 : ℕ) : Bool :=
  let M := K + L / 2
  let dM := M - K
  let num0 := 3 * M0 + 10
  let num1 := 3 * M + 10
  let diffN := if num1 < num0 then num0 - num1 else num1 - num0
  if diffN * 16 > num1 + num0 then false
  else
    let (neg, dlog, rem7M) := deltaLog3_68 num0 num1
    if neg && log3M0 < dlog then false
    else
      let log3M := if neg then log3M0 - dlog else log3M0 + dlog
      let errM := 120 + rem7M + 40
      let faM := fracAlpha68 M
      let l3m := log3M % S68
      let hMrem := if faM ≥ l3m then faM - l3m else faM + S68 - l3m
      let b72 := ALPHA72 - (3 * INV3_72) / num1
      let (P, Q, qp) := cfFast b72 L
      if Q == 0 then false
      else
        let invP := if (P * qp) % Q == 1 then qp % Q else (Q - qp % Q) % Q
        if (P * invP) % Q != 1 then false
        else
          let lhs := b72 * Q
          let rhs := P * S72
          let diffB := if lhs < rhs then rhs - lhs else lhs - rhs
          let linErrQS := (diffB + 2 * Q) * (dM + 1)
          let pErrQS := (Q * S72) / num1 + Q
          let tNum := 3 * dM + 4
          let quadErrQS := (Q * (51 * tNum * tNum) * (S72 / num1 + 1)) / (100 * num1) + 1
          let eps0QS := 16 * (errM + 18) * Q
          let eNegQS := linErrQS + pErrQS + eps0QS
          let ePosQS := linErrQS + pErrQS + quadErrQS + eps0QS + Q * MARGIN55_72
          let base := (hMrem * 16) * Q
          let shift := eNegQS / S72 + 1
          let yLoMod := (base + shift * S72 - eNegQS) / S72
          let yHiMod := (base + shift * S72 + ePosQS) / S72 + 1
          let wTot := yHiMod - yLoMod + 1
          let yLoQ := (yLoMod + Q - shift % Q) % Q
          let prod := (yLoQ * invP) % Q
          let uStart := (dM % Q + Q - prod) % Q
          let multFuel := L / Q + 2
          checkYs wTot M log3M errM K L Q invP uStart multFuel

private def checkBlockLoop : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | n + 1, K, L, M0, log3M0 =>
    checkIntervalWithLog K L M0 log3M0 && checkBlockLoop n (K + L) L M0 log3M0

private def checkBlock (blk K0 L : ℕ) : Bool :=
  let M0 := K0 + (blk * L) / 2
  let log3M0 := log3_68 (3 * M0 + 10)
  checkBlockLoop blk K0 L M0 log3M0

private def checkBlocks (blk : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, K0, L => checkBlock blk K0 L
  | d + 1, K0, L =>
    let span := (2 ^ d) * blk * L
    checkBlocks blk d K0 L && checkBlocks blk d (K0 + span) L

private def checkDirectTree : ℕ → ℕ → Bool
  | 0, k => checkPointExact k
  | d + 1, k => checkDirectTree d k && checkDirectTree d (k + 2 ^ d)

-- =========================================================================
-- Part 3: Soundness of bitLen, fracAlpha68, atanh8_68, log3_68, deltaLog3_68
-- =========================================================================

private lemma bitLen_step {a k p : ℕ} (hp : p = 2 ^ k) (ha1 : 0 < a) (ha2 : a < 2 ^ (2 * k)) :
    let r := if a ≥ p then k else 0
    let m := if a ≥ p then a / p else a
    0 < m ∧ m < 2 ^ k ∧ 2 ^ r * m ≤ a ∧ a < 2 ^ r * (m + 1) := by
  subst hp
  by_cases hge : a ≥ 2 ^ k
  · simp only [hge, ↓reduceIte]
    have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
    have h2k : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by rw [two_mul, pow_add]
    refine ⟨Nat.div_pos hge hpos, ?_, Nat.mul_div_le a (2 ^ k), ?_⟩
    · exact Nat.div_lt_of_lt_mul (by rw [← h2k]; exact ha2)
    · have := Nat.lt_div_mul_add hpos (a := a); linarith
  · simp only [hge, ↓reduceIte, pow_zero, one_mul]
    exact ⟨ha1, by omega, le_rfl, by omega⟩

private lemma bitLen_chain {r1 r2 m1 m2 a : ℕ}
    (ha1 : 2 ^ r1 * m1 ≤ a) (ha2 : a < 2 ^ r1 * (m1 + 1))
    (hm1 : 2 ^ r2 * m2 ≤ m1) (hm2 : m1 < 2 ^ r2 * (m2 + 1)) :
    2 ^ (r1 + r2) * m2 ≤ a ∧ a < 2 ^ (r1 + r2) * (m2 + 1) := by
  rw [pow_add, mul_assoc, mul_assoc]
  exact ⟨le_trans (Nat.mul_le_mul_left _ hm1) ha1,
    lt_of_lt_of_le ha2 (Nat.mul_le_mul_left _ hm2)⟩

private lemma bitLen_spec {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n < 2 ^ 64) :
    2 ^ (bitLen n - 1) ≤ n ∧ n < 2 ^ (bitLen n) := by
  unfold bitLen
  have h1 := bitLen_step (a := n) (k := 32) (p := 4294967296) (by decide) hn1 hn2
  set r1 := if n ≥ 4294967296 then 32 else 0
  set n1 := if n ≥ 4294967296 then n / 4294967296 else n
  have h2 := bitLen_step (a := n1) (k := 16) (p := 65536) (by decide) h1.1 h1.2.1
  set r2 := if n1 ≥ 65536 then 16 else 0
  set n2 := if n1 ≥ 65536 then n1 / 65536 else n1
  have h3 := bitLen_step (a := n2) (k := 8) (p := 256) (by decide) h2.1 h2.2.1
  set r3 := if n2 ≥ 256 then 8 else 0
  set n3 := if n2 ≥ 256 then n2 / 256 else n2
  have h4 := bitLen_step (a := n3) (k := 4) (p := 16) (by decide) h3.1 h3.2.1
  set r4 := if n3 ≥ 16 then 4 else 0
  set n4 := if n3 ≥ 16 then n3 / 16 else n3
  have h5 := bitLen_step (a := n4) (k := 2) (p := 4) (by decide) h4.1 h4.2.1
  set r5 := if n4 ≥ 4 then 2 else 0
  set n5 := if n4 ≥ 4 then n4 / 4 else n4
  have hc2 := bitLen_chain h1.2.2.1 h1.2.2.2 h2.2.2.1 h2.2.2.2
  have hc3 := bitLen_chain hc2.1 hc2.2 h3.2.2.1 h3.2.2.2
  have hc4 := bitLen_chain hc3.1 hc3.2 h4.2.2.1 h4.2.2.2
  have hc5 := bitLen_chain hc4.1 hc4.2 h5.2.2.1 h5.2.2.2
  set r := r1 + r2 + r3 + r4 + r5
  have hn5_lo : 0 < n5 := h5.1
  have hn5_hi : n5 < 4 := h5.2.1
  by_cases hge2 : n5 ≥ 2
  · rw [if_pos hge2]
    change 2 ^ (r + 2 - 1) ≤ n ∧ n < 2 ^ (r + 2)
    have hsub : r + 2 - 1 = r + 1 := by omega
    rw [hsub, pow_succ, pow_succ]
    have hlo : 2 ^ r * 2 ≤ 2 ^ r * n5 := Nat.mul_le_mul_left _ hge2
    have hhi : 2 ^ r * (n5 + 1) ≤ 2 ^ r * 4 := Nat.mul_le_mul_left _ (by omega)
    have h4 : 2 ^ (r + 1) * 2 = 2 ^ r * 4 := by rw [pow_succ]; ring
    exact ⟨le_trans hlo hc5.1, lt_of_lt_of_le hc5.2 (by rw [h4]; exact hhi)⟩
  · rw [if_neg hge2, if_pos (by omega : n5 ≥ 1)]
    change 2 ^ (r + 1 - 1) ≤ n ∧ n < 2 ^ (r + 1)
    have hsub : r + 1 - 1 = r := by omega
    have hn5_eq : n5 = 1 := by omega
    rw [hsub, pow_succ]
    rw [hn5_eq, mul_one] at hc5
    exact ⟨hc5.1, hc5.2⟩

private lemma fracAlpha68_lt (k : ℕ) : fracAlpha68 k < S68 := by
  unfold fracAlpha68
  have hmod : ((k + 4) * ALPHA112) % S112 < SHIFT44 * S68 := by
    rw [Nat.mul_comm SHIFT44 S68, ← S112_eq_mul]
    exact Nat.mod_lt _ (by decide : 0 < S112)
  exact Nat.div_lt_of_lt_mul hmod

private lemma fracAlpha68_spec {k : ℕ} (hk : k < 2 ^ 48) :
    ∃ q : ℕ, 0 ≤ ((k + 4 : ℕ) : ℝ) * α - (q : ℝ) - (fracAlpha68 k : ℝ) / S68 ∧
      ((k + 4 : ℕ) : ℝ) * α - (q : ℝ) - (fracAlpha68 k : ℝ) / S68 ≤ 18 / S68 := by
  refine ⟨((k + 4) * ALPHA112) / S112, ?_, ?_⟩
  · have hS68 : (0 : ℝ) < S68 := S68_pos
    have hS112 : (0 : ℝ) < S112 := S112_pos
    have hsh : (0 : ℝ) < SHIFT44 := by unfold SHIFT44; positivity
    have hdiv : ((k + 4) * ALPHA112) = (((k + 4) * ALPHA112) / S112) * S112 +
        ((k + 4) * ALPHA112) % S112 := (Nat.div_add_mod' _ _).symm
    have hdiv_r : ((k + 4 : ℕ) : ℝ) * ALPHA112 =
        ((((k + 4) * ALPHA112) / S112 : ℕ) : ℝ) * S112 +
        ((((k + 4) * ALPHA112) % S112 : ℕ) : ℝ) := by exact_mod_cast hdiv
    have hrem : (fracAlpha68 k : ℝ) * SHIFT44 ≤ (((k + 4) * ALPHA112) % S112 : ℕ) := by
      unfold fracAlpha68
      exact_mod_cast Nat.div_mul_le_self _ SHIFT44
    have hmulS : (S112 : ℝ) = (S68 : ℝ) * SHIFT44 := by exact_mod_cast S112_eq_mul
    have hfa_le : (fracAlpha68 k : ℝ) / S68 ≤ ((((k + 4) * ALPHA112) % S112 : ℕ) : ℝ) / S112 := by
      rw [hmulS, div_le_div_iff₀ hS68 (mul_pos hS68 hsh)]
      nlinarith
    have ha_lo := alpha112_bounds.1
    have h1 : ((k + 4 : ℕ) : ℝ) * ((ALPHA112 : ℝ) / S112) ≤ ((k + 4 : ℕ) : ℝ) * α :=
      mul_le_mul_of_nonneg_left ha_lo (Nat.cast_nonneg _)
    have h2 : ((k + 4 : ℕ) : ℝ) * ((ALPHA112 : ℝ) / S112) -
        ((((k + 4) * ALPHA112) / S112 : ℕ) : ℝ) =
        ((((k + 4) * ALPHA112) % S112 : ℕ) : ℝ) / S112 := by
      rw [← mul_div_assoc, hdiv_r, add_div, mul_div_cancel_right₀ _ (ne_of_gt hS112)]
      ring
    linarith
  · have hS68 : (0 : ℝ) < S68 := S68_pos
    have hS112 : (0 : ℝ) < S112 := S112_pos
    have hsh : (0 : ℝ) < SHIFT44 := by unfold SHIFT44; positivity
    have hdiv : ((k + 4) * ALPHA112) = (((k + 4) * ALPHA112) / S112) * S112 +
        ((k + 4) * ALPHA112) % S112 := (Nat.div_add_mod' _ _).symm
    have hdiv_r : ((k + 4 : ℕ) : ℝ) * ALPHA112 =
        ((((k + 4) * ALPHA112) / S112 : ℕ) : ℝ) * S112 +
        ((((k + 4) * ALPHA112) % S112 : ℕ) : ℝ) := by exact_mod_cast hdiv
    have hrem : ((((k + 4) * ALPHA112) % S112 : ℕ) : ℝ) ≤ ((fracAlpha68 k : ℝ) + 1) * SHIFT44 := by
      unfold fracAlpha68
      have hlt : ((k + 4) * ALPHA112) % S112 <
          ((((k + 4) * ALPHA112) % S112) / SHIFT44 + 1) * SHIFT44 := by
        have := Nat.lt_div_mul_add (by decide : 0 < SHIFT44) (a := ((k + 4) * ALPHA112) % S112)
        linarith
      exact_mod_cast hlt.le
    have hmulS : (S112 : ℝ) = (S68 : ℝ) * SHIFT44 := by exact_mod_cast S112_eq_mul
    have hfa_hi : ((((k + 4) * ALPHA112) % S112 : ℕ) : ℝ) / S112 ≤
        ((fracAlpha68 k : ℝ) + 1) / S68 := by
      rw [hmulS, div_le_div_iff₀ (mul_pos hS68 hsh) hS68]
      nlinarith
    have ha_hi := alpha112_bounds.2
    have hk_le : ((k + 4 : ℕ) : ℝ) ≤ 17 * SHIFT44 := by
      have : k + 4 ≤ 17 * SHIFT44 := by unfold SHIFT44; omega
      exact_mod_cast this
    have h1 : ((k + 4 : ℕ) : ℝ) * α ≤
        ((k + 4 : ℕ) : ℝ) * ((ALPHA112 : ℝ) / S112) + ((k + 4 : ℕ) : ℝ) / S112 := by
      have := mul_le_mul_of_nonneg_left ha_hi (Nat.cast_nonneg (k + 4))
      rw [Nat.cast_add ALPHA112 1, Nat.cast_one, add_div, mul_add, mul_one_div] at this
      linarith
    have h2 : ((k + 4 : ℕ) : ℝ) / S112 ≤ 17 / S68 := by
      rw [hmulS, div_le_div_iff₀ (mul_pos hS68 hsh) hS68]
      nlinarith
    have h3 : ((k + 4 : ℕ) : ℝ) * ((ALPHA112 : ℝ) / S112) -
        ((((k + 4) * ALPHA112) / S112 : ℕ) : ℝ) =
        ((((k + 4) * ALPHA112) % S112 : ℕ) : ℝ) / S112 := by
      rw [← mul_div_assoc, hdiv_r, add_div, mul_div_cancel_right₀ _ (ne_of_gt hS112)]
      ring
    have h4 : (17 : ℝ) / S68 + 1 / S68 = 18 / S68 := by ring
    rw [add_div] at hfa_hi
    linarith

private lemma nat_div_bounds {a b : ℕ} (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b ∧ (a : ℝ) / b ≤ ((a / b : ℕ) : ℝ) + 1 := by
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  constructor
  · rw [le_div_iff₀ hbr]
    exact_mod_cast Nat.div_mul_le_self a b
  · rw [div_le_iff₀ hbr]
    have hlt : a < (a / b + 1) * b := by
      have := Nat.lt_div_mul_add hb (a := a); linarith
    exact_mod_cast hlt.le

private lemma mul_div_S68_step {a b : ℕ} {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 16) (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 16)
    (ha_lo : (a : ℝ) / S68 ≤ x) (ha_hi : x - (a : ℝ) / S68 ≤ 3 / S68)
    (hb_lo : (b : ℝ) / S68 ≤ y) (hb_hi : y - (b : ℝ) / S68 ≤ 3 / S68) :
    ((a * b / S68 : ℕ) : ℝ) / S68 ≤ x * y ∧
    x * y - ((a * b / S68 : ℕ) : ℝ) / S68 ≤ 2 / S68 := by
  have hS : (0 : ℝ) < S68 := S68_pos
  have hdiv := nat_div_bounds (a := a * b) (b := S68) (by decide)
  have hab_le : ((a : ℝ) / S68) * ((b : ℝ) / S68) ≤ x * y :=
    mul_le_mul ha_lo hb_lo (by positivity) hx0
  constructor
  · have h1 : ((a * b / S68 : ℕ) : ℝ) / S68 ≤ ((a : ℝ) * b / S68) / S68 := by
      apply div_le_div_of_nonneg_right _ hS.le
      simpa [Nat.cast_mul] using hdiv.1
    have h2 : ((a : ℝ) * b / S68) / S68 = ((a : ℝ) / S68) * ((b : ℝ) / S68) := by ring
    linarith
  · have h1 : ((a : ℝ) * b / S68) / S68 ≤ ((a * b / S68 : ℕ) : ℝ) / S68 + 1 / S68 := by
      have := div_le_div_of_nonneg_right hdiv.2 hS.le
      simpa [Nat.cast_mul, add_div] using this
    have h2 : x * y - ((a : ℝ) / S68) * ((b : ℝ) / S68) =
        (x - (a : ℝ) / S68) * y + ((a : ℝ) / S68) * (y - (b : ℝ) / S68) := by ring
    have ha_nonneg : (0 : ℝ) ≤ (a : ℝ) / S68 := by positivity
    have h3 : (x - (a : ℝ) / S68) * y ≤ (3 / S68) * (1 / 16) :=
      mul_le_mul ha_hi hy1 hy0 (by positivity)
    have h4 : ((a : ℝ) / S68) * (y - (b : ℝ) / S68) ≤ (1 / 16) * (3 / S68) :=
      mul_le_mul (le_trans ha_lo hx1) hb_hi (by linarith) (by positivity)
    have h5 : ((a : ℝ) * b / S68) / S68 = ((a : ℝ) / S68) * ((b : ℝ) / S68) := by ring
    have h6 : (3 / S68 : ℝ) * (1 / 16) + (1 / 16) * (3 / S68) + 1 / S68 ≤ 2 / S68 := by
      rw [show (3 / S68 : ℝ) * (1 / 16) + (1 / 16) * (3 / S68) + 1 / S68 = (11 / 8) / S68 by ring]
      exact div_le_div_of_nonneg_right (by norm_num) hS.le
    linarith

private lemma div_term_S68 {pw k : ℕ} {x : ℝ} (hk : 0 < k)
    (hlo : (pw : ℝ) / S68 ≤ x) (hhi : x - (pw : ℝ) / S68 ≤ 2 / S68) :
    ((pw / k : ℕ) : ℝ) / S68 ≤ x / k ∧
    x / k - ((pw / k : ℕ) : ℝ) / S68 ≤ ((2 : ℝ) / (k : ℝ) + 1) / S68 := by
  have hS : (0 : ℝ) < S68 := S68_pos
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hd := nat_div_bounds (a := pw) (b := k) hk
  constructor
  · have h1 : ((pw / k : ℕ) : ℝ) / S68 ≤ ((pw : ℝ) / k) / S68 :=
      div_le_div_of_nonneg_right hd.1 hS.le
    have h2 : ((pw : ℝ) / k) / S68 = ((pw : ℝ) / S68) / k := by ring
    have h3 : ((pw : ℝ) / S68) / k ≤ x / k := div_le_div_of_nonneg_right hlo hkr.le
    linarith
  · have h1 : ((pw : ℝ) / k) / S68 ≤ ((pw / k : ℕ) : ℝ) / S68 + 1 / S68 := by
      have := div_le_div_of_nonneg_right hd.2 hS.le; rw [add_div] at this; exact this
    have h2 : x / k - ((pw : ℝ) / S68) / k ≤ (2 / S68) / k := by
      have := div_le_div_of_nonneg_right hhi hkr.le; rw [sub_div] at this; exact this
    have h3 : ((pw : ℝ) / k) / S68 = ((pw : ℝ) / S68) / k := by ring
    have h4 : (2 / (S68 : ℝ)) / (k : ℝ) + 1 / (S68 : ℝ) = ((2 : ℝ) / (k : ℝ) + 1) / (S68 : ℝ) := by ring
    linarith

private lemma atanh8_acc_bounds {anum den : ℕ} (hden : 0 < den) (hsmall : anum * 16 ≤ den) :
    let t : ℝ := (anum : ℝ) / den
    let Rsum : ℝ := ∑ j ∈ Finset.range 8, t ^ (2 * j + 1) / (2 * j + 1 : ℝ)
    (atanh8_acc anum den : ℝ) / S68 ≤ Rsum ∧
    Rsum - (atanh8_acc anum den : ℝ) / S68 ≤ 14 / S68 ∧ Rsum ≤ 1 := by
  intro t Rsum
  unfold atanh8_acc
  set u := (anum * S68) / den
  set u2 := (u * u) / S68
  set pw3 := (u * u2) / S68
  set pw5 := (pw3 * u2) / S68
  set pw7 := (pw5 * u2) / S68
  set pw9 := (pw7 * u2) / S68
  set pw11 := (pw9 * u2) / S68
  set pw13 := (pw11 * u2) / S68
  set pw15 := (pw13 * u2) / S68
  set acc := u + pw3 / 3 + pw5 / 5 + pw7 / 7 + pw9 / 9 + pw11 / 11 + pw13 / 13 + pw15 / 15
  have hS : (0 : ℝ) < S68 := S68_pos
  have hden_r : (0 : ℝ) < den := by exact_mod_cast hden
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have ht16 : t ≤ 1 / 16 := by
    dsimp [t]; rw [div_le_div_iff₀ hden_r (by norm_num), one_mul]
    exact_mod_cast hsmall
  have h13 : (1 : ℝ) / S68 ≤ 3 / S68 := div_le_div_of_nonneg_right (by norm_num) hS.le
  have h23 : (2 : ℝ) / S68 ≤ 3 / S68 := div_le_div_of_nonneg_right (by norm_num) hS.le
  have ht2 : t ^ 2 ≤ 1 / 16 := by nlinarith
  have ht3 : t ^ 3 ≤ 1 / 16 := by nlinarith
  have ht5 : t ^ 5 ≤ 1 / 16 := by nlinarith
  have ht7 : t ^ 7 ≤ 1 / 16 := by nlinarith
  have ht9 : t ^ 9 ≤ 1 / 16 := by nlinarith
  have ht11 : t ^ 11 ≤ 1 / 16 := by nlinarith
  have ht13 : t ^ 13 ≤ 1 / 16 := by nlinarith
  have hu_div := nat_div_bounds (a := anum * S68) (b := den) hden
  have hu_lo : (u : ℝ) / S68 ≤ t := by
    dsimp [t, u]; rw [div_le_div_iff₀ hS hden_r]
    have := (le_div_iff₀ hden_r).mp (by simpa [Nat.cast_mul] using hu_div.1)
    linarith
  have hu_hi : t - (u : ℝ) / S68 ≤ 1 / S68 := by
    have h1 : (anum : ℝ) * S68 / den ≤ (u : ℝ) + 1 := by simpa [Nat.cast_mul] using hu_div.2
    have h2 : t = ((anum : ℝ) * S68 / den) / S68 := by dsimp [t]; field_simp [ne_of_gt hS]
    rw [h2]; have := div_le_div_of_nonneg_right h1 hS.le; rw [add_div] at this; linarith
  have hu2 : (u2 : ℝ) / S68 ≤ t ^ 2 ∧ t ^ 2 - (u2 : ℝ) / S68 ≤ 2 / S68 := by
    simpa [← sq t] using mul_div_S68_step ht0 ht16 ht0 ht16 hu_lo (by linarith) hu_lo (by linarith)
  have hp3 : (pw3 : ℝ) / S68 ≤ t ^ 3 ∧ t ^ 3 - (pw3 : ℝ) / S68 ≤ 2 / S68 := by
    simpa [show t * t ^ 2 = t ^ 3 by ring] using
      mul_div_S68_step ht0 ht16 (by positivity) ht2 hu_lo (by linarith) hu2.1 (by linarith [hu2.2])
  have hp5 : (pw5 : ℝ) / S68 ≤ t ^ 5 ∧ t ^ 5 - (pw5 : ℝ) / S68 ≤ 2 / S68 := by
    simpa [show t ^ 3 * t ^ 2 = t ^ 5 by ring] using
      mul_div_S68_step (by positivity) ht3 (by positivity) ht2 hp3.1 (by linarith [hp3.2]) hu2.1 (by linarith [hu2.2])
  have hp7 : (pw7 : ℝ) / S68 ≤ t ^ 7 ∧ t ^ 7 - (pw7 : ℝ) / S68 ≤ 2 / S68 := by
    simpa [show t ^ 5 * t ^ 2 = t ^ 7 by ring] using
      mul_div_S68_step (by positivity) ht5 (by positivity) ht2 hp5.1 (by linarith [hp5.2]) hu2.1 (by linarith [hu2.2])
  have hp9 : (pw9 : ℝ) / S68 ≤ t ^ 9 ∧ t ^ 9 - (pw9 : ℝ) / S68 ≤ 2 / S68 := by
    simpa [show t ^ 7 * t ^ 2 = t ^ 9 by ring] using
      mul_div_S68_step (by positivity) ht7 (by positivity) ht2 hp7.1 (by linarith [hp7.2]) hu2.1 (by linarith [hu2.2])
  have hp11 : (pw11 : ℝ) / S68 ≤ t ^ 11 ∧ t ^ 11 - (pw11 : ℝ) / S68 ≤ 2 / S68 := by
    simpa [show t ^ 9 * t ^ 2 = t ^ 11 by ring] using
      mul_div_S68_step (by positivity) ht9 (by positivity) ht2 hp9.1 (by linarith [hp9.2]) hu2.1 (by linarith [hu2.2])
  have hp13 : (pw13 : ℝ) / S68 ≤ t ^ 13 ∧ t ^ 13 - (pw13 : ℝ) / S68 ≤ 2 / S68 := by
    simpa [show t ^ 11 * t ^ 2 = t ^ 13 by ring] using
      mul_div_S68_step (by positivity) ht11 (by positivity) ht2 hp11.1 (by linarith [hp11.2]) hu2.1 (by linarith [hu2.2])
  have hp15 : (pw15 : ℝ) / S68 ≤ t ^ 15 ∧ t ^ 15 - (pw15 : ℝ) / S68 ≤ 2 / S68 := by
    simpa [show t ^ 13 * t ^ 2 = t ^ 15 by ring] using
      mul_div_S68_step (by positivity) ht13 (by positivity) ht2 hp13.1 (by linarith [hp13.2]) hu2.1 (by linarith [hu2.2])
  have hacc_def : acc = u + pw3 / 3 + pw5 / 5 + pw7 / 7 + pw9 / 9 + pw11 / 11 + pw13 / 13 + pw15 / 15 := rfl
  clear_value u u2 pw3 pw5 pw7 pw9 pw11 pw13 pw15 acc
  have hd3 := div_term_S68 (by decide : 0 < 3) hp3.1 hp3.2
  have hd5 := div_term_S68 (by decide : 0 < 5) hp5.1 hp5.2
  have hd7 := div_term_S68 (by decide : 0 < 7) hp7.1 hp7.2
  have hd9 := div_term_S68 (by decide : 0 < 9) hp9.1 hp9.2
  have hd11 := div_term_S68 (by decide : 0 < 11) hp11.1 hp11.2
  have hd13 := div_term_S68 (by decide : 0 < 13) hp13.1 hp13.2
  have hd15 := div_term_S68 (by decide : 0 < 15) hp15.1 hp15.2
  have hRsum_eq : Rsum = t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9 +
      t ^ 11 / 11 + t ^ 13 / 13 + t ^ 15 / 15 := by
    dsimp [Rsum]; simp [Finset.sum_range_succ]; ring
  have hcast : (acc : ℝ) / S68 = (u : ℝ) / S68 + ((pw3 / 3 : ℕ) : ℝ) / S68 +
      ((pw5 / 5 : ℕ) : ℝ) / S68 + ((pw7 / 7 : ℕ) : ℝ) / S68 +
      ((pw9 / 9 : ℕ) : ℝ) / S68 + ((pw11 / 11 : ℕ) : ℝ) / S68 +
      ((pw13 / 13 : ℕ) : ℝ) / S68 + ((pw15 / 15 : ℕ) : ℝ) / S68 := by
    rw [hacc_def]; push_cast; ring
  norm_num at hd3 hd5 hd7 hd9 hd11 hd13 hd15
  refine ⟨?_, ?_, ?_⟩
  · rw [hRsum_eq, hcast]
    linarith [hu_lo, hd3.1, hd5.1, hd7.1, hd9.1, hd11.1, hd13.1, hd15.1]
  · rw [hRsum_eq, hcast]
    have hsum_err : (1 / S68 : ℝ) + (2 / 3 + 1) / S68 + (2 / 5 + 1) / S68 +
        (2 / 7 + 1) / S68 + (2 / 9 + 1) / S68 + (2 / 11 + 1) / S68 +
        (2 / 13 + 1) / S68 + (2 / 15 + 1) / S68 ≤ 14 / S68 := by
      rw [show (1 / S68 : ℝ) + (2 / 3 + 1) / S68 + (2 / 5 + 1) / S68 +
          (2 / 7 + 1) / S68 + (2 / 9 + 1) / S68 + (2 / 11 + 1) / S68 +
          (2 / 13 + 1) / S68 + (2 / 15 + 1) / S68 =
          (1 + (2/3+1) + (2/5+1) + (2/7+1) + (2/9+1) + (2/11+1) + (2/13+1) + (2/15+1)) / S68 by ring]
      exact div_le_div_of_nonneg_right (by norm_num) hS.le
    linarith [hu_hi, hd3.2, hd5.2, hd7.2, hd9.2, hd11.2, hd13.2, hd15.2, hsum_err]
  · rw [hRsum_eq]
    have ht15 : t ^ 15 ≤ 1 / 16 := le_trans (pow_le_pow_left₀ ht0 ht16 15) (by norm_num)
    linarith

private lemma atanh8_68_spec {anum den : ℕ} (hden : 0 < den) (hsmall : anum * 16 ≤ den) :
    let t : ℝ := (anum : ℝ) / den
    |Real.log ((1 + t) / (1 - t)) / Real.log 3 - (atanh8_68 anum den : ℝ) / S68| ≤ 40 / S68 := by
  intro t
  have hS : (0 : ℝ) < S68 := S68_pos
  have hden_r : (0 : ℝ) < den := by exact_mod_cast hden
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have ht16 : t ≤ 1 / 16 := by
    dsimp [t]; rw [div_le_div_iff₀ hden_r (by norm_num), one_mul]
    exact_mod_cast hsmall
  have ht1 : t < 1 := by linarith
  have hacc := atanh8_acc_bounds hden hsmall
  dsimp only at hacc
  obtain ⟨hacc_lo, hacc_hi, hRsum_le⟩ := hacc
  unfold atanh8_68
  set acc := atanh8_acc anum den
  clear_value acc
  let Rsum : ℝ := ∑ j ∈ Finset.range 8, t ^ (2 * j + 1) / (2 * j + 1 : ℝ)
  have htwo := two3_68_bounds
  have h2ln3_le : 2 / Real.log 3 ≤ 2 := by
    rw [div_le_iff₀ ln3_pos]; linarith [ln3_ge]
  have hmul_div := nat_div_bounds (a := acc * TWO3_68) (b := S68) (by decide)
  have hprod_lo : ((acc * TWO3_68 / S68 : ℕ) : ℝ) / S68 ≤ Rsum * (2 / Real.log 3) := by
    have h1 : ((acc * TWO3_68 / S68 : ℕ) : ℝ) / S68 ≤ ((acc : ℝ) / S68) * ((TWO3_68 : ℝ) / S68) := by
      have := div_le_div_of_nonneg_right hmul_div.1 hS.le
      have heq : ((acc * TWO3_68 : ℕ) : ℝ) / S68 / S68 =
          ((acc : ℝ) / S68) * ((TWO3_68 : ℝ) / S68) := by push_cast; ring
      linarith
    have h2 : ((acc : ℝ) / S68) * ((TWO3_68 : ℝ) / S68) ≤ Rsum * (2 / Real.log 3) :=
      mul_le_mul hacc_lo htwo.1 (by positivity) (by linarith [hacc_lo, show (0 : ℝ) ≤ (acc : ℝ) / S68 by positivity])
    linarith
  have hprod_hi : Rsum * (2 / Real.log 3) - ((acc * TWO3_68 / S68 : ℕ) : ℝ) / S68 ≤ 30 / S68 := by
    have h1 : ((acc : ℝ) / S68) * ((TWO3_68 : ℝ) / S68) ≤
        ((acc * TWO3_68 / S68 : ℕ) : ℝ) / S68 + 1 / S68 := by
      have := div_le_div_of_nonneg_right hmul_div.2 hS.le
      have heq : ((acc * TWO3_68 : ℕ) : ℝ) / S68 / S68 =
          ((acc : ℝ) / S68) * ((TWO3_68 : ℝ) / S68) := by push_cast; ring
      rw [heq, add_div] at this; exact this
    have h2 : Rsum * (2 / Real.log 3) - ((acc : ℝ) / S68) * ((TWO3_68 : ℝ) / S68) =
        (Rsum - (acc : ℝ) / S68) * (2 / Real.log 3) +
        ((acc : ℝ) / S68) * (2 / Real.log 3 - (TWO3_68 : ℝ) / S68) := by ring
    have h3 : (Rsum - (acc : ℝ) / S68) * (2 / Real.log 3) ≤ (14 / S68) * 2 :=
      mul_le_mul hacc_hi h2ln3_le (by positivity) (by positivity)
    have htwo_err : 2 / Real.log 3 - (TWO3_68 : ℝ) / S68 ≤ 1 / S68 := by
      have := htwo.2; push_cast at this; rw [add_div] at this; linarith
    have h4 : ((acc : ℝ) / S68) * (2 / Real.log 3 - (TWO3_68 : ℝ) / S68) ≤ 1 * (1 / S68) :=
      mul_le_mul (le_trans hacc_lo hRsum_le) htwo_err (by linarith [htwo.1]) (by positivity)
    have h30 : (14 / (S68 : ℝ)) * 2 + 1 * (1 / S68) + 1 / S68 = 30 / S68 := by ring
    linarith
  have hat := log_atanh_bounds ht0 ht1 8
  change 2 * Rsum ≤ Real.log ((1 + t) / (1 - t)) ∧
    Real.log ((1 + t) / (1 - t)) ≤ 2 * Rsum + 2 * t ^ (2 * 8 + 1) / ((2 * 8 + 1 : ℝ) * (1 - t ^ 2)) at hat
  have hat_lo : Rsum * (2 / Real.log 3) ≤ Real.log ((1 + t) / (1 - t)) / Real.log 3 := by
    have := div_le_div_of_nonneg_right hat.1 ln3_pos.le
    have heq : 2 * Rsum / Real.log 3 = Rsum * (2 / Real.log 3) := by ring
    linarith
  have hrem_an : (2 * t ^ 17 / (17 * (1 - t ^ 2))) / Real.log 3 ≤ 1 / S68 := by
    have h1 : t ^ 17 ≤ (1 / 16 : ℝ) ^ 17 := pow_le_pow_left₀ ht0 ht16 17
    have h2 : (15 / 16 : ℝ) ≤ 1 - t ^ 2 := by nlinarith
    have h3 : 2 * t ^ 17 / (17 * (1 - t ^ 2)) ≤ 2 * (1 / 16 : ℝ) ^ 17 / (17 * (15 / 16)) := by
      apply div_le_div₀ (by positivity) (by linarith) (by positivity) (by linarith)
    have h4 : 2 * (1 / 16 : ℝ) ^ 17 / (17 * (15 / 16)) / Real.log 3 ≤ 1 / S68 := by
      have hln : (1 : ℝ) ≤ Real.log 3 := by linarith [ln3_ge]
      have hnum : 2 * (1 / 16 : ℝ) ^ 17 / (17 * (15 / 16)) ≤ 1 / S68 := atanh8_rem_le
      have := div_le_self (by positivity : (0 : ℝ) ≤ 2 * (1 / 16 : ℝ) ^ 17 / (17 * (15 / 16))) hln
      linarith
    exact le_trans (div_le_div_of_nonneg_right h3 ln3_pos.le) h4
  have hat_hi : Real.log ((1 + t) / (1 - t)) / Real.log 3 ≤ Rsum * (2 / Real.log 3) + 1 / S68 := by
    have := div_le_div_of_nonneg_right hat.2 ln3_pos.le
    rw [add_div (2 * Rsum)] at this
    have heq : 2 * Rsum / Real.log 3 = Rsum * (2 / Real.log 3) := by ring
    have heq2 : (2 * t ^ (2 * 8 + 1) / ((2 * 8 + 1 : ℝ) * (1 - t ^ 2))) / Real.log 3 =
        (2 * t ^ 17 / (17 * (1 - t ^ 2))) / Real.log 3 := by norm_num
    linarith
  have h31 : (30 : ℝ) / S68 + 1 / S68 ≤ 40 / S68 := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hS.le
  rw [abs_le]
  constructor <;> linarith

private lemma atanh8_68_le_half {anum den : ℕ} (hden : 0 < den) (hsmall : anum * 16 ≤ den) :
    atanh8_68 anum den ≤ S68 / 2 := by
  have hS : (0 : ℝ) < S68 := S68_pos
  have hden_r : (0 : ℝ) < den := by exact_mod_cast hden
  have hat := atanh8_68_spec hden hsmall
  have h1 : (atanh8_68 anum den : ℝ) / S68 ≤
      Real.log ((1 + (anum : ℝ) / den) / (1 - (anum : ℝ) / den)) / Real.log 3 + 40 / S68 := by
    have := (abs_le.mp hat).1; linarith
  have ht_le : (anum : ℝ) / den ≤ 1 / 16 := by
    rw [div_le_div_iff₀ hden_r (by norm_num), one_mul]
    exact_mod_cast hsmall
  have ht_nn : (0 : ℝ) ≤ (anum : ℝ) / den := by positivity
  have hfrac_le : (1 + (anum : ℝ) / den) / (1 - (anum : ℝ) / den) ≤ 17 / 15 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hlog_le : Real.log ((1 + (anum : ℝ) / den) / (1 - (anum : ℝ) / den)) ≤ 2 / 15 := by
    have hpos : 0 < (1 + (anum : ℝ) / den) / (1 - (anum : ℝ) / den) :=
      div_pos (by linarith) (by linarith)
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  have hdiv_le : (atanh8_68 anum den : ℝ) / S68 ≤ 1 / 4 := by
    have hln1 : (1 : ℝ) ≤ Real.log 3 := by linarith [ln3_ge]
    have h0 : Real.log ((1 + (anum : ℝ) / den) / (1 - (anum : ℝ) / den)) / Real.log 3 ≤ 2 / 15 := by
      rw [div_le_iff₀ ln3_pos]; linarith
    have h40 : (40 : ℝ) / S68 ≤ 1 / 100 := forty_div_S68_le
    linarith
  have hdiff_r : (atanh8_68 anum den : ℝ) ≤ (S68 / 2 : ℕ) := by
    have : (atanh8_68 anum den : ℝ) ≤ S68 / 4 := by rw [div_le_iff₀ hS] at hdiv_le; linarith
    have hhr : ((S68 / 2 : ℕ) : ℝ) = (S68 : ℝ) / 2 := by
      have : ((S68 / 2 : ℕ) : ℝ) * 2 = S68 := by exact_mod_cast half_S68_mul
      linarith
    linarith
  exact_mod_cast hdiff_r

private lemma log3_68_branch {N e : ℕ} (hN1 : 200 ≤ N) (he_lo : 7 ≤ e) (he_hi : e ≤ 51)
    (an ad : ℕ) (d2pos : Bool) (d2abs : ℕ) (d3pos : Bool) (d3abs : ℕ)
    (han : 0 < an) (had : 0 < ad)
    (hd2 : d2abs ≤ 4) (hd2neg : d2pos = false → d2abs ≤ 3) (hd3 : d3abs ≤ 2)
    (hanch : ((an : ℝ) / ad = (2 : ℝ) ^ (if d2pos then (d2abs : ℤ) else -(d2abs : ℤ)) *
        (3 : ℝ) ^ (if d3pos then (d3abs : ℤ) else -(d3abs : ℤ))))
    (hsmall : (if N * ad < 2 ^ e * an then 2 ^ e * an - N * ad else N * ad - 2 ^ e * an) * 16 ≤
      N * ad + 2 ^ e * an) :
    |Real.log (N : ℝ) / Real.log 3 -
      (log3_68_eval N e an ad d2pos d2abs d3pos d3abs : ℝ) / S68| ≤ 120 / S68 := by
  unfold log3_68_eval
  have hS : (0 : ℝ) < S68 := S68_pos
  set lhs := N * ad
  set rhs := 2 ^ e * an
  set neg := lhs < rhs
  set anum := if neg then rhs - lhs else lhs - rhs
  set diff := atanh8_68 anum (lhs + rhs)
  set base2 := if d2pos then (e + d2abs) * ALPHA68 else (e - d2abs) * ALPHA68
  set base := if d3pos then base2 + d3abs * S68 else base2 - d3abs * S68
  change |Real.log (N : ℝ) / Real.log 3 -
    ((if neg then base - diff else base + diff : ℕ) : ℝ) / S68| ≤ 120 / S68
  have hden_pos : 0 < lhs + rhs := Nat.add_pos_left (Nat.mul_pos (by omega) had) _
  have hat := atanh8_68_spec hden_pos hsmall
  have hN_pos : (0 : ℝ) < N := by positivity
  have han_r : (0 : ℝ) < an := by exact_mod_cast han
  have had_r : (0 : ℝ) < ad := by exact_mod_cast had
  have hp2_r : (0 : ℝ) < (2 ^ e : ℕ) := by positivity
  have hlog_anch : Real.log ((2 ^ e : ℕ) * (an : ℝ) / ad) / Real.log 3 =
      ((if d2pos then (e + d2abs : ℕ) else (e - d2abs : ℕ) : ℕ) : ℝ) * α +
      (if d3pos then (d3abs : ℝ) else -(d3abs : ℝ)) := by
    rw [mul_div_assoc, hanch, Nat.cast_pow, Nat.cast_ofNat]
    have h2eq : (2 : ℝ) ^ e * ((2 : ℝ) ^ (if d2pos then (d2abs : ℤ) else -(d2abs : ℤ))) =
        (2 : ℝ) ^ ((if d2pos then (e + d2abs : ℕ) else (e - d2abs : ℕ) : ℕ) : ℤ) := by
      rw [← zpow_natCast (2 : ℝ) e, ← zpow_add₀ (by norm_num)]
      congr 1; cases d2pos
      · simp; omega
      · simp
    rw [← mul_assoc, h2eq, zpow_natCast]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_zpow]
    rw [add_div, mul_div_assoc]
    have h3ne : Real.log 3 ≠ 0 := ne_of_gt ln3_pos
    rw [mul_div_cancel_right₀ _ h3ne]
    cases d3pos <;> simp [α]
  have hlog_split : Real.log (N : ℝ) / Real.log 3 =
      Real.log ((2 ^ e : ℕ) * (an : ℝ) / ad) / Real.log 3 +
      Real.log ((lhs : ℝ) / rhs) / Real.log 3 := by
    have hr : (N : ℝ) = ((2 ^ e : ℕ) * (an : ℝ) / ad) * ((lhs : ℝ) / rhs) := by
      dsimp [lhs, rhs]; push_cast; field_simp [ne_of_gt had_r, ne_of_gt han_r, ne_of_gt hp2_r]
    conv_lhs => rw [hr]
    rw [Real.log_mul (by positivity) (by positivity), add_div]
  have hlog_t : Real.log ((lhs : ℝ) / rhs) / Real.log 3 =
      if neg then -(Real.log ((1 + (anum : ℝ) / (lhs + rhs)) /
          (1 - (anum : ℝ) / (lhs + rhs))) / Real.log 3)
      else Real.log ((1 + (anum : ℝ) / (lhs + rhs)) /
          (1 - (anum : ℝ) / (lhs + rhs))) / Real.log 3 := by
    have hlr_pos : (0 : ℝ) < (lhs : ℝ) + rhs := by exact_mod_cast hden_pos
    have hl_pos : (0 : ℝ) < lhs := by dsimp [lhs]; exact_mod_cast Nat.mul_pos (by omega) had
    have hr_pos : (0 : ℝ) < rhs := by dsimp [rhs]; exact_mod_cast Nat.mul_pos (Nat.pow_pos (by decide)) han
    by_cases hlt : lhs < rhs
    · have hanum : (anum : ℝ) = (rhs : ℝ) - lhs := by
        dsimp [anum, neg]; rw [if_pos hlt]; exact Nat.cast_sub hlt.le
      have hfrac : (1 + (anum : ℝ) / (lhs + rhs)) / (1 - (anum : ℝ) / (lhs + rhs)) =
          (rhs : ℝ) / lhs := by
        rw [hanum]
        have h1 : 1 + ((rhs : ℝ) - lhs) / ((lhs : ℝ) + rhs) = (2 * rhs) / ((lhs : ℝ) + rhs) := by
          field_simp [ne_of_gt hlr_pos]; ring
        have h2 : 1 - ((rhs : ℝ) - lhs) / ((lhs : ℝ) + rhs) = (2 * lhs) / ((lhs : ℝ) + rhs) := by
          field_simp [ne_of_gt hlr_pos]; ring
        rw [h1, h2]; field_simp [ne_of_gt hlr_pos, ne_of_gt hl_pos]
      rw [if_pos hlt, hfrac, Real.log_div (ne_of_gt hl_pos) (ne_of_gt hr_pos),
        Real.log_div (ne_of_gt hr_pos) (ne_of_gt hl_pos)]
      ring
    · have hle : rhs ≤ lhs := Nat.le_of_not_lt hlt
      have hanum : (anum : ℝ) = (lhs : ℝ) - rhs := by
        dsimp [anum, neg]; rw [if_neg hlt]; exact Nat.cast_sub hle
      have hfrac : (1 + (anum : ℝ) / (lhs + rhs)) / (1 - (anum : ℝ) / (lhs + rhs)) =
          (lhs : ℝ) / rhs := by
        rw [hanum]
        have h1 : 1 + ((lhs : ℝ) - rhs) / ((lhs : ℝ) + rhs) = (2 * lhs) / ((lhs : ℝ) + rhs) := by
          field_simp [ne_of_gt hlr_pos]; ring
        have h2 : 1 - ((lhs : ℝ) - rhs) / ((lhs : ℝ) + rhs) = (2 * rhs) / ((lhs : ℝ) + rhs) := by
          field_simp [ne_of_gt hlr_pos]; ring
        rw [h1, h2]; field_simp [ne_of_gt hlr_pos, ne_of_gt hr_pos]
      rw [if_neg hlt, hfrac]
  have hbase2_ge : 4 * ALPHA68 ≤ base2 := by
    dsimp [base2]; cases d2pos with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have := hd2neg rfl
      exact Nat.mul_le_mul_right _ (by omega)
    | true =>
      simp only [↓reduceIte]
      exact Nat.mul_le_mul_right _ (by omega)
  have hbase_ge : d3abs * S68 ≤ base2 := by
    have h4a := four_alpha68_ge
    have : d3abs * S68 ≤ 2 * S68 := Nat.mul_le_mul_right _ hd3
    omega
  have hdiff_le : diff ≤ S68 / 2 := atanh8_68_le_half hden_pos hsmall
  have hbase_ge_diff : diff ≤ base := by
    have h4a := four_alpha68_ge
    dsimp [base]; cases d3pos with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have : d3abs * S68 ≤ 2 * S68 := Nat.mul_le_mul_right _ hd3
      omega
    | true =>
      simp only [↓reduceIte]
      omega
  let e' : ℕ := if d2pos then e + d2abs else e - d2abs
  have he'_le : e' ≤ 55 := by dsimp [e']; cases d2pos <;> simp <;> omega
  have hbase_r : (base : ℝ) / S68 =
      (e' : ℝ) * ((ALPHA68 : ℝ) / S68) + (if d3pos then (d3abs : ℝ) else -(d3abs : ℝ)) := by
    dsimp only [base, e']
    cases d3pos with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Nat.cast_sub hbase_ge]; dsimp only [base2]; push_cast; field_simp [ne_of_gt hS]
      cases d2pos
      · simp; ring
      · simp; ring
    | true =>
      simp only [↓reduceIte]
      dsimp only [base2]; push_cast; field_simp [ne_of_gt hS]
      cases d2pos
      · simp
      · simp; ring
  have ha68 := alpha68_bounds
  have hbase_err : |(e' : ℝ) * α + (if d3pos then (d3abs : ℝ) else -(d3abs : ℝ)) - (base : ℝ) / S68| ≤ 55 / S68 := by
    rw [hbase_r, abs_le]
    have ha_err : α - (ALPHA68 : ℝ) / S68 ≤ 1 / S68 := by
      have := ha68.2; push_cast at this; rw [add_div] at this; linarith
    have he'_r : (e' : ℝ) ≤ 55 := by exact_mod_cast he'_le
    have h1 : 0 ≤ (e' : ℝ) * (α - (ALPHA68 : ℝ) / S68) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith [ha68.1])
    have h2 : (e' : ℝ) * (α - (ALPHA68 : ℝ) / S68) ≤ 55 / S68 := by
      have := mul_le_mul he'_r ha_err (by linarith [ha68.1]) (by norm_num)
      rwa [mul_one_div] at this
    constructor <;> linarith
  rw [hlog_split, hlog_anch, hlog_t]
  have hfin_r : ((if neg then base - diff else base + diff : ℕ) : ℝ) / S68 =
      if neg then (base : ℝ) / S68 - (diff : ℝ) / S68 else (base : ℝ) / S68 + (diff : ℝ) / S68 := by
    by_cases hneg : neg
    · rw [if_pos hneg, if_pos hneg, Nat.cast_sub hbase_ge_diff, sub_div]
    · rw [if_neg hneg, if_neg hneg, Nat.cast_add, add_div]
  rw [hfin_r]
  have hcast_den : ((lhs + rhs : ℕ) : ℝ) = (lhs : ℝ) + rhs := Nat.cast_add lhs rhs
  dsimp only at hat
  rw [hcast_den] at hat
  rw [abs_le] at hbase_err hat ⊢
  have h95 : (55 : ℝ) / S68 + 40 / S68 ≤ 120 / S68 := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hS.le
  by_cases hneg : neg
  · rw [if_pos hneg, if_pos hneg]
    dsimp only [e', diff] at hbase_err ⊢
    constructor <;> linarith
  · rw [if_neg hneg, if_neg hneg]
    dsimp only [e', diff] at hbase_err ⊢
    constructor <;> linarith

private lemma log3_68_spec {N : ℕ} (hN1 : 200 ≤ N) (hN2 : N < 2 ^ 52) :
    |Real.log (N : ℝ) / Real.log 3 - (log3_68 N : ℝ) / S68| ≤ 120 / S68 := by
  have hb := bitLen_spec (by omega : 1 ≤ N) (by omega : N < 2 ^ 64)
  set e := bitLen N - 1
  have he_lo : 7 ≤ e := by
    by_contra hlt; push Not at hlt
    have : bitLen N ≤ 7 := by omega
    have hpow : 2 ^ bitLen N ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) this
    omega
  have he_hi : e ≤ 51 := by
    by_contra hgt; push Not at hgt
    have hpow : 2 ^ 52 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) hgt
    omega
  have hp2_lo : 2 ^ e ≤ N := hb.1
  have hp2_hi : N < 2 * 2 ^ e := by
    have hbe : bitLen N = e + 1 := by omega
    rw [hbe, pow_succ'] at hb
    exact hb.2
  have he_eq : bitLen N - 1 = e := rfl
  clear_value e
  unfold log3_68
  rw [he_eq]
  dsimp only
  by_cases h1 : N * 16 < 17 * 2 ^ e
  · rw [if_pos h1]
    exact log3_68_branch hN1 he_lo he_hi 1 1 true 0 true 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by split_ifs <;> omega)
  · rw [if_neg h1]
    by_cases h2 : N * 16 < 19 * 2 ^ e
    · rw [if_pos h2]
      exact log3_68_branch hN1 he_lo he_hi 9 8 false 3 true 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by split_ifs <;> omega)
    · rw [if_neg h2]
      by_cases h3 : N * 16 < 23 * 2 ^ e
      · rw [if_pos h3]
        exact log3_68_branch hN1 he_lo he_hi 4 3 true 2 false 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by split_ifs <;> omega)
      · rw [if_neg h3]
        by_cases h4 : N * 16 < 26 * 2 ^ e
        · rw [if_pos h4]
          exact log3_68_branch hN1 he_lo he_hi 3 2 false 1 true 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by split_ifs <;> omega)
        · rw [if_neg h4]
          by_cases h5 : N * 16 < 30 * 2 ^ e
          · rw [if_pos h5]
            exact log3_68_branch hN1 he_lo he_hi 16 9 true 4 false 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by split_ifs <;> omega)
          · rw [if_neg h5]
            exact log3_68_branch hN1 he_lo he_hi 2 1 true 1 true 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by split_ifs <;> omega)

-- Helper for deltaLog3_68 polynomial accumulator and remainder bound
private lemma deltaLog3_acc_bounds {dn den : ℕ} (hden : 0 < den) (hsmall : dn * 16 ≤ den) :
    let u := (dn * S68) / den
    let u2 := (u * u) / S68
    let pw3 := (u * u2) / S68
    let pw5 := (pw3 * u2) / S68
    let rem7 := ((pw5 + 3) * (u2 + 3)) / S68 + 3
    let acc := u + pw3 / 3 + pw5 / 5
    let t : ℝ := (dn : ℝ) / den
    let Rsum : ℝ := ∑ j ∈ Finset.range 3, t ^ (2 * j + 1) / (2 * j + 1 : ℝ)
    (acc : ℝ) / S68 ≤ Rsum ∧ Rsum - (acc : ℝ) / S68 ≤ 5 / S68 ∧
    Rsum ≤ 1 ∧ t ^ 7 ≤ (rem7 : ℝ) / S68 := by
  intro u u2 pw3 pw5 rem7 acc t Rsum
  have hS : (0 : ℝ) < S68 := S68_pos
  have hden_r : (0 : ℝ) < den := by exact_mod_cast hden
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have ht16 : t ≤ 1 / 16 := by
    dsimp [t]; rw [div_le_div_iff₀ hden_r (by norm_num), one_mul]
    exact_mod_cast hsmall
  have h13 : (1 : ℝ) / S68 ≤ 3 / S68 := div_le_div_of_nonneg_right (by norm_num) hS.le
  have h23 : (2 : ℝ) / S68 ≤ 3 / S68 := div_le_div_of_nonneg_right (by norm_num) hS.le
  have ht2 : t ^ 2 ≤ 1 / 16 := by nlinarith
  have ht3 : t ^ 3 ≤ 1 / 16 := by nlinarith
  have hu_div := nat_div_bounds (a := dn * S68) (b := den) hden
  have hu_lo : (u : ℝ) / S68 ≤ t := by
    dsimp [t, u]; rw [div_le_div_iff₀ hS hden_r]
    have := (le_div_iff₀ hden_r).mp (by simpa [Nat.cast_mul] using hu_div.1)
    linarith
  have hu_hi : t - (u : ℝ) / S68 ≤ 1 / S68 := by
    have h1' : (dn : ℝ) * S68 / den ≤ (u : ℝ) + 1 := by simpa [Nat.cast_mul] using hu_div.2
    have h2 : t = ((dn : ℝ) * S68 / den) / S68 := by dsimp [t]; field_simp [ne_of_gt hS]
    rw [h2]; have := div_le_div_of_nonneg_right h1' hS.le; rw [add_div] at this; linarith
  have hu2 : (u2 : ℝ) / S68 ≤ t ^ 2 ∧ t ^ 2 - (u2 : ℝ) / S68 ≤ 2 / S68 := by
    simpa [← sq t] using mul_div_S68_step ht0 ht16 ht0 ht16 hu_lo (by linarith) hu_lo (by linarith)
  have hp3 : (pw3 : ℝ) / S68 ≤ t ^ 3 ∧ t ^ 3 - (pw3 : ℝ) / S68 ≤ 2 / S68 := by
    simpa [show t * t ^ 2 = t ^ 3 by ring] using
      mul_div_S68_step ht0 ht16 (by positivity) ht2 hu_lo (by linarith) hu2.1 (by linarith [hu2.2])
  have hp5 : (pw5 : ℝ) / S68 ≤ t ^ 5 ∧ t ^ 5 - (pw5 : ℝ) / S68 ≤ 2 / S68 := by
    simpa [show t ^ 3 * t ^ 2 = t ^ 5 by ring] using
      mul_div_S68_step (by positivity) ht3 (by positivity) ht2 hp3.1 (by linarith [hp3.2]) hu2.1 (by linarith [hu2.2])
  have ht7_le : t ^ 7 ≤ (rem7 : ℝ) / S68 := by
    have h1' : t ^ 5 ≤ ((pw5 + 3 : ℕ) : ℝ) / S68 := by
      push_cast; rw [add_div]; linarith [hp5.2]
    have h2' : t ^ 2 ≤ ((u2 + 3 : ℕ) : ℝ) / S68 := by
      push_cast; rw [add_div]; linarith [hu2.2]
    have hmul : t ^ 7 ≤ (((pw5 + 3) * (u2 + 3) : ℕ) : ℝ) / S68 / S68 := by
      have := mul_le_mul h1' h2' (by positivity) (by positivity)
      have heq1 : t ^ 5 * t ^ 2 = t ^ 7 := by ring
      have heq2 : ((pw5 + 3 : ℕ) : ℝ) / S68 * (((u2 + 3 : ℕ) : ℝ) / S68) =
          (((pw5 + 3) * (u2 + 3) : ℕ) : ℝ) / S68 / S68 := by push_cast; ring
      linarith
    have hd := nat_div_bounds (a := (pw5 + 3) * (u2 + 3)) (b := S68) (by decide)
    have hstep := div_le_div_of_nonneg_right hd.2 hS.le
    rw [add_div] at hstep
    have hrem : ((rem7 : ℕ) : ℝ) / S68 =
        ((((pw5 + 3) * (u2 + 3) / S68 : ℕ) : ℝ) + 3) / S68 := by dsimp [rem7]; push_cast; ring
    rw [hrem, add_div]
    linarith
  have hd3 := div_term_S68 (by decide : 0 < 3) hp3.1 hp3.2
  have hd5 := div_term_S68 (by decide : 0 < 5) hp5.1 hp5.2
  have hRsum_eq : Rsum = t + t ^ 3 / 3 + t ^ 5 / 5 := by
    dsimp [Rsum]; simp [Finset.sum_range_succ]; ring
  have hcast : (acc : ℝ) / S68 = (u : ℝ) / S68 + ((pw3 / 3 : ℕ) : ℝ) / S68 +
      ((pw5 / 5 : ℕ) : ℝ) / S68 := by dsimp [acc]; push_cast; ring
  refine ⟨?_, ?_, ?_, ht7_le⟩
  · rw [hRsum_eq, hcast]; norm_num at hd3 hd5; linarith [hu_lo, hd3.1, hd5.1]
  · rw [hRsum_eq, hcast]; norm_num at hd3 hd5
    have : (1 / S68 : ℝ) + (2 / 3 + 1) / S68 + (2 / 5 + 1) / S68 ≤ 5 / S68 := by
      rw [show (1 / S68 : ℝ) + (2 / 3 + 1) / S68 + (2 / 5 + 1) / S68 =
          (1 + (2/3+1) + (2/5+1)) / S68 by ring]
      exact div_le_div_of_nonneg_right (by norm_num) hS.le
    linarith [hu_hi, hd3.2, hd5.2, this]
  · rw [hRsum_eq]; nlinarith

-- Soundness of deltaLog3_68
private lemma deltaLog3_68_spec {num0 num1 : ℕ} (h0 : 0 < num0) (h1 : 0 < num1)
    (hsmall : (if num1 < num0 then num0 - num1 else num1 - num0) * 16 ≤ num1 + num0) :
    let res := deltaLog3_68 num0 num1
    |Real.log ((num1 : ℝ) / num0) / Real.log 3 -
      (if res.1 then -((res.2.1 : ℝ) / S68) else (res.2.1 : ℝ) / S68)| ≤
      ((res.2.2 + 30 : ℕ) : ℝ) / S68 := by
  have hS : (0 : ℝ) < S68 := S68_pos
  have hden_pos : 0 < num1 + num0 := by omega
  have hden_r : (0 : ℝ) < num1 + num0 := by exact_mod_cast hden_pos
  have h0r : (0 : ℝ) < num0 := by exact_mod_cast h0
  have h1r : (0 : ℝ) < num1 := by exact_mod_cast h1
  unfold deltaLog3_68
  set dn := if num1 < num0 then num0 - num1 else num1 - num0
  have hacc_all := deltaLog3_acc_bounds (dn := dn) (den := num1 + num0) hden_pos hsmall
  set u := (dn * S68) / (num1 + num0)
  set u2 := (u * u) / S68
  set pw3 := (u * u2) / S68
  set pw5 := (pw3 * u2) / S68
  set rem7 := ((pw5 + 3) * (u2 + 3)) / S68 + 3
  set acc := u + pw3 / 3 + pw5 / 5
  set dlog := (acc * TWO3_68) / S68
  have hdlog_def : dlog = (acc * TWO3_68) / S68 := rfl
  change |Real.log ((num1 : ℝ) / num0) / Real.log 3 -
    (if decide (num1 < num0) = true then -((dlog : ℝ) / S68) else (dlog : ℝ) / S68)| ≤
    ((rem7 + 30 : ℕ) : ℝ) / S68
  simp only [decide_eq_true_eq]
  rcases hacc_all with ⟨hacc_lo, hacc_hi, hRsum_le, ht7_le⟩
  change (acc : ℝ) / S68 ≤ _ at hacc_lo
  change _ - (acc : ℝ) / S68 ≤ 5 / S68 at hacc_hi
  change _ ≤ (rem7 : ℝ) / S68 at ht7_le
  clear_value u u2 pw3 pw5 rem7 dlog acc
  let t : ℝ := (dn : ℝ) / ((num1 + num0 : ℕ) : ℝ)
  let Rsum : ℝ := ∑ j ∈ Finset.range 3, t ^ (2 * j + 1) / (2 * j + 1 : ℝ)
  have hden_nat_r : (0 : ℝ) < ((num1 + num0 : ℕ) : ℝ) := by exact_mod_cast hden_pos
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have ht16 : t ≤ 1 / 16 := by
    dsimp [t]; rw [div_le_div_iff₀ hden_nat_r (by norm_num), one_mul]
    exact_mod_cast hsmall
  have ht1 : t < 1 := by linarith
  have htwo := two3_68_bounds
  have h2ln3_le : 2 / Real.log 3 ≤ 2 := by rw [div_le_iff₀ ln3_pos]; linarith [ln3_ge]
  have hmul_div := nat_div_bounds (a := acc * TWO3_68) (b := S68) (by decide)
  have hprod_lo : (dlog : ℝ) / S68 ≤ Rsum * (2 / Real.log 3) := by
    have h1' : (dlog : ℝ) / S68 ≤ ((acc : ℝ) / S68) * ((TWO3_68 : ℝ) / S68) := by
      have := div_le_div_of_nonneg_right hmul_div.1 hS.le
      rw [hdlog_def]
      have heq : ((acc * TWO3_68 : ℕ) : ℝ) / S68 / S68 =
          ((acc : ℝ) / S68) * ((TWO3_68 : ℝ) / S68) := by push_cast; ring
      linarith
    have h2' : ((acc : ℝ) / S68) * ((TWO3_68 : ℝ) / S68) ≤ Rsum * (2 / Real.log 3) :=
      mul_le_mul hacc_lo htwo.1 (by positivity) (by linarith [hacc_lo, show (0 : ℝ) ≤ (acc : ℝ) / S68 by positivity])
    linarith
  have hprod_hi : Rsum * (2 / Real.log 3) - (dlog : ℝ) / S68 ≤ 12 / S68 := by
    have h1' : ((acc : ℝ) / S68) * ((TWO3_68 : ℝ) / S68) ≤ (dlog : ℝ) / S68 + 1 / S68 := by
      have := div_le_div_of_nonneg_right hmul_div.2 hS.le
      have heq : ((acc * TWO3_68 : ℕ) : ℝ) / S68 / S68 =
          ((acc : ℝ) / S68) * ((TWO3_68 : ℝ) / S68) := by push_cast; ring
      rw [heq, add_div, ← hdlog_def] at this; exact this
    have h2' : Rsum * (2 / Real.log 3) - ((acc : ℝ) / S68) * ((TWO3_68 : ℝ) / S68) =
        (Rsum - (acc : ℝ) / S68) * (2 / Real.log 3) +
        ((acc : ℝ) / S68) * (2 / Real.log 3 - (TWO3_68 : ℝ) / S68) := by ring
    have h3' : (Rsum - (acc : ℝ) / S68) * (2 / Real.log 3) ≤ (5 / S68) * 2 :=
      mul_le_mul hacc_hi h2ln3_le (by positivity) (by positivity)
    have htwo_err : 2 / Real.log 3 - (TWO3_68 : ℝ) / S68 ≤ 1 / S68 := by
      have := htwo.2; push_cast at this; rw [add_div] at this; linarith
    have h4' : ((acc : ℝ) / S68) * (2 / Real.log 3 - (TWO3_68 : ℝ) / S68) ≤ 1 * (1 / S68) :=
      mul_le_mul (le_trans hacc_lo hRsum_le) htwo_err (by linarith [htwo.1]) (by positivity)
    have h12 : (5 / (S68 : ℝ)) * 2 + 1 * (1 / S68) + 1 / S68 = 12 / S68 := by ring
    linarith
  have hat := log_atanh_bounds ht0 ht1 3
  change 2 * Rsum ≤ Real.log ((1 + t) / (1 - t)) ∧
    Real.log ((1 + t) / (1 - t)) ≤ 2 * Rsum + 2 * t ^ (2 * 3 + 1) / ((2 * 3 + 1 : ℝ) * (1 - t ^ 2)) at hat
  have hat_lo : Rsum * (2 / Real.log 3) ≤ Real.log ((1 + t) / (1 - t)) / Real.log 3 := by
    have := div_le_div_of_nonneg_right hat.1 ln3_pos.le
    have heq : 2 * Rsum / Real.log 3 = Rsum * (2 / Real.log 3) := by ring
    linarith
  have hrem_an : (2 * t ^ 7 / (7 * (1 - t ^ 2))) / Real.log 3 ≤ t ^ 7 := by
    have h1' : (15 / 16 : ℝ) ≤ 1 - t ^ 2 := by nlinarith
    have h2' : 2 * t ^ 7 / (7 * (1 - t ^ 2)) ≤ t ^ 7 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [pow_nonneg ht0 7]
    have hln1 : (1 : ℝ) ≤ Real.log 3 := by linarith [ln3_ge]
    have h3' := div_le_self (by positivity : (0 : ℝ) ≤ 2 * t ^ 7 / (7 * (1 - t ^ 2))) hln1
    linarith
  have hat_hi : Real.log ((1 + t) / (1 - t)) / Real.log 3 ≤ Rsum * (2 / Real.log 3) + (rem7 : ℝ) / S68 := by
    have := div_le_div_of_nonneg_right hat.2 ln3_pos.le
    rw [add_div (2 * Rsum)] at this
    have heq : 2 * Rsum / Real.log 3 = Rsum * (2 / Real.log 3) := by ring
    have heq2 : (2 * t ^ (2 * 3 + 1) / ((2 * 3 + 1 : ℝ) * (1 - t ^ 2))) / Real.log 3 =
        (2 * t ^ 7 / (7 * (1 - t ^ 2))) / Real.log 3 := by norm_num
    linarith
  have hlog_eq : Real.log ((num1 : ℝ) / num0) / Real.log 3 =
      if num1 < num0 then -(Real.log ((1 + t) / (1 - t)) / Real.log 3)
      else Real.log ((1 + t) / (1 - t)) / Real.log 3 := by
    by_cases hlt : num1 < num0
    · have hdn : (dn : ℝ) = (num0 : ℝ) - num1 := by
        dsimp [dn]; rw [if_pos hlt]; exact Nat.cast_sub hlt.le
      have hfrac : (1 + t) / (1 - t) = (num0 : ℝ) / num1 := by
        have h1' : 1 + t = (2 * (num0 : ℝ)) / ((num1 : ℝ) + num0) := by
          dsimp [t]; rw [hdn, Nat.cast_add]; field_simp [ne_of_gt hden_r]; ring
        have h2' : 1 - t = (2 * (num1 : ℝ)) / ((num1 : ℝ) + num0) := by
          dsimp [t]; rw [hdn, Nat.cast_add]; field_simp [ne_of_gt hden_r]; ring
        rw [h1', h2']; field_simp [ne_of_gt hden_r, ne_of_gt h1r]
      rw [if_pos hlt, hfrac, Real.log_div (ne_of_gt h1r) (ne_of_gt h0r),
        Real.log_div (ne_of_gt h0r) (ne_of_gt h1r)]; ring
    · have hle : num0 ≤ num1 := Nat.le_of_not_lt hlt
      have hdn : (dn : ℝ) = (num1 : ℝ) - num0 := by
        dsimp [dn]; rw [if_neg hlt]; exact Nat.cast_sub hle
      have hfrac : (1 + t) / (1 - t) = (num1 : ℝ) / num0 := by
        dsimp [t]; rw [hdn, Nat.cast_add]; field_simp [ne_of_gt hden_r, ne_of_gt h0r]; ring
      rw [if_neg hlt, hfrac]
  have h12_30 : (12 : ℝ) / S68 ≤ 30 / S68 := div_le_div_of_nonneg_right (by norm_num) hS.le
  rw [hlog_eq, abs_le, Nat.cast_add, add_div]
  by_cases hlt : num1 < num0
  · simp only [hlt, ↓reduceIte]
    constructor <;> linarith
  · simp only [hlt, ↓reduceIte]
    constructor <;> linarith

-- =========================================================================
-- Part 4: Soundness of point checks, modular search, and interval checks
-- =========================================================================

private def BadTriple (k r p : ℕ) : Prop :=
  64 ≤ k ∧ k < 2 ^ 48 ∧ (p = 9 ∨ p = 11) ∧
  2 ^ (k + 4) < 3 ^ r * (3 * k + p) ∧
  2 ^ 56 * (3 ^ r * (3 * k + p) - 2 ^ (k + 4)) ≤ 2 ^ (k + 4)

private lemma badTriple_log_squeeze {k r p : ℕ} (h : BadTriple k r p) :
    0 < (r : ℝ) - (((k + 4 : ℕ) : ℝ) * α - Real.log ((3 * k + p : ℕ) : ℝ) / Real.log 3) ∧
    (r : ℝ) - (((k + 4 : ℕ) : ℝ) * α - Real.log ((3 * k + p : ℕ) : ℝ) / Real.log 3) ≤
      (4096 : ℝ) / S68 := by
  rcases h with ⟨hk64, _, hp, hlt, hle⟩
  have h2pow : (0 : ℝ) < (2 : ℝ) ^ (k + 4) := by positivity
  have h3pow : (0 : ℝ) < (3 : ℝ) ^ r := by positivity
  have hlin : (0 : ℝ) < ((3 * k + p : ℕ) : ℝ) := by positivity
  have hlt_r : (2 : ℝ) ^ (k + 4) < (3 : ℝ) ^ r * ((3 * k + p : ℕ) : ℝ) := by exact_mod_cast hlt
  have hle_nat : 2 ^ 56 * (3 ^ r * (3 * k + p)) ≤ (2 ^ 56 + 1) * 2 ^ (k + 4) := by
    have := Nat.mul_le_mul_left (2 ^ 56) (Nat.le_of_lt hlt)
    omega
  have hle_r : (3 : ℝ) ^ r * ((3 * k + p : ℕ) : ℝ) ≤ (1 + (1 : ℝ) / 2 ^ 56) * (2 : ℝ) ^ (k + 4) := by
    have h1 : (2 : ℝ) ^ 56 * ((3 : ℝ) ^ r * ((3 * k + p : ℕ) : ℝ)) ≤
        ((2 : ℝ) ^ 56 + 1) * (2 : ℝ) ^ (k + 4) := by exact_mod_cast hle_nat
    have h56 : (0 : ℝ) < (2 : ℝ) ^ 56 := by positivity
    nlinarith [div_mul_cancel₀ (1 : ℝ) (ne_of_gt h56)]
  have hlog1 := Real.log_lt_log h2pow hlt_r
  have hlog2 := Real.log_le_log (mul_pos h3pow hlin) hle_r
  rw [Real.log_pow, Real.log_mul (ne_of_gt h3pow) (ne_of_gt hlin), Real.log_pow] at hlog1
  rw [Real.log_mul (ne_of_gt h3pow) (ne_of_gt hlin), Real.log_pow,
    Real.log_mul (by positivity) (ne_of_gt h2pow), Real.log_pow] at hlog2
  have h1p : Real.log (1 + (1 : ℝ) / 2 ^ 56) ≤ (1 : ℝ) / 2 ^ 56 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + (1 : ℝ) / 2 ^ 56)
    linarith
  have h4096 : (1 : ℝ) / 2 ^ 56 = (4096 : ℝ) / S68 := by unfold S68; norm_num
  constructor
  · have := div_lt_div_of_pos_right hlog1 ln3_pos
    rw [add_div, mul_div_assoc, mul_div_cancel_right₀ _ (ne_of_gt ln3_pos)] at this
    dsimp [α]; linarith
  · have := div_le_div_of_nonneg_right hlog2 ln3_pos.le
    rw [add_div, add_div, mul_div_assoc (r : ℝ), div_self (ne_of_gt ln3_pos), mul_one,
      mul_div_assoc] at this
    have hln1 : (1 : ℝ) ≤ Real.log 3 := by linarith [ln3_ge]
    have hdiv1 : Real.log (1 + (1 : ℝ) / 2 ^ 56) / Real.log 3 ≤ (1 : ℝ) / 2 ^ 56 := by
      have hge1 : (1 : ℝ) ≤ 1 + (1 : ℝ) / 2 ^ 56 := by norm_num
      have := div_le_self (Real.log_nonneg hge1) hln1
      linarith
    dsimp [α]; linarith

private lemma int_frac_contradiction {x : ℝ} {rem err : ℕ} {m : ℤ}
    (hx_lo : 0 < x) (hx_hi : x ≤ (4096 : ℝ) / S68)
    (hclose : |x - (m : ℝ) + (rem : ℝ) / S68| ≤ (err : ℝ) / S68)
    (hchk1 : rem < S68 - (4096 + err)) (hchk2 : err < rem) : False := by
  have hS : (0 : ℝ) < S68 := S68_pos
  rw [abs_le] at hclose
  have hrem_hi_r : ((rem : ℕ) : ℝ) + (4096 : ℝ) + (err : ℝ) < S68 := by
    have : rem + 4096 + err < S68 := by omega
    exact_mod_cast this
  have hrem_lo_r : (err : ℝ) < rem := by exact_mod_cast hchk2
  by_cases hm : m ≤ 0
  · have hm_r : (m : ℝ) ≤ 0 := by exact_mod_cast hm
    have h1 : (rem : ℝ) / S68 < (err : ℝ) / S68 := by linarith
    have h2 : (rem : ℝ) < err := (div_lt_div_iff_of_pos_right hS).mp h1
    linarith
  · have hm1 : 1 ≤ m := by omega
    have hm1_r : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have h1 : 1 - (rem : ℝ) / S68 ≤ (4096 : ℝ) / S68 + (err : ℝ) / S68 := by linarith
    have h2 : (S68 : ℝ) ≤ (rem : ℝ) + 4096 + err := by
      have := mul_le_mul_of_nonneg_right h1 hS.le
      field_simp [ne_of_gt hS] at this
      linarith
    linarith

private lemma checkPointExact_sound {k r p : ℕ} (hbad : BadTriple k r p)
    (hchk : checkPointExact k = true) : False := by
  have hsq := badTriple_log_squeeze hbad
  have ⟨hk64, hk48, hp, _, _⟩ := hbad
  obtain ⟨qa, hqa_lo, hqa_hi⟩ := fracAlpha68_spec hk48
  have hN1 : 200 ≤ 3 * k + p := by rcases hp with rfl | rfl <;> omega
  have hN2 : 3 * k + p < 2 ^ 52 := by rcases hp with rfl | rfl <;> omega
  have hl3 := log3_68_spec hN1 hN2
  have hchk_p : let fa := fracAlpha68 k
      let l3 := log3_68 (3 * k + p) % S68
      let rem := if fa ≥ l3 then fa - l3 else fa + S68 - l3
      rem < S68 - MARGIN56 ∧ rem > 200 := by
    unfold checkPointExact at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hp with rfl | rfl
    · exact hchk.1
    · exact hchk.2
  let fa := fracAlpha68 k
  let ql := log3_68 (3 * k + p) / S68
  let l3 := log3_68 (3 * k + p) % S68
  let rem := if fa ≥ l3 then fa - l3 else fa + S68 - l3
  have hfa_lt : fa < S68 := fracAlpha68_lt k
  have hl3_lt : l3 < S68 := Nat.mod_lt _ (by decide : 0 < S68)
  have hrem_lt : rem < S68 := by dsimp only [rem]; split_ifs <;> omega
  have hS : (0 : ℝ) < S68 := S68_pos
  have hl3_split : (log3_68 (3 * k + p) : ℝ) / S68 = (ql : ℝ) + (l3 : ℝ) / S68 := by
    have hdm : log3_68 (3 * k + p) = ql * S68 + l3 := (Nat.div_add_mod' _ _).symm
    have hdm_r : (log3_68 (3 * k + p) : ℝ) = (ql : ℝ) * S68 + l3 := by exact_mod_cast hdm
    rw [hdm_r, add_div, mul_div_cancel_right₀ _ (ne_of_gt hS)]
  let m : ℤ := if fa ≥ l3 then (r : ℤ) - qa + ql else (r : ℤ) - qa + ql + 1
  have hdiff_rem : (fa : ℝ) / S68 - (l3 : ℝ) / S68 =
      if fa ≥ l3 then (rem : ℝ) / S68 else (rem : ℝ) / S68 - 1 := by
    dsimp only [rem]
    by_cases hge : fa ≥ l3
    · rw [if_pos hge, if_pos hge, Nat.cast_sub hge, sub_div]
    · rw [if_neg hge, if_neg hge, Nat.cast_sub (by omega : l3 ≤ fa + S68), Nat.cast_add]
      field_simp [ne_of_gt hS]; ring
  have hclose : |(r : ℝ) - (((k + 4 : ℕ) : ℝ) * α - Real.log ((3 * k + p : ℕ) : ℝ) / Real.log 3) -
      (m : ℝ) + (rem : ℝ) / S68| ≤ (138 : ℝ) / S68 := by
    rw [hl3_split] at hl3
    rw [abs_le] at hl3 ⊢
    have h138 : (120 : ℝ) / S68 + 18 / S68 = 138 / S68 := by ring
    change 0 ≤ ((k + 4 : ℕ) : ℝ) * α - (qa : ℝ) - (fa : ℝ) / S68 at hqa_lo
    change ((k + 4 : ℕ) : ℝ) * α - (qa : ℝ) - (fa : ℝ) / S68 ≤ 18 / S68 at hqa_hi
    dsimp only [m]
    by_cases hge : fa ≥ l3
    · rw [if_pos hge] at hdiff_rem ⊢
      rw [Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast]
      constructor <;> linarith
    · rw [if_neg hge] at hdiff_rem ⊢
      rw [Int.cast_add, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
        Int.cast_natCast, Int.cast_one]
      constructor <;> linarith
  have hchk1 : rem < S68 - (4096 + 138) := by
    have h1 : rem < S68 - MARGIN56 := hchk_p.1
    have h2 : 4096 + 138 ≤ MARGIN56 := by decide
    omega
  have hchk2 : 138 < rem := by
    have h2 : rem > 200 := hchk_p.2
    omega
  exact int_frac_contradiction hsq.1 hsq.2 hclose hchk1 hchk2

private lemma checkPointDelta_sound {M log3M errM k r p : ℕ}
    (hbad : BadTriple k r p)
    (hM_err : |Real.log ((3 * M + 10 : ℕ) : ℝ) / Real.log 3 - (log3M : ℝ) / S68| ≤ (errM : ℝ) / S68)
    (hchk : checkPointDelta M log3M errM k = true) : False := by
  dsimp only [checkPointDelta] at hchk
  let num1 := 3 * M + 10
  let numk := 3 * k + 10
  rcases hres : deltaLog3_68 num1 numk with ⟨neg, dlk, rem7⟩
  rw [hres] at hchk
  dsimp only at hchk
  let lk := (if neg then log3M - dlk else log3M + dlk) % S68
  let fa := fracAlpha68 k
  let rem := if fa ≥ lk then fa - lk else fa + S68 - lk
  let tol := (2 * S68) / numk + rem7 + errM + 60 + MARGIN56
  by_cases hfast : ((decide ((if numk < num1 then num1 - numk else numk - num1) * 16 ≤ num1 + numk) &&
      decide (rem < S68 - tol) && decide (rem > tol) && decide (dlk ≤ log3M)) = true)
  · -- Fast path succeeded! Derive contradiction directly from deltaLog3_68_spec
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfast
    obtain ⟨⟨⟨hsmall, hlt_hi⟩, hgt_lo⟩, hdlk_le⟩ := hfast
    have hsq := badTriple_log_squeeze hbad
    rcases hbad with ⟨hk64, hk48, hp, _, _⟩
    obtain ⟨qa, hqa_lo, hqa_hi⟩ := fracAlpha68_spec hk48
    have hdl := deltaLog3_68_spec (by omega : 0 < num1) (by omega : 0 < numk)
      (by rw [Nat.add_comm]; exact hsmall)
    rw [hres] at hdl
    dsimp only at hdl
    -- Bound |log(3k+p) - log(3k+10)| / log 3 <= 2 / numk
    have hp_diff : |Real.log ((3 * k + p : ℕ) : ℝ) / Real.log 3 -
        Real.log (numk : ℝ) / Real.log 3| ≤ 2 / (numk : ℝ) := by
      have hnumk_r : (200 : ℝ) ≤ numk := by
        have : 200 ≤ numk := by dsimp [numk]; omega
        exact_mod_cast this
      have hnumk_ne : (numk : ℝ) ≠ 0 := by linarith
      have h3kp_pos : (0 : ℝ) < ((3 * k + p : ℕ) : ℝ) := by
        have : 0 < 3 * k + p := by rcases hp with rfl | rfl <;> omega
        exact_mod_cast this
      have hdiv : Real.log ((3 * k + p : ℕ) : ℝ) - Real.log (numk : ℝ) =
          Real.log (((3 * k + p : ℕ) : ℝ) / numk) := by
        rw [Real.log_div (ne_of_gt h3kp_pos) hnumk_ne]
      rw [← sub_div, hdiv, abs_div, abs_of_pos ln3_pos]
      have hln1 : (1 : ℝ) ≤ Real.log 3 := by linarith [ln3_ge]
      have hnum_abs : |Real.log (((3 * k + p : ℕ) : ℝ) / numk)| ≤ 2 / (numk : ℝ) := by
        rw [abs_le]
        have hpos : 0 < ((3 * k + p : ℕ) : ℝ) / numk := div_pos h3kp_pos (by linarith)
        have h1 := Real.log_le_sub_one_of_pos hpos
        have h2 := Real.one_sub_inv_le_log_of_pos hpos
        rcases hp with rfl | rfl
        · have hnz10 : (3 * (k : ℝ) + 10) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
          have hnz9 : (3 * (k : ℝ) + 9) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
          have heq : ((3 * k + 9 : ℕ) : ℝ) / numk = 1 - 1 / (numk : ℝ) := by
            dsimp only [numk]; push_cast; field_simp [hnz10]; ring
          have hinv : 1 - (((3 * k + 9 : ℕ) : ℝ) / numk)⁻¹ = -(1 : ℝ) / (3 * k + 9 : ℕ) := by
            dsimp only [numk]; push_cast; field_simp [hnz9, hnz10]; ring
          rw [heq] at h1; rw [hinv] at h2
          have hge : -(2 : ℝ) / numk ≤ -(1 : ℝ) / (3 * k + 9 : ℕ) := by
            have h3k9p : (0 : ℝ) < ((3 * k + 9 : ℕ) : ℝ) := by
              push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
            have : (numk : ℝ) ≤ 2 * ((3 * k + 9 : ℕ) : ℝ) := by dsimp only [numk]; push_cast; linarith
            rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ h3k9p (by linarith)]
            linarith
          have h1' : Real.log (((3 * k + 9 : ℕ) : ℝ) / numk) ≤ -(1 / (numk : ℝ)) := by
            rw [heq]; linarith
          have hpos2 : -(1 / (numk : ℝ)) ≤ 2 / (numk : ℝ) := by
            have : (0 : ℝ) ≤ 1 / (numk : ℝ) := div_nonneg (by norm_num) (by linarith)
            have : (0 : ℝ) ≤ 2 / (numk : ℝ) := div_nonneg (by norm_num) (by linarith)
            linarith
          have hge' : -(2 / (numk : ℝ)) ≤ -(1 : ℝ) / (3 * k + 9 : ℕ) := by
            rwa [← neg_div]
          constructor <;> linarith
        · have hnz10 : (3 * (k : ℝ) + 10) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
          have heq : ((3 * k + 11 : ℕ) : ℝ) / numk = 1 + 1 / (numk : ℝ) := by
            dsimp only [numk]; push_cast; field_simp [hnz10]; ring
          have hge1 : (1 : ℝ) ≤ 1 + 1 / (numk : ℝ) := by
            have : (0 : ℝ) ≤ 1 / (numk : ℝ) := div_nonneg (by norm_num) (by linarith)
            linarith
          have h2' : 0 ≤ Real.log (((3 * k + 11 : ℕ) : ℝ) / numk) := by
            rw [heq]; exact Real.log_nonneg hge1
          have h1' : Real.log (((3 * k + 11 : ℕ) : ℝ) / numk) ≤ 1 / (numk : ℝ) := by
            rw [heq] at h1; rw [heq]; linarith
          have h12 : (1 : ℝ) / numk ≤ 2 / numk := div_le_div_of_nonneg_right (by norm_num) (by linarith)
          have hnn : (0 : ℝ) ≤ 2 / numk := div_nonneg (by norm_num) (by linarith)
          constructor <;> linarith
      exact le_trans (div_le_self (abs_nonneg _) hln1) hnum_abs
    -- Combine M error + delta error + p error
    let fullLog := if neg then log3M - dlk else log3M + dlk
    have hfull_r : (fullLog : ℝ) / S68 =
        (log3M : ℝ) / S68 + (if neg then -((dlk : ℝ) / S68) else (dlk : ℝ) / S68) := by
      dsimp only [fullLog]; by_cases hn : neg
      · rw [if_pos hn, if_pos hn, Nat.cast_sub hdlk_le, sub_div]; ring
      · rw [if_neg hn, if_neg hn, Nat.cast_add, add_div]
    have hlogk_split : Real.log (numk : ℝ) / Real.log 3 =
        Real.log (num1 : ℝ) / Real.log 3 + Real.log ((numk : ℝ) / num1) / Real.log 3 := by
      have hnum1_pos : (0 : ℝ) < num1 := by dsimp only [num1]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) M]
      have hnumk_pos : (0 : ℝ) < numk := by dsimp only [numk]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [Real.log_div (ne_of_gt hnumk_pos) (ne_of_gt hnum1_pos), sub_div]; ring
    have hS : (0 : ℝ) < S68 := S68_pos
    have hp_nat : 2 / (numk : ℝ) ≤ (((2 * S68) / numk + 1 : ℕ) : ℝ) / S68 := by
      have hd := nat_div_bounds (a := 2 * S68) (b := numk) (by dsimp [numk]; omega)
      have := div_le_div_of_nonneg_right hd.2 hS.le
      have heq : ((2 * S68 : ℕ) : ℝ) / numk / S68 = 2 / (numk : ℝ) := by push_cast; field_simp [ne_of_gt hS]
      push_cast; rw [← heq] at *; linarith
    let errTot : ℕ := (2 * S68) / numk + rem7 + errM + 35
    have hlogp_err : |Real.log ((3 * k + p : ℕ) : ℝ) / Real.log 3 - (fullLog : ℝ) / S68| ≤
        (errTot : ℝ) / S68 := by
      rw [abs_le] at hM_err hdl hp_diff ⊢
      rw [hfull_r]
      have hsum : ((2 * S68 / numk : ℕ) : ℝ) / S68 + 1 / S68 +
          ((rem7 : ℝ) + 30) / S68 + (errM : ℝ) / S68 ≤ (errTot : ℝ) / S68 := by
        dsimp only [errTot]; push_cast
        rw [← add_div, ← add_div, ← add_div]
        exact div_le_div_of_nonneg_right (by linarith) hS.le
      rw [Nat.cast_add] at hdl
      rw [Nat.cast_add (2 * S68 / numk) 1, Nat.cast_one, add_div] at hp_nat
      change -(errM / (S68 : ℝ)) ≤ Real.log (num1 : ℝ) / Real.log 3 - (log3M : ℝ) / S68 ∧
        Real.log (num1 : ℝ) / Real.log 3 - (log3M : ℝ) / S68 ≤ errM / (S68 : ℝ) at hM_err
      constructor <;> linarith
    -- Same integer squeeze as checkPointExact_sound
    let ql := fullLog / S68
    have hfa_lt : fa < S68 := fracAlpha68_lt k
    have hlk_lt : lk < S68 := Nat.mod_lt _ (by decide : 0 < S68)
    have hrem_lt : rem < S68 := by dsimp only [rem]; split_ifs <;> omega
    have hfl_split : (fullLog : ℝ) / S68 = (ql : ℝ) + (lk : ℝ) / S68 := by
      have hdm : fullLog = ql * S68 + lk := (Nat.div_add_mod' _ _).symm
      have hdm_r : (fullLog : ℝ) = (ql : ℝ) * S68 + lk := by exact_mod_cast hdm
      rw [hdm_r, add_div, mul_div_cancel_right₀ _ (ne_of_gt hS)]
    let m : ℤ := if fa ≥ lk then (r : ℤ) - qa + ql else (r : ℤ) - qa + ql + 1
    have hdiff_rem : (fa : ℝ) / S68 - (lk : ℝ) / S68 =
        if fa ≥ lk then (rem : ℝ) / S68 else (rem : ℝ) / S68 - 1 := by
      dsimp only [rem]
      by_cases hge : fa ≥ lk
      · rw [if_pos hge, if_pos hge, Nat.cast_sub hge, sub_div]
      · rw [if_neg hge, if_neg hge, Nat.cast_sub (by omega : lk ≤ fa + S68), Nat.cast_add]
        field_simp [ne_of_gt hS]; ring
    have hclose : |(r : ℝ) - (((k + 4 : ℕ) : ℝ) * α - Real.log ((3 * k + p : ℕ) : ℝ) / Real.log 3) -
        (m : ℝ) + (rem : ℝ) / S68| ≤ ((errTot + 18 : ℕ) : ℝ) / S68 := by
      rw [hfl_split] at hlogp_err
      rw [abs_le] at hlogp_err ⊢
      rw [Nat.cast_add, add_div]
      change 0 ≤ ((k + 4 : ℕ) : ℝ) * α - (qa : ℝ) - (fa : ℝ) / S68 at hqa_lo
      change ((k + 4 : ℕ) : ℝ) * α - (qa : ℝ) - (fa : ℝ) / S68 ≤ 18 / S68 at hqa_hi
      dsimp only [m]
      by_cases hge : fa ≥ lk
      · rw [if_pos hge] at hdiff_rem ⊢
        rw [Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast]
        constructor <;> linarith
      · rw [if_neg hge] at hdiff_rem ⊢
        rw [Int.cast_add, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
          Int.cast_natCast, Int.cast_one]
        constructor <;> linarith
    have hchk1 : rem < S68 - (4096 + (errTot + 18)) := by
      have hm : 4096 + 18 ≤ MARGIN56 := by decide
      dsimp only [errTot, tol] at hlt_hi ⊢; omega
    have hchk2 : errTot + 18 < rem := by
      dsimp only [errTot, tol] at hgt_lo ⊢; omega
    exact int_frac_contradiction hsq.1 hsq.2 hclose hchk1 hchk2
  · rw [if_neg hfast] at hchk
    exact checkPointExact_sound hbad hchk

private lemma checkMultiples_sound :
    ∀ (fuel M log3M errM K L Q uStart t : ℕ),
      checkMultiples fuel M log3M errM K L Q uStart = true →
      t < fuel → uStart + t * Q < L →
      checkPointDelta M log3M errM (K + (uStart + t * Q)) = true
  | 0, _, _, _, _, _, _, _, _, _, ht, _ => by omega
  | fuel + 1, M, log3M, errM, K, L, Q, uStart, 0, hchk, _, hlt => by
    unfold checkMultiples at hchk
    have hng : ¬ (uStart ≥ L) := by omega
    rw [if_neg hng, Bool.and_eq_true] at hchk
    simpa using hchk.1
  | fuel + 1, M, log3M, errM, K, L, Q, uStart, t + 1, hchk, ht, hlt => by
    unfold checkMultiples at hchk
    have hng : ¬ (uStart ≥ L) := by omega
    rw [if_neg hng, Bool.and_eq_true] at hchk
    have ih := checkMultiples_sound fuel M log3M errM K L Q (uStart + Q) t hchk.2 (by omega)
      (by linarith)
    convert ih using 2; ring

private lemma uNext_step {Q invP uCur : ℕ} (hinv : invP < Q) (hu : uCur < Q) :
    (if uCur ≥ invP then uCur - invP else uCur + Q - invP) < Q ∧
    ((if uCur ≥ invP then uCur - invP else uCur + Q - invP : ℕ) : ℤ) ≡ (uCur : ℤ) - (invP : ℤ) [ZMOD (Q : ℤ)] := by
  by_cases hge : uCur ≥ invP
  · rw [if_pos hge]
    refine ⟨by omega, ?_⟩
    rw [Nat.cast_sub hge]
  · rw [if_neg hge]
    refine ⟨by omega, ?_⟩
    rw [Nat.cast_sub (by omega), Nat.cast_add]
    rw [Int.modEq_iff_dvd]
    exact ⟨-1, by ring⟩

private lemma checkYs_sound :
    ∀ (w M log3M errM K L Q invP uStart multFuel j : ℕ),
      0 < Q → invP < Q → uStart < Q →
      checkYs w M log3M errM K L Q invP uStart multFuel = true →
      j < w →
      ∀ u : ℕ, u < L → u / Q < multFuel →
        (u : ℤ) ≡ (uStart : ℤ) - (j : ℤ) * (invP : ℤ) [ZMOD (Q : ℤ)] →
        checkPointDelta M log3M errM (K + u) = true
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hj, _, _, _, _ => by omega
  | w + 1, M, log3M, errM, K, L, Q, invP, uStart, multFuel, 0, hQ, hinv, huS, hchk, _, u, huL, hdiv, hmod => by
    unfold checkYs at hchk
    rw [Bool.and_eq_true] at hchk
    have hmod' : u % Q = uStart := by
      simp only [Nat.cast_zero, zero_mul, sub_zero] at hmod
      have h1 : (u : ℤ) % (Q : ℤ) = (uStart : ℤ) % (Q : ℤ) := hmod
      rw [Int.emod_eq_of_lt (Nat.cast_nonneg uStart) (by exact_mod_cast huS)] at h1
      have h2 : ((u % Q : ℕ) : ℤ) = (uStart : ℤ) := by
        rw [Int.natCast_emod]; exact h1
      exact_mod_cast h2
    have hu_eq : u = uStart + (u / Q) * Q := by
      have := Nat.div_add_mod' u Q; omega
    have huS_lt : uStart < L := by omega
    rw [if_pos huS_lt] at hchk
    rw [hu_eq]
    exact checkMultiples_sound multFuel M log3M errM K L Q uStart (u / Q) hchk.1 hdiv (by omega)
  | w + 1, M, log3M, errM, K, L, Q, invP, uStart, multFuel, j + 1, hQ, hinv, huS, hchk, hj, u, huL, hdiv, hmod => by
    unfold checkYs at hchk
    rw [Bool.and_eq_true] at hchk
    set uNext := if uStart ≥ invP then uStart - invP else uStart + Q - invP
    have hstep := uNext_step hinv huS
    apply checkYs_sound w M log3M errM K L Q invP uNext multFuel j hQ hinv hstep.1 hchk.2 (by omega) u huL hdiv
    have hstep2 : (uNext : ℤ) - (j : ℤ) * (invP : ℤ) ≡
        ((uStart : ℤ) - (invP : ℤ)) - (j : ℤ) * (invP : ℤ) [ZMOD (Q : ℤ)] :=
      hstep.2.sub_right _
    have heq : ((uStart : ℤ) - (invP : ℤ)) - (j : ℤ) * (invP : ℤ) =
        (uStart : ℤ) - ((j + 1 : ℕ) : ℤ) * (invP : ℤ) := by push_cast; ring
    rw [heq] at hstep2
    exact hmod.trans hstep2.symm

private lemma b72_err_bound {num1 : ℕ} (hnum : 3000 ≤ num1) :
    let b : ℝ := α - 3 / ((num1 : ℝ) * Real.log 3)
    let b72 : ℕ := ALPHA72 - (3 * INV3_72) / num1
    |b - (b72 : ℝ) / S72| ≤ 2 / S72 := by
  intro b b72
  have hS72 : (0 : ℝ) < S72 := S72_pos
  have hnum1_r : (0 : ℝ) < num1 := by positivity
  have ha72 := alpha72_bounds
  have hi72 := inv3_72_bounds
  have hdiv := nat_div_bounds (a := 3 * INV3_72) (b := num1) (by omega)
  have hsub_le : (3 * INV3_72) / num1 ≤ ALPHA72 := by
    have h1 : 3 * INV3_72 / num1 ≤ 3 * INV3_72 / 3000 :=
      Nat.div_le_div_left hnum (by decide)
    have h2 : 3 * INV3_72 / 3000 ≤ ALPHA72 := by decide
    omega
  have hb_cast : (b72 : ℝ) / S72 = (ALPHA72 : ℝ) / S72 - (((3 * INV3_72 / num1 : ℕ) : ℝ) / S72) := by
    dsimp [b72]; rw [Nat.cast_sub hsub_le, sub_div]
  have hterm_cast : ((3 * INV3_72 : ℕ) : ℝ) / num1 / S72 = (3 / (num1 : ℝ)) * ((INV3_72 : ℝ) / S72) := by
    push_cast; ring
  have hterm_lo : ((3 * INV3_72 / num1 : ℕ) : ℝ) / S72 ≤ 3 / ((num1 : ℝ) * Real.log 3) := by
    have h1 : ((3 * INV3_72 / num1 : ℕ) : ℝ) / S72 ≤ ((3 * INV3_72 : ℕ) : ℝ) / num1 / S72 :=
      div_le_div_of_nonneg_right hdiv.1 hS72.le
    have h3 : (3 / (num1 : ℝ)) * ((INV3_72 : ℝ) / S72) ≤ (3 / (num1 : ℝ)) * (1 / Real.log 3) :=
      mul_le_mul_of_nonneg_left hi72.1 (by positivity)
    have h4 : (3 / (num1 : ℝ)) * (1 / Real.log 3) = 3 / ((num1 : ℝ) * Real.log 3) := by ring
    linarith
  have hterm_hi : 3 / ((num1 : ℝ) * Real.log 3) - ((3 * INV3_72 / num1 : ℕ) : ℝ) / S72 ≤ 2 / S72 := by
    have h1 : ((3 * INV3_72 : ℕ) : ℝ) / num1 / S72 ≤ ((3 * INV3_72 / num1 : ℕ) : ℝ) / S72 + 1 / S72 := by
      have := div_le_div_of_nonneg_right hdiv.2 hS72.le; rw [add_div] at this; exact this
    have h2 : 3 / ((num1 : ℝ) * Real.log 3) - ((3 * INV3_72 : ℕ) : ℝ) / num1 / S72 =
        (3 / (num1 : ℝ)) * (1 / Real.log 3 - (INV3_72 : ℝ) / S72) := by
      rw [hterm_cast]; ring
    have hi_err : 1 / Real.log 3 - (INV3_72 : ℝ) / S72 ≤ 1 / S72 := by
      have := hi72.2; push_cast at this; rw [add_div] at this; linarith
    have h3n : (3 : ℝ) / num1 ≤ 1 := by
      rw [div_le_one hnum1_r]; exact_mod_cast (by omega : 3 ≤ num1)
    have h3 : (3 / (num1 : ℝ)) * (1 / Real.log 3 - (INV3_72 : ℝ) / S72) ≤ 1 * (1 / S72) :=
      mul_le_mul h3n hi_err (by linarith [hi72.1]) (by norm_num)
    have h4 : 1 * (1 / (S72 : ℝ)) + 1 / S72 = 2 / S72 := by ring
    linarith
  have ha_err : α - (ALPHA72 : ℝ) / S72 ≤ 1 / S72 := by
    have := ha72.2; push_cast at this; rw [add_div] at this; linarith
  have h12 : (1 : ℝ) / S72 ≤ 2 / S72 := div_le_div_of_nonneg_right (by norm_num) hS72.le
  rw [hb_cast, abs_le]; dsimp [b]
  constructor <;> linarith [ha72.1]

private lemma interval_u_mod {P Q invP dM u yLoMod shift j : ℕ} {y m0 r v : ℤ}
    (hQ_pos : 0 < Q) (hPinv : (P * invP) % Q = 1)
    (hy_def : y = (Q : ℤ) * (r - m0) - (P : ℤ) * v)
    (hv_u : v = (u : ℤ) - (dM : ℤ))
    (hy_j_eq : y = (yLoMod : ℤ) + (j : ℤ) - (shift : ℤ)) :
    let yLoQ := (yLoMod + Q - shift % Q) % Q
    let prod := (yLoQ * invP) % Q
    let uStart := (dM % Q + Q - prod) % Q
    (u : ℤ) ≡ (uStart : ℤ) - (j : ℤ) * (invP : ℤ) [ZMOD (Q : ℤ)] := by
  intro yLoQ prod uStart
  have hQ1 : 1 < Q := by
    by_contra h; have : Q = 1 := by omega
    subst this; rw [Nat.mod_one] at hPinv; omega
  have hPinvZ : (P : ℤ) * (invP : ℤ) ≡ 1 [ZMOD (Q : ℤ)] := by
    rw [Int.ModEq, ← Int.natCast_mul, ← Int.natCast_emod, hPinv]
    exact (Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast hQ1)).symm
  have hy_mod : y ≡ (P : ℤ) * ((dM : ℤ) - (u : ℤ)) [ZMOD (Q : ℤ)] := by
    rw [hy_def, hv_u, Int.modEq_iff_dvd]
    exact ⟨m0 - r, by ring⟩
  have h1 : y * (invP : ℤ) ≡ (dM : ℤ) - (u : ℤ) [ZMOD (Q : ℤ)] := by
    have hmul := hy_mod.mul_right (invP : ℤ)
    have hrearr : (P : ℤ) * ((dM : ℤ) - (u : ℤ)) * (invP : ℤ) =
        ((P : ℤ) * (invP : ℤ)) * ((dM : ℤ) - (u : ℤ)) := by ring
    rw [hrearr] at hmul
    have h2 := hPinvZ.mul_right ((dM : ℤ) - (u : ℤ))
    rw [one_mul] at h2
    exact hmul.trans h2
  have hyLoQ_mod : (yLoQ : ℤ) ≡ (yLoMod : ℤ) - (shift : ℤ) [ZMOD (Q : ℤ)] := by
    dsimp [yLoQ]
    have hsm : shift % Q < Q := Nat.mod_lt _ hQ_pos
    have h1' : (((yLoMod + Q - shift % Q) % Q : ℕ) : ℤ) ≡ ((yLoMod + Q - shift % Q : ℕ) : ℤ) [ZMOD (Q : ℤ)] := by
      rw [Int.ModEq, Int.natCast_emod, Int.emod_emod]
    have h2' : ((yLoMod + Q - shift % Q : ℕ) : ℤ) = (yLoMod : ℤ) + (Q : ℤ) - ((shift % Q : ℕ) : ℤ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add]
    have h3' : ((shift % Q : ℕ) : ℤ) ≡ (shift : ℤ) [ZMOD (Q : ℤ)] := by
      rw [Int.ModEq, Int.natCast_emod, Int.emod_emod]
    have h4' : (yLoMod : ℤ) + (Q : ℤ) - ((shift % Q : ℕ) : ℤ) ≡ (yLoMod : ℤ) - (shift : ℤ) [ZMOD (Q : ℤ)] := by
      have ha : (yLoMod : ℤ) + (Q : ℤ) ≡ (yLoMod : ℤ) [ZMOD (Q : ℤ)] := by
        rw [Int.modEq_iff_dvd]; exact ⟨-1, by ring⟩
      exact ha.sub h3'
    rw [h2'] at h1'
    exact h1'.trans h4'
  have hy_j : y ≡ (yLoQ : ℤ) + (j : ℤ) [ZMOD (Q : ℤ)] := by
    rw [hy_j_eq]
    have h5 := hyLoQ_mod.symm.add_right (j : ℤ)
    convert h5 using 1; ring
  have huStart_mod : (uStart : ℤ) ≡ (dM : ℤ) - (yLoQ : ℤ) * (invP : ℤ) [ZMOD (Q : ℤ)] := by
    dsimp [uStart, prod]
    have hdmQ : ((dM % Q : ℕ) : ℤ) ≡ (dM : ℤ) [ZMOD (Q : ℤ)] := by
      rw [Int.ModEq, Int.natCast_emod, Int.emod_emod]
    have hprQ : (((yLoQ * invP) % Q : ℕ) : ℤ) ≡ (yLoQ : ℤ) * (invP : ℤ) [ZMOD (Q : ℤ)] := by
      rw [Int.ModEq, Int.natCast_emod, Int.emod_emod, Int.natCast_mul]
    have hpr_lt : (yLoQ * invP) % Q < Q := Nat.mod_lt _ hQ_pos
    have h1' : (((dM % Q + Q - (yLoQ * invP) % Q) % Q : ℕ) : ℤ) ≡
        ((dM % Q + Q - (yLoQ * invP) % Q : ℕ) : ℤ) [ZMOD (Q : ℤ)] := by
      rw [Int.ModEq, Int.natCast_emod, Int.emod_emod]
    have h2' : ((dM % Q + Q - (yLoQ * invP) % Q : ℕ) : ℤ) =
        ((dM % Q : ℕ) : ℤ) + (Q : ℤ) - (((yLoQ * invP) % Q : ℕ) : ℤ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add]
    rw [h2'] at h1'
    have ha : ((dM % Q : ℕ) : ℤ) + (Q : ℤ) ≡ (dM : ℤ) [ZMOD (Q : ℤ)] := by
      have hq : ((dM % Q : ℕ) : ℤ) + (Q : ℤ) ≡ ((dM % Q : ℕ) : ℤ) [ZMOD (Q : ℤ)] := by
        rw [Int.modEq_iff_dvd]; exact ⟨-1, by ring⟩
      exact hq.trans hdmQ
    exact h1'.trans (ha.sub hprQ)
  have hfin1 : (u : ℤ) ≡ (dM : ℤ) - y * (invP : ℤ) [ZMOD (Q : ℤ)] := by
    have := (Int.ModEq.refl (dM : ℤ)).sub h1
    convert this.symm using 1; ring
  have hfin2 : (dM : ℤ) - y * (invP : ℤ) ≡ (dM : ℤ) - ((yLoQ : ℤ) + (j : ℤ)) * (invP : ℤ) [ZMOD (Q : ℤ)] :=
    (Int.ModEq.refl (dM : ℤ)).sub (hy_j.mul_right (invP : ℤ))
  have hfin3 : (dM : ℤ) - ((yLoQ : ℤ) + (j : ℤ)) * (invP : ℤ) ≡
      (uStart : ℤ) - (j : ℤ) * (invP : ℤ) [ZMOD (Q : ℤ)] := by
    have := huStart_mod.symm.sub_right ((j : ℤ) * (invP : ℤ))
    convert this using 1; ring
  exact (hfin1.trans hfin2).trans hfin3

private lemma y_shift_bounds {base eNegQS ePosQS : ℕ} {y : ℤ}
    (hy_lo : (base : ℝ) - (eNegQS : ℝ) < (y : ℝ) * S72)
    (hy_hi : (y : ℝ) * S72 ≤ (base : ℝ) + (ePosQS : ℝ)) :
    let shift := eNegQS / S72 + 1
    let yLoMod := (base + shift * S72 - eNegQS) / S72
    let yHiMod := (base + shift * S72 + ePosQS) / S72 + 1
    ∃ j : ℕ, j < yHiMod - yLoMod + 1 ∧ y = (yLoMod : ℤ) + (j : ℤ) - (shift : ℤ) := by
  intro shift yLoMod yHiMod
  have hS72 : (0 : ℝ) < S72 := S72_pos
  have hshift_ge : eNegQS ≤ shift * S72 := by
    dsimp [shift]
    have := Nat.lt_div_mul_add (by decide : 0 < S72) (a := eNegQS)
    linarith
  have hy_nn : 0 ≤ y + (shift : ℤ) := by
    have hpos : (0 : ℝ) < ((y + (shift : ℤ) : ℤ) : ℝ) * S72 := by
      push_cast
      have hsh_r : (eNegQS : ℝ) ≤ (shift : ℝ) * S72 := by exact_mod_cast hshift_ge
      linarith [show (0 : ℝ) ≤ (base : ℝ) by positivity]
    have hpos2 : (0 : ℝ) < ((y + (shift : ℤ) : ℤ) : ℝ) := by nlinarith
    have hpos3 : (0 : ℤ) < y + (shift : ℤ) := by exact_mod_cast hpos2
    omega
  lift (y + (shift : ℤ)) to ℕ using hy_nn with yNat hyNat_eq
  have hyNat_lo : yLoMod ≤ yNat := by
    have h1 : ((base + shift * S72 - eNegQS : ℕ) : ℝ) < (yNat : ℝ) * S72 := by
      rw [Nat.cast_sub (by omega : eNegQS ≤ base + shift * S72), Nat.cast_add, Nat.cast_mul]
      have hyN_r : (yNat : ℝ) = (y : ℝ) + (shift : ℝ) := by exact_mod_cast hyNat_eq
      rw [hyN_r]; linarith
    have h2 : base + shift * S72 - eNegQS < yNat * S72 := by exact_mod_cast h1
    dsimp [yLoMod]
    have hdm := Nat.div_mul_le_self (base + shift * S72 - eNegQS) S72
    by_contra hlt; push Not at hlt
    have hmul : yNat * S72 ≤ ((base + shift * S72 - eNegQS) / S72) * S72 :=
      Nat.mul_le_mul_right S72 hlt.le
    omega
  have hyNat_hi : yNat ≤ yHiMod := by
    have h1 : (yNat : ℝ) * S72 ≤ ((base + shift * S72 + ePosQS : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul]
      have hyN_r : (yNat : ℝ) = (y : ℝ) + (shift : ℝ) := by exact_mod_cast hyNat_eq
      rw [hyN_r]; linarith
    have h2 : yNat * S72 ≤ base + shift * S72 + ePosQS := by exact_mod_cast h1
    dsimp [yHiMod]
    have h3 : yNat ≤ (base + shift * S72 + ePosQS) / S72 :=
      (Nat.le_div_iff_mul_le (by decide : 0 < S72)).mpr h2
    omega
  refine ⟨yNat - yLoMod, by omega, ?_⟩
  have heq : yNat = yLoMod + (yNat - yLoMod) := by omega
  have heqZ : (yNat : ℤ) = (yLoMod : ℤ) + ((yNat - yLoMod : ℕ) : ℤ) := by exact_mod_cast heq
  linarith

private lemma tangent_y_bounds {M dM P Q errM hMrem k r p : ℕ} {m0 : ℤ}
    (hM_lo : 1024 ≤ M) (hM_t : 10 * (3 * dM + 4) ≤ 3 * M + 10)
    (hQ_pos : 0 < Q) (hp : p = 9 ∨ p = 11)
    (hv_lo : -((dM + 1 : ℕ) : ℤ) ≤ (k : ℤ) - (M : ℤ))
    (hv_hi : (k : ℤ) - (M : ℤ) ≤ ((dM + 1 : ℕ) : ℤ))
    (hsq_lo : 0 < (r : ℝ) - (((k + 4 : ℕ) : ℝ) * α - Real.log ((3 * k + p : ℕ) : ℝ) / Real.log 3))
    (hsq_hi : (r : ℝ) - (((k + 4 : ℕ) : ℝ) * α - Real.log ((3 * k + p : ℕ) : ℝ) / Real.log 3) ≤ (4096 : ℝ) / S68)
    (hhM_err : |(((M + 4 : ℕ) : ℝ) * α - Real.log ((3 * M + 10 : ℕ) : ℝ) / Real.log 3) -
        (m0 : ℝ) - (hMrem : ℝ) / S68| ≤ ((errM + 18 : ℕ) : ℝ) / S68) :
    let num1 := 3 * M + 10
    let b72 := ALPHA72 - (3 * INV3_72) / num1
    let lhs := b72 * Q
    let rhs := P * S72
    let diffB := if lhs < rhs then rhs - lhs else lhs - rhs
    let linErrQS := (diffB + 2 * Q) * (dM + 1)
    let pErrQS := (Q * S72) / num1 + Q
    let tNum := 3 * dM + 4
    let quadErrQS := (Q * (51 * tNum * tNum) * (S72 / num1 + 1)) / (100 * num1) + 1
    let eps0QS := 16 * (errM + 18) * Q
    let eNegQS := linErrQS + pErrQS + eps0QS
    let ePosQS := linErrQS + pErrQS + quadErrQS + eps0QS + Q * MARGIN55_72
    let base := (hMrem * 16) * Q
    let y : ℤ := (Q : ℤ) * ((r : ℤ) - m0) - (P : ℤ) * ((k : ℤ) - (M : ℤ))
    (base : ℝ) - (eNegQS : ℝ) < (y : ℝ) * S72 ∧ (y : ℝ) * S72 ≤ (base : ℝ) + (ePosQS : ℝ) := by
  intro num1 b72 lhs rhs diffB linErrQS pErrQS tNum quadErrQS eps0QS eNegQS ePosQS base y
  have hS68 : (0 : ℝ) < S68 := S68_pos
  have hS72 : (0 : ℝ) < S72 := S72_pos
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ_pos
  have hnum1_r : (0 : ℝ) < num1 := by dsimp only [num1]; positivity
  let hM : ℝ := ((M + 4 : ℕ) : ℝ) * α - Real.log (num1 : ℝ) / Real.log 3
  let v : ℤ := (k : ℤ) - (M : ℤ)
  have hv_abs : |((v : ℤ) : ℝ)| ≤ ((dM + 1 : ℕ) : ℝ) := by
    dsimp only [v]
    exact abs_le.mpr ⟨by exact_mod_cast hv_lo, by exact_mod_cast hv_hi⟩
  let b : ℝ := α - 3 / ((num1 : ℝ) * Real.log 3)
  let t : ℝ := (3 * (v : ℝ) + ((p : ℝ) - 10)) / num1
  have ht_abs : |t| ≤ (tNum : ℝ) / num1 := by
    dsimp [t]
    rw [abs_div, abs_of_pos hnum1_r]
    apply div_le_div_of_nonneg_right _ hnum1_r.le
    have hp1 : |(p : ℝ) - 10| = 1 := by rcases hp with rfl | rfl <;> norm_num
    have htr := abs_add_le (3 * (v : ℝ)) ((p : ℝ) - 10)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), hp1] at htr
    have htN : (tNum : ℝ) = 3 * (dM : ℝ) + 4 := by dsimp [tNum]; push_cast; ring
    have hv_abs' : |(v : ℝ)| ≤ (dM : ℝ) + 1 := by push_cast at hv_abs; exact hv_abs
    linarith
  have ht_ge : -(1 / 10 : ℝ) ≤ t := by
    have htN10 : (tNum : ℝ) / num1 ≤ 1 / 10 := by
      rw [div_le_div_iff₀ hnum1_r (by norm_num), one_mul]
      have : tNum * 10 ≤ num1 := by dsimp [tNum, num1]; omega
      exact_mod_cast this
    have := (abs_le.mp ht_abs).1
    linarith
  have h1pt : 1 + t = ((3 * k + p : ℕ) : ℝ) / num1 := by
    dsimp [t, v, num1]; push_cast; field_simp [ne_of_gt hnum1_r]; ring
  have hh_decomp : (((k + 4 : ℕ) : ℝ) * α - Real.log ((3 * k + p : ℕ) : ℝ) / Real.log 3) -
      (hM + b * (v : ℝ)) =
      (t - Real.log (1 + t)) / Real.log 3 - ((p : ℝ) - 10) / ((num1 : ℝ) * Real.log 3) := by
    have hlog_eq : Real.log ((3 * k + p : ℕ) : ℝ) - Real.log (num1 : ℝ) = Real.log (1 + t) := by
      have h3kp : (0 : ℝ) < ((3 * k + p : ℕ) : ℝ) := by
        have : 0 < 3 * k + p := by rcases hp with rfl | rfl <;> omega
        exact_mod_cast this
      rw [h1pt, Real.log_div (ne_of_gt h3kp) (ne_of_gt hnum1_r)]
    have hv_eq : ((k + 4 : ℕ) : ℝ) - ((M + 4 : ℕ) : ℝ) = (v : ℝ) := by
      dsimp [v]; push_cast; ring
    have hln3 : Real.log 3 ≠ 0 := ne_of_gt ln3_pos
    have hnum1_ne : (num1 : ℝ) ≠ 0 := ne_of_gt hnum1_r
    have hsub : Real.log ((3 * k + p : ℕ) : ℝ) = Real.log (num1 : ℝ) + Real.log (1 + t) := by linarith
    rw [hsub]
    have ht_mul : t * (num1 : ℝ) = 3 * (v : ℝ) + ((p : ℝ) - 10) := by
      dsimp [t]; exact div_mul_cancel₀ _ hnum1_ne
    dsimp only [hM, b]
    field_simp [hln3, hnum1_ne]
    linear_combination α * (num1 : ℝ) * Real.log 3 * hv_eq - ht_mul
  have htan := log_one_add_tangent ht_ge
  have hdquad_lo : 0 ≤ (t - Real.log (1 + t)) / Real.log 3 :=
    div_nonneg (by linarith [htan.2]) ln3_pos.le
  have hdquad_hi : (t - Real.log (1 + t)) / Real.log 3 ≤ (51 / 100 : ℝ) * ((tNum : ℝ) / num1) ^ 2 := by
    have h1 : t - Real.log (1 + t) ≤ (56 / 100 : ℝ) * t ^ 2 := by linarith [htan.1]
    have h2 : t ^ 2 ≤ ((tNum : ℝ) / num1) ^ 2 := by
      rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg _) ht_abs 2
    have h3 : (56 / 100 : ℝ) / Real.log 3 ≤ 51 / 100 := by
      rw [div_le_iff₀ ln3_pos]; linarith [ln3_ge]
    have h4 : (t - Real.log (1 + t)) / Real.log 3 ≤ ((56 / 100 : ℝ) / Real.log 3) * t ^ 2 := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right h1 ln3_pos.le
    have h5 : ((56 / 100 : ℝ) / Real.log 3) * t ^ 2 ≤ (51 / 100 : ℝ) * ((tNum : ℝ) / num1) ^ 2 :=
      mul_le_mul h3 h2 (sq_nonneg _) (by norm_num)
    linarith
  have hdp_abs : |((p : ℝ) - 10) / ((num1 : ℝ) * Real.log 3)| ≤ 1 / (num1 : ℝ) := by
    have hp1 : |(p : ℝ) - 10| = 1 := by rcases hp with rfl | rfl <;> norm_num
    rw [abs_div, hp1, abs_of_pos (mul_pos hnum1_r ln3_pos)]
    have hln1 : (1 : ℝ) ≤ Real.log 3 := by linarith [ln3_ge]
    exact div_le_div_of_nonneg_left (by norm_num) hnum1_r (le_mul_of_one_le_right hnum1_r.le hln1)
  have hb72_err : |b - (b72 : ℝ) / S72| ≤ 2 / S72 :=
    b72_err_bound (by dsimp [num1]; omega)
  have hlin_bound : |(Q : ℝ) * S72 * (b - (P : ℝ) / Q) * (v : ℝ)| ≤ (linErrQS : ℝ) := by
    have hdiffB : |(b72 : ℝ) * Q - (P : ℝ) * S72| = (diffB : ℝ) := by
      dsimp [diffB, lhs, rhs]
      by_cases hlt : b72 * Q < P * S72
      · rw [if_pos hlt, Nat.cast_sub hlt.le, abs_of_neg (by
          have : ((b72 * Q : ℕ) : ℝ) < ((P * S72 : ℕ) : ℝ) := by exact_mod_cast hlt
          push_cast at this; linarith)]
        push_cast; ring
      · have hle : P * S72 ≤ b72 * Q := Nat.le_of_not_lt hlt
        rw [if_neg hlt, Nat.cast_sub hle, abs_of_nonneg (by
          have : ((P * S72 : ℕ) : ℝ) ≤ ((b72 * Q : ℕ) : ℝ) := by exact_mod_cast hle
          push_cast at this; linarith)]
        push_cast; ring
    have hQb : |(Q : ℝ) * S72 * (b - (P : ℝ) / Q)| ≤ (diffB : ℝ) + 2 * Q := by
      have heq : (Q : ℝ) * S72 * (b - (P : ℝ) / Q) =
          (Q : ℝ) * S72 * (b - (b72 : ℝ) / S72) + ((b72 : ℝ) * Q - (P : ℝ) * S72) := by
        field_simp [ne_of_gt hQr, ne_of_gt hS72]; ring
      rw [heq]
      have htr := abs_add_le ((Q : ℝ) * S72 * (b - (b72 : ℝ) / S72)) ((b72 : ℝ) * Q - (P : ℝ) * S72)
      rw [abs_mul, abs_of_pos (mul_pos hQr hS72), hdiffB] at htr
      have h1 : (Q : ℝ) * S72 * |b - (b72 : ℝ) / S72| ≤ (Q : ℝ) * S72 * (2 / S72) :=
        mul_le_mul_of_nonneg_left hb72_err (by positivity)
      have h2 : (Q : ℝ) * S72 * (2 / S72) = 2 * Q := by field_simp [ne_of_gt hS72]
      linarith
    rw [abs_mul]
    have hmul := mul_le_mul hQb hv_abs (abs_nonneg _) (by positivity)
    dsimp only [linErrQS]; push_cast at hmul ⊢; linarith
  have hp_QS : (Q : ℝ) * S72 * (1 / (num1 : ℝ)) ≤ (pErrQS : ℝ) := by
    have hd := nat_div_bounds (a := Q * S72) (b := num1) (by omega)
    have h1 : (Q : ℝ) * S72 * (1 / (num1 : ℝ)) = ((Q * S72 : ℕ) : ℝ) / num1 := by push_cast; ring
    have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ_pos
    dsimp only [pErrQS]; push_cast; linarith [hd.2]
  have hquad_QS : (Q : ℝ) * S72 * ((51 / 100 : ℝ) * ((tNum : ℝ) / num1) ^ 2) ≤ (quadErrQS : ℝ) := by
    have hd1 := nat_div_bounds (a := S72) (b := num1) (by omega)
    have hS72_le : (S72 : ℝ) ≤ ((S72 / num1 + 1 : ℕ) : ℝ) * num1 := by
      have := mul_le_mul_of_nonneg_right hd1.2 hnum1_r.le
      rw [div_mul_cancel₀ _ (ne_of_gt hnum1_r)] at this
      push_cast; linarith
    have h1 : (Q : ℝ) * S72 * ((51 / 100 : ℝ) * ((tNum : ℝ) / num1) ^ 2) ≤
        ((Q * (51 * tNum * tNum) * (S72 / num1 + 1) : ℕ) : ℝ) / ((100 * num1 : ℕ) : ℝ) := by
      have hnum_eq : (Q : ℝ) * (((S72 / num1 + 1 : ℕ) : ℝ) * num1) *
          ((51 / 100 : ℝ) * ((tNum : ℝ) / num1) ^ 2) =
          ((Q * (51 * tNum * tNum) * (S72 / num1 + 1) : ℕ) : ℝ) / ((100 * num1 : ℕ) : ℝ) := by
        push_cast; field_simp [ne_of_gt hnum1_r]
      rw [← hnum_eq]
      have hnn : (0 : ℝ) ≤ (51 / 100 : ℝ) * ((tNum : ℝ) / num1) ^ 2 := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS72_le hQr.le) hnn
    have hd2 := nat_div_bounds (a := Q * (51 * tNum * tNum) * (S72 / num1 + 1)) (b := 100 * num1) (by omega)
    dsimp only [quadErrQS]; push_cast; linarith [hd2.2]
  have heps0_QS : (Q : ℝ) * S72 * (((errM + 18 : ℕ) : ℝ) / S68) = (eps0QS : ℝ) := by
    have hmul : (S72 : ℝ) = (S68 : ℝ) * 16 := by exact_mod_cast S72_eq_mul
    dsimp only [eps0QS]; rw [hmul]; push_cast; field_simp [ne_of_gt hS68]
  have h56_QS : (Q : ℝ) * S72 * ((4096 : ℝ) / S68) ≤ ((Q * MARGIN55_72 : ℕ) : ℝ) := by
    have hmul : (S72 : ℝ) = (S68 : ℝ) * 16 := by exact_mod_cast S72_eq_mul
    have hle : (4096 : ℝ) * 16 ≤ MARGIN55_72 := by unfold MARGIN55_72; norm_num
    rw [hmul]; push_cast
    have heq : (Q : ℝ) * ((S68 : ℝ) * 16) * (4096 / S68) = (Q : ℝ) * (4096 * 16) := by
      field_simp [ne_of_gt hS68]
    rw [heq]; exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg Q)
  have hy_eq : (y : ℝ) * S72 - (base : ℝ) =
      (Q : ℝ) * S72 * ((r : ℝ) - (((k + 4 : ℕ) : ℝ) * α - Real.log ((3 * k + p : ℕ) : ℝ) / Real.log 3)) +
      (Q : ℝ) * S72 * (hM - (m0 : ℝ) - (hMrem : ℝ) / S68) +
      (Q : ℝ) * S72 * (b - (P : ℝ) / Q) * (v : ℝ) +
      (Q : ℝ) * S72 * ((t - Real.log (1 + t)) / Real.log 3) -
      (Q : ℝ) * S72 * (((p : ℝ) - 10) / ((num1 : ℝ) * Real.log 3)) := by
    have hbase_r : (base : ℝ) = (Q : ℝ) * S72 * ((hMrem : ℝ) / S68) := by
      have hmul : (S72 : ℝ) = (S68 : ℝ) * 16 := by exact_mod_cast S72_eq_mul
      dsimp only [base]; rw [hmul]; push_cast; field_simp [ne_of_gt hS68]
    rw [hbase_r]
    have hy_r : (y : ℝ) = (Q : ℝ) * ((r : ℝ) - m0) - (P : ℝ) * (v : ℝ) := by
      dsimp only [y, v]; push_cast; ring
    rw [hy_r]
    have hQne : (Q : ℝ) ≠ 0 := ne_of_gt hQr
    have hPQ : (Q : ℝ) * S72 * (b - (P : ℝ) / Q) * (v : ℝ) =
        (Q : ℝ) * S72 * b * (v : ℝ) - (P : ℝ) * (v : ℝ) * S72 := by
      have : (Q : ℝ) * (b - (P : ℝ) / Q) = (Q : ℝ) * b - (P : ℝ) := by
        rw [mul_sub, mul_div_cancel₀ _ hQne]
      linear_combination S72 * (v : ℝ) * this
    rw [hPQ]
    linear_combination (Q : ℝ) * S72 * hh_decomp
  have hQS_nn : (0 : ℝ) ≤ (Q : ℝ) * S72 := mul_nonneg hQr.le hS72.le
  rw [abs_le] at hhM_err hdp_abs hlin_bound
  constructor
  · have h1 : -((eps0QS : ℝ)) ≤ (Q : ℝ) * S72 * (hM - (m0 : ℝ) - (hMrem : ℝ) / S68) := by
      have := mul_le_mul_of_nonneg_left hhM_err.1 hQS_nn; linarith
    have h2 : (Q : ℝ) * S72 * (((p : ℝ) - 10) / ((num1 : ℝ) * Real.log 3)) ≤ (pErrQS : ℝ) := by
      have := mul_le_mul_of_nonneg_left hdp_abs.2 hQS_nn; linarith
    have h3 : (0 : ℝ) < (Q : ℝ) * S72 *
        ((r : ℝ) - (((k + 4 : ℕ) : ℝ) * α - Real.log ((3 * k + p : ℕ) : ℝ) / Real.log 3)) :=
      mul_pos (mul_pos hQr hS72) hsq_lo
    have h4 : (0 : ℝ) ≤ (Q : ℝ) * S72 * ((t - Real.log (1 + t)) / Real.log 3) :=
      mul_nonneg hQS_nn hdquad_lo
    dsimp only [eNegQS]; push_cast; linarith
  · have h1 : (Q : ℝ) * S72 * (hM - (m0 : ℝ) - (hMrem : ℝ) / S68) ≤ (eps0QS : ℝ) := by
      have := mul_le_mul_of_nonneg_left hhM_err.2 hQS_nn; linarith
    have h2 : -((pErrQS : ℝ)) ≤ (Q : ℝ) * S72 * (((p : ℝ) - 10) / ((num1 : ℝ) * Real.log 3)) := by
      have := mul_le_mul_of_nonneg_left hdp_abs.1 hQS_nn; linarith
    have h3 : (Q : ℝ) * S72 *
        ((r : ℝ) - (((k + 4 : ℕ) : ℝ) * α - Real.log ((3 * k + p : ℕ) : ℝ) / Real.log 3)) ≤
        ((Q * MARGIN55_72 : ℕ) : ℝ) := by
      have := mul_le_mul_of_nonneg_left hsq_hi hQS_nn; linarith [h56_QS]
    have h4 : (Q : ℝ) * S72 * ((t - Real.log (1 + t)) / Real.log 3) ≤ (quadErrQS : ℝ) := by
      have := mul_le_mul_of_nonneg_left hdquad_hi hQS_nn; linarith
    rw [Nat.cast_mul] at h3
    dsimp only [ePosQS]; push_cast; linarith

private lemma checkIntervalWithLog_sound {K L M0 log3M0 k r p : ℕ}
    (hK : 1024 ≤ K) (hL2 : 2 ≤ L) (hLK : 8 * L ≤ K) (hbound : K + L ≤ 2 ^ 48)
    (hM0_err : |Real.log ((3 * M0 + 10 : ℕ) : ℝ) / Real.log 3 - (log3M0 : ℝ) / S68| ≤ 120 / S68)
    (hchk : checkIntervalWithLog K L M0 log3M0 = true)
    (hbad : BadTriple k r p) (hk_lo : K ≤ k) (hk_hi : k < K + L) : False := by
  unfold checkIntervalWithLog at hchk
  set M := K + L / 2
  set dM := M - K
  set num0 := 3 * M0 + 10
  set num1 := 3 * M + 10
  set diffN := if num1 < num0 then num0 - num1 else num1 - num0
  by_cases hbig : diffN * 16 > num1 + num0
  · rw [if_pos hbig] at hchk; exact absurd hchk (by decide)
  rw [if_neg hbig] at hchk
  have hsmallN : diffN * 16 ≤ num1 + num0 := Nat.le_of_not_lt hbig
  rcases hresM : deltaLog3_68 num0 num1 with ⟨negM, dlogM, rem7M⟩
  rw [hresM] at hchk
  dsimp only at hchk
  by_cases hunder : (negM && decide (log3M0 < dlogM)) = true
  · rw [if_pos hunder] at hchk; exact absurd hchk (by decide)
  rw [if_neg hunder] at hchk
  have hlog3M0_ge : negM = true → dlogM ≤ log3M0 := by
    intro hn; by_contra hlt; push Not at hlt
    exact hunder (by simp [hn, hlt])
  set log3M := if negM then log3M0 - dlogM else log3M0 + dlogM
  set errM := 120 + rem7M + 40
  -- First prove log3M accuracy <= errM / S68
  have hM_err : |Real.log (num1 : ℝ) / Real.log 3 - (log3M : ℝ) / S68| ≤ (errM : ℝ) / S68 := by
    have hdl := deltaLog3_68_spec (by omega : 0 < num0) (by omega : 0 < num1) hsmallN
    rw [hresM] at hdl
    dsimp only at hdl
    have hsplit : Real.log (num1 : ℝ) / Real.log 3 =
        Real.log (num0 : ℝ) / Real.log 3 + Real.log ((num1 : ℝ) / num0) / Real.log 3 := by
      have h0p : (0 : ℝ) < num0 := by dsimp [num0]; positivity
      have h1p : (0 : ℝ) < num1 := by dsimp [num1]; positivity
      rw [Real.log_div (ne_of_gt h1p) (ne_of_gt h0p), sub_div]; ring
    have hcast : (log3M : ℝ) / S68 =
        (log3M0 : ℝ) / S68 + (if negM then -((dlogM : ℝ) / S68) else (dlogM : ℝ) / S68) := by
      dsimp only [log3M]; by_cases hn : negM
      · rw [if_pos hn, if_pos hn, Nat.cast_sub (hlog3M0_ge hn), sub_div]; ring
      · rw [if_neg hn, if_neg hn, Nat.cast_add, add_div]
    rw [hsplit, hcast]
    rw [abs_le] at hM0_err hdl ⊢
    dsimp only [errM] at *
    have hS : (0 : ℝ) < S68 := S68_pos
    push_cast at hdl ⊢
    have h1 : (120 : ℝ) / S68 + ((rem7M : ℝ) + 30) / S68 ≤ ((120 : ℝ) + rem7M + 40) / S68 := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hS.le
    constructor <;> linarith
  -- Unpack CF parameters
  set faM := fracAlpha68 M
  set l3m := log3M % S68
  set hMrem := if faM ≥ l3m then faM - l3m else faM + S68 - l3m
  set b72 := ALPHA72 - (3 * INV3_72) / num1
  rcases hcf : cfFast b72 L with ⟨P, Q, qp⟩
  rw [hcf] at hchk
  dsimp only at hchk
  by_cases hQ0 : (Q == 0) = true
  · rw [if_pos hQ0] at hchk; exact absurd hchk (by decide)
  rw [if_neg hQ0] at hchk
  have hQ_pos : 0 < Q := by
    have : Q ≠ 0 := by simpa using hQ0
    omega
  set invP := if (P * qp) % Q == 1 then qp % Q else (Q - qp % Q) % Q
  by_cases hinv_bad : ((P * invP) % Q != 1) = true
  · rw [if_pos hinv_bad] at hchk; exact absurd hchk (by decide)
  rw [if_neg hinv_bad] at hchk
  have hPinv : (P * invP) % Q = 1 := by simpa using hinv_bad
  have hinv_lt : invP < Q := by
    dsimp [invP]; split_ifs <;> exact Nat.mod_lt _ hQ_pos
  -- Now establish the modular squeeze for y = Q * (r - m0) - P * v
  set lhs := b72 * Q
  set rhs := P * S72
  set diffB := if lhs < rhs then rhs - lhs else lhs - rhs
  set linErrQS := (diffB + 2 * Q) * (dM + 1)
  set pErrQS := (Q * S72) / num1 + Q
  set tNum := 3 * dM + 4
  set quadErrQS := (Q * (51 * tNum * tNum) * (S72 / num1 + 1)) / (100 * num1) + 1
  set eps0QS := 16 * (errM + 18) * Q
  set eNegQS := linErrQS + pErrQS + eps0QS
  set ePosQS := linErrQS + pErrQS + quadErrQS + eps0QS + Q * MARGIN55_72
  set base := (hMrem * 16) * Q
  set shift := eNegQS / S72 + 1
  set yLoMod := (base + shift * S72 - eNegQS) / S72
  set yHiMod := (base + shift * S72 + ePosQS) / S72 + 1
  set wTot := yHiMod - yLoMod + 1
  set yLoQ := (yLoMod + Q - shift % Q) % Q
  set prod := (yLoQ * invP) % Q
  set uStart := (dM % Q + Q - prod) % Q
  set multFuel := L / Q + 2
  have hsq := badTriple_log_squeeze hbad
  have ⟨hk64, hk48, hp, _, _⟩ := hbad
  have hM48 : M < 2 ^ 48 := by dsimp [M]; omega
  obtain ⟨qaM, hqaM_lo, hqaM_hi⟩ := fracAlpha68_spec hM48
  have hS68 : (0 : ℝ) < S68 := S68_pos
  have hS72 : (0 : ℝ) < S72 := S72_pos
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ_pos
  have hnum1_r : (0 : ℝ) < num1 := by positivity
  -- Integer m0 for h(M, 10)
  set qlM := log3M / S68
  have hlog3M_split : (log3M : ℝ) / S68 = (qlM : ℝ) + (l3m : ℝ) / S68 := by
    have hdm : log3M = qlM * S68 + l3m := (Nat.div_add_mod' _ _).symm
    have hdm_r : (log3M : ℝ) = (qlM : ℝ) * S68 + l3m := by exact_mod_cast hdm
    rw [hdm_r, add_div, mul_div_cancel_right₀ _ (ne_of_gt hS68)]
  let m0 : ℤ := if faM ≥ l3m then (qaM : ℤ) - qlM else (qaM : ℤ) - qlM - 1
  have hfaM_diff : (faM : ℝ) / S68 - (l3m : ℝ) / S68 =
      if faM ≥ l3m then (hMrem : ℝ) / S68 else (hMrem : ℝ) / S68 - 1 := by
    have hl3m_lt : l3m < S68 := Nat.mod_lt _ (by decide : 0 < S68)
    dsimp [hMrem]
    by_cases hge : faM ≥ l3m
    · rw [if_pos hge, if_pos hge, Nat.cast_sub hge, sub_div]
    · rw [if_neg hge, if_neg hge, Nat.cast_sub (by omega : l3m ≤ faM + S68), Nat.cast_add]
      field_simp [ne_of_gt hS68]; ring
  let hM : ℝ := ((M + 4 : ℕ) : ℝ) * α - Real.log (num1 : ℝ) / Real.log 3
  have hhM_err : |hM - (m0 : ℝ) - (hMrem : ℝ) / S68| ≤ ((errM + 18 : ℕ) : ℝ) / S68 := by
    have hM_err' := hM_err
    rw [hlog3M_split] at hM_err'
    rw [abs_le] at hM_err' ⊢
    push_cast; rw [add_div]
    dsimp only [hM, m0]
    by_cases hge : faM ≥ l3m
    · rw [if_pos hge] at hfaM_diff ⊢; push_cast at hqaM_lo hqaM_hi ⊢; constructor <;> linarith
    · rw [if_neg hge] at hfaM_diff ⊢; push_cast at hqaM_lo hqaM_hi ⊢; constructor <;> linarith
  -- Invoke tangent_y_bounds to get hy_lo and hy_hi
  have hy_bnds := tangent_y_bounds (M := M) (dM := dM) (P := P) (Q := Q) (errM := errM)
    (hMrem := hMrem) (k := k) (r := r) (p := p) (m0 := m0)
    (by dsimp [M]; omega) (by dsimp [dM, M]; omega) hQ_pos hp
    (by dsimp [dM, M]; omega) (by dsimp [dM, M]; omega)
    hsq.1 hsq.2 hhM_err
  -- Shift y by shift so y + shift >= 0 and lies in [yLoMod, yHiMod]
  obtain ⟨j, hj_lt, hy_j_eq⟩ := y_shift_bounds hy_bnds.1 hy_bnds.2
  -- Establish modular congruence u ≡ uStart - j * invP (mod Q)
  let u : ℕ := k - K
  have hu_lt : u < L := by dsimp [u]; omega
  have hu_eq : K + u = k := by dsimp [u]; omega
  have hdiv_lt : u / Q < multFuel := by
    dsimp [multFuel]
    have := Nat.div_le_div_right (c := Q) (Nat.le_of_lt hu_lt)
    omega
  have huStart_lt : uStart < Q := Nat.mod_lt _ hQ_pos
  have hu_mod : (u : ℤ) ≡ (uStart : ℤ) - (j : ℤ) * (invP : ℤ) [ZMOD (Q : ℤ)] :=
    interval_u_mod hQ_pos hPinv rfl (by dsimp [u, dM, M]; omega) hy_j_eq
  -- Invoke checkYs_sound to get checkPointDelta = true, then contradiction!
  have hpt := checkYs_sound wTot M log3M errM K L Q invP uStart multFuel j
    hQ_pos hinv_lt huStart_lt hchk hj_lt u hu_lt hdiv_lt hu_mod
  rw [hu_eq] at hpt
  exact checkPointDelta_sound hbad hM_err hpt

private lemma checkBlockLoop_sound :
    ∀ (n K L M0 log3M0 k r p : ℕ),
      1024 ≤ K → 2 ≤ L → 8 * L ≤ K → K + n * L ≤ 2 ^ 48 →
      |Real.log ((3 * M0 + 10 : ℕ) : ℝ) / Real.log 3 - (log3M0 : ℝ) / S68| ≤ 120 / S68 →
      checkBlockLoop n K L M0 log3M0 = true →
      BadTriple k r p → K ≤ k → k < K + n * L → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlo, hhi => by omega
  | n + 1, K, L, M0, log3M0, k, r, p, hK, hL2, hLK, hbound, hM0, hchk, hbad, hlo, hhi => by
    unfold checkBlockLoop at hchk
    rw [Bool.and_eq_true] at hchk
    by_cases hk1 : k < K + L
    · exact checkIntervalWithLog_sound hK hL2 hLK (by rw [Nat.succ_mul] at hbound; omega)
        hM0 hchk.1 hbad hlo hk1
    · exact checkBlockLoop_sound n (K + L) L M0 log3M0 k r p
        (by omega) hL2 (by omega) (by rw [Nat.succ_mul] at hbound; omega) hM0 hchk.2 hbad
        (by omega) (by rw [Nat.succ_mul] at hhi; omega)

private lemma checkBlock_sound {blk K0 L k r p : ℕ}
    (hK : 1024 ≤ K0) (hL2 : 2 ≤ L) (hLK : 8 * L ≤ K0) (hbound : K0 + blk * L ≤ 2 ^ 48)
    (hchk : checkBlock blk K0 L = true)
    (hbad : BadTriple k r p) (hlo : K0 ≤ k) (hhi : k < K0 + blk * L) : False := by
  unfold checkBlock at hchk
  set M0 := K0 + (blk * L) / 2
  have hM0_err := log3_68_spec (N := 3 * M0 + 10) (by omega) (by omega)
  exact checkBlockLoop_sound blk K0 L M0 (log3_68 (3 * M0 + 10)) k r p hK hL2 hLK hbound hM0_err hchk hbad hlo hhi

private lemma checkBlocks_sound :
    ∀ (blk d K0 L k r p : ℕ),
      1024 ≤ K0 → 2 ≤ L → 8 * L ≤ K0 → K0 + 2 ^ d * blk * L ≤ 2 ^ 48 →
      checkBlocks blk d K0 L = true →
      BadTriple k r p → K0 ≤ k → k < K0 + 2 ^ d * blk * L → False
  | blk, 0, K0, L, k, r, p, hK, hL2, hLK, hbound, hchk, hbad, hlo, hhi => by
    unfold checkBlocks at hchk
    simp only [pow_zero, one_mul] at hbound hhi
    exact checkBlock_sound hK hL2 hLK hbound hchk hbad hlo hhi
  | blk, d + 1, K0, L, k, r, p, hK, hL2, hLK, hbound, hchk, hbad, hlo, hhi => by
    unfold checkBlocks at hchk
    rw [Bool.and_eq_true] at hchk
    set span := 2 ^ d * blk * L
    have h2span : 2 ^ (d + 1) * blk * L = span + span := by
      dsimp [span]; rw [pow_succ]; ring
    by_cases hk1 : k < K0 + span
    · exact checkBlocks_sound blk d K0 L k r p hK hL2 hLK (by omega) hchk.1 hbad hlo hk1
    · exact checkBlocks_sound blk d (K0 + span) L k r p (by omega) hL2 (by omega) (by omega) hchk.2 hbad
        (by omega) (by omega)

private lemma checkDirectTree_sound (d : ℕ) :
    ∀ (k0 k r p : ℕ),
      checkDirectTree d k0 = true →
      BadTriple k r p → k0 ≤ k → k < k0 + 2 ^ d → False := by
  induction d with
  | zero =>
    intro k0 k r p hchk hbad hlo hhi
    simp only [checkDirectTree] at hchk
    have heq : k = k0 := by omega
    subst heq; exact checkPointExact_sound hbad hchk
  | succ d ih =>
    intro k0 k r p hchk hbad hlo hhi
    simp only [checkDirectTree, Bool.and_eq_true] at hchk
    by_cases hk1 : k < k0 + 2 ^ d
    · exact ih k0 k r p hchk.1 hbad hlo hk1
    · exact ih (k0 + 2 ^ d) k r p hchk.2 hbad (by omega)
        (by rw [pow_succ] at hhi; omega)

-- =========================================================================
-- Part 5: Finite verification of [64, 2^48) and assembly of H2
-- =========================================================================

private lemma no_bad_split {A B C k r p : ℕ}
    (h1 : BadTriple k r p → A ≤ k → k < B → False)
    (h2 : BadTriple k r p → B ≤ k → k < C → False) :
    BadTriple k r p → A ≤ k → k < C → False := fun hbad hlo hhi =>
  if h : k < B then h1 hbad hlo h else h2 hbad (Nat.le_of_not_lt h) hhi

private lemma no_bad_direct {d k0 K1 k r p : ℕ}
    (hK1 : k0 + 2 ^ d = K1) (hchk : checkDirectTree d k0 = true)
    (hbad : BadTriple k r p) (hlo : k0 ≤ k) (hhi : k < K1) : False :=
  checkDirectTree_sound d k0 k r p hchk hbad hlo (by omega)

private lemma no_bad_blocks {blk d K0 L K1 k r p : ℕ}
    (hK : 1024 ≤ K0) (hL2 : 2 ≤ L) (hLK : 8 * L ≤ K0)
    (hK1 : K0 + 2 ^ d * blk * L = K1) (hK1_le : K1 ≤ 2 ^ 48)
    (hchk : checkBlocks blk d K0 L = true)
    (hbad : BadTriple k r p) (hlo : K0 ≤ k) (hhi : k < K1) : False :=
  checkBlocks_sound blk d K0 L k r p hK hL2 hLK (by omega) hchk hbad hlo (by omega)

private theorem dir0 : checkDirectTree 8 64 = true := by decide +kernel
private theorem dir1 : checkDirectTree 8 320 = true := by decide +kernel
private theorem dir2 : checkDirectTree 8 576 = true := by decide +kernel
private theorem dir3 : checkDirectTree 7 832 = true := by decide +kernel
private theorem dir4 : checkDirectTree 6 960 = true := by decide +kernel

private lemma no_bad_lt_1024 {k r p : ℕ} : BadTriple k r p → 64 ≤ k → k < 1024 → False :=
  no_bad_split (no_bad_split (no_bad_direct (K1 := 320) (by decide) dir0) (no_bad_direct (K1 := 576) (by decide) dir1)) (no_bad_split (no_bad_direct (K1 := 832) (by decide) dir2) (no_bad_split (no_bad_direct (K1 := 960) (by decide) dir3) (no_bad_direct (K1 := 1024) (by decide) dir4)))

private theorem oct10 : checkBlocks 1 3 1024 128 = true := by decide +kernel
private lemma no_bad_oct10 {k r p : ℕ} : BadTriple k r p → 1024 ≤ k → k < 2048 → False :=
  no_bad_blocks (K1 := 2048) (by decide) (by decide) (by decide) (by decide) (by decide) oct10

private theorem oct11 : checkBlocks 1 3 2048 256 = true := by decide +kernel
private lemma no_bad_oct11 {k r p : ℕ} : BadTriple k r p → 2048 ≤ k → k < 4096 → False :=
  no_bad_blocks (K1 := 4096) (by decide) (by decide) (by decide) (by decide) (by decide) oct11

private theorem oct12 : checkBlocks 1 3 4096 512 = true := by decide +kernel
private lemma no_bad_oct12 {k r p : ℕ} : BadTriple k r p → 4096 ≤ k → k < 8192 → False :=
  no_bad_blocks (K1 := 8192) (by decide) (by decide) (by decide) (by decide) (by decide) oct12

private theorem oct13 : checkBlocks 1 3 8192 1024 = true := by decide +kernel
private lemma no_bad_oct13 {k r p : ℕ} : BadTriple k r p → 8192 ≤ k → k < 16384 → False :=
  no_bad_blocks (K1 := 16384) (by decide) (by decide) (by decide) (by decide) (by decide) oct13

private theorem oct14 : checkBlocks 1 3 16384 2048 = true := by decide +kernel
private lemma no_bad_oct14 {k r p : ℕ} : BadTriple k r p → 16384 ≤ k → k < 32768 → False :=
  no_bad_blocks (K1 := 32768) (by decide) (by decide) (by decide) (by decide) (by decide) oct14

private theorem oct15 : checkBlocks 1 3 32768 4096 = true := by decide +kernel
private lemma no_bad_oct15 {k r p : ℕ} : BadTriple k r p → 32768 ≤ k → k < 65536 → False :=
  no_bad_blocks (K1 := 65536) (by decide) (by decide) (by decide) (by decide) (by decide) oct15

private theorem oct16 : checkBlocks 2 3 65536 4096 = true := by decide +kernel
private lemma no_bad_oct16 {k r p : ℕ} : BadTriple k r p → 65536 ≤ k → k < 131072 → False :=
  no_bad_blocks (K1 := 131072) (by decide) (by decide) (by decide) (by decide) (by decide) oct16

private theorem oct17 : checkBlocks 2 3 131072 8192 = true := by decide +kernel
private lemma no_bad_oct17 {k r p : ℕ} : BadTriple k r p → 131072 ≤ k → k < 262144 → False :=
  no_bad_blocks (K1 := 262144) (by decide) (by decide) (by decide) (by decide) (by decide) oct17

private theorem oct18 : checkBlocks 2 3 262144 16384 = true := by decide +kernel
private lemma no_bad_oct18 {k r p : ℕ} : BadTriple k r p → 262144 ≤ k → k < 524288 → False :=
  no_bad_blocks (K1 := 524288) (by decide) (by decide) (by decide) (by decide) (by decide) oct18

private theorem oct19 : checkBlocks 4 3 524288 16384 = true := by decide +kernel
private lemma no_bad_oct19 {k r p : ℕ} : BadTriple k r p → 524288 ≤ k → k < 1048576 → False :=
  no_bad_blocks (K1 := 1048576) (by decide) (by decide) (by decide) (by decide) (by decide) oct19

private theorem oct20 : checkBlocks 4 3 1048576 32768 = true := by decide +kernel
private lemma no_bad_oct20 {k r p : ℕ} : BadTriple k r p → 1048576 ≤ k → k < 2097152 → False :=
  no_bad_blocks (K1 := 2097152) (by decide) (by decide) (by decide) (by decide) (by decide) oct20

private theorem oct21 : checkBlocks 4 3 2097152 65536 = true := by decide +kernel
private lemma no_bad_oct21 {k r p : ℕ} : BadTriple k r p → 2097152 ≤ k → k < 4194304 → False :=
  no_bad_blocks (K1 := 4194304) (by decide) (by decide) (by decide) (by decide) (by decide) oct21

private theorem oct22 : checkBlocks 8 3 4194304 65536 = true := by decide +kernel
private lemma no_bad_oct22 {k r p : ℕ} : BadTriple k r p → 4194304 ≤ k → k < 8388608 → False :=
  no_bad_blocks (K1 := 8388608) (by decide) (by decide) (by decide) (by decide) (by decide) oct22

private theorem oct23 : checkBlocks 8 3 8388608 131072 = true := by decide +kernel
private lemma no_bad_oct23 {k r p : ℕ} : BadTriple k r p → 8388608 ≤ k → k < 16777216 → False :=
  no_bad_blocks (K1 := 16777216) (by decide) (by decide) (by decide) (by decide) (by decide) oct23

private theorem oct24 : checkBlocks 8 3 16777216 262144 = true := by decide +kernel
private lemma no_bad_oct24 {k r p : ℕ} : BadTriple k r p → 16777216 ≤ k → k < 33554432 → False :=
  no_bad_blocks (K1 := 33554432) (by decide) (by decide) (by decide) (by decide) (by decide) oct24

private theorem oct25 : checkBlocks 8 3 33554432 524288 = true := by decide +kernel
private lemma no_bad_oct25 {k r p : ℕ} : BadTriple k r p → 33554432 ≤ k → k < 67108864 → False :=
  no_bad_blocks (K1 := 67108864) (by decide) (by decide) (by decide) (by decide) (by decide) oct25

private theorem oct26 : checkBlocks 16 3 67108864 524288 = true := by decide +kernel
private lemma no_bad_oct26 {k r p : ℕ} : BadTriple k r p → 67108864 ≤ k → k < 134217728 → False :=
  no_bad_blocks (K1 := 134217728) (by decide) (by decide) (by decide) (by decide) (by decide) oct26

private theorem oct27 : checkBlocks 16 3 134217728 1048576 = true := by decide +kernel
private lemma no_bad_oct27 {k r p : ℕ} : BadTriple k r p → 134217728 ≤ k → k < 268435456 → False :=
  no_bad_blocks (K1 := 268435456) (by decide) (by decide) (by decide) (by decide) (by decide) oct27

private theorem oct28 : checkBlocks 32 3 268435456 1048576 = true := by decide +kernel
private lemma no_bad_oct28 {k r p : ℕ} : BadTriple k r p → 268435456 ≤ k → k < 536870912 → False :=
  no_bad_blocks (K1 := 536870912) (by decide) (by decide) (by decide) (by decide) (by decide) oct28

private theorem oct29 : checkBlocks 32 3 536870912 2097152 = true := by decide +kernel
private lemma no_bad_oct29 {k r p : ℕ} : BadTriple k r p → 536870912 ≤ k → k < 1073741824 → False :=
  no_bad_blocks (K1 := 1073741824) (by decide) (by decide) (by decide) (by decide) (by decide) oct29

private theorem oct30 : checkBlocks 32 3 1073741824 4194304 = true := by decide +kernel
private lemma no_bad_oct30 {k r p : ℕ} : BadTriple k r p → 1073741824 ≤ k → k < 2147483648 → False :=
  no_bad_blocks (K1 := 2147483648) (by decide) (by decide) (by decide) (by decide) (by decide) oct30

private theorem oct31 : checkBlocks 64 3 2147483648 4194304 = true := by decide +kernel
private lemma no_bad_oct31 {k r p : ℕ} : BadTriple k r p → 2147483648 ≤ k → k < 4294967296 → False :=
  no_bad_blocks (K1 := 4294967296) (by decide) (by decide) (by decide) (by decide) (by decide) oct31

private theorem oct32 : checkBlocks 64 3 4294967296 8388608 = true := by decide +kernel
private lemma no_bad_oct32 {k r p : ℕ} : BadTriple k r p → 4294967296 ≤ k → k < 8589934592 → False :=
  no_bad_blocks (K1 := 8589934592) (by decide) (by decide) (by decide) (by decide) (by decide) oct32

private theorem oct33 : checkBlocks 64 3 8589934592 16777216 = true := by decide +kernel
private lemma no_bad_oct33 {k r p : ℕ} : BadTriple k r p → 8589934592 ≤ k → k < 17179869184 → False :=
  no_bad_blocks (K1 := 17179869184) (by decide) (by decide) (by decide) (by decide) (by decide) oct33

private theorem oct34 : checkBlocks 64 4 17179869184 16777216 = true := by decide +kernel
private lemma no_bad_oct34 {k r p : ℕ} : BadTriple k r p → 17179869184 ≤ k → k < 34359738368 → False :=
  no_bad_blocks (K1 := 34359738368) (by decide) (by decide) (by decide) (by decide) (by decide) oct34

private theorem oct35 : checkBlocks 64 4 34359738368 33554432 = true := by decide +kernel
private lemma no_bad_oct35 {k r p : ℕ} : BadTriple k r p → 34359738368 ≤ k → k < 68719476736 → False :=
  no_bad_blocks (K1 := 68719476736) (by decide) (by decide) (by decide) (by decide) (by decide) oct35

private theorem oct36 : checkBlocks 64 4 68719476736 67108864 = true := by decide +kernel
private lemma no_bad_oct36 {k r p : ℕ} : BadTriple k r p → 68719476736 ≤ k → k < 137438953472 → False :=
  no_bad_blocks (K1 := 137438953472) (by decide) (by decide) (by decide) (by decide) (by decide) oct36

private theorem oct37_0 : checkBlocks 64 4 137438953472 67108864 = true := by decide +kernel
private theorem oct37_1 : checkBlocks 64 4 206158430208 67108864 = true := by decide +kernel
private lemma no_bad_oct37 {k r p : ℕ} : BadTriple k r p → 137438953472 ≤ k → k < 274877906944 → False :=
  no_bad_split (no_bad_blocks (K1 := 206158430208) (by decide) (by decide) (by decide) (by decide) (by decide) oct37_0) (no_bad_blocks (K1 := 274877906944) (by decide) (by decide) (by decide) (by decide) (by decide) oct37_1)

private theorem oct38_0 : checkBlocks 64 4 274877906944 134217728 = true := by decide +kernel
private theorem oct38_1 : checkBlocks 64 4 412316860416 134217728 = true := by decide +kernel
private lemma no_bad_oct38 {k r p : ℕ} : BadTriple k r p → 274877906944 ≤ k → k < 549755813888 → False :=
  no_bad_split (no_bad_blocks (K1 := 412316860416) (by decide) (by decide) (by decide) (by decide) (by decide) oct38_0) (no_bad_blocks (K1 := 549755813888) (by decide) (by decide) (by decide) (by decide) (by decide) oct38_1)

private theorem oct39_0 : checkBlocks 64 4 549755813888 134217728 = true := by decide +kernel
private theorem oct39_1 : checkBlocks 64 4 687194767360 134217728 = true := by decide +kernel
private theorem oct39_2 : checkBlocks 64 4 824633720832 134217728 = true := by decide +kernel
private theorem oct39_3 : checkBlocks 64 4 962072674304 134217728 = true := by decide +kernel
private lemma no_bad_oct39 {k r p : ℕ} : BadTriple k r p → 549755813888 ≤ k → k < 1099511627776 → False :=
  no_bad_split (no_bad_split (no_bad_blocks (K1 := 687194767360) (by decide) (by decide) (by decide) (by decide) (by decide) oct39_0) (no_bad_blocks (K1 := 824633720832) (by decide) (by decide) (by decide) (by decide) (by decide) oct39_1)) (no_bad_split (no_bad_blocks (K1 := 962072674304) (by decide) (by decide) (by decide) (by decide) (by decide) oct39_2) (no_bad_blocks (K1 := 1099511627776) (by decide) (by decide) (by decide) (by decide) (by decide) oct39_3))

private theorem oct40_0 : checkBlocks 64 4 1099511627776 268435456 = true := by decide +kernel
private theorem oct40_1 : checkBlocks 64 4 1374389534720 268435456 = true := by decide +kernel
private theorem oct40_2 : checkBlocks 64 4 1649267441664 268435456 = true := by decide +kernel
private theorem oct40_3 : checkBlocks 64 4 1924145348608 268435456 = true := by decide +kernel
private lemma no_bad_oct40 {k r p : ℕ} : BadTriple k r p → 1099511627776 ≤ k → k < 2199023255552 → False :=
  no_bad_split (no_bad_split (no_bad_blocks (K1 := 1374389534720) (by decide) (by decide) (by decide) (by decide) (by decide) oct40_0) (no_bad_blocks (K1 := 1649267441664) (by decide) (by decide) (by decide) (by decide) (by decide) oct40_1)) (no_bad_split (no_bad_blocks (K1 := 1924145348608) (by decide) (by decide) (by decide) (by decide) (by decide) oct40_2) (no_bad_blocks (K1 := 2199023255552) (by decide) (by decide) (by decide) (by decide) (by decide) oct40_3))

private theorem oct41_0 : checkBlocks 64 4 2199023255552 536870912 = true := by decide +kernel
private theorem oct41_1 : checkBlocks 64 4 2748779069440 536870912 = true := by decide +kernel
private theorem oct41_2 : checkBlocks 64 4 3298534883328 536870912 = true := by decide +kernel
private theorem oct41_3 : checkBlocks 64 4 3848290697216 536870912 = true := by decide +kernel
private lemma no_bad_oct41 {k r p : ℕ} : BadTriple k r p → 2199023255552 ≤ k → k < 4398046511104 → False :=
  no_bad_split (no_bad_split (no_bad_blocks (K1 := 2748779069440) (by decide) (by decide) (by decide) (by decide) (by decide) oct41_0) (no_bad_blocks (K1 := 3298534883328) (by decide) (by decide) (by decide) (by decide) (by decide) oct41_1)) (no_bad_split (no_bad_blocks (K1 := 3848290697216) (by decide) (by decide) (by decide) (by decide) (by decide) oct41_2) (no_bad_blocks (K1 := 4398046511104) (by decide) (by decide) (by decide) (by decide) (by decide) oct41_3))

private theorem oct42_0 : checkBlocks 64 4 4398046511104 1073741824 = true := by decide +kernel
private theorem oct42_1 : checkBlocks 64 4 5497558138880 1073741824 = true := by decide +kernel
private theorem oct42_2 : checkBlocks 64 4 6597069766656 1073741824 = true := by decide +kernel
private theorem oct42_3 : checkBlocks 64 4 7696581394432 1073741824 = true := by decide +kernel
private lemma no_bad_oct42 {k r p : ℕ} : BadTriple k r p → 4398046511104 ≤ k → k < 8796093022208 → False :=
  no_bad_split (no_bad_split (no_bad_blocks (K1 := 5497558138880) (by decide) (by decide) (by decide) (by decide) (by decide) oct42_0) (no_bad_blocks (K1 := 6597069766656) (by decide) (by decide) (by decide) (by decide) (by decide) oct42_1)) (no_bad_split (no_bad_blocks (K1 := 7696581394432) (by decide) (by decide) (by decide) (by decide) (by decide) oct42_2) (no_bad_blocks (K1 := 8796093022208) (by decide) (by decide) (by decide) (by decide) (by decide) oct42_3))

private theorem oct43_0 : checkBlocks 64 4 8796093022208 1073741824 = true := by decide +kernel
private theorem oct43_1 : checkBlocks 64 4 9895604649984 1073741824 = true := by decide +kernel
private theorem oct43_2 : checkBlocks 64 4 10995116277760 1073741824 = true := by decide +kernel
private theorem oct43_3 : checkBlocks 64 4 12094627905536 1073741824 = true := by decide +kernel
private theorem oct43_4 : checkBlocks 64 4 13194139533312 1073741824 = true := by decide +kernel
private theorem oct43_5 : checkBlocks 64 4 14293651161088 1073741824 = true := by decide +kernel
private theorem oct43_6 : checkBlocks 64 4 15393162788864 1073741824 = true := by decide +kernel
private theorem oct43_7 : checkBlocks 64 4 16492674416640 1073741824 = true := by decide +kernel
private lemma no_bad_oct43 {k r p : ℕ} : BadTriple k r p → 8796093022208 ≤ k → k < 17592186044416 → False :=
  no_bad_split (no_bad_split (no_bad_split (no_bad_blocks (K1 := 9895604649984) (by decide) (by decide) (by decide) (by decide) (by decide) oct43_0) (no_bad_blocks (K1 := 10995116277760) (by decide) (by decide) (by decide) (by decide) (by decide) oct43_1)) (no_bad_split (no_bad_blocks (K1 := 12094627905536) (by decide) (by decide) (by decide) (by decide) (by decide) oct43_2) (no_bad_blocks (K1 := 13194139533312) (by decide) (by decide) (by decide) (by decide) (by decide) oct43_3))) (no_bad_split (no_bad_split (no_bad_blocks (K1 := 14293651161088) (by decide) (by decide) (by decide) (by decide) (by decide) oct43_4) (no_bad_blocks (K1 := 15393162788864) (by decide) (by decide) (by decide) (by decide) (by decide) oct43_5)) (no_bad_split (no_bad_blocks (K1 := 16492674416640) (by decide) (by decide) (by decide) (by decide) (by decide) oct43_6) (no_bad_blocks (K1 := 17592186044416) (by decide) (by decide) (by decide) (by decide) (by decide) oct43_7)))

private theorem oct44_0 : checkBlocks 64 4 17592186044416 2147483648 = true := by decide +kernel
private theorem oct44_1 : checkBlocks 64 4 19791209299968 2147483648 = true := by decide +kernel
private theorem oct44_2 : checkBlocks 64 4 21990232555520 2147483648 = true := by decide +kernel
private theorem oct44_3 : checkBlocks 64 4 24189255811072 2147483648 = true := by decide +kernel
private theorem oct44_4 : checkBlocks 64 4 26388279066624 2147483648 = true := by decide +kernel
private theorem oct44_5 : checkBlocks 64 4 28587302322176 2147483648 = true := by decide +kernel
private theorem oct44_6 : checkBlocks 64 4 30786325577728 2147483648 = true := by decide +kernel
private theorem oct44_7 : checkBlocks 64 4 32985348833280 2147483648 = true := by decide +kernel
private lemma no_bad_oct44 {k r p : ℕ} : BadTriple k r p → 17592186044416 ≤ k → k < 35184372088832 → False :=
  no_bad_split (no_bad_split (no_bad_split (no_bad_blocks (K1 := 19791209299968) (by decide) (by decide) (by decide) (by decide) (by decide) oct44_0) (no_bad_blocks (K1 := 21990232555520) (by decide) (by decide) (by decide) (by decide) (by decide) oct44_1)) (no_bad_split (no_bad_blocks (K1 := 24189255811072) (by decide) (by decide) (by decide) (by decide) (by decide) oct44_2) (no_bad_blocks (K1 := 26388279066624) (by decide) (by decide) (by decide) (by decide) (by decide) oct44_3))) (no_bad_split (no_bad_split (no_bad_blocks (K1 := 28587302322176) (by decide) (by decide) (by decide) (by decide) (by decide) oct44_4) (no_bad_blocks (K1 := 30786325577728) (by decide) (by decide) (by decide) (by decide) (by decide) oct44_5)) (no_bad_split (no_bad_blocks (K1 := 32985348833280) (by decide) (by decide) (by decide) (by decide) (by decide) oct44_6) (no_bad_blocks (K1 := 35184372088832) (by decide) (by decide) (by decide) (by decide) (by decide) oct44_7)))

private theorem oct45_0 : checkBlocks 64 4 35184372088832 2147483648 = true := by decide +kernel
private theorem oct45_1 : checkBlocks 64 4 37383395344384 2147483648 = true := by decide +kernel
private theorem oct45_2 : checkBlocks 64 4 39582418599936 2147483648 = true := by decide +kernel
private theorem oct45_3 : checkBlocks 64 4 41781441855488 2147483648 = true := by decide +kernel
private theorem oct45_4 : checkBlocks 64 4 43980465111040 2147483648 = true := by decide +kernel
private theorem oct45_5 : checkBlocks 64 4 46179488366592 2147483648 = true := by decide +kernel
private theorem oct45_6 : checkBlocks 64 4 48378511622144 2147483648 = true := by decide +kernel
private theorem oct45_7 : checkBlocks 64 4 50577534877696 2147483648 = true := by decide +kernel
private theorem oct45_8 : checkBlocks 64 4 52776558133248 2147483648 = true := by decide +kernel
private theorem oct45_9 : checkBlocks 64 4 54975581388800 2147483648 = true := by decide +kernel
private theorem oct45_10 : checkBlocks 64 4 57174604644352 2147483648 = true := by decide +kernel
private theorem oct45_11 : checkBlocks 64 4 59373627899904 2147483648 = true := by decide +kernel
private theorem oct45_12 : checkBlocks 64 4 61572651155456 2147483648 = true := by decide +kernel
private theorem oct45_13 : checkBlocks 64 4 63771674411008 2147483648 = true := by decide +kernel
private theorem oct45_14 : checkBlocks 64 4 65970697666560 2147483648 = true := by decide +kernel
private theorem oct45_15 : checkBlocks 64 4 68169720922112 2147483648 = true := by decide +kernel
private lemma no_bad_oct45 {k r p : ℕ} : BadTriple k r p → 35184372088832 ≤ k → k < 70368744177664 → False :=
  no_bad_split (no_bad_split (no_bad_split (no_bad_split (no_bad_blocks (K1 := 37383395344384) (by decide) (by decide) (by decide) (by decide) (by decide) oct45_0) (no_bad_blocks (K1 := 39582418599936) (by decide) (by decide) (by decide) (by decide) (by decide) oct45_1)) (no_bad_split (no_bad_blocks (K1 := 41781441855488) (by decide) (by decide) (by decide) (by decide) (by decide) oct45_2) (no_bad_blocks (K1 := 43980465111040) (by decide) (by decide) (by decide) (by decide) (by decide) oct45_3))) (no_bad_split (no_bad_split (no_bad_blocks (K1 := 46179488366592) (by decide) (by decide) (by decide) (by decide) (by decide) oct45_4) (no_bad_blocks (K1 := 48378511622144) (by decide) (by decide) (by decide) (by decide) (by decide) oct45_5)) (no_bad_split (no_bad_blocks (K1 := 50577534877696) (by decide) (by decide) (by decide) (by decide) (by decide) oct45_6) (no_bad_blocks (K1 := 52776558133248) (by decide) (by decide) (by decide) (by decide) (by decide) oct45_7)))) (no_bad_split (no_bad_split (no_bad_split (no_bad_blocks (K1 := 54975581388800) (by decide) (by decide) (by decide) (by decide) (by decide) oct45_8) (no_bad_blocks (K1 := 57174604644352) (by decide) (by decide) (by decide) (by decide) (by decide) oct45_9)) (no_bad_split (no_bad_blocks (K1 := 59373627899904) (by decide) (by decide) (by decide) (by decide) (by decide) oct45_10) (no_bad_blocks (K1 := 61572651155456) (by decide) (by decide) (by decide) (by decide) (by decide) oct45_11))) (no_bad_split (no_bad_split (no_bad_blocks (K1 := 63771674411008) (by decide) (by decide) (by decide) (by decide) (by decide) oct45_12) (no_bad_blocks (K1 := 65970697666560) (by decide) (by decide) (by decide) (by decide) (by decide) oct45_13)) (no_bad_split (no_bad_blocks (K1 := 68169720922112) (by decide) (by decide) (by decide) (by decide) (by decide) oct45_14) (no_bad_blocks (K1 := 70368744177664) (by decide) (by decide) (by decide) (by decide) (by decide) oct45_15))))

private theorem oct46_0 : checkBlocks 64 4 70368744177664 4294967296 = true := by decide +kernel
private theorem oct46_1 : checkBlocks 64 4 74766790688768 4294967296 = true := by decide +kernel
private theorem oct46_2 : checkBlocks 64 4 79164837199872 4294967296 = true := by decide +kernel
private theorem oct46_3 : checkBlocks 64 4 83562883710976 4294967296 = true := by decide +kernel
private theorem oct46_4 : checkBlocks 64 4 87960930222080 4294967296 = true := by decide +kernel
private theorem oct46_5 : checkBlocks 64 4 92358976733184 4294967296 = true := by decide +kernel
private theorem oct46_6 : checkBlocks 64 4 96757023244288 4294967296 = true := by decide +kernel
private theorem oct46_7 : checkBlocks 64 4 101155069755392 4294967296 = true := by decide +kernel
private theorem oct46_8 : checkBlocks 64 4 105553116266496 4294967296 = true := by decide +kernel
private theorem oct46_9 : checkBlocks 64 4 109951162777600 4294967296 = true := by decide +kernel
private theorem oct46_10 : checkBlocks 64 4 114349209288704 4294967296 = true := by decide +kernel
private theorem oct46_11 : checkBlocks 64 4 118747255799808 4294967296 = true := by decide +kernel
private theorem oct46_12 : checkBlocks 64 4 123145302310912 4294967296 = true := by decide +kernel
private theorem oct46_13 : checkBlocks 64 4 127543348822016 4294967296 = true := by decide +kernel
private theorem oct46_14 : checkBlocks 64 4 131941395333120 4294967296 = true := by decide +kernel
private theorem oct46_15 : checkBlocks 64 4 136339441844224 4294967296 = true := by decide +kernel
private lemma no_bad_oct46 {k r p : ℕ} : BadTriple k r p → 70368744177664 ≤ k → k < 140737488355328 → False :=
  no_bad_split (no_bad_split (no_bad_split (no_bad_split (no_bad_blocks (K1 := 74766790688768) (by decide) (by decide) (by decide) (by decide) (by decide) oct46_0) (no_bad_blocks (K1 := 79164837199872) (by decide) (by decide) (by decide) (by decide) (by decide) oct46_1)) (no_bad_split (no_bad_blocks (K1 := 83562883710976) (by decide) (by decide) (by decide) (by decide) (by decide) oct46_2) (no_bad_blocks (K1 := 87960930222080) (by decide) (by decide) (by decide) (by decide) (by decide) oct46_3))) (no_bad_split (no_bad_split (no_bad_blocks (K1 := 92358976733184) (by decide) (by decide) (by decide) (by decide) (by decide) oct46_4) (no_bad_blocks (K1 := 96757023244288) (by decide) (by decide) (by decide) (by decide) (by decide) oct46_5)) (no_bad_split (no_bad_blocks (K1 := 101155069755392) (by decide) (by decide) (by decide) (by decide) (by decide) oct46_6) (no_bad_blocks (K1 := 105553116266496) (by decide) (by decide) (by decide) (by decide) (by decide) oct46_7)))) (no_bad_split (no_bad_split (no_bad_split (no_bad_blocks (K1 := 109951162777600) (by decide) (by decide) (by decide) (by decide) (by decide) oct46_8) (no_bad_blocks (K1 := 114349209288704) (by decide) (by decide) (by decide) (by decide) (by decide) oct46_9)) (no_bad_split (no_bad_blocks (K1 := 118747255799808) (by decide) (by decide) (by decide) (by decide) (by decide) oct46_10) (no_bad_blocks (K1 := 123145302310912) (by decide) (by decide) (by decide) (by decide) (by decide) oct46_11))) (no_bad_split (no_bad_split (no_bad_blocks (K1 := 127543348822016) (by decide) (by decide) (by decide) (by decide) (by decide) oct46_12) (no_bad_blocks (K1 := 131941395333120) (by decide) (by decide) (by decide) (by decide) (by decide) oct46_13)) (no_bad_split (no_bad_blocks (K1 := 136339441844224) (by decide) (by decide) (by decide) (by decide) (by decide) oct46_14) (no_bad_blocks (K1 := 140737488355328) (by decide) (by decide) (by decide) (by decide) (by decide) oct46_15))))

private theorem oct47_0 : checkBlocks 64 3 140737488355328 8589934592 = true := by decide +kernel
private theorem oct47_1 : checkBlocks 64 3 145135534866432 8589934592 = true := by decide +kernel
private theorem oct47_2 : checkBlocks 64 3 149533581377536 8589934592 = true := by decide +kernel
private theorem oct47_3 : checkBlocks 64 3 153931627888640 8589934592 = true := by decide +kernel
private theorem oct47_4 : checkBlocks 64 3 158329674399744 8589934592 = true := by decide +kernel
private theorem oct47_5 : checkBlocks 64 3 162727720910848 8589934592 = true := by decide +kernel
private theorem oct47_6 : checkBlocks 64 3 167125767421952 8589934592 = true := by decide +kernel
private theorem oct47_7 : checkBlocks 64 3 171523813933056 8589934592 = true := by decide +kernel
private theorem oct47_8 : checkBlocks 64 3 175921860444160 8589934592 = true := by decide +kernel
private theorem oct47_9 : checkBlocks 64 3 180319906955264 8589934592 = true := by decide +kernel
private theorem oct47_10 : checkBlocks 64 3 184717953466368 8589934592 = true := by decide +kernel
private theorem oct47_11 : checkBlocks 64 3 189115999977472 8589934592 = true := by decide +kernel
private theorem oct47_12 : checkBlocks 64 3 193514046488576 8589934592 = true := by decide +kernel
private theorem oct47_13 : checkBlocks 64 3 197912092999680 8589934592 = true := by decide +kernel
private theorem oct47_14 : checkBlocks 64 3 202310139510784 8589934592 = true := by decide +kernel
private theorem oct47_15 : checkBlocks 64 3 206708186021888 8589934592 = true := by decide +kernel
private theorem oct47_16 : checkBlocks 64 3 211106232532992 8589934592 = true := by decide +kernel
private theorem oct47_17 : checkBlocks 64 3 215504279044096 8589934592 = true := by decide +kernel
private theorem oct47_18 : checkBlocks 64 3 219902325555200 8589934592 = true := by decide +kernel
private theorem oct47_19 : checkBlocks 64 3 224300372066304 8589934592 = true := by decide +kernel
private theorem oct47_20 : checkBlocks 64 3 228698418577408 8589934592 = true := by decide +kernel
private theorem oct47_21 : checkBlocks 64 3 233096465088512 8589934592 = true := by decide +kernel
private theorem oct47_22 : checkBlocks 64 3 237494511599616 8589934592 = true := by decide +kernel
private theorem oct47_23 : checkBlocks 64 3 241892558110720 8589934592 = true := by decide +kernel
private theorem oct47_24 : checkBlocks 64 3 246290604621824 8589934592 = true := by decide +kernel
private theorem oct47_25 : checkBlocks 64 3 250688651132928 8589934592 = true := by decide +kernel
private theorem oct47_26 : checkBlocks 64 3 255086697644032 8589934592 = true := by decide +kernel
private theorem oct47_27 : checkBlocks 64 3 259484744155136 8589934592 = true := by decide +kernel
private theorem oct47_28 : checkBlocks 64 3 263882790666240 8589934592 = true := by decide +kernel
private theorem oct47_29 : checkBlocks 64 3 268280837177344 8589934592 = true := by decide +kernel
private theorem oct47_30 : checkBlocks 64 3 272678883688448 8589934592 = true := by decide +kernel
private theorem oct47_31 : checkBlocks 64 3 277076930199552 8589934592 = true := by decide +kernel
private lemma no_bad_oct47 {k r p : ℕ} : BadTriple k r p → 140737488355328 ≤ k → k < 281474976710656 → False :=
  no_bad_split (no_bad_split (no_bad_split (no_bad_split (no_bad_split (no_bad_blocks (K1 := 145135534866432) (by decide) (by decide) (by decide) (by decide) (by decide) oct47_0) (no_bad_blocks (K1 := 149533581377536) (by decide) (by decide) (by decide) (by decide) (by decide) oct47_1)) (no_bad_split (no_bad_blocks (K1 := 153931627888640) (by decide) (by decide) (by decide) (by decide) (by decide) oct47_2) (no_bad_blocks (K1 := 158329674399744) (by decide) (by decide) (by decide) (by decide) (by decide) oct47_3))) (no_bad_split (no_bad_split (no_bad_blocks (K1 := 162727720910848) (by decide) (by decide) (by decide) (by decide) (by decide) oct47_4) (no_bad_blocks (K1 := 167125767421952) (by decide) (by decide) (by decide) (by decide) (by decide) oct47_5)) (no_bad_split (no_bad_blocks (K1 := 171523813933056) (by decide) (by decide) (by decide) (by decide) (by decide) oct47_6) (no_bad_blocks (K1 := 175921860444160) (by decide) (by decide) (by decide) (by decide) (by decide) oct47_7)))) (no_bad_split (no_bad_split (no_bad_split (no_bad_blocks (K1 := 180319906955264) (by decide) (by decide) (by decide) (by decide) (by decide) oct47_8) (no_bad_blocks (K1 := 184717953466368) (by decide) (by decide) (by decide) (by decide) (by decide) oct47_9)) (no_bad_split (no_bad_blocks (K1 := 189115999977472) (by decide) (by decide) (by decide) (by decide) (by decide) oct47_10) (no_bad_blocks (K1 := 193514046488576) (by decide) (by decide) (by decide) (by decide) (by decide) oct47_11))) (no_bad_split (no_bad_split (no_bad_blocks (K1 := 197912092999680) (by decide) (by decide) (by decide) (by decide) (by decide) oct47_12) (no_bad_blocks (K1 := 202310139510784) (by decide) (by decide) (by decide) (by decide) (by decide) oct47_13)) (no_bad_split (no_bad_blocks (K1 := 206708186021888) (by decide) (by decide) (by decide) (by decide) (by decide) oct47_14) (no_bad_blocks (K1 := 211106232532992) (by decide) (by decide) (by decide) (by decide) (by decide) oct47_15))))) (no_bad_split (no_bad_split (no_bad_split (no_bad_split (no_bad_blocks (K1 := 215504279044096) (by decide) (by decide) (by decide) (by decide) (by decide) oct47_16) (no_bad_blocks (K1 := 219902325555200) (by decide) (by decide) (by decide) (by decide) (by decide) oct47_17)) (no_bad_split (no_bad_blocks (K1 := 224300372066304) (by decide) (by decide) (by decide) (by decide) (by decide) oct47_18) (no_bad_blocks (K1 := 228698418577408) (by decide) (by decide) (by decide) (by decide) (by decide) oct47_19))) (no_bad_split (no_bad_split (no_bad_blocks (K1 := 233096465088512) (by decide) (by decide) (by decide) (by decide) (by decide) oct47_20) (no_bad_blocks (K1 := 237494511599616) (by decide) (by decide) (by decide) (by decide) (by decide) oct47_21)) (no_bad_split (no_bad_blocks (K1 := 241892558110720) (by decide) (by decide) (by decide) (by decide) (by decide) oct47_22) (no_bad_blocks (K1 := 246290604621824) (by decide) (by decide) (by decide) (by decide) (by decide) oct47_23)))) (no_bad_split (no_bad_split (no_bad_split (no_bad_blocks (K1 := 250688651132928) (by decide) (by decide) (by decide) (by decide) (by decide) oct47_24) (no_bad_blocks (K1 := 255086697644032) (by decide) (by decide) (by decide) (by decide) (by decide) oct47_25)) (no_bad_split (no_bad_blocks (K1 := 259484744155136) (by decide) (by decide) (by decide) (by decide) (by decide) oct47_26) (no_bad_blocks (K1 := 263882790666240) (by decide) (by decide) (by decide) (by decide) (by decide) oct47_27))) (no_bad_split (no_bad_split (no_bad_blocks (K1 := 268280837177344) (by decide) (by decide) (by decide) (by decide) (by decide) oct47_28) (no_bad_blocks (K1 := 272678883688448) (by decide) (by decide) (by decide) (by decide) (by decide) oct47_29)) (no_bad_split (no_bad_blocks (K1 := 277076930199552) (by decide) (by decide) (by decide) (by decide) (by decide) oct47_30) (no_bad_blocks (K1 := 281474976710656) (by decide) (by decide) (by decide) (by decide) (by decide) oct47_31)))))

private lemma no_bad_all {k r p : ℕ} : BadTriple k r p → 64 ≤ k → k < 2 ^ 48 → False :=
  no_bad_split (no_bad_split (no_bad_split (no_bad_split (no_bad_split (no_bad_lt_1024) (no_bad_oct10)) (no_bad_split (no_bad_oct11) (no_bad_oct12))) (no_bad_split (no_bad_split (no_bad_oct13) (no_bad_oct14)) (no_bad_split (no_bad_oct15) (no_bad_split (no_bad_oct16) (no_bad_oct17))))) (no_bad_split (no_bad_split (no_bad_split (no_bad_oct18) (no_bad_oct19)) (no_bad_split (no_bad_oct20) (no_bad_split (no_bad_oct21) (no_bad_oct22)))) (no_bad_split (no_bad_split (no_bad_oct23) (no_bad_oct24)) (no_bad_split (no_bad_oct25) (no_bad_split (no_bad_oct26) (no_bad_oct27)))))) (no_bad_split (no_bad_split (no_bad_split (no_bad_split (no_bad_oct28) (no_bad_oct29)) (no_bad_split (no_bad_oct30) (no_bad_split (no_bad_oct31) (no_bad_oct32)))) (no_bad_split (no_bad_split (no_bad_oct33) (no_bad_oct34)) (no_bad_split (no_bad_oct35) (no_bad_split (no_bad_oct36) (no_bad_oct37))))) (no_bad_split (no_bad_split (no_bad_split (no_bad_oct38) (no_bad_oct39)) (no_bad_split (no_bad_oct40) (no_bad_split (no_bad_oct41) (no_bad_oct42)))) (no_bad_split (no_bad_split (no_bad_oct43) (no_bad_oct44)) (no_bad_split (no_bad_oct45) (no_bad_split (no_bad_oct46) (no_bad_oct47))))))

theorem h2_proof :
    ∀ k r p : ℕ, 64 ≤ k → k < 2 ^ 48 → r < k + 4 → (p = 9 ∨ p = 11) →
      2 ^ (k + 4) < 3 ^ r * (3 * k + p) →
      2 ^ (k + 4) < 2 ^ 56 * (3 ^ r * (3 * k + p) - 2 ^ (k + 4)) := by
  intro k r p hk64 hk48 _ hp hlt
  by_contra hle
  push Not at hle
  exact no_bad_all ⟨hk64, hk48, hp, hlt, hle⟩ hk64 hk48

end BB25H2

theorem OMA.solution : OMA.R_bb25_two_mode_2x_5_3_R1_H2_R1.H2 := BB25H2.h2_proof
