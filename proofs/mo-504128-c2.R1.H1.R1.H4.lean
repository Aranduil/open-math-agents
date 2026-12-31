import OMAReductions.R_mo_504128_c2_R1_H1_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

/-! # Fitting the power savings to the eighth-power logarithmic cutoff -/

noncomputable section
namespace GreenAnalytic
open Filter Topology

def scale (D : ℕ) := Real.log (40 * D) + 2
lemma scale_pos (D : ℕ) [NeZero D] : 0 < scale D := by
  have h : (1:ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D from NeZero.one_le)
  have h' := Real.log_nonneg (show 1 ≤ 40 * (D:ℝ) by linarith)
  unfold scale
  linarith

def scaleK (m : ℕ) := 2 * (scale m + 3)
def logK := (2:ℝ) ^ ((1:ℝ)/48) / ((1:ℝ)/48)

lemma scaleK_pos (m : ℕ) [NeZero m] : 0 < scaleK m := by
  unfold scaleK
  linarith [scale_pos m]

lemma small_log {x t : ℝ} (hx : 1 ≤ x) (ht : 1 ≤ t) (hb : (1 + Real.log x)^8 ≤ t+1) :
    1 + Real.log x ≤ 2 * t ^ ((1:ℝ)/8) := by
  have h0 : 0 ≤ 1+Real.log x := by linarith [Real.log_nonneg hx]
  have ht0 : 0 ≤ t := by linarith
  have he : ((1 + Real.log x)^8) ^ ((1:ℝ)/8) = 1 + Real.log x := by
    simpa using Real.pow_rpow_inv_natCast h0 (show (8:ℕ) ≠ 0 by decide)
  calc
    _ = ((1 + Real.log x)^8) ^ ((1:ℝ)/8) := he.symm
    _ ≤ (2*t) ^ ((1:ℝ)/8) := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    _ ≤ _ := by
      rw [Real.mul_rpow (by norm_num) ht0]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num)
        (by norm_num)) (by positivity)

lemma scale_le {m q x : ℕ} [NeZero m] [NeZero q] (hx : 1 ≤ (x:ℝ)) (hq : q ≤ x^3) :
    scale (m*q) ≤ (scale m + 3) * (1 + Real.log x) := by
  have h1 : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have h2 : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  have h3 : (q:ℝ) ≤ (x:ℝ)^3 := by exact_mod_cast hq
  have hl := Real.log_le_log h1 h3
  rw [Real.log_pow] at hl
  norm_num at hl
  have he : scale (m*q) = scale m + Real.log q := by
    rw [scale,scale,Nat.cast_mul,← mul_assoc,Real.log_mul (by positivity) h1.ne']
    ring
  rw [he]
  nlinarith [mul_nonneg (scale_pos m).le (Real.log_nonneg hx)]

lemma log_le (t : ℝ) (ht : 0 ≤ t) : Real.log (2*t) ≤ logK * t ^ ((1:ℝ)/48) := by
  apply (Real.log_le_rpow_div (by positivity : 0 ≤ 2*t) (by norm_num : (0:ℝ) < 1/48)).trans
  rw [Real.mul_rpow (by norm_num) ht,logK]
  exact le_of_eq (by ring)

lemma first_term {rawC : ℝ} (rawC_nonneg : 0 ≤ rawC) {m q : ℕ} [NeZero m] [NeZero q] {t L : ℝ} (ht : 1 ≤ t) (hl : 0 ≤ L)
    (hL : L ≤ 2*t^((1:ℝ)/8)) (hs : scale (m*q) ≤ (scale m + 3) * L) :
    rawC * scale (m*q) * t^((35:ℝ)/48) * L ≤
      2 * rawC * scaleK m * t^((47:ℝ)/48) := by
  have ht0 : 0 < t := by linarith
  have hsm : scale (m*q) ≤ scaleK m * t^((1:ℝ)/8) := by
    unfold scaleK
    apply (hs.trans (mul_le_mul_of_nonneg_left hL (by linarith [scale_pos m]))).trans
    exact le_of_eq (by ring)
  have hc := rawC_nonneg
  have hp := scaleK_pos m
  apply (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsm hc) (by positivity)) hL hl (by positivity)).trans
  have he : t^((47:ℝ)/48) = t^((1:ℝ)/8) * t^((35:ℝ)/48) * t^((1:ℝ)/8) := by
    rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]
    norm_num
  rw [he]
  exact le_of_eq (by ring)

lemma second_term {t L : ℝ} (ht : 1 ≤ t) (hl : 0 ≤ L) (hL : L ≤ 2*t^((1:ℝ)/8)) :
    t^((5:ℝ)/6) * Real.log (2*t) * L ≤ 2 * logK * t^((47:ℝ)/48) := by
  have ht0 : 0 < t := by linarith
  have hp : 0 < logK := by unfold logK; positivity
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (log_le t ht0.le) (by positivity)) hL
    hl (by positivity)).trans
  have he : t^((47:ℝ)/48) = t^((1:ℝ)/8) * t^((5:ℝ)/6) * t^((1:ℝ)/48) := by
    rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]
    norm_num
  rw [he]
  exact le_of_eq (by ring)

lemma third_term {t L C : ℝ} (ht : 1 ≤ t) (hC : 0 ≤ C) (hL : L ≤ 2*t^((1:ℝ)/8)) :
    C * Real.sqrt t * L ≤ 2 * C * t^((47:ℝ)/48) := by
  have ht0 : 0 < t := by linarith
  rw [Real.sqrt_eq_rpow]
  apply (mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ C * t^((1:ℝ)/2))).trans
  calc
    _ = 2*C*(t^((1:ℝ)/2)*t^((1:ℝ)/8)) := by ring
    _ ≤ _ := by
      rw [← Real.rpow_add ht0]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht (by norm_num))
        (by positivity)

/-- A single threshold works uniformly in x and t. -/
theorem large_cutoff (K : ℝ) :
    ∀ᶠ q : ℕ in atTop, ∀ x : ℕ, q ≤ x^3 → ∀ t : ℕ, (1 + Real.log x)^8 ≤ (t:ℝ)+1 →
      1 ≤ (x:ℝ) ∧ 1 ≤ (t:ℝ) ∧ K * (t:ℝ)^((47:ℝ)/48) ≤ t := by
  have he := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/48)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop K
  obtain ⟨T,hT⟩ := eventually_atTop.1 he
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop
      ((T:ℝ)+1))
  filter_upwards [eventually_ge_atTop ((N+1)^3)] with q hq
  intro x hx t ht
  have hx' : N+1 ≤ x := by
    by_contra! hh
    exact (not_lt.mpr (hq.trans hx)) (Nat.pow_lt_pow_left hh (by norm_num))
  have hx1 : 1 ≤ (x:ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
  have hl : (T:ℝ)+1 ≤ Real.log x := hN _ (by omega)
  have hp : 1 + Real.log x ≤ (1 + Real.log x)^8 :=
    le_self_pow₀ (by linarith [Real.log_nonneg hx1]) (by norm_num)
  have ht1 : 1 ≤ (t:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) T]
  have ht2 : T ≤ t := by exact_mod_cast (show (T:ℝ) ≤ t by linarith)
  have hK : K ≤ (t:ℝ)^((1:ℝ)/48) := hT _ ht2
  refine ⟨hx1,ht1,(mul_le_mul_of_nonneg_right hK (by positivity)).trans ?_⟩
  rw [← Real.rpow_add (by linarith : 0 < (t:ℝ))]
  norm_num

end GreenAnalytic
end

open GreenAnalytic Filter
theorem OMA.solution : OMA.R_mo_504128_c2_R1_H1_R1.H4 := by
  intro A C hA hC m k hm
  let : NeZero m := ⟨hm.ne'⟩
  let K := (k:ℝ) * (2 * A * scaleK m + 2 * logK) + 2 * C
  filter_upwards [eventually_gt_atTop m, large_cutoff K] with q hq hk
  intro x hx t hb
  let : NeZero q := ⟨(hm.trans hq).ne'⟩
  obtain ⟨hx1,ht1,htop⟩ := hk x hx t hb
  let L := 1 + Real.log (x:ℝ)
  have hL : 0 ≤ L := add_nonneg (by norm_num) (Real.log_nonneg hx1)
  have hl := small_log hx1 ht1 hb
  have ha := first_term hA ht1 hL hl (scale_le (m := m) hx1 hx)
  have hbb := second_term ht1 hL hl
  have hc := third_term ht1 hC hl
  refine ⟨ht1, le_trans ?_ htop⟩
  rw [add_mul,mul_assoc,add_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_left (add_le_add ha hbb) (Nat.cast_nonneg _)) hc).trans
  unfold K
  exact le_of_eq (by ring)
