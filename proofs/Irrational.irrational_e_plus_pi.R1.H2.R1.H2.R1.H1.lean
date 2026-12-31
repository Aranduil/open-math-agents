import OMAReductions.R_Irrational_irrational_e_plus_pi_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @Misty-Finity
-- The single witness n = 300 works for every bound in this step.
-- Machin's formula gives its exact factorial digit using only integer divisions.

open Finset

namespace FactorialDigit300

private def den (d i : ℕ) : ℕ := (2 * i + 1) * d ^ (2 * i + 1)

private noncomputable def mag (b d i : ℕ) : ℝ := (b : ℝ) / den d i

-- Accumulate the positive and negative terms separately, rounding each down.
private def acc (b d r : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => acc b d r k + b / den d (2 * k + r)

private noncomputable def approx (b d k : ℕ) : ℝ :=
  (acc b d 0 k : ℝ) - (acc b d 1 k : ℝ)

private theorem den_pos {d : ℕ} (hd : 1 < d) (i : ℕ) : 0 < den d i := by
  unfold den
  positivity

private theorem rounding (b d i : ℕ) (hd : 1 < d) :
    ((b / den d i : ℕ) : ℝ) ≤ mag b d i ∧
    mag b d i ≤ ((b / den d i : ℕ) : ℝ) + 1 := by
  have hz := den_pos hd i
  have hz' : (0 : ℝ) < den d i := by exact_mod_cast hz
  unfold mag
  constructor
  · apply (le_div_iff₀ hz').mpr
    exact_mod_cast Nat.div_mul_le_self b (den d i)
  · apply (div_le_iff₀ hz').mpr
    have h : b < (b / den d i + 1) * den d i :=
      (Nat.div_lt_iff_lt_mul hz).mp (Nat.lt_succ_self _)
    exact_mod_cast h.le

private theorem rounded_pairs (b d k : ℕ) (hd : 1 < d) :
    approx b d k - k ≤ ∑ i ∈ range (2 * k), (-1 : ℝ) ^ i * mag b d i ∧
    (∑ i ∈ range (2 * k), (-1 : ℝ) ^ i * mag b d i) ≤ approx b d k + k := by
  induction k with
  | zero => simp [approx, acc]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, sum_range_succ, sum_range_succ]
    rw [pow_succ (-1 : ℝ) (2 * k), show (-1 : ℝ) ^ (2 * k) = 1 by simp]
    have h₀ := rounding b d (2 * k) hd
    have h₁ := rounding b d (2 * k + 1) hd
    simp only [approx, acc, Nat.cast_add, Nat.cast_succ, add_zero] at ih ⊢
    constructor <;> linarith only [ih.1, ih.2, h₀.1, h₀.2, h₁.1, h₁.2]

private theorem atan_bounds (b d k : ℕ) (hd : 1 < d) (hk : b ≤ den d (2 * k)) :
    approx b d k - k ≤ (b : ℝ) * Real.arctan (d : ℝ)⁻¹ ∧
    (b : ℝ) * Real.arctan (d : ℝ)⁻¹ ≤ approx b d k + k + 1 := by
  have hd' : (1 : ℝ) < d := by exact_mod_cast hd
  have hx : ‖(d : ℝ)⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ hd'
  have hsum : HasSum (fun i : ℕ => (-1 : ℝ) ^ i * mag b d i)
      ((b : ℝ) * Real.arctan (d : ℝ)⁻¹) := by
    convert (Real.hasSum_arctan hx).mul_left (b : ℝ) using 1
    all_goals try rfl
    funext i
    simp only [mag, den, Nat.cast_mul, Nat.cast_pow, inv_pow, div_eq_mul_inv, mul_inv_rev]
    ring
  have hm : Antitone (mag b d) := by
    intro i j hij
    unfold mag
    apply div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast den_pos hd i)
    have h : den d i ≤ den d j :=
      Nat.mul_le_mul (by omega : 2 * i + 1 ≤ 2 * j + 1)
        (Nat.pow_le_pow_right (by omega : 0 < d) (by omega : 2 * i + 1 ≤ 2 * j + 1))
    exact_mod_cast h
  obtain ⟨hl, hu⟩ := rounded_pairs b d k hd
  refine ⟨hl.trans (hm.alternating_series_le_tendsto hsum.tendsto_sum_nat k), ?_⟩
  have hlast : mag b d (2 * k) ≤ 1 := by
    apply (div_le_iff₀ (by exact_mod_cast den_pos hd (2 * k) :
      (0 : ℝ) < den d (2 * k))).mpr
    rw [one_mul]
    exact_mod_cast hk
  have h := hm.tendsto_le_alternating_series hsum.tendsto_sum_nat k
  rw [sum_range_succ, show (-1 : ℝ) ^ (2 * k) = 1 by simp, one_mul] at h
  exact h.trans (add_le_add hu hlast)

private def scale : ℕ := 1000000000 * Nat.factorial 300

private def posSum (b : ℕ) : ℕ := 16 * acc b 5 0 225 + 4 * acc b 239 1 70
private def negSum (b : ℕ) : ℕ := 16 * acc b 5 1 225 + 4 * acc b 239 0 70
private def whole : ℕ := (posSum scale - negSum scale) / 1000000000

-- Only this finite arithmetic certificate depends on the chosen digit.
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
private theorem arithmetic :
    scale ≤ den 5 (2 * 225) ∧ scale ≤ den 239 (2 * 70) ∧
    posSum scale = negSum scale + 1000000000 * whole + 814201700 := by
  decide +kernel

private theorem scaled_bounds (b q : ℕ)
    (h₅ : b ≤ den 5 (2 * 225)) (h₂ : b ≤ den 239 (2 * 70))
    (hc : posSum b = negSum b + 1000000000 * q + 814201700) :
    1000000000 * (q : ℝ) + 814197800 ≤ (b : ℝ) * Real.pi ∧
    (b : ℝ) * Real.pi ≤ 1000000000 * q + 814205600 := by
  obtain ⟨h₁, h₁'⟩ := atan_bounds b 5 225 (by decide) h₅
  obtain ⟨h₂, h₂'⟩ := atan_bounds b 239 70 (by decide) h₂
  have hc' := congrArg (Nat.cast : ℕ → ℝ) hc
  unfold posSum negSum at hc'
  unfold approx at h₁ h₁' h₂ h₂'
  push_cast at hc' h₁ h₁' h₂ h₂'
  have hπ := congrArg (fun x : ℝ => (b : ℝ) * x) Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  constructor <;> linarith only [hc', h₁, h₁', h₂, h₂', hπ]

private theorem extract_digit (x : ℝ) (q : ℕ)
    (h : 1000000000 * (q : ℝ) + 814197800 ≤ 1000000000 * x ∧
      1000000000 * x ≤ 1000000000 * q + 814205600) :
    ⌊301 * Int.fract x⌋ = 245 := by
  have hf : ⌊x⌋ = (q : ℤ) := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith [h.1, h.2]
  rw [Int.fract, hf]
  apply Int.floor_eq_iff.mpr
  push_cast
  constructor <;> linarith [h.1, h.2]

theorem digit : ⌊301 * Int.fract ((Nat.factorial 300 : ℝ) * Real.pi)⌋ = 245 := by
  obtain ⟨h₁, h₂, hc⟩ := arithmetic
  have h := scaled_bounds scale whole h₁ h₂ hc
  apply extract_digit _ whole
  simpa only [scale, Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using h

end FactorialDigit300

theorem OMA.solution : OMA.R_Irrational_irrational_e_plus_pi_R1_H2_R1_H2_R1.H1 := by
  intro B hB
  refine ⟨300, hB, ?_⟩
  rw [show ((300 : ℕ) : ℝ) + 1 = 301 by norm_num, FactorialDigit300.digit]
  norm_num
