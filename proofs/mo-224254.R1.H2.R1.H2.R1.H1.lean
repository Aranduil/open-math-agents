import OMAReductions.R_mo_224254_R1_H2_R1_H2_R1

-- Credit: @sturdy4days
-- Step of @walterreade's reduction https://lefttosolve.com/r/163706
-- Original question https://mathoverflow.net/questions/224254

-- The original proof by @sturdy4days gives both signs for 100 < n ≤ 5,000,000.
-- See also desk notes 3364402 and 3364605.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/791711bf9fcb9689c74f6e940ec01e6fe01fa765/proofs/mo-224254.R1.H2.R1.H2.R1.H1.lean

open OMA.S_mo_224254 MeasureTheory

-- Product comparison adapted from @vavo in PR 358927. The upper sign also needs nonnegativity.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/04d951223bb1e472b502afb2eac436492e5e9659/proofs/mo-224254.R1.H2.R1.H1.lean#L7-L20 (via LTS Wiki)
private lemma const_bounds : 0 ≤ twinConst ∧ twinConst ≤ 1 := by
  let f := fun p : {p : ℕ // p.Prime ∧ 3 ≤ p} => (1 - 1 / ((p : ℝ) - 1) ^ 2)
  have pos (p : {p : ℕ // p.Prime ∧ 3 ≤ p}) : 0 ≤ f p := by
    have hp : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.property.2
    have hsq : 1 ≤ ((p : ℝ) - 1)^2 := by nlinarith
    exact sub_nonneg.mpr (div_le_self (by norm_num) hsq)
  refine ⟨tprod_nonneg pos, ?_⟩
  change ∏' p, f p ≤ 1
  by_cases h : Multipliable f
  · apply le_of_tendsto' h.hasProd
    intro s
    exact (Finset.prod_le_prod (fun p _ => pos p)
      (fun p _ => show f p ≤ (1 : ℝ) from sub_le_self _ (by positivity))).trans
      (by simp)
  · rw [tprod_eq_one_of_not_multipliable h]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/04d951223bb1e472b502afb2eac436492e5e9659/proofs/mo-224254.R1.H2.R1.H1.lean#L22-L41 (via LTS Wiki)
private lemma piece (a b c : ℝ) (ha : 2 ≤ a) (hab : a ≤ b)
    (hc : 1 / Real.log a ^ 2 ≤ c) :
    IntervalIntegrable (fun x => 1 / Real.log x ^ 2) volume a b ∧
    (∫ x in a..b, 1 / Real.log x ^ 2) ≤ (b-a)*c := by
  have pos : 0 < Real.log a := Real.log_pos (by linarith)
  have mono (x : ℝ) (hx : x ∈ Set.Icc a b) : Real.log a ≤ Real.log x :=
    Real.log_le_log (by linarith) hx.1
  have hi : IntervalIntegrable (fun x => 1 / Real.log x ^ 2) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    refine continuousOn_const.div ((continuousOn_id.log ?_).pow 2) ?_
    · intro x hx
      exact ne_of_gt (show 0 < x by linarith [hx.1])
    · intro x hx
      exact pow_ne_zero _ (pos.trans_le (mono x hx)).ne'
  refine ⟨hi, ?_⟩
  have h := intervalIntegral.integral_mono_on hab hi
    (intervalIntegrable_const (c := c)) (fun x hx =>
      (one_div_le_one_div_of_le (pow_pos pos 2)
        (pow_le_pow_left₀ pos.le (mono x hx) 2)).trans hc)
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using h

private lemma log_lower (n : ℝ) (k : ℕ) (hk : 2^k ≤ n) :
    k * (11/16 : ℝ) ≤ Real.log n := by
  have h := Real.log_le_log (by positivity) hk
  rw [Real.log_pow] at h
  exact le_trans (mul_le_mul_of_nonneg_left
    (by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg k)) h

private lemma prediction_le (n : ℝ) (hn : 8 ≤ n) :
    2 * twinConst * (∫ x in (2:ℝ)..n, 1 / Real.log x ^ 2) ≤ 32 + n / 2 := by
  have hI : 0 ≤ ∫ x in (2:ℝ)..n, 1 / Real.log x ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) (fun x _ => by positivity)
  have h := mul_le_mul_of_nonneg_right const_bounds.2 hI
  have l8 := log_lower 8 3 (by norm_num)
  norm_num at l8
  obtain ⟨i, f⟩ := piece 2 8 3 (by norm_num) (by norm_num)
    (by apply (div_le_iff₀ (by positivity)).mpr; nlinarith [Real.log_two_gt_d9])
  obtain ⟨j, g⟩ := piece 8 n (1/4) (by norm_num) hn
    (by apply (div_le_iff₀ (by positivity)).mpr; nlinarith)
  have eq := intervalIntegral.integral_add_adjacent_intervals i j
  linarith

theorem OMA.solution : OMA.R_mo_224254_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi
  have hlo : (400 : ℝ) < n := by exact_mod_cast lo
  have hhi : (n : ℝ) ≤ 800 := by exact_mod_cast hi
  -- On this interval the prediction is at most 432 and the allowance is at least 605.
  have pred := prediction_le n (by linarith)
  have hl := log_lower ((n : ℝ) + 2) 8 (by norm_num; linarith)
  have hr : 20 ≤ Real.sqrt ((n : ℝ) + 2) := Real.le_sqrt_of_sq_le (by linarith)
  have cost := mul_le_mul (pow_le_pow_left₀ (by positivity) hl 2) hr
    (by norm_num) (sq_nonneg _)
  norm_num at cost
  linarith [Nat.cast_nonneg (α := ℝ) (pi2 n)]
