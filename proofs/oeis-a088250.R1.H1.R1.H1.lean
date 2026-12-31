import OMAReductions.R_oeis_a088250_R1_H1_R1

-- Step oeis-a088250.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a088250.R1.H1.R1
-- Credit: @BeckettKaplinski
-- H1 := ∀ n D : ℕ, 0 < D → ∀ b : ℝ, 2 < b →     ∀ᶠ t : ℕ in atTop,       (∑ m ∈ Ioc (4^t) (4^(t+1)) with           ¬ (∀ r ∈ Icc 1 n, Nat.Prime (r*(D*m)+1)),         ∏ r ∈ Icc 1 n, ArithmeticFunction.vonMangoldt (r*(D*m)+1)) < b^t

-- Credit: @kumagi for weight_bound, height and geometric_margin.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3ebc4396f6216bf9b448895f901e1daf9529c11b/reductions/oeis-a088250.R1.H1.R1.lean#L109-L184
open Filter
open OMA.R_oeis_a088250_R1_H1_R1 (weight_bound height geometric_margin)

theorem OMA.solution : OMA.R_oeis_a088250_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a088250_R1_H1_R1.H1
  intro n D hd b hb
  let c := 4*n*D+1
  have hc : 4*n*D+1 ≤ 4^c := (Nat.lt_pow_self (by decide : 1 < 4) (n := c)).le
  have gap := geometric_margin (n+2) 2 b 2 (by norm_num) hb (by norm_num) hb
  -- Eventually one extra factor of t absorbs the entire fixed cost of shifting.
  filter_upwards [eventually_ge_atTop c, eventually_ge_atTop (n*2^c), gap] with t htc hsize hgap
  have ht : ((t+c : ℕ) : ℝ) ≤ 2*(t:ℝ) := by exact_mod_cast (by omega : t+c ≤ 2*t)
  have hn : (n:ℝ)*2^c ≤ (t:ℝ) := by exact_mod_cast hsize
  have bound : (n:ℝ) * (2^(t+c) * (2*((t+c:ℕ):ℝ))) * (4*((t+c:ℕ):ℝ))^n ≤
      (2:ℝ)^t * (8*(t:ℝ))^(n+2) := by
    calc
      _ = (2:ℝ)^t * ((n:ℝ)*2^c * (2*((t+c:ℕ):ℝ)) * (4*((t+c:ℕ):ℝ))^n) := by
        rw [pow_add]; ring
      _ ≤ (2:ℝ)^t * ((8*(t:ℝ)) * (8*t) * (8*t)^n) := by
        have h₁ : (n:ℝ)*2^c ≤ 8*t := by linarith [Nat.cast_nonneg (α := ℝ) t]
        have h₂ : 2*((t+c:ℕ):ℝ) ≤ 8*t := by linarith [Nat.cast_nonneg (α := ℝ) t]
        have h₃ : 4*((t+c:ℕ):ℝ) ≤ 8*t := by linarith
        exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul h₁ h₂ (by positivity)
          (by positivity)) (pow_le_pow_left₀ (by positivity) h₃ n) (by positivity)
          (by positivity)) (by positivity)
      _ = _ := by ring
  have e := (weight_bound n D t (t+c) hd (height n D t c hc)).trans bound
  have stronger := lt_of_le_of_lt (add_le_add e (le_refl ((2:ℝ)^t))) hgap
  exact lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) stronger
