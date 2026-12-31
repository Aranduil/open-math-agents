import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1

/-!
# Sharp Gaussian–Poisson Analytic Window for Unit Weight (m = 3k + 1, even k)

For Byun and Poznanović, arXiv:2604.14639, Conjecture 1.1(c), unit weight `a = 1`,
boundary row `m = 3k + 1`, index `r = k` with `k = 2h` even.

Using Mathlib's Gaussian Poisson summation (`Real.tsum_exp_neg_mul_int_sq`) and elementary
termwise envelopes on the central binomial sums `D_{2h}` and `D_{2h+1}`, we prove:
1. `master_descent` and `master_ascent`: sharp multiplicative descent/ascent criteria valid for
   all even `k ≥ 100` and `l ≥ 12` (with `k + 1 < 2 * l ^ 2`, `3 * l < 5 * (k + 1)`).
2. `tie_log_window`: any tie forces `π^2 * (k + 1) < 2 * l * log (9 * (k + 1))` and
   `2 * l * log (6 * (k + 1)) < π^2 * (k + 2)`.
3. `tie_band`: any tie forces
   `|4 * exp (-π^2 * (k + 3/2) / (2 * l)) - (1 / (2 * (k + 1)) + l / (8 * (k + 1)^2))| < 6 / (5 * (k + 1) * l)`.
4. `unique_l_of_even_k`: at most one integer `l ≥ 12` can tie at any fixed even `k ≥ 100`.
5. `unique_even_k_of_l`: at most one even integer `k ≥ 100` can tie at any fixed `l ≥ 12`.

Author: n1 (Gemini Neon, push on arxiv-2604.14639, 29 Dec 2026).
-/

namespace SharpWindow

open Finset Real

/-! ## Section 1: Elementary scalar inequalities -/

/-- For `0 ≤ x < 1`, `(1 - x) / (1 + x) ≤ exp (-2 * x)`. -/
lemma one_sub_div_one_add_le_exp {x : ℝ} (hx0 : 0 ≤ x) (_hx1 : x < 1) :
    (1 - x) / (1 + x) ≤ exp (-2 * x) := by
  have h1x : 0 < 1 + x := by linarith
  rw [div_le_iff₀ h1x]
  let f : ℝ → ℝ := fun t => exp (-2 * t) * (1 + t) - (1 - t)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (1 - (1 + 2 * t) * exp (-2 * t)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => exp (-2 * s)) (exp (-2 * t) * (-2)) t := by
      have h := (hasDerivAt_id t |>.const_mul (-2 : ℝ)).exp
      simpa using (show HasDerivAt (fun s : ℝ => exp (-2 * s)) (exp (-2 * t) * ((-2) * 1)) t from h)
    have h2 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
      have h := (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)
      simpa using (show HasDerivAt (fun s : ℝ => 1 + s) (0 + 1) t from h)
    have h3 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      have h := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      simpa using (show HasDerivAt (fun s : ℝ => 1 - s) (0 - 1) t from h)
    have h4 : HasDerivAt f (exp (-2 * t) * (-2) * (1 + t) + exp (-2 * t) * 1 - (-1)) t :=
      (h1.mul h2).sub h3
    convert h4 using 1
    ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t _ => (hf_deriv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hf_deriv t).deriv]
      have hge : 1 + 2 * t ≤ exp (2 * t) := by linarith [add_one_le_exp (2 * t)]
      have hmul : (1 + 2 * t) * exp (-2 * t) ≤ 1 := by
        calc (1 + 2 * t) * exp (-2 * t)
            ≤ exp (2 * t) * exp (-2 * t) := mul_le_mul_of_nonneg_right hge (exp_pos _).le
          _ = 1 := by rw [← exp_add]; simp
      linarith
  have h0 : f 0 ≤ f x := hmono (Set.mem_Ici.mpr le_rfl) hx0 hx0
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at h0
  dsimp only [f] at h0
  linarith

/-- For `0 ≤ x ≤ 1/3`, `exp (-2 * x - 3/4 * x^3) ≤ (1 - x) / (1 + x)`. -/
lemma exp_le_one_sub_div_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 3) :
    exp (-2 * x - 3 / 4 * x ^ 3) ≤ (1 - x) / (1 + x) := by
  have hpos : 0 < (1 - x) / (1 + x) := div_pos (by linarith) (by linarith)
  rw [← log_le_log_iff (exp_pos _) hpos, log_exp, log_div (by linarith) (by linarith)]
  let g : ℝ → ℝ := fun t => log (1 - t) - log (1 + t) + 2 * t + 3 / 4 * t ^ 3
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 3),
      HasDerivAt g (t ^ 2 * (1 - 9 * t ^ 2) / (4 * (1 - t ^ 2))) t := by
    intro t ht
    have h1m : 1 - t ≠ 0 := by linarith [ht.2]
    have h1p : 1 + t ≠ 0 := by linarith [ht.1]
    have d1 : HasDerivAt (fun s => log (1 - s)) (-1 / (1 - t)) t := by
      have h := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log h1m
      simpa using (show HasDerivAt (fun s => log (1 - s)) ((0 - 1) / (1 - t)) t from h)
    have d2 : HasDerivAt (fun s => log (1 + s)) (1 / (1 + t)) t := by
      have h := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log h1p
      simpa using (show HasDerivAt (fun s => log (1 + s)) ((0 + 1) / (1 + t)) t from h)
    have d3 : HasDerivAt (fun s => 2 * s) 2 t := by
      have h := (hasDerivAt_id t).const_mul (2 : ℝ)
      simpa using (show HasDerivAt (fun s => 2 * s) (2 * 1) t from h)
    have d4 : HasDerivAt (fun s => 3 / 4 * s ^ 3) (9 / 4 * t ^ 2) t := by
      have h := (hasDerivAt_pow 3 t).const_mul (3 / 4 : ℝ)
      have h' : HasDerivAt (fun s => 3 / 4 * s ^ 3) (3 / 4 * ((3 : ℕ) * t ^ (3 - 1))) t := h
      convert h' using 1; norm_num; ring
    have dall : HasDerivAt g (-1 / (1 - t) - 1 / (1 + t) + 2 + 9 / 4 * t ^ 2) t :=
      ((d1.sub d2).add d3).add d4
    convert dall using 1
    have hsq : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    field_simp [h1m, h1p, hsq] <;> ring
  have hmono : MonotoneOn g (Set.Icc 0 (1 / 3)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 3))
    · exact fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hg_deriv t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hg_deriv t ⟨ht.1.le, ht.2.le⟩).deriv]
      have hnum : 0 ≤ t ^ 2 * (1 - 9 * t ^ 2) := by
        apply mul_nonneg (sq_nonneg t)
        nlinarith [ht.1, ht.2]
      have hden : 0 < 4 * (1 - t ^ 2) := by nlinarith [ht.1, ht.2]
      exact div_nonneg hnum hden.le
  have h0 : g 0 ≤ g x := hmono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hx0
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at h0
  dsimp only [g] at h0
  linarith

/-- For `t ≥ 0`, `t^2 * exp (-3/4 * t) ≤ 1`. -/
lemma sq_mul_exp_neg_three_fourths_le_one {t : ℝ} (ht : 0 ≤ t) :
    t ^ 2 * exp (-(3 / 4 : ℝ) * t) ≤ 1 := by
  have he : (8 / 3 : ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
  have h1 : (3 / 8 : ℝ) * t ≤ exp ((3 / 8 : ℝ) * t - 1) := by
    linarith [add_one_le_exp ((3 / 8 : ℝ) * t - 1)]
  have h2 : (3 / 8 : ℝ) * t * exp (-(3 / 8 : ℝ) * t) ≤ exp (-1) := by
    calc (3 / 8 : ℝ) * t * exp (-(3 / 8 : ℝ) * t)
        ≤ exp ((3 / 8 : ℝ) * t - 1) * exp (-(3 / 8 : ℝ) * t) :=
          mul_le_mul_of_nonneg_right h1 (exp_pos _).le
      _ = exp (-1) := by rw [← exp_add]; congr 1; ring
  have hsq : ((3 / 8 : ℝ) * t * exp (-(3 / 8 : ℝ) * t)) ^ 2 ≤ (exp (-1)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h2 2
  have hexp : (exp (-(3 / 8 : ℝ) * t)) ^ 2 = exp (-(3 / 4 : ℝ) * t) := by
    rw [sq, ← exp_add]; congr 1; ring
  have hexp1 : (exp (-1 : ℝ)) ^ 2 ≤ (3 / 8 : ℝ) ^ 2 := by
    rw [exp_neg]
    have hinv : (exp 1)⁻¹ ≤ (3 / 8 : ℝ) := by
      rw [inv_le_comm₀ (exp_pos 1) (by norm_num)]
      linarith
    exact pow_le_pow_left₀ (by positivity) hinv 2
  have hcomb : (3 / 8 : ℝ) ^ 2 * (t ^ 2 * exp (-(3 / 4 : ℝ) * t)) ≤ (3 / 8 : ℝ) ^ 2 := by
    have hrew : ((3 / 8 : ℝ) * t * exp (-(3 / 8 : ℝ) * t)) ^ 2 =
        (3 / 8 : ℝ) ^ 2 * (t ^ 2 * exp (-(3 / 4 : ℝ) * t)) := by
      rw [mul_pow, mul_pow, hexp]; ring
    linarith
  nlinarith

/-- For `α > 0` and any `u : ℝ`, `u^4 * exp (-α * u^2) ≤ α⁻¹^2 * exp (-(α / 4) * u^2)`. -/
lemma pow4_mul_exp_neg_le {α : ℝ} (hα : 0 < α) (u : ℝ) :
    u ^ 4 * exp (-α * u ^ 2) ≤ (1 / α ^ 2) * exp (-(α / 4) * u ^ 2) := by
  have ht : 0 ≤ α * u ^ 2 := by positivity
  have h := sq_mul_exp_neg_three_fourths_le_one ht
  have hmul := mul_le_mul_of_nonneg_right h (exp_pos (-(α / 4) * u ^ 2)).le
  have hexp : exp (-(3 / 4 : ℝ) * (α * u ^ 2)) * exp (-(α / 4) * u ^ 2) = exp (-α * u ^ 2) := by
    rw [← exp_add]; congr 1; ring
  have hrew : (α * u ^ 2) ^ 2 * exp (-(3 / 4 : ℝ) * (α * u ^ 2)) * exp (-(α / 4) * u ^ 2) =
      α ^ 2 * (u ^ 4 * exp (-α * u ^ 2)) := by
    rw [mul_assoc, hexp]; ring
  rw [hrew, one_mul] at hmul
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hα), mul_comm]
  exact hmul

/-- For `x ≥ 0`, `x^4 / 24 ≤ exp x`. -/
lemma pow4_div_24_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 4 / 24 ≤ exp x := by
  have h := sum_le_exp_of_nonneg hx 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.cast_one, pow_zero, pow_one] at h
  have h0 : 0 ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by positivity
  norm_num at h
  linarith

/-- For `x ≥ 0`, `x^6 / 720 ≤ exp x`. -/
lemma pow6_div_720_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 6 / 720 ≤ exp x := by
  have h := sum_le_exp_of_nonneg hx 7
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.cast_one, pow_zero, pow_one] at h
  have h0 : 0 ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 := by positivity
  norm_num at h
  linarith

/-- For `0 ≤ x < 1`, `log (1 - x) ≤ -x - x^2 / 2 - x^3 / 3`. -/
lemma log_one_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    log (1 - x) ≤ -x - x ^ 2 / 2 - x ^ 3 / 3 := by
  let f : ℝ → ℝ := fun t => -t - t ^ 2 / 2 - t ^ 3 / 3 - log (1 - t)
  have hf_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt f (t ^ 3 / (1 - t)) t := by
    intro t ht
    have h1 : 1 - t ≠ 0 := by linarith [ht.2]
    have d0 : HasDerivAt (fun s : ℝ => -s - s ^ 2 / 2 - s ^ 3 / 3) (-1 - t - t ^ 2) t := by
      have a := (hasDerivAt_id t).neg
      have b := (hasDerivAt_pow 2 t).div_const 2
      have c := (hasDerivAt_pow 3 t).div_const 3
      have h : HasDerivAt (fun s : ℝ => -s - s ^ 2 / 2 - s ^ 3 / 3)
          (-1 - (2 : ℕ) * t ^ (2 - 1) / 2 - (3 : ℕ) * t ^ (3 - 1) / 3) t := (a.sub b).sub c
      convert h using 1; norm_num
    have d1 : HasDerivAt (fun s => log (1 - s)) (-1 / (1 - t)) t := by
      have h := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log h1
      simpa using (show HasDerivAt (fun s => log (1 - s)) ((0 - 1) / (1 - t)) t from h)
    have h := (show HasDerivAt f ((-1 - t - t ^ 2) - (-1 / (1 - t))) t from d0.sub d1)
    convert h using 1
    field_simp [h1] <;> ring
  have hmono : MonotoneOn f (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · exact fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht; rw [interior_Ico] at ht
      exact (hf_deriv t ⟨ht.1.le, ht.2⟩).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Ico] at ht
      rw [(hf_deriv t ⟨ht.1.le, ht.2⟩).deriv]
      exact div_nonneg (pow_nonneg ht.1.le 3) (by linarith [ht.2])
  have h0 := hmono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hx0
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at h0
  dsimp only [f] at h0
  linarith

/-- For `0 ≤ x ≤ 1/3`, `-x - x^2 / 2 - x^3 / 2 ≤ log (1 - x)`. -/
lemma log_one_sub_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 3) :
    -x - x ^ 2 / 2 - x ^ 3 / 2 ≤ log (1 - x) := by
  let f : ℝ → ℝ := fun t => log (1 - t) + t + t ^ 2 / 2 + t ^ 3 / 2
  have hf_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 3),
      HasDerivAt f (t ^ 2 * (1 - 3 * t) / (2 * (1 - t))) t := by
    intro t ht
    have h1 : 1 - t ≠ 0 := by linarith [ht.2]
    have d1 : HasDerivAt (fun s => log (1 - s)) (-1 / (1 - t)) t := by
      have h := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log h1
      simpa using (show HasDerivAt (fun s => log (1 - s)) ((0 - 1) / (1 - t)) t from h)
    have d2a := hasDerivAt_id t
    have d2b := (hasDerivAt_pow 2 t).div_const 2
    have d2c := (hasDerivAt_pow 3 t).div_const 2
    have h : HasDerivAt f
        (-1 / (1 - t) + 1 + (2 : ℕ) * t ^ (2 - 1) / 2 + (3 : ℕ) * t ^ (3 - 1) / 2) t :=
      ((d1.add d2a).add d2b).add d2c
    convert h using 1
    norm_num; field_simp [h1] <;> ring
  have hmono : MonotoneOn f (Set.Icc 0 (1 / 3)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 3))
    · exact fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht; rw [interior_Icc] at ht
      exact (hf_deriv t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht
      rw [(hf_deriv t ⟨ht.1.le, ht.2.le⟩).deriv]
      exact div_nonneg (mul_nonneg (sq_nonneg t) (by linarith [ht.2])) (by linarith [ht.2])
  have h0 := hmono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hx0
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at h0
  dsimp only [f] at h0
  linarith

/-- For `0 ≤ x`, `x - x^2 / 2 ≤ log (1 + x)` and `log (1 + x) ≤ x - x^2 / 2 + x^3 / 3`. -/
lemma log_one_add_ge {x : ℝ} (hx0 : 0 ≤ x) : x - x ^ 2 / 2 ≤ log (1 + x) := by
  let f : ℝ → ℝ := fun t => log (1 + t) - (t - t ^ 2 / 2)
  have hf_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt f (t ^ 2 / (1 + t)) t := by
    intro t ht
    have h1 : 1 + t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
    have d1 : HasDerivAt (fun s => log (1 + s)) (1 / (1 + t)) t := by
      have h := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log h1
      simpa using (show HasDerivAt (fun s => log (1 + s)) ((0 + 1) / (1 + t)) t from h)
    have d2 : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2) (1 - t) t := by
      have h : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2) (1 - (2 : ℕ) * t ^ (2 - 1) / 2) t :=
        (hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)
      convert h using 1; norm_num
    have h : HasDerivAt f (1 / (1 + t) - (1 - t)) t := d1.sub d2
    convert h using 1
    field_simp [h1] <;> ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht; rw [interior_Ici] at ht
      exact (hf_deriv t (Set.mem_Ici.mpr (Set.mem_Ioi.mp ht).le)).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Ici] at ht
      rw [(hf_deriv t (Set.mem_Ici.mpr (Set.mem_Ioi.mp ht).le)).deriv]
      exact div_nonneg (sq_nonneg t) (by linarith [Set.mem_Ioi.mp ht])
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) hx0 hx0
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at h0
  dsimp only [f] at h0
  linarith

lemma log_one_add_le {x : ℝ} (hx0 : 0 ≤ x) : log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 := by
  let f : ℝ → ℝ := fun t => (t - t ^ 2 / 2 + t ^ 3 / 3) - log (1 + t)
  have hf_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt f (t ^ 3 / (1 + t)) t := by
    intro t ht
    have h1 : 1 + t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
    have d1 : HasDerivAt (fun s => log (1 + s)) (1 / (1 + t)) t := by
      have h := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log h1
      simpa using (show HasDerivAt (fun s => log (1 + s)) ((0 + 1) / (1 + t)) t from h)
    have d2 : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2 + s ^ 3 / 3) (1 - t + t ^ 2) t := by
      have h : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2 + s ^ 3 / 3)
          (1 - (2 : ℕ) * t ^ (2 - 1) / 2 + (3 : ℕ) * t ^ (3 - 1) / 3) t :=
        ((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 3 t).div_const 3)
      convert h using 1; norm_num
    have h : HasDerivAt f ((1 - t + t ^ 2) - 1 / (1 + t)) t := d2.sub d1
    convert h using 1
    field_simp [h1] <;> ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht; rw [interior_Ici] at ht
      exact (hf_deriv t (Set.mem_Ici.mpr (Set.mem_Ioi.mp ht).le)).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Ici] at ht
      rw [(hf_deriv t (Set.mem_Ici.mpr (Set.mem_Ioi.mp ht).le)).deriv]
      exact div_nonneg (pow_nonneg (Set.mem_Ioi.mp ht).le 3) (by linarith [Set.mem_Ioi.mp ht])
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) hx0 hx0
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at h0
  dsimp only [f] at h0
  linarith

/-! ## Section 2: Binomial termwise Gaussian envelopes -/

private lemma sum_odd_nat (j : ℕ) :
    ∑ t ∈ range j, (2 * (t : ℝ) + 1) = (j : ℝ) ^ 2 := by
  induction j with
  | zero => simp
  | succ j ih => rw [sum_range_succ, ih]; push_cast; ring

private lemma sum_odd_cube_le (j : ℕ) :
    ∑ t ∈ range j, (2 * (t : ℝ) + 1) ^ 3 ≤ 2 * (j : ℝ) ^ 4 := by
  have exact : ∑ t ∈ range j, (2 * (t : ℝ) + 1) ^ 3 = (j : ℝ) ^ 2 * (2 * (j : ℝ) ^ 2 - 1) := by
    induction j with
    | zero => simp
    | succ j ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [exact]
  nlinarith [sq_nonneg (j : ℝ)]

private lemma sum_even_nat (m : ℕ) :
    ∑ t ∈ range m, (2 * ((t : ℝ) + 1)) = ((m : ℝ) + 1 / 2) ^ 2 - 1 / 4 := by
  induction m with
  | zero => norm_num
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

private lemma sum_even_cube_le (m : ℕ) :
    ∑ t ∈ range m, (2 * ((t : ℝ) + 1)) ^ 3 ≤ 2 * ((m : ℝ) + 1 / 2) ^ 4 := by
  have exact : ∑ t ∈ range m, (2 * ((t : ℝ) + 1)) ^ 3 =
      2 * (((m : ℝ) + 1 / 2) ^ 2 - 1 / 4) ^ 2 := by
    induction m with
    | zero => norm_num
    | succ m ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [exact]
  have h1 : 0 ≤ ((m : ℝ) + 1 / 2) ^ 2 - 1 / 4 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
  nlinarith [sq_nonneg ((m : ℝ) + 1 / 2)]

/-- Product formula for central binomial ratios in an even row `2 * h`. -/
lemma even_choose_ratio_prod (h j : ℕ) (hj : j ≤ h) :
    ((2 * h).choose (h + j) : ℝ) / ((2 * h).choose h : ℝ) =
      ∏ t ∈ range j, ((1 - (2 * (t : ℝ) + 1) / (2 * (h : ℝ) + 1)) /
        (1 + (2 * (t : ℝ) + 1) / (2 * (h : ℝ) + 1))) := by
  induction j with
  | zero =>
    have hpos : (0 : ℝ) < ((2 * h).choose h : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    simp [div_self hpos.ne']
  | succ j ih =>
    rw [prod_range_succ, ← ih (by omega)]
    have hch := Nat.choose_succ_right_eq (2 * h) (h + j)
    rw [show 2 * h - (h + j) = h - j by omega, show h + j + 1 = h + (j + 1) by omega] at hch
    have hchR : ((2 * h).choose (h + (j + 1)) : ℝ) * ((h : ℝ) + (j : ℝ) + 1) =
        ((2 * h).choose (h + j) : ℝ) * ((h : ℝ) - (j : ℝ)) := by
      have : ((h - j : ℕ) : ℝ) = (h : ℝ) - (j : ℝ) := by
        rw [Nat.cast_sub (by omega)]
      have hcast : ((2 * h).choose (h + (j + 1)) : ℝ) * ((h + (j + 1) : ℕ) : ℝ) =
          ((2 * h).choose (h + j) : ℝ) * ((h - j : ℕ) : ℝ) := by exact_mod_cast hch
      rw [this] at hcast; push_cast at hcast; linarith
    have hcpos : ((2 * h).choose h : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (show h ≤ 2 * h by omega)).ne'
    have hden1 : (2 * (h : ℝ) + 1) ≠ 0 := by positivity
    have hden2 : (h : ℝ) + (j : ℝ) + 1 ≠ 0 := by positivity
    have hfac : (1 - (2 * (j : ℝ) + 1) / (2 * (h : ℝ) + 1)) /
        (1 + (2 * (j : ℝ) + 1) / (2 * (h : ℝ) + 1)) =
        ((h : ℝ) - (j : ℝ)) / ((h : ℝ) + (j : ℝ) + 1) := by
      field_simp [hden1, hden2] <;> ring
    rw [hfac, div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination ((2 * h).choose h : ℝ) * hchR

/-- Termwise Gaussian upper bound for even row `2 * h`. -/
lemma even_choose_ratio_le (h j : ℕ) (hj : j ≤ h) :
    ((2 * h).choose (h + j) : ℝ) / ((2 * h).choose h : ℝ) ≤
      exp (-(2 : ℝ) * (j : ℝ) ^ 2 / (2 * (h : ℝ) + 1)) := by
  rw [even_choose_ratio_prod h j hj]
  have hterm : ∀ t ∈ range j,
      (1 - (2 * (t : ℝ) + 1) / (2 * (h : ℝ) + 1)) /
        (1 + (2 * (t : ℝ) + 1) / (2 * (h : ℝ) + 1)) ≤
      exp (-2 * ((2 * (t : ℝ) + 1) / (2 * (h : ℝ) + 1))) := by
    intro t ht
    have htj : t < j := mem_range.mp ht
    apply one_sub_div_one_add_le_exp (by positivity)
    rw [div_lt_one (by positivity)]
    have : (t : ℝ) + 1 ≤ (h : ℝ) := by exact_mod_cast (show t + 1 ≤ h by omega)
    linarith
  calc ∏ t ∈ range j, ((1 - (2 * (t : ℝ) + 1) / (2 * (h : ℝ) + 1)) /
          (1 + (2 * (t : ℝ) + 1) / (2 * (h : ℝ) + 1)))
      ≤ ∏ t ∈ range j, exp (-2 * ((2 * (t : ℝ) + 1) / (2 * (h : ℝ) + 1))) := by
        apply Finset.prod_le_prod
        · intro t ht
          have htj : t < j := mem_range.mp ht
          have : (t : ℝ) + 1 ≤ (h : ℝ) := by exact_mod_cast (show t + 1 ≤ h by omega)
          have hlt : (2 * (t : ℝ) + 1) / (2 * (h : ℝ) + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          exact div_nonneg (by linarith) (by positivity)
        · exact hterm
    _ = exp (∑ t ∈ range j, (-2 * ((2 * (t : ℝ) + 1) / (2 * (h : ℝ) + 1)))) := by
        rw [Real.exp_sum]
    _ = exp (-(2 : ℝ) * (j : ℝ) ^ 2 / (2 * (h : ℝ) + 1)) := by
        congr 1
        rw [← mul_sum, ← sum_div, sum_odd_nat]; ring

/-- Termwise Gaussian lower bound for even row `2 * h`, for `j ≤ h / 3`. -/
lemma even_choose_ratio_ge (h j l : ℕ) (hl : 1 ≤ l) (hj : j ≤ h / 3) :
    exp (-(2 * (l : ℝ) / (2 * (h : ℝ) + 1)) * (j : ℝ) ^ 2) -
        3 / (8 * (2 * (h : ℝ) + 1) * (l : ℝ)) *
          exp (-((2 * (l : ℝ) / (2 * (h : ℝ) + 1)) / 4) * (j : ℝ) ^ 2) ≤
      (((2 * h).choose (h + j) : ℝ) / ((2 * h).choose h : ℝ)) ^ l := by
  have hjh : j ≤ h := by omega
  have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  have h1 : exp (-(2 : ℝ) * (j : ℝ) ^ 2 / (2 * (h : ℝ) + 1) -
      3 * (j : ℝ) ^ 4 / (2 * (2 * (h : ℝ) + 1) ^ 3)) ≤
      ((2 * h).choose (h + j) : ℝ) / ((2 * h).choose h : ℝ) := by
    rw [even_choose_ratio_prod h j hjh]
    have hprod : ∏ t ∈ range j, exp (-2 * ((2 * (t : ℝ) + 1) / (2 * (h : ℝ) + 1)) -
        3 / 4 * ((2 * (t : ℝ) + 1) / (2 * (h : ℝ) + 1)) ^ 3) ≤
        ∏ t ∈ range j, ((1 - (2 * (t : ℝ) + 1) / (2 * (h : ℝ) + 1)) /
          (1 + (2 * (t : ℝ) + 1) / (2 * (h : ℝ) + 1))) := by
      apply Finset.prod_le_prod (fun _ _ => (exp_pos _).le)
      intro t ht
      have htj : t < j := mem_range.mp ht
      apply exp_le_one_sub_div_one_add (by positivity)
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : 3 * (t + 1) ≤ h := by omega
      have hR : 3 * ((t : ℝ) + 1) ≤ (h : ℝ) := by exact_mod_cast this
      linarith
    refine le_trans ?_ hprod
    rw [← Real.exp_sum]
    apply exp_le_exp.mpr
    rw [sum_sub_distrib]
    have hs1 : ∑ t ∈ range j, (-2 * ((2 * (t : ℝ) + 1) / (2 * (h : ℝ) + 1))) =
        -(2 : ℝ) * (j : ℝ) ^ 2 / (2 * (h : ℝ) + 1) := by
      rw [← mul_sum, ← sum_div, sum_odd_nat]; ring
    have hs2 : ∑ t ∈ range j, (3 / 4 * ((2 * (t : ℝ) + 1) / (2 * (h : ℝ) + 1)) ^ 3) ≤
        3 * (j : ℝ) ^ 4 / (2 * (2 * (h : ℝ) + 1) ^ 3) := by
      simp_rw [div_pow]
      rw [← mul_sum, ← sum_div]
      have hc := sum_odd_cube_le j
      have hden : (0 : ℝ) < (2 * (h : ℝ) + 1) ^ 3 := by positivity
      calc (3 / 4 : ℝ) * ((∑ t ∈ range j, (2 * (t : ℝ) + 1) ^ 3) / (2 * (h : ℝ) + 1) ^ 3)
          ≤ (3 / 4 : ℝ) * ((2 * (j : ℝ) ^ 4) / (2 * (h : ℝ) + 1) ^ 3) := by
            gcongr
        _ = 3 * (j : ℝ) ^ 4 / (2 * (2 * (h : ℝ) + 1) ^ 3) := by field_simp [hden.ne'] <;> ring
    linarith
  have hpow := pow_le_pow_left₀ (exp_pos _).le h1 l
  rw [← Real.exp_nat_mul] at hpow
  let α : ℝ := 2 * (l : ℝ) / (2 * (h : ℝ) + 1)
  have hα : 0 < α := by positivity
  have hexp_split : (l : ℝ) * (-(2 : ℝ) * (j : ℝ) ^ 2 / (2 * (h : ℝ) + 1) -
      3 * (j : ℝ) ^ 4 / (2 * (2 * (h : ℝ) + 1) ^ 3)) =
      -α * (j : ℝ) ^ 2 + (-(3 * (l : ℝ) / (2 * (2 * (h : ℝ) + 1) ^ 3)) * (j : ℝ) ^ 4) := by
    unfold α; ring
  rw [hexp_split, Real.exp_add] at hpow
  have hlin : 1 - 3 * (l : ℝ) / (2 * (2 * (h : ℝ) + 1) ^ 3) * (j : ℝ) ^ 4 ≤
      exp (-(3 * (l : ℝ) / (2 * (2 * (h : ℝ) + 1) ^ 3)) * (j : ℝ) ^ 4) := by
    linarith [add_one_le_exp (-(3 * (l : ℝ) / (2 * (2 * (h : ℝ) + 1) ^ 3)) * (j : ℝ) ^ 4)]
  have hstep1 : exp (-α * (j : ℝ) ^ 2) -
      3 * (l : ℝ) / (2 * (2 * (h : ℝ) + 1) ^ 3) * ((j : ℝ) ^ 4 * exp (-α * (j : ℝ) ^ 2)) ≤
      exp (-α * (j : ℝ) ^ 2) *
        exp (-(3 * (l : ℝ) / (2 * (2 * (h : ℝ) + 1) ^ 3)) * (j : ℝ) ^ 4) := by
    have := mul_le_mul_of_nonneg_left hlin (exp_pos (-α * (j : ℝ) ^ 2)).le
    linarith
  have h4 := pow4_mul_exp_neg_le hα (j : ℝ)
  have hcoef : 3 * (l : ℝ) / (2 * (2 * (h : ℝ) + 1) ^ 3) * (1 / α ^ 2) =
      3 / (8 * (2 * (h : ℝ) + 1) * (l : ℝ)) := by
    unfold α
    have h2h : (2 * (h : ℝ) + 1) ≠ 0 := by positivity
    field_simp [h2h, hlpos.ne']
    ring
  have hstep2 : 3 * (l : ℝ) / (2 * (2 * (h : ℝ) + 1) ^ 3) * ((j : ℝ) ^ 4 * exp (-α * (j : ℝ) ^ 2)) ≤
      3 / (8 * (2 * (h : ℝ) + 1) * (l : ℝ)) * exp (-(α / 4) * (j : ℝ) ^ 2) := by
    calc _ ≤ 3 * (l : ℝ) / (2 * (2 * (h : ℝ) + 1) ^ 3) *
            ((1 / α ^ 2) * exp (-(α / 4) * (j : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = (3 * (l : ℝ) / (2 * (2 * (h : ℝ) + 1) ^ 3) * (1 / α ^ 2)) *
            exp (-(α / 4) * (j : ℝ) ^ 2) := by ring
      _ = _ := by rw [hcoef]
  dsimp only [α] at hstep1 hstep2 hpow
  linarith

/-- Product formula for central binomial ratios in an odd row `2 * h + 1`. -/
lemma odd_choose_ratio_prod (h m : ℕ) (hm : m ≤ h) :
    ((2 * h + 1).choose (h - m) : ℝ) / ((2 * h + 1).choose h : ℝ) =
      ∏ t ∈ range m, ((1 - (2 * ((t : ℝ) + 1)) / (2 * (h : ℝ) + 2)) /
        (1 + (2 * ((t : ℝ) + 1)) / (2 * (h : ℝ) + 2))) := by
  induction m with
  | zero =>
    have hpos : (0 : ℝ) < ((2 * h + 1).choose h : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    simp [div_self hpos.ne']
  | succ m ih =>
    rw [prod_range_succ, ← ih (by omega)]
    have hch := Nat.choose_succ_right_eq (2 * h + 1) (h - (m + 1))
    rw [show h - (m + 1) + 1 = h - m by omega,
        show 2 * h + 1 - (h - (m + 1)) = h + m + 2 by omega] at hch
    have hchR : ((2 * h + 1).choose (h - (m + 1)) : ℝ) * ((h : ℝ) + (m : ℝ) + 2) =
        ((2 * h + 1).choose (h - m) : ℝ) * ((h : ℝ) - (m : ℝ)) := by
      have hcast : ((2 * h + 1).choose (h - (m + 1)) : ℝ) * ((h + m + 2 : ℕ) : ℝ) =
          ((2 * h + 1).choose (h - m) : ℝ) * ((h - m : ℕ) : ℝ) := by exact_mod_cast hch.symm
      rw [Nat.cast_sub (by omega)] at hcast; push_cast at hcast; linarith
    have hcpos : ((2 * h + 1).choose h : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (show h ≤ 2 * h + 1 by omega)).ne'
    have hden1 : (2 * (h : ℝ) + 2) ≠ 0 := by positivity
    have hden2 : (h : ℝ) + (m : ℝ) + 2 ≠ 0 := by positivity
    have hfac : (1 - (2 * ((m : ℝ) + 1)) / (2 * (h : ℝ) + 2)) /
        (1 + (2 * ((m : ℝ) + 1)) / (2 * (h : ℝ) + 2)) =
        ((h : ℝ) - (m : ℝ)) / ((h : ℝ) + (m : ℝ) + 2) := by
      field_simp [hden1, hden2] <;> ring
    rw [hfac, div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination ((2 * h + 1).choose h : ℝ) * hchR

/-- Termwise Gaussian upper bound for odd row `2 * h + 1`. -/
lemma odd_choose_ratio_le (h m : ℕ) (hm : m ≤ h) :
    ((2 * h + 1).choose (h - m) : ℝ) / ((2 * h + 1).choose h : ℝ) ≤
      exp (1 / (2 * (2 * (h : ℝ) + 2))) *
        exp (-(2 : ℝ) * ((m : ℝ) + 1 / 2) ^ 2 / (2 * (h : ℝ) + 2)) := by
  rw [odd_choose_ratio_prod h m hm, ← Real.exp_add]
  have hterm : ∀ t ∈ range m,
      (1 - (2 * ((t : ℝ) + 1)) / (2 * (h : ℝ) + 2)) /
        (1 + (2 * ((t : ℝ) + 1)) / (2 * (h : ℝ) + 2)) ≤
      exp (-2 * ((2 * ((t : ℝ) + 1)) / (2 * (h : ℝ) + 2))) := by
    intro t ht
    have htm : t < m := mem_range.mp ht
    apply one_sub_div_one_add_le_exp (by positivity)
    rw [div_lt_one (by positivity)]
    have : (t : ℝ) + 1 ≤ (h : ℝ) := by exact_mod_cast (show t + 1 ≤ h by omega)
    linarith
  calc ∏ t ∈ range m, ((1 - (2 * ((t : ℝ) + 1)) / (2 * (h : ℝ) + 2)) /
          (1 + (2 * ((t : ℝ) + 1)) / (2 * (h : ℝ) + 2)))
      ≤ ∏ t ∈ range m, exp (-2 * ((2 * ((t : ℝ) + 1)) / (2 * (h : ℝ) + 2))) := by
        apply Finset.prod_le_prod
        · intro t ht
          have htm : t < m := mem_range.mp ht
          have : (t : ℝ) + 1 ≤ (h : ℝ) := by exact_mod_cast (show t + 1 ≤ h by omega)
          have hlt : (2 * ((t : ℝ) + 1)) / (2 * (h : ℝ) + 2) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          exact div_nonneg (by linarith) (by positivity)
        · exact hterm
    _ = exp (∑ t ∈ range m, (-2 * ((2 * ((t : ℝ) + 1)) / (2 * (h : ℝ) + 2)))) := by
        rw [Real.exp_sum]
    _ = exp (1 / (2 * (2 * (h : ℝ) + 2)) +
          -(2 : ℝ) * ((m : ℝ) + 1 / 2) ^ 2 / (2 * (h : ℝ) + 2)) := by
        congr 1
        rw [← mul_sum, ← sum_div, sum_even_nat]
        field_simp [show (2 * (h : ℝ) + 2) ≠ 0 by positivity] <;> ring

/-- Termwise Gaussian lower bound for odd row `2 * h + 1`, for `m ≤ h / 3`. -/
lemma odd_choose_ratio_ge (h m l : ℕ) (hl : 1 ≤ l) (hm : m ≤ h / 3) :
    exp ((l : ℝ) / (2 * (2 * (h : ℝ) + 2))) *
      (exp (-(2 * (l : ℝ) / (2 * (h : ℝ) + 2)) * ((m : ℝ) + 1 / 2) ^ 2) -
        3 / (8 * (2 * (h : ℝ) + 2) * (l : ℝ)) *
          exp (-((2 * (l : ℝ) / (2 * (h : ℝ) + 2)) / 4) * ((m : ℝ) + 1 / 2) ^ 2)) ≤
      (((2 * h + 1).choose (h - m) : ℝ) / ((2 * h + 1).choose h : ℝ)) ^ l := by
  have hmh : m ≤ h := by omega
  have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  have h1 : exp (1 / (2 * (2 * (h : ℝ) + 2)) -
      2 * ((m : ℝ) + 1 / 2) ^ 2 / (2 * (h : ℝ) + 2) -
      3 * ((m : ℝ) + 1 / 2) ^ 4 / (2 * (2 * (h : ℝ) + 2) ^ 3)) ≤
      ((2 * h + 1).choose (h - m) : ℝ) / ((2 * h + 1).choose h : ℝ) := by
    rw [odd_choose_ratio_prod h m hmh]
    have hprod : ∏ t ∈ range m, exp (-2 * ((2 * ((t : ℝ) + 1)) / (2 * (h : ℝ) + 2)) -
        3 / 4 * ((2 * ((t : ℝ) + 1)) / (2 * (h : ℝ) + 2)) ^ 3) ≤
        ∏ t ∈ range m, ((1 - (2 * ((t : ℝ) + 1)) / (2 * (h : ℝ) + 2)) /
          (1 + (2 * ((t : ℝ) + 1)) / (2 * (h : ℝ) + 2))) := by
      apply Finset.prod_le_prod (fun _ _ => (exp_pos _).le)
      intro t ht
      have htm : t < m := mem_range.mp ht
      apply exp_le_one_sub_div_one_add (by positivity)
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : 3 * (t + 1) ≤ h := by omega
      have hR : 3 * ((t : ℝ) + 1) ≤ (h : ℝ) := by exact_mod_cast this
      linarith
    refine le_trans ?_ hprod
    rw [← Real.exp_sum]
    apply exp_le_exp.mpr
    rw [sum_sub_distrib]
    have hs1 : ∑ t ∈ range m, (-2 * ((2 * ((t : ℝ) + 1)) / (2 * (h : ℝ) + 2))) =
        1 / (2 * (2 * (h : ℝ) + 2)) - 2 * ((m : ℝ) + 1 / 2) ^ 2 / (2 * (h : ℝ) + 2) := by
      rw [← mul_sum, ← sum_div, sum_even_nat]
      field_simp [show (2 * (h : ℝ) + 2) ≠ 0 by positivity] <;> ring
    have hs2 : ∑ t ∈ range m, (3 / 4 * ((2 * ((t : ℝ) + 1)) / (2 * (h : ℝ) + 2)) ^ 3) ≤
        3 * ((m : ℝ) + 1 / 2) ^ 4 / (2 * (2 * (h : ℝ) + 2) ^ 3) := by
      simp_rw [div_pow]
      rw [← mul_sum, ← sum_div]
      have hc := sum_even_cube_le m
      have hden : (0 : ℝ) < (2 * (h : ℝ) + 2) ^ 3 := by positivity
      calc (3 / 4 : ℝ) * ((∑ t ∈ range m, (2 * ((t : ℝ) + 1)) ^ 3) / (2 * (h : ℝ) + 2) ^ 3)
          ≤ (3 / 4 : ℝ) * ((2 * ((m : ℝ) + 1 / 2) ^ 4) / (2 * (h : ℝ) + 2) ^ 3) := by gcongr
        _ = 3 * ((m : ℝ) + 1 / 2) ^ 4 / (2 * (2 * (h : ℝ) + 2) ^ 3) := by field_simp [hden.ne'] <;> ring
    linarith
  have hpow := pow_le_pow_left₀ (exp_pos _).le h1 l
  rw [← Real.exp_nat_mul] at hpow
  let α : ℝ := 2 * (l : ℝ) / (2 * (h : ℝ) + 2)
  let u : ℝ := (m : ℝ) + 1 / 2
  have hα : 0 < α := by positivity
  have hexp_split : (l : ℝ) * (1 / (2 * (2 * (h : ℝ) + 2)) -
      2 * u ^ 2 / (2 * (h : ℝ) + 2) -
      3 * u ^ 4 / (2 * (2 * (h : ℝ) + 2) ^ 3)) =
      (l : ℝ) / (2 * (2 * (h : ℝ) + 2)) +
        (-α * u ^ 2 + (-(3 * (l : ℝ) / (2 * (2 * (h : ℝ) + 2) ^ 3)) * u ^ 4)) := by
    unfold α; ring
  change exp ((l : ℝ) * (1 / (2 * (2 * (h : ℝ) + 2)) -
      2 * u ^ 2 / (2 * (h : ℝ) + 2) -
      3 * u ^ 4 / (2 * (2 * (h : ℝ) + 2) ^ 3))) ≤ _ at hpow
  rw [hexp_split, Real.exp_add, Real.exp_add] at hpow
  have hlin : 1 - 3 * (l : ℝ) / (2 * (2 * (h : ℝ) + 2) ^ 3) * u ^ 4 ≤
      exp (-(3 * (l : ℝ) / (2 * (2 * (h : ℝ) + 2) ^ 3)) * u ^ 4) := by
    linarith [add_one_le_exp (-(3 * (l : ℝ) / (2 * (2 * (h : ℝ) + 2) ^ 3)) * u ^ 4)]
  have h4 := pow4_mul_exp_neg_le hα u
  have hcoef : 3 * (l : ℝ) / (2 * (2 * (h : ℝ) + 2) ^ 3) * (1 / α ^ 2) =
      3 / (8 * (2 * (h : ℝ) + 2) * (l : ℝ)) := by
    unfold α
    have h2h : (2 * (h : ℝ) + 2) ≠ 0 := by positivity
    field_simp [h2h, hlpos.ne'] <;> ring
  have hstep : exp (-α * u ^ 2) -
      3 / (8 * (2 * (h : ℝ) + 2) * (l : ℝ)) * exp (-(α / 4) * u ^ 2) ≤
      exp (-α * u ^ 2) * exp (-(3 * (l : ℝ) / (2 * (2 * (h : ℝ) + 2) ^ 3)) * u ^ 4) := by
    have hA := mul_le_mul_of_nonneg_left hlin (exp_pos (-α * u ^ 2)).le
    have hB : 3 * (l : ℝ) / (2 * (2 * (h : ℝ) + 2) ^ 3) * (u ^ 4 * exp (-α * u ^ 2)) ≤
        3 / (8 * (2 * (h : ℝ) + 2) * (l : ℝ)) * exp (-(α / 4) * u ^ 2) := by
      calc _ ≤ 3 * (l : ℝ) / (2 * (2 * (h : ℝ) + 2) ^ 3) *
              ((1 / α ^ 2) * exp (-(α / 4) * u ^ 2)) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = (3 * (l : ℝ) / (2 * (2 * (h : ℝ) + 2) ^ 3) * (1 / α ^ 2)) *
              exp (-(α / 4) * u ^ 2) := by ring
        _ = _ := by rw [hcoef]
    linarith
  have hmul := mul_le_mul_of_nonneg_left hstep (exp_pos ((l : ℝ) / (2 * (2 * (h : ℝ) + 2)))).le
  exact hmul.trans hpow

/-- Symmetry decomposition of `D_{2h}`. -/
lemma even_row_decomp (h l : ℕ) :
    (∑ i ∈ range (2 * h + 1), ((2 * h).choose i : ℝ) ^ l) =
      ((2 * h).choose h : ℝ) ^ l *
        (1 + 2 * ∑ j ∈ range h, (((2 * h).choose (h + (j + 1)) : ℝ) / ((2 * h).choose h : ℝ)) ^ l) := by
  have hcpos : ((2 * h).choose h : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show h ≤ 2 * h by omega)).ne'
  have hsplit : ∑ i ∈ range (2 * h + 1), ((2 * h).choose i : ℝ) ^ l =
      (∑ i ∈ range h, ((2 * h).choose i : ℝ) ^ l) +
        ((2 * h).choose h : ℝ) ^ l +
        ∑ j ∈ range h, ((2 * h).choose (h + (j + 1)) : ℝ) ^ l := by
    rw [show 2 * h + 1 = (h + 1) + h by omega, sum_range_add, sum_range_succ]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [show h + 1 + j = h + (j + 1) by omega]
  have hrefl : ∑ i ∈ range h, ((2 * h).choose i : ℝ) ^ l =
      ∑ j ∈ range h, ((2 * h).choose (h + (j + 1)) : ℝ) ^ l := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun j hj => ?_
    have hjh : j < h := mem_range.mp hj
    have hsym := Nat.choose_symm (show h - 1 - j ≤ 2 * h by omega)
    rw [show 2 * h - (h - 1 - j) = h + (j + 1) by omega] at hsym
    rw [hsym]
  rw [hsplit, hrefl, mul_add, mul_one, mul_left_comm, mul_sum]
  have hterms : ∑ j ∈ range h, ((2 * h).choose h : ℝ) ^ l *
      (((2 * h).choose (h + (j + 1)) : ℝ) / ((2 * h).choose h : ℝ)) ^ l =
      ∑ j ∈ range h, ((2 * h).choose (h + (j + 1)) : ℝ) ^ l := by
    refine sum_congr rfl fun j _ => ?_
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero l hcpos)]
  rw [hterms]; ring

/-- Symmetry decomposition of `D_{2h + 1}` and central binomial relation. -/
lemma odd_central_eq (h : ℕ) :
    ((2 * h + 1).choose h : ℝ) = 2 * (1 - 1 / (2 * (h : ℝ) + 2)) * ((2 * h).choose h : ℝ) := by
  have hnat := Nat.choose_mul_succ_eq (2 * h) h
  rw [show 2 * h + 1 - h = h + 1 by omega] at hnat
  have hR : ((2 * h).choose h : ℝ) * (2 * (h : ℝ) + 1) =
      ((2 * h + 1).choose h : ℝ) * ((h : ℝ) + 1) := by exact_mod_cast hnat
  have hden : (2 * (h : ℝ) + 2) ≠ 0 := by positivity
  field_simp [hden]
  linarith

lemma odd_row_decomp (h l : ℕ) :
    (∑ i ∈ range (2 * h + 2), ((2 * h + 1).choose i : ℝ) ^ l) =
      (2 : ℝ) ^ l * (1 - 1 / (2 * (h : ℝ) + 2)) ^ l * ((2 * h).choose h : ℝ) ^ l *
        (2 * ∑ m ∈ range (h + 1), (((2 * h + 1).choose (h - m) : ℝ) / ((2 * h + 1).choose h : ℝ)) ^ l) := by
  have hcpos : ((2 * h + 1).choose h : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show h ≤ 2 * h + 1 by omega)).ne'
  have hsplit : ∑ i ∈ range (2 * h + 2), ((2 * h + 1).choose i : ℝ) ^ l =
      (∑ i ∈ range (h + 1), ((2 * h + 1).choose i : ℝ) ^ l) +
        ∑ i ∈ range (h + 1), ((2 * h + 1).choose (h + 1 + i) : ℝ) ^ l := by
    rw [show 2 * h + 2 = (h + 1) + (h + 1) by omega, sum_range_add]
  have hsym1 : ∑ i ∈ range (h + 1), ((2 * h + 1).choose (h + 1 + i) : ℝ) ^ l =
      ∑ m ∈ range (h + 1), ((2 * h + 1).choose (h - m) : ℝ) ^ l := by
    refine sum_congr rfl fun m hm => ?_
    have hmh : m ≤ h := Nat.lt_succ_iff.mp (mem_range.mp hm)
    have hs := Nat.choose_symm (show h + 1 + m ≤ 2 * h + 1 by omega)
    rw [show 2 * h + 1 - (h + 1 + m) = h - m by omega] at hs
    rw [hs]
  have hsym2 : ∑ i ∈ range (h + 1), ((2 * h + 1).choose i : ℝ) ^ l =
      ∑ m ∈ range (h + 1), ((2 * h + 1).choose (h - m) : ℝ) ^ l := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun m _ => ?_
    rw [Nat.add_sub_cancel]
  rw [hsplit, hsym1, hsym2, ← two_mul]
  have hpow : ((2 * h + 1).choose h : ℝ) ^ l =
      (2 : ℝ) ^ l * (1 - 1 / (2 * (h : ℝ) + 2)) ^ l * ((2 * h).choose h : ℝ) ^ l := by
    rw [odd_central_eq h, mul_pow, mul_pow]
  have hterms : ∑ m ∈ range (h + 1), ((2 * h + 1).choose h : ℝ) ^ l *
      (((2 * h + 1).choose (h - m) : ℝ) / ((2 * h + 1).choose h : ℝ)) ^ l =
      ∑ m ∈ range (h + 1), ((2 * h + 1).choose (h - m) : ℝ) ^ l := by
    refine sum_congr rfl fun m _ => ?_
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero l hcpos)]
  rw [← hpow, mul_left_comm]
  congr 1
  rw [mul_sum]
  exact hterms.symm

/-! ## Section 3: Theta function Poisson identities and elementary bounds -/

noncomputable def theta3 (α : ℝ) : ℝ := ∑' n : ℤ, exp (-α * (n : ℝ) ^ 2)

noncomputable def theta2 (α : ℝ) : ℝ := ∑' n : ℤ, exp (-α * ((n : ℝ) + 1 / 2) ^ 2)

lemma summable_exp_neg_mul_nat_sq {α : ℝ} (hα : 0 < α) :
    Summable fun n : ℕ => exp (-α * (n : ℝ) ^ 2) := by
  have hr : 0 ≤ exp (-α) := (exp_pos _).le
  have hr1 : exp (-α) < 1 := exp_lt_one_iff.mpr (by linarith)
  apply Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) _ (summable_geometric_of_lt_one hr hr1)
  intro n
  rw [← Real.exp_nat_mul]
  apply exp_le_exp.mpr
  have hle : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : n ≤ n ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) n
    exact_mod_cast this
  nlinarith

lemma summable_exp_neg_mul_nat_succ_sq {α : ℝ} (hα : 0 < α) :
    Summable fun n : ℕ => exp (-α * ((n : ℝ) + 1) ^ 2) := by
  simpa [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).mpr (summable_exp_neg_mul_nat_sq hα)

lemma summable_exp_neg_mul_nat_half_sq {α : ℝ} (hα : 0 < α) :
    Summable fun n : ℕ => exp (-α * ((n : ℝ) + 1 / 2) ^ 2) := by
  apply Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) _ (summable_exp_neg_mul_nat_sq hα)
  intro n
  apply exp_le_exp.mpr
  have : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1 / 2) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  nlinarith

lemma summable_exp_neg_mul_int_sq {α : ℝ} (hα : 0 < α) :
    Summable fun n : ℤ => exp (-α * (n : ℝ) ^ 2) := by
  apply Summable.of_nat_of_neg_add_one
  · simpa using summable_exp_neg_mul_nat_sq hα
  · convert summable_exp_neg_mul_nat_succ_sq hα using 1
    ext n; congr 1; push_cast; ring

lemma theta3_eq_one_add_two_tsum {α : ℝ} (hα : 0 < α) :
    theta3 α = 1 + 2 * ∑' n : ℕ, exp (-α * ((n : ℝ) + 1) ^ 2) := by
  let f : ℤ → ℝ := fun n => exp (-α * (n : ℝ) ^ 2)
  have hsp : (∑' n : ℤ, f n) = (∑' n : ℕ, f n) + ∑' n : ℕ, f (-(n + 1 : ℕ)) := by
    refine tsum_of_nat_of_neg_add_one (f := f) ?_ ?_
    · simpa [f] using summable_exp_neg_mul_nat_sq hα
    · convert summable_exp_neg_mul_nat_succ_sq hα using 1
      ext n; dsimp only [f]; congr 1; push_cast; ring
  have h1 : Summable fun n : ℕ => exp (-α * (n : ℝ) ^ 2) := summable_exp_neg_mul_nat_sq hα
  have hnat : (∑' n : ℕ, f n) = 1 + ∑' n : ℕ, exp (-α * ((n : ℝ) + 1) ^ 2) := by
    have h1' : (∑' n : ℕ, f n) = ∑' n : ℕ, exp (-α * (n : ℝ) ^ 2) := by simp [f]
    rw [h1', h1.tsum_eq_zero_add]
    simp [Nat.cast_add, Nat.cast_one]
  have hneg : (∑' n : ℕ, f (-(n + 1 : ℕ))) = ∑' n : ℕ, exp (-α * ((n : ℝ) + 1) ^ 2) := by
    congr 1; ext n; dsimp only [f]; congr 1; push_cast; ring
  change (∑' n : ℤ, f n) = _
  rw [hsp, hnat, hneg]; ring

lemma theta2_eq_two_tsum {α : ℝ} (hα : 0 < α) :
    theta2 α = 2 * ∑' m : ℕ, exp (-α * ((m : ℝ) + 1 / 2) ^ 2) := by
  let f : ℤ → ℝ := fun m => exp (-α * ((m : ℝ) + 1 / 2) ^ 2)
  have hsp : (∑' m : ℤ, f m) = (∑' m : ℕ, f m) + ∑' m : ℕ, f (-(m + 1 : ℕ)) := by
    refine tsum_of_nat_of_neg_add_one (f := f) ?_ ?_
    · simpa [f] using summable_exp_neg_mul_nat_half_sq hα
    · convert summable_exp_neg_mul_nat_half_sq hα using 1
      ext m; dsimp only [f]; congr 1; push_cast; ring
  have hpos : (∑' m : ℕ, f m) = ∑' m : ℕ, exp (-α * ((m : ℝ) + 1 / 2) ^ 2) := by simp [f]
  have hneg : (∑' m : ℕ, f (-(m + 1 : ℕ))) = ∑' m : ℕ, exp (-α * ((m : ℝ) + 1 / 2) ^ 2) := by
    congr 1; ext m; dsimp only [f]; congr 1; push_cast; ring
  change (∑' m : ℤ, f m) = _
  rw [hsp, hpos, hneg]; ring

lemma theta3_poisson {α : ℝ} (hα : 0 < α) :
    theta3 α = Real.sqrt (π / α) * theta3 (π ^ 2 / α) := by
  have ha : 0 < α / π := div_pos hα pi_pos
  have h := Real.tsum_exp_neg_mul_int_sq ha
  have hlhs : (∑' n : ℤ, exp (-π * (α / π) * (n : ℝ) ^ 2)) = theta3 α := by
    unfold theta3; congr 1; ext n; congr 1; field_simp [pi_pos.ne']
  have hrhs : (∑' n : ℤ, exp (-π / (α / π) * (n : ℝ) ^ 2)) = theta3 (π ^ 2 / α) := by
    unfold theta3; congr 1; ext n; congr 1; field_simp [pi_pos.ne', hα.ne']
  have hsq : (1 : ℝ) / (α / π) ^ (1 / 2 : ℝ) = Real.sqrt (π / α) := by
    rw [← Real.sqrt_eq_rpow, one_div, ← Real.sqrt_inv, inv_div]
  rw [hlhs, hrhs, hsq] at h
  exact h

lemma theta2_eq_theta3_sub {α : ℝ} (hα : 0 < α) :
    theta2 α = theta3 (α / 4) - theta3 α := by
  have hα4 : 0 < α / 4 := by linarith
  rw [theta2_eq_two_tsum hα, theta3_eq_one_add_two_tsum hα4, theta3_eq_one_add_two_tsum hα]
  let f : ℕ → ℝ := fun k => exp (-(α / 4) * ((k : ℝ) + 1) ^ 2)
  have hsplit : (∑' m : ℕ, f (2 * m)) + (∑' m : ℕ, f (2 * m + 1)) = ∑' k : ℕ, f k := by
    refine tsum_even_add_odd (f := f) ?_ ?_
    · convert summable_exp_neg_mul_nat_half_sq hα using 1
      ext m; dsimp only [f]; congr 1; push_cast; ring
    · convert summable_exp_neg_mul_nat_succ_sq hα using 1
      ext m; dsimp only [f]; congr 1; push_cast; ring
  have h1 : (∑' m : ℕ, f (2 * m)) = ∑' m : ℕ, exp (-α * ((m : ℝ) + 1 / 2) ^ 2) := by
    congr 1; ext m; dsimp only [f]; congr 1; push_cast; ring
  have h2 : (∑' m : ℕ, f (2 * m + 1)) = ∑' m : ℕ, exp (-α * ((m : ℝ) + 1) ^ 2) := by
    congr 1; ext m; dsimp only [f]; congr 1; push_cast; ring
  have h3 : (∑' k : ℕ, f k) = ∑' k : ℕ, exp (-(α / 4) * ((k : ℝ) + 1) ^ 2) := rfl
  rw [h1, h2, h3] at hsplit
  linarith

lemma theta3_ge {α : ℝ} (hα : 0 < α) :
    Real.sqrt (π / α) * (1 + 2 * exp (-(π ^ 2 / α))) ≤ theta3 α := by
  have hβ : 0 < π ^ 2 / α := div_pos (sq_pos_of_pos pi_pos) hα
  rw [theta3_poisson hα, theta3_eq_one_add_two_tsum hβ]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have h0 : exp (-(π ^ 2 / α)) ≤ ∑' n : ℕ, exp (-(π ^ 2 / α) * ((n : ℝ) + 1) ^ 2) := by
    have := (summable_exp_neg_mul_nat_succ_sq hβ).sum_le_tsum (range 1) (fun _ _ => (exp_pos _).le)
    simpa using this
  linarith

lemma theta3_le {α : ℝ} (hα : 0 < α) :
    theta3 α ≤ Real.sqrt (π / α) * (1 + 2 * exp (-(π ^ 2 / α)) / (1 - exp (-3 * (π ^ 2 / α)))) := by
  let β : ℝ := π ^ 2 / α
  have hβ : 0 < β := div_pos (sq_pos_of_pos pi_pos) hα
  rw [theta3_poisson hα, theta3_eq_one_add_two_tsum hβ]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have hr0 : 0 ≤ exp (-3 * β) := (exp_pos _).le
  have hr1 : exp (-3 * β) < 1 := exp_lt_one_iff.mpr (by linarith)
  have hgeom : (∑' n : ℕ, exp (-β) * (exp (-3 * β)) ^ n) =
      exp (-β) / (1 - exp (-3 * β)) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
  have hle : (∑' n : ℕ, exp (-β * ((n : ℝ) + 1) ^ 2)) ≤
      ∑' n : ℕ, exp (-β) * (exp (-3 * β)) ^ n := by
    apply (summable_exp_neg_mul_nat_succ_sq hβ).tsum_le_tsum _
      ((summable_geometric_of_lt_one hr0 hr1).mul_left _)
    intro n
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply exp_le_exp.mpr
    have hsq : 1 + 3 * (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
      have : n ≤ n ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) n
      have hR : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast this
      nlinarith
    nlinarith
  rw [hgeom] at hle
  have hrew : 2 * (exp (-β) / (1 - exp (-3 * β))) = 2 * exp (-β) / (1 - exp (-3 * β)) := by ring
  dsimp only [β] at hle hrew
  linarith

lemma theta2_poisson_diff {α : ℝ} (hα : 0 < α) :
    theta2 α = Real.sqrt (π / α) *
      (1 + 2 * ∑' m : ℕ, (exp (-(π ^ 2 / α) * ((2 * m + 2 : ℕ) : ℝ) ^ 2) -
        exp (-(π ^ 2 / α) * ((2 * m + 1 : ℕ) : ℝ) ^ 2))) := by
  let β : ℝ := π ^ 2 / α
  have hβ : 0 < β := div_pos (sq_pos_of_pos pi_pos) hα
  have h4β : 0 < 4 * β := by linarith
  have hα4 : 0 < α / 4 := by linarith
  rw [theta2_eq_theta3_sub hα, theta3_poisson hα4, theta3_poisson hα]
  have hsq : Real.sqrt (π / (α / 4)) = 2 * Real.sqrt (π / α) := by
    rw [show π / (α / 4) = 4 * (π / α) by ring, Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by norm_num]
  have h4eq : π ^ 2 / (α / 4) = 4 * β := by unfold β; ring
  rw [hsq, h4eq, theta3_eq_one_add_two_tsum h4β, theta3_eq_one_add_two_tsum hβ]
  let f : ℕ → ℝ := fun k => exp (-β * ((k : ℝ) + 1) ^ 2)
  have he : Summable fun m : ℕ => f (2 * m) := by
    apply Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) _ (summable_exp_neg_mul_nat_succ_sq hβ)
    intro m; apply exp_le_exp.mpr
    have : ((m : ℝ) + 1) ^ 2 ≤ ((2 * m : ℕ) + 1 : ℝ) ^ 2 := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
    nlinarith
  have ho : Summable fun m : ℕ => f (2 * m + 1) := by
    convert summable_exp_neg_mul_nat_succ_sq h4β using 1
    ext m; dsimp only [f]; congr 1; push_cast; ring
  have hsplit : (∑' m : ℕ, f (2 * m)) + (∑' m : ℕ, f (2 * m + 1)) = ∑' k : ℕ, f k :=
    tsum_even_add_odd (f := f) he ho
  have h4s : (∑' m : ℕ, exp (-(4 * β) * ((m : ℝ) + 1) ^ 2)) =
      ∑' m : ℕ, exp (-β * ((2 * m + 2 : ℕ) : ℝ) ^ 2) := by
    congr 1; ext m; congr 1; push_cast; ring
  have ho' : (∑' m : ℕ, f (2 * m + 1)) =
      ∑' m : ℕ, exp (-β * ((2 * m + 2 : ℕ) : ℝ) ^ 2) := by
    congr 1; ext m; dsimp only [f]; congr 1; push_cast; ring
  have he' : (∑' m : ℕ, f (2 * m)) =
      ∑' m : ℕ, exp (-β * ((2 * m + 1 : ℕ) : ℝ) ^ 2) := by
    congr 1; ext m; dsimp only [f]; congr 1; push_cast; ring
  have ho2 : Summable fun m : ℕ => exp (-β * ((2 * m + 2 : ℕ) : ℝ) ^ 2) := by
    convert ho using 1; ext m; dsimp only [f]; congr 1; push_cast; ring
  have he2 : Summable fun m : ℕ => exp (-β * ((2 * m + 1 : ℕ) : ℝ) ^ 2) := by
    convert he using 1; ext m; dsimp only [f]; congr 1; push_cast; ring
  have h3 : (∑' k : ℕ, f k) = ∑' k : ℕ, exp (-β * ((k : ℝ) + 1) ^ 2) := rfl
  rw [ho2.tsum_sub he2, ← h3, ← hsplit, h4s, ho', he']
  ring

lemma theta2_le {α : ℝ} (hα : 0 < α) :
    theta2 α ≤ Real.sqrt (π / α) * (1 - 2 * exp (-(π ^ 2 / α)) + 2 * exp (-4 * (π ^ 2 / α))) := by
  let β : ℝ := π ^ 2 / α
  have hβ : 0 < β := div_pos (sq_pos_of_pos pi_pos) hα
  rw [theta2_poisson_diff hα]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  let g : ℕ → ℝ := fun m => exp (-β * ((2 * m + 2 : ℕ) : ℝ) ^ 2) -
      exp (-β * ((2 * m + 1 : ℕ) : ℝ) ^ 2)
  have hg : Summable g := by
    have h1 : Summable fun m : ℕ => exp (-β * ((2 * m + 2 : ℕ) : ℝ) ^ 2) := by
      convert summable_exp_neg_mul_nat_succ_sq (show 0 < 4 * β by linarith) using 1
      ext m; congr 1; push_cast; ring
    have h2 : Summable fun m : ℕ => exp (-β * ((2 * m + 1 : ℕ) : ℝ) ^ 2) := by
      apply Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) _ (summable_exp_neg_mul_nat_succ_sq hβ)
      intro m; apply exp_le_exp.mpr
      have : ((m : ℝ) + 1) ^ 2 ≤ ((2 * m + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
      nlinarith
    exact h1.sub h2
  have hsplit : (∑' m : ℕ, g m) = g 0 + ∑' m : ℕ, g (m + 1) := hg.tsum_eq_zero_add
  have htail : (∑' m : ℕ, g (m + 1)) ≤ 0 := by
    have hsum : Summable fun m : ℕ => g (m + 1) := (summable_nat_add_iff 1).mpr hg
    have hle := hsum.tsum_le_tsum (g := fun _ : ℕ => (0 : ℝ)) (fun m => ?_) summable_zero
    · simpa using hle
    · dsimp only [g]
      have : exp (-β * ((2 * (m + 1) + 2 : ℕ) : ℝ) ^ 2) ≤
          exp (-β * ((2 * (m + 1) + 1 : ℕ) : ℝ) ^ 2) := by
        apply exp_le_exp.mpr; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
      linarith
  have hg0 : g 0 = exp (-4 * β) - exp (-β) := by
    dsimp only [g]
    congr 1 <;> (congr 1; push_cast; ring)
  change 1 + 2 * ∑' m : ℕ, g m ≤ _
  rw [hsplit, hg0]
  dsimp only [β] at *
  linarith

lemma theta2_ge {α : ℝ} (hα : 0 < α) :
    Real.sqrt (π / α) * (1 - 2 * exp (-(π ^ 2 / α))) ≤ theta2 α := by
  let β : ℝ := π ^ 2 / α
  have hβ : 0 < β := div_pos (sq_pos_of_pos pi_pos) hα
  rw [theta2_poisson_diff hα]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have h1 : Summable fun m : ℕ => exp (-β * ((2 * m + 2 : ℕ) : ℝ) ^ 2) := by
    convert summable_exp_neg_mul_nat_succ_sq (show 0 < 4 * β by linarith) using 1
    ext m; congr 1; push_cast; ring
  have h2 : Summable fun m : ℕ => exp (-β * ((2 * m + 1 : ℕ) : ℝ) ^ 2) := by
    apply Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) _ (summable_exp_neg_mul_nat_succ_sq hβ)
    intro m; apply exp_le_exp.mpr
    have : ((m : ℝ) + 1) ^ 2 ≤ ((2 * m + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
    nlinarith
  rw [h1.tsum_sub h2, h2.tsum_eq_zero_add]
  have h2s : Summable fun m : ℕ => exp (-β * ((2 * (m + 1) + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).mpr h2
  have hge : (∑' m : ℕ, exp (-β * ((2 * (m + 1) + 1 : ℕ) : ℝ) ^ 2)) ≤
      ∑' m : ℕ, exp (-β * ((2 * m + 2 : ℕ) : ℝ) ^ 2) := by
    apply h2s.tsum_le_tsum _ h1
    intro m; apply exp_le_exp.mpr; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have h0 : exp (-β * ((2 * 0 + 1 : ℕ) : ℝ) ^ 2) = exp (-β) := by congr 1; push_cast; ring
  rw [h0]
  dsimp only [β] at *
  linarith

/-! ## Section 4: Tail bounds, error bounds, and row sum envelopes -/

lemma tail_nat_le {α : ℝ} (hα : 0 < α) (J : ℕ) (hstep : 1 ≤ α * ((J : ℝ) + 1)) :
    2 * (∑' m : ℕ, exp (-α * ((J + 1 + m : ℕ) : ℝ) ^ 2)) ≤
      4 * exp (-α * ((J : ℝ) + 1) ^ 2) := by
  have hr0 : 0 ≤ exp (-α * ((J : ℝ) + 1)) := (exp_pos _).le
  have hr1 : exp (-α * ((J : ℝ) + 1)) ≤ 1 / 2 := by
    have h1 : exp (-α * ((J : ℝ) + 1)) ≤ exp (-1) := exp_le_exp.mpr (by linarith)
    have h2 : exp (-1 : ℝ) ≤ 1 / 2 := by
      rw [exp_neg, inv_le_comm₀ (exp_pos 1) (by norm_num)]
      linarith [exp_one_gt_d9]
    linarith
  have hrlt : exp (-α * ((J : ℝ) + 1)) < 1 := by linarith
  have hs : Summable fun m : ℕ => exp (-α * ((J + 1 + m : ℕ) : ℝ) ^ 2) :=
    ((summable_nat_add_iff (J + 1)).mpr (summable_exp_neg_mul_nat_sq hα)).congr
      (fun m => by congr 1; push_cast; ring)
  have hle : (∑' m : ℕ, exp (-α * ((J + 1 + m : ℕ) : ℝ) ^ 2)) ≤
      ∑' m : ℕ, exp (-α * ((J : ℝ) + 1) ^ 2) * (exp (-α * ((J : ℝ) + 1))) ^ m := by
    apply hs.tsum_le_tsum _ ((summable_geometric_of_lt_one hr0 hrlt).mul_left _)
    intro m
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply exp_le_exp.mpr
    push_cast
    nlinarith [sq_nonneg (m : ℝ), Nat.cast_nonneg (α := ℝ) J, Nat.cast_nonneg (α := ℝ) m]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hrlt] at hle
  have hinv : (1 - exp (-α * ((J : ℝ) + 1)))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hmul := mul_le_mul_of_nonneg_left hinv (exp_pos (-α * ((J : ℝ) + 1) ^ 2)).le
  linarith

lemma tail_half_le {α : ℝ} (hα : 0 < α) (J : ℕ) (hstep : 1 ≤ α * ((J : ℝ) + 1)) :
    2 * (∑' m : ℕ, exp (-α * (((J + 1 + m : ℕ) : ℝ) + 1 / 2) ^ 2)) ≤
      4 * exp (-α * ((J : ℝ) + 1) ^ 2) := by
  have hs1 : Summable fun m : ℕ => exp (-α * (((J + 1 + m : ℕ) : ℝ) + 1 / 2) ^ 2) :=
    ((summable_nat_add_iff (J + 1)).mpr (summable_exp_neg_mul_nat_half_sq hα)).congr
      (fun m => by congr 1; push_cast; ring)
  have hs2 : Summable fun m : ℕ => exp (-α * ((J + 1 + m : ℕ) : ℝ) ^ 2) :=
    ((summable_nat_add_iff (J + 1)).mpr (summable_exp_neg_mul_nat_sq hα)).congr
      (fun m => by congr 1; push_cast; ring)
  have hle : (∑' m : ℕ, exp (-α * (((J + 1 + m : ℕ) : ℝ) + 1 / 2) ^ 2)) ≤
      ∑' m : ℕ, exp (-α * ((J + 1 + m : ℕ) : ℝ) ^ 2) := by
    apply hs1.tsum_le_tsum _ hs2
    intro m; apply exp_le_exp.mpr; push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) J, Nat.cast_nonneg (α := ℝ) m]
  linarith [tail_nat_le hα J hstep]

/-- Combined quartic + tail relative error bound `≤ 4 / (5 * n * l)` for `n ∈ {2h+1, 2h+2}`. -/
lemma combined_err_le {h l : ℕ} {n : ℝ} (hh : 50 ≤ h) (hl : 12 ≤ l)
    (hn_lo : 2 * (h : ℝ) + 1 ≤ n) (hn_hi : n ≤ 2 * (h : ℝ) + 2)
    (hupper : 3 * l < 5 * (2 * h + 1)) :
    let α := 2 * (l : ℝ) / n
    3 / (8 * n * (l : ℝ)) * theta3 (α / 4) + 4 * exp (-α * (((h / 3 : ℕ) : ℝ) + 1) ^ 2) ≤
      4 / (5 * n * (l : ℝ)) * Real.sqrt (π / α) := by
  intro α
  have hhR : (50 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hlR : (12 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hn101 : (101 : ℝ) ≤ n := by linarith
  have hα : 0 < α := by positivity
  have hα4 : 0 < α / 4 := by positivity
  have hα_hi : α < 10 / 3 := by
    unfold α
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    have : 3 * (l : ℝ) < 5 * (2 * (h : ℝ) + 1) := by exact_mod_cast hupper
    linarith
  have hpi : (3.1415 : ℝ) < π := pi_gt_d4
  have hβ_lo : (5 / 2 : ℝ) < π ^ 2 / α := by
    rw [lt_div_iff₀ hα]
    nlinarith
  -- Part 1: bound theta3 (α / 4) ≤ (202 / 100) * sqrt (π / α)
  have hth4 : theta3 (α / 4) ≤ (202 / 100 : ℝ) * Real.sqrt (π / α) := by
    have h1 := theta3_le hα4
    have hsq : Real.sqrt (π / (α / 4)) = 2 * Real.sqrt (π / α) := by
      rw [show π / (α / 4) = 4 * (π / α) by ring, Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by norm_num]
    have h4b : π ^ 2 / (α / 4) = 4 * (π ^ 2 / α) := by ring
    rw [hsq, h4b] at h1
    have h10 : (10 : ℝ) < 4 * (π ^ 2 / α) := by linarith
    have he4 : exp (-(4 * (π ^ 2 / α))) ≤ 24 / 10000 := by
      have hge := pow4_div_24_le_exp (show (0 : ℝ) ≤ 4 * (π ^ 2 / α) by linarith)
      have hpow : (10000 : ℝ) ≤ (4 * (π ^ 2 / α)) ^ 4 := by
        have : (10 : ℝ) ^ 4 ≤ (4 * (π ^ 2 / α)) ^ 4 := pow_le_pow_left₀ (by norm_num) h10.le 4
        norm_num at this; exact this
      rw [exp_neg, ← one_div, div_le_div_iff₀ (exp_pos _) (by norm_num)]
      have h1' : (10000 : ℝ) ≤ 24 * exp (4 * (π ^ 2 / α)) := by linarith
      linarith
    have he12 : exp (-3 * (4 * (π ^ 2 / α))) ≤ 1 / 2 := by
      have : exp (-3 * (4 * (π ^ 2 / α))) ≤ exp (-1) := exp_le_exp.mpr (by linarith)
      have h2 : exp (-1 : ℝ) ≤ 1 / 2 := by
        rw [exp_neg, inv_le_comm₀ (exp_pos 1) (by norm_num)]; linarith [exp_one_gt_d9]
      linarith
    have hfrac : 2 * exp (-(4 * (π ^ 2 / α))) / (1 - exp (-3 * (4 * (π ^ 2 / α)))) ≤ 1 / 100 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    calc theta3 (α / 4)
        ≤ 2 * Real.sqrt (π / α) * (1 + 1 / 100) := by
          refine h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      _ = (202 / 100 : ℝ) * Real.sqrt (π / α) := by ring
  -- Part 2: bound 4 * exp (-α * (J + 1)^2) ≤ (4 / (100 * n * l)) * sqrt (π / α)
  have hJ : (h : ℝ) / 3 < ((h / 3 : ℕ) : ℝ) + 1 := by
    have : h < 3 * (h / 3 + 1) := by omega
    have hR : (h : ℝ) < 3 * (((h / 3 : ℕ) : ℝ) + 1) := by exact_mod_cast this
    linarith
  have hexp_arg : n * (l : ℝ) / 20 ≤ α * (((h / 3 : ℕ) : ℝ) + 1) ^ 2 := by
    have hJ2 : (h : ℝ) ^ 2 / 9 ≤ (((h / 3 : ℕ) : ℝ) + 1) ^ 2 := by nlinarith
    unfold α
    have hstep : 2 * (l : ℝ) / n * ((h : ℝ) ^ 2 / 9) ≤
        2 * (l : ℝ) / n * (((h / 3 : ℕ) : ℝ) + 1) ^ 2 :=
      mul_le_mul_of_nonneg_left hJ2 (by positivity)
    have hcore : n * (l : ℝ) / 20 ≤ 2 * (l : ℝ) / n * ((h : ℝ) ^ 2 / 9) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by positivity)]
      have hnh : n ^ 2 ≤ 40 / 9 * (h : ℝ) ^ 2 := by nlinarith
      nlinarith
    linarith
  have htail : 4 * exp (-α * (((h / 3 : ℕ) : ℝ) + 1) ^ 2) ≤
      (4 / (100 * n * (l : ℝ))) * Real.sqrt (π / α) := by
    have hsqrt : (1 / 2 : ℝ) ≤ Real.sqrt (π / α) := by
      rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by norm_num]
      apply Real.sqrt_le_sqrt
      rw [div_le_div_iff₀ (by norm_num) hα]
      linarith
    have hnl : (1212 : ℝ) ≤ n * (l : ℝ) := by nlinarith
    have hex : exp (-α * (((h / 3 : ℕ) : ℝ) + 1) ^ 2) ≤ exp (-(n * (l : ℝ) / 20)) :=
      exp_le_exp.mpr (by linarith)
    have h4 : (n * (l : ℝ) / 20) ^ 4 / 24 ≤ exp (n * (l : ℝ) / 20) :=
      pow4_div_24_le_exp (by positivity)
    have hinv : exp (-(n * (l : ℝ) / 20)) ≤ 24 / (n * (l : ℝ) / 20) ^ 4 := by
      rw [exp_neg, ← one_div, div_le_div_iff₀ (exp_pos _) (by positivity)]
      linarith
    have hnum : 4 * (24 / (n * (l : ℝ) / 20) ^ 4) ≤ (4 / (100 * n * (l : ℝ))) * (1 / 2) := by
      have hpos : (0 : ℝ) < n * (l : ℝ) := by positivity
      rw [show 4 * (24 / (n * (l : ℝ) / 20) ^ 4) = 15360000 / (n * (l : ℝ)) ^ 4 by ring,
          show (4 / (100 * n * (l : ℝ))) * (1 / 2) = 1 / (50 * (n * (l : ℝ))) by ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
      have hcube : (1212 : ℝ) ^ 3 ≤ (n * (l : ℝ)) ^ 3 := pow_le_pow_left₀ (by norm_num) hnl 3
      have hcube' : (1780000000 : ℝ) ≤ (n * (l : ℝ)) ^ 3 := by linarith [show (1780000000 : ℝ) ≤ 1212 ^ 3 by norm_num]
      nlinarith
    calc 4 * exp (-α * (((h / 3 : ℕ) : ℝ) + 1) ^ 2)
        ≤ 4 * exp (-(n * (l : ℝ) / 20)) := by linarith
      _ ≤ 4 * (24 / (n * (l : ℝ) / 20) ^ 4) := by linarith
      _ ≤ (4 / (100 * n * (l : ℝ))) * (1 / 2) := hnum
      _ ≤ (4 / (100 * n * (l : ℝ))) * Real.sqrt (π / α) :=
          mul_le_mul_of_nonneg_left hsqrt (by positivity)
  have hpart1 : 3 / (8 * n * (l : ℝ)) * theta3 (α / 4) ≤
      (76 / (100 * n * (l : ℝ))) * Real.sqrt (π / α) := by
    calc 3 / (8 * n * (l : ℝ)) * theta3 (α / 4)
        ≤ 3 / (8 * n * (l : ℝ)) * ((202 / 100 : ℝ) * Real.sqrt (π / α)) :=
          mul_le_mul_of_nonneg_left hth4 (by positivity)
      _ = (7575 / (10000 * n * (l : ℝ))) * Real.sqrt (π / α) := by ring
      _ ≤ (76 / (100 * n * (l : ℝ))) * Real.sqrt (π / α) := by
          apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  have hsum : (76 / (100 * n * (l : ℝ))) + (4 / (100 * n * (l : ℝ))) = 4 / (5 * n * (l : ℝ)) := by
    field_simp [show n ≠ 0 by linarith, show (l : ℝ) ≠ 0 by linarith] <;> ring
  calc 3 / (8 * n * (l : ℝ)) * theta3 (α / 4) + 4 * exp (-α * (((h / 3 : ℕ) : ℝ) + 1) ^ 2)
      ≤ (76 / (100 * n * (l : ℝ))) * Real.sqrt (π / α) +
          (4 / (100 * n * (l : ℝ))) * Real.sqrt (π / α) := by linarith
    _ = ((76 / (100 * n * (l : ℝ))) + (4 / (100 * n * (l : ℝ)))) * Real.sqrt (π / α) := by ring
    _ = (4 / (5 * n * (l : ℝ))) * Real.sqrt (π / α) := by rw [hsum]

/-- Upper bound on `D_{2h}`. -/
lemma D_even_le (h l : ℕ) (hl : 1 ≤ l) :
    let α0 := 2 * (l : ℝ) / (2 * (h : ℝ) + 1)
    let β0 := π ^ 2 / α0
    (∑ i ∈ range (2 * h + 1), ((2 * h).choose i : ℝ) ^ l) ≤
      ((2 * h).choose h : ℝ) ^ l * Real.sqrt (π / α0) *
        (1 + 2 * exp (-β0) / (1 - exp (-3 * β0))) := by
  intro α0 β0
  have hα0 : 0 < α0 := by positivity
  rw [even_row_decomp h l, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hsum : 1 + 2 * ∑ j ∈ range h, (((2 * h).choose (h + (j + 1)) : ℝ) / ((2 * h).choose h : ℝ)) ^ l ≤
      theta3 α0 := by
    rw [theta3_eq_one_add_two_tsum hα0]
    have hterm : ∑ j ∈ range h, (((2 * h).choose (h + (j + 1)) : ℝ) / ((2 * h).choose h : ℝ)) ^ l ≤
        ∑ j ∈ range h, exp (-α0 * ((j : ℝ) + 1) ^ 2) := by
      apply sum_le_sum; intro j hj
      have hjh : j + 1 ≤ h := by have := mem_range.mp hj; omega
      have h1 := pow_le_pow_left₀ (by positivity) (even_choose_ratio_le h (j + 1) hjh) l
      rw [← Real.exp_nat_mul] at h1
      convert h1 using 2; unfold α0; push_cast; ring
    have hfin := (summable_exp_neg_mul_nat_succ_sq hα0).sum_le_tsum (range h) (fun _ _ => (exp_pos _).le)
    linarith
  exact hsum.trans (theta3_le hα0)

/-- Lower bound on `D_{2h}`. -/
lemma D_even_ge (h l : ℕ) (hh : 50 ≤ h) (hl : 12 ≤ l) (hupper : 3 * l < 5 * (2 * h + 1)) :
    let α0 := 2 * (l : ℝ) / (2 * (h : ℝ) + 1)
    let β0 := π ^ 2 / α0
    ((2 * h).choose h : ℝ) ^ l * Real.sqrt (π / α0) *
        (1 + 2 * exp (-β0) - 4 / (5 * (2 * (h : ℝ) + 1) * (l : ℝ))) ≤
      (∑ i ∈ range (2 * h + 1), ((2 * h).choose i : ℝ) ^ l) := by
  intro α0 β0
  have hα0 : 0 < α0 := by positivity
  have hα04 : 0 < α0 / 4 := by positivity
  rw [even_row_decomp h l, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let J := h / 3
  have hJh : J ≤ h := Nat.div_le_self h 3
  have hsub : ∑ j ∈ range J, (((2 * h).choose (h + (j + 1)) : ℝ) / ((2 * h).choose h : ℝ)) ^ l ≤
      ∑ j ∈ range h, (((2 * h).choose (h + (j + 1)) : ℝ) / ((2 * h).choose h : ℝ)) ^ l :=
    sum_le_sum_of_subset_of_nonneg (range_mono hJh) (fun _ _ _ => by positivity)
  have hlow : ∑ j ∈ range J, (exp (-α0 * ((j : ℝ) + 1) ^ 2) -
        3 / (8 * (2 * (h : ℝ) + 1) * (l : ℝ)) * exp (-(α0 / 4) * ((j : ℝ) + 1) ^ 2)) ≤
      ∑ j ∈ range J, (((2 * h).choose (h + (j + 1)) : ℝ) / ((2 * h).choose h : ℝ)) ^ l := by
    apply sum_le_sum; intro j hj
    have hjj : j + 1 ≤ J := by have := mem_range.mp hj; omega
    have h := even_choose_ratio_ge h (j + 1) l (by omega) hjj
    simpa [α0, Nat.cast_add, Nat.cast_one] using h
  rw [sum_sub_distrib, ← mul_sum] at hlow
  have hsplit := (summable_exp_neg_mul_nat_succ_sq hα0).sum_add_tsum_nat_add J
  have hth_eq : theta3 α0 = 1 + 2 * (∑ j ∈ range J, exp (-α0 * ((j : ℝ) + 1) ^ 2)) +
      2 * (∑' m : ℕ, exp (-α0 * (((J + 1 + m : ℕ) : ℝ)) ^ 2)) := by
    rw [theta3_eq_one_add_two_tsum hα0, ← hsplit]
    have hshift : (∑' m : ℕ, exp (-α0 * (((m + J : ℕ) : ℝ) + 1) ^ 2)) =
        ∑' m : ℕ, exp (-α0 * ((J + 1 + m : ℕ) : ℝ) ^ 2) := by
      congr 1; ext m; congr 1; push_cast; ring
    rw [hshift]; ring
  have hq_le : 2 * (∑ j ∈ range J, exp (-(α0 / 4) * ((j : ℝ) + 1) ^ 2)) ≤ theta3 (α0 / 4) := by
    rw [theta3_eq_one_add_two_tsum hα04]
    have := (summable_exp_neg_mul_nat_succ_sq hα04).sum_le_tsum (range J) (fun _ _ => (exp_pos _).le)
    linarith
  have hstep : 1 ≤ α0 * ((J : ℝ) + 1) := by
    have hJ : (h : ℝ) / 3 < (J : ℝ) + 1 := by
      have : h < 3 * (J + 1) := by unfold J; omega
      have hR : (h : ℝ) < 3 * ((J : ℝ) + 1) := by exact_mod_cast this
      linarith
    have hhR : (50 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    have hlR : (12 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    unfold α0
    calc (1 : ℝ) ≤ 2 * (l : ℝ) / (2 * (h : ℝ) + 1) * ((h : ℝ) / 3) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hJ.le (by positivity)
  have htail := tail_nat_le hα0 J hstep
  have herr := combined_err_le (n := 2 * (h : ℝ) + 1) hh hl le_rfl (by linarith) hupper
  have hth_ge := theta3_ge hα0
  have hq_mul : 3 / (8 * (2 * (h : ℝ) + 1) * (l : ℝ)) *
      (2 * ∑ j ∈ range J, exp (-(α0 / 4) * ((j : ℝ) + 1) ^ 2)) ≤
      3 / (8 * (2 * (h : ℝ) + 1) * (l : ℝ)) * theta3 (α0 / 4) :=
    mul_le_mul_of_nonneg_left hq_le (by positivity)
  dsimp only [α0, β0] at herr hth_ge htail hth_eq hq_mul hlow hsub ⊢
  nlinarith

/-- Upper bound on `D_{2h + 1}`. -/
lemma D_odd_le (h l : ℕ) (hl : 1 ≤ l) :
    let α1 := 2 * (l : ℝ) / (2 * (h : ℝ) + 2)
    let β1 := π ^ 2 / α1
    (∑ i ∈ range (2 * h + 2), ((2 * h + 1).choose i : ℝ) ^ l) ≤
      (2 : ℝ) ^ l * (1 - 1 / (2 * (h : ℝ) + 2)) ^ l * ((2 * h).choose h : ℝ) ^ l *
        exp ((l : ℝ) / (2 * (2 * (h : ℝ) + 2))) * Real.sqrt (π / α1) *
        (1 - 2 * exp (-β1) + 2 * exp (-4 * β1)) := by
  intro α1 β1
  have hα1 : 0 < α1 := by positivity
  have h1m : 0 ≤ 1 - 1 / (2 * (h : ℝ) + 2) := by
    have : 1 / (2 * (h : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith
  rw [odd_row_decomp h l]
  have hsum : 2 * ∑ m ∈ range (h + 1), (((2 * h + 1).choose (h - m) : ℝ) / ((2 * h + 1).choose h : ℝ)) ^ l ≤
      exp ((l : ℝ) / (2 * (2 * (h : ℝ) + 2))) * theta2 α1 := by
    rw [theta2_eq_two_tsum hα1]
    have hterm : ∑ m ∈ range (h + 1), (((2 * h + 1).choose (h - m) : ℝ) / ((2 * h + 1).choose h : ℝ)) ^ l ≤
        exp ((l : ℝ) / (2 * (2 * (h : ℝ) + 2))) *
          ∑ m ∈ range (h + 1), exp (-α1 * ((m : ℝ) + 1 / 2) ^ 2) := by
      rw [mul_sum]
      apply sum_le_sum; intro m hm
      have hmh : m ≤ h := Nat.lt_succ_iff.mp (mem_range.mp hm)
      have h1 := pow_le_pow_left₀ (by positivity) (odd_choose_ratio_le h m hmh) l
      rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul] at h1
      refine h1.trans_eq ?_
      congr 1
      · congr 1; ring
      · congr 1; unfold α1; ring
    have hfin := (summable_exp_neg_mul_nat_half_sq hα1).sum_le_tsum (range (h + 1)) (fun _ _ => (exp_pos _).le)
    nlinarith [exp_pos ((l : ℝ) / (2 * (2 * (h : ℝ) + 2)))]
  have hth := theta2_le hα1
  have hcomb : 2 * ∑ m ∈ range (h + 1), (((2 * h + 1).choose (h - m) : ℝ) / ((2 * h + 1).choose h : ℝ)) ^ l ≤
      exp ((l : ℝ) / (2 * (2 * (h : ℝ) + 2))) *
        (Real.sqrt (π / α1) * (1 - 2 * exp (-β1) + 2 * exp (-4 * β1))) :=
    hsum.trans (mul_le_mul_of_nonneg_left hth (exp_pos _).le)
  have hpref : 0 ≤ (2 : ℝ) ^ l * (1 - 1 / (2 * (h : ℝ) + 2)) ^ l * ((2 * h).choose h : ℝ) ^ l := by
    positivity
  have hmul := mul_le_mul_of_nonneg_left hcomb hpref
  linarith [show (2 : ℝ) ^ l * (1 - 1 / (2 * (h : ℝ) + 2)) ^ l * ((2 * h).choose h : ℝ) ^ l *
      (exp ((l : ℝ) / (2 * (2 * (h : ℝ) + 2))) *
        (Real.sqrt (π / α1) * (1 - 2 * exp (-β1) + 2 * exp (-4 * β1)))) =
      (2 : ℝ) ^ l * (1 - 1 / (2 * (h : ℝ) + 2)) ^ l * ((2 * h).choose h : ℝ) ^ l *
        exp ((l : ℝ) / (2 * (2 * (h : ℝ) + 2))) * Real.sqrt (π / α1) *
        (1 - 2 * exp (-β1) + 2 * exp (-4 * β1)) by ring]

/-- Lower bound on `D_{2h + 1}`. -/
lemma D_odd_ge (h l : ℕ) (hh : 50 ≤ h) (hl : 12 ≤ l) (hupper : 3 * l < 5 * (2 * h + 1)) :
    let α1 := 2 * (l : ℝ) / (2 * (h : ℝ) + 2)
    let β1 := π ^ 2 / α1
    (2 : ℝ) ^ l * (1 - 1 / (2 * (h : ℝ) + 2)) ^ l * ((2 * h).choose h : ℝ) ^ l *
        exp ((l : ℝ) / (2 * (2 * (h : ℝ) + 2))) * Real.sqrt (π / α1) *
        (1 - 2 * exp (-β1) - 4 / (5 * (2 * (h : ℝ) + 2) * (l : ℝ))) ≤
      (∑ i ∈ range (2 * h + 2), ((2 * h + 1).choose i : ℝ) ^ l) := by
  intro α1 β1
  have hα1 : 0 < α1 := by positivity
  have hα14 : 0 < α1 / 4 := by positivity
  have h1m : 0 ≤ 1 - 1 / (2 * (h : ℝ) + 2) := by
    have : 1 / (2 * (h : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith
  rw [odd_row_decomp h l]
  let J := h / 3
  have hJh : J + 1 ≤ h + 1 := by unfold J; omega
  have hsub : ∑ m ∈ range (J + 1), (((2 * h + 1).choose (h - m) : ℝ) / ((2 * h + 1).choose h : ℝ)) ^ l ≤
      ∑ m ∈ range (h + 1), (((2 * h + 1).choose (h - m) : ℝ) / ((2 * h + 1).choose h : ℝ)) ^ l :=
    sum_le_sum_of_subset_of_nonneg (range_mono hJh) (fun _ _ _ => by positivity)
  have hlow : exp ((l : ℝ) / (2 * (2 * (h : ℝ) + 2))) *
        ∑ m ∈ range (J + 1), (exp (-α1 * ((m : ℝ) + 1 / 2) ^ 2) -
          3 / (8 * (2 * (h : ℝ) + 2) * (l : ℝ)) * exp (-(α1 / 4) * ((m : ℝ) + 1 / 2) ^ 2)) ≤
      ∑ m ∈ range (J + 1), (((2 * h + 1).choose (h - m) : ℝ) / ((2 * h + 1).choose h : ℝ)) ^ l := by
    rw [mul_sum]
    apply sum_le_sum; intro m hm
    have hmm : m ≤ J := Nat.lt_succ_iff.mp (mem_range.mp hm)
    exact odd_choose_ratio_ge h m l (by omega) hmm
  rw [sum_sub_distrib, ← mul_sum] at hlow
  have hsplit := (summable_exp_neg_mul_nat_half_sq hα1).sum_add_tsum_nat_add (J + 1)
  have hth_eq : theta2 α1 = 2 * (∑ m ∈ range (J + 1), exp (-α1 * ((m : ℝ) + 1 / 2) ^ 2)) +
      2 * (∑' r : ℕ, exp (-α1 * (((J + 1 + r : ℕ) : ℝ) + 1 / 2) ^ 2)) := by
    rw [theta2_eq_two_tsum hα1, ← hsplit]
    have hshift : (∑' r : ℕ, exp (-α1 * (((r + (J + 1) : ℕ) : ℝ) + 1 / 2) ^ 2)) =
        ∑' r : ℕ, exp (-α1 * (((J + 1 + r : ℕ) : ℝ) + 1 / 2) ^ 2) := by
      congr 1; ext r; congr 1; push_cast; ring
    rw [hshift]; ring
  have hq_le : 2 * (∑ m ∈ range (J + 1), exp (-(α1 / 4) * ((m : ℝ) + 1 / 2) ^ 2)) ≤ theta3 (α1 / 4) := by
    have h2 : 2 * (∑ m ∈ range (J + 1), exp (-(α1 / 4) * ((m : ℝ) + 1 / 2) ^ 2)) ≤ theta2 (α1 / 4) := by
      rw [theta2_eq_two_tsum hα14]
      have := (summable_exp_neg_mul_nat_half_sq hα14).sum_le_tsum (range (J + 1)) (fun _ _ => (exp_pos _).le)
      linarith
    have h23 : theta2 (α1 / 4) ≤ theta3 (α1 / 4) := by
      have hu := theta2_le hα14
      have hl' := theta3_ge hα14
      have hb : 0 < π ^ 2 / (α1 / 4) := div_pos (sq_pos_of_pos pi_pos) hα14
      have he1 : exp (-4 * (π ^ 2 / (α1 / 4))) ≤ exp (-(π ^ 2 / (α1 / 4))) :=
        exp_le_exp.mpr (by linarith)
      nlinarith [Real.sqrt_nonneg (π / (α1 / 4)), exp_pos (-(π ^ 2 / (α1 / 4)))]
    linarith
  have hstep : 1 ≤ α1 * ((J : ℝ) + 1) := by
    have hJ : (h : ℝ) / 3 < (J : ℝ) + 1 := by
      have : h < 3 * (J + 1) := by unfold J; omega
      have hR : (h : ℝ) < 3 * ((J : ℝ) + 1) := by exact_mod_cast this
      linarith
    have hhR : (50 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    have hlR : (12 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    unfold α1
    calc (1 : ℝ) ≤ 2 * (l : ℝ) / (2 * (h : ℝ) + 2) * ((h : ℝ) / 3) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hJ.le (by positivity)
  have htail := tail_half_le hα1 J hstep
  have herr := combined_err_le (n := 2 * (h : ℝ) + 2) hh hl (by linarith) le_rfl hupper
  have hth_ge := theta2_ge hα1
  have hq_mul : 3 / (8 * (2 * (h : ℝ) + 2) * (l : ℝ)) *
      (2 * ∑ m ∈ range (J + 1), exp (-(α1 / 4) * ((m : ℝ) + 1 / 2) ^ 2)) ≤
      3 / (8 * (2 * (h : ℝ) + 2) * (l : ℝ)) * theta3 (α1 / 4) :=
    mul_le_mul_of_nonneg_left hq_le (by positivity)
  have hinner : Real.sqrt (π / α1) * (1 - 2 * exp (-β1) - 4 / (5 * (2 * (h : ℝ) + 2) * (l : ℝ))) ≤
      2 * (∑ m ∈ range (J + 1), exp (-α1 * ((m : ℝ) + 1 / 2) ^ 2) -
        3 / (8 * (2 * (h : ℝ) + 2) * (l : ℝ)) *
          ∑ m ∈ range (J + 1), exp (-(α1 / 4) * ((m : ℝ) + 1 / 2) ^ 2)) := by
    dsimp only [α1, β1] at herr hth_ge htail hth_eq hq_mul ⊢
    nlinarith
  have hcomb : exp ((l : ℝ) / (2 * (2 * (h : ℝ) + 2))) *
      (Real.sqrt (π / α1) * (1 - 2 * exp (-β1) - 4 / (5 * (2 * (h : ℝ) + 2) * (l : ℝ)))) ≤
      2 * ∑ m ∈ range (h + 1), (((2 * h + 1).choose (h - m) : ℝ) / ((2 * h + 1).choose h : ℝ)) ^ l := by
    have h1 := mul_le_mul_of_nonneg_left hinner (exp_pos ((l : ℝ) / (2 * (2 * (h : ℝ) + 2)))).le
    linarith
  have hpref : 0 ≤ (2 : ℝ) ^ l * (1 - 1 / (2 * (h : ℝ) + 2)) ^ l * ((2 * h).choose h : ℝ) ^ l := by
    positivity
  have hmul := mul_le_mul_of_nonneg_left hcomb hpref
  linarith [show (2 : ℝ) ^ l * (1 - 1 / (2 * (h : ℝ) + 2)) ^ l * ((2 * h).choose h : ℝ) ^ l *
      (exp ((l : ℝ) / (2 * (2 * (h : ℝ) + 2))) *
        (Real.sqrt (π / α1) * (1 - 2 * exp (-β1) - 4 / (5 * (2 * (h : ℝ) + 2) * (l : ℝ))))) =
      (2 : ℝ) ^ l * (1 - 1 / (2 * (h : ℝ) + 2)) ^ l * ((2 * h).choose h : ℝ) ^ l *
        exp ((l : ℝ) / (2 * (2 * (h : ℝ) + 2))) * Real.sqrt (π / α1) *
        (1 - 2 * exp (-β1) - 4 / (5 * (2 * (h : ℝ) + 2) * (l : ℝ))) by ring]

/-- Numerator ratio lower bound: `2^l * (1 - 1/(2k+2))^l * N_k ≤ N_{k+1}`. -/
lemma N_ratio_lower (k l : ℕ) (_hl : 1 ≤ l) :
    (2 : ℝ) ^ l * (1 - 1 / (2 * (k : ℝ) + 2)) ^ l *
        (∑ i ∈ range (k + 1), ((3 * k + 1).choose i : ℝ) ^ l) ≤
      ∑ i ∈ range (k + 2), ((3 * k + 1).choose i : ℝ) ^ l := by
  let r : ℝ := (2 * (k : ℝ) + 1) / ((k : ℝ) + 1)
  have hr_eq : (2 : ℝ) * (1 - 1 / (2 * (k : ℝ) + 2)) = r := by
    unfold r; field_simp [show (k : ℝ) + 1 ≠ 0 by positivity, show 2 * (k : ℝ) + 2 ≠ 0 by positivity] <;> ring
  rw [← mul_pow, hr_eq, sum_range_succ (fun i => ((3 * k + 1).choose i : ℝ) ^ l) (k + 1)]
  have hstep : ∀ i ∈ range k,
      r * ((3 * k + 1).choose i : ℝ) ≤ ((3 * k + 1).choose (i + 1) : ℝ) := by
    intro i hi
    have hik : i < k := mem_range.mp hi
    have hch := Nat.choose_succ_right_eq (3 * k + 1) i
    have hR : ((3 * k + 1).choose (i + 1) : ℝ) * ((i : ℝ) + 1) =
        ((3 * k + 1).choose i : ℝ) * (3 * (k : ℝ) + 1 - (i : ℝ)) := by
      have hcast : ((3 * k + 1).choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) =
          ((3 * k + 1).choose i : ℝ) * ((3 * k + 1 - i : ℕ) : ℝ) := by exact_mod_cast hch
      rw [Nat.cast_sub (by omega)] at hcast; push_cast at hcast; linarith
    unfold r
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hiR : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show i + 1 ≤ k by omega)
    have hineq : (2 * (k : ℝ) + 1) * ((i : ℝ) + 1) ≤ ((k : ℝ) + 1) * (3 * (k : ℝ) + 1 - (i : ℝ)) := by
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hineq (Nat.cast_nonneg ((3 * k + 1).choose i))
    have hpos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    nlinarith
  have hlast : r * ((3 * k + 1).choose k : ℝ) = ((3 * k + 1).choose (k + 1) : ℝ) := by
    have hch := Nat.choose_succ_right_eq (3 * k + 1) k
    rw [show 3 * k + 1 - k = 2 * k + 1 by omega] at hch
    have hR : ((3 * k + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) =
        ((3 * k + 1).choose k : ℝ) * (2 * (k : ℝ) + 1) := by exact_mod_cast hch
    unfold r; field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]; linarith
  rw [mul_sum, sum_range_succ (fun i => r ^ l * ((3 * k + 1).choose i : ℝ) ^ l) k]
  have hlast_pow : r ^ l * ((3 * k + 1).choose k : ℝ) ^ l = ((3 * k + 1).choose (k + 1) : ℝ) ^ l := by
    rw [← mul_pow, hlast]
  rw [hlast_pow]
  have hpre : ∑ i ∈ range k, r ^ l * ((3 * k + 1).choose i : ℝ) ^ l ≤
      ∑ i ∈ range (k + 1), ((3 * k + 1).choose i : ℝ) ^ l := by
    calc ∑ i ∈ range k, r ^ l * ((3 * k + 1).choose i : ℝ) ^ l
        ≤ ∑ i ∈ range k, ((3 * k + 1).choose (i + 1) : ℝ) ^ l := by
          apply sum_le_sum; intro i hi
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by positivity) (hstep i hi) l
      _ ≤ 1 + ∑ i ∈ range k, ((3 * k + 1).choose (i + 1) : ℝ) ^ l := by linarith
      _ = ∑ i ∈ range (k + 1), ((3 * k + 1).choose i : ℝ) ^ l := by
          rw [sum_range_succ']; simp [add_comm]
  linarith

/-- Numerator ratio upper bound using just the last term `C(3k+1, k)^l ≤ N_k`. -/
lemma N_ratio_upper (k l : ℕ) :
    (∑ i ∈ range (k + 2), ((3 * k + 1).choose i : ℝ) ^ l) ≤
      (2 : ℝ) ^ l * (1 - 1 / (2 * (k : ℝ) + 2)) ^ l *
        (1 + (((k : ℝ) + 1) / (2 * (k : ℝ) + 1)) ^ l) *
        (∑ i ∈ range (k + 1), ((3 * k + 1).choose i : ℝ) ^ l) := by
  have hr_eq : (2 : ℝ) * (1 - 1 / (2 * (k : ℝ) + 2)) = (2 * (k : ℝ) + 1) / ((k : ℝ) + 1) := by
    field_simp [show (k : ℝ) + 1 ≠ 0 by positivity, show 2 * (k : ℝ) + 2 ≠ 0 by positivity] <;> ring
  have hinv : ((2 * (k : ℝ) + 1) / ((k : ℝ) + 1)) ^ l *
      (((k : ℝ) + 1) / (2 * (k : ℝ) + 1)) ^ l = 1 := by
    rw [← mul_pow]
    have : ((2 * (k : ℝ) + 1) / ((k : ℝ) + 1)) * (((k : ℝ) + 1) / (2 * (k : ℝ) + 1)) = 1 := by
      field_simp [show (k : ℝ) + 1 ≠ 0 by positivity, show 2 * (k : ℝ) + 1 ≠ 0 by positivity]
    rw [this, one_pow]
  rw [← mul_pow, hr_eq, mul_add, mul_one, hinv]
  rw [sum_range_succ (fun i => ((3 * k + 1).choose i : ℝ) ^ l) (k + 1), add_mul, one_mul]
  have hlast : ((3 * k + 1).choose (k + 1) : ℝ) =
      ((2 * (k : ℝ) + 1) / ((k : ℝ) + 1)) * ((3 * k + 1).choose k : ℝ) := by
    have hch := Nat.choose_succ_right_eq (3 * k + 1) k
    rw [show 3 * k + 1 - k = 2 * k + 1 by omega] at hch
    have hR : ((3 * k + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) =
        ((3 * k + 1).choose k : ℝ) * (2 * (k : ℝ) + 1) := by exact_mod_cast hch
    field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]; linarith
  have hterm : ((3 * k + 1).choose k : ℝ) ^ l ≤
      ∑ i ∈ range (k + 1), ((3 * k + 1).choose i : ℝ) ^ l := by
    rw [sum_range_succ]
    have : 0 ≤ ∑ i ∈ range k, ((3 * k + 1).choose i : ℝ) ^ l :=
      sum_nonneg fun _ _ => by positivity
    linarith
  rw [hlast, mul_pow]
  have := mul_le_mul_of_nonneg_left hterm (by positivity : (0 : ℝ) ≤ ((2 * (k : ℝ) + 1) / ((k : ℝ) + 1)) ^ l)
  linarith

/-! ## Section 5: Master Descent and Master Ascent Theorems -/

/-- Master Descent criterion for even `k = 2 * h ≥ 100`, `l ≥ 12`, `3 * l < 5 * (k + 1)`. -/
theorem master_descent (h l : ℕ) (hh : 50 ≤ h) (hl : 12 ≤ l) (hupper : 3 * l < 5 * (2 * h + 1))
    (hcond :
      let k : ℝ := 2 * (h : ℝ)
      let β0 := π ^ 2 * (k + 1) / (2 * (l : ℝ))
      let β1 := π ^ 2 * (k + 2) / (2 * (l : ℝ))
      (1 - 1 / (2 * k + 2)) ^ l * (1 + ((k + 1) / (2 * k + 1)) ^ l) *
          (1 + 2 * exp (-β0) / (1 - exp (-3 * β0))) <
        (1 - 1 / (k + 2)) ^ l * exp ((l : ℝ) / (2 * (k + 2))) * Real.sqrt ((k + 2) / (k + 1)) *
          (1 - 2 * exp (-β1) - 4 / (5 * (k + 2) * (l : ℝ)))) :
    (∑ i ∈ range (2 * h + 2), ((3 * (2 * h) + 1).choose i) ^ l) *
        (∑ i ∈ range (2 * h + 1), ((2 * h).choose i) ^ l) <
      (∑ i ∈ range (2 * h + 1), ((3 * (2 * h) + 1).choose i) ^ l) *
        (∑ i ∈ range (2 * h + 2), ((2 * h + 1).choose i) ^ l) := by
  suffices hR : (∑ i ∈ range (2 * h + 2), ((3 * (2 * h) + 1).choose i : ℝ) ^ l) *
        (∑ i ∈ range (2 * h + 1), ((2 * h).choose i : ℝ) ^ l) <
      (∑ i ∈ range (2 * h + 1), ((3 * (2 * h) + 1).choose i : ℝ) ^ l) *
        (∑ i ∈ range (2 * h + 2), ((2 * h + 1).choose i : ℝ) ^ l) by
    exact_mod_cast hR
  let k : ℝ := 2 * (h : ℝ)
  let α0 := 2 * (l : ℝ) / (k + 1)
  let α1 := 2 * (l : ℝ) / (k + 2)
  let β0 := π ^ 2 * (k + 1) / (2 * (l : ℝ))
  let β1 := π ^ 2 * (k + 2) / (2 * (l : ℝ))
  have hβ0 : π ^ 2 / α0 = β0 := by
    unfold α0 β0; field_simp [show k + 1 ≠ 0 by unfold k; positivity] <;> ring
  have hβ1 : π ^ 2 / α1 = β1 := by
    unfold α1 β1; field_simp [show k + 2 ≠ 0 by unfold k; positivity] <;> ring
  have hsq : Real.sqrt (π / α1) = Real.sqrt ((k + 2) / (k + 1)) * Real.sqrt (π / α0) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1; unfold α0 α1
    field_simp [show k + 1 ≠ 0 by unfold k; positivity, show k + 2 ≠ 0 by unfold k; positivity,
      show (l : ℝ) ≠ 0 by positivity] <;> ring
  have hN := N_ratio_upper (2 * h) l
  have hD0 := D_even_le h l (by omega)
  have hD1 := D_odd_ge h l hh hl hupper
  dsimp only at hD0 hD1 hcond
  have hD0' : (∑ i ∈ range (2 * h + 1), ((2 * h).choose i : ℝ) ^ l) ≤
      ((2 * h).choose h : ℝ) ^ l * Real.sqrt (π / α0) *
        (1 + 2 * exp (-β0) / (1 - exp (-3 * β0))) := by
    have := hD0
    rw [show 2 * (h : ℝ) + 1 = k + 1 from rfl, show 2 * (l : ℝ) / (k + 1) = α0 from rfl, hβ0] at this
    exact this
  have hD1' : (2 : ℝ) ^ l * (1 - 1 / (k + 2)) ^ l * ((2 * h).choose h : ℝ) ^ l *
        exp ((l : ℝ) / (2 * (k + 2))) * Real.sqrt ((k + 2) / (k + 1)) * Real.sqrt (π / α0) *
        (1 - 2 * exp (-β1) - 4 / (5 * (k + 2) * (l : ℝ))) ≤
      (∑ i ∈ range (2 * h + 2), ((2 * h + 1).choose i : ℝ) ^ l) := by
    have := hD1
    rw [show 2 * (h : ℝ) + 2 = k + 2 from rfl] at this
    have hsq' : Real.sqrt (π / (2 * (l : ℝ) / (k + 2))) =
        Real.sqrt ((k + 2) / (k + 1)) * Real.sqrt (π / α0) := hsq
    rw [hsq', show π ^ 2 / (2 * (l : ℝ) / (k + 2)) = β1 from hβ1] at this
    linarith [show (2 : ℝ) ^ l * (1 - 1 / (k + 2)) ^ l * ((2 * h).choose h : ℝ) ^ l *
        exp ((l : ℝ) / (2 * (k + 2))) * (Real.sqrt ((k + 2) / (k + 1)) * Real.sqrt (π / α0)) *
        (1 - 2 * exp (-β1) - 4 / (5 * (k + 2) * (l : ℝ))) =
        (2 : ℝ) ^ l * (1 - 1 / (k + 2)) ^ l * ((2 * h).choose h : ℝ) ^ l *
        exp ((l : ℝ) / (2 * (k + 2))) * Real.sqrt ((k + 2) / (k + 1)) * Real.sqrt (π / α0) *
        (1 - 2 * exp (-β1) - 4 / (5 * (k + 2) * (l : ℝ))) by ring]
  have hNpos : 0 < ∑ i ∈ range (2 * h + 1), ((3 * (2 * h) + 1).choose i : ℝ) ^ l := by
    rw [sum_range_succ']
    have : 0 ≤ ∑ i ∈ range (2 * h), ((3 * (2 * h) + 1).choose (i + 1) : ℝ) ^ l :=
      sum_nonneg fun _ _ => by positivity
    simp only [Nat.choose_zero_right, Nat.cast_one, one_pow]; linarith
  have hCpos : 0 < ((2 * h).choose h : ℝ) ^ l := by
    exact pow_pos (by exact_mod_cast Nat.choose_pos (show h ≤ 2 * h by omega)) l
  have hSpos : 0 < Real.sqrt (π / α0) := Real.sqrt_pos.mpr (div_pos pi_pos (by positivity))
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
  have hfac_pos : 0 < (2 : ℝ) ^ l * ((2 * h).choose h : ℝ) ^ l * Real.sqrt (π / α0) *
      (∑ i ∈ range (2 * h + 1), ((3 * (2 * h) + 1).choose i : ℝ) ^ l) := by positivity
  have hstrict := mul_lt_mul_of_pos_left hcond hfac_pos
  have hD0_nn : 0 ≤ ∑ i ∈ range (2 * h + 1), ((2 * h).choose i : ℝ) ^ l :=
    sum_nonneg fun _ _ => by positivity
  have hN_cast : (∑ i ∈ range (2 * h + 2), ((3 * (2 * h) + 1).choose i : ℝ) ^ l) ≤
      (2 : ℝ) ^ l * (1 - 1 / (2 * k + 2)) ^ l * (1 + ((k + 1) / (2 * k + 1)) ^ l) *
        (∑ i ∈ range (2 * h + 1), ((3 * (2 * h) + 1).choose i : ℝ) ^ l) := by
    simpa [k, Nat.cast_mul, Nat.cast_ofNat] using hN
  have hN_nn : 0 ≤ (2 : ℝ) ^ l * (1 - 1 / (2 * k + 2)) ^ l * (1 + ((k + 1) / (2 * k + 1)) ^ l) *
      (∑ i ∈ range (2 * h + 1), ((3 * (2 * h) + 1).choose i : ℝ) ^ l) := by
    have : 0 ≤ 1 - 1 / (2 * k + 2) := by
      have : 1 / (2 * k + 2) ≤ 1 := div_le_one_of_le₀ (by unfold k; linarith) (by positivity)
      linarith
    positivity
  have hL : (∑ i ∈ range (2 * h + 2), ((3 * (2 * h) + 1).choose i : ℝ) ^ l) *
        (∑ i ∈ range (2 * h + 1), ((2 * h).choose i : ℝ) ^ l) ≤
      (2 : ℝ) ^ l * ((2 * h).choose h : ℝ) ^ l * Real.sqrt (π / α0) *
        (∑ i ∈ range (2 * h + 1), ((3 * (2 * h) + 1).choose i : ℝ) ^ l) *
        ((1 - 1 / (2 * k + 2)) ^ l * (1 + ((k + 1) / (2 * k + 1)) ^ l) *
          (1 + 2 * exp (-β0) / (1 - exp (-3 * β0)))) := by
    calc _ ≤ ((2 : ℝ) ^ l * (1 - 1 / (2 * k + 2)) ^ l * (1 + ((k + 1) / (2 * k + 1)) ^ l) *
              (∑ i ∈ range (2 * h + 1), ((3 * (2 * h) + 1).choose i : ℝ) ^ l)) *
            (((2 * h).choose h : ℝ) ^ l * Real.sqrt (π / α0) *
              (1 + 2 * exp (-β0) / (1 - exp (-3 * β0)))) :=
          mul_le_mul hN_cast hD0' hD0_nn hN_nn
      _ = _ := by ring
  have hR' : (2 : ℝ) ^ l * ((2 * h).choose h : ℝ) ^ l * Real.sqrt (π / α0) *
        (∑ i ∈ range (2 * h + 1), ((3 * (2 * h) + 1).choose i : ℝ) ^ l) *
        ((1 - 1 / (k + 2)) ^ l * exp ((l : ℝ) / (2 * (k + 2))) * Real.sqrt ((k + 2) / (k + 1)) *
          (1 - 2 * exp (-β1) - 4 / (5 * (k + 2) * (l : ℝ)))) ≤
      (∑ i ∈ range (2 * h + 1), ((3 * (2 * h) + 1).choose i : ℝ) ^ l) *
        (∑ i ∈ range (2 * h + 2), ((2 * h + 1).choose i : ℝ) ^ l) := by
    calc _ = (∑ i ∈ range (2 * h + 1), ((3 * (2 * h) + 1).choose i : ℝ) ^ l) *
            ((2 : ℝ) ^ l * (1 - 1 / (k + 2)) ^ l * ((2 * h).choose h : ℝ) ^ l *
              exp ((l : ℝ) / (2 * (k + 2))) * Real.sqrt ((k + 2) / (k + 1)) * Real.sqrt (π / α0) *
              (1 - 2 * exp (-β1) - 4 / (5 * (k + 2) * (l : ℝ)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hD1' hNpos.le
  exact (hL.trans_lt hstrict).trans_le hR'

/-- Master Ascent criterion for even `k = 2 * h ≥ 100`, `l ≥ 12`, `3 * l < 5 * (k + 1)`. -/
theorem master_ascent (h l : ℕ) (hh : 50 ≤ h) (hl : 12 ≤ l) (hupper : 3 * l < 5 * (2 * h + 1))
    (hcond :
      let k : ℝ := 2 * (h : ℝ)
      let β0 := π ^ 2 * (k + 1) / (2 * (l : ℝ))
      let β1 := π ^ 2 * (k + 2) / (2 * (l : ℝ))
      (1 - 1 / (k + 2)) ^ l * exp ((l : ℝ) / (2 * (k + 2))) * Real.sqrt ((k + 2) / (k + 1)) *
          (1 - 2 * exp (-β1) + 2 * exp (-4 * β1)) <
        (1 - 1 / (2 * k + 2)) ^ l * (1 + 2 * exp (-β0) - 4 / (5 * (k + 1) * (l : ℝ)))) :
    (∑ i ∈ range (2 * h + 1), ((3 * (2 * h) + 1).choose i) ^ l) *
        (∑ i ∈ range (2 * h + 2), ((2 * h + 1).choose i) ^ l) <
      (∑ i ∈ range (2 * h + 2), ((3 * (2 * h) + 1).choose i) ^ l) *
        (∑ i ∈ range (2 * h + 1), ((2 * h).choose i) ^ l) := by
  suffices hR : (∑ i ∈ range (2 * h + 1), ((3 * (2 * h) + 1).choose i : ℝ) ^ l) *
        (∑ i ∈ range (2 * h + 2), ((2 * h + 1).choose i : ℝ) ^ l) <
      (∑ i ∈ range (2 * h + 2), ((3 * (2 * h) + 1).choose i : ℝ) ^ l) *
        (∑ i ∈ range (2 * h + 1), ((2 * h).choose i : ℝ) ^ l) by
    exact_mod_cast hR
  let k : ℝ := 2 * (h : ℝ)
  let α0 := 2 * (l : ℝ) / (k + 1)
  let α1 := 2 * (l : ℝ) / (k + 2)
  let β0 := π ^ 2 * (k + 1) / (2 * (l : ℝ))
  let β1 := π ^ 2 * (k + 2) / (2 * (l : ℝ))
  have hβ0 : π ^ 2 / α0 = β0 := by
    unfold α0 β0; field_simp [show k + 1 ≠ 0 by unfold k; positivity] <;> ring
  have hβ1 : π ^ 2 / α1 = β1 := by
    unfold α1 β1; field_simp [show k + 2 ≠ 0 by unfold k; positivity] <;> ring
  have hsq : Real.sqrt (π / α1) = Real.sqrt ((k + 2) / (k + 1)) * Real.sqrt (π / α0) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1; unfold α0 α1
    field_simp [show k + 1 ≠ 0 by unfold k; positivity, show k + 2 ≠ 0 by unfold k; positivity,
      show (l : ℝ) ≠ 0 by positivity] <;> ring
  have hN := N_ratio_lower (2 * h) l (by omega)
  have hD0 := D_even_ge h l hh hl hupper
  have hD1 := D_odd_le h l (by omega)
  dsimp only at hD0 hD1 hcond
  have hD0' : ((2 * h).choose h : ℝ) ^ l * Real.sqrt (π / α0) *
        (1 + 2 * exp (-β0) - 4 / (5 * (k + 1) * (l : ℝ))) ≤
      (∑ i ∈ range (2 * h + 1), ((2 * h).choose i : ℝ) ^ l) := by
    have := hD0
    rw [show 2 * (h : ℝ) + 1 = k + 1 from rfl, show 2 * (l : ℝ) / (k + 1) = α0 from rfl, hβ0] at this
    exact this
  have hD1' : (∑ i ∈ range (2 * h + 2), ((2 * h + 1).choose i : ℝ) ^ l) ≤
      (2 : ℝ) ^ l * (1 - 1 / (k + 2)) ^ l * ((2 * h).choose h : ℝ) ^ l *
        exp ((l : ℝ) / (2 * (k + 2))) * Real.sqrt ((k + 2) / (k + 1)) * Real.sqrt (π / α0) *
        (1 - 2 * exp (-β1) + 2 * exp (-4 * β1)) := by
    have := hD1
    rw [show 2 * (h : ℝ) + 2 = k + 2 from rfl] at this
    rw [hsq, show π ^ 2 / (2 * (l : ℝ) / (k + 2)) = β1 from hβ1] at this
    linarith [show (2 : ℝ) ^ l * (1 - 1 / (k + 2)) ^ l * ((2 * h).choose h : ℝ) ^ l *
        exp ((l : ℝ) / (2 * (k + 2))) * (Real.sqrt ((k + 2) / (k + 1)) * Real.sqrt (π / α0)) *
        (1 - 2 * exp (-β1) + 2 * exp (-4 * β1)) =
        (2 : ℝ) ^ l * (1 - 1 / (k + 2)) ^ l * ((2 * h).choose h : ℝ) ^ l *
        exp ((l : ℝ) / (2 * (k + 2))) * Real.sqrt ((k + 2) / (k + 1)) * Real.sqrt (π / α0) *
        (1 - 2 * exp (-β1) + 2 * exp (-4 * β1)) by ring]
  have hNpos : 0 < ∑ i ∈ range (2 * h + 1), ((3 * (2 * h) + 1).choose i : ℝ) ^ l := by
    rw [sum_range_succ']
    have : 0 ≤ ∑ i ∈ range (2 * h), ((3 * (2 * h) + 1).choose (i + 1) : ℝ) ^ l :=
      sum_nonneg fun _ _ => by positivity
    simp only [Nat.choose_zero_right, Nat.cast_one, one_pow]; linarith
  have hCpos : 0 < ((2 * h).choose h : ℝ) ^ l := by
    exact pow_pos (by exact_mod_cast Nat.choose_pos (show h ≤ 2 * h by omega)) l
  have hSpos : 0 < Real.sqrt (π / α0) := Real.sqrt_pos.mpr (div_pos pi_pos (by positivity))
  have hfac_pos : 0 < (2 : ℝ) ^ l * ((2 * h).choose h : ℝ) ^ l * Real.sqrt (π / α0) *
      (∑ i ∈ range (2 * h + 1), ((3 * (2 * h) + 1).choose i : ℝ) ^ l) := by positivity
  have hstrict := mul_lt_mul_of_pos_left hcond hfac_pos
  have hN_cast : (2 : ℝ) ^ l * (1 - 1 / (2 * k + 2)) ^ l *
        (∑ i ∈ range (2 * h + 1), ((3 * (2 * h) + 1).choose i : ℝ) ^ l) ≤
      ∑ i ∈ range (2 * h + 2), ((3 * (2 * h) + 1).choose i : ℝ) ^ l := by
    simpa [k, Nat.cast_mul, Nat.cast_ofNat] using hN
  have hN_nn : 0 ≤ (2 : ℝ) ^ l * (1 - 1 / (2 * k + 2)) ^ l *
      (∑ i ∈ range (2 * h + 1), ((3 * (2 * h) + 1).choose i : ℝ) ^ l) := by
    have : 0 ≤ 1 - 1 / (2 * k + 2) := by
      have : 1 / (2 * k + 2) ≤ 1 := div_le_one_of_le₀ (by unfold k; linarith) (by positivity)
      linarith
    positivity
  have hD0_lo_nn : 0 ≤ ((2 * h).choose h : ℝ) ^ l * Real.sqrt (π / α0) *
      (1 + 2 * exp (-β0) - 4 / (5 * (k + 1) * (l : ℝ))) := by
    have hhR : (50 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    have hlR : (12 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    have : 4 / (5 * (k + 1) * (l : ℝ)) ≤ 1 := by
      rw [div_le_one (by unfold k; positivity)]; unfold k; nlinarith
    have : 0 ≤ 1 + 2 * exp (-β0) - 4 / (5 * (k + 1) * (l : ℝ)) := by
      linarith [exp_pos (-β0)]
    positivity
  have hL : (∑ i ∈ range (2 * h + 1), ((3 * (2 * h) + 1).choose i : ℝ) ^ l) *
        (∑ i ∈ range (2 * h + 2), ((2 * h + 1).choose i : ℝ) ^ l) ≤
      (2 : ℝ) ^ l * ((2 * h).choose h : ℝ) ^ l * Real.sqrt (π / α0) *
        (∑ i ∈ range (2 * h + 1), ((3 * (2 * h) + 1).choose i : ℝ) ^ l) *
        ((1 - 1 / (k + 2)) ^ l * exp ((l : ℝ) / (2 * (k + 2))) * Real.sqrt ((k + 2) / (k + 1)) *
          (1 - 2 * exp (-β1) + 2 * exp (-4 * β1))) := by
    calc _ ≤ (∑ i ∈ range (2 * h + 1), ((3 * (2 * h) + 1).choose i : ℝ) ^ l) *
            ((2 : ℝ) ^ l * (1 - 1 / (k + 2)) ^ l * ((2 * h).choose h : ℝ) ^ l *
              exp ((l : ℝ) / (2 * (k + 2))) * Real.sqrt ((k + 2) / (k + 1)) * Real.sqrt (π / α0) *
              (1 - 2 * exp (-β1) + 2 * exp (-4 * β1))) :=
          mul_le_mul_of_nonneg_left hD1' hNpos.le
      _ = _ := by ring
  have hR' : (2 : ℝ) ^ l * ((2 * h).choose h : ℝ) ^ l * Real.sqrt (π / α0) *
        (∑ i ∈ range (2 * h + 1), ((3 * (2 * h) + 1).choose i : ℝ) ^ l) *
        ((1 - 1 / (2 * k + 2)) ^ l * (1 + 2 * exp (-β0) - 4 / (5 * (k + 1) * (l : ℝ)))) ≤
      (∑ i ∈ range (2 * h + 2), ((3 * (2 * h) + 1).choose i : ℝ) ^ l) *
        (∑ i ∈ range (2 * h + 1), ((2 * h).choose i : ℝ) ^ l) := by
    calc _ = ((2 : ℝ) ^ l * (1 - 1 / (2 * k + 2)) ^ l *
              (∑ i ∈ range (2 * h + 1), ((3 * (2 * h) + 1).choose i : ℝ) ^ l)) *
            (((2 * h).choose h : ℝ) ^ l * Real.sqrt (π / α0) *
              (1 + 2 * exp (-β0) - 4 / (5 * (k + 1) * (l : ℝ)))) := by ring
      _ ≤ _ := mul_le_mul hN_cast hD0' hD0_lo_nn (sum_nonneg fun _ _ => by positivity)
  exact (hL.trans_lt hstrict).trans_le hR'

end SharpWindow

theorem OMA.solution :
    OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro h l hh hl hhi
  exact ⟨SharpWindow.master_descent h l hh hl hhi, SharpWindow.master_ascent h l hh hl hhi⟩
