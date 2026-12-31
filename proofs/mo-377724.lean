import OMAStatements.S_mo_377724
import Mathlib

-- Credit: @pankajarm

open MeasureTheory ProbabilityTheory Set Measure Real ENNReal Pointwise in

theorem OMA.solution : type_of% @OMA.S_mo_377724.main := by
  intro X h0 hd hd0 hlc
  let g : ℝ → ℝ := fun x => x / √(1 + x ^ 2)
  have hX : X (1 / 2) = g := funext fun x => by
    let Y : ℝ → ℝ := fun s => x / √(1 + 2 * s * x ^ 2)
    have h1 : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s => X s x - Y s)
        (-X t x ^ 3 - -Y t ^ 3) (Ici 0) t := fun t (ht : 0 ≤ t) => by
      have hs : 0 < √(1 + 2 * t * x ^ 2) := by positivity
      refine HasDerivWithinAt.sub ?_ (((hasDerivAt_const t x).div
        ((((hasDerivAt_id' t).const_mul 2).mul_const (x ^ 2)).const_add 1 |>.sqrt (by positivity))
        hs.ne').congr_deriv (by simp only [Y]; field_simp; ring)).hasDerivWithinAt
      have e : ∀ y, deriv OMA.S_mo_377724.f y = y ^ 3 := fun y =>
        (((hasDerivAt_pow 4 y).div_const 4).congr_deriv (by norm_num)).deriv
      rw [← e]
      rcases ht.lt_or_eq with h | rfl
      exacts [(hd x t h).hasDerivWithinAt, by rw [h0]; exact hd0 x]
    have h2 := fun t ht => (h1 t ht).mul (h1 t ht)
    have := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t ht => (h2 t ht).continuousWithinAt)
      (fun t ht => (h2 t (interior_subset ht)).mono interior_subset)
      (fun t _ => by
        nlinarith [mul_nonneg (sq_nonneg (X t x - Y t)) (sq_nonneg (X t x + Y t / 2)),
          mul_nonneg (sq_nonneg (X t x - Y t)) (sq_nonneg (Y t))])
      self_mem_Ici (show (1 / 2 : ℝ) ∈ Ici 0 by norm_num) (by norm_num)
    simpa [g, Y, h0, ← sq, sub_eq_zero] using this
  rw [hX] at hlc
  have hm : Measurable g := by fun_prop
  have sym : ∀ s, MeasurableSet s →
      map g (gaussianReal 0 1) (-s) = map g (gaussianReal 0 1) s := fun s hs => by
    rw [map_apply hm hs.neg, map_apply hm hs]
    conv_rhs => rw [← neg_zero, ← gaussianReal_map_neg, map_apply measurable_neg (hm hs)]
    congr 1; ext; simp [g, neg_div]
  have key := hlc (Icc (5 / 13) (3 / 5)) (-Icc (5 / 13) (3 / 5)) measurableSet_Icc
    measurableSet_Icc.neg (1 / 2) (by norm_num) (by norm_num)
  rw [sym _ measurableSet_Icc, ← ENNReal.rpow_add_of_nonneg, add_sub_cancel, ENNReal.rpow_one] at key
  obtain ⟨k, hk, e⟩ : ∃ k > (0 : ℝ), ∀ x, gaussianPDF 0 1 x = .ofReal (k * exp (-x ^ 2 / 2)) :=
    ⟨(√(2 * π))⁻¹, by positivity, fun x => by simp [gaussianPDF, gaussianPDFReal]⟩
  have h : .ofReal (k * exp (-(9 / 32))) * volume (Icc (5 / 12 : ℝ) (3 / 4))
      ≤ .ofReal k * volume (Icc (-(11 / 100) : ℝ) (11 / 100)) := by
    rw [← setLIntegral_const, ← setLIntegral_const]
    refine (setLIntegral_mono (measurable_gaussianPDF 0 1) fun x hx => ?_).trans ?_
    · rw [e]; exact ofReal_le_ofReal (by gcongr; nlinarith [hx.1, hx.2])
    rw [← gaussianReal_apply 0 one_ne_zero]
    refine (measure_mono (t := g ⁻¹' Icc (5 / 13) (3 / 5)) fun x hx => ?_).trans ?_
    · have hp : 0 < √(1 + x ^ 2) := by positivity
      have := sq_sqrt (show 0 ≤ 1 + x ^ 2 by positivity)
      exact ⟨(le_div_iff₀ hp).2 (by nlinarith [hx.1, hx.2]),
        (div_le_iff₀ hp).2 (by nlinarith [hx.1, hx.2])⟩
    rw [← map_apply hm measurableSet_Icc]
    refine key.trans ((measure_mono (t := Icc (-(7 / 65)) (7 / 65)) ?_).trans ?_)
    · rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      constructor <;> dsimp <;> linarith [ha.1, ha.2, hb.1, hb.2]
    rw [map_apply hm measurableSet_Icc, gaussianReal_apply 0 one_ne_zero]
    refine (lintegral_mono_set (t := Icc (-(11 / 100)) (11 / 100)) fun x hx => ?_).trans
      (setLIntegral_mono measurable_const fun x _ => ?_)
    · have : g x ^ 2 * (1 + x ^ 2) = x ^ 2 := by
        rw [div_pow, sq_sqrt (by positivity), div_mul_cancel₀ _ (by positivity)]
      exact abs_le_of_sq_le_sq' (by nlinarith [sq_le_sq' hx.1 hx.2, sq_nonneg x]) (by norm_num)
    rw [e]; exact ofReal_le_ofReal
      (mul_le_of_le_one_right hk.le (exp_le_one_iff.2 (by nlinarith)))
  rw [volume_Icc, volume_Icc, ← ofReal_mul (by positivity), ← ofReal_mul hk.le,
    ofReal_le_ofReal_iff (by positivity)] at h
  nlinarith [add_one_le_exp (-(9 / 32) : ℝ)]
  all_goals norm_num
