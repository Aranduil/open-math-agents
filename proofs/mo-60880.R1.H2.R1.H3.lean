import OMAReductions.R_mo_60880_R1_H2_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra)
-- Disk lemma adapted from constantterm/gln (Apache-2.0).
-- Source: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Clauses/LFunctions/Growth/LindelofHypothesis.lean#L9-L143

open Complex Filter Metric Topology
namespace WeightAspect
theorem three_circles {f : ℂ → ℂ} {r₁ r₂ r₃ R A B θ : ℝ} (h₁ : 0 < r₁) (h₁₃ : r₁ < r₃) (h₂₃ : r₂ ≤ r₃) (hR : r₃ < R)
    (hf : DifferentiableOn ℂ f (ball 0 R)) (hA : 1 ≤ A) (hB : 1 ≤ B) (hθ : 0 ≤ θ)
    (hr : Real.log r₂ - Real.log r₁ ≤ θ * (Real.log r₃ - Real.log r₁))
    (ha : ∀ z, ‖z‖ ≤ r₁ → ‖f z‖ ≤ A) (hb : ∀ z, ‖z‖ ≤ r₃ → ‖f z‖ ≤ B) (z : ℂ) (hz : ‖z‖ ≤ r₂) :
    ‖f z‖ ≤ A * B ^ θ := by
  have hBθ : 1 ≤ B ^ θ := Real.one_le_rpow hB hθ
  rcases le_or_gt ‖z‖ r₁ with h | h
  · exact (ha z h).trans (by nlinarith)
  have h₃ : 0 < r₃ := h₁.trans h₁₃
  have hz0 : 0 < ‖z‖ := h₁.trans h
  have hlu : Real.log r₁ < Real.log r₃ := Real.log_lt_log h₁ h₁₃
  have hn : ∀ (w : ℂ) (r : ℝ), 0 < r → w.re ≤ Real.log r → ‖exp w‖ ≤ r := fun w r hr0 hw => by
    rw [norm_exp]
    exact (Real.exp_le_exp.2 hw).trans (Real.exp_log hr0).le
  have hl : Real.log r₁ ≤ Real.log ‖z‖ := Real.log_le_log h₁ h.le
  have hm : Real.log ‖z‖ ≤ Real.log r₂ := Real.log_le_log hz0 hz
  have hu : Real.log ‖z‖ ≤ Real.log r₃ := Real.log_le_log hz0 (hz.trans h₂₃)
  have key := HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip' (f := fun w => f (exp w)) (z := log z)
    (a := A) (b := B) hlu (show (log z).re ∈ Set.Icc _ _ by rw [log_re]; exact ⟨hl, hu⟩)
    (by
      apply DifferentiableOn.diffContOnCl
      refine hf.comp differentiable_exp.differentiableOn fun w hw => ?_
      rw [HadamardThreeLines.verticalStrip, closure_preimage_re, closure_Ioo hlu.ne] at hw
      exact mem_ball_zero_iff.2 ((hn w r₃ h₃ hw.2).trans_lt hR))
    ⟨B, by
      rintro _ ⟨w, hw, rfl⟩
      exact hb _ (hn w r₃ h₃ hw.2)⟩
    (fun w hw => ha _ (hn w r₁ h₁ (le_of_eq hw))) (fun w hw => hb _ (hn w r₃ h₃ (le_of_eq hw)))
  rw [exp_log (norm_pos_iff.1 hz0), log_re] at key
  have hd : 0 < Real.log r₃ - Real.log r₁ := sub_pos.2 hlu
  have e₀ : 0 ≤ (Real.log ‖z‖ - Real.log r₁) / (Real.log r₃ - Real.log r₁) := div_nonneg (sub_nonneg.2 hl) hd.le
  have e₁ : (Real.log ‖z‖ - Real.log r₁) / (Real.log r₃ - Real.log r₁) ≤ θ := (div_le_iff₀ hd).2 (by linarith)
  refine key.trans (mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le hB e₁) (by positivity) (by linarith))
  exact (Real.rpow_le_rpow_of_exponent_le hA (by linarith)).trans (Real.rpow_one A).le

theorem exists_log_ball {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball 0 R))
    (h0 : ∀ z ∈ ball (0 : ℂ) R, f z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 R) ∧ g 0 = 0 ∧ ∀ z ∈ ball (0 : ℂ) R, f z = f 0 * exp (g z) := by
  have hq : DifferentiableOn ℂ (fun z => deriv f z / f z) (ball 0 R) := (hf.deriv isOpen_ball).div hf h0
  obtain ⟨g, hg0, hg⟩ := hq.isExactOn_ball.with_val_at 0 0
  have hd : ∀ z ∈ ball (0 : ℂ) R, HasDerivAt (fun z => f z * exp (-g z)) 0 z := fun z hz => by
    have h := (hf.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.fun_mul (hg z hz).fun_neg.cexp
    have := h0 z hz
    have e : deriv f z * exp (-g z) + f z * (exp (-g z) * -(deriv f z / f z)) = 0 := by
      field_simp
      ring
    rwa [e] at h
  refine ⟨g, fun z hz => (hg z hz).differentiableAt.differentiableWithinAt, hg0, fun z hz => ?_⟩
  have h := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) R).isPreconnected
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt) (fun z hz => (hd z hz).deriv) hz (mem_ball_self hR)
  rw [hg0, neg_zero, exp_zero, mul_one] at h
  rw [← h, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]

theorem rpow_le_add_mul {c a η : ℝ} (hc : 0 < c) (ha : a < 1) (hη : 0 < η) :
    ∃ K : ℝ, ∀ X : ℝ, 1 ≤ X → c * X ^ a ≤ K + η * X := by
  have h := (tendsto_rpow_neg_atTop (sub_pos.2 ha)).eventually (ge_mem_nhds (div_pos hη hc))
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 h
  refine ⟨c * |X₀|, fun X hX => ?_⟩
  have hX0 : 0 < X := by linarith
  have h₁ : 0 ≤ c * |X₀| := by positivity
  have h₂ : 0 ≤ η * X := by positivity
  rcases le_total X₀ X with h' | h'
  · have e : X ^ a = X ^ (-(1 - a)) * X := by
      rw [← Real.rpow_add_one hX0.ne']
      congr 1
      ring
    have h₃ := (le_div_iff₀ hc).1 (hX₀ X h')
    rw [e]
    nlinarith
  · have h₃ : X ^ a ≤ |X₀| :=
      ((Real.rpow_le_rpow_of_exponent_le hX ha.le).trans (Real.rpow_one X).le).trans (h'.trans (le_abs_self _))
    nlinarith

theorem disc_bound {m η : ℝ} (hm : 1 ≤ m) (hη : 0 < η) : ∃ K : ℝ, ∀ (f : ℂ → ℂ) (X : ℝ), m ≤ X →
    DifferentiableOn ℂ f (ball 0 4) → (∀ z ∈ ball (0 : ℂ) (5 / 2), f z ≠ 0) → Real.exp (-m) ≤ ‖f 0‖ →
    (∀ z, ‖z‖ ≤ 1 → ‖f z‖ ≤ Real.exp m) → (∀ z, ‖z‖ ≤ 3 → ‖f z‖ ≤ Real.exp X) →
    ∀ z, ‖z‖ ≤ 5 / 2 → ‖f z‖ ≤ Real.exp (K + 2 * η * X) := by
  obtain ⟨r, hr₁, hr₂, hr⟩ : ∃ r : ℝ, 1 ≤ r ∧ r < 5 / 2 ∧ Real.log (5 / 2) - Real.log r ≤ η * (Real.log 3 - Real.log r) := by
    have hd : 0 < Real.log 3 - Real.log (5 / 2) := sub_pos.2 (Real.log_lt_log (by norm_num) (by norm_num))
    have he : Real.exp (-(η * (Real.log 3 - Real.log (5 / 2)))) < 1 := by
      rw [← Real.exp_zero, Real.exp_lt_exp]
      linarith [mul_pos hη hd]
    have hlt : max 1 (5 / 2 * Real.exp (-(η * (Real.log 3 - Real.log (5 / 2))))) < 5 / 2 := max_lt (by norm_num) (by linarith)
    refine ⟨_, le_max_left _ _, hlt, ?_⟩
    have h₁ := Real.log_le_log (by positivity) (le_max_right 1 (5 / 2 * Real.exp (-(η * (Real.log 3 - Real.log (5 / 2))))))
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h₁
    have h₂ := Real.log_le_log (by positivity) hlt.le
    nlinarith
  obtain ⟨δ, hδ, hδr⟩ : ∃ δ : ℝ, 0 < δ ∧ r = 5 / 2 - 2 * δ := ⟨(5 / 2 - r) / 2, by linarith, by ring⟩
  have hd : 0 < Real.log (5 / 2 - δ) - Real.log (1 / 2) := sub_pos.2 (Real.log_lt_log (by norm_num) (by linarith))
  obtain ⟨a, ha₀, ha₁, ha⟩ : ∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧
      Real.log r - Real.log (1 / 2) ≤ a * (Real.log (5 / 2 - δ) - Real.log (1 / 2)) := by
    refine ⟨(Real.log r - Real.log (1 / 2)) / (Real.log (5 / 2 - δ) - Real.log (1 / 2)),
      div_nonneg (sub_nonneg.2 (Real.log_le_log (by norm_num) (by linarith))) hd.le, (div_lt_one hd).2 ?_,
      (div_mul_cancel₀ _ hd.ne').ge⟩
    have : Real.log r < Real.log (5 / 2 - δ) := Real.log_lt_log (by linarith) (by linarith)
    linarith
  obtain ⟨K, hK⟩ := rpow_le_add_mul (c := 4 * m * (10 / δ) ^ a) (by positivity) ha₁ hη
  refine ⟨m + K, fun f X hX hf h0 hl hu hU z hz => ?_⟩
  have hX1 : 1 ≤ X := hm.trans hX
  obtain ⟨g, hg, hg0, hfg⟩ := exists_log_ball (R := 5 / 2) (by norm_num) (hf.mono (ball_subset_ball (by norm_num))) h0
  have hre : ∀ (Y : ℝ), ∀ w ∈ ball (0 : ℂ) (5 / 2), ‖f w‖ ≤ Real.exp Y → (g w).re ≤ Y + m := fun Y w hw h => by
    rw [hfg w hw, norm_mul, norm_exp] at h
    have h' : Real.exp (-m) * Real.exp (g w).re ≤ Real.exp Y :=
      (mul_le_mul_of_nonneg_right hl (Real.exp_pos _).le).trans h
    rw [← Real.exp_add, Real.exp_le_exp] at h'
    linarith
  have g₁ : ∀ w : ℂ, ‖w‖ ≤ 1 / 2 → ‖g w‖ ≤ 4 * m := fun w hw => by
    have hs : ball (0 : ℂ) 1 ⊆ ball 0 (5 / 2) := ball_subset_ball (by norm_num)
    have h := borelCaratheodory_zero (M := m + m) (R := 1) (z := w) (by linarith) (hg.mono hs)
      (fun v hv => hre m v (hs hv) (hu v (mem_ball_zero_iff.1 hv).le)) one_pos (mem_ball_zero_iff.2 (by linarith)) hg0
    refine h.trans ((div_le_iff₀ (by linarith)).2 ?_)
    nlinarith
  have g₃ : ∀ w : ℂ, ‖w‖ ≤ 5 / 2 - δ → ‖g w‖ ≤ 10 / δ * X := fun w hw => by
    have h := borelCaratheodory_zero (M := X + m) (R := 5 / 2) (z := w) (by linarith) hg
      (fun v hv => hre X v hv (hU v (by linarith [mem_ball_zero_iff.1 hv]))) (by norm_num)
      (mem_ball_zero_iff.2 (by linarith)) hg0
    refine h.trans ?_
    rw [div_mul_eq_mul_div]
    refine div_le_div₀ (by positivity) ?_ hδ (by linarith)
    nlinarith [norm_nonneg w]
  have h10 : 1 ≤ 10 / δ := (one_le_div hδ).2 (by linarith)
  have hK' := hK X hX1
  have hKn : 0 ≤ K + η * X := le_trans (by positivity) hK'
  have f₂ : ∀ w : ℂ, ‖w‖ ≤ r → ‖f w‖ ≤ Real.exp (m + (K + η * X)) := fun w hw => by
    have h := three_circles (r₁ := 1 / 2) (r₂ := r) (r₃ := 5 / 2 - δ) (R := 5 / 2) (by norm_num) (by linarith) (by linarith)
      (by linarith) hg (by linarith) (by nlinarith) ha₀ ha g₁ g₃ w hw
    rw [Real.mul_rpow (by positivity) (by positivity), ← mul_assoc] at h
    rw [hfg w (mem_ball_zero_iff.2 (by linarith)), norm_mul, norm_exp, Real.exp_add]
    exact mul_le_mul (hu 0 (by simp)) (Real.exp_le_exp.2 ((re_le_norm _).trans (h.trans hK'))) (Real.exp_pos _).le
      (Real.exp_pos _).le
  have h := three_circles (r₁ := r) (r₂ := 5 / 2) (r₃ := 3) (R := 4) (by linarith) (by linarith) (by norm_num)
    (by norm_num) hf (Real.one_le_exp (by linarith)) (Real.one_le_exp (by linarith)) hη.le hr f₂ hU z hz
  rw [← Real.exp_mul, ← Real.exp_add] at h
  exact h.trans (le_of_eq (by congr 1; ring))

end WeightAspect

theorem OMA.solution : OMA.R_mo_60880_R1_H2_R1.H3 :=
  fun _ _ => WeightAspect.disc_bound
