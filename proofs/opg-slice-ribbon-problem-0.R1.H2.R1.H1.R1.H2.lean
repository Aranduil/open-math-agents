import OMAReductions.R_opg_slice_ribbon_problem_0_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
Smooth separation with a Morse profile. Multiplication by exp(c*x)
moves the critical point equation to c = -G'(x)/G(x) where G is positive.
Choose c away from the critical values of this last function.
-/

open Set MeasureTheory
open scoped ContDiff

private lemma regular_slope (h : ℝ → ℝ) :
    ∃ c ∈ Ioo (0 : ℝ) 1, ∀ x, h x = c → ¬ HasDerivAt h 0 x := by
  let E := {x | HasDerivAt h 0 x}
  have hnull : volume (h '' E) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun _ => (0 : ℝ →L[ℝ] ℝ))
    · intro x hx
      have hx' : HasDerivAt h 0 x := hx
      simpa using hx'.hasFDerivAt.hasFDerivWithinAt (s := E)
    · intro x _
      simp
  by_contra! bad
  have sub : Ioo (0 : ℝ) 1 ⊆ h '' E := by
    intro c hc
    obtain ⟨x, he, hx⟩ := bad c hc
    exact ⟨x, hx, he⟩
  have := measure_mono_null sub hnull
  norm_num [Real.volume_Ioo] at this

private lemma tilt_morse {G : ℝ → ℝ} (hg : ContDiff ℝ ∞ G) :
    ∃ c ∈ Ioo (0 : ℝ) 1, ∀ x, G x ≠ 0 →
      deriv (fun t => G t * Real.exp (c*t)) x = 0 →
        deriv (deriv (fun t => G t * Real.exp (c*t))) x ≠ 0 := by
  obtain ⟨c,hc,reg⟩ := regular_slope ((-deriv G) / G)
  obtain ⟨hg₁,hg₂⟩ := contDiff_infty_iff_deriv.mp hg
  have hg₃ := (contDiff_infty_iff_deriv.mp hg₂).1
  let e := fun t => Real.exp (c*t)
  have he (t : ℝ) : HasDerivAt e (e t * c) t := by
    simpa [e] using ((hasDerivAt_id' t).const_mul c).exp
  have de : deriv (fun t => G t * Real.exp (c*t)) =
      fun t => (deriv G t + c*G t)*e t := by
    funext t
    change deriv (G * e) t = _
    rw [((hg₁ t).hasDerivAt.mul (he t)).deriv]
    ring
  refine ⟨c,hc,?_⟩
  intro x hx
  rw [de]
  intro hd hdd
  have ep : e x ≠ 0 := (Real.exp_pos _).ne'
  have hd₁ : deriv G x + c * G x = 0 := (mul_eq_zero.mp hd).resolve_right ep
  have dd := (((hg₃ x).hasDerivAt.add ((hg₁ x).hasDerivAt.const_mul c)).mul (he x)).deriv
  have hd₂ : deriv (deriv G) x + c * deriv G x = 0 := by
    change deriv (((deriv G) + fun t => c*G t) * e) x = 0 at hdd
    rw [dd] at hdd
    simp only [Pi.add_apply, hd₁, zero_mul, add_zero] at hdd
    exact (mul_eq_zero.mp hdd).resolve_right ep
  apply reg x
  · change -deriv G x / G x = c
    exact (div_eq_iff hx).mpr (by linarith)
  · have dq := (hg₃ x).hasDerivAt.neg.div (hg₁ x).hasDerivAt hx
    have dz : -deriv (deriv G) x * G x - (-deriv G) x * deriv G x = 0 := by
      simp only [Pi.neg_apply]
      linear_combination (deriv G x)*hd₁ - (G x)*hd₂
    rw [dz, zero_div] at dq
    exact dq

theorem OMA.solution : OMA.R_opg_slice_ribbon_problem_0_R1_H2_R1_H1_R1.H2 := by
  intro A T hA hi hT disj
  obtain ⟨f, supp, smooth, ran⟩ :=
    hT.isClosed.isOpen_compl.exists_contDiff_support_eq (n := ⊤)
  have nonneg (x : ℝ) : 0 ≤ f x := (ran ⟨x, rfl⟩).1
  have pos (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) : 0 < 1-x^2 := by
    nlinarith [mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hx.1)]
  let g := fun x : ℝ => (1-x^2)*f x
  have gp (x : ℝ) (hx : x ∈ A) : 0 < g x := by
    have hm : x ∈ Function.support f := by
      rw [supp]
      exact Set.disjoint_left.mp disj hx
    exact mul_pos (pos x (hi hx)) (lt_of_le_of_ne (nonneg x) (Ne.symm hm))
  obtain ⟨K, hK, large⟩ : ∃ K : ℝ, 0 < K ∧ ∀ x ∈ A, 3 < K*g x := by
    by_cases ne : A.Nonempty
    · have cg : Continuous g := (continuous_const.sub (continuous_id.pow 2)).mul smooth.continuous
      obtain ⟨a,ha,ha'⟩ := hA.exists_isMinOn ne cg.continuousOn
      have hga := gp a ha
      refine ⟨4 / g a, by positivity, ?_⟩
      intro x hx
      calc
        (3:ℝ) < 4 := by norm_num
        _ = 4 / g a * g a := (div_mul_cancel₀ _ hga.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (ha' hx) (by positivity)
    · exact ⟨1, one_pos, fun x hx => (ne ⟨x,hx⟩).elim⟩
  let p := fun x : ℝ => K*f x + 1/4
  have hp : ContDiff ℝ ∞ p := (contDiff_const.mul smooth).add contDiff_const
  have hp0 (x : ℝ) : 0 < p x := by
    unfold p
    linarith [mul_nonneg hK.le (nonneg x)]
  let G := fun x : ℝ => (1-x^2)*p x
  have hg : ContDiff ℝ ∞ G := (contDiff_const.sub (contDiff_id.pow 2)).mul hp
  obtain ⟨c, hc, morse⟩ := tilt_morse hg
  refine ⟨fun x => p x * Real.exp (c*x), hp.mul ?_, fun x => mul_pos (hp0 x) (Real.exp_pos _), ?_⟩
  · fun_prop
  dsimp only
  rw [show (fun x : ℝ => (1-x^2)*(p x*Real.exp (c*x))) =
        (fun x => G x*Real.exp (c*x)) by funext x; unfold G; ring]
  have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  refine ⟨?_,?_,fun x hx => morse x (mul_pos (pos x hx) (hp0 x)).ne'⟩
  · intro x hx
    rw [← mul_assoc]
    have hlo : 3 < G x := by
      have h := large x hx
      unfold g at h
      unfold G p
      linarith [pos x (hi hx)]
    have hs : -(c*x) < 1 := by nlinarith [mul_pos hc.1 (sub_pos.mpr (hi hx).1), hc.2]
    have hx' := lt_trans (Real.exp_lt_exp.mpr hs) he
    rw [Real.exp_neg] at hx'
    calc
      1 = (Real.exp (c*x))⁻¹ * Real.exp (c*x) := (inv_mul_cancel₀ (Real.exp_pos _).ne').symm
      _ < _ := mul_lt_mul_of_pos_right (hx'.trans hlo) (Real.exp_pos _)
  · intro x hx
    have hz : f x = 0 := by
      by_contra hn
      have hm : x ∈ Function.support f := hn
      rw [supp] at hm
      exact hm hx
    rw [← mul_assoc]
    unfold p
    rw [hz, mul_zero, zero_add]
    by_cases h : 0 < 1-x^2
    · have hlt : x < 1 := by nlinarith
      have hs : c*x < 1 := by nlinarith [mul_pos hc.1 (sub_pos.mpr hlt), hc.2]
      have hx' := lt_trans (Real.exp_lt_exp.mpr hs) he
      nlinarith [mul_nonneg (sq_nonneg x) (Real.exp_pos (c*x)).le]
    · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) (by norm_num)) (Real.exp_pos _).le) one_pos
