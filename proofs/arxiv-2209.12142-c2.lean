import OMAStatements.S_arxiv_2209_12142_c2
import Mathlib

open Matrix MeasureTheory Set
open scoped Matrix.Norms.Operator BigOperators

namespace Arxiv220912142C2Proof

open OMA.S_arxiv_2209_12142_c2

/-- Counterexample game with `n = 2` agents on `K_3`, leader input `e_0`,
strictly positive definite running cost `I_3`, zero terminal cost, and horizon `1`. -/
private def ceGame : Game 2 where
  graph := ⊤
  regulatorAdjacent i := by
    simp only [SimpleGraph.top_adj]
    exact (Fin.succ_ne_zero i).symm
  input v := if v = 0 then 1 else 0
  running _ := (1 : Matrix (Fin 3) (Fin 3) ℝ)
  terminal _ := (0 : Matrix (Fin 2) (Fin 2) ℝ)
  runningSymm _ := Matrix.isSymm_one
  terminalSymm _ := Matrix.isSymm_zero
  horizon := 1
  horizonPos := by norm_num

private lemma ceGame_input_ne_zero : ceGame.input ≠ 0 := by
  intro h
  have h0 : ceGame.input 0 = 0 := by simpa using congrFun h 0
  simp [ceGame] at h0

private lemma ceGame_agentInput (i : Fin 2) (v : Fin 3) : ceGame.agentInput i v = 1 := by
  unfold Game.agentInput
  simp only [ceGame, SimpleGraph.top_adj]
  by_cases h : i.succ = v <;> simp [h]

private lemma ceGame_terminalExtended (i : Fin 2) :
    ceGame.terminalExtended i = 0 := by
  ext v w
  unfold Game.terminalExtended
  simp only [ceGame, Matrix.zero_apply]
  refine Fin.cases ?_ (fun j => ?_) v
  · rfl
  · refine Fin.cases ?_ (fun k => ?_) w <;> rfl

/-- Constant function on `ℝ` equal to `0` on `Icc 0 1` if its derivative is `0` on `Ioo 0 1`. -/
private lemma eq_zero_of_exp_deriv_zero {f : ℝ → ℝ} (hf : ∀ t ∈ Icc (0 : ℝ) 1,
    HasDerivWithinAt f (f t) (Icc 0 1) t) (h0 : f 0 = 0) :
    ∀ t ∈ Icc (0 : ℝ) 1, f t = 0 := by
  let g : ℝ → ℝ := fun t => Real.exp (-t) * f t
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    ContinuousOn.mul (by fun_prop) fun t ht => (hf t ht).continuousWithinAt
  have hg_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g 0 t := by
    intro t hto
    have hft : HasDerivAt f (f t) t := (hf t ⟨hto.1.le, hto.2.le⟩).hasDerivAt
      (Icc_mem_nhds hto.1 hto.2)
    have het : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
      have h : HasDerivAt (fun s => Real.exp (-s)) (Real.exp (-t) * -1) t :=
        (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      exact h.congr_deriv (by ring)
    have hmul : HasDerivAt g (-Real.exp (-t) * f t + Real.exp (-t) * f t) t := het.mul hft
    exact hmul.congr_deriv (by ring)
  intro t ht
  have hgt : g t = g 0 := by
    rcases eq_or_lt_of_le ht.1 with rfl | hpos
    · rfl
    · have hcont_sub : ContinuousOn g (Icc 0 t) :=
        hg_cont.mono (Icc_subset_Icc_right ht.2)
      have hdiff_sub : DifferentiableOn ℝ g (Ioo 0 t) := fun s hs =>
        (hg_deriv s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩).differentiableAt.differentiableWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hpos hcont_sub hdiff_sub
      have hdc : deriv g c = 0 := (hg_deriv c ⟨hc.1, lt_of_lt_of_le hc.2 ht.2⟩).deriv
      rw [hdc] at hslope
      have hsub : g t - g 0 = 0 := (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hpos.ne')
      linarith
  have hg0 : g 0 = 0 := by simp [g, h0]
  rw [hg0] at hgt
  exact (mul_eq_zero.mp hgt).resolve_left (Real.exp_ne_zero _)

private lemma ceGame_not_controllable : ¬ ceGame.controllable := by
  intro hctrl
  obtain ⟨u, a, x, _, hx0, hx1, hnash⟩ :=
    hctrl (fun _ => 0) (fun v => if v = 1 then 1 else 0)
  have hdyn := hnash.2.1
  let d : ℝ → ℝ := fun t => x t 1 - x t 2
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt d (d t) (Icc 0 1) t := by
    intro t ht
    have h := (hdyn t ht 1).sub (hdyn t ht 2)
    have hval :
        (x t 1 + (∑ i : Fin 2, ceGame.agentInput i 1 * a t i) + ceGame.input 1 * u t) -
        (x t 2 + (∑ i : Fin 2, ceGame.agentInput i 2 * a t i) + ceGame.input 2 * u t) = d t := by
      have h10 : (1 : Fin 3) ≠ 0 := by decide
      have h20 : (2 : Fin 3) ≠ 0 := by decide
      simp only [ceGame_agentInput, one_mul]
      change (x t 1 + ∑ i : Fin 2, a t i + (if (1 : Fin 3) = 0 then 1 else 0) * u t) -
             (x t 2 + ∑ i : Fin 2, a t i + (if (2 : Fin 3) = 0 then 1 else 0) * u t) = d t
      simp only [h10, h20, ↓reduceIte, zero_mul, add_zero, d]
      ring
    rw [hval] at h
    exact h
  have hd0 : d 0 = 0 := by simp [d, hx0]
  have hd1 : x 1 1 - x 1 2 = 0 := eq_zero_of_exp_deriv_zero hd hd0 1 ⟨by norm_num, by norm_num⟩
  have hx1' : x 1 = fun v => if v = 1 then 1 else 0 := hx1
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  rw [hx1'] at hd1
  simp [h21] at hd1

/-- Explicit solution of the scalar-plus-rank-1 Riccati equation on `K_3`. -/
private lemma ceGame_riccati : ceGame.riccati := by
  intro i
  let r : ℝ → ℝ := fun t =>
    (1 - Real.exp (-4 * (1 - t))) / (1 + 3 * Real.exp (-4 * (1 - t)))
  let k : ℝ → ℝ := fun t => (Real.exp (2 * (1 - t)) - 1) / 2
  let K : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t v w =>
    if v = w then (r t + 2 * k t) / 3 else (r t - k t) / 3
  refine ⟨K, ?_, ?_⟩
  · ext v w
    rw [ceGame_terminalExtended]
    change (if v = w then (r 1 + 2 * k 1) / 3 else (r 1 - k 1) / 3) = 0
    simp [r, k]
  · intro t _
    refine ⟨?_, ?_⟩
    · ext v w
      change K t w v = K t v w
      simp only [K]
      by_cases h : v = w
      · subst h; simp
      · have h' : w ≠ v := Ne.symm h
        simp [h, h']
    · intro v w
      have hden_pos : 0 < 1 + 3 * Real.exp (-4 * (1 - t)) := by
        linarith [Real.exp_pos (-4 * (1 - t))]
      have hE_deriv : HasDerivAt (fun s => Real.exp (-4 * (1 - s)))
          (4 * Real.exp (-4 * (1 - t))) t := by
        have hlin : HasDerivAt (fun s => -4 * (1 - s)) 4 t :=
          (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).const_mul (-4)).congr_deriv (by ring)
        have h : HasDerivAt (Real.exp ∘ fun s => -4 * (1 - s))
            (Real.exp (-4 * (1 - t)) * 4) t :=
          (Real.hasDerivAt_exp (-4 * (1 - t))).comp t hlin
        exact h.congr_deriv (by ring)
      have hr_deriv : HasDerivAt r (3 * r t ^ 2 - 2 * r t - 1) t := by
        have hnum := (hasDerivAt_const t (1 : ℝ)).sub hE_deriv
        have hden := (hasDerivAt_const t (1 : ℝ)).add (hE_deriv.const_mul 3)
        have hq := hnum.div hden hden_pos.ne'
        refine hq.congr_deriv ?_
        simp only [r, Pi.add_apply, Pi.sub_apply]
        field_simp [hden_pos.ne']
        ring
      have hk_deriv : HasDerivAt k (-2 * k t - 1) t := by
        have hlin : HasDerivAt (fun s => 2 * (1 - s)) (-2) t :=
          (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).const_mul 2).congr_deriv (by ring)
        have hE2 : HasDerivAt (Real.exp ∘ fun s => 2 * (1 - s))
            (Real.exp (2 * (1 - t)) * (-2)) t :=
          (Real.hasDerivAt_exp (2 * (1 - t))).comp t hlin
        have hq := (hE2.sub (hasDerivAt_const t (1 : ℝ))).div_const 2
        refine hq.congr_deriv ?_
        dsimp only [k]
        ring
      have hK_eq : (-(K t) - K t + K t * Matrix.vecMulVec (ceGame.agentInput i) (ceGame.agentInput i) *
            K t - ceGame.running i) v w =
          if v = w then ((3 * r t ^ 2 - 2 * r t - 1) + 2 * (-2 * k t - 1)) / 3
          else ((3 * r t ^ 2 - 2 * r t - 1) - (-2 * k t - 1)) / 3 := by
        have hrow : ∀ u : Fin 3, ∑ x : Fin 3, K t u x = r t := by
          intro u
          fin_cases u <;> simp [Fin.sum_univ_three, K] <;> ring
        have hcol : ∀ u : Fin 3, ∑ x : Fin 3, K t x u = r t := by
          intro u
          fin_cases u <;> simp [Fin.sum_univ_three, K] <;> ring
        have hmul : (K t * Matrix.vecMulVec (ceGame.agentInput i) (ceGame.agentInput i) * K t) v w =
            r t ^ 2 := by
          simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, ceGame_agentInput, mul_one]
          calc ∑ x : Fin 3, (∑ y : Fin 3, K t v y) * K t x w
              = ∑ x : Fin 3, r t * K t x w := by simp only [hrow]
            _ = r t * ∑ x : Fin 3, K t x w := (Finset.mul_sum ..).symm
            _ = r t ^ 2 := by rw [hcol w]; ring
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply]
        rw [hmul]
        change -K t v w - K t v w + r t ^ 2 - (1 : Matrix (Fin 3) (Fin 3) ℝ) v w = _
        by_cases hvw : v = w
        · subst hvw; simp only [K, ↓reduceIte, Matrix.one_apply_eq]; ring
        · simp only [K, hvw, ↓reduceIte, Matrix.one_apply_ne hvw]; ring
      rw [hK_eq]
      by_cases hvw : v = w
      · simp only [K, hvw, ↓reduceIte]
        exact ((hr_deriv.add (hk_deriv.const_mul 2)).div_const 3).hasDerivWithinAt
      · simp only [K, hvw, ↓reduceIte]
        exact ((hr_deriv.sub hk_deriv).div_const 3).hasDerivWithinAt

/-- Existence of the open-loop Nash equilibrium for any continuous regulator input on `[0, 1]`. -/
private lemma ceGame_nash_exists (initial : State 2) (u : ℝ → ℝ)
    (hu : ContinuousOn u (Icc 0 1)) :
    ∃ (a : ℝ → Fin 2 → ℝ) (x : ℝ → State 2), x 0 = initial ∧ ceGame.nash u a x := by
  let uExt : ℝ → ℝ := fun t => u (max 0 (min 1 t))
  have huExt_cont : Continuous uExt := by
    refine hu.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) ?_
    intro t
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have huExt_eq : ∀ t ∈ Icc (0 : ℝ) 1, uExt t = u t := by
    intro t ht
    simp [uExt, min_eq_right ht.2, max_eq_right ht.1]
  let α : ℝ := Real.sqrt 7
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (by norm_num)
  have hα_sq : α ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hα_ne : α ≠ 0 := hα_pos.ne'
  let p11 : ℝ → ℝ := fun t => Real.cosh (α * t) + Real.sinh (α * t) / α
  let p12 : ℝ → ℝ := fun t => -18 * (Real.sinh (α * t) / α)
  let p21 : ℝ → ℝ := fun t => -(1 / 3) * (Real.sinh (α * t) / α)
  let p22 : ℝ → ℝ := fun t => Real.cosh (α * t) - Real.sinh (α * t) / α
  have hdet : ∀ t : ℝ, p11 t * p22 t - p12 t * p21 t = 1 := by
    intro t
    have hcs := Real.cosh_sq_sub_sinh_sq (α * t)
    dsimp only [p11, p12, p21, p22]
    field_simp [hα_ne]
    nlinarith [hα_sq, hcs]
  have hp22_pos : 0 < p22 1 := by
    dsimp only [p22]
    have h1 : 1 < α := by
      have : (1 : ℝ) < 7 := by norm_num
      have hsq : Real.sqrt 1 < Real.sqrt 7 := Real.sqrt_lt_sqrt (by norm_num) this
      simpa [α] using hsq
    have hsinh_nn : 0 ≤ Real.sinh α := Real.sinh_nonneg_iff.mpr hα_pos.le
    have hdiv_le : Real.sinh α / α ≤ Real.sinh α :=
      div_le_self hsinh_nn h1.le
    have hlt : Real.sinh α < Real.cosh α := by
      rw [Real.sinh_eq, Real.cosh_eq]
      linarith [Real.exp_pos (-α)]
    simp only [mul_one]
    linarith
  have hc_deriv : ∀ t : ℝ, HasDerivAt (fun s => Real.cosh (α * s)) (α * Real.sinh (α * t)) t := by
    intro t
    have hlin : HasDerivAt (fun s => α * s) α t :=
      ((hasDerivAt_id t).const_mul α).congr_deriv (by ring)
    have h : HasDerivAt (fun s => Real.cosh (α * s)) (Real.sinh (α * t) * α) t :=
      (Real.hasDerivAt_cosh (α * t)).comp t hlin
    exact h.congr_deriv (by ring)
  have hs_deriv : ∀ t : ℝ, HasDerivAt (fun s => Real.sinh (α * s) / α) (Real.cosh (α * t)) t := by
    intro t
    have hlin : HasDerivAt (fun s => α * s) α t :=
      ((hasDerivAt_id t).const_mul α).congr_deriv (by ring)
    have h : HasDerivAt (fun s => Real.sinh (α * s) / α) (Real.cosh (α * t) * α / α) t :=
      ((Real.hasDerivAt_sinh (α * t)).comp t hlin).div_const α
    exact h.congr_deriv (by field_simp [hα_ne])
  have hp11_d : ∀ t : ℝ, HasDerivAt p11 (p11 t - 18 * p21 t) t := by
    intro t
    refine ((hc_deriv t).add (hs_deriv t)).congr_deriv ?_
    simp only [p11, p21]; field_simp [hα_ne]
    linear_combination 3 * Real.sinh (α * t) * hα_sq
  have hp12_d : ∀ t : ℝ, HasDerivAt p12 (p12 t - 18 * p22 t) t := by
    intro t
    refine ((hs_deriv t).const_mul (-18)).congr_deriv ?_
    simp only [p12, p22]; ring
  have hp21_d : ∀ t : ℝ, HasDerivAt p21 (-(1 / 3) * p11 t - p21 t) t := by
    intro t
    refine ((hs_deriv t).const_mul (-(1 / 3))).congr_deriv ?_
    simp only [p11, p21]; ring
  have hp22_d : ∀ t : ℝ, HasDerivAt p22 (-(1 / 3) * p12 t - p22 t) t := by
    intro t
    refine ((hc_deriv t).sub (hs_deriv t)).congr_deriv ?_
    simp only [p12, p22]; field_simp [hα_ne]
    linear_combination 3 * Real.sinh (α * t) * hα_sq
  let m0 : ℝ := initial 0 + initial 1 + initial 2
  let F1 : ℝ → ℝ := fun t => ∫ s in 0..t, p22 s * uExt s
  let F2 : ℝ → ℝ := fun t => ∫ s in 0..t, -(p21 s * uExt s)
  have hF1_d : ∀ t : ℝ, HasDerivAt F1 (p22 t * uExt t) t := by
    intro t
    have hcont : Continuous (fun s => p22 s * uExt s) := by
      dsimp only [p22]; fun_prop (disch := assumption)
    exact intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable 0 t) (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have hF2_d : ∀ t : ℝ, HasDerivAt F2 (-(p21 t * uExt t)) t := by
    intro t
    have hcont : Continuous (fun s => -(p21 s * uExt s)) := by
      dsimp only [p21]; fun_prop (disch := assumption)
    exact intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable 0 t) (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  let lam0 : ℝ := -F2 1 - (p21 1 / p22 1) * (m0 + F1 1)
  let ma : ℝ → ℝ := fun t => p11 t * (m0 + F1 t) + p12 t * (lam0 + F2 t)
  let lam : ℝ → ℝ := fun t => p21 t * (m0 + F1 t) + p22 t * (lam0 + F2 t)
  have hma_d : ∀ t : ℝ, HasDerivAt ma (ma t - 18 * lam t + uExt t) t := by
    intro t
    have h1 := (hp11_d t).mul ((hasDerivAt_const t m0).add (hF1_d t))
    have h2 := (hp12_d t).mul ((hasDerivAt_const t lam0).add (hF2_d t))
    refine (h1.add h2).congr_deriv ?_
    simp only [ma, lam, Pi.add_apply]
    linear_combination uExt t * hdet t
  have hlam_d : ∀ t : ℝ, HasDerivAt lam (-(1 / 3) * ma t - lam t) t := by
    intro t
    have h1 := (hp21_d t).mul ((hasDerivAt_const t m0).add (hF1_d t))
    have h2 := (hp22_d t).mul ((hasDerivAt_const t lam0).add (hF2_d t))
    refine (h1.add h2).congr_deriv ?_
    simp only [ma, lam, Pi.add_apply]; ring
  have hma0 : ma 0 = m0 := by simp [ma, p11, p12, F1, F2]
  have hlam1 : lam 1 = 0 := by
    dsimp only [lam, lam0]
    field_simp [hp22_pos.ne']
    ring
  have hlam_cont : Continuous lam := continuous_iff_continuousAt.mpr fun t => (hlam_d t).continuousAt
  let a : ℝ → Fin 2 → ℝ := fun t _ => -3 * lam t
  let x : ℝ → State 2 := fun t v =>
    Real.exp t * (initial v + ∫ s in 0..t, Real.exp (-s) * (ceGame.input v * uExt s - 6 * lam s))
  have hx_deriv : ∀ (t : ℝ) (v : Fin 3),
      HasDerivAt (fun s => x s v) (x t v + (-6 * lam t) + ceGame.input v * uExt t) t := by
    intro t v
    have hcont : Continuous (fun s => Real.exp (-s) * (ceGame.input v * uExt s - 6 * lam s)) := by
      fun_prop (disch := assumption)
    have hI := intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable 0 t) (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
    have hmul := (Real.hasDerivAt_exp t).mul ((hasDerivAt_const t (initial v)).add hI)
    refine hmul.congr_deriv ?_
    simp only [x, Pi.add_apply]
    have hexp : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    linear_combination (ceGame.input v * uExt t - 6 * lam t) * hexp
  have hx0 : x 0 = initial := by ext v; simp [x]
  have hsum_x_eq_ma : ∀ t ∈ Icc (0 : ℝ) 1, x t 0 + x t 1 + x t 2 = ma t := by
    let df : ℝ → ℝ := fun t => (x t 0 + x t 1 + x t 2) - ma t
    have hdf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt df (df t) (Icc 0 1) t := by
      intro t ht
      have h := (((hx_deriv t 0).add (hx_deriv t 1)).add (hx_deriv t 2)).sub (hma_d t)
      have hval : (x t 0 + -6 * lam t + ceGame.input 0 * uExt t) +
          (x t 1 + -6 * lam t + ceGame.input 1 * uExt t) +
          (x t 2 + -6 * lam t + ceGame.input 2 * uExt t) -
          (ma t - 18 * lam t + uExt t) = df t := by
        simp [df, ceGame]; ring
      rw [hval] at h
      exact h.hasDerivWithinAt
    have hdf0 : df 0 = 0 := by simp [df, hx0, hma0, m0]
    intro t ht
    linarith [eq_zero_of_exp_deriv_zero hdf hdf0 t ht]
  have hdyn_x : ceGame.dynamics u a x := by
    intro t ht v
    have h := (hx_deriv t v).hasDerivWithinAt (s := Icc 0 1)
    have hval : x t v + -6 * lam t + ceGame.input v * uExt t =
        x t v + (∑ i : Fin 2, ceGame.agentInput i v * a t i) + ceGame.input v * u t := by
      simp [Fin.sum_univ_two, ceGame_agentInput, a, huExt_eq t ht]; ring
    rw [hval] at h
    exact h
  refine ⟨a, x, hx0, ?_, hdyn_x, ?_⟩
  · intro i
    exact (continuous_const.mul hlam_cont).continuousOn
  · intro i b y hb_cont hb_eq hy0 hdyn_y
    let w : ℝ → ℝ := fun t => y t 0 - x t 0
    let δ : ℝ → ℝ := fun t => b t i - a t i
    have hsum_ba : ∀ t : ℝ, (∑ j : Fin 2, b t j) - (∑ j : Fin 2, a t j) = δ t := by
      intro t
      fin_cases i
      · have h1 := hb_eq t 1 (by decide)
        simp [Fin.sum_univ_two, h1, δ]
      · have h0 := hb_eq t 0 (by decide)
        simp [Fin.sum_univ_two, h0, δ]
    have hz_eq : ∀ v : Fin 3, ∀ t ∈ Icc (0 : ℝ) 1, y t v - x t v = w t := by
      intro v
      let g : ℝ → ℝ := fun t => (y t v - x t v) - w t
      have hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g t) (Icc 0 1) t := by
        intro t ht
        have h1 := ((hdyn_y t ht v).sub (hdyn_x t ht v)).sub ((hdyn_y t ht 0).sub (hdyn_x t ht 0))
        have hval :
            ((y t v + ∑ j : Fin 2, ceGame.agentInput j v * b t j) + ceGame.input v * u t) -
            ((x t v + ∑ j : Fin 2, ceGame.agentInput j v * a t j) + ceGame.input v * u t) -
            (((y t 0 + ∑ j : Fin 2, ceGame.agentInput j 0 * b t j) + ceGame.input 0 * u t) -
             ((x t 0 + ∑ j : Fin 2, ceGame.agentInput j 0 * a t j) + ceGame.input 0 * u t)) =
            g t := by
          simp only [ceGame_agentInput, one_mul, g, w]; ring
        rw [hval] at h1
        exact h1
      have hg0 : g 0 = 0 := by simp [g, w, hy0]
      intro t ht
      linarith [eq_zero_of_exp_deriv_zero hg hg0 t ht]
    have hw_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt w (w t + δ t) (Icc 0 1) t := by
      intro t ht
      have h := (hdyn_y t ht 0).sub (hdyn_x t ht 0)
      have hval :
          ((y t 0 + ∑ j : Fin 2, ceGame.agentInput j 0 * b t j) + ceGame.input 0 * u t) -
          ((x t 0 + ∑ j : Fin 2, ceGame.agentInput j 0 * a t j) + ceGame.input 0 * u t) =
          w t + δ t := by
        simp only [ceGame_agentInput, one_mul, w, ← hsum_ba t]; ring
      rw [hval] at h
      exact h
    have hw_cont : ContinuousOn w (Icc 0 1) := fun t ht => (hw_d t ht).continuousWithinAt
    have hδ_cont : ContinuousOn δ (Icc 0 1) := (hb_cont i).sub (continuous_const.mul hlam_cont).continuousOn
    have hx_cont : ∀ v : Fin 3, ContinuousOn (fun t => x t v) (Icc 0 1) :=
      fun v t ht => (hdyn_x t ht v).continuousWithinAt
    have hy_cont : ∀ v : Fin 3, ContinuousOn (fun t => y t v) (Icc 0 1) :=
      fun v t ht => (hdyn_y t ht v).continuousWithinAt
    -- Key point-wise algebraic inequality: diff >= -6 * (lam * w)'
    let lhs_f : ℝ → ℝ := fun t => -6 * ((-(1 / 3) * ma t - lam t) * w t + lam t * (w t + δ t))
    let rhs_f : ℝ → ℝ := fun t =>
      (y t ⬝ᵥ (ceGame.running i *ᵥ y t) + (b t i) ^ 2) -
      (x t ⬝ᵥ (ceGame.running i *ᵥ x t) + (a t i) ^ 2)
    have hpw : ∀ t ∈ Icc (0 : ℝ) 1, lhs_f t ≤ rhs_f t := by
      intro t ht
      have hy0' : y t 0 = x t 0 + w t := by linarith [hz_eq 0 t ht]
      have hy1' : y t 1 = x t 1 + w t := by linarith [hz_eq 1 t ht]
      have hy2' : y t 2 = x t 2 + w t := by linarith [hz_eq 2 t ht]
      have hma' : ma t = x t 0 + x t 1 + x t 2 := (hsum_x_eq_ma t ht).symm
      have hb' : b t i = -3 * lam t + δ t := by simp [δ, a]
      have ha' : a t i = -3 * lam t := rfl
      have hrhs : rhs_f t = lhs_f t + (3 * w t ^ 2 + δ t ^ 2) := by
        simp only [rhs_f, lhs_f, ceGame, Matrix.one_mulVec, dotProduct]
        rw [Fin.sum_univ_three, Fin.sum_univ_three, hy0', hy1', hy2', hma', hb', ha']
        ring
      rw [hrhs]
      linarith [sq_nonneg (w t), sq_nonneg (δ t)]
    have hma_cont : ContinuousOn ma (Icc 0 1) := fun t _ => (hma_d t).continuousAt.continuousWithinAt
    have hL_cont : ContinuousOn lhs_f (Icc 0 1) := by
      have h1 : ContinuousOn (fun t => -(1 / 3) * ma t - lam t) (Icc 0 1) :=
        (continuousOn_const.mul hma_cont).sub hlam_cont.continuousOn
      have h2 : ContinuousOn (fun t => lam t * (w t + δ t)) (Icc 0 1) :=
        hlam_cont.continuousOn.mul (hw_cont.add hδ_cont)
      exact continuousOn_const.mul ((h1.mul hw_cont).add h2)
    have hL_int : IntervalIntegrable lhs_f volume 0 1 :=
      hL_cont.intervalIntegrable_of_Icc (by norm_num)
    have hc_x : ContinuousOn (fun t => x t ⬝ᵥ (ceGame.running i *ᵥ x t) + (a t i) ^ 2) (Icc 0 1) := by
      have heq : (fun t => x t ⬝ᵥ (ceGame.running i *ᵥ x t) + (a t i) ^ 2) =
          fun t => x t 0 * x t 0 + x t 1 * x t 1 + x t 2 * x t 2 + (-3 * lam t) ^ 2 := by
        ext t; simp only [ceGame, Matrix.one_mulVec, dotProduct, a]; rw [Fin.sum_univ_three]
      rw [heq]
      exact ((((hx_cont 0).mul (hx_cont 0)).add ((hx_cont 1).mul (hx_cont 1))).add
        ((hx_cont 2).mul (hx_cont 2))).add (((continuous_const.mul hlam_cont).pow 2).continuousOn)
    have hc_y : ContinuousOn (fun t => y t ⬝ᵥ (ceGame.running i *ᵥ y t) + (b t i) ^ 2) (Icc 0 1) := by
      have heq : (fun t => y t ⬝ᵥ (ceGame.running i *ᵥ y t) + (b t i) ^ 2) =
          fun t => y t 0 * y t 0 + y t 1 * y t 1 + y t 2 * y t 2 + (b t i) ^ 2 := by
        ext t; simp only [ceGame, Matrix.one_mulVec, dotProduct]; rw [Fin.sum_univ_three]
      rw [heq]
      exact ((((hy_cont 0).mul (hy_cont 0)).add ((hy_cont 1).mul (hy_cont 1))).add
        ((hy_cont 2).mul (hy_cont 2))).add ((hb_cont i).pow 2)
    have hR_int : IntervalIntegrable rhs_f volume 0 1 :=
      (hc_y.sub hc_x).intervalIntegrable_of_Icc (by norm_num)
    have hL_zero : ∫ t in (0 : ℝ)..1, lhs_f t = 0 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 1)
        (f := fun t => -6 * (lam t * w t))
        (f' := lhs_f)
        (continuousOn_const.mul (hlam_cont.continuousOn.mul hw_cont))
        (fun t ht => by
          have hwt := (hw_d t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
          exact ((hlam_d t).mul hwt).const_mul (-6))
        hL_int
      rw [hftc, hlam1]
      simp [w, hy0]
    have hint_le : ∫ t in (0 : ℝ)..1, lhs_f t ≤ ∫ t in (0 : ℝ)..1, rhs_f t :=
      intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hL_int hR_int hpw
    rw [hL_zero] at hint_le
    have hsub_int : ∫ t in (0 : ℝ)..1, rhs_f t =
        (∫ t in (0 : ℝ)..1, y t ⬝ᵥ (ceGame.running i *ᵥ y t) + (b t i) ^ 2) -
        (∫ t in (0 : ℝ)..1, x t ⬝ᵥ (ceGame.running i *ᵥ x t) + (a t i) ^ 2) :=
      intervalIntegral.integral_sub
        (hc_y.intervalIntegrable_of_Icc (by norm_num))
        (hc_x.intervalIntegrable_of_Icc (by norm_num))
    rw [hsub_int] at hint_le
    unfold Game.cost
    simp only [ceGame_terminalExtended, Matrix.zero_mulVec, dotProduct_zero, add_zero]
    change (∫ t in (0 : ℝ)..1, x t ⬝ᵥ (ceGame.running i *ᵥ x t) + (a t i) ^ 2) / 2 ≤
           (∫ t in (0 : ℝ)..1, y t ⬝ᵥ (ceGame.running i *ᵥ y t) + (b t i) ^ 2) / 2
    linarith

/-- For any `v₁, v₂ ∈ Fin 3`, `e_{(0, v₁)} - e_{(0, v₂)}` is a left eigenvector of `ceGame.augmented`
with eigenvalue `1`, so the three rows of `ceGame.boundary` are pairwise distinct. -/
private lemma ceGame_not_obstruction : ¬ ceGame.obstruction := by
  intro ⟨p, _, v, w, hvw, _, hbeq⟩
  let uvec : AugmentedIndex 2 → ℝ := fun k =>
    (if k = (0, v) then 1 else 0) - (if k = (0, w) then 1 else 0)
  have hu_eig : uvec ᵥ* ceGame.augmented = uvec := by
    ext k
    simp only [Matrix.vecMul, dotProduct, uvec, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    unfold Game.augmented
    rcases k with ⟨k1, k2⟩
    refine Fin.cases ?_ (fun i => ?_) k1
    · simp [Matrix.one_apply, eq_comm]
    · simp [ceGame_agentInput]
  have hu_pow : ∀ m : ℕ, uvec ᵥ* (((-ceGame.horizon) • ceGame.augmented) ^ m) =
      ((-1 : ℝ) ^ m) • uvec := by
    intro m
    induction m with
    | zero =>
      simp [Matrix.vecMul_one]
    | succ m ih =>
      rw [pow_succ, ← Matrix.vecMul_vecMul, ih, Matrix.smul_vecMul, Matrix.vecMul_smul, hu_eig]
      simp [ceGame, pow_succ, mul_comm]
  have hrow_diff : ∀ j : Fin 2,
      ceGame.boundary v j - ceGame.boundary w j =
      Real.exp (-1) * ((if v = j.succ then (1 : ℝ) else 0) - (if w = j.succ then 1 else 0)) := by
    intro j
    let R : AugmentedIndex 2 → ℝ := fun k =>
      Fin.cases ((1 : Matrix (Fin 3) (Fin 3) ℝ) k.2 j.succ)
        (fun i => -ceGame.terminalExtended i k.2 j.succ) k.1
    let L : Matrix (AugmentedIndex 2) (AugmentedIndex 2) ℝ →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M => ∑ l : AugmentedIndex 2, (uvec ᵥ* M) l * R l
          map_add' := fun M N => by
            simp only [Matrix.vecMul, dotProduct, Matrix.add_apply, mul_add,
              Finset.sum_add_distrib, add_mul]
          map_smul' := fun c M => by
            simp only [Matrix.vecMul, dotProduct, Matrix.smul_apply, smul_eq_mul,
              RingHom.id_apply, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring }
    have hL_apply : ∀ M : Matrix (AugmentedIndex 2) (AugmentedIndex 2) ℝ,
        L M = ∑ l : AugmentedIndex 2, (uvec ᵥ* M) l * R l := fun _ => rfl
    have hterm : ∀ m : ℕ, L (((m.factorial : ℝ)⁻¹) • ((-ceGame.horizon) • ceGame.augmented) ^ m) =
        ((m.factorial : ℝ)⁻¹ * (-1 : ℝ) ^ m) *
          ((if v = j.succ then (1 : ℝ) else 0) - (if w = j.succ then 1 else 0)) := by
      intro m
      rw [map_smul, smul_eq_mul, hL_apply, hu_pow m]
      have hsum : ∑ l : AugmentedIndex 2, ((-1 : ℝ) ^ m • uvec) l * R l =
          (-1 : ℝ) ^ m * (R (0, v) - R (0, w)) := by
        simp only [Pi.smul_apply, smul_eq_mul, uvec, mul_assoc, ← Finset.mul_sum,
          sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsum]
      simp only [R, Fin.cases_zero, Matrix.one_apply]
      ring
    have hexp_eq : NormedSpace.exp ((-ceGame.horizon) • ceGame.augmented) =
        ∑' m : ℕ, (m.factorial : ℝ)⁻¹ • ((-ceGame.horizon) • ceGame.augmented) ^ m := by
      exact congrFun (NormedSpace.exp_eq_tsum ℝ) ((-ceGame.horizon) • ceGame.augmented)
    have hsumm : Summable (fun m : ℕ =>
        (m.factorial : ℝ)⁻¹ • ((-ceGame.horizon) • ceGame.augmented) ^ m) :=
      NormedSpace.expSeries_summable' ((-ceGame.horizon) • ceGame.augmented)
    have hL_exp : L (NormedSpace.exp ((-ceGame.horizon) • ceGame.augmented)) =
        Real.exp (-1) * ((if v = j.succ then (1 : ℝ) else 0) - (if w = j.succ then 1 else 0)) := by
      rw [hexp_eq, L.map_tsum hsumm]
      simp_rw [hterm]
      rw [tsum_mul_right, Real.exp_eq_exp_ℝ]
      have he : NormedSpace.exp (-1 : ℝ) = ∑' m : ℕ, (m.factorial : ℝ)⁻¹ * (-1 : ℝ) ^ m := by
        simpa [smul_eq_mul] using congrFun (NormedSpace.exp_eq_tsum ℝ (𝔸 := ℝ)) (-1 : ℝ)
      rw [he]
    rw [← hL_exp, hL_apply]
    unfold Game.boundary
    simp only [Matrix.mul_apply, Matrix.of_apply, uvec, sub_mul, Finset.sum_sub_distrib,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Matrix.vecMul, dotProduct, R]
  have hdiff_eq : ∀ j : Fin 2, ceGame.boundary v j - ceGame.boundary w j = 0 :=
    fun j => sub_eq_zero.mpr (congrFun hbeq j)
  have h0 := (mul_eq_zero.mp ((hrow_diff 0).symm.trans (hdiff_eq 0))).resolve_left (Real.exp_ne_zero _)
  have h1 := (mul_eq_zero.mp ((hrow_diff 1).symm.trans (hdiff_eq 1))).resolve_left (Real.exp_ne_zero _)
  fin_cases v <;> fin_cases w <;> simp_all

end Arxiv220912142C2Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2209_12142_c2.main) := by
  intro hmain
  exact Arxiv220912142C2Proof.ceGame_not_obstruction
    (hmain 2 Arxiv220912142C2Proof.ceGame (by norm_num)
      Arxiv220912142C2Proof.ceGame_input_ne_zero
      ⟨Arxiv220912142C2Proof.ceGame_riccati, Arxiv220912142C2Proof.ceGame_nash_exists⟩
      Arxiv220912142C2Proof.ceGame_not_controllable)
