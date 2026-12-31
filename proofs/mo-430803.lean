import OMAStatements.S_mo_430803

/-!
# Sharp least-squares bounds via a finite Lipschitz linear program

Source: https://mathoverflow.net/questions/430803
Credit: @thomasharvey94
Source: https://github.com/lefttosolve2/open-math-agents/blob/767afb02de7714a93b1f35be8d0a614004646331/proofs/mo-430803.lean
Source: E. J. McShane, Extension of range of functions, https://doi.org/10.1090/S0002-9904-1934-05978-0
-/

open scoped NNReal
namespace OMA.S_mo_430803

theorem trend_apply {k : ℕ} (x : Point k) : trend x = ∑ j, x j := by
  simp [trend,PiLp.proj,PiLp.projₗ]

theorem trend_axis {k : ℕ} (j : Fin k) : trend (axis j) = 1 := by
  simp [trend_apply,axis,PiLp.single_apply]

theorem point_decompose {k : ℕ} (x : Point k) : x = ∑ j, x j • axis j := by
  ext i
  change x i = (PiLp.proj 1 (𝕜 := ℝ) (fun _ : Fin k => ℝ) i) (∑ j, x j • axis j)
  rw [map_sum]
  simp [axis,PiLp.single_apply,PiLp.proj,PiLp.projₗ]

theorem lipschitz_of_partials {k : ℕ} {f : Point k → ℝ} (hf : Differentiable ℝ f) (r : ℝ≥0)
    (hp : ∀ x j, |partialAt f x j| ≤ r) : LipschitzWith r f := by
  apply lipschitzWith_of_nnnorm_fderiv_le hf
  intro x
  change ‖fderiv ℝ f x‖ ≤ (r:ℝ)
  refine ContinuousLinearMap.opNorm_le_bound _ r.coe_nonneg (fun v => ?_)
  calc
    ‖fderiv ℝ f x v‖ = ‖∑ j, v j * partialAt f x j‖ := by
      conv_lhs => rw [point_decompose v]
      simp [partialAt]
    _ ≤ ∑ j, ‖v j * partialAt f x j‖ := norm_sum_le _ _
    _ ≤ ∑ j, (r:ℝ)*‖v j‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (hp x j) (norm_nonneg _)
    _ = _ := by rw [← Finset.mul_sum,PiLp.norm_eq_of_L1]

theorem partials_of_lipschitz {k : ℕ} {f : Point k → ℝ} {r : ℝ≥0} (hf : LipschitzWith r f)
    (x : Point k) (j : Fin k) : |partialAt f x j| ≤ r := by
  calc
    _ ≤ ‖fderiv ℝ f x‖ * ‖axis j‖ := (fderiv ℝ f x).le_opNorm _
    _ ≤ (r:ℝ)*‖axis j‖ := mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg _)
    _ = _ := by simp [axis,PiLp.norm_single]

theorem partial_residual {k : ℕ} (c : ℝ) {f : Point k → ℝ} (hf : Differentiable ℝ f)
    (x : Point k) (j : Fin k) :
    partialAt (fun t => f t-c*trend t) x j = partialAt f x j-c := by
  have h := (hf x).hasFDerivAt.sub (trend.hasFDerivAt.const_mul c)
  change (fderiv ℝ (f - fun y => c * trend y) x) (axis j) = _
  simp [partialAt,h.fderiv,trend_axis]

theorem partial_affine {k : ℕ} (c r : ℝ) {g : Point k → ℝ} (hg : Differentiable ℝ g)
    (x : Point k) (j : Fin k) :
    partialAt (fun t => c*trend t+r*g t) x j = c+r*partialAt g x j := by
  have h := (trend.hasFDerivAt.const_mul c).add ((hg x).hasFDerivAt.const_mul r)
  change (fderiv ℝ ((fun y => c * trend y) + fun y => r * g y) x) (axis j) = _
  simp [partialAt,h.fderiv,trend_axis]

theorem reproduce {n k : ℕ} (X : Fin n → Point k)
    (h : IsUnit ((augmented X).transpose * augmented X).det) :
    regression X * augmented X = 1 := by
  rw [regression,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ h]

theorem trend_fit {n k : ℕ} (X : Fin n → Point k)
    (h : IsUnit ((augmented X).transpose * augmented X).det) (j : Fin k) :
    lin (regression X (some j)) (fun i => trend (X i)) = 1 := by
  classical
  have hcol (l : Fin k) : ∑ i, regression X (some j) i * X i l =
      (if j = l then 1 else 0) := by
    have h' := congrFun (congrFun (reproduce X h) (some j)) (some l)
    simpa [Matrix.mul_apply,augmented,Matrix.one_apply] using h'
  simp only [lin,trend_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [hcol]

theorem const_fit {n k : ℕ} (X : Fin n → Point k)
    (h : IsUnit ((augmented X).transpose * augmented X).det) (j : Fin k) :
    ∑ i, regression X (some j) i = 0 := by
  have h' := congrFun (congrFun (reproduce X h) (some j)) none
  simpa [Matrix.mul_apply,augmented,Matrix.one_apply] using h'

theorem lin_sub {n : ℕ} (w u v : Fin n → ℝ) :
    lin w (fun i => u i - v i) = lin w u - lin w v := by
  simp [lin,mul_sub,Finset.sum_sub_distrib]

theorem lin_scale {n : ℕ} (w v : Fin n → ℝ) (c : ℝ) :
    lin w (fun i => c*v i) = c*lin w v := by
  simp [lin,Finset.mul_sum,mul_left_comm]

theorem lin_approx {n : ℕ} (w u v : Fin n → ℝ) {d : ℝ} (hb : ∀ i, |u i-v i| ≤ d) :
    |lin w u| - |lin w v| ≤ d*∑ i, |w i| := by
  refine (abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [lin,lin,← Finset.sum_sub_distrib,Finset.mul_sum]
  calc
    _ ≤ ∑ i, |w i*u i-w i*v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_sub,abs_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (hb i) (abs_nonneg _)


end OMA.S_mo_430803


open MeasureTheory Set Metric ContinuousLinearMap
open scoped Convolution ContDiff

namespace OMA.S_mo_430803

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Convolution preserves a real-valued contraction's exact Lipschitz constant. -/
theorem smooth_contraction {f : E → ℝ} (hf : LipschitzWith 1 f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ LipschitzWith 1 g ∧ ∀ x, |g x - f x| ≤ ε := by
  borelize E
  let μ : Measure E := .addHaar
  let φ : ContDiffBump (0:E) := ⟨ε/2, ε, half_pos hε, half_lt_self hε⟩
  let g := φ.normed μ ⋆[lsmul ℝ ℝ, μ] f
  refine ⟨g, φ.hasCompactSupport_normed.contDiff_convolution_left _
    φ.contDiff_normed hf.continuous.locallyIntegrable, ?_, ?_⟩
  · have hi (x : E) : Integrable (fun u => φ.normed μ u * f (x-u)) μ :=
      φ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right
        (lsmul ℝ ℝ) (φ.contDiff_normed (n := 1)).continuous.locallyIntegrable hf.continuous x
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change |(∫ t, φ.normed μ t * f (x-t) ∂μ) -
      (∫ t, φ.normed μ t * f (y-t) ∂μ)| ≤ (1:ℝ) * dist x y
    rw [← integral_sub (hi x) (hi y),one_mul]
    calc
      _ ≤ ∫ t, |φ.normed μ t * f (x-t) - φ.normed μ t * f (y-t)| ∂μ :=
        by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
             (μ := μ) (fun t => φ.normed μ t * f (x-t) - φ.normed μ t * f (y-t))
      _ ≤ ∫ t, φ.normed μ t * dist x y ∂μ := by
        refine integral_mono ((hi x).sub (hi y)).norm (φ.integrable_normed.mul_const _) ?_
        intro t
        dsimp only
        rw [← mul_sub,abs_mul,abs_of_nonneg (φ.nonneg_normed t)]
        apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed t)
        simpa [Real.dist_eq] using hf.dist_le_mul (x-t) (y-t)
      _ = _ := by rw [integral_mul_const,φ.integral_normed,one_mul]
  · intro x
    exact φ.dist_normed_convolution_le hf.continuous.aestronglyMeasurable
      (fun y hy => (by simpa using hf.dist_le_mul y x : dist (f y) (f x) ≤ dist y x).trans
        (mem_ball.mp hy).le)

/-- A feasible finite vector can be approximated by smooth contractions, including
when the design repeats a sample point. -/
theorem realize {n : ℕ} (X : Fin n → E) (v : Fin n → ℝ)
    (hv : ∀ i j, |v i-v j| ≤ dist (X i) (X j)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ LipschitzWith 1 g ∧ ∀ i, |g (X i) - v i| ≤ ε := by
  classical
  let v' (x : E) := if h : x ∈ range X then v h.choose else 0
  have he (i : Fin n) : v' (X i) = v i := by
    have h : X i ∈ range X := ⟨i,rfl⟩
    simp only [v',dif_pos h]
    have b := hv h.choose i
    rw [h.choose_spec,dist_self] at b
    exact sub_eq_zero.mp (abs_nonpos_iff.mp b)
  have hl : LipschitzOnWith 1 v' (range X) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    simpa [he,Real.dist_eq] using hv i j
  obtain ⟨f,hf,hef⟩ := hl.extend_real
  obtain ⟨g,hg,hg',hb⟩ := smooth_contraction hf hε
  refine ⟨g,hg,hg',fun i => ?_⟩
  simpa [← hef (show X i ∈ range X from ⟨i,rfl⟩),he] using hb (X i)

end OMA.S_mo_430803
open OMA.S_mo_430803 in
theorem OMA.solution : type_of% @OMA.S_mo_430803.main := by
  intro n k X hX j c r ε hε
  let w := regression X (some j)
  -- Removing the trend from the observations subtracts c from the fitted slope.
  have residual (f : Point k → ℝ) :
      lin w (f ∘ X) - c = lin w (fun i => f (X i) - c * trend (X i)) := by
    rw [lin_sub, lin_scale, trend_fit X hX j, mul_one] <;> rfl
  constructor
  · intro valid v hv
    change (r:ℝ)*|lin w v| ≤ r+ε
    by_contra! bad
    let A := ∑ i, |w i|
    have hA : 0 ≤ A := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    let d := ((r:ℝ)*|lin w v|-(r+ε))/(r*A+1)
    have hd : 0 < d := div_pos (sub_pos.mpr bad) (by positivity)
    have hde : d*(r*A+1) = (r:ℝ)*|lin w v|-(r+ε) :=
      div_mul_cancel₀ _ (by positivity)
    obtain ⟨g,hg,hgl,hclose⟩ := realize X v hv hd
    have hb := valid (fun x => c*trend x+(r:ℝ)*g x)
      ((contDiff_const.mul trend.contDiff).add (contDiff_const.mul (hg.of_le (by norm_num))))
      (fun x l => by
        rw [partial_affine c r (hg.differentiable (by simp)),add_sub_cancel_left,abs_mul,
          abs_of_nonneg r.coe_nonneg]
        simpa using mul_le_mul_of_nonneg_left (partials_of_lipschitz hgl x l) r.coe_nonneg)
    rw [residual] at hb
    simp only [add_sub_cancel_left] at hb
    rw [lin_scale, abs_mul, abs_of_nonneg r.coe_nonneg] at hb
    change (r:ℝ) * |lin w (g ∘ X)| ≤ r + ε at hb
    have he := lin_approx w v (g ∘ X) (fun i => by simpa [Function.comp_apply,abs_sub_comm] using hclose i)
    nlinarith [mul_le_mul_of_nonneg_left he r.coe_nonneg]
  · intro valid f hf hp
    let F (x : Point k) := f x-c*trend x
    have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
    have hF : LipschitzWith r F := lipschitz_of_partials
      (hfd.sub (trend.differentiable.const_mul c)) r
      (fun x l => (partial_residual c hfd x l).symm ▸ hp x l)
    rw [residual]
    change |lin w (F ∘ X)| ≤ r + ε
    by_cases hr : (r:ℝ) = 0
    · have hconst : F ∘ X = fun _ => F 0 := by
        funext i
        have h := hF.dist_le_mul (X i) 0
        rwa [hr, zero_mul, dist_le_zero] at h
      rw [hconst, lin, ← Finset.sum_mul, const_fit X hX j, zero_mul, abs_zero]
      exact add_nonneg r.coe_nonneg hε
    · let g (x : Point k) := F x / (r:ℝ)
      have hv (i l : Fin n) : |g (X i)-g (X l)| ≤ dist (X i) (X l) := by
        have h := hF.dist_le_mul (X i) (X l)
        rw [Real.dist_eq] at h
        simpa [g,← sub_div,abs_div,abs_of_nonneg r.coe_nonneg,div_le_iff₀
          (lt_of_le_of_ne r.coe_nonneg (Ne.symm hr)),mul_comm] using h
      have he : F ∘ X = fun i => (r:ℝ) * g (X i) :=
        funext fun i => (mul_div_cancel₀ _ hr).symm
      rw [he, lin_scale, abs_mul, abs_of_nonneg r.coe_nonneg]
      exact valid (g ∘ X) hv
