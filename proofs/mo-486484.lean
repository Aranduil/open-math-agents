import OMAStatements.S_mo_486484

/-
Non-isolation of `0` in the `L^∞` spectrum of `L f = f'' - x f'` (MO-486484).
Follows `00_03___GLM-5.5-v2_mo-486484_R3.pdf` (pp. 1-3, 12-13, Thm 1.2(c) & 6.2):
p. 1 gives `L 1 = 0`; pp. 12-13 build `v_R(x) = η(ln x/ln R) x^{-iω}` (`η ∈ C_c^∞((1,2))`,
`η = 1` on `[1.2,1.8]`) with `‖v_R‖_{L^∞} = 1` and `‖(L-iω)v_R‖_{L^∞} ≤ C₁/ln R + C₂/R^2 → 0`
for all `ω ∈ ℝ` (incl. `ω = 0`); pp. 2-3 take `ω = δ/2` to show `0` is not isolated.
Lean notes: `η` uses `ContDiffBump (3/2)` (`rIn=3/10, rOut=2/5`); `vCutoff ω R x := fMode ω R
(Real.log (max x 1))` equals `v_R` pointwise on `ℝ` and avoids `log` on `(-∞,0]`; explicit
`R = exp(max 2 (3*K/ε))` gives `< ε`. Repair (p. 13): the `1/R^2` numerator uses `‖η'‖_∞ + ‖η''‖_∞`
(not `2‖η'‖_∞`, as `‖η'‖_∞/ln R` was already separated).
-/

namespace OMA.S_mo_486484.Proof

open MeasureTheory

/-- Eigenvalue equation `L 1 = 0` (PDF p. 1, Sec. 1). -/
lemma eigenvalue_zero (x : ℝ) :
    ornsteinUhlenbeck (fun _ : ℝ => (1 : ℂ)) x = 0 := by
  simp [ornsteinUhlenbeck, iteratedDeriv_const, deriv_const]

/-- Smooth bump supported in `(1, 2)` with `bump = 1` on `[6/5, 9/5]` (PDF p. 12, Thm 6.2). -/
noncomputable def bump : ContDiffBump (3 / 2 : ℝ) where
  rIn := 3 / 10
  rOut := 2 / 5
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Complex-valued smooth cutoff `η : ℝ → ℂ` (PDF p. 12, Thm 6.2). -/
noncomputable def eta (s : ℝ) : ℂ := (bump s : ℂ)

lemma eta_eq_zero_of_dist_ge {s : ℝ} (hs : s ≤ 11 / 10 ∨ 19 / 10 ≤ s) : eta s = 0 := by
  have hrOut : bump.rOut = 2 / 5 := rfl
  have h : bump s = 0 := bump.zero_of_le_dist (c := (3 / 2 : ℝ)) (by
    rw [Real.dist_eq]; rcases hs with h | h
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith)
  simp [eta, h]

lemma eta_eq_one_of_mem {s : ℝ} (hs₁ : 6 / 5 ≤ s) (hs₂ : s ≤ 9 / 5) : eta s = 1 := by
  have hrIn : bump.rIn = 3 / 10 := rfl
  have h : bump s = 1 := bump.one_of_mem_closedBall (c := (3 / 2 : ℝ))
    (Metric.mem_closedBall.mpr (by rw [Real.dist_eq]; exact abs_le.mpr ⟨by linarith, by linarith⟩))
  simp [eta, h]

lemma eta_norm_le_one (s : ℝ) : ‖eta s‖ ≤ 1 := by simpa [eta, abs_of_nonneg bump.nonneg] using bump.le_one

lemma contDiff_eta {n : ℕ∞} : ContDiff ℝ n eta := Complex.ofRealCLM.contDiff.comp (bump.contDiff (n := n))

lemma exists_eta_bounds :
    ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ (∀ s, ‖deriv eta s‖ ≤ M₁) ∧ (∀ s, ‖iteratedDeriv 2 eta s‖ ≤ M₂) := by
  have hcs0 : HasCompactSupport eta := by
    convert bump.hasCompactSupport.smul_right (f' := fun _ : ℝ => (1 : ℂ))
    funext s; simp [eta]
  obtain ⟨M₁, hM₁⟩ := hcs0.deriv.exists_bound_of_continuous ((contDiff_eta (n := 1)).continuous_deriv le_rfl)
  have hcs : HasCompactSupport (iteratedDeriv 2 eta) := by rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hcs0.deriv.deriv
  obtain ⟨M₂, hM₂⟩ := hcs.exists_bound_of_continuous ((contDiff_eta (n := 2)).continuous_iteratedDeriv' 2)
  exact ⟨max M₁ 0, M₂, le_max_right _ _, fun s => (hM₁ s).trans (le_max_left _ _), hM₂⟩

/-- Oscillatory factor `x^{-iω} = exp(-iω s)` for `s = ln x` (PDF p. 12, Thm 6.2). -/
noncomputable def expPhase (ω s : ℝ) : ℂ := Complex.exp (-(Complex.I * (ω : ℂ) * (s : ℂ)))

/-- Logarithmic profile `f(s) = η(s / ln R) e^{-iω s}` (PDF p. 12, Thm 6.2). -/
noncomputable def fMode (ω R s : ℝ) : ℂ := eta (s / Real.log R) * expPhase ω s

/-- Approximate eigenfunction `v_R(x) = η(ln x / ln R) x^{-iω}` (PDF p. 12, Thm 6.2). -/
noncomputable def vCutoff (ω R x : ℝ) : ℂ := fMode ω R (Real.log (max x 1))

lemma norm_expPhase (ω s : ℝ) : ‖expPhase ω s‖ = 1 := by
  rw [expPhase, show -(Complex.I * (ω : ℂ) * (s : ℂ)) = ((-ω * s : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

lemma hasDerivAt_expPhase (ω s : ℝ) :
    HasDerivAt (expPhase ω) (-(Complex.I * (ω : ℂ)) * expPhase ω s) s := by
  have hlin : HasDerivAt (fun t : ℝ => -(Complex.I * (ω : ℂ) * (t : ℂ))) (-(Complex.I * (ω : ℂ))) s := by
    simpa [mul_assoc] using ((hasDerivAt_id s).ofReal_comp).const_mul (-(Complex.I * (ω : ℂ)))
  exact hlin.cexp.congr_deriv (by unfold expPhase; ring)

lemma hasDerivAt_complex_scomp (g : ℝ → ℝ) {f : ℝ → ℂ} {f' : ℂ} {g' x : ℝ}
    (hf : HasDerivAt f f' (g x)) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t : ℝ => f (g t)) (g' • f') x := hf.scomp x hg

lemma hasDerivAt_complex_mul {f g : ℝ → ℂ} {f' g' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t : ℝ => f t * g t) (f' * g x + f x * g') x := hf.mul hg

lemma hasDerivAt_complex_const_mul {f : ℝ → ℂ} {f' : ℂ} (c : ℂ) {x : ℝ}
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t : ℝ => c * f t) (c * f') x := hf.const_mul c

lemma contDiff_fMode (ω R : ℝ) {n : ℕ∞} : ContDiff ℝ n (fMode ω R) :=
  ((contDiff_eta (n := n)).comp (contDiff_id.div_const _)).mul
    (ContDiff.cexp (((contDiff_const.mul contDiff_const).mul Complex.ofRealCLM.contDiff).neg))

/-- First derivative of `fMode` and drift-oscillation cancellation (PDF p. 12, Thm 6.2). -/
lemma hasDerivAt_fMode (ω R s : ℝ) :
    HasDerivAt (fMode ω R)
      ((((Real.log R)⁻¹ : ℝ) : ℂ) * deriv eta (s / Real.log R) * expPhase ω s +
        eta (s / Real.log R) * (-(Complex.I * (ω : ℂ)) * expPhase ω s)) s := by
  have h1 : HasDerivAt (fun t : ℝ => eta (t / Real.log R))
      (((Real.log R)⁻¹ : ℝ) • deriv eta (s / Real.log R)) s := by
    have hd := ((contDiff_eta (n := 1)).differentiable one_ne_zero (s / Real.log R)).hasDerivAt
    simpa [Function.comp_def, div_eq_inv_mul] using
      hasDerivAt_complex_scomp (fun t => t / Real.log R) hd ((hasDerivAt_id s).div_const _)
  exact (hasDerivAt_complex_mul h1 (hasDerivAt_expPhase ω s)).congr_deriv (by rw [Complex.real_smul])

lemma deriv_fMode_add (ω R s : ℝ) :
    deriv (fMode ω R) s + Complex.I * (ω : ℂ) * fMode ω R s =
      (((Real.log R)⁻¹ : ℝ) : ℂ) * deriv eta (s / Real.log R) * expPhase ω s := by
  rw [(hasDerivAt_fMode ω R s).deriv]; dsimp [fMode]; ring

/-- Second derivative of `fMode` in logarithmic coordinates (PDF p. 12, Thm 6.2). -/
lemma hasDerivAt_deriv_fMode (ω R s : ℝ) :
    HasDerivAt (deriv (fMode ω R))
      (((((Real.log R)⁻¹ : ℝ) : ℂ) ^ 2 * iteratedDeriv 2 eta (s / Real.log R) -
          Complex.I * (ω : ℂ) * (((Real.log R)⁻¹ : ℝ) : ℂ) * deriv eta (s / Real.log R)) *
          expPhase ω s -
        Complex.I * (ω : ℂ) * deriv (fMode ω R) s) s := by
  set c : ℂ := (((Real.log R)⁻¹ : ℝ) : ℂ)
  have hd : HasDerivAt (deriv eta) (iteratedDeriv 2 eta (s / Real.log R)) (s / Real.log R) := by
    have h2 : Differentiable ℝ (deriv eta) := fun t => by
      simpa [iteratedDeriv_one] using (contDiff_eta (n := 2)).differentiable_iteratedDeriv 1 (by norm_num) t
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using (h2 _).hasDerivAt
  have heta' : HasDerivAt (fun t : ℝ => deriv eta (t / Real.log R))
      (((Real.log R)⁻¹ : ℝ) • iteratedDeriv 2 eta (s / Real.log R)) s := by
    simpa [Function.comp_def, div_eq_inv_mul] using hasDerivAt_complex_scomp
      (fun t : ℝ => t / Real.log R) hd ((hasDerivAt_id s).div_const (Real.log R))
  have hf' : HasDerivAt (fMode ω R) (deriv (fMode ω R) s) s :=
    ((contDiff_fMode ω R (n := 1)).differentiable one_ne_zero s).hasDerivAt
  have hsub : HasDerivAt (fun t : ℝ => c * deriv eta (t / Real.log R) * expPhase ω t -
      Complex.I * (ω : ℂ) * fMode ω R t) _ s :=
    (hasDerivAt_complex_mul (hasDerivAt_complex_const_mul c heta') (hasDerivAt_expPhase ω s)).sub
      (hasDerivAt_complex_const_mul (Complex.I * (ω : ℂ)) hf')
  refine (hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t =>
    eq_sub_of_add_eq (deriv_fMode_add ω R t))).congr_deriv ?_
  rw [Complex.real_smul]; ring

/-- Local vanishing of `v_R` on `(-∞, R]` (PDF p. 12, Thm 6.2). -/
lemma vCutoff_eventuallyEq_zero (ω : ℝ) {R : ℝ} (hR : 1 < R) {x : ℝ} (hx : x ≤ R) :
    vCutoff ω R =ᶠ[nhds x] (0 : ℝ → ℂ) := by
  have hRpos : 0 < R := by linarith
  have hlogR : 0 < Real.log R := Real.log_pos hR
  have hRlt : R < Real.exp ((11 / 10 : ℝ) * Real.log R) :=
    (Real.exp_log hRpos).symm.trans_lt (Real.exp_lt_exp.mpr (by linarith))
  filter_upwards [Iio_mem_nhds (hx.trans_lt hRlt)] with y hy
  have hdiv : Real.log (max y 1) / Real.log R ≤ 11 / 10 := by
    by_cases hy1 : y ≤ 1
    · rw [max_eq_right hy1, Real.log_one, zero_div]; linarith
    · push Not at hy1
      rw [max_eq_left hy1.le, div_le_iff₀ hlogR]
      linarith [Real.log_lt_log (by linarith : 0 < y) hy, Real.log_exp ((11 / 10 : ℝ) * Real.log R)]
  rw [vCutoff, fMode, eta_eq_zero_of_dist_ge (Or.inl hdiv), zero_mul]; rfl

/-- Smoothness, compact support, and unit `L^∞` norm of `v_R` (PDF p. 12, Thm 6.2). -/
lemma vCutoff_properties (ω : ℝ) {R : ℝ} (hR : 1 < R) :
    ContDiff ℝ 2 (vCutoff ω R) ∧ HasCompactSupport (vCutoff ω R) ∧
      eLpNorm (vCutoff ω R) ⊤ volume = 1 := by
  have hlogR : 0 < Real.log R := Real.log_pos hR
  have hcd : ContDiff ℝ 2 (vCutoff ω R) := by
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases hx1 : x ≤ 1
    · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (vCutoff_eventuallyEq_zero ω hR (hx1.trans hR.le))
    · push Not at hx1
      have hmax_cd : ContDiffAt ℝ (2 : ℕ) (fun y : ℝ => max y 1) x :=
        (contDiffAt_id (n := (2 : ℕ))).congr_of_eventuallyEq (by
          filter_upwards [Ioi_mem_nhds hx1] with y hy; exact max_eq_left (le_of_lt hy))
      have hlogmax : ContDiffAt ℝ (2 : ℕ) (Real.log ∘ fun y : ℝ => max y 1) x :=
        ((Real.contDiffAt_log (n := 2)).mpr (by positivity)).comp x hmax_cd
      exact (contDiff_fMode ω R (n := 2)).contDiffAt.comp x hlogmax
  have hcs : HasCompactSupport (vCutoff ω R) := by
    refine HasCompactSupport.of_support_subset_isCompact (K := Set.Icc R (R ^ 2))
      isCompact_Icc fun x hx => ?_
    by_contra hnot
    rcases not_and_or.mp hnot with hlt | hgt
    · exact hx ((vCutoff_eventuallyEq_zero ω hR (lt_of_not_ge hlt).le).eq_of_nhds)
    · have hxgt : R ^ 2 < x := lt_of_not_ge hgt
      have hlogge : 2 * Real.log R ≤ Real.log x := by
        have := Real.log_le_log (by positivity) hxgt.le; rwa [Real.log_pow, Nat.cast_ofNat] at this
      have hdiv : 19 / 10 ≤ Real.log (max x 1) / Real.log R := by
        rw [max_eq_left (by nlinarith : 1 ≤ x), le_div_iff₀ hlogR]; linarith
      exact hx (by simp [vCutoff, fMode, eta_eq_zero_of_dist_ge (Or.inr hdiv)])
  have hnorm : eLpNorm (vCutoff ω R) ⊤ volume = 1 := by
    have hle : ∀ x, ‖vCutoff ω R x‖ ≤ 1 := fun x => by
      rw [vCutoff, fMode, norm_mul, norm_expPhase, mul_one]; exact eta_norm_le_one _
    set x₀ : ℝ := Real.exp ((3 / 2 : ℝ) * Real.log R)
    have hx0 : ‖vCutoff ω R x₀‖ = 1 := by
      have hlog : Real.log (max x₀ 1) / Real.log R = 3 / 2 := by
        rw [max_eq_left (by linarith [Real.add_one_le_exp ((3 / 2 : ℝ) * Real.log R)]), Real.log_exp]
        field_simp [hlogR.ne']
      rw [vCutoff, fMode, hlog, eta_eq_one_of_mem (s := 3 / 2) (by norm_num) (by norm_num),
        one_mul, norm_expPhase]
    rw [eLpNorm_exponent_top, eLpNormEssSup_eq_essSup_enorm, ← iSup_eq_essSup (f := fun x => ‖vCutoff ω R x‖ₑ)]
    · refine le_antisymm (iSup_le fun x => ?_) ?_
      · simpa [ofReal_norm] using ENNReal.ofReal_le_ofReal (hle x)
      · have : ‖vCutoff ω R x₀‖ₑ = 1 := by simp [← ofReal_norm, hx0]
        exact this ▸ le_iSup (fun x => ‖vCutoff ω R x‖ₑ) x₀
    · exact fun x a ha => ((isOpen_lt continuous_const hcd.continuous.enorm).measure_pos volume ⟨x, ha⟩).ne'
  exact ⟨hcd, hcs, hnorm⟩

/-- Exact identity `(L - iω) v_R(x)` for `x > 1` via logarithmic chain rule (PDF p. 12, eq. (21)). -/
lemma ornsteinUhlenbeck_vCutoff_sub_of_gt_one (ω : ℝ) {R x : ℝ} (hx : 1 < x) :
    ornsteinUhlenbeck (vCutoff ω R) x -
        Complex.I * (ω : ℂ) * vCutoff ω R x =
      ((x : ℂ) ^ 2)⁻¹ *
        (iteratedDeriv 2 (fMode ω R) (Real.log x) - deriv (fMode ω R) (Real.log x)) -
      (Real.log R : ℂ)⁻¹ * deriv eta (Real.log x / Real.log R) * expPhase ω (Real.log x) := by
  set u := Real.log x
  have h1 : ∀ y : ℝ, 1 < y → HasDerivAt (vCutoff ω R) (((y⁻¹ : ℝ) : ℂ) * deriv (fMode ω R) (Real.log y)) y := by
    intro y hy
    have hev : vCutoff ω R =ᶠ[nhds y] fun z => fMode ω R (Real.log z) := by
      filter_upwards [Ioi_mem_nhds hy] with z hz; simp [vCutoff, max_eq_left (le_of_lt (Set.mem_Ioi.mp hz))]
    exact ((hasDerivAt_complex_scomp Real.log (hasDerivAt_fMode ω R (Real.log y))
      (Real.hasDerivAt_log (by linarith))).congr_of_eventuallyEq hev).congr_deriv
      (by rw [(hasDerivAt_fMode ω R (Real.log y)).deriv, Complex.real_smul])
  have hx0 : x ≠ 0 := by linarith
  have h2 : HasDerivAt (deriv (vCutoff ω R))
      (((x : ℂ) ^ 2)⁻¹ * (iteratedDeriv 2 (fMode ω R) u - deriv (fMode ω R) u)) x := by
    have hev : deriv (vCutoff ω R) =ᶠ[nhds x] fun y => ((y⁻¹ : ℝ) : ℂ) * deriv (fMode ω R) (Real.log y) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy; exact (h1 y (Set.mem_Ioi.mp hy)).deriv
    have hinv : HasDerivAt (fun y : ℝ => ((y⁻¹ : ℝ) : ℂ)) (-((x : ℂ) ^ 2)⁻¹) x :=
      ((hasDerivAt_inv hx0).ofReal_comp).congr_deriv (by push_cast; ring)
    have hd : HasDerivAt (deriv (fMode ω R)) (iteratedDeriv 2 (fMode ω R) u) u := by
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using ((hasDerivAt_deriv_fMode ω R u).differentiableAt).hasDerivAt
    have hcomp := hasDerivAt_complex_scomp Real.log hd (Real.hasDerivAt_log hx0)
    exact ((hasDerivAt_complex_mul hinv hcomp).congr_of_eventuallyEq hev).congr_deriv
      (by rw [Complex.real_smul]; push_cast; ring)
  have hd2 : iteratedDeriv 2 (vCutoff ω R) x =
      ((x : ℂ) ^ 2)⁻¹ * (iteratedDeriv 2 (fMode ω R) u - deriv (fMode ω R) u) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; exact h2.deriv
  have h3 : deriv (fMode ω R) u + Complex.I * (ω : ℂ) * fMode ω R u =
      (Real.log R : ℂ)⁻¹ * deriv eta (u / Real.log R) * expPhase ω u := by
    rw [deriv_fMode_add, Complex.ofReal_inv]
  have hv : vCutoff ω R x = fMode ω R u := by simp [vCutoff, u, max_eq_left hx.le]
  rw [ornsteinUhlenbeck, (h1 x hx).deriv, hd2, hv,
    ← mul_assoc, Complex.ofReal_inv, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (by linarith)), one_mul]
  linear_combination -h3

/-- Uniform derivative bounds for `fMode` (PDF p. 13, Thm 6.2). -/
lemma norm_fMode_deriv2_sub_le (ω : ℝ) {R : ℝ} (hR : Real.exp 1 < R)
    {M₁ M₂ : ℝ} (hM₁ : ∀ s, ‖deriv eta s‖ ≤ M₁)
    (hM₂ : ∀ s, ‖iteratedDeriv 2 eta s‖ ≤ M₂) (s : ℝ) :
    ‖iteratedDeriv 2 (fMode ω R) s - deriv (fMode ω R) s‖ ≤
      M₁ + M₂ + (1 + 2 * M₁) * |ω| + ω ^ 2 := by
  set b := Real.log R
  have hb : 1 < b := (Real.log_exp 1).symm.trans_lt (Real.log_lt_log (Real.exp_pos 1) hR)
  have hbp : 0 < b := by linarith
  have hinv : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb.le
  set c : ℂ := (b : ℂ)⁻¹
  have hc : ‖c‖ = b⁻¹ := by rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hbp]
  have hc1 : ‖c‖ ≤ 1 := hc.le.trans hinv
  have hf' : ‖deriv (fMode ω R) s‖ ≤ M₁ + |ω| := by
    rw [eq_sub_of_add_eq (deriv_fMode_add ω R s), Complex.ofReal_inv]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_mul, norm_expPhase, mul_one, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hbp]
      exact (mul_le_mul hinv (hM₁ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    · rw [norm_mul, fMode, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, norm_expPhase, mul_one]
      exact mul_le_of_le_one_right (abs_nonneg ω) (eta_norm_le_one _)
  have hd2 : iteratedDeriv 2 (fMode ω R) s =
      (c ^ 2 * iteratedDeriv 2 eta (s / b) - Complex.I * (ω : ℂ) * c * deriv eta (s / b)) *
          expPhase ω s -
        Complex.I * (ω : ℂ) * deriv (fMode ω R) s := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, (hasDerivAt_deriv_fMode ω R s).deriv, Complex.ofReal_inv]
  have hf'' : ‖iteratedDeriv 2 (fMode ω R) s‖ ≤ (M₂ + M₁ * |ω|) + (|ω| * M₁ + ω ^ 2) := by
    rw [hd2]
    refine (norm_sub_le _ _).trans ?_
    gcongr
    · rw [norm_mul, norm_expPhase, mul_one]
      refine (norm_sub_le _ _).trans ?_
      gcongr
      · rw [norm_mul, norm_pow]
        exact (mul_le_mul (pow_le_one₀ (norm_nonneg _) hc1) (hM₂ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      · rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, hc]
        rw [mul_comm M₁ |ω|]; gcongr
        · nlinarith [abs_nonneg ω]
        · exact hM₁ _
    · rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      nlinarith [abs_nonneg ω, sq_abs ω]
  refine (norm_sub_le _ _).trans ((add_le_add hf'' hf').trans_eq ?_)
  rw [mul_comm |ω| M₁, add_mul, one_mul]
  have h2 : 2 * M₁ * |ω| = M₁ * |ω| + M₁ * |ω| := by ring
  linarith

/-- Pointwise residual estimate `‖(L - iω) v_R(x)‖ ≤ C₁ / ln R + C₂ / R^2`
(PDF p. 13, Thm 6.2; repaired numerator `M₁ + M₂ + ...` instead of `2 M₁ + M₂ + ...`). -/
lemma ornsteinUhlenbeck_vCutoff_sub_norm_le (ω : ℝ) {R : ℝ} (hR : Real.exp 1 < R)
    {M₁ M₂ : ℝ} (hM₁0 : 0 ≤ M₁) (hM₁ : ∀ s, ‖deriv eta s‖ ≤ M₁)
    (hM₂ : ∀ s, ‖iteratedDeriv 2 eta s‖ ≤ M₂) (x : ℝ) :
    ‖ornsteinUhlenbeck (vCutoff ω R) x -
        Complex.I * (ω : ℂ) * vCutoff ω R x‖ ≤
      M₁ / Real.log R + (M₁ + M₂ + (1 + 2 * M₁) * |ω| + ω ^ 2) / R ^ 2 := by
  set b := Real.log R
  have hb : 1 < b := (Real.log_exp 1).symm.trans_lt (Real.log_lt_log (Real.exp_pos 1) hR)
  have hbp : 0 < b := by linarith
  have hR1 : 1 < R := lt_trans (by linarith [Real.add_one_le_exp 1]) hR
  have hRpos : 0 < R := by linarith
  by_cases hxR : x ≤ R
  · have hev := vCutoff_eventuallyEq_zero ω hR1 hxR
    have hd1 : deriv (vCutoff ω R) x = 0 := (hev.deriv_eq).trans (by simp)
    have hd2 : iteratedDeriv 2 (vCutoff ω R) x = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv.deriv_eq]; simp
    rw [ornsteinUhlenbeck, hd1, hd2, hev.eq_of_nhds]
    simp only [Pi.zero_apply, mul_zero, sub_zero, norm_zero]
    have hM₂0 : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0)
    exact add_nonneg (div_nonneg hM₁0 hbp.le)
      (div_nonneg (by nlinarith [abs_nonneg ω, sq_nonneg ω, mul_nonneg hM₁0 (abs_nonneg ω)]) (by positivity))
  · push Not at hxR
    set s := Real.log x
    rw [ornsteinUhlenbeck_vCutoff_sub_of_gt_one ω (R := R) (hR1.trans hxR)]
    refine (norm_sub_le _ _).trans ?_
    rw [add_comm (M₁ / b)]
    gcongr
    · have hxpos : 0 < x := hRpos.trans hxR
      rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hxpos, div_eq_inv_mul]
      exact (mul_le_mul (inv_anti₀ (by positivity) (pow_le_pow_left₀ hRpos.le hxR.le 2))
        (norm_fMode_deriv2_sub_le ω hR hM₁ hM₂ s) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    · rw [norm_mul, norm_mul, norm_expPhase, mul_one, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hbp, div_eq_inv_mul (a := M₁)]
      exact mul_le_mul_of_nonneg_left (hM₁ _) (inv_nonneg.mpr hbp.le)

/-- Every purely imaginary point `iω` (`ω ∈ ℝ`) belongs to the `L^∞` approximate point spectrum
of `L` witnessed on `C_c^2(ℝ, ℂ)` (PDF pp. 12-13, Thm 6.2). -/
theorem inApproxPointSpectrum_imag (ω : ℝ) : inApproxPointSpectrum (Complex.I * (ω : ℂ)) := by
  intro ε hε
  obtain ⟨M₁, M₂, hM₁0, hM₁, hM₂⟩ := exists_eta_bounds
  set C₂ : ℝ := M₁ + M₂ + (1 + 2 * M₁) * |ω| + ω ^ 2
  set K : ℝ := M₁ + C₂ + 1
  have hC₂0 : 0 ≤ C₂ := by
    have := (norm_nonneg _).trans (hM₂ 0)
    nlinarith [abs_nonneg ω, sq_nonneg ω, mul_nonneg hM₁0 (abs_nonneg ω)]
  set L : ℝ := max 2 (3 * K / ε)
  set R : ℝ := Real.exp L
  have hLge : 3 * K / ε ≤ L := le_max_right _ _
  have hLpos : 0 < L := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have h3 : 3 * K ≤ L * ε := (div_le_iff₀ hε).mp hLge
  have hR_gt : Real.exp 1 < R := Real.exp_lt_exp.mpr (by linarith [le_max_left 2 (3 * K / ε)])
  have hR1 : 1 < R := lt_trans (by linarith [Real.add_one_le_exp 1]) hR_gt
  have hR2_ge : 2 * L ≤ R ^ 2 := by
    have : 2 * L + 1 ≤ R ^ 2 := by simpa [R, two_mul, Real.exp_add, sq] using Real.add_one_le_exp (2 * L)
    linarith
  have ht1 : M₁ / Real.log R < ε / 3 := by rw [Real.log_exp, div_lt_iff₀ hLpos]; nlinarith
  have ht2 : C₂ / R ^ 2 < ε / 3 := by rw [div_lt_iff₀ (by positivity)]; nlinarith
  obtain ⟨hcd, hcs, hnorm⟩ := vCutoff_properties ω hR1
  refine ⟨vCutoff ω R, hcd, hcs, hnorm, ?_⟩
  rw [eLpNorm_exponent_top]
  exact (eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall
    (ornsteinUhlenbeck_vCutoff_sub_norm_le ω hR_gt hM₁0 hM₁ hM₂))).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith))

end OMA.S_mo_486484.Proof

/-- Non-isolation of `0` in the `L^∞` spectrum (PDF pp. 1-3, Thm 1.2(c); `ω = δ / 2`). -/
theorem OMA.solution : type_of% @OMA.S_mo_486484.main := by
  refine ⟨OMA.S_mo_486484.Proof.eigenvalue_zero, OMA.S_mo_486484.Proof.inApproxPointSpectrum_imag, ?_⟩
  intro δ hδ
  refine ⟨Complex.I * ((δ / 2 : ℝ) : ℂ), ?_, ?_, OMA.S_mo_486484.Proof.inApproxPointSpectrum_imag (δ / 2)⟩
  · intro h; have := congr_arg Complex.im h; simp at this; linarith
  · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]; linarith
