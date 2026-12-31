import OMAStatements.S_mo_423365_c2

-- Problem: Explicit error bounds for orthogonal polynomials with exponential weights
-- Upstream: formal-conjectures statements/mo-423365-c2.lean:0 (declaration OMA.S_mo_423365_c2.main)
-- Source: https://mathoverflow.net/questions/423365 (anon1802).
-- Corrected statement by @shingokmg. This proof is for the full sequence.
-- Murugan, Van Zyl and Watanabe, arXiv:2608.07258, Sec. 7.2, (7.19)-(7.20),
-- predicted this constant and discussed the Meixner-Pollaczek comparison family.
-- The nonsingular case was known from Kriecherbauer and McLaughlin (1999).
-- Standard reference formulas appear in DLMF 18.19, 18.22, 18.23 and 5.11.
-- Here two variational bounds and a real Fourier approximation give the
-- constant term for every exponent greater than -1, without assuming a rate.

/-! ## GammaPair -/
section

noncomputable section
open Filter Topology MeasureTheory Set
open scoped FourierTransform RealInnerProductSpace Real
namespace Comparison

def logGammaKernel (a x : ℝ) : ℂ := ↑(Real.exp (a*x - Real.exp x))
def lineArg (a y : ℝ) : ℂ := a + y * Complex.I

theorem arg_real (a y : ℝ) : (lineArg a y).re = a := by simp [lineArg]

/-- Euler's integral in logarithmic coordinates. -/
theorem gamma_line {a : ℝ} (ha : 0 < a) (y : ℝ) :
    Complex.Gamma (lineArg a y) =
      ∫ x : ℝ, Complex.exp ((↑(x*y):ℂ) * Complex.I) * logGammaKernel a x := by
  rw [Complex.Gamma_eq_integral (by rwa [arg_real]), Complex.GammaIntegral]
  have hm : MonotoneOn Real.exp univ := fun _ _ _ _ h => Real.exp_le_exp.mpr h
  have he := integral_image_eq_integral_deriv_smul_of_monotoneOn MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) hm
    (fun x => (↑(Real.exp (-x)):ℂ) * (↑x:ℂ) ^ (lineArg a y - 1))
  rw [image_univ, Real.range_exp, setIntegral_univ] at he
  rw [he]
  congr 1
  ext x
  rw [Complex.real_smul, Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos x).ne'),
    ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp, logGammaKernel]
  simp only [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  unfold lineArg
  push_cast
  ring

theorem kernel_mass {a : ℝ} (ha : 0 < a) :
    (∫ x, logGammaKernel a x) = (↑(Real.Gamma a) : ℂ) := by
  simpa [lineArg,Complex.Gamma_ofReal] using (gamma_line ha 0).symm

theorem kernel_integrable {a : ℝ} (ha : 0 < a) : Integrable (logGammaKernel a) := by
  by_contra h
  have hh := kernel_mass ha
  rw [integral_undef h] at hh
  exact (Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos ha).ne') hh.symm

theorem kernel_product {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ x, logGammaKernel a x * logGammaKernel b x) =
      (↑(Real.Gamma (a+b) / (2:ℝ)^(a+b)) : ℂ) := by
  have h : (fun x => logGammaKernel a x * logGammaKernel b x) =
      fun x => (↑((2:ℝ)^(a+b)) : ℂ)⁻¹ * logGammaKernel (a+b) (x + Real.log 2) := by
    ext x
    simp only [logGammaKernel,Real.exp_add x (Real.log 2),Real.exp_log (by norm_num : (0:ℝ)<2),
      Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),Complex.ofReal_exp,
      ← Complex.exp_neg, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h, integral_const_mul, integral_add_right_eq_self, kernel_mass (by positivity),
    Complex.ofReal_div, div_eq_mul_inv, mul_comm]

theorem gamma_bounded {a : ℝ} (ha : 0 < a) (y : ℝ) :
    ‖Complex.Gamma (lineArg a y)‖ ≤ Real.Gamma a := by
  rw [gamma_line ha]
  apply le_trans (norm_integral_le_integral_norm _)
  have he : (fun x : ℝ => ‖Complex.exp ((↑(x*y):ℂ) * Complex.I) * logGammaKernel a x‖) =
      fun x => (logGammaKernel a x).re := by
    ext x
    rw [norm_mul, Complex.norm_exp, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
      Real.exp_zero, one_mul, logGammaKernel, Complex.norm_real, Real.norm_of_nonneg
      (Real.exp_pos _).le, Complex.ofReal_re]
  rw [he]
  exact le_of_eq ((integral_re (kernel_integrable ha)).trans
    (by rw [kernel_mass ha]; rfl))

theorem gamma_step {a : ℝ} (ha : 0 < a) (y : ℝ) :
    Complex.Gamma (lineArg (a+1) y) = lineArg a y * Complex.Gamma (lineArg a y) := by
  rw [show lineArg (a+1) y = lineArg a y + 1 by unfold lineArg; push_cast; ring]
  exact Complex.Gamma_add_one _ (fun h => by
    have := arg_real a y; rw [h, Complex.zero_re] at this; linarith)

theorem gamma_line_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (fun y => Complex.Gamma (lineArg a y)) := by
  have hc : Continuous (fun y => Complex.Gamma (lineArg a y)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hs : ∀ m : ℕ, lineArg a x ≠ -↑m := by
      intro m h
      have hh := arg_real a x
      rw [h, Complex.neg_re,Complex.natCast_re] at hh
      linarith
    exact (Complex.differentiableAt_Gamma _ hs).continuousAt.comp
      (show Continuous (lineArg a) by unfold lineArg; fun_prop).continuousAt
  apply (integrable_inv_one_add_sq.const_mul (Real.Gamma (a+1+1+1) / a)).mono'
    hc.aestronglyMeasurable
  filter_upwards with y
  have hs := gamma_bounded (show 0 < a+1+1+1 by positivity) y
  rw [gamma_step (by positivity), gamma_step (by positivity), gamma_step ha,
    norm_mul, norm_mul, norm_mul] at hs
  have h0 : a ≤ ‖lineArg a y‖ := by simpa only [arg_real] using Complex.re_le_norm (lineArg a y)
  have h1 (b : ℝ) (hb : 1 ≤ b) : Real.sqrt (1+y^2) ≤ ‖lineArg b y‖ := by
    apply (Real.sqrt_le_iff).mpr
    rw [Complex.sq_norm,Complex.normSq_apply,arg_real,show (lineArg b y).im = y by simp [lineArg]]
    exact ⟨norm_nonneg _, by nlinarith⟩
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), le_div_iff₀ ha]
  apply le_trans _ hs
  calc
    _ = Real.sqrt (1+y^2) * (Real.sqrt (1+y^2) * (a * ‖Complex.Gamma (lineArg a y)‖)) := by
      rw [← mul_assoc, ← sq, Real.sq_sqrt (by positivity)]
      ring
    _ ≤ _ := by gcongr <;> first | exact h0 | exact h1 _ (by linarith)

theorem transform_gamma {a : ℝ} (ha : 0 < a) (u : ℝ) :
    𝓕 (logGammaKernel a) u = Complex.Gamma (lineArg a (-2*π*u)) := by
  rw [Real.fourier_real_eq_integral_exp_smul, gamma_line ha]
  congr 1
  ext x
  rw [smul_eq_mul,show -2*π*x*u=x*(-2*π*u) by ring]

theorem inv_transform_gamma {a : ℝ} (ha : 0 < a) (u : ℝ) :
    𝓕⁻ (logGammaKernel a) u = Complex.Gamma (lineArg a (2*π*u)) := by
  rw [Real.fourierInv_eq_fourier_neg, transform_gamma ha, show -2*π*(-u)=2*π*u by ring]

theorem gamma_flip {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ u, Complex.Gamma (lineArg a (2*π*u)) * Complex.Gamma (lineArg b (-2*π*u))) =
      (↑(Real.Gamma (a+b)/(2:ℝ)^(a+b)) : ℂ) := by
  have hi : Integrable (𝓕 (logGammaKernel a)) := by
    rw [show 𝓕 (logGammaKernel a) = fun u => Complex.Gamma (lineArg a (-2*π*u)) from
      funext (transform_gamma ha)]
    exact (integrable_comp_mul_left_iff (fun y => Complex.Gamma (lineArg a y))
      (by positivity : -2*π ≠ 0)).mpr (gamma_line_integrable ha)
  have hj : Integrable (𝓕⁻ (logGammaKernel a)) := by
    rw [show 𝓕⁻ (logGammaKernel a) = fun u => Complex.Gamma (lineArg a (2*π*u)) from
      funext (inv_transform_gamma ha)]
    exact (integrable_comp_mul_left_iff (fun y => Complex.Gamma (lineArg a y))
      (by positivity : 2*π ≠ 0)).mpr (gamma_line_integrable ha)
  have hc : Continuous (logGammaKernel a) := by unfold logGammaKernel; fun_prop
  have h : (∫ u, 𝓕 (logGammaKernel b) u * 𝓕⁻ (logGammaKernel a) u) =
      ∫ x, logGammaKernel b x * 𝓕 (𝓕⁻ (logGammaKernel a)) x := by
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner (kernel_integrable hb) hj
  rw [hc.fourier_fourierInv_eq (kernel_integrable ha) hi,kernel_product hb ha,add_comm b a] at h
  rw [← h]
  congr 1
  ext u
  rw [transform_gamma hb,inv_transform_gamma ha,mul_comm]

end Comparison

end
end

/-! ## Comparison -/
section


/- Comparison by extremality of the leading coefficient. -/
noncomputable section
open Filter Topology MeasureTheory Polynomial
open OMA.S_mo_423365_c2
namespace Comparison

abbrev Poly := Polynomial ℝ
abbrev Family := ℕ → Poly

def pair (w : ℝ → ℝ) (u v : Poly) (x : ℝ) := u.eval x * v.eval x * w x

def graded (p : Family) : Prop :=
  ∀ n, (p n).natDegree = n ∧ 0 < (p n).leadingCoeff

theorem top_coeff {p : Family} (hp : graded p) (n : ℕ) :
    (p n).coeff n = (p n).leadingCoeff := by
  simpa only [(hp n).1] using (coeff_natDegree (p := p n))

/-- Extend tests on a graded basis to all polynomials of bounded degree. -/
theorem represent {w : ℝ → ℝ} {p : Family} (hp : graded p) (u : Poly) (n : ℕ)
    (hb : ∀ j ≤ n, Integrable (pair w u (p j)) ∧
       (∫ x, pair w u (p j) x) = if n = j then 1 else 0)
    (r : Poly) (hr : r.natDegree ≤ n) :
    Integrable (pair w u r) ∧ (∫ x, pair w u r x) = r.coeff n / (p n).leadingCoeff := by
  suffices claim : ∀ k : ℕ, ∀ s : Poly, s.natDegree < k → s.natDegree ≤ n →
      Integrable (pair w u s) ∧ (∫ x, pair w u s x) = s.coeff n / (p n).leadingCoeff by
    exact claim (n+1) r (by omega) hr
  intro k
  induction k with
  | zero => intro s hs; omega
  | succ k ih =>
    intro s hs hsn
    by_cases hz : s = 0
    · subst s
      unfold pair; simp
    let m := s.natDegree
    let a := s.coeff m / (p m).leadingCoeff
    let t := s - a • p m
    have ht : t.natDegree ≤ m :=
      (natDegree_sub_le _ _).trans (max_le le_rfl ((natDegree_smul_le _ _).trans (hp m).1.le))
    have htm : t.coeff m = 0 := by
      simp only [t, coeff_sub, coeff_smul, smul_eq_mul, top_coeff hp, a]
      rw [div_mul_cancel₀ _ (hp m).2.ne', sub_self]
    have rt : Integrable (pair w u t) ∧
        (∫ x, pair w u t x) = t.coeff n / (p n).leadingCoeff := by
      by_cases ht0 : t = 0
      · unfold pair; simp [ht0]
      have hlt : t.natDegree < m := lt_of_le_of_ne ht fun he => by
        rw [← he, coeff_natDegree] at htm
        exact ht0 (leadingCoeff_eq_zero.mp htm)
      exact ih t (lt_of_lt_of_le hlt (Nat.le_of_lt_succ hs)) (ht.trans hsn)
    have rb := hb m hsn
    have he : pair w u s = fun x => pair w u t x + a * pair w u (p m) x := by
      ext x
      simp only [t, pair, eval_sub, eval_smul, smul_eq_mul]
      ring
    rw [he]
    refine ⟨rt.1.add (rb.1.const_mul a), ?_⟩
    rw [integral_add rt.1 (rb.1.const_mul a), integral_const_mul, rt.2, rb.2]
    simp only [t, coeff_sub, coeff_smul, smul_eq_mul]
    split
    · next heq =>
      rw [heq, top_coeff hp]
      field_simp [(hp m).2.ne']
      ring
    · next heq =>
      rw [coeff_eq_zero_of_natDegree_lt (show (p m).natDegree < n by
        rw [(hp m).1]; exact lt_of_le_of_ne hsn (Ne.symm heq))]
      ring

theorem positive_ae (ρ : ℝ) : ∀ᵐ x, 0 < weight ρ x := by
  have h : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
  filter_upwards [h] with x hx
  exact mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr hx) _) (Real.exp_pos _)

theorem diag {ρ : ℝ} {p : Family} (hp : IsNormalizedFamily ρ p) (n : ℕ) :
    Integrable (pair (weight ρ) (p n) (p n)) ∧
    (∫ x, pair (weight ρ) (p n) (p n) x) = 1 := by
  have h : (∫ x, pair (weight ρ) (p n) (p n) x) = 1 := by
    simpa [pair] using hp.2 n n
  refine ⟨?_, h⟩
  by_contra hn
  rw [integral_undef hn] at h
  norm_num at h

theorem cross {ρ : ℝ} {p : Family} (hp : IsNormalizedFamily ρ p) (n j : ℕ) :
    Integrable (pair (weight ρ) (p n) (p j)) := by
  apply ((diag hp n).1.add (diag hp j).1).mono'
  · apply Measurable.aestronglyMeasurable
    unfold pair weight
    refine (((p n).continuous.measurable.mul (p j).continuous.measurable).mul ?_)
    exact (measurable_id.abs.pow_const ρ).mul (by fun_prop)
  filter_upwards [positive_ae ρ] with x hx
  simp only [pair, Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_of_pos hx]
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ hx.le
  nlinarith [sq_nonneg (|(p n).eval x| - |(p j).eval x|),
    sq_abs ((p n).eval x), sq_abs ((p j).eval x)]

/-- Dual trials can be high degree. Their first n+1 moments are prescribed
in the reference basis q, and they are tested with the reciprocal multiplier. -/
def dualCost (ρ : ℝ) (v : ℝ → ℝ) (d : Poly) (x : ℝ) :=
  (d.eval x * v x)^2 / weight ρ x

def primal (ρ : ℝ) (q : Family) (n : ℕ) (u : Poly) : Prop :=
  u.natDegree ≤ n ∧ u.coeff n = (q n).leadingCoeff ∧
    Integrable (pair (weight ρ) u u)

def dual (ρ : ℝ) (v : ℝ → ℝ) (q : Family) (n : ℕ) (d : Poly) : Prop :=
  (∀ j ≤ n, Integrable (pair v d (q j)) ∧
     (∫ x, pair v d (q j) x) = if n = j then 1 else 0) ∧
    Integrable (dualCost ρ v d)

def ratio (q p : Family) (n : ℕ) := (q n).leadingCoeff / (p n).leadingCoeff

theorem upper {ρ : ℝ} {q p : Family} {n : ℕ} {u : Poly}
    (hp : IsNormalizedFamily ρ p) (hu : primal ρ q n u) :
    2 * ratio q p n ≤ 1 + ∫ x, pair (weight ρ) u u x := by
  have ht := represent (w := weight ρ) hp.1 (p n) n
    (fun j _ => ⟨cross hp n j, hp.2 n j⟩) u hu.1
  have h : (fun x => 2 * pair (weight ρ) (p n) u x) ≤ᵐ[volume]
      (fun x => pair (weight ρ) (p n) (p n) x + pair (weight ρ) u u x) := by
    filter_upwards [positive_ae ρ] with x hx
    unfold pair
    nlinarith [mul_nonneg (sq_nonneg ((p n).eval x - u.eval x)) hx.le]
  have hi := integral_mono_ae (ht.1.const_mul 2) ((diag hp n).1.add hu.2.2) h
  simp only [Pi.add_apply, integral_const_mul, integral_add (diag hp n).1 hu.2.2,
    ht.2, hu.2.1, (diag hp n).2] at hi
  exact hi

theorem lower {ρ : ℝ} {q p : Family} {v : ℝ → ℝ} {n : ℕ} {d : Poly}
    (hp : IsNormalizedFamily ρ p) (hq : graded q) (hd : dual ρ v q n d) :
    2 * (ratio q p n)⁻¹ ≤ 1 + ∫ x, dualCost ρ v d x := by
  have ht := represent hq d n hd.1 (p n) (hp.1 n).1.le
  have h : (fun x => 2 * pair v d (p n) x) ≤ᵐ[volume]
      (fun x => pair (weight ρ) (p n) (p n) x + dualCost ρ v d x) := by
    filter_upwards [positive_ae ρ] with x hx
    unfold pair dualCost
    rw [← sub_le_iff_le_add', le_div_iff₀ hx]
    nlinarith [sq_nonneg ((p n).eval x * weight ρ x - d.eval x * v x)]
  have hi := integral_mono_ae (ht.1.const_mul 2) ((diag hp n).1.add hd.2) h
  simp only [Pi.add_apply, integral_const_mul, integral_add (diag hp n).1 hd.2,
    ht.2, top_coeff hp.1, (diag hp n).2] at hi
  rw [ratio, inv_div]
  exact hi

/-- Uniformly in all sufficiently large degrees, the two trial costs lie on
opposite sides of 1 to first order, with arbitrarily small upper slack. -/
def Trials (ρ : ℝ) (v : ℝ → ℝ) (q : Family) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ u d, primal ρ q n u ∧ dual ρ v q n d ∧
      (n : ℝ) * ((∫ x, pair (weight ρ) u u x) - 1) ≤ c + ε ∧
      (n : ℝ) * ((∫ x, dualCost ρ v d x) - 1) ≤ -c + ε

/-- Two explicit comparison polynomials suffice for an error certificate. -/
theorem certificate {ρ : ℝ} {q p : Family} {v : ℝ → ℝ} {n : ℕ} {u d : Poly}
    (hp : IsNormalizedFamily ρ p) (hq : graded q)
    (hu : primal ρ q n u) (hd : dual ρ v q n d) :
    -((∫ x, dualCost ρ v d x) - 1) ≤ 2 * (ratio q p n - 1) ∧
    2 * (ratio q p n - 1) ≤ (∫ x, pair (weight ρ) u u x) - 1 := by
  have h : 0 < ratio q p n := div_pos (hq n).2 (hp.1 n).2
  have hrec : 2 ≤ ratio q p n + (ratio q p n)⁻¹ := by
    rw [← sub_le_iff_le_add', inv_eq_one_div, le_div_iff₀ h]
    nlinarith [sq_nonneg (ratio q p n - 1)]
  exact ⟨by linarith [lower hp hq hd], by linarith [upper hp hu]⟩

theorem ratio_limit {ρ c : ℝ} {q p : Family} {v : ℝ → ℝ}
    (hp : IsNormalizedFamily ρ p) (hq : graded q) (ht : Trials ρ v q c) :
    Tendsto (fun n : ℕ => (n : ℝ) * (ratio q p n - 1)) atTop (𝓝 (c/2)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [ht ε hε] with n hn
  obtain ⟨u,d,hu,hd,hu',hd'⟩ := hn
  obtain ⟨hl,hr⟩ := certificate hp hq hu hd
  have hn' : 0 ≤ (n : ℝ) := by positivity
  rw [Real.dist_eq, abs_lt]
  constructor
  · linarith [mul_le_mul_of_nonneg_left hl hn']
  · linarith [mul_le_mul_of_nonneg_left hr hn']

theorem from_first_order {r : ℕ → ℝ} {C : ℝ}
    (h : Tendsto (fun n : ℕ => (n : ℝ) * (r n - 1)) atTop (𝓝 C)) :
    Tendsto r atTop (𝓝 1) := by
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hh := (hi.mul h).add (tendsto_const_nhds (x := (1 : ℝ)))
  rw [zero_mul, zero_add] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- Taking adjacent ratios cancels the whole common first-order term. -/
theorem adjacent {r : ℕ → ℝ} {C : ℝ}
    (h : Tendsto (fun n : ℕ => (n : ℝ) * (r n - 1)) atTop (𝓝 C)) :
    Tendsto (fun n : ℕ => (↑(n+1 : ℕ) : ℝ) * (r (n+1) / r n - 1)) atTop (𝓝 0) := by
  have h1 := from_first_order h
  have hd := (((h.comp (tendsto_add_atTop_nat 1)).sub h).sub
    (h1.sub (tendsto_const_nhds (x := (1 : ℝ))))).div h1 one_ne_zero
  rw [sub_self, sub_self, sub_zero, zero_div] at hd
  apply hd.congr'
  filter_upwards [h1.eventually (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with n hn
  have hn' : r n ≠ 0 := ne_of_gt hn
  simp only [Pi.div_apply, Function.comp_apply, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

def model (ρ : ℝ) (n : ℕ) := Real.pi / 4 * (n : ℝ) * Real.sqrt (1 + ρ / (n : ℝ))

theorem root_limit (ρ : ℝ) :
    Tendsto (fun n : ℕ => Real.sqrt (1 + ρ / (n : ℝ))) atTop (𝓝 1) := by
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa only [div_eq_mul_inv, mul_zero, add_zero, Real.sqrt_one] using
    ((tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := ρ)).mul hi)).sqrt

theorem model_limit (ρ : ℝ) (hρ : -1 < ρ) :
    Tendsto (fun n : ℕ => model ρ n - Real.pi / 4 * (n : ℝ))
      atTop (𝓝 (Real.pi * ρ / 8)) := by
  have hi := (tendsto_const_nhds (x := Real.pi / 4 * ρ)).div
    ((root_limit ρ).add (tendsto_const_nhds (x := (1 : ℝ)))) (by norm_num)
  rw [show Real.pi / 4 * ρ / (1 + 1) = Real.pi * ρ / 8 by ring] at hi
  apply hi.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hpos : 0 ≤ 1 + ρ / (n : ℝ) := by
    have h : -1 ≤ ρ / (n : ℝ) := (le_div_iff₀ hn0).2 (by linarith)
    linarith
  have hs := Real.sq_sqrt hpos
  have hs1 : 0 < Real.sqrt (1 + ρ / (n : ℝ)) + 1 := by positivity
  dsimp only [model, Pi.div_apply]
  rw [div_eq_iff hs1.ne']
  have hh : (n : ℝ) * (Real.sqrt (1 + ρ / (n : ℝ)) ^ 2 - 1) = ρ := by
    rw [hs, add_sub_cancel_left, mul_div_cancel₀ _ hn0.ne']
  linear_combination -(Real.pi / 4) * hh

/-- Transfer of the comparison to the target recurrence. -/
theorem transfer {ρ c : ℝ} {q p : Family} {v : ℝ → ℝ}
    (hρ : -1 < ρ) (hp : IsNormalizedFamily ρ p)
    (hq : graded q) (hm : ∀ n : ℕ, 0 < n → recurrenceCoefficient q n = model ρ n)
    (ht : Trials ρ v q c) :
    Tendsto (correction p) atTop (𝓝 (Real.pi * ρ / 8)) := by
  have h := adjacent (ratio_limit hp hq ht)
  have hr := (root_limit ρ).comp (tendsto_add_atTop_nat 1)
  have ha := ((tendsto_const_nhds (x := Real.pi / 4)).mul hr).mul h
  have hb := (model_limit ρ hρ).comp (tendsto_add_atTop_nat 1)
  have hc := ha.add hb
  rw [mul_zero, zero_add] at hc
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply hc.congr'
  filter_upwards with n
  have he : recurrenceCoefficient p (n + 1) =
      model ρ (n + 1) * (ratio q p (n+1) / ratio q p n) := by
    rw [← hm _ (by omega)]
    simp only [recurrenceCoefficient, Nat.add_sub_cancel, ratio]
    field_simp [(hp.1 n).2.ne', (hp.1 (n+1)).2.ne', (hq n).2.ne', (hq (n+1)).2.ne']
  simp only [Function.comp_apply, correction, he, model]
  ring

def AnalyticInput : Prop :=
  ∀ ρ : ℝ, -1 < ρ → ∃ (v : ℝ → ℝ) (q : Family) (c : ℝ), graded q ∧
    (∀ n : ℕ, 0 < n → recurrenceCoefficient q n = model ρ n) ∧ Trials ρ v q c

/-- Exact conclusion of the corrected card, conditional on the two trial estimates. -/
theorem reduction (h : AnalyticInput) : ∀ (ρ : ℝ), -1 < ρ → ∀ (p : ℕ → Polynomial ℝ),
    IsNormalizedFamily ρ p →
    Tendsto (correction p) atTop (nhds (Real.pi * ρ / 8)) := by
  intro ρ hρ p hp
  obtain ⟨v, q, c, hq, hm, ht⟩ := h ρ hρ
  exact transfer hρ hp hq hm ht

end Comparison

end
end

/-! ## Packets -/
section


noncomputable section
open Filter Topology MeasureTheory Polynomial
open OMA.S_mo_423365_c2
namespace Comparison

structure Packet where
  indices : Finset ℕ
  amp : ℕ → ℝ

def mix (q : Family) (b : Packet) : Poly :=
  ∑ j ∈ b.indices, b.amp j • q j

def mass (b : Packet) := ∑ j ∈ b.indices, (b.amp j)^2

def ON (v : ℝ → ℝ) (q : Family) :=
  ∀ i j, Integrable (pair v (q i) (q j)) ∧
    (∫ x, pair v (q i) (q j) x) = if i = j then 1 else 0

theorem integrate_mix {v : ℝ → ℝ} {q : Family} (b : Packet) (r : Poly)
    (h : ∀ j ∈ b.indices, Integrable (pair v (q j) r)) :
    Integrable (pair v (mix q b) r) ∧
      (∫ x, pair v (mix q b) r x) =
        ∑ j ∈ b.indices, b.amp j * ∫ x, pair v (q j) r x := by
  have he : pair v (mix q b) r = fun x =>
      ∑ j ∈ b.indices, b.amp j * pair v (q j) r x := by
    ext x
    simp only [pair, mix, eval_finsetSum, eval_smul, smul_eq_mul, Finset.sum_mul, mul_assoc]
  rw [he]
  have hi := fun j hj => (h j hj).const_mul (b.amp j)
  exact ⟨integrable_finsetSum _ hi, by rw [integral_finsetSum _ hi]; simp [integral_const_mul]⟩

theorem moment {v : ℝ → ℝ} {q : Family} (ho : ON v q) (b : Packet) (i : ℕ) :
    Integrable (pair v (mix q b) (q i)) ∧
      (∫ x, pair v (mix q b) (q i) x) = if i ∈ b.indices then b.amp i else 0 := by
  obtain ⟨hi,he⟩ := integrate_mix b (q i) (fun j _ => (ho j i).1)
  refine ⟨hi, ?_⟩
  rw [he]
  simp only [(ho _ i).2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']

theorem parseval {v : ℝ → ℝ} {q : Family} (ho : ON v q) (b : Packet) :
    Integrable (pair v (mix q b) (mix q b)) ∧
    (∫ x, pair v (mix q b) (mix q b) x) = mass b := by
  have he (j) : pair v (q j) (mix q b) = pair v (mix q b) (q j) := by
    ext x; unfold pair; rw [mul_comm ((q j).eval x)]
  obtain ⟨hi,h⟩ := integrate_mix b (mix q b) (v := v)
    (fun j _ => by rw [he]; exact (moment ho b j).1)
  refine ⟨hi, ?_⟩
  rw [h]
  exact Finset.sum_congr rfl fun j hj => by rw [he, (moment ho b j).2, if_pos hj, sq]

def aligned (n : ℕ) (up : Bool) (b : Packet) :=
  n ∈ b.indices ∧ b.amp n = 1 ∧
    ∀ j ∈ b.indices, if up then n ≤ j else j ≤ n

theorem below {n : ℕ} {q : Family} {b : Packet} (hq : graded q) (ha : aligned n false b) :
    (mix q b).natDegree ≤ n ∧ (mix q b).coeff n = (q n).leadingCoeff := by
  have hle : ∀ j ∈ b.indices, j ≤ n := ha.2.2
  constructor
  · exact natDegree_sum_le_of_forall_le _ _ fun j hj =>
      (natDegree_smul_le _ _).trans ((hq j).1.le.trans (hle j hj))
  · unfold mix
    rw [finsetSum_coeff, Finset.sum_eq_single_of_mem n ha.1, coeff_smul, ha.2.1,
      one_smul, top_coeff hq]
    intro j hj hne
    rw [coeff_smul, coeff_eq_zero_of_natDegree_lt (show (q j).natDegree < n by
      rw [(hq j).1]; exact lt_of_le_of_ne (hle j hj) hne), smul_zero]

theorem above {v : ℝ → ℝ} {q : Family} {n : ℕ} {b : Packet}
    (ho : ON v q) (ha : aligned n true b) :
    ∀ j ≤ n, Integrable (pair v (mix q b) (q j)) ∧
      (∫ x, pair v (mix q b) (q j) x) = if n = j then 1 else 0 := by
  intro j hj
  refine ⟨(moment ho b j).1, ?_⟩
  rw [(moment ho b j).2]
  by_cases hm : j ∈ b.indices
  · have he : n = j := le_antisymm (ha.2.2 j hm) hj
    subst j
    simp [ha.1, ha.2.1]
  · have hn : n ≠ j := by intro he; subst j; exact hm ha.1
    simp [hn, hm]

/-- Removing the reference density makes the remaining integral localizable. -/
def cost (ρ : ℝ) (v : ℝ → ℝ) (up : Bool) (u : Poly) :=
  if up then dualCost ρ v u else pair (weight ρ) u u

def changeDensity (ρ : ℝ) (v : ℝ → ℝ) (up : Bool) (u : Poly) (x : ℝ) :=
  cost ρ v up u x - pair v u u x

/-- Analytic tests independent of the sought family. E comes from a Riemann
sum over degrees. V comes from the oscillatory integral against the change
of density. No joint limit in the degree and the tolerance is required. -/
def Packets (ρ : ℝ) (v : ℝ → ℝ) (q : Family) (up : Bool) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (b : ℕ → Packet) (E V : ℝ),
    E + V < c + ε ∧
    (∀ᶠ n in atTop, aligned n up (b n) ∧
      Integrable (changeDensity ρ v up (mix q (b n)))) ∧
    Tendsto (fun n : ℕ => (n : ℝ) * (mass (b n) - 1)) atTop (𝓝 E) ∧
    Tendsto (fun n : ℕ => (n : ℝ) * ∫ x, changeDensity ρ v up (mix q (b n)) x)
      atTop (𝓝 V)

theorem recover {ρ : ℝ} {v : ℝ → ℝ} {q : Family} (ho : ON v q)
    (up : Bool) (b : Packet) (hi : Integrable (changeDensity ρ v up (mix q b))) :
    Integrable (cost ρ v up (mix q b)) ∧
      (∫ x, cost ρ v up (mix q b) x) =
        mass b + ∫ x, changeDensity ρ v up (mix q b) x := by
  have he : cost ρ v up (mix q b) = fun x =>
      pair v (mix q b) (mix q b) x + changeDensity ρ v up (mix q b) x := by
    ext x; unfold changeDensity; ring
  rw [he]
  exact ⟨(parseval ho b).1.add hi, by rw [integral_add (parseval ho b).1 hi, (parseval ho b).2]⟩

theorem packet_cost {ρ c : ℝ} {v : ℝ → ℝ} {q : Family} {up : Bool}
    (ho : ON v q) (ht : Packets ρ v q up c) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ b : Packet, aligned n up b ∧ Integrable (cost ρ v up (mix q b)) ∧
      (n : ℝ) * ((∫ x, cost ρ v up (mix q b) x) - 1) ≤ c + ε := by
  obtain ⟨b,E,V,hlt,ha,hE,hV⟩ := ht ε hε
  filter_upwards [ha, (hE.add hV).eventually_lt_const hlt] with n hn hc
  obtain ⟨hi,he⟩ := recover ho up (b n) hn.2
  refine ⟨b n, hn.1, hi, ?_⟩
  rw [he]
  linarith

theorem packet_trials {ρ c : ℝ} {v : ℝ → ℝ} {q : Family}
    (hq : graded q) (ho : ON v q)
    (hl : Packets ρ v q false c) (hr : Packets ρ v q true (-c)) : Trials ρ v q c := by
  intro ε hε
  filter_upwards [packet_cost ho hl ε hε, packet_cost ho hr ε hε] with n hu hd
  obtain ⟨u,hu,hu',hu''⟩ := hu
  obtain ⟨d,hd,hd',hd''⟩ := hd
  exact ⟨mix q u, mix q d, ⟨(below hq hu).1, (below hq hu).2, hu'⟩,
    ⟨above ho hd, hd'⟩, hu'', hd''⟩

def PacketInput : Prop :=
  ∀ ρ : ℝ, -1 < ρ → ∃ (v : ℝ → ℝ) (q : Family) (c : ℝ), graded q ∧ ON v q ∧
    (∀ n : ℕ, 0 < n → recurrenceCoefficient q n = model ρ n) ∧
    Packets ρ v q false c ∧ Packets ρ v q true (-c)

theorem packet_reduction (h : PacketInput) : ∀ (ρ : ℝ), -1 < ρ → ∀ (p : ℕ → Polynomial ℝ),
    IsNormalizedFamily ρ p →
    Tendsto (correction p) atTop (nhds (Real.pi * ρ / 8)) := by
  apply reduction
  intro ρ hρ
  obtain ⟨v,q,c,hq,ho,hm,hl,hr⟩ := h ρ hρ
  exact ⟨v,q,c,hq,hm,packet_trials hq ho hl hr⟩

end Comparison

end
end

/-! ## Jacobi -/
section

noncomputable section
open Filter Topology MeasureTheory Polynomial
open OMA.S_mo_423365_c2
namespace Comparison

def scale : ℝ := 4 / Real.pi
def zed (x : ℝ) := scale * x
def step (q : Family) (n : ℕ) :=
  if n = 0 then (0 : ℝ) else scale * recurrenceCoefficient q n

theorem step_pos {q : Family} (hq : graded q) (n : ℕ) : 0 < step q (n+1) := by
  simp only [step, Nat.succ_ne_zero, if_false, scale, recurrenceCoefficient, Nat.add_sub_cancel]
  exact mul_pos (by positivity) (div_pos (hq n).2 (hq _).2)

theorem step_square {ρ : ℝ} {q : Family} (hρ : -1 < ρ)
    (hm : ∀ n : ℕ, 0 < n → recurrenceCoefficient q n = model ρ n) (n : ℕ) :
    (step q (n+1))^2 = ((n:ℝ)+1)*((n:ℝ)+(1+ρ)) := by
  have hpos : 0 ≤ 1 + ρ / ((n:ℝ)+1) := by
    have hs : -1 ≤ ρ / ((n:ℝ)+1) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    linarith
  simp only [step, Nat.succ_ne_zero, if_false, hm (n+1) (by omega), model, scale,
    Nat.cast_succ, mul_pow, Real.sq_sqrt hpos]
  field_simp
  ring

def three (q : Family) (n : ℕ) := ∀ x : ℝ,
  zed x * (q n).eval x =
    step q (n+1) * (q (n+1)).eval x + step q n * (q (n-1)).eval x

theorem three_one {v : ℝ → ℝ} {q : Family}
    (hq : graded q) (ho : ON v q) (he : ∀ x, v (-x) = v x) (n : ℕ)
    (hpar : ∀ x, (q n).eval (-x) = (-1:ℝ)^n * (q n).eval x) :
    three q n := by
  let r := scale • (X * q n) - step q (n+1) • q (n+1) - step q n • q (n-1)
  have hx (i : ℕ) : (X * q i).natDegree = i+1 :=
    (natDegree_X_mul (show q i ≠ 0 from fun h => by
      have := (hq i).2; simp [h] at this)).trans (congrArg (· + 1) (hq i).1)
  have hr : r.natDegree ≤ n := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    simp only [r, coeff_sub, coeff_smul, smul_eq_mul]
    rw [coeff_eq_zero_of_natDegree_lt (show (q (n-1)).natDegree < j by rw [(hq _).1]; omega)]
    by_cases heq : j = n+1
    · subst j
      rw [coeff_X_mul, top_coeff hq, top_coeff hq]
      simp only [step, Nat.succ_ne_zero, if_false, recurrenceCoefficient, Nat.add_sub_cancel,
        mul_zero, sub_zero]
      field_simp [(hq (n+1)).2.ne']
      ring
    · rw [coeff_eq_zero_of_natDegree_lt (show (X*q n).natDegree < j by rw [hx]; omega),
        coeff_eq_zero_of_natDegree_lt (show (q (n+1)).natDegree < j by rw [(hq _).1]; omega)]
      ring
  have hzero : r = 0 := by
    by_contra hn
    let j := r.natDegree
    have hj : j ≤ n := hr
    obtain ⟨hi,ha⟩ := represent hq (q j) j (fun i _ => ho j i) r le_rfl
    let F := fun x => zed x * (q n).eval x * (q j).eval x * v x
    have hf : F = fun x => pair v (q j) r x +
        step q (n+1) * pair v (q j) (q (n+1)) x +
        step q n * pair v (q j) (q (n-1)) x := by
      ext x
      simp only [F, zed, r, pair, eval_sub, eval_smul, smul_eq_mul, eval_mul, eval_X]
      ring
    have hfint : (∫ x, F x) = step q n * (if j = n-1 then 1 else 0) := by
      by_cases h : j = n
      · have hodd : (fun x => F (-x)) = fun x => -F x := by
          ext x
          simp only [F, h, zed, hpar, he]
          have hsq : ((-1:ℝ)^n)^2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; simp
          linear_combination -scale*x*(q n).eval x^2*v x * hsq
        have hh := integral_neg_eq_self F volume
        rw [hodd, integral_neg] at hh
        by_cases hz : n = 0
        · rw [show step q n = 0 by simp [step,hz], zero_mul]; linarith
        · rw [if_neg (by omega : ¬j = n-1), mul_zero]; linarith
      · have hlt : j < n := lt_of_le_of_ne hj h
        have hp := (represent hq (q n) n (fun i _ => ho n i) (X*q j)
          (by rw [hx]; omega)).2
        have hfe : F = fun x => scale * pair v (q n) (X*q j) x := by
          ext x; simp only [F, pair, zed, eval_mul, eval_X]; ring
        rw [hfe, integral_const_mul, hp]
        by_cases hs : j = n-1
        · rw [if_pos hs, show n = j+1 by omega, coeff_X_mul, top_coeff hq]
          simp [step, recurrenceCoefficient]
        · rw [if_neg hs, coeff_eq_zero_of_natDegree_lt
            (show (X * q j).natDegree < n by rw [hx]; omega)]
          ring
    have hu := (ho j (n+1)).1.const_mul (step q (n+1))
    have hl := (ho j (n-1)).1.const_mul (step q n)
    have hiu : Integrable (fun x => pair v (q j) r x +
        step q (n+1) * pair v (q j) (q (n+1)) x) := hi.add hu
    rw [hf, integral_add hiu hl, integral_add hi hu, integral_const_mul, integral_const_mul,
      (ho j (n+1)).2, (ho j (n-1)).2, if_neg (show ¬j = n+1 by omega), mul_zero, add_zero,
      ha] at hfint
    have hc : r.coeff j / (q j).leadingCoeff = 0 := by linarith
    have hne := (hq j).2.ne'
    apply hn
    exact leadingCoeff_eq_zero.mp (by rw [← coeff_natDegree]; exact (div_eq_zero_iff.mp hc).resolve_right hne)
  intro x
  have h := congrArg (fun s : Poly => s.eval x) hzero
  simp only [r, eval_sub, eval_smul, smul_eq_mul, eval_mul, eval_X, eval_zero] at h
  unfold zed
  linarith


/-- Symmetry gives the zero-diagonal recurrence from the normalization data alone. -/
theorem three_of_even {v : ℝ → ℝ} {q : Family}
    (hq : graded q) (ho : ON v q) (he : ∀ x, v (-x) = v x) (n : ℕ) :
    three q n := by
  apply three_one hq ho he n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x
    cases n with
    | zero => rw [eq_C_of_natDegree_eq_zero (hq 0).1]; simp
    | succ n =>
      have hp := ih n (by omega)
      have hh := three_one hq ho he n hp
      have h1 := hh (-x)
      have h2 := hh x
      rw [show zed (-x) = -zed x by simp [zed], hp] at h1
      have h3 : step q n * (q (n-1)).eval (-x) =
          -((-1:ℝ)^n) * (step q n * (q (n-1)).eval x) := by
        cases n with
        | zero => simp [step]
        | succ n =>
          rw [Nat.add_sub_cancel, ih n (by omega), pow_succ]
          ring
      rw [h3] at h1
      apply mul_left_cancel₀ (step_pos hq n).ne'
      rw [pow_succ]
      linear_combination -h1 - (-1:ℝ)^n * h2

end Comparison

end
end

/-! ## Shift -/
section



noncomputable section
open MeasureTheory Polynomial
open scoped Real ComplexConjugate
namespace Comparison

def pollDensity (a C x : ℝ) := C * ‖Complex.Gamma (lineArg a (zed x / 2))‖^2

def shifted (a C : ℝ) (j : ℕ) (x : ℝ) : ℂ :=
  (C:ℂ) * (Complex.Gamma (lineArg (a+j) (zed x / 2)) *
    Complex.Gamma (lineArg a (-(zed x / 2))))

def shiftMass (a C : ℝ) (j : ℕ) :=
  C * π^2 * (Real.Gamma (a+j+a) / (2:ℝ)^(a+j+a))

theorem shift_pos {a C : ℝ} (ha : 0 < a) (hC : 0 < C) (j : ℕ) :
    0 < shiftMass a C j := by
  unfold shiftMass
  have hg := Real.Gamma_pos_of_pos (show 0 < a+j+a by positivity)
  positivity

theorem conjugate_gamma (a y : ℝ) :
    Complex.Gamma (lineArg a (-y)) = conj (Complex.Gamma (lineArg a y)) := by
  rw [← Complex.Gamma_conj,show lineArg a (-y) = conj (lineArg a y) by simp [lineArg]]

theorem density_even (a C x : ℝ) : pollDensity a C (-x) = pollDensity a C x := by
  rw [pollDensity,pollDensity, show zed (-x)/2 = -(zed x / 2) by simp [zed,neg_div],
    conjugate_gamma, Complex.norm_conj]

theorem zero_shift (a C x : ℝ) : shifted a C 0 x = ↑(pollDensity a C x) := by
  simp only [shifted,Nat.cast_zero, add_zero,conjugate_gamma,Complex.mul_conj,pollDensity,
    Complex.ofReal_mul,Complex.sq_norm]

theorem shift_value {a C : ℝ} (ha : 0 < a) (hC : 0 < C) (j : ℕ) :
    Integrable (shifted a C j) ∧ (∫ x, shifted a C j x) = (↑(shiftMass a C j) : ℂ) := by
  suffices h : (∫ x, shifted a C j x) = (↑(shiftMass a C j) : ℂ) by
    refine ⟨?_, h⟩
    by_contra hn
    rw [integral_undef hn] at h
    exact (Complex.ofReal_ne_zero.mpr (shift_pos ha hC j).ne') h.symm
  let F := fun u => Complex.Gamma (lineArg (a+j) (2*π*u)) *
    Complex.Gamma (lineArg a (-2*π*u))
  have he : shifted a C j = fun x => (C:ℂ) * F ((π^2)⁻¹ * x) := by
    ext x
    unfold shifted F
    have hz : zed x/2 = 2*π*((π^2)⁻¹*x) := by unfold zed scale; field_simp; ring
    rw [hz,neg_mul,neg_mul]
  have hi : (∫ x, F x) = (↑(Real.Gamma (a+j+a)/(2:ℝ)^(a+j+a)) : ℂ) :=
    gamma_flip (by positivity) ha
  rw [he,integral_const_mul,Measure.integral_comp_mul_left,inv_inv,
    abs_of_pos (by positivity : 0 < π^2),hi,Complex.real_smul,shiftMass,
    Complex.ofReal_mul,Complex.ofReal_mul, mul_assoc]

theorem shift_next {a : ℝ} (ha : 0 < a) (C : ℝ) (j : ℕ) :
    shiftMass a C (j+1) = ((2*a+j)/2)*shiftMass a C j := by
  unfold shiftMass
  rw [Nat.cast_succ, show a+((j:ℝ)+1)+a=a+j+a+1 by ring,
    Real.Gamma_add_one (by positivity), Real.rpow_add_one (by norm_num : (2:ℝ)≠0)]
  ring

theorem shift_linear {a : ℝ} (ha : 0 < a) (C : ℝ) (j : ℕ) (x : ℝ) :
    (↑(zed x) : ℂ)*shifted a C j x = 2*Complex.I *
      (((a:ℂ)+j)*shifted a C j x - shifted a C (j+1) x) := by
  unfold shifted
  rw [Nat.cast_succ, ← add_assoc, gamma_step (by positivity)]
  unfold lineArg
  push_cast
  linear_combination (↑(zed x):ℂ) * (C:ℂ) *
    Complex.Gamma ((a:ℂ)+j+↑(zed x)/2*Complex.I) *
    Complex.Gamma ((a:ℂ)+-(↑(zed x)/2)*Complex.I) * Complex.I_sq

end Comparison

end
end

/-! ## MP -/
section


noncomputable section
open MeasureTheory Polynomial Complex
namespace Comparison

def coeffD (a : ℝ) (n : ℕ) := (n:ℝ) * ((n:ℝ)-1+2*a)

/-- Monic in z = 4x/π. This is n! times the standard family. -/
def mp (a : ℝ) : Family
  | 0 => 1
  | n+1 => scale • (X * mp a n) - coeffD a n • mp a (n-1)

theorem mp_succ (a : ℝ) (n : ℕ) (x : ℝ) :
    (mp a (n+1)).eval x = zed x * (mp a n).eval x -
      coeffD a n * (mp a (n-1)).eval x := by
  rw [mp]
  simp only [eval_sub, eval_smul, smul_eq_mul, eval_mul, eval_X, zed, mul_assoc]

def mIntegrand (a C : ℝ) (n j : ℕ) (x : ℝ) : ℂ := ↑((mp a n).eval x) * shifted a C j x

def mValue (a C : ℝ) (n j : ℕ) : ℂ := I^n * (j.descFactorial n : ℂ) * (shiftMass a C j : ℂ)

theorem fall (j n : ℕ) :
    (j.descFactorial (n+1) : ℂ) = ((j:ℂ)-n) * (j.descFactorial n : ℂ) := by
  rw [Nat.descFactorial_succ,Nat.cast_mul]
  by_cases h : n ≤ j
  · rw [Nat.cast_sub h]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : j < n)]
    simp

theorem mValue_step {a : ℝ} (ha : 0 < a) (C : ℝ) (n j : ℕ) :
    mValue a C (n+1) j =
      2*I * (((a:ℂ)+j)*mValue a C n j - mValue a C n (j+1)) -
      (coeffD a n : ℂ)*mValue a C (n-1) j := by
  cases n with
  | zero =>
    simp only [mValue,coeffD,Nat.zero_add, Nat.zero_sub, Nat.descFactorial_zero,
      Nat.descFactorial_one,shift_next ha, pow_zero,pow_one]
    push_cast
    ring
  | succ n =>
    rw [Nat.add_sub_cancel]
    unfold mValue coeffD
    rw [fall j (n+1), fall j n, Nat.succ_descFactorial_succ, shift_next ha,
      pow_succ I (n+1),pow_succ I n]
    push_cast
    linear_combination I^n * (j.descFactorial n:ℂ) * (shiftMass a C j:ℂ) *
      (((n:ℂ)+1)*(n+2*(a:ℂ))) * Complex.I_sq

theorem mIntegrand_step {a : ℝ} (ha : 0 < a) (C : ℝ) (n j : ℕ) :
    mIntegrand a C (n+1) j = fun x =>
      2*I * (((a:ℂ)+j)*mIntegrand a C n j x - mIntegrand a C n (j+1) x) -
      (coeffD a n : ℂ)*mIntegrand a C (n-1) j x := by
  ext x
  unfold mIntegrand
  rw [mp_succ]
  push_cast
  linear_combination Complex.ofReal ((mp a n).eval x) * shift_linear ha C j x

/-- A closed mixed moment on all shifted Gamma lines. -/
theorem mp_moment {a C : ℝ} (ha : 0 < a) (hC : 0 < C) (n j : ℕ) :
    Integrable (mIntegrand a C n j) ∧
      (∫ x, mIntegrand a C n j x) = mValue a C n j := by
  induction n using Nat.strong_induction_on generalizing j with
  | h n ih =>
    cases n with
    | zero =>
      rw [show mIntegrand a C 0 j = shifted a C j by ext x; simp [mIntegrand,mp]]
      simpa [mValue] using shift_value ha hC j
    | succ n =>
      obtain ⟨hi,he⟩ := ih n (by omega) j
      obtain ⟨hj,hf⟩ := ih n (by omega) (j+1)
      obtain ⟨hk,hg⟩ := ih (n-1) (by omega) j
      have h1 := hi.const_mul ((a:ℂ)+j)
      have h2 : Integrable (fun x => ((a:ℂ)+j)*mIntegrand a C n j x -
          mIntegrand a C n (j+1) x) := h1.sub hj
      have h3 := h2.const_mul (2*I)
      have h4 := hk.const_mul (coeffD a n:ℂ)
      rw [mIntegrand_step ha, mValue_step ha]
      exact ⟨h3.sub h4, by rw [integral_sub h3 h4, integral_const_mul,integral_sub h1 hj,
        integral_const_mul, integral_const_mul, he,hf,hg]⟩

theorem mp_mean {a C : ℝ} (ha : 0 < a) (hC : 0 < C) (n : ℕ) :
    Integrable (pair (pollDensity a C) (mp a n) (mp a 0)) ∧
    (∫ x, pair (pollDensity a C) (mp a n) (mp a 0) x) =
      if n = 0 then shiftMass a C 0 else 0 := by
  obtain ⟨hi,he⟩ := mp_moment ha hC n 0
  have h : mIntegrand a C n 0 =
      fun x => (↑(pair (pollDensity a C) (mp a n) (mp a 0) x):ℂ) := by
    ext x
    simp only [mIntegrand,zero_shift,pair,show mp a 0 = 1 by rw [mp],eval_one,mul_one,ofReal_mul]
  rw [h] at hi he
  refine ⟨?_, ?_⟩
  · exact hi.re
  · apply Complex.ofReal_injective
    rw [← integral_complex_ofReal,he]
    cases n <;> simp [mValue]

end Comparison

end
end

/-! ## Localization -/
section


/- Control of the tails of an entire system of perturbed trials by one
decaying test on the unperturbed reference polynomials. -/
noncomputable section
open Filter Topology MeasureTheory Polynomial Set
open OMA.S_mo_423365_c2
namespace Comparison

theorem deviation {v : ℝ → ℝ} {q : Family} {n : ℕ} {up : Bool} {b : Packet}
    (ho : ON v q) (ha : aligned n up b) :
    let z := mix q b - q n
    Integrable (pair v z z) ∧ (∫ x, pair v z z x) = mass b - 1 := by
  have ht := parseval ho b
  have hm := moment ho b n
  have hd := ho n n
  have he : pair v (mix q b - q n) (mix q b - q n) = fun x =>
      pair v (mix q b) (mix q b) x + pair v (q n) (q n) x -
        2 * pair v (mix q b) (q n) x := by
    ext x; simp only [pair, eval_sub]; ring
  dsimp only
  rw [he]
  refine ⟨(ht.1.add hd.1).sub (hm.1.const_mul 2), ?_⟩
  have hi : Integrable (fun x => pair v (mix q b) (mix q b) x + pair v (q n) (q n) x) := ht.1.add hd.1
  rw [integral_sub hi (hm.1.const_mul 2), integral_const_mul,
      integral_add ht.1 hd.1, ht.2, hd.2, hm.2, if_pos ha.1, ha.2.1, if_pos rfl]
  ring

def box (R : ℕ) := Icc (-(R : ℝ)) (R : ℝ)

def probe (v k : ℝ → ℝ) (q : Family) (n : ℕ) (x : ℝ) :=
  k x * pair v (q n) (q n) x

def localMass (F : ℕ → ℝ → ℝ) (R n : ℕ) :=
  (n : ℝ) * ∫ x in box R, F n x

def fullMass (F : ℕ → ℝ → ℝ) (n : ℕ) :=
  (n : ℝ) * ∫ x, F n x

def localLimit (F : ℕ → ℝ → ℝ) (L : ℝ) :=
  ∃ J : ℕ → ℝ, (∀ R, Tendsto (localMass F R) atTop (𝓝 (J R))) ∧
    Tendsto J atTop (𝓝 L)

def majorant (ρ : ℝ) (v k : ℝ → ℝ) (up : Bool) (R : ℕ) (δ : ℝ) :=
  0 ≤ δ ∧ ∀ x ∈ (box R)ᶜ, 0 ≤ k x ∧ k x ≤ δ ∧
    ∀ u : Poly, |changeDensity ρ v up u x| ≤ k x * pair v u u x

theorem tail_bound {v k : ℝ → ℝ} {ρ δ : ℝ} {up : Bool} {q : Family}
    {b : Packet} {R n : ℕ}
    (hv : ∀ x, 0 ≤ v x) (ho : ON v q)
    (ha : aligned n up b) (hd : majorant ρ v k up R δ)
    (hi : Integrable (changeDensity ρ v up (mix q b)))
    (hk : Integrable (probe v k q n)) :
    |(∫ x, changeDensity ρ v up (mix q b) x) -
      (∫ x in box R, changeDensity ρ v up (mix q b) x)| ≤
    2 * ((∫ x, probe v k q n x) - (∫ x in box R, probe v k q n x)) +
      2 * δ * (mass b - 1) := by
  let z := mix q b - q n
  have hz : Integrable (pair v z z) := (deviation ho ha).1
  have hmeas : MeasurableSet (box R) := measurableSet_Icc
  have hzn (x : ℝ) : 0 ≤ pair v z z x :=
    mul_nonneg (mul_self_nonneg _) (hv x)
  have bound : (∫ x in (box R)ᶜ, |changeDensity ρ v up (mix q b) x|) ≤
      ∫ x in (box R)ᶜ, (2 * probe v k q n x + 2 * δ * pair v z z x) := by
    refine setIntegral_mono_on hi.abs.integrableOn
      ((hk.const_mul 2).add (hz.const_mul (2*δ))).integrableOn hmeas.compl ?_
    intro x hx
    obtain ⟨hx0,hxδ,hxu⟩ := hd.2 x hx
    have hsq : pair v (mix q b) (mix q b) x ≤
        2 * pair v (q n) (q n) x + 2 * pair v z z x := by
      simp only [pair, z, eval_sub]
      nlinarith [mul_nonneg (sq_nonneg ((mix q b).eval x - 2 * (q n).eval x)) (hv x)]
    refine (hxu _).trans ?_
    unfold probe
    linarith [mul_le_mul_of_nonneg_left hsq hx0,
      mul_le_mul_of_nonneg_right hxδ (hzn x)]
  rw [integral_add (hk.integrableOn.const_mul 2) (hz.integrableOn.const_mul (2*δ)),
    integral_const_mul, integral_const_mul] at bound
  rw [← integral_add_compl hmeas hi, ← integral_add_compl hmeas hk,
    add_sub_cancel_left, add_sub_cancel_left]
  refine abs_integral_le_integral_abs.trans (bound.trans (add_le_add le_rfl ?_))
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hd.1)
  rw [← (deviation ho ha).2]
  exact setIntegral_le_integral hz (Eventually.of_forall hzn)

/-- Compact limits and matching total mass of a positive reference test
suffice. The error bound may be eventual in R, then eventual in n. -/
theorem pass_to_limit {F G : ℕ → ℝ → ℝ} {e δ : ℕ → ℝ} {V L E : ℝ}
    (hF : localLimit F V) (hG : localLimit G L)
    (hg : Tendsto (fullMass G) atTop (𝓝 L))
    (he : Tendsto e atTop (𝓝 E)) (hd : Tendsto δ atTop (𝓝 0))
    (hb : ∀ᶠ R in atTop, ∀ᶠ n in atTop,
      |fullMass F n - localMass F R n| ≤
      2 * (fullMass G n - localMass G R n) + 2 * δ R * e n) :
    Tendsto (fullMass F) atTop (𝓝 V) := by
  obtain ⟨A,hA,hAV⟩ := hF
  obtain ⟨B,hB,hBL⟩ := hG
  let t := fun R : ℕ => 2 * (L - B R) + 2 * δ R * E
  let s := fun R n : ℕ => 2 * (fullMass G n - localMass G R n) + 2 * δ R * e n
  have ht : Tendsto t atTop (𝓝 0) := by
    simpa only [sub_self, mul_zero, zero_mul, add_zero] using
      ((((tendsto_const_nhds (x := L)).sub hBL).const_mul 2).add
      ((hd.const_mul 2).mul_const E))
  have hs (R) : Tendsto (s R) atTop (𝓝 (t R)) :=
    ((hg.sub (hB R)).const_mul 2).add (he.const_mul (2 * δ R))
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨R,hR,hb'⟩ := (((hAV.sub ht).eventually_const_lt
      (show a < V - 0 by simpa using ha)).and hb).exists
    filter_upwards [((hA R).sub (hs R)).eventually_const_lt hR, hb'] with n hn hn'
    change a < localMass F R n - s R n at hn
    have hl : -(s R n) ≤ fullMass F n - localMass F R n := (abs_le.mp hn').1
    linarith
  · intro a ha
    obtain ⟨R,hR,hb'⟩ := (((hAV.add ht).eventually_lt_const
      (show V + 0 < a by simpa using ha)).and hb).exists
    filter_upwards [((hA R).add (hs R)).eventually_lt_const hR, hb'] with n hn hn'
    change localMass F R n + s R n < a at hn
    have hu : fullMass F n - localMass F R n ≤ s R n := (abs_le.mp hn').2
    linarith

def LocalPackets (ρ : ℝ) (v : ℝ → ℝ) (q : Family) (up : Bool) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (b : ℕ → Packet) (E V : ℝ),
    E + V < c + ε ∧
    (∀ᶠ n in atTop, aligned n up (b n) ∧
      Integrable (changeDensity ρ v up (mix q (b n)))) ∧
    Tendsto (fun n : ℕ => (n : ℝ) * (mass (b n) - 1)) atTop (𝓝 E) ∧
    localLimit (fun n => changeDensity ρ v up (mix q (b n))) V

def TailTest (ρ : ℝ) (v : ℝ → ℝ) (q : Family) (up : Bool) :=
  ∃ (k : ℝ → ℝ) (δ : ℕ → ℝ) (L : ℝ),
    (∀ n, Integrable (probe v k q n)) ∧
    localLimit (probe v k q) L ∧ Tendsto (fullMass (probe v k q)) atTop (𝓝 L) ∧
    Tendsto δ atTop (𝓝 0) ∧ (∀ᶠ R in atTop, majorant ρ v k up R (δ R))

theorem localize {ρ c : ℝ} {v : ℝ → ℝ} {q : Family} {up : Bool}
    (hv : ∀ x, 0 ≤ v x) (ho : ON v q)
    (ht : TailTest ρ v q up) (h : LocalPackets ρ v q up c) : Packets ρ v q up c := by
  intro ε hε
  obtain ⟨b,E,V,hEV,ha,he,hf⟩ := h ε hε
  obtain ⟨k,δ,L,hi,hg,htot,hd,hm⟩ := ht
  refine ⟨b,E,V,hEV,ha,he,pass_to_limit hf hg htot he hd ?_⟩
  filter_upwards [hm] with R hR
  filter_upwards [ha] with n hn
  have ht' := tail_bound hv ho hn.1 hR hn.2 (hi n)
  have hn' : 0 ≤ (n : ℝ) := by positivity
  unfold fullMass localMass
  rw [← mul_sub, abs_mul, abs_of_nonneg hn']
  exact (mul_le_mul_of_nonneg_left ht' hn').trans (le_of_eq (by ring))

def LocalInput : Prop :=
  ∀ ρ : ℝ, -1 < ρ → ∃ (v : ℝ → ℝ) (q : Family) (c : ℝ), graded q ∧ ON v q ∧
    (∀ x, 0 ≤ v x) ∧ (∀ n : ℕ, 0 < n → recurrenceCoefficient q n = model ρ n) ∧
    TailTest ρ v q false ∧ TailTest ρ v q true ∧
    LocalPackets ρ v q false c ∧ LocalPackets ρ v q true (-c)

theorem localized_reduction (h : LocalInput) : ∀ (ρ : ℝ), -1 < ρ → ∀ (p : ℕ → Polynomial ℝ),
    IsNormalizedFamily ρ p →
    Tendsto (correction p) atTop (nhds (Real.pi * ρ / 8)) := by
  apply packet_reduction
  intro ρ hρ
  obtain ⟨v,q,c,hq,ho,hv,hm,tl,tr,hl,hr⟩ := h ρ hρ
  exact ⟨v,q,c,hq,ho,hm,localize hv ho tl hl, localize hv ho tr hr⟩

end Comparison

end
end

/-! ## BetaTest -/
section

noncomputable section
open Filter Topology MeasureTheory Set
namespace Comparison

/-- t is 2a in the paper. -/
def betaDensity (t : ℝ) (n : ℕ) (x : ℝ) := x ^ n * (1-x) ^ (t-1)

def normFactor (t : ℝ) (n : ℕ) :=
  Real.Gamma (n+t) / (Real.Gamma (n+1) * Real.Gamma t)

theorem beta_value {t : ℝ} (ht : 0 < t) (n : ℕ) :
    (∫ x in (0:ℝ)..1, betaDensity t n x) =
      Real.Gamma (n+1) * Real.Gamma t / Real.Gamma ((n:ℝ)+1+t) := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal, Complex.ofReal_div, Complex.ofReal_mul,
    ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal,
    Complex.ofReal_add ((n:ℝ)+1) t, ← Complex.betaIntegral_eq_Gamma_mul_div _ _
      (by rw [Complex.ofReal_re]; positivity) (by simpa using ht)]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
  simp only [betaDensity, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_add,
    Complex.ofReal_natCast, Complex.ofReal_one, add_sub_cancel_right, Complex.cpow_natCast,
    Complex.ofReal_cpow (sub_nonneg.mpr hx.2), Complex.ofReal_sub]

theorem beta_int {t : ℝ} (ht : 0 < t) (n : ℕ) :
    IntervalIntegrable (betaDensity t n) volume 0 1 := by
  apply intervalIntegral.intervalIntegrable_of_integral_ne_zero
  rw [beta_value ht]
  exact (div_pos (mul_pos (Real.Gamma_pos_of_pos (by positivity))
    (Real.Gamma_pos_of_pos ht)) (Real.Gamma_pos_of_pos (by positivity))).ne'

theorem beta_norm {t : ℝ} (ht : 0 < t) (n : ℕ) :
    normFactor t n * (∫ x in (0:ℝ)..1, betaDensity t n x) = 1 / (n+t) := by
  have ha := Real.Gamma_pos_of_pos ht
  have hb := Real.Gamma_pos_of_pos (show 0 < (n:ℝ) + 1 by positivity)
  have hd := Real.Gamma_pos_of_pos (show 0 < (n:ℝ) + t by positivity)
  rw [beta_value ht, show (n:ℝ)+1+t = (n:ℝ)+t+1 by ring,
    Real.Gamma_add_one (s := (n:ℝ)+t) (by positivity)]
  unfold normFactor
  field_simp

theorem beta_extra {t : ℝ} (ht : 0 < t) (n : ℕ) :
    normFactor t n * (∫ x in (0:ℝ)..1, betaDensity (t+1) n x) =
      1 / (n+t) * (t / (n+t+1)) := by
  have ha := Real.Gamma_pos_of_pos ht
  have hb := Real.Gamma_pos_of_pos (show 0 < (n:ℝ) + 1 by positivity)
  have hd := Real.Gamma_pos_of_pos (show 0 < (n:ℝ) + t by positivity)
  rw [beta_value (by positivity), show (n:ℝ)+1+(t+1) = (n:ℝ)+t+1+1 by ring,
    Real.Gamma_add_one (s := (n:ℝ)+t+1) (by positivity),
    Real.Gamma_add_one (s := (n:ℝ)+t) (by positivity), Real.Gamma_add_one ht.ne']
  unfold normFactor
  field_simp

def betaProbe (t : ℝ) (n : ℕ) :=
  normFactor t n * ∫ x in (0:ℝ)..1, betaDensity t n x * (2 / (1+x))

theorem beta_squeeze {t : ℝ} (ht : 0 < t) (n : ℕ) :
    1 / ((n:ℝ)+t) ≤ betaProbe t n ∧
    betaProbe t n ≤ 1 / ((n:ℝ)+t) + 1 / ((n:ℝ)+t) * (t / ((n:ℝ)+t+1)) := by
  have hnf : 0 ≤ normFactor t n :=
    (div_pos (Real.Gamma_pos_of_pos (by positivity))
      (mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos ht))).le
  have hf := beta_int ht n
  have hg := beta_int (show 0 < t+1 by positivity) n
  have hcont : ContinuousOn (fun x : ℝ => 2 / (1+x)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.div (continuousOn_const.add continuousOn_id)
      (fun x hx => ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one hx.1))
  have hu := hf.mul_continuousOn hcont
  have hnn (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : 0 ≤ betaDensity t n x :=
    mul_nonneg (pow_nonneg hx.1.le n) (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)
  unfold betaProbe
  rw [← beta_extra ht, ← beta_norm ht, ← mul_add, ← intervalIntegral.integral_add hf hg]
  constructor
  · apply mul_le_mul_of_nonneg_left _ hnf
    apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hf hu
    intro x hx
    have : 1 ≤ 2 / (1+x) := (le_div_iff₀ (by linarith [hx.1])).2 (by linarith [hx.2])
    exact le_mul_of_one_le_right (hnn x hx) this
  · apply mul_le_mul_of_nonneg_left _ hnf
    apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hu (hf.add hg)
    intro x hx
    have he : betaDensity (t+1) n x = betaDensity t n x * (1-x) := by
      unfold betaDensity
      rw [show t+1-1=t-1+1 by ring, Real.rpow_add_one (by linarith [hx.2] : 1-x ≠ 0)]
      ring
    have hh : 2 / (1+x) ≤ 1 + (1-x) :=
      (div_le_iff₀ (by linarith [hx.1])).2 (by nlinarith [hx.1,hx.2])
    simpa only [mul_add, mul_one, he, Pi.add_apply] using
      mul_le_mul_of_nonneg_left hh (hnn x hx)

theorem beta_limit {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => (n:ℝ) * betaProbe t n) atTop (𝓝 1) := by
  have hx : Tendsto (fun n : ℕ => (n:ℝ)+t) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hy : Tendsto (fun n : ℕ => (n:ℝ)+t+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ hx
  have ha : Tendsto (fun n : ℕ => (n:ℝ) * (1 / ((n:ℝ)+t))) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_inv_atTop_zero.comp hx).const_mul t)
    rw [mul_zero, sub_zero] at h
    apply h.congr'
    filter_upwards with n
    simp only [Function.comp_apply]
    field_simp
    ring
  have hb : Tendsto (fun n : ℕ => t / ((n:ℝ)+t+1)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hy).const_mul t
  have hc := ha.add (ha.mul hb)
  rw [mul_zero, add_zero] at hc
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ha hc
  · filter_upwards with n
    exact mul_le_mul_of_nonneg_left (beta_squeeze ht n).1 (by positivity)
  · filter_upwards with n
    simpa only [mul_add (n:ℝ), ← mul_assoc] using
      mul_le_mul_of_nonneg_left (beta_squeeze ht n).2 (Nat.cast_nonneg (α := ℝ) n)

/-- Reference test after changing variables back to x. In the application
k x = C/(a²+(2x/π)²) and L = C/a. No estimate on trial tails is assumed. -/
def CauchyTest (ρ : ℝ) (v : ℝ → ℝ) (q : Family) (up : Bool) :=
  ∃ (k : ℝ → ℝ) (δ : ℕ → ℝ) (L : ℝ),
    (∀ n, Integrable (probe v k q n)) ∧ localLimit (probe v k q) L ∧
    (∀ n, (∫ x, probe v k q n x) = L * betaProbe (1+ρ) n) ∧
    Tendsto δ atTop (𝓝 0) ∧ (∀ᶠ R in atTop, majorant ρ v k up R (δ R))

theorem cauchy_test {ρ : ℝ} {v : ℝ → ℝ} {q : Family} {up : Bool}
    (hρ : -1 < ρ) (h : CauchyTest ρ v q up) : TailTest ρ v q up := by
  obtain ⟨k,δ,L,hi,hg,he,hd,hm⟩ := h
  refine ⟨k,δ,L,hi,hg,?_,hd,hm⟩
  have ht := (beta_limit (show 0 < 1+ρ by linarith)).const_mul L
  rw [mul_one] at ht
  apply ht.congr'
  filter_upwards with n
  unfold fullMass
  rw [he]
  ring

def ReferenceInput : Prop :=
  ∀ ρ : ℝ, -1 < ρ → ∃ (v : ℝ → ℝ) (q : Family) (c : ℝ), graded q ∧ ON v q ∧
    (∀ x, 0 ≤ v x) ∧ (∀ n : ℕ, 0 < n → OMA.S_mo_423365_c2.recurrenceCoefficient q n = model ρ n) ∧
    CauchyTest ρ v q false ∧ CauchyTest ρ v q true ∧
    LocalPackets ρ v q false c ∧ LocalPackets ρ v q true (-c)

open OMA.S_mo_423365_c2

theorem reference_reduction (h : ReferenceInput) : ∀ (ρ : ℝ), -1 < ρ → ∀ (p : ℕ → Polynomial ℝ),
    IsNormalizedFamily ρ p →
    Tendsto (correction p) atTop (nhds (Real.pi * ρ / 8)) := by
  apply localized_reduction
  intro ρ hρ
  obtain ⟨v,q,c,hq,ho,hv,hm,tl,tr,hl,hr⟩ := h ρ hρ
  exact ⟨v,q,c,hq,ho,hv,hm,cauchy_test hρ tl,cauchy_test hρ tr,hl,hr⟩

end Comparison

end
end

/-! ## ResolventBeta -/
section

noncomputable section
open Filter Topology MeasureTheory Set Finset
namespace Comparison

/-- The positive resolvent recurrence, including its n=0 equation. -/
def MassLaw (t : ℝ) (f : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ f n) ∧ ∀ n : ℕ, (n+1 : ℝ) * f (n+1) + (n+t) * f n = 2

theorem beta_law {t : ℝ} (ht : 0 < t) : MassLaw t (betaProbe t) := by
  refine ⟨fun n => le_trans (by positivity) (beta_squeeze ht n).1, ?_⟩
  intro n
  have hf : ((n:ℝ)+1)*normFactor t (n+1) = ((n:ℝ)+t)*normFactor t n := by
    unfold normFactor
    rw [Nat.cast_succ, show (n:ℝ)+1+t=(n:ℝ)+t+1 by ring,
      Real.Gamma_add_one (s := (n:ℝ)+t) (by positivity),
      Real.Gamma_add_one (s := (n:ℝ)+1) (by positivity)]
    have hn := Real.Gamma_pos_of_pos (show 0 < (n:ℝ)+1 by positivity)
    have ha := Real.Gamma_pos_of_pos ht
    field_simp
  have hc : ContinuousOn (fun x : ℝ => 2 / (1+x)) (uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_const.div (continuousOn_const.add continuousOn_id)
      (fun x hx => ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one hx.1))
  have he : (∫ x in (0:ℝ)..1, betaDensity t (n+1) x * (2 / (1+x))) +
      (∫ x in (0:ℝ)..1, betaDensity t n x * (2 / (1+x))) =
      2 * (∫ x in (0:ℝ)..1, betaDensity t n x) := by
    rw [← intervalIntegral.integral_add ((beta_int ht _).mul_continuousOn hc)
      ((beta_int ht _).mul_continuousOn hc), ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    have : 0 < 1+x := by linarith [hx.1]
    simp only [betaDensity, pow_succ]
    field_simp
    ring
  unfold betaProbe
  rw [← mul_assoc, hf, ← mul_assoc ((n:ℝ)+t) (normFactor t n), ← mul_add, he]
  have h := beta_norm ht n
  calc
    _ = 2 * (((n:ℝ)+t)*(normFactor t n * (∫ x in (0:ℝ)..1, betaDensity t n x))) := by ring
    _ = 2 := by rw [h, mul_one_div_cancel (by positivity), mul_one]

/-- Positivity selects the unique solution at every parameter t>0.
The rescaled absolute difference would otherwise grow at least harmonically. -/
theorem law_unique {t : ℝ} (ht : 0 < t) {f g : ℕ → ℝ}
    (hf : MassLaw t f) (hg : MassLaw t g) : f = g := by
  let d := fun n => |f n - g n|
  let u := fun n : ℕ => (n:ℝ) * d n
  have hd (n) : 0 ≤ d n := abs_nonneg _
  have hs (n) : u (n+1) = ((n:ℝ)+t) * d n := by
    dsimp only [u,d]
    rw [Nat.cast_succ, ← abs_of_pos (by positivity : 0 < (n:ℝ)+1),
      ← abs_mul, ← abs_of_pos (by positivity : 0 < (n:ℝ)+t), ← abs_mul]
    rw [show ((n:ℝ)+1)*(f (n+1) - g (n+1)) = -(((n:ℝ)+t)*(f n - g n)) by
      linarith [hf.2 n, hg.2 n], abs_neg]
  have hu (n) : u (n+1) = u n + t * d n := by rw [hs,add_mul]
  have hm : Monotone u := monotone_nat_of_le_succ fun n => by
    rw [hu]; exact le_add_of_nonneg_right (mul_nonneg ht.le (hd _))
  have hb (n : ℕ) : u (n+1) ≤ 2 := by
    dsimp only [u,d]
    rw [Nat.cast_succ, ← abs_of_pos (by positivity : 0 < (n:ℝ)+1), ← abs_mul,
      mul_sub, abs_le]
    constructor <;> linarith [hf.2 n, hg.2 n, mul_nonneg (by positivity : 0 ≤ (n:ℝ)+t)
      (hf.1 n), mul_nonneg (by positivity : 0 ≤ (n:ℝ)+t) (hg.1 n),
      mul_nonneg (by positivity : 0 ≤ (n:ℝ)+1) (hf.1 (n+1)),
      mul_nonneg (by positivity : 0 ≤ (n:ℝ)+1) (hg.1 (n+1))]
  have hz : u 1 ≤ 0 := by
    by_contra! h
    have hgrowth (n : ℕ) : (t*u 1) * (∑ i ∈ range n, 1 / ((i:ℝ)+1)) ≤ u (n+1) := by
      induction n with
      | zero => simpa using h.le
      | succ n ih =>
        rw [sum_range_succ, mul_add, hu (n+1)]
        apply add_le_add ih
        have hl := mul_le_mul_of_nonneg_left (hm (show 1 ≤ n+1 by omega)) ht.le
        rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
        simpa only [u, Nat.cast_succ, mul_assoc, mul_comm, mul_left_comm] using hl
    obtain ⟨n,hn⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
      (eventually_gt_atTop (2 / (t*u 1)))).exists
    exact (not_lt_of_ge ((hgrowth n).trans (hb n))) (by
      rw [mul_comm]; exact (div_lt_iff₀ (by positivity)).mp hn)
  have he (n : ℕ) : d n = 0 := by
    induction n with
    | zero =>
      rw [show 1 = 0 + 1 by rfl, hs, Nat.cast_zero, zero_add] at hz
      exact le_antisymm (nonpos_of_mul_nonpos_right hz ht) (hd 0)
    | succ n ih =>
      have hl := hs n
      simp only [u, ih, mul_zero, Nat.cast_succ] at hl
      exact (mul_eq_zero.mp hl).resolve_left (by positivity)
  exact funext fun n => sub_eq_zero.mp (abs_eq_zero.mp (he n))

end Comparison

end
end

/-! ## Cauchy -/
section


noncomputable section
open Filter Topology MeasureTheory Polynomial
open OMA.S_mo_423365_c2
namespace Comparison

def den (t x : ℝ) := (zed x)^2 + t^2

theorem den_pos {t : ℝ} (ht : 0 < t) (x : ℝ) : 0 < den t x := by
  unfold den; positivity

/-- A real polynomial identity replaces complex division at the imaginary argument. -/
theorem flux_divisible {q : Family} {t : ℝ} (ht : 0 < t) (hq : graded q)
    (hr : ∀ n, three q n)
    (hs : ∀ n : ℕ, (step q (n+1))^2 = ((n:ℝ)+1)*((n:ℝ)+t)) (n : ℕ) :
    ∃ u : Poly, u.natDegree ≤ n ∧ ∀ x,
      step q (n+1) * zed x * (q n).eval x -
        ((n:ℝ)+1)*t*(q (n+1)).eval x = den t x * u.eval x := by
  induction n with
  | zero =>
    refine ⟨0, by simp, fun x => ?_⟩
    have h := hr 0 x
    have g := hs 0
    simp only [show step q 0 = 0 by simp [step], zero_mul, add_zero] at h
    simp only [Nat.cast_zero, zero_add, one_mul, eval_zero, mul_zero] at g ⊢
    linear_combination step q 1 * h + (q 1).eval x * g
  | succ n ih =>
    obtain ⟨u,hu,he⟩ := ih
    let w := step q (n+1) • (q n) - scale • (X * u)
    let c := (((n:ℝ)+1)+1) / (t * step q (n+1+1))
    refine ⟨c • w, (natDegree_smul_le _ _).trans ?_, fun x => ?_⟩
    · apply (natDegree_sub_le _ _).trans
      apply max_le
      · exact (natDegree_smul_le _ _).trans ((hq n).1.le.trans (Nat.le_succ _))
      · apply (natDegree_smul_le _ _).trans
        apply natDegree_mul_le.trans
        rw [natDegree_X]
        omega
    · have h := hr (n+1) x
      rw [Nat.add_sub_cancel] at h
      have g := hs (n+1)
      rw [Nat.cast_succ] at g
      simp only [w, c, eval_smul, smul_eq_mul, eval_sub, eval_mul, eval_X,
        Nat.cast_succ, ← mul_assoc scale x, show scale * x = zed x by rfl]
      have ha := step_pos hq (n+1)
      field_simp
      unfold den at *
      linear_combination t * zed x * (q (n+1)).eval x * g +
        ((n:ℝ)+1+1)*t^2 * h - ((n:ℝ)+1+1) * zed x * he x

def baseMass (v : ℝ → ℝ) (q : Family) (t : ℝ) (n : ℕ) (x : ℝ) :=
  pair v (q n) (q n) x / den t x

def current (v : ℝ → ℝ) (q : Family) (t : ℝ) (n : ℕ) (x : ℝ) :=
  step q (n+1) * zed x * (q n).eval x * (q (n+1)).eval x * v x / den t x

theorem mass_int {q : Family} {t : ℝ} {v : ℝ → ℝ}
    (ht : 0 < t) (ho : ON v q) (n : ℕ) : Integrable (baseMass v q t n) := by
  have hi := (ho n n).1
  apply (hi.norm.div_const (t^2)).mono'
  · have hc : Continuous (fun x => (den t x)⁻¹) :=
      (show Continuous (den t) by unfold den zed; fun_prop).inv₀ (fun x => (den_pos ht x).ne')
    unfold baseMass
    simp only [div_eq_mul_inv]
    exact hi.1.mul hc.aestronglyMeasurable
  filter_upwards with x
  simp only [baseMass, norm_div, Real.norm_eq_abs, abs_of_pos (den_pos ht x)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (le_add_of_nonneg_left (sq_nonneg _))

theorem current_value {q : Family} {t : ℝ} {v : ℝ → ℝ} (ht : 0 < t)
    (hq : graded q) (ho : ON v q) (hr : ∀ n, three q n)
    (hs : ∀ n : ℕ, (step q (n+1))^2 = ((n:ℝ)+1)*((n:ℝ)+t)) (n : ℕ) :
    Integrable (current v q t n) ∧
    (∫ x, current v q t n x) = ((n:ℝ)+1)*t*(∫ x, baseMass v q t (n+1) x) := by
  obtain ⟨u,hu,he⟩ := flux_divisible ht hq hr hs n
  obtain ⟨hi,hz⟩ := represent hq (q (n+1)) (n+1) (fun i _ => ho (n+1) i) u
    (hu.trans (Nat.le_succ _))
  rw [coeff_eq_zero_of_natDegree_lt (by omega : u.natDegree < n+1), zero_div] at hz
  have hh : current v q t n = fun x =>
      pair v (q (n+1)) u x + ((n:ℝ)+1)*t * baseMass v q t (n+1) x := by
    ext x
    unfold current baseMass pair
    have hp := den_pos ht x
    field_simp
    linear_combination (q (n+1)).eval x * v x * he x
  have hb := (mass_int ht ho (n+1)).const_mul (((n:ℝ)+1)*t)
  rw [hh]
  exact ⟨hi.add hb, by rw [integral_add hi hb, hz, zero_add, integral_const_mul]⟩


def kernel (t L x : ℝ) := L * (2*t) / den t x

/-- The spectral integral is the positive solution. No generating function,
Fourier transform, or polynomial estimates are used in this argument. -/
theorem spectral_law {q : Family} {t : ℝ} {v : ℝ → ℝ} (ht : 0 < t)
    (hq : graded q) (ho : ON v q) (hv : ∀ x, 0 ≤ v x) (hr : ∀ n, three q n)
    (hs : ∀ n : ℕ, (step q (n+1))^2 = ((n:ℝ)+1)*((n:ℝ)+t)) :
    MassLaw t (fun n => 2*t*(∫ x, baseMass v q t n x)) := by
  constructor
  · intro n
    apply mul_nonneg (by positivity)
    apply integral_nonneg
    intro x
    exact div_nonneg (mul_nonneg (mul_self_nonneg _) (hv x)) (den_pos ht x).le
  intro n
  let back := fun x => step q n * zed x * (q (n-1)).eval x * (q n).eval x * v x / den t x
  have hb : Integrable back ∧ (∫ x, back x) = (n:ℝ)*t*(∫ x, baseMass v q t n x) := by
    cases n with
    | zero => simp [back,step]
    | succ n =>
      simpa only [back, Nat.add_sub_cancel, Nat.cast_succ, current] using!
        current_value ht hq ho hr hs n
  have he : pair v (q n) (q n) = fun x =>
      t^2 * baseMass v q t n x + current v q t n x + back x := by
    ext x
    dsimp only [back, current, baseMass, pair]
    have hp := den_pos ht x
    field_simp
    unfold den
    linear_combination zed x * (q n).eval x * v x * hr n x
  have h := (ho n n).2
  obtain ⟨hi,hc⟩ := current_value ht hq ho hr hs n
  have hd := (mass_int ht ho n).const_mul (t^2)
  have hsum : Integrable (fun x => t^2 * baseMass v q t n x + current v q t n x) := hd.add hi
  rw [he, integral_add hsum hb.1, integral_add hd hi, integral_const_mul, hc,
    hb.2, if_pos rfl] at h
  linarith

/-- Exact global identity for every n for the entire class specified by
evenness, positive orthonormalization and the prescribed Jacobi coefficients. -/
theorem cauchy_identity {ρ : ℝ} {v : ℝ → ℝ} {q : Family}
    (hρ : -1 < ρ) (hq : graded q) (ho : ON v q) (hv : ∀ x, 0 ≤ v x)
    (he : ∀ x, v (-x) = v x)
    (hm : ∀ n : ℕ, 0 < n → recurrenceCoefficient q n = model ρ n)
    (L : ℝ) (n : ℕ) :
    Integrable (probe v (kernel (1+ρ) L) q n) ∧
      (∫ x, probe v (kernel (1+ρ) L) q n x) = L * betaProbe (1+ρ) n := by
  have ht : 0 < 1+ρ := by linarith
  have hw := law_unique ht
    (spectral_law ht hq ho hv (three_of_even hq ho he) (step_square hρ hm)) (beta_law ht)
  have hp : probe v (kernel (1+ρ) L) q n = fun x =>
      L * (2*(1+ρ)) * baseMass v q (1+ρ) n x := by
    ext x; unfold probe kernel baseMass; ring
  rw [hp]
  refine ⟨(mass_int ht ho n).const_mul _, ?_⟩
  rw [integral_const_mul, mul_assoc, ← hw]

theorem cauchy_limit {ρ : ℝ} {v : ℝ → ℝ} {q : Family}
    (hρ : -1 < ρ) (hq : graded q) (ho : ON v q) (hv : ∀ x, 0 ≤ v x)
    (he : ∀ x, v (-x) = v x)
    (hm : ∀ n : ℕ, 0 < n → recurrenceCoefficient q n = model ρ n)
    (L : ℝ) :
    Tendsto (fullMass (probe v (kernel (1+ρ) L) q)) atTop (𝓝 L) := by
  have h := (beta_limit (show 0 < 1+ρ by linarith)).const_mul L
  rw [mul_one] at h
  apply h.congr'
  filter_upwards with n
  rw [fullMass, (cauchy_identity hρ hq ho hv he hm L n).2]
  ring

end Comparison

end
end

/-! ## Reference -/
section



noncomputable section
open Filter Topology MeasureTheory Polynomial
open scoped Real
open OMA.S_mo_423365_c2
namespace Comparison

def mpNorm (a C : ℝ) : ℕ → ℝ
  | 0 => shiftMass a C 0
  | n+1 => coeffD a (n+1) * mpNorm a C n

theorem dpos {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < coeffD a (n+1) := by
  rw [coeffD,Nat.cast_succ,add_sub_cancel_right]; positivity

theorem mpNorm_pos {a C : ℝ} (ha : 0 < a) (hC : 0 < C) (n : ℕ) :
    0 < mpNorm a C n := by
  induction n with
  | zero => exact shift_pos ha hC _
  | succ n ih => rw [mpNorm]; exact mul_pos (dpos ha n) ih

theorem mp_grade (a : ℝ) (n : ℕ) :
    (mp a n).natDegree = n ∧ (mp a n).coeff n = scale^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [mp]
    | succ n =>
      have hs : 0 < scale := by unfold scale; positivity
      obtain ⟨hd,hf⟩ := ih n (by omega)
      have hg := (ih (n-1) (by omega)).1
      have ht : (mp a (n+1)).coeff (n+1) = scale^(n+1) := by
        rw [mp,coeff_sub,coeff_smul,coeff_smul,coeff_X_mul,hf,
          coeff_eq_zero_of_natDegree_lt (show (mp a (n-1)).natDegree < n+1 by omega),
          smul_zero,sub_zero,smul_eq_mul,pow_succ']
      refine ⟨natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rw [ht]; positivity), ht⟩
      rw [mp]
      apply (natDegree_sub_le _ _).trans
      apply max_le
      · apply (natDegree_smul_le _ _).trans
        apply natDegree_mul_le.trans
        rw [natDegree_X,hd,add_comm]
      · exact (natDegree_smul_le _ _).trans (by omega)

/-- Triangular Gram calculation using only the means at shift zero. -/
theorem mp_gram {a C : ℝ} (ha : 0 < a) (hC : 0 < C) (m n : ℕ) (hn : m ≤ n) :
    Integrable (pair (pollDensity a C) (mp a n) (mp a m)) ∧
    (∫ x, pair (pollDensity a C) (mp a n) (mp a m) x) =
      if n = m then mpNorm a C m else 0 := by
  induction m using Nat.strong_induction_on generalizing n with
  | h m ih =>
    cases m with
    | zero => simpa only [mpNorm] using mp_mean ha hC n
    | succ m =>
      have hn0 : 0 < n := by omega
      obtain ⟨hi,he⟩ := ih m (by omega) (n+1) (by omega)
      obtain ⟨hj,hf⟩ := ih m (by omega) (n-1) (by omega)
      obtain ⟨hk,hg⟩ := ih (m-1) (by omega) n (by omega)
      let w := pollDensity a C
      have hp : pair w (mp a n) (mp a (m+1)) = fun x =>
          pair w (mp a (n+1)) (mp a m) x +
          coeffD a n * pair w (mp a (n-1)) (mp a m) x -
          coeffD a m * pair w (mp a n) (mp a (m-1)) x := by
        ext x
        simp only [pair,mp_succ]
        ring
      have h1 := hj.const_mul (coeffD a n)
      have h2 := hk.const_mul (coeffD a m)
      have h3 : Integrable (fun x => pair w (mp a (n+1)) (mp a m) x +
          coeffD a n * pair w (mp a (n-1)) (mp a m) x) := hi.add h1
      dsimp only [w] at hp h3
      rw [hp]
      refine ⟨h3.sub h2, ?_⟩
      rw [integral_sub h3 h2, integral_add hi h1, integral_const_mul,integral_const_mul,
        he,hf,hg,if_neg (by omega : ¬n+1=m), if_neg (by omega : ¬n=m-1)]
      by_cases h : n = m+1
      · subst n; simp [mpNorm]
      · rw [if_neg h, if_neg (by omega : ¬n-1=m)]
        ring

def orth (a C : ℝ) : Family := fun n => (Real.sqrt (mpNorm a C n))⁻¹ • mp a n

theorem orth_grade {a C : ℝ} (ha : 0 < a) (hC : 0 < C) (n : ℕ) :
    (orth a C n).natDegree = n ∧
    (orth a C n).leadingCoeff = (Real.sqrt (mpNorm a C n))⁻¹ * scale^n := by
  have hn := mpNorm_pos ha hC n
  have hd : (orth a C n).natDegree = n := by
    rw [orth,natDegree_smul _ (by positivity),(mp_grade a n).1]
  refine ⟨hd,?_⟩
  rw [← coeff_natDegree, hd,orth, coeff_smul, (mp_grade a n).2, smul_eq_mul]

theorem orth_graded {a C : ℝ} (ha : 0 < a) (hC : 0 < C) : graded (orth a C) := by
  intro n
  refine ⟨(orth_grade ha hC n).1, ?_⟩
  rw [(orth_grade ha hC n).2]
  have hn := mpNorm_pos ha hC n
  unfold scale; positivity

theorem orth_on {a C : ℝ} (ha : 0 < a) (hC : 0 < C) :
    ON (pollDensity a C) (orth a C) := by
  intro n m
  wlog h : m ≤ n generalizing m n
  · have he : pair (pollDensity a C) (orth a C n) (orth a C m) =
        pair (pollDensity a C) (orth a C m) (orth a C n) := by
      ext x; unfold pair; ring
    simp only [he,eq_comm (a:=n) (b:=m)]
    exact this m n (by omega)
  obtain ⟨hi,he⟩ := mp_gram ha hC m n h
  have hh : pair (pollDensity a C) (orth a C n) (orth a C m) =
      fun x => ((Real.sqrt (mpNorm a C n))⁻¹ * (Real.sqrt (mpNorm a C m))⁻¹) *
        pair (pollDensity a C) (mp a n) (mp a m) x := by
    ext x
    simp only [pair,orth,eval_smul,smul_eq_mul]
    ring
  rw [hh]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul,he]
  split
  · next hs =>
      subst n
      have hpos := mpNorm_pos ha hC m
      rw [← mul_inv, ← sq, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · exact mul_zero _

theorem orth_model {a C : ℝ} (ha : 0 < a) (hC : 0 < C)
    (n : ℕ) (hn : 0 < n) : recurrenceCoefficient (orth a C) n = model (2*a-1) n := by
  cases n with
  | zero => omega
  | succ n =>
    have hp := mpNorm_pos ha hC n
    have hs : 0 < scale := by unfold scale; positivity
    have hd := dpos ha n
    rw [recurrenceCoefficient,Nat.add_sub_cancel,(orth_grade ha hC n).2,
      (orth_grade ha hC (n+1)).2,pow_succ,mpNorm,Real.sqrt_mul hd.le]
    have hx : Real.sqrt (coeffD a (n+1)) = ((n:ℝ)+1) *
        Real.sqrt (1 + (2*a-1) / ((n:ℝ)+1)) := by
      conv_rhs => lhs; rw [← Real.sqrt_sq (show 0 ≤ (n:ℝ)+1 by positivity)]
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      rw [coeffD,Nat.cast_succ]
      field_simp
      ring
    calc
      _ = Real.sqrt (coeffD a (n+1)) / scale := by field_simp
      _ = _ := by rw [hx,scale,model,Nat.cast_succ, div_div_eq_mul_div]; ring


def refA (ρ : ℝ) := (1+ρ)/2
def refC (ρ : ℝ) := (π/2)^ρ / (2*π)
def refWeight (ρ : ℝ) := pollDensity (refA ρ) (refC ρ)
def refFamily (ρ : ℝ) := orth (refA ρ) (refC ρ)

theorem reference_family {ρ : ℝ} (hρ : -1 < ρ) :
    graded (refFamily ρ) ∧ ON (refWeight ρ) (refFamily ρ) ∧
    (∀ x, 0 ≤ refWeight ρ x) ∧ (∀ x, refWeight ρ (-x) = refWeight ρ x) ∧
    (∀ n : ℕ, 0 < n → recurrenceCoefficient (refFamily ρ) n = model ρ n) := by
  have ha : 0 < refA ρ := by unfold refA; linarith
  have hC : 0 < refC ρ := by unfold refC; positivity
  refine ⟨orth_graded ha hC,orth_on ha hC,?_,density_even _ _,?_⟩
  · intro x; exact mul_nonneg hC.le (sq_nonneg _)
  · intro n hn
    simpa only [refFamily,show 2*refA ρ-1=ρ by unfold refA; ring] using orth_model ha hC n hn

/-- Section 3 global test, on the exact Gamma density in the paper. -/
theorem reference_full {ρ : ℝ} (hρ : -1 < ρ) (L : ℝ) :
    (∀ n, Integrable (probe (refWeight ρ) (kernel (1+ρ) L) (refFamily ρ) n)) ∧
    (∀ n, (∫ x, probe (refWeight ρ) (kernel (1+ρ) L) (refFamily ρ) n x) =
      L * betaProbe (1+ρ) n) ∧
    Tendsto (fullMass (probe (refWeight ρ) (kernel (1+ρ) L) (refFamily ρ))) atTop (𝓝 L) := by
  obtain ⟨hq,ho,hv,he,hm⟩ := reference_family hρ
  exact ⟨fun n => (cauchy_identity hρ hq ho hv he hm L n).1,
    fun n => (cauchy_identity hρ hq ho hv he hm L n).2,
    cauchy_limit hρ hq ho hv he hm L⟩

end Comparison

end
end

/-! ## Transform -/
section

noncomputable section
open Filter Topology MeasureTheory
open scoped Real FourierTransform RealInnerProductSpace
namespace Comparison

def row (a : ℝ) (n : ℕ) (x : ℝ) := mIntegrand a 1 n 0 (π^2*x)
def shape (a t : ℝ) := Real.exp (-a*t - 2*a*Real.log (1+Real.exp (-t)))
def phase (t : ℝ) := (1-Real.exp (-t))/(1+Real.exp (-t))

theorem row_integrable {a : ℝ} (ha : 0 < a) (n : ℕ) : Integrable (row a n) :=
  (integrable_comp_mul_left_iff _ (by positivity : π^2 ≠ 0)).mpr
    (mp_moment ha zero_lt_one n 0).1

theorem row_base {a : ℝ} (ha : 0 < a) (u : ℝ) :
    row a 0 u = 𝓕 (logGammaKernel a) u * 𝓕⁻ (logGammaKernel a) u := by
  have he : zed (π^2*u)/2 = 2*π*u := by unfold zed scale; field_simp;ring
  rw [transform_gamma ha,inv_transform_gamma ha,mul_comm]
  simp only [row,mIntegrand,mp,Polynomial.eval_one,shifted,Complex.ofReal_one,one_mul,Nat.cast_zero,
    add_zero,he,neg_mul]

theorem shape_eq {a : ℝ} (ha : 0 < a) (t : ℝ) :
    (∫ x, logGammaKernel a (x + -t) * logGammaKernel a x) =
      (↑(shape a t * Real.Gamma (2*a)) : ℂ) := by
  have he : (fun x => logGammaKernel a (x + -t) * logGammaKernel a x) =
      fun x => (↑(shape a t) : ℂ) * logGammaKernel (2*a) (x + Real.log (1+Real.exp (-t))) := by
    ext x
    unfold logGammaKernel shape
    rw [Real.exp_add x (-t),Real.exp_add x (Real.log _),Real.exp_log (by positivity),
      ← Complex.ofReal_mul, ← Complex.ofReal_mul,← Real.exp_add (_ - _) (_ - _),← Real.exp_add (_ - _) (_ - _)]
    congr 2
    ring
  rw [he,integral_const_mul,integral_add_right_eq_self,kernel_mass (by positivity),
    Complex.ofReal_mul]

theorem shift_ft (f : ℝ → ℂ) (t u : ℝ) :
    𝓕 (fun x => f (x + -t)) u =
      Complex.exp (↑(-2*π*u*t) * Complex.I) * 𝓕 f u := by
  rw [Real.fourier_real_eq_integral_exp_smul,Real.fourier_real_eq_integral_exp_smul,
    ← integral_const_mul, ← integral_add_right_eq_self
      (fun x => Complex.exp (↑(-2*π*u*t) * Complex.I) *
        (Complex.exp (↑(-2*π*x*u) * Complex.I) • f x)) (-t)]
  congr 1
  ext x
  rw [smul_eq_mul,smul_eq_mul,← mul_assoc,← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem base_transform {a : ℝ} (ha : 0 < a) (t : ℝ) :
    𝓕 (row a 0) t = (↑(shape a t * Real.Gamma (2*a)) : ℂ) := by
  have hi : Integrable (𝓕 (logGammaKernel a)) := by
    rw [show 𝓕 (logGammaKernel a) = fun u => Complex.Gamma (lineArg a (-2*π*u)) from
      funext (transform_gamma ha)]
    exact (integrable_comp_mul_left_iff (fun y => Complex.Gamma (lineArg a y))
      (by positivity : -2*π ≠ 0)).mpr (gamma_line_integrable ha)
  have hj : Integrable (𝓕⁻ (logGammaKernel a)) := by
    rw [show 𝓕⁻ (logGammaKernel a) = fun u => Complex.Gamma (lineArg a (2*π*u)) from
      funext (inv_transform_gamma ha)]
    exact (integrable_comp_mul_left_iff (fun y => Complex.Gamma (lineArg a y))
      (by positivity : 2*π ≠ 0)).mpr (gamma_line_integrable ha)
  have hc : Continuous (logGammaKernel a) := by unfold logGammaKernel; fun_prop
  have h : (∫ u, 𝓕 (fun x => logGammaKernel a (x + -t)) u * 𝓕⁻ (logGammaKernel a) u) =
      ∫ x, logGammaKernel a (x + -t) * 𝓕 (𝓕⁻ (logGammaKernel a)) x := by
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner ((kernel_integrable ha).comp_add_right (-t)) hj
  rw [hc.fourier_fourierInv_eq (kernel_integrable ha) hi,shape_eq ha] at h
  rw [← h,Real.fourier_real_eq_integral_exp_smul]
  congr 1
  ext u
  rw [row_base ha,shift_ft,smul_eq_mul]; ring

theorem phase_diff (t : ℝ) : HasDerivAt phase ((1-phase t^2)/2) t := by
  have h := (hasDerivAt_id' t).neg.exp
  convert! (h.const_sub 1).div (h.const_add 1) (by positivity) using 1
  simp only [Pi.neg_apply]
  unfold phase
  field_simp
  ring

theorem shape_diff (a t : ℝ) : HasDerivAt (shape a) (-a * phase t * shape a t) t := by
  have h := (hasDerivAt_id' t).neg.exp
  convert! (((hasDerivAt_id' t).const_mul (-a)).sub
    (((h.const_add 1).log (by positivity)).const_mul (2*a))).exp using 1
  simp only [Pi.neg_apply,Pi.sub_apply]
  unfold phase shape
  field_simp
  ring

end Comparison

end
end

/-! ## RecFT -/
section

noncomputable section
open Filter Topology MeasureTheory
open scoped Real FourierTransform RealInnerProductSpace
namespace Comparison

theorem freq_int {f : ℝ → ℂ} (hf : Integrable f) (t : ℝ) :
    Integrable (fun x : ℝ => Complex.exp (↑(-2*π*x*t)*Complex.I) * f x) := by
  apply hf.bdd_mul (c := 1) (by fun_prop)
  filter_upwards with x
  simp [Complex.norm_exp]

theorem freq_sum {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (b c : ℂ) (t : ℝ) :
    𝓕 (fun x => b * (f x + c*g x)) t = b * (𝓕 f t + c * 𝓕 g t) := by
  simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
  rw [show (fun x => Complex.exp (↑(-2*π*x*t)*Complex.I) * (b*(f x+c*g x))) =
      (fun x => b*(Complex.exp (↑(-2*π*x*t)*Complex.I) * f x +
        c*(Complex.exp (↑(-2*π*x*t)*Complex.I) * g x))) by ext x;ring,
      integral_const_mul,integral_add (freq_int hf t) ((freq_int hg t).const_mul _),integral_const_mul]

theorem row_rec (a : ℝ) (n : ℕ) (x : ℝ) :
    row a (n+1) x + (coeffD a n:ℂ)*row a (n-1) x = 4*π*x*row a n x := by
  have hz : zed (π^2*x)=4*π*x := by unfold zed scale;field_simp
  unfold row mIntegrand
  rw [mp_succ,hz]
  push_cast
  ring

theorem row_diff {a : ℝ} (ha : 0 < a) (n : ℕ) (t : ℝ) :
    HasDerivAt (𝓕 (row a n))
      (-Complex.I/2 * (𝓕 (row a (n+1)) t + (coeffD a n:ℂ)*𝓕 (row a (n-1)) t)) t := by
  have hi := row_integrable ha (n+1)
  have hj := row_integrable ha (n-1)
  have hh : Integrable (fun x => x • row a n x) := by
    have he : (fun x => x • row a n x) =
        fun x => (4*(π:ℂ))⁻¹ * (row a (n+1) x + (coeffD a n:ℂ)*row a (n-1) x) := by
      ext x; rw [row_rec,Complex.real_smul]; field_simp
    rw [he]
    exact (hi.add (hj.const_mul _)).const_mul _
  have h := Real.hasDerivAt_fourier (row_integrable ha n) hh t
  rw [← freq_sum hi hj]
  have he : (fun x : ℝ => (-2*(π:ℂ)*Complex.I*x) • row a n x) =
      fun x : ℝ => -Complex.I/2 * (row a (n+1) x + (coeffD a n : ℂ)*row a (n-1) x) := by
    ext x
    rw [row_rec,smul_eq_mul]
    ring
  rwa [he] at h

def explicitFT (a : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  (-Complex.I)^n * ↑(Real.Gamma (2*a+n)) * ↑(shape a t * phase t ^ n)

theorem explicit_diff {a : ℝ} (ha : 0 < a) (n : ℕ) (t : ℝ) :
    HasDerivAt (explicitFT a n)
      (-Complex.I/2 * (explicitFT a (n+1) t + (coeffD a n:ℂ)*explicitFT a (n-1) t)) t := by
  have h := ((shape_diff a t).mul ((phase_diff t).pow n)).ofReal_comp.const_mul
    ((-Complex.I)^n * ↑(Real.Gamma (2*a+n)))
  convert! h using 1
  unfold explicitFT coeffD
  cases n with
  | zero =>
    simp only [Nat.zero_sub,Nat.zero_add,Nat.cast_zero,Nat.cast_one,add_zero,
      Real.Gamma_add_one (by positivity : 2*a≠0),Pi.pow_apply]
    push_cast
    ring_nf
    rw [Complex.I_sq]; ring
  | succ n =>
    rw [Nat.add_sub_cancel,Nat.cast_succ,Nat.cast_succ,← add_assoc (2*a) (n:ℝ) 1,
      ← add_assoc (2*a) ((n:ℝ)+1) 1,← add_assoc (2*a) (n:ℝ) 1,
      Real.Gamma_add_one (by positivity : 2*a+n+1≠0),
      Real.Gamma_add_one (by positivity : 2*a+n≠0)]
    simp only [Pi.pow_apply,pow_succ]
    push_cast
    ring_nf
    rw [show Complex.I^3 = -Complex.I by rw [pow_succ,Complex.I_sq,neg_one_mul]]; ring

theorem exact_transform {a : ℝ} (ha : 0 < a) (n : ℕ) :
    𝓕 (row a n) = explicitFT a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      ext t
      rw [base_transform ha]
      simp [explicitFT,mul_comm]
    | succ n =>
      ext t
      have h := row_diff ha n t
      rw [ih n (by omega),ih (n-1) (by omega)] at h
      have he := h.unique (explicit_diff ha n t)
      exact add_right_cancel (mul_left_cancel₀
        (show -Complex.I/2 ≠ 0 by simp) he)

end Comparison

end
end

/-! ## Profile -/
section

noncomputable section
open Filter Topology MeasureTheory Set
namespace Comparison

def center (n : ℕ) := Real.log (2*(n:ℝ))
def peak (a : ℝ) (n : ℕ) (r : ℝ) :=
  if 0 < r + center n then
    Real.exp (a*center n) * shape a (r+center n) * phase (r+center n)^n else 0

def crest (a r : ℝ) := Real.exp (-a*r-Real.exp (-r))
def ceilingFn (a r : ℝ) := Real.exp (-a*r-Real.exp (-r)/2)

theorem center_top : Tendsto center atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<2))

theorem peak_eq (a r : ℝ) {n : ℕ} (hn : 0 < n) (hr : 0 < r + center n) :
    peak a n r =
    Real.exp (-a*r - 2*a*Real.log (1+(Real.exp (-r)/2)/(n:ℝ))) *
      ((1+(-(Real.exp (-r)/2))/(n:ℝ))^n / (1+(Real.exp (-r)/2)/(n:ℝ))^n) := by
  have he : Real.exp (-(r+center n)) = (Real.exp (-r)/2)/(n:ℝ) := by
    rw [neg_add,Real.exp_add,Real.exp_neg (center n),center,Real.exp_log (by positivity)]
    field_simp
  rw [peak,if_pos hr,shape,phase,he, ← Real.exp_add, div_pow, neg_div, ← sub_eq_add_neg]
  congr 2
  ring

theorem peak_limit (a r : ℝ) : Tendsto (fun n => peak a n r) atTop (𝓝 (crest a r)) := by
  let c := Real.exp (-r)/2
  have hi : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => Real.log (1+c/(n:ℝ))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using ((((hi.const_mul c).const_add 1)).log (by simp))
  have h := ((Real.continuous_exp.tendsto _).comp ((hl.const_mul (2*a)).const_sub (-a*r))).mul
    ((Real.tendsto_one_add_div_pow_exp (-c)).div (Real.tendsto_one_add_div_pow_exp c)
      (Real.exp_pos c).ne')
  rw [mul_zero,sub_zero,← Real.exp_sub,← Real.exp_add,show -a*r+(-c-c)=-a*r-Real.exp (-r) by
    unfold c; ring] at h
  apply h.congr'
  filter_upwards [center_top.eventually (eventually_gt_atTop (-r)),
    eventually_gt_atTop (0:ℕ)] with n he hn
  exact (peak_eq _ _ hn (by linarith)).symm

theorem peak_bound {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 0 < n) (r : ℝ) :
    |peak a n r| ≤ ceilingFn a r := by
  by_cases h : 0 < r+center n
  · let c := Real.exp (-r)/2
    have hc : 0 < c := by unfold c; positivity
    have hl : c/(n:ℝ) < 1 := by
      have hh := Real.exp_lt_exp.mpr (by linarith : -r < center n)
      rw [center, Real.exp_log (by positivity)] at hh
      exact (div_lt_iff₀ (by positivity)).mpr (by unfold c; linarith)
    have hu : 1 + (-c)/(n:ℝ) ≤ Real.exp ((-c)/(n:ℝ)) := by
      linarith [Real.add_one_le_exp ((-c)/(n:ℝ))]
    have hk : 0 ≤ 1+(-c)/(n:ℝ) := by rw [neg_div]; linarith
    have hm : 0 ≤ Real.log (1+c/(n:ℝ)) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    rw [peak_eq _ _ hn h]
    change |Real.exp (-a*r - 2*a*Real.log (1+c/(n:ℝ))) *
      ((1+(-c)/(n:ℝ))^n/(1+c/(n:ℝ))^n)| ≤ Real.exp (-a*r-c)
    rw [abs_of_nonneg (by positivity), sub_eq_add_neg (-a*r) c, Real.exp_add]
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · exact Real.exp_le_exp.mpr (sub_le_self _ (by positivity))
    · apply le_trans (div_le_self (by positivity) (one_le_pow₀
        (le_add_of_nonneg_right (by positivity))))
      apply le_trans (pow_le_pow_left₀ hk hu n)
      rw [← Real.exp_nat_mul,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  · rw [peak,if_neg h,abs_zero]
    exact (Real.exp_pos _).le

theorem ceiling_integrable {a : ℝ} (ha : 0 < a) : Integrable (ceilingFn a) := by
  have he : ceilingFn a = fun r =>
      Real.exp (a * Real.log 2) * ‖logGammaKernel a (-r + -Real.log 2)‖ := by
    ext r
    rw [logGammaKernel,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
      ceilingFn,← Real.exp_add,Real.exp_add (-r) _,Real.exp_neg (Real.log _),
      Real.exp_log (by norm_num : (0:ℝ)<2)]
    congr 1
    ring
  rw [he]
  exact (((kernel_integrable ha).norm.comp_add_right _).comp_neg).const_mul _

theorem poly_ceiling_integrable {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Integrable (fun r : ℝ => |r|^k * ceilingFn a r) := by
  let c := a/2
  have hc : 0 < c := by unfold c; positivity
  let B := (k.factorial : ℝ)/c^k
  have hB : 0 < B := by unfold B; positivity
  apply (((ceiling_integrable (show 0 < a-c by unfold c;linarith)).add
    (ceiling_integrable (show 0 < a+c by positivity))).const_mul B).mono'
  · unfold ceilingFn; fun_prop
  filter_upwards with r
  have he : (|r|:ℝ)^k ≤ B*Real.exp (c*|r|) := by
    have hh := Real.pow_div_factorial_le_exp (c*|r|) (by positivity) k
    rw [mul_pow,div_le_iff₀ (by positivity)] at hh
    unfold B
    field_simp
    linarith
  rw [Real.norm_of_nonneg (by unfold ceilingFn; positivity)]
  apply le_trans (mul_le_mul_of_nonneg_right he (show 0 ≤ ceilingFn a r from (Real.exp_pos _).le))
  rw [mul_assoc,Pi.add_apply]
  apply mul_le_mul_of_nonneg_left _ hB.le
  unfold ceilingFn
  rw [← Real.exp_add]
  rcases le_total 0 r with h|h
  · rw [abs_of_nonneg h, show c*r+(-a*r - Real.exp (-r)/2) = -(a-c)*r - Real.exp (-r)/2 by ring]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos h, show c*(-r)+(-a*r - Real.exp (-r)/2) = -(a+c)*r - Real.exp (-r)/2 by ring]
    exact le_add_of_nonneg_left (Real.exp_pos _).le


theorem peak_measurable (a : ℝ) (n : ℕ) : Measurable (peak a n) := by
  unfold peak
  apply Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
  · unfold phase shape; fun_prop
  · exact measurable_const

theorem crest_bound (a r : ℝ) : |crest a r| ≤ ceilingFn a r := by
  rw [crest,abs_of_pos (Real.exp_pos _),ceilingFn,Real.exp_le_exp]
  linarith [Real.exp_pos (-r)]

/-- Weighted L¹ convergence of the translated half-wave for every
polynomial moment. In particular there is no loss from taking a fixed
number of frequency derivatives before the limit. -/
theorem peak_L1 {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Tendsto (fun n => ∫ r, |r|^k * |peak a n r - crest a r|) atTop (𝓝 0) := by
  let B := fun r : ℝ => 2*(|r|^k * ceilingFn a r)
  have he : ∀ᶠ n in atTop, ∀ᵐ r : ℝ, ‖|r|^k * |peak a n r - crest a r|‖ ≤ B r := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    filter_upwards with r
    rw [Real.norm_of_nonneg (by positivity)]
    have h := (abs_sub (peak a n r) (crest a r)).trans
      (add_le_add (peak_bound ha hn r) (crest_bound a r))
    unfold B
    linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ |r|^k by positivity)]
  have hm : ∀ᶠ n in atTop, AEStronglyMeasurable
      (fun r : ℝ => |r|^k * |peak a n r - crest a r|) volume := by
    filter_upwards with n
    apply Measurable.aestronglyMeasurable
    exact (by fun_prop : Measurable (fun r : ℝ => |r|^k)).mul
      (((peak_measurable a n).sub (show Measurable (crest a) by unfold crest;fun_prop)).abs)
  have hlim : ∀ᵐ r : ℝ, Tendsto (fun n => |r|^k * |peak a n r - crest a r|) atTop (𝓝 0) := by
    filter_upwards with r
    simpa using (((peak_limit a r).sub_const (crest a r)).abs.const_mul (|r|^k))
  simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
    (F := fun n r => |r|^k * |peak a n r - crest a r|) (f := fun _ => (0:ℝ)) B hm he
    ((poly_ceiling_integrable ha k).const_mul 2) hlim

end Comparison

end
end

/-! ## Norm -/
section

noncomputable section
open Filter Topology MeasureTheory Finset
open scoped Real
namespace Comparison

theorem norm_formula {a : ℝ} (ha : 0 < a) (C : ℝ) (n : ℕ) :
    mpNorm a C n = C * π^2 * Real.Gamma (2*a+n) * n.factorial / (2:ℝ)^(2*a) := by
  induction n with
  | zero =>
    simp only [mpNorm,shiftMass,Nat.cast_zero,add_zero,Nat.factorial_zero,Nat.cast_one,
      mul_one,two_mul,mul_div_assoc]
  | succ n ih =>
    rw [mpNorm,ih,coeffD,Nat.cast_succ,add_sub_cancel_right,← add_assoc (2*a),
      Real.Gamma_add_one (by positivity : 2*a+(n:ℝ) ≠ 0),Nat.factorial_succ]
    push_cast
    ring

theorem gamma_product {t : ℝ} (ht : 0 < t) (n : ℕ) :
    Real.Gamma (t+n) = Real.Gamma t * ∏ j ∈ range n, (t+(j:ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc,Real.Gamma_add_one (by positivity),ih,prod_range_succ]
    ring

theorem seq_formula {t : ℝ} (ht : 0 < t) (n : ℕ) :
    Real.GammaSeq t n = (n:ℝ)^t * n.factorial * Real.Gamma t /
      ((t+n) * Real.Gamma (t+n)) := by
  have hg := Real.Gamma_pos_of_pos ht
  rw [Real.GammaSeq,prod_range_succ,gamma_product ht n]
  field_simp

def waveSize (a C : ℝ) (n : ℕ) :=
  Real.sqrt n * Real.sqrt C / Real.sqrt (mpNorm a C n) *
    Real.Gamma (2*a+n) * Real.exp (-(a*center n))

theorem size_sq {a C : ℝ} (ha : 0 < a) (hC : 0 < C) {n : ℕ} (hn : 0 < n) :
    waveSize a C n ^ 2 = (1/π)^2 * (Real.Gamma (2*a) /
      (Real.GammaSeq (2*a) n * (1 + 2*a/(n:ℝ)))) := by
  have hm := mpNorm_pos ha hC n
  have hn' : 0 < (n:ℝ) := by positivity
  have ht := Real.Gamma_pos_of_pos (show 0 < 2*a by positivity)
  have hg := Real.Gamma_pos_of_pos (show 0 < 2*a+n by positivity)
  have he : Real.exp (-(a*center n))^2 = ((2:ℝ)^(2*a) * (n:ℝ)^(2*a))⁻¹ := by
    rw [Real.exp_neg,inv_pow,← Real.mul_rpow (by norm_num) hn'.le,
      Real.rpow_def_of_pos (by positivity),sq,← Real.exp_add,center]
    congr 2
    ring
  rw [waveSize,mul_pow,mul_pow,div_pow,mul_pow,Real.sq_sqrt hn'.le,
    Real.sq_sqrt hC.le,Real.sq_sqrt hm.le,he,norm_formula ha,seq_formula (by positivity)]
  field_simp
  ring

theorem size_limit {a C : ℝ} (ha : 0 < a) (hC : 0 < C) :
    Tendsto (waveSize a C) atTop (𝓝 (1/π)) := by
  have hi : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hs := (Real.GammaSeq_tendsto_Gamma (2*a)).mul
    ((hi.const_mul (2*a)).const_add 1)
  rw [mul_zero,add_zero,mul_one] at hs
  have hg := Real.Gamma_pos_of_pos (show 0 < 2*a by positivity)
  have hh := (((tendsto_const_nhds (x := Real.Gamma (2*a))).div hs hg.ne').const_mul
    ((1/π)^2)).sqrt
  rw [div_self hg.ne',mul_one,Real.sqrt_sq (by positivity)] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hp : 0 ≤ waveSize a C n := by
    have hm := mpNorm_pos ha hC n
    have ht := Real.Gamma_pos_of_pos (show 0 < 2*a+n by positivity)
    unfold waveSize
    positivity
  dsimp only [Pi.div_apply]
  rw [← div_eq_mul_inv (2*a), ← size_sq ha hC hn,Real.sqrt_sq hp]

end Comparison

end
end

/-! ## Amplitude -/
section

noncomputable section
open Filter Topology MeasureTheory Set
namespace Comparison

def osc (y r : ℝ) := Complex.exp (↑(r*y) * Complex.I)
def tone (f : ℝ → ℝ) (k : ℕ) (y r : ℝ) :=
  (↑r * Complex.I)^k * osc y r * (f r:ℂ)
def harmonics (f : ℝ → ℝ) (k : ℕ) (y : ℝ) := ∫ r, tone f k y r

theorem tone_norm (f : ℝ → ℝ) (k : ℕ) (y r : ℝ) :
    ‖tone f k y r‖ = |r|^k * |f r| := by
  simp only [tone,osc,norm_mul,norm_pow,Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_I,Complex.norm_exp_ofReal_mul_I,mul_one]

theorem tone_diff (f : ℝ → ℝ) (k : ℕ) (y r : ℝ) :
    HasDerivAt (fun z => tone f k z r) (tone f (k+1) y r) y := by
  have hd := (((hasDerivAt_id' y).const_mul r).ofReal_comp.mul_const Complex.I).cexp
  convert! ((hd.const_mul ((↑r * Complex.I)^k)).mul_const (f r : ℂ)) using 1
  unfold tone osc
  push_cast
  ring

theorem tone_int {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : Measurable f) (hb : ∀ r, |f r| ≤ ceilingFn a r) (k : ℕ) (y : ℝ) :
    Integrable (tone f k y) := by
  apply (poly_ceiling_integrable ha k).mono'
  · unfold tone osc; fun_prop
  filter_upwards with r
  rw [tone_norm]
  exact mul_le_mul_of_nonneg_left (hb r) (by positivity)

theorem harmonic_diff {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : Measurable f) (hb : ∀ r, |f r| ≤ ceilingFn a r) (k : ℕ) (y : ℝ) :
    HasDerivAt (harmonics f k) (harmonics f (k+1) y) y := by
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := tone f k) (F' := tone f (k+1)) (x₀ := y) univ_mem
    (Eventually.of_forall (fun z => (tone_int ha hf hb k z).1)) (tone_int ha hf hb k y)
    (tone_int ha hf hb (k+1) y).1 _ (poly_ceiling_integrable ha (k+1)) _).2
  · filter_upwards with r
    intro x _
    rw [tone_norm]
    exact mul_le_mul_of_nonneg_left (hb r) (by positivity)
  · filter_upwards with r
    exact fun x _ => tone_diff f k x r

theorem harmonic_jet {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : Measurable f) (hb : ∀ r, |f r| ≤ ceilingFn a r) (k : ℕ) :
    iteratedDeriv k (harmonics f 0) = harmonics f k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ,ih]
    exact funext fun y => (harmonic_diff ha hf hb k y).deriv

theorem crest_gamma {a : ℝ} (ha : 0 < a) :
    harmonics (crest a) 0 = fun y => Complex.Gamma (lineArg a (-y)) := by
  ext y
  rw [harmonics, ← integral_neg_eq_self _ volume,gamma_line ha]
  congr 1
  ext r
  simp only [tone,osc,crest,logGammaKernel,pow_zero,one_mul,neg_neg,neg_mul,mul_neg]

def amplitude (a : ℝ) (n : ℕ) := harmonics (peak a n) 0

/-- The exact one-sided amplitude converges in every fixed derivative
order, uniformly on the whole real axis before division by the Gamma density. -/
theorem amplitude_converges {a : ℝ} (ha : 0 < a) (k : ℕ) :
    TendstoUniformly (fun n => iteratedDeriv k (amplitude a n))
      (iteratedDeriv k (fun y => Complex.Gamma (lineArg a (-y)))) atTop := by
  have hm : Measurable (crest a) := by unfold crest; fun_prop
  rw [← crest_gamma ha,harmonic_jet ha hm (crest_bound a)]
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [(peak_L1 ha k).eventually_lt_const hε,eventually_gt_atTop (0:ℕ)] with n he hn
  intro y
  unfold amplitude
  rw [dist_comm,dist_eq_norm,harmonic_jet ha (peak_measurable a n) (peak_bound ha hn),
    harmonics,harmonics,← integral_sub (tone_int ha (peak_measurable a n) (peak_bound ha hn) k y)
      (tone_int ha hm (crest_bound a) k y)]
  apply lt_of_le_of_lt (norm_integral_le_integral_norm _) (lt_of_eq_of_lt _ he)
  congr 1
  ext r
  simp only [tone,← mul_sub, ← Complex.ofReal_sub,norm_mul,norm_pow,osc,Complex.norm_real,
    Real.norm_eq_abs,Complex.norm_exp_ofReal_mul_I,Complex.norm_I,mul_one]

end Comparison

end
end

/-! ## TwoWaves -/
section

noncomputable section
open Filter Topology MeasureTheory Set
open scoped Real FourierTransform RealInnerProductSpace
namespace Comparison

theorem shape_neg (a t : ℝ) : shape a (-t) = shape a t := by
  have h : 1 + Real.exp t = Real.exp t * (1+Real.exp (-t)) := by
    rw [mul_add,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one,add_comm]
  rw [shape,shape,neg_neg,h,Real.log_mul (by positivity) (by positivity),Real.log_exp]
  congr 1
  ring

theorem phase_neg (t : ℝ) : phase (-t) = -phase t := by
  rw [phase,phase,neg_neg,Real.exp_neg]
  field_simp
  ring

def front (a : ℝ) (n : ℕ) (t : ℝ) : ℂ := ↑(peak a n (t - center n))
def coeffFT (a : ℝ) (n : ℕ) : ℂ :=
  (-Complex.I)^n * ↑(Real.Gamma (2*a+n)) * ↑(Real.exp (-(a*center n)))

theorem split_row (a : ℝ) {n : ℕ} (hn : 0 < n) (t : ℝ) :
    explicitFT a n t =
      coeffFT a n * (front a n t + (-1:ℂ)^n * front a n (-t)) := by
  simp only [front,peak,sub_add_cancel,coeffFT,explicitFT]
  rcases lt_trichotomy t 0 with h|h|h
  · rw [if_neg (not_lt.mpr h.le),if_pos (by linarith : 0 < -t),shape_neg,phase_neg,neg_pow,
      Real.exp_neg (a*center n)]
    simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,Complex.ofReal_zero,
      Complex.ofReal_neg]
    have hp : (↑(Real.exp (a*center n)):ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    field_simp
    rw [show (-↑(phase t) : ℂ)^n = (-1:ℂ)^n * (↑(phase t):ℂ)^n by rw [← mul_pow, neg_one_mul]]
    have hh : ((-1:ℂ)^n)^2 = 1 := by rw [← pow_mul,Nat.mul_comm,pow_mul]; simp
    linear_combination -(↑(Real.Gamma (2*a+n)):ℂ)*↑(shape a t)*↑(Real.exp (a*center n))*(↑(phase t):ℂ)^n * hh
  · subst t; simp [phase, zero_pow hn.ne']
  · rw [if_pos h, if_neg (by linarith : ¬0 < -t),Real.exp_neg (a*center n)]
    simp only [Complex.ofReal_mul,Complex.ofReal_inv, Complex.ofReal_zero, mul_zero,add_zero]
    have hp : (↑(Real.exp (a*center n)):ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    field_simp

theorem front_int {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 0 < n) :
    Integrable (front a n) := by
  have hi := tone_int ha (peak_measurable a n) (peak_bound ha hn) 0 0
  have he : front a n = fun t => tone (peak a n) 0 0 (t + -center n) := by
    ext t; simp [front,tone,osc,sub_eq_add_neg]
  rw [he]
  exact hi.comp_add_right _

theorem row_continuous {a : ℝ} (ha : 0 < a) (n : ℕ) : Continuous (row a n) := by
  have hc : Continuous (fun y => Complex.Gamma (lineArg a y)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hs : ∀ m : ℕ, lineArg a x ≠ -↑m := by
      intro m h
      have hh := arg_real a x
      rw [h, Complex.neg_re,Complex.natCast_re] at hh
      linarith
    exact (Complex.differentiableAt_Gamma _ hs).continuousAt.comp
      (show Continuous (lineArg a) by unfold lineArg; fun_prop).continuousAt
  have hp : Continuous (fun x : ℝ => (mp a n).eval (π^2*x)) :=
    (mp a n).continuous.comp (by fun_prop)
  have hg : Continuous (fun x : ℝ => Complex.Gamma (lineArg a (zed (π^2*x) / 2))) :=
    hc.comp (by unfold zed; fun_prop)
  unfold row mIntegrand
  simp only [zero_shift,pollDensity]
  fun_prop

theorem front_inv (a : ℝ) (n : ℕ) (y : ℝ) :
    (∫ t, osc y t * front a n t) = osc y (center n) * amplitude a n y := by
  rw [← integral_add_right_eq_self _ (center n),amplitude,harmonics,← integral_const_mul]
  congr 1
  ext r
  rw [front,add_sub_cancel_right,tone,pow_zero,one_mul,← mul_assoc,osc,osc,osc,← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem front_tone_int {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 0 < n) (y : ℝ) :
    Integrable (fun t => osc y t * front a n t) := by
  apply (front_int ha hn).bdd_mul (c := 1) (by unfold osc; fun_prop)
  filter_upwards with t
  rw [osc,Complex.norm_exp_ofReal_mul_I]

/-- Exact two-wave inversion for the scaled polynomial times its Gamma density. -/
theorem two_waves {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 0 < n) (u : ℝ) :
    row a n u = coeffFT a n * (osc (2*π*u) (center n) * amplitude a n (2*π*u) +
      (-1:ℂ)^n * (osc (-(2*π*u)) (center n) * amplitude a n (-(2*π*u)))) := by
  have hft : Integrable (𝓕 (row a n)) := by
    rw [exact_transform ha,show explicitFT a n = _ from funext (split_row a hn)]
    exact ((front_int ha hn).add ((front_int ha hn).comp_neg.const_mul _)).const_mul _
  have h := congrFun ((row_continuous ha n).fourierInv_fourier_eq (row_integrable ha n) hft) u
  rw [← h,Real.fourierInv_eq',exact_transform ha]
  let y := 2*π*u
  have he : (fun t : ℝ => Complex.exp (↑(2*π*⟪t,u⟫)*Complex.I) • explicitFT a n t) =
      fun t => coeffFT a n * (osc y t * front a n t +
        (-1:ℂ)^n * (osc (-y) (-t) * front a n (-t))) := by
    ext t
    rw [split_row a hn,Real.inner_apply,smul_eq_mul,osc,osc,neg_mul_neg,
      show 2*π*(t*u) = t*y by unfold y;ring]
    ring
  rw [he,integral_const_mul,integral_add (front_tone_int ha hn y)
    ((front_tone_int ha hn (-y)).comp_neg.const_mul _),integral_const_mul,
    integral_neg_eq_self (fun t => osc (-y) t * front a n t),front_inv,front_inv]

end Comparison

end
end

/-! ## Local -/
section


noncomputable section
open Filter Topology MeasureTheory Polynomial
open scoped Real
namespace Comparison

def freq (x : ℝ) := zed x / 2
def waveTerm (a : ℝ) (n : ℕ) (y : ℝ) :=
  osc y (center n) * amplitude a n y

theorem row_real (a : ℝ) (n : ℕ) (x : ℝ) :
    row a n (x/π^2) =
      ↑((mp a n).eval x * ‖Complex.Gamma (lineArg a (freq x))‖^2 : ℝ) := by
  rw [row,mIntegrand,mul_div_cancel₀ _ (by positivity : π^2 ≠ 0),
    zero_shift,pollDensity,one_mul,Complex.ofReal_mul]
  rfl

/-- Exact identity on the real axis, at the normalization of the paper
after changing variables back to x. -/
theorem normalized_waves {a C : ℝ} (ha : 0 < a) (hC : 0 < C) {n : ℕ}
    (hn : 0 < n) (x : ℝ) :
    (↑(Real.sqrt n * (orth a C n).eval x * Real.sqrt (pollDensity a C x)) : ℂ) =
      (-Complex.I)^n * (↑(waveSize a C n / ‖Complex.Gamma (lineArg a (freq x))‖) : ℂ) *
      (waveTerm a n (freq x) + (-1:ℂ)^n * waveTerm a n (-(freq x))) := by
  let g := ‖Complex.Gamma (lineArg a (freq x))‖
  have hg : 0 < g := norm_pos_iff.mpr
    (Complex.Gamma_ne_zero_of_re_pos (by rw [arg_real]; exact ha))
  have hp := mpNorm_pos ha hC n
  have hh := two_waves ha hn (x/π^2)
  rw [row_real,show 2*π*(x/π^2)=freq x by unfold freq zed scale; field_simp; ring] at hh
  have hv : Real.sqrt (pollDensity a C x) = Real.sqrt C * g := by
    rw [pollDensity,Real.sqrt_mul hC.le,Real.sqrt_sq (norm_nonneg _)]
    rfl
  rw [hv,orth,eval_smul,smul_eq_mul]
  calc
    _ = (↑(Real.sqrt n * Real.sqrt C / Real.sqrt (mpNorm a C n) / g) : ℂ) *
        ↑((mp a n).eval x * g^2 : ℝ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      field_simp
    _ = _ := by
      unfold g
      rw [hh]
      unfold coeffFT waveSize waveTerm
      simp only [Complex.ofReal_mul,Complex.ofReal_div]
      ring

theorem normalized_limit {ρ : ℝ} (hρ : -1 < ρ) :
    let a := refA ρ
    let C := refC ρ
    (∀ n : ℕ, 0 < n → ∀ x : ℝ,
      (↑(Real.sqrt n * (refFamily ρ n).eval x * Real.sqrt (refWeight ρ x)) : ℂ) =
      (-Complex.I)^n * (↑(waveSize a C n / ‖Complex.Gamma (lineArg a (freq x))‖) : ℂ) *
      (waveTerm a n (freq x) + (-1:ℂ)^n * waveTerm a n (-(freq x)))) ∧
    Tendsto (waveSize a C) atTop (𝓝 (1/π)) ∧
    ∀ k : ℕ, TendstoUniformly (fun n => iteratedDeriv k (amplitude a n))
      (iteratedDeriv k (fun y => Complex.Gamma (lineArg a (-y)))) atTop := by
  have ha : 0 < refA ρ := by unfold refA; linarith
  have hC : 0 < refC ρ := by unfold refC; positivity
  exact ⟨fun _ hn => normalized_waves ha hC hn, size_limit ha hC, amplitude_converges ha⟩

end Comparison

end
end

/-! ## Oscillation -/
section


/- A fixed-amplitude Fourier term with arbitrary parity and a dominated
pointwise remainder suffice for the local limits needed in the reduction. -/
noncomputable section
open Filter Topology MeasureTheory Set
open OMA.S_mo_423365_c2

namespace Comparison

def wave (w : ℝ) (D : ℝ → ℂ) (x : ℝ) :=
  Real.fourierChar (-(x*w)) • D x

theorem wave_integrable {D : ℝ → ℂ} (hD : Integrable D) (w : ℝ) :
    Integrable (wave w D) := by
  have h : Continuous (fun x : ℝ => Real.fourierChar (-(x*w))) :=
    Real.continuous_fourierChar.comp (by fun_prop)
  apply Integrable.mono' hD.norm (h.aestronglyMeasurable.fun_smul hD.1)
  exact Eventually.of_forall fun x => le_of_eq (Circle.norm_smul _ _)

theorem vanish {ω : ℕ → ℝ} (hw : Tendsto ω atTop atTop)
    {D : ℝ → ℂ} (hD : Integrable D) (R : ℕ) :
    Tendsto (fun n : ℕ => (-1 : ℝ)^n *
      ∫ x in box R, (wave (ω n) D x).re) atTop (𝓝 0) := by
  have hr : Tendsto (fun n : ℕ => ∫ x in box R, wave (ω n) D x) atTop (𝓝 0) := by
    have ht := (Real.tendsto_integral_exp_smul_cocompact ((box R).indicator D)).comp
      (hw.mono_right atTop_le_cocompact)
    apply ht.congr'
    filter_upwards with n
    rw [← integral_indicator (show MeasurableSet (box R) from measurableSet_Icc)]
    unfold wave
    rw [Set.indicator_smul]
    rfl
  have hs : Tendsto (fun n : ℕ => ∫ x in box R, (wave (ω n) D x).re) atTop (𝓝 0) := by
    have ht := (Complex.continuous_re.tendsto 0).comp hr
    apply ht.congr'
    filter_upwards with n
    exact (integral_re ((wave_integrable hD (ω n)).integrableOn (s := box R))).symm
  rw [tendsto_zero_iff_norm_tendsto_zero] at hs ⊢
  simpa only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] using hs

def residual (F : ℕ → ℝ → ℝ) (ω : ℕ → ℝ) (U : ℝ → ℝ) (D : ℝ → ℂ)
    (n : ℕ) (x : ℝ) :=
  (n : ℝ) * F n x - (U x + (-1 : ℝ)^n * (wave (ω n) D x).re)

def oscillatory (F : ℕ → ℝ → ℝ) (L : ℝ) : Prop :=
  ∃ (ω : ℕ → ℝ) (U : ℝ → ℝ) (D : ℝ → ℂ),
    Tendsto ω atTop atTop ∧ Integrable U ∧ (∫ x, U x) = L ∧ Integrable D ∧
    (∀ᵐ x, Tendsto (fun n => residual F ω U D n x) atTop (𝓝 0)) ∧
    ∀ R : ℕ, ∃ B : ℝ → ℝ, IntegrableOn B (box R) ∧
      ∀ᶠ n in atTop, AEStronglyMeasurable (residual F ω U D n) (volume.restrict (box R)) ∧
        (∀ᵐ x ∂volume.restrict (box R), ‖residual F ω U D n x‖ ≤ B x)

theorem oscillatory_local {F : ℕ → ℝ → ℝ} {L : ℝ} (h : oscillatory F L) :
    localLimit F L := by
  obtain ⟨ω,U,D,hw,hu,rfl,hd,hr,hb⟩ := h
  refine ⟨fun R => ∫ x in box R, U x, ?_, ?_⟩
  · intro R
    obtain ⟨B,hB,hbound⟩ := hb R
    have he : Tendsto (fun n => ∫ x in box R, residual F ω U D n x) atTop (𝓝 0) := by
      have hlim := tendsto_integral_filter_of_dominated_convergence
        (F := residual F ω U D) (f := fun _ => (0 : ℝ)) B
        (hbound.mono (fun _ hn => hn.1)) (hbound.mono (fun _ hn => hn.2)) hB
        (ae_restrict_of_ae hr)
      simpa only [integral_zero] using hlim
    have hs := he.add ((tendsto_const_nhds (x := ∫ x in box R, U x)).add (vanish hw hd R))
    rw [zero_add,add_zero] at hs
    apply hs.congr'
    filter_upwards [hbound] with n hn
    have hwave : Integrable (fun x => (wave (ω n) D x).re) (volume.restrict (box R)) :=
      (wave_integrable hd (ω n)).integrableOn.re
    have hres := Integrable.mono' hB hn.1 hn.2
    have heq : (fun x => (n:ℝ) * F n x) = fun x =>
        residual F ω U D n x + (U x + (-1:ℝ)^n * (wave (ω n) D x).re) := by
      ext x; unfold residual; ring
    unfold localMass
    rw [← integral_const_mul (n:ℝ), heq, integral_add hres
      (show Integrable (fun x => U x + (-1:ℝ)^n * (wave (ω n) D x).re) (volume.restrict (box R)) from hu.integrableOn.add (hwave.const_mul ((-1:ℝ)^n))),
      integral_add hu.integrableOn (hwave.const_mul ((-1:ℝ)^n)), integral_const_mul]
  · have hm : Monotone box := by
      intro i j hij
      exact Icc_subset_Icc (neg_le_neg (by exact_mod_cast hij)) (by exact_mod_cast hij)
    have hs : (⋃ n : ℕ, box n) = univ := by
      apply eq_univ_of_forall
      intro x
      obtain ⟨n,hn⟩ := exists_nat_gt |x|
      exact mem_iUnion.mpr ⟨n,abs_le.mp hn.le⟩
    have ht := tendsto_setIntegral_of_monotone (s := box) (fun _ => measurableSet_Icc) hm
      (hu.integrableOn)
    rw [hs, setIntegral_univ] at ht
    exact ht

/-- The only reference identity for a noncompact test is the exact
Cauchy integral, with beta integral and limits handled in Lean. -/
def ReferenceWave (ρ : ℝ) (v : ℝ → ℝ) (q : Family) (up : Bool) :=
  ∃ (k : ℝ → ℝ) (δ : ℕ → ℝ) (L : ℝ),
    (∀ n, Integrable (probe v k q n)) ∧ oscillatory (probe v k q) L ∧
    (∀ n, (∫ x, probe v k q n x) = L * betaProbe (1+ρ) n) ∧
    Tendsto δ atTop (𝓝 0) ∧ (∀ᶠ R in atTop, majorant ρ v k up R (δ R))

def PacketWave (ρ : ℝ) (v : ℝ → ℝ) (q : Family) (up : Bool) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (b : ℕ → Packet) (E V : ℝ),
    E + V < c + ε ∧
    (∀ᶠ n in atTop, aligned n up (b n) ∧
      Integrable (changeDensity ρ v up (mix q (b n)))) ∧
    Tendsto (fun n : ℕ => (n : ℝ) * (mass (b n) - 1)) atTop (𝓝 E) ∧
    oscillatory (fun n => changeDensity ρ v up (mix q (b n))) V

theorem ref_imp {ρ : ℝ} {v : ℝ → ℝ} {q : Family} {up : Bool}
    (h : ReferenceWave ρ v q up) : CauchyTest ρ v q up := by
  obtain ⟨k,δ,L,hi,hg,he,hd,hm⟩ := h
  exact ⟨k,δ,L,hi,oscillatory_local hg,he,hd,hm⟩

theorem pack_imp {ρ c : ℝ} {v : ℝ → ℝ} {q : Family} {up : Bool}
    (h : PacketWave ρ v q up c) : LocalPackets ρ v q up c := by
  intro ε hε
  obtain ⟨b,E,V,hEV,ha,he,hf⟩ := h ε hε
  exact ⟨b,E,V,hEV,ha,he,oscillatory_local hf⟩

def WaveInput : Prop :=
  ∀ ρ : ℝ, -1 < ρ → ∃ (v : ℝ → ℝ) (q : Family) (c : ℝ), graded q ∧ ON v q ∧
    (∀ x, 0 ≤ v x) ∧ (∀ n : ℕ, 0 < n → recurrenceCoefficient q n = model ρ n) ∧
    ReferenceWave ρ v q false ∧ ReferenceWave ρ v q true ∧
    PacketWave ρ v q false c ∧ PacketWave ρ v q true (-c)

/-- The exact unmodified target as a consequence of a comparison family,
an exact integral and local asymptotics. The premise is proved on paper. -/
theorem wave_reduction (h : WaveInput) : ∀ (ρ : ℝ), -1 < ρ → ∀ (p : ℕ → Polynomial ℝ),
    IsNormalizedFamily ρ p →
    Tendsto (correction p) atTop (nhds (Real.pi * ρ / 8)) := by
  apply reference_reduction
  intro ρ hρ
  obtain ⟨v,q,c,hq,ho,hv,hm,tl,tr,hl,hr⟩ := h ρ hρ
  exact ⟨v,q,c,hq,ho,hv,hm,ref_imp tl,ref_imp tr,pack_imp hl,pack_imp hr⟩

end Comparison

end
end

/-! ## LogCell -/
section

noncomputable section
open Set
namespace Comparison

def LF (y x : ℝ) := Real.log (x^2+y^2)
def LG (y x : ℝ) := 2*x/(x^2+y^2)
def LH (y x : ℝ) := 2*(y^2-x^2)/(x^2+y^2)^2
def LJ (y x : ℝ) := 4*x*(x^2-3*y^2)/(x^2+y^2)^3

theorem dF {y : ℝ} (hy : 0 < y) (x : ℝ) : HasDerivAt (LF y) (LG y x) x := by
  have hd : HasDerivAt (fun z : ℝ => z^2+y^2) (2*x) x := by
    simpa using ((hasDerivAt_id' x).pow 2).add_const (y^2)
  exact hd.log (by positivity)

theorem dG {y : ℝ} (hy : 0 < y) (x : ℝ) : HasDerivAt (LG y) (LH y x) x := by
  have hd : HasDerivAt (fun z : ℝ => z^2+y^2) (2*x) x := by
    simpa using ((hasDerivAt_id' x).pow 2).add_const (y^2)
  convert! ((hasDerivAt_id' x).const_mul 2).div hd (by positivity) using 1
  unfold LH
  ring

theorem dH {y : ℝ} (hy : 0 < y) (x : ℝ) : HasDerivAt (LH y) (LJ y x) x := by
  have hd : HasDerivAt (fun z : ℝ => z^2+y^2) (2*x) x := by
    simpa using ((hasDerivAt_id' x).pow 2).add_const (y^2)
  have he : HasDerivAt (fun z : ℝ => 2*(y^2-z^2)) (-4*x) x := by
    convert! (((hasDerivAt_id' x).pow 2).const_sub (y^2)).const_mul 2 using 1
    simp; ring
  convert! he.div (hd.pow 2) (by simp; positivity) using 1
  unfold LJ
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply]
  field_simp
  ring

theorem lj_est {x k y : ℝ} (hy : 0 < y) (hk : 0 ≤ k) (hx : k ≤ x) :
    |LJ y x| ≤ 48/(k+y)^3 := by
  let D := x^2+y^2
  have hD : 0 < D := by unfold D; positivity
  have hx0 := hk.trans hx
  have ha : |x^2-3*y^2| ≤ 3*D := by unfold D; rw [abs_le]; constructor <;> nlinarith
  have hb : (k+y)^2 ≤ 2*D := by unfold D; nlinarith [sq_nonneg (x-y)]
  have hc : x*(k+y) ≤ 2*D := by unfold D; nlinarith [sq_nonneg (x-y)]
  unfold LJ
  rw [abs_div,abs_mul,abs_of_nonneg (show 0 ≤ 4*x by positivity),
    abs_of_pos (show 0 < (x^2+y^2)^3 by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = 4 * (x*(k+y)) * |x^2-3*y^2| * (k+y)^2 := by ring
    _ ≤ 4 * (2*D) * (3*D) * (2*D) := by gcongr
    _ = _ := by unfold D; ring

theorem cell_mvt (f g : ℝ → ℝ) (hg : ∀ x, HasDerivAt f (g x) x)
    {k r B : ℝ} (hr : 0 ≤ r) (hB : ∀ x, k ≤ x → x ≤ k+r → |g x| ≤ B) :
    |f (k+r)-f k| ≤ B*r := by
  have hi := (convex_Icc k (k+r)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := g) (C := B) (fun x _ => (hg x).hasDerivWithinAt)
    (fun x hx => by rw [Real.norm_eq_abs]; exact hB x hx.1 hx.2)
    (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
  simpa only [Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hr] using hi

theorem taylor_g {k r y : ℝ} (hk : 0 ≤ k) (hr : 0 ≤ r) (hy : 0 < y) :
    |LG y (k+r)-LG y k-r*LH y k| ≤ 48/(k+y)^3 * r^2 := by
  have h : ∀ x, HasDerivAt (fun z => LG y z - z*LH y k) (LH y x-LH y k) x := by
    intro x
    simpa using! (dG hy x).sub ((hasDerivAt_id' x).mul_const (LH y k))
  have hi := cell_mvt _ _ h (k := k) (B := 48/(k+y)^3*r) hr (by
    intro x hx hx'
    have hj := cell_mvt _ _ (dH hy) (k := k) (B := 48/(k+y)^3)
      (sub_nonneg.mpr hx) (fun _ hz _ => lj_est hy hk hz)
    rw [add_sub_cancel] at hj
    exact hj.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
  convert! hi using 1 <;> ring_nf

theorem taylor_f {k r y : ℝ} (hk : 0 ≤ k) (hr : 0 ≤ r) (hy : 0 < y) :
    |LF y (k+r)-LF y k-r*LG y k-r^2/2*LH y k| ≤ 48/(k+y)^3 * r^3 := by
  have h : ∀ x, HasDerivAt (fun z => LF y z - z*LG y k-(z-k)^2/2*LH y k)
      (LG y x-LG y k-(x-k)*LH y k) x := by
    intro x
    convert! ((dF hy x).sub ((hasDerivAt_id' x).mul_const (LG y k))).sub
      (((((hasDerivAt_id' x).sub_const k).pow 2).div_const 2).mul_const (LH y k)) using 1
    simp
  have hi := cell_mvt _ _ h (k := k) (B := 48/(k+y)^3*r^2) hr (by
    intro x hx hx'
    have hj := taylor_g hk (sub_nonneg.mpr hx) hy
    rw [add_sub_cancel] at hj
    exact hj.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)))
  convert! hi using 1 <;> ring_nf

def endCell (a y k : ℝ) := a*LF y k + (a^2-a)/2 * LG y k
def errCell (a : ℝ) := 48*(a^3+a+|(a^2-a)/2|)

theorem cell_approx {a k y : ℝ} (ha : 0 < a) (hk : 0 ≤ k) (hy : 0 < y) :
    |LF y (k+a)-LF y k-(endCell a y (k+1)-endCell a y k)| ≤ errCell a/(k+y)^3 := by
  let E := fun r => LF y (k+r)-LF y k-r*LG y k-r^2/2*LH y k
  let D := LG y (k+1)-LG y k-1*LH y k
  have he : LF y (k+a)-LF y k-(endCell a y (k+1)-endCell a y k) =
      E a - a*E 1 - ((a^2-a)/2)*D := by unfold E D endCell; ring
  rw [he]
  apply le_trans (abs_sub _ _)
  apply le_trans (add_le_add_left (abs_sub _ _) _)
  rw [abs_mul a,abs_of_pos ha,abs_mul]
  have h1 : |E a| ≤ 48/(k+y)^3 * a^3 := taylor_f hk ha.le hy
  have h2 : |E 1| ≤ 48/(k+y)^3 * 1^3 := taylor_f hk zero_le_one hy
  have h3 : |D| ≤ 48/(k+y)^3 * 1^2 := taylor_g hk zero_le_one hy
  apply le_trans (add_le_add (add_le_add h1 (mul_le_mul_of_nonneg_left h2 ha.le))
    (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)))
  exact le_of_eq (by unfold errCell; ring)

theorem cube_tel {x : ℝ} (hx : 1 ≤ x) :
    1/x^3 ≤ 4*(1/x^2-1/(x+1)^2) := by
  have h : 0 < x := by linarith
  field_simp
  nlinarith

theorem sum_approx {a y : ℝ} (ha : 0 < a) (hy : 1 ≤ y) (N : ℕ) :
    |(∑ j ∈ Finset.range N, LF y (j+a)) - (∑ j ∈ Finset.range N, LF y (j:ℝ)) -
      (endCell a y N-endCell a y 0)| ≤ 4 * errCell a / y^2 := by
  have hp : 0 < y := by linarith
  have he : 0 ≤ errCell a := by unfold errCell; positivity
  let V := fun j : ℕ => 1/((j:ℝ)+y)^2
  have hs (j : ℕ) : |LF y (j+a)-LF y j-(endCell a y (j+1:ℕ)-endCell a y j)| ≤
      4 * errCell a * (V j - V (j+1)) := by
    simp only [V,Nat.cast_succ,show (j:ℝ)+1+y=(j:ℝ)+y+1 by ring]
    apply le_trans (cell_approx ha (Nat.cast_nonneg _) hp)
    have hh := mul_le_mul_of_nonneg_left (cube_tel (by linarith : 1 ≤ (j:ℝ)+y)) he
    simp only [div_eq_mul_inv] at hh ⊢; linarith
  have h := Finset.sum_le_sum (s := Finset.range N) (fun j _ => hs j)
  have h' := (Finset.abs_sum_le_sum_abs _ _).trans h
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,
    Finset.sum_range_sub (fun j : ℕ => endCell a y j),Nat.cast_zero,← Finset.mul_sum,
    Finset.sum_range_sub'] at h'
  apply h'.trans
  have hv : 0 ≤ V N := by unfold V; positivity
  rw [show V 0 = 1/y^2 by simp [V]]
  simp only [div_eq_mul_inv]; linarith [mul_nonneg he hv]

end Comparison

end
end

/-! ## GammaRatio -/
section


noncomputable section
open Filter Topology Finset
namespace Comparison

def gaussLog (a y : ℝ) (n : ℕ) := Real.log (‖Complex.GammaSeq (lineArg a y) n‖^2)
def lineLog (a y : ℝ) := Real.log (‖Complex.Gamma (lineArg a y)‖^2)

theorem log_gauss_eq {a : ℝ} (ha : 0 < a) (y : ℝ) {n : ℕ} (hn : 0 < n) :
    gaussLog a y n = 2*a*Real.log n + 2*Real.log n.factorial -
      ∑ j ∈ range (n+1), LF y (j+a) := by
  have hz (j : ℕ) : lineArg a y + j ≠ 0 := by
    intro h
    have h1 := congrArg Complex.re h
    rw [Complex.add_re,arg_real,Complex.natCast_re,Complex.zero_re] at h1
    linarith
  have hne (j : ℕ) (_ : j ∈ range (n+1)) : ‖lineArg a y + j‖ ≠ 0 := norm_ne_zero_iff.mpr (hz j)
  have he (j : ℕ) : LF y (j+a) = 2 * Real.log ‖lineArg a y + j‖ := by
    rw [LF,show (j+a)^2+y^2 = ‖lineArg a y + j‖^2 by
      rw [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,arg_real,Complex.natCast_re,
        show (lineArg a y+j).im = y by simp [lineArg]];ring,Real.log_pow]
    norm_num
  rw [gaussLog,Real.log_pow,Complex.GammaSeq,norm_div,norm_mul,
    Complex.norm_natCast_cpow_of_pos hn, arg_real,Complex.norm_natCast,Complex.norm_prod,
    Real.log_div (by positivity) (prod_ne_zero_iff.mpr hne),
    Real.log_mul (by positivity) (by positivity),Real.log_rpow (by positivity),Real.log_prod hne]
  simp only [he, ← mul_sum, Nat.cast_ofNat]
  ring

def drift (a y : ℝ) (n : ℕ) := endCell a y (n+1:ℕ) - 2*a*Real.log n

theorem drift_zero (a y : ℝ) :
    Tendsto (drift a y) atTop (𝓝 0) := by
  have hi : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hD := (((hi.const_add 1).pow 2).add ((hi.const_mul y).pow 2))
  norm_num at hD
  have hlog := (hD.log one_ne_zero).const_mul a
  have hG := ((((hi.const_add 1).mul hi).const_mul 2).div hD one_ne_zero).const_mul ((a^2-a)/2)
  have h := hlog.add hG
  simp only [Real.log_one,mul_zero,zero_div,add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hp : 0 < (n:ℝ) := by positivity
  have he : (1+(n:ℝ)⁻¹)^2+(y*(n:ℝ)⁻¹)^2 = (((n:ℝ)+1)^2+y^2)/(n:ℝ)^2 := by
    field_simp
  dsimp only [Pi.div_apply,drift,endCell,LG,LF]
  rw [Nat.cast_succ,he, Real.log_div (by positivity) (by positivity), Real.log_pow]
  push_cast
  field_simp
  ring

theorem line_log_limit {a : ℝ} (ha : 0 < a) (y : ℝ) :
    Tendsto (fun n => gaussLog a y n + drift a y n - endCell a y 0)
      atTop (𝓝 (lineLog a y - 2*a*Real.log y)) := by
  have hn := Complex.Gamma_ne_zero_of_re_pos (show 0 < (lineArg a y).re by rwa [arg_real])
  have hh := ((((Complex.GammaSeq_tendsto_Gamma (lineArg a y)).norm.pow 2).log
    (by positivity)).add (drift_zero a y)).sub (tendsto_const_nhds (x := endCell a y 0))
  rw [add_zero] at hh
  rw [show endCell a y 0 = 2*a*Real.log y by
    unfold endCell LF LG; simp [Real.log_pow];ring] at hh ⊢
  exact hh

/-- Uniform explicit relative Stirling estimate, with no asymptotic
hypothesis, for two vertical lines in the right half-plane. -/
theorem vertical_log_ratio {a b y : ℝ} (ha : 0 < a) (hb : 0 < b) (hy : 1 ≤ y) :
    |lineLog a y - lineLog b y - 2*(a-b)*Real.log y| ≤
      (4*errCell a+4*errCell b)/y^2 := by
  have h := ((line_log_limit ha y).sub (line_log_limit hb y)).abs
  rw [show lineLog a y - 2*a*Real.log y - (lineLog b y - 2*b*Real.log y) =
      lineLog a y - lineLog b y - 2*(a-b)*Real.log y by ring] at h
  apply le_of_tendsto h
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hu := abs_le.mp (sum_approx ha hy (n+1))
  have hv := abs_le.mp (sum_approx hb hy (n+1))
  dsimp only [drift]
  rw [log_gauss_eq ha y hn, log_gauss_eq hb y hn]
  rw [abs_le,add_div]
  constructor <;> linarith only [hu.1,hu.2,hv.1,hv.2]

end Comparison

end
end

/-! ## Multiplier -/
section


noncomputable section
open Filter Topology MeasureTheory
open scoped Real ComplexConjugate
open OMA.S_mo_423365_c2
namespace Comparison

theorem half_gamma (y : ℝ) : ‖Complex.Gamma (lineArg (1/2) y)‖^2 = π / Real.cosh (π*y) := by
  apply Complex.ofReal_injective
  rw [Complex.sq_norm, ← Complex.mul_conj, ← conjugate_gamma,
    show lineArg (1/2) (-y) = 1-lineArg (1/2) y by unfold lineArg; push_cast; ring,
    Complex.Gamma_mul_Gamma_one_sub,
    show (π:ℂ)*lineArg (1/2) y = (π:ℂ)/2 + ((π:ℂ)*y)*Complex.I by
      unfold lineArg; push_cast; ring,
    Complex.sin_add,Complex.sin_pi_div_two,Complex.cos_pi_div_two,one_mul,zero_mul,
    add_zero,Complex.cos_mul_I,Complex.ofReal_div,Complex.ofReal_cosh,Complex.ofReal_mul]

theorem half_log {y : ℝ} (hy : 1 ≤ y) :
    |Real.log (2*π) - π*y - lineLog (1/2) y| ≤ 1/y^2 := by
  have hp : 0 < y := by linarith
  have hc := Real.cosh_pos (π*y)
  have h : Real.log (2*π) - π*y - lineLog (1/2) y =
      Real.log (1+Real.exp (-(π*y+π*y))) := by
    rw [lineLog,half_gamma,Real.log_div Real.pi_pos.ne' hc.ne',
      Real.log_mul (by norm_num : (2:ℝ)≠0) Real.pi_pos.ne']
    have he : 1+Real.exp (-(π*y+π*y)) = 2 * Real.cosh (π*y) * Real.exp (-(π*y)) := by
      rw [Real.cosh_eq, neg_add,Real.exp_add,Real.exp_neg]
      field_simp
    rw [he, Real.log_mul (by positivity) (by positivity),Real.log_exp,
      Real.log_mul (by norm_num) hc.ne']
    ring
  rw [h,abs_of_nonneg (Real.log_nonneg (by linarith [Real.exp_pos (-(π*y+π*y))]))]
  apply le_trans (Real.log_le_sub_one_of_pos (by positivity))
  rw [add_sub_cancel_left, Real.exp_neg,Real.exp_add,← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  have h1 : y ≤ Real.exp (π*y) := by
    nlinarith [Real.pi_gt_three,Real.add_one_le_exp (π*y)]
  nlinarith

def gauge (ρ : ℝ) := 1 + (4*errCell (refA ρ) + 4*errCell (1/2))
def argY (x : ℝ) := zed |x| / 2

theorem gauge_positive {ρ : ℝ} (hρ : -1 < ρ) : 0 < gauge ρ := by
  have ha : 0 < refA ρ := by unfold refA; linarith
  unfold gauge errCell
  positivity

theorem ref_at (ρ x : ℝ) : refWeight ρ x =
    refC ρ * ‖Complex.Gamma (lineArg (refA ρ) (argY x))‖^2 := by
  have he : refWeight ρ x = refWeight ρ |x| := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h]; exact (density_even _ _ _).symm
  exact he

theorem weight_scale (ρ x : ℝ) :
    weight ρ x = (π/2)^ρ * (argY x)^ρ * Real.exp (-(π*argY x)) := by
  have he : |x| = π/2 * argY x := by unfold argY zed scale; field_simp; ring
  have hp : 0 ≤ argY x := by unfold argY zed scale; positivity
  change |x|^ρ * Real.exp (-2*|x|) = _
  rw [he, Real.mul_rpow (by positivity) hp,show -2*(π/2*argY x)=-(π*argY x) by ring]

theorem ref_positive {ρ : ℝ} (hρ : -1 < ρ) (x : ℝ) : 0 < refWeight ρ x := by
  have ha : 0 < refA ρ := by unfold refA; linarith
  have hg := Complex.Gamma_ne_zero_of_re_pos
    (show 0 < (lineArg (refA ρ) (argY x)).re by rwa [arg_real])
  rw [ref_at,refC]
  positivity

theorem log_weight {ρ x : ℝ} (hρ : -1 < ρ) (hy : 1 ≤ argY x) :
    |Real.log (weight ρ x / refWeight ρ x)| ≤ gauge ρ / (argY x)^2 := by
  have ha : 0 < refA ρ := by unfold refA; linarith
  have hp : 0 < argY x := by linarith
  have hg := Complex.Gamma_ne_zero_of_re_pos
    (show 0 < (lineArg (refA ρ) (argY x)).re by rwa [arg_real])
  have hh : Real.log (weight ρ x / refWeight ρ x) =
      (Real.log (2*π) - π*argY x - lineLog (1/2) (argY x)) -
      (lineLog (refA ρ) (argY x) - lineLog (1/2) (argY x) -
       2*(refA ρ-1/2)*Real.log (argY x)) := by
    rw [weight_scale,ref_at,refC,Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_exp,Real.log_rpow hp,Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity)]
    unfold lineLog refA
    ring
  rw [hh,gauge,add_div]
  exact (abs_sub _ _).trans (add_le_add (half_log hy) (vertical_log_ratio ha (by norm_num) hy))

theorem multiplier_decay {ρ x : ℝ} (hρ : -1 < ρ) (hy : 1 ≤ argY x)
    (hb : gauge ρ ≤ (argY x)^2) :
    |weight ρ x / refWeight ρ x - 1| ≤ 2*gauge ρ / (argY x)^2 ∧
    |refWeight ρ x / weight ρ x - 1| ≤ 2*gauge ρ / (argY x)^2 := by
  have hp : 0 < argY x := by linarith
  have hv := ref_positive hρ x
  have hw : 0 < weight ρ x := by rw [weight_scale]; positivity
  have hh (u : ℝ) (hu : 0 < u) (h : |Real.log u| ≤ gauge ρ / (argY x)^2) :
      |u-1| ≤ 2*gauge ρ / (argY x)^2 := by
    have hr := Real.abs_exp_sub_one_le (h.trans ((div_le_one (by positivity)).mpr hb))
    rw [Real.exp_log hu] at hr
    rw [mul_div_assoc]
    exact hr.trans (mul_le_mul_of_nonneg_left h (by norm_num))
  refine ⟨hh _ (by positivity) (log_weight hρ hy),hh _ (by positivity) ?_⟩
  rw [← inv_div,Real.log_inv,abs_neg]
  exact log_weight hρ hy

end Comparison

end
end

/-! ## Energy -/
section

noncomputable section
open MeasureTheory Polynomial Finset
namespace Comparison

/-- Duality with a single finite polynomial gives a Bessel estimate. The
function m is the multiplier on q_n and H majorizes the squared norm density. -/
theorem finite_bessel {v m H : ℝ → ℝ} {q : Family} (ho : ON v q)
    (hv : ∀ x, 0 ≤ v x) (n : ℕ) (hH : Integrable H)
    (hi : ∀ i, Integrable (pair (fun x => m x * v x) (q i) (q n)))
    (hh : ∀ x, (m x)^2 * pair v (q n) (q n) x ≤ H x) (s : Finset ℕ) :
    ∑ i ∈ s, (∫ x, pair (fun x => m x * v x) (q i) (q n) x)^2 ≤ ∫ x, H x := by
  let b : Packet := ⟨s, fun i => ∫ x, pair (fun x => m x * v x) (q i) (q n) x⟩
  obtain ⟨hp,he⟩ := integrate_mix b (q n) (v := fun x => m x * v x) (fun i _ => hi i)
  obtain ⟨hf,hg⟩ := parseval ho b
  have hb : (∫ x, pair (fun x => m x * v x) (mix q b) (q n) x) = mass b := by
    rw [he]; exact Finset.sum_congr rfl fun i _ => (sq (b.amp i)).symm
  have hmono : (fun x => 2 * pair (fun x => m x * v x) (mix q b) (q n) x) ≤
      fun x => pair v (mix q b) (mix q b) x + H x := by
    intro x
    have ht := hh x
    unfold pair at ht ⊢
    nlinarith [mul_nonneg (sq_nonneg ((mix q b).eval x - m x * (q n).eval x)) (hv x)]
  have hz := integral_mono (hp.const_mul 2) (hf.add hH) hmono
  simp only [Pi.add_apply] at hz
  rw [integral_add hf hH, integral_const_mul,hg,hb] at hz
  change mass b ≤ _
  linarith

theorem step_box {q : Family} {t : ℝ} (ht : 0 < t) (hq : graded q)
    (hs : ∀ n : ℕ, (step q (n+1))^2 = ((n:ℝ)+1)*((n:ℝ)+t)) (n : ℕ) :
    (n:ℝ) ≤ step q (n+1) ∧ step q (n+1) ≤ (n:ℝ)+1+t := by
  have hp := step_pos hq n
  have ht' := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) ht.le
  constructor <;> nlinarith [hs n]

theorem energy_step {s t j A B u v d : ℝ} (hs : 1 ≤ s) (ht : 0 < t)
    (ha : j ≤ A ∧ A ≤ j+1+t) (hb : j+1 ≤ B ∧ B ≤ j+1+1+t)
    (hd : d = A*u+B*v) :
    s*((j+2)*v^2 - j*u^2) ≤ d^2 + (2*t+5)*((s*u)^2+(s*v)^2) := by
  have hp : 0 ≤ s := by linarith
  have hc : (B-A)*(u*v) ≤ (t+2)*((u^2+v^2)/2) := by
    calc
      _ ≤ |B-A| * |u*v| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ _ := by
        apply mul_le_mul (abs_le.mpr ⟨by linarith [ha.2,hb.1], by linarith [ha.1,hb.2]⟩)
        · exact abs_le.mpr ⟨by nlinarith [sq_nonneg (u+v)], by nlinarith [sq_nonneg (u-v)]⟩
        · exact abs_nonneg _
        · linarith
  have hr : (j+2)*v^2-j*u^2 ≤ d*(v-u)+(2*t+4)*(u^2+v^2) := by
    rw [hd]
    nlinarith [mul_le_mul_of_nonneg_right ha.2 (sq_nonneg u),
      mul_le_mul_of_nonneg_right hb.1 (sq_nonneg v),
      mul_nonneg ht.le (sq_nonneg u), mul_nonneg ht.le (sq_nonneg v)]
  have hw := mul_le_mul_of_nonneg_left hr hp
  have hk := mul_le_mul_of_nonneg_right (show s ≤ s^2 by nlinarith)
    (show 0 ≤ (2*t+4)*(u^2+v^2) by positivity)
  nlinarith [sq_nonneg (d-s*v),sq_nonneg (d+s*u)]

theorem shift_sum {f : ℕ → ℝ} {I : ℝ} (_hf : ∀ i, 0 ≤ f i)
    (hb : ∀ s : Finset ℕ, ∑ i ∈ s, f i ≤ I) (n k : ℕ) :
    (∑ j ∈ range n, f (j+k)) ≤ I := by
  have hinj : Set.InjOn (fun j : ℕ => j+k) (range n) := by
    intro i _ j _ h; dsimp at h; omega
  simpa only [sum_image hinj] using hb ((range n).image (fun j => j+k))

theorem energy_bound {u d : ℕ → ℝ} {s t I : ℝ} {q : Family} (ht : 0 < t) (hs : 1 ≤ s)
    (hq : graded q) (hw : ∀ n : ℕ, (step q (n+1))^2 = ((n:ℝ)+1)*((n:ℝ)+t))
    (hd : ∀ j : ℕ, d (j+1) = step q (j+1)*u j + step q (j+2)*u (j+2))
    (hu : ∀ r : Finset ℕ, ∑ i ∈ r, (s*u i)^2 ≤ I)
    (hd' : ∀ r : Finset ℕ, ∑ i ∈ r, d i ^ 2 ≤ I) (n : ℕ) :
    s*(n:ℝ)*u n^2 ≤ (4*t+12)*I := by
  let flow := fun i : ℕ => s*((i:ℝ)*u i^2+((i:ℝ)+1)*u (i+1)^2)
  have hone : flow 0 ≤ I := by
    have h := hu {1}
    simp only [sum_singleton] at h
    simp only [flow,Nat.cast_zero,zero_mul,zero_add,one_mul]
    nlinarith [mul_le_mul_of_nonneg_right (show s ≤ s^2 by nlinarith) (sq_nonneg (u 1))]
  have hstep (i : ℕ) : flow (i+1) - flow i ≤
      d (i+1)^2 + (2*t+5)*((s*u i)^2+(s*u (i+2))^2) := by
    have hh := step_box ht hq hw (i+1)
    rw [Nat.cast_succ] at hh
    apply le_trans _ (energy_step hs ht (step_box ht hq hw i) hh (hd i))
    simp only [flow,Nat.cast_succ]
    exact le_of_eq (by ring)
  have hsum := sum_le_sum (s := range n) (fun i _ => hstep i)
  rw [sum_range_sub, sum_add_distrib, ← mul_sum, sum_add_distrib] at hsum
  have hu0 := hu (range n)
  have hu2 := shift_sum (f := fun i => (s*u i)^2) (fun _ => sq_nonneg _) hu n 2
  have hd1 := shift_sum (f := fun i => d i^2) (fun _ => sq_nonneg _) hd' n 1
  have htotal := mul_le_mul_of_nonneg_left (add_le_add hu0 hu2) (show 0 ≤ 2*t+5 by positivity)
  have hlast : s*(n:ℝ)*u n^2 ≤ flow n := by
    dsimp only [flow]
    have hs' : 0 < s := by linarith
    nlinarith [show 0 ≤ s*((n:ℝ)+1)*(u (n+1))^2 by positivity]
  linarith

end Comparison

end
end

/-! ## Tight -/
section

noncomputable section
open MeasureTheory Polynomial Finset Filter Topology
open scoped Real
namespace Comparison

theorem resolvent_bessel {q : Family} {v : ℝ → ℝ} {s : ℝ}
    (ho : ON v q) (hv : ∀ x, 0 ≤ v x) (n : ℕ) (hs : 1 ≤ s)
    (r : ℝ → ℝ) (hc : Continuous r) (hr : ∀ x, (r x)^2 ≤ den s x) :
    let w := fun x => r x / den s x * v x
    (∀ i, Integrable (pair w (q i) (q n))) ∧
    ∀ b : Finset ℕ, ∑ i ∈ b, (∫ x, pair w (q i) (q n) x)^2 ≤ ∫ x, baseMass v q s n x := by
  intro w
  have hs' : 0 < s := by linarith
  have hh : Continuous (fun x => r x / den s x) :=
    hc.div (by unfold den zed; fun_prop) (fun x => (den_pos hs' x).ne')
  have hi (i) : Integrable (pair w (q i) (q n)) := by
    have he : pair w (q i) (q n) = fun x => r x / den s x * pair v (q i) (q n) x := by
      ext x; unfold pair w; ring
    rw [he]
    apply (ho i n).1.bdd_mul (c := 1) hh.aestronglyMeasurable
    filter_upwards with x
    have hp := den_pos hs' x
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hp, div_le_iff₀ hp, one_mul]
    have h1 : 1 ≤ den s x := by unfold den; nlinarith [sq_nonneg (zed x)]
    nlinarith [hr x,sq_abs (r x),abs_nonneg (r x)]
  refine ⟨hi,fun b => finite_bessel (m := fun x => r x / den s x) ho hv n
    (mass_int hs' ho n) hi ?_ b⟩
  intro x
  have hp := den_pos hs' x
  unfold baseMass
  field_simp
  exact mul_le_mul_of_nonneg_right (hr x) (mul_nonneg (mul_self_nonneg _) (hv x))

/-- A finite-degree bound at an arbitrary positive scale. Only a block of
Jacobi coefficients up to index n+2 and finite Bessel inequalities are used. -/
theorem large_scale {q : Family} {v : ℝ → ℝ} {s t : ℝ}
    (hq : graded q) (ho : ON v q) (hv : ∀ x, 0 ≤ v x)
    (hr : ∀ j, three q j) (ht : 0 < t) (hs : 1 ≤ s)
    (hw : ∀ j : ℕ, (step q (j+1))^2 = ((j:ℝ)+1)*((j:ℝ)+t)) (n : ℕ) :
    (n:ℝ)*(∫ x, baseMass v q s n x) ≤ (4*t+12)/s := by
  let w := fun x => 1 / den s x * v x
  let W := fun x => zed x / den s x * v x
  let u := fun i => ∫ x, pair w (q i) (q n) x
  let d := fun i => ∫ x, pair W (q i) (q n) x
  let I := ∫ x, baseMass v q s n x
  have hu := resolvent_bessel ho hv n hs (fun _ => 1) continuous_const
    (fun x => by unfold den; nlinarith [sq_nonneg (zed x)])
  have hd := resolvent_bessel ho hv n hs zed (by unfold zed; fun_prop)
    (fun x => le_add_of_nonneg_right (sq_nonneg _))
  have hsu := resolvent_bessel ho hv n hs (fun _ => s) continuous_const
    (fun x => le_add_of_nonneg_left (sq_nonneg _))
  have ha (r : Finset ℕ) : ∑ i ∈ r, (s*u i)^2 ≤ I := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl (fun i _ => ?_))) (hsu.2 r)
    unfold u
    rw [← integral_const_mul]
    congr 2
    ext x
    unfold pair w
    ring
  have he (j : ℕ) : d (j+1) = step q (j+1)*u j + step q (j+2)*u (j+2) := by
    have hh : pair W (q (j+1)) (q n) = fun x =>
        step q (j+1) * pair w (q j) (q n) x + step q (j+2) * pair w (q (j+2)) (q n) x := by
      ext x
      unfold pair w W
      have hj := hr (j+1) x
      rw [Nat.add_sub_cancel] at hj
      have hp := den_pos (by linarith : 0 < s) x
      field_simp
      linear_combination (q n).eval x * v x * hj
    unfold d u
    rw [hh,integral_add ((hu.1 j).const_mul _) ((hu.1 (j+2)).const_mul _),
      integral_const_mul,integral_const_mul]
  have hh := energy_bound ht hs hq hw he ha hd.2 n
  have hun : u n = I := by
    unfold u I
    congr 1
    ext x
    unfold baseMass pair w
    ring
  rw [hun] at hh
  have hsp : 0 < s := by linarith
  change (n:ℝ)*I ≤ _
  by_cases hp : 0 < I
  · rw [le_div_iff₀ hsp]
    apply le_of_mul_le_mul_right _ hp
    linarith
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp hp))
      (by positivity)

theorem reference_large {ρ s : ℝ} (hρ : -1 < ρ) (hs : 1 ≤ s) (n : ℕ) :
    (n:ℝ)*(∫ x, baseMass (refWeight ρ) (refFamily ρ) s n x) ≤ (4*(1+ρ)+12)/s := by
  obtain ⟨hq,ho,hv,he,hm⟩ := reference_family hρ
  exact large_scale hq ho hv (three_of_even hq ho he) (by linarith) hs (step_square hρ hm) n

end Comparison

end
end

/-! ## Global -/
section



noncomputable section
open Filter Topology MeasureTheory Polynomial Set
open OMA.S_mo_423365_c2
namespace Comparison

def radius (R : ℕ) := argY (R:ℝ)
def envelope (ρ s x : ℝ) := 16*gauge ρ / den s x

theorem radius_limit : Tendsto radius atTop atTop := by
  apply tendsto_atTop.2
  intro b
  have hs : 0 < scale := by unfold scale; positivity
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2*b/scale))] with n hn
  unfold radius argY zed
  rw [abs_of_nonneg (Nat.cast_nonneg n)]
  have hh := (div_le_iff₀ hs).mp hn
  linarith

theorem envelope_majorant {ρ : ℝ} (hρ : -1 < ρ) (up : Bool) (R : ℕ)
    (hs : 1 ≤ radius R) (hg : gauge ρ ≤ radius R ^2) :
    majorant ρ (refWeight ρ) (envelope ρ (radius R)) up R (16*gauge ρ / radius R ^2) := by
  have hp := gauge_positive hρ
  have ht : 0 < radius R := by linarith
  refine ⟨by positivity, ?_⟩
  intro x hx
  have hx' : (R:ℝ) ≤ |x| := le_of_not_gt fun h => hx (abs_le.mp h.le)
  have hs' : radius R ≤ argY x := by
    unfold radius argY zed scale
    rw [abs_of_nonneg (Nat.cast_nonneg R)]
    gcongr
  have hy := hs.trans hs'
  have hxy : 0 < argY x := by linarith
  have hd := den_pos ht x
  have hq : (zed x)^2 = 4*(argY x)^2 := by
    unfold argY zed
    rw [div_pow,mul_pow,mul_pow,sq_abs]
    ring
  have hl : radius R ^2 ≤ (argY x)^2 := by gcongr
  have hh : den (radius R) x ≤ 8*(argY x)^2 := by unfold den; rw [hq]; nlinarith
  have hw := ref_positive hρ x
  have hv : 0 < weight ρ x := by rw [weight_scale]; positivity
  have hk : 2*gauge ρ/(argY x)^2 ≤ envelope ρ (radius R) x := by
    rw [envelope,div_le_div_iff₀ (by positivity) hd]
    nlinarith [mul_le_mul_of_nonneg_left hh hp.le]
  refine ⟨div_nonneg (by positivity) hd.le, div_le_div_of_nonneg_left (by positivity)
    (by positivity) (le_add_of_nonneg_left (sq_nonneg _)), ?_⟩
  intro u
  let g := if up then refWeight ρ x / weight ρ x else weight ρ x / refWeight ρ x
  have hm := multiplier_decay hρ hy (hg.trans hl)
  have hgm : |g-1| ≤ envelope ρ (radius R) x := by
    cases up
    · exact hm.1.trans hk
    · exact hm.2.trans hk
  have he : changeDensity ρ (refWeight ρ) up u x = (g-1)*pair (refWeight ρ) u u x := by
    cases up <;> simp only [g,changeDensity,cost,dualCost,pair,Bool.false_eq_true,
      if_true,if_false] <;> field_simp
  have hu : 0 ≤ pair (refWeight ρ) u u x := mul_nonneg (mul_self_nonneg _) hw.le
  rw [he,abs_mul,abs_of_nonneg hu]
  exact mul_le_mul_of_nonneg_right hgm hu

def tailError (ρ s E : ℝ) :=
  2*(16*gauge ρ)*((4*(1+ρ)+12)/s) + 2*(16*gauge ρ/s^2)*E

/-- Uniform error on the complement of a box for any aligned packet, both
primal and dual. This uses neither a limiting local density nor a Gamma
asymptotic assumption. -/
theorem packet_tail {ρ : ℝ} (hρ : -1 < ρ) {up : Bool} {n : ℕ} {b : Packet}
    (ha : aligned n up b)
    (hi : Integrable (changeDensity ρ (refWeight ρ) up (mix (refFamily ρ) b)))
    {R : ℕ} (hs : 1 ≤ radius R) (hg : gauge ρ ≤ radius R ^2) :
    let F := changeDensity ρ (refWeight ρ) up (mix (refFamily ρ) b)
    |(n:ℝ) * (∫ x, F x) - (n:ℝ) * (∫ x in box R, F x)| ≤
      tailError ρ (radius R) ((n:ℝ)*(mass b-1)) := by
  dsimp only
  obtain ⟨_,ho,hv,_,_⟩ := reference_family hρ
  have hp := gauge_positive hρ
  have ht : 0 < radius R := by linarith
  let Q := probe (refWeight ρ) (envelope ρ (radius R)) (refFamily ρ) n
  have he : Q = fun x => 16*gauge ρ * baseMass (refWeight ρ) (refFamily ρ) (radius R) n x := by
    ext x; unfold Q probe envelope baseMass; ring
  have hq : Integrable Q := by rw [he]; exact (mass_int ht ho n).const_mul _
  have hnon : 0 ≤ ∫ x in box R, Q x := by
    apply integral_nonneg
    intro x
    exact mul_nonneg (div_nonneg (by positivity) (den_pos ht x).le)
      (mul_nonneg (mul_self_nonneg _) (hv x))
  have hb := tail_bound hv ho ha (envelope_majorant hρ up R hs hg) hi hq
  rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg n)]
  apply (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg n)).trans
  have hfull : (n:ℝ)*(∫ x, Q x) ≤ 16*gauge ρ * ((4*(1+ρ)+12)/radius R) := by
    rw [he,integral_const_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (reference_large hρ hs n) (by positivity)
  unfold tailError
  unfold Q at hfull hnon
  linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hnon]

theorem globalize {ρ c : ℝ} {up : Bool} (hρ : -1 < ρ)
    (h : LocalPackets ρ (refWeight ρ) (refFamily ρ) up c) :
    Packets ρ (refWeight ρ) (refFamily ρ) up c := by
  intro ε hε
  obtain ⟨b,E,V,hlt,ha,he,J,hJ,hV⟩ := h ε hε
  refine ⟨b,E,V,hlt,ha,he,?_⟩
  let G := fun n => changeDensity ρ (refWeight ρ) up (mix (refFamily ρ) (b n))
  let e := fun n : ℕ => (n:ℝ)*(mass (b n)-1)
  have ht : Tendsto (fun R => tailError ρ (radius R) E) atTop (𝓝 0) := by
    have hi := tendsto_inv_atTop_zero.comp radius_limit
    simpa only [tailError,div_eq_mul_inv,inv_pow,Function.comp_def,mul_zero,zero_mul,
      add_zero, sq, mul_inv] using
      ((hi.const_mul (4*(1+ρ)+12)).const_mul (2*(16*gauge ρ))).add
      (((hi.pow 2).const_mul (16*gauge ρ)).const_mul 2 |>.mul_const E)
  have herr (R : ℕ) : Tendsto (fun n => tailError ρ (radius R) (e n)) atTop
      (𝓝 (tailError ρ (radius R) E)) :=
    (he.const_mul _).const_add _
  have hm : ∀ᶠ R : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      |fullMass G n - localMass G R n| ≤ tailError ρ (radius R) (e n) := by
    filter_upwards [radius_limit.eventually (eventually_ge_atTop 1),
      radius_limit.eventually (eventually_ge_atTop (gauge ρ))] with R h1 h2
    filter_upwards [ha] with n hn
    exact packet_tail hρ hn.1 hn.2 h1 (by nlinarith)
  change Tendsto (fullMass G) atTop (𝓝 V)
  apply tendsto_order.mpr
  constructor
  · intro z hz
    obtain ⟨R,hR,hb⟩ := (((hV.sub ht).eventually_const_lt
      (show z < V - 0 by simpa using hz)).and hm).exists
    filter_upwards [((hJ R).sub (herr R)).eventually_const_lt hR,hb] with n hn hn'
    change z < localMass G R n - tailError ρ (radius R) (e n) at hn
    linarith [(abs_le.mp hn').1]
  · intro z hz
    obtain ⟨R,hR,hb⟩ := (((hV.add ht).eventually_lt_const
      (show V + 0 < z by simpa using hz)).and hm).exists
    filter_upwards [((hJ R).add (herr R)).eventually_lt_const hR,hb] with n hn hn'
    change localMass G R n + tailError ρ (radius R) (e n) < z at hn
    linarith [(abs_le.mp hn').2]

end Comparison

end
end

/-! ## PacketPhase -/
section



noncomputable section
open Filter Topology MeasureTheory Polynomial Set
open scoped Real ComplexConjugate
open OMA.S_mo_423365_c2
namespace Comparison

theorem osc_neg (y r : ℝ) : osc (-y) r = conj (osc y r) := by
  rw [osc,osc,← Complex.exp_conj]
  simp

theorem amp_neg (a : ℝ) (n : ℕ) (y : ℝ) :
    amplitude a n (-y) = conj (amplitude a n y) := by
  unfold amplitude harmonics
  rw [← integral_conj]
  congr 1
  ext r
  simp only [tone,osc_neg,pow_zero,one_mul,map_mul,Complex.conj_ofReal]

def carrier (n : ℕ) (x : ℝ) := (-Complex.I)^n * osc (freq x) (center n)
def atom (ρ : ℝ) (j : ℕ) (x : ℝ) :=
  (↑(waveSize (refA ρ) (refC ρ) j / ‖Complex.Gamma (lineArg (refA ρ) (freq x))‖):ℂ) *
    amplitude (refA ρ) j (freq x)

theorem atom_real {ρ : ℝ} (hρ : -1 < ρ) {j : ℕ} (hj : 0 < j) (x : ℝ) :
    (↑(Real.sqrt j * (refFamily ρ j).eval x * Real.sqrt (refWeight ρ x)) : ℂ) =
      carrier j x * atom ρ j x + conj (carrier j x * atom ρ j x) := by
  rw [(normalized_limit hρ).1 j hj x]
  unfold carrier atom waveTerm
  simp only [osc_neg,amp_neg,map_mul,map_pow,map_neg,Complex.conj_I,neg_neg,Complex.conj_ofReal]
  rw [show Complex.I^j = (-Complex.I)^j * (-1:ℂ)^j by rw [← mul_pow];simp]
  ring

/-- Rephase each coefficient at frequency log(2n). For same-parity
packets the relative factor is the real sign used in the paper. -/
def packetAmp (ρ : ℝ) (n : ℕ) (b : Packet) (x : ℝ) :=
  ∑ j ∈ b.indices,
    (↑(b.amp j * Real.sqrt n / Real.sqrt j):ℂ) *
      (carrier j x / carrier n x) * atom ρ j x

theorem packet_real {ρ : ℝ} (hρ : -1 < ρ) {b : Packet} (hb : 0 ∉ b.indices)
    (n : ℕ) (x : ℝ) :
    (↑(Real.sqrt n * (mix (refFamily ρ) b).eval x * Real.sqrt (refWeight ρ x)) : ℂ) =
      carrier n x * packetAmp ρ n b x + conj (carrier n x * packetAmp ρ n b x) := by
  have hc : carrier n x ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)) (Complex.exp_ne_zero _)
  simp only [packetAmp,mix,eval_finsetSum,eval_smul,smul_eq_mul,Finset.mul_sum,Finset.sum_mul,
    Complex.ofReal_sum,map_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : 0 < j := Nat.pos_of_ne_zero (by intro h;subst j; exact hb hj)
  have hh := atom_real hρ hj' x
  have hr : carrier n x *
      (↑(b.amp j * Real.sqrt n / Real.sqrt j) * (carrier j x / carrier n x) * atom ρ j x) =
      ↑(b.amp j * Real.sqrt n / Real.sqrt j) * (carrier j x * atom ρ j x) := by
    field_simp
  rw [hr,map_mul,Complex.conj_ofReal,← mul_add,← hh,← Complex.ofReal_mul]
  congr 1
  field_simp

def diffW (ρ : ℝ) (up : Bool) (x : ℝ) :=
  (if up then refWeight ρ x / weight ρ x else weight ρ x / refWeight ρ x) - 1

def smoothCost (ρ : ℝ) (up : Bool) (F : ℝ → ℂ) (x : ℝ) :=
  2 * diffW ρ up x * ‖F x‖^2
def crossCost (ρ : ℝ) (up : Bool) (F : ℝ → ℂ) (x : ℝ) :=
  (↑(2 * diffW ρ up x) : ℂ) * conj (F x ^ 2)
def speed (n : ℕ) := (2/π^2) * center n

theorem carrier_norm (n : ℕ) (x : ℝ) : ‖carrier n x‖ = 1 := by
  rw [carrier,norm_mul,norm_pow,norm_neg,Complex.norm_I,osc,Complex.norm_exp_ofReal_mul_I,one_pow,one_mul]

theorem carrier_cross (n : ℕ) (x : ℝ) (D : ℝ → ℂ) :
    (-1:ℝ)^n * (wave (speed n) D x).re = (conj (carrier n x ^ 2) * D x).re := by
  rw [wave,Circle.smul_def,Real.fourierChar_apply,smul_eq_mul,
    ← Complex.re_ofReal_mul,Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_one,
    ← mul_assoc]
  have he : (-1:ℂ)^n * Complex.exp (↑(2*π*-(x*speed n)) * Complex.I) =
      conj (carrier n x ^ 2) := by
    rw [carrier,mul_pow,← pow_mul,Nat.mul_comm,pow_mul,
      show (-Complex.I)^2 = -1 by rw [neg_sq,Complex.I_sq],
      map_mul,map_pow,map_neg,map_one,map_pow,← osc_neg]
    unfold osc
    rw [sq,← Complex.exp_add]
    congr 2
    unfold speed freq zed scale
    push_cast
    field_simp
    ring
  rw [he]

theorem phase_square {c : ℂ} (hc : ‖c‖ = 1) (F : ℂ) {r : ℝ}
    (hr : (r:ℂ) = c*F + conj (c*F)) (d : ℝ) :
    d*r^2 = 2*d*‖F‖^2 + (conj (c^2) * (↑(2*d) * conj (F^2))).re := by
  have he : r = 2*(c*F).re := Complex.ofReal_injective (by rw [hr,Complex.add_conj])
  have hnorm : ‖F‖^2 = (c*F).re*(c*F).re + (c*F).im*(c*F).im := by
    rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,norm_mul,hc,one_mul]
  rw [he,hnorm,show conj (c^2) * (↑(2*d) * conj (F^2)) = ↑(2*d)*conj ((c*F)^2)
    by rw [mul_pow,map_mul];ring,Complex.re_ofReal_mul,Complex.conj_re,
      show ((c*F)^2).re = (c*F).re*(c*F).re-(c*F).im*(c*F).im by rw [sq, Complex.mul_re]]
  ring

def packChange (ρ : ℝ) (up : Bool) (b : Packet) :=
  changeDensity ρ (refWeight ρ) up (mix (refFamily ρ) b)

theorem change_formula {ρ : ℝ} (hρ : -1 < ρ) (up : Bool) {b : Packet}
    (hb : 0 ∉ b.indices) (n : ℕ) (x : ℝ) :
    (n:ℝ) * packChange ρ up b x =
      smoothCost ρ up (packetAmp ρ n b) x +
        (-1:ℝ)^n * (wave (speed n) (crossCost ρ up (packetAmp ρ n b)) x).re := by
  have hv := ref_positive hρ x
  have he (u : Poly) : changeDensity ρ (refWeight ρ) up u x =
      diffW ρ up x * pair (refWeight ρ) u u x := by
    cases up
    · simp only [diffW,changeDensity,cost,pair,Bool.false_eq_true,if_false]
      field_simp
    · simp only [diffW,changeDensity,cost,pair,dualCost,if_true]
      simp only [div_eq_mul_inv]
      ring
  rw [carrier_cross,smoothCost,crossCost,← phase_square (carrier_norm n x) _
    (packet_real hρ hb n x) (diffW ρ up x),packChange,he,pair,mul_pow,mul_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt hv.le]
  ring

theorem cross_norm (ρ : ℝ) (up : Bool) (F : ℝ → ℂ) (x : ℝ) :
    ‖crossCost ρ up F x‖ = |smoothCost ρ up F x| := by
  rw [crossCost,smoothCost,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_conj,norm_pow,abs_mul (_ * _),abs_of_nonneg (by positivity : 0 ≤ ‖F x‖^2)]

theorem wave_size (D : ℝ → ℂ) (n : ℕ) (x : ℝ) :
    |(-1:ℝ)^n * (wave (speed n) D x).re| ≤ ‖D x‖ := by
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact (Complex.abs_re_le_norm _).trans_eq (Circle.norm_smul _ _)

theorem packet_control {ρ : ℝ} (hρ : -1 < ρ) (up : Bool) {b : Packet}
    (hb : 0 ∉ b.indices) (n : ℕ) (x : ℝ) :
    |(n:ℝ) * packChange ρ up b x| ≤ 2*|smoothCost ρ up (packetAmp ρ n b) x| := by
  rw [change_formula hρ up hb,two_mul]
  exact (abs_add_le _ _).trans (add_le_add le_rfl ((wave_size _ n x).trans_eq (cross_norm _ _ _ _)))

end Comparison

end
end

/-! ## Construction -/
section

noncomputable section
open Filter Topology MeasureTheory Polynomial Set
open scoped Real ComplexConjugate
open OMA.S_mo_423365_c2
namespace Comparison

def LocalEnvelope (ρ : ℝ) (up : Bool) (b : ℕ → Packet) :=
  ∀ R : ℕ, ∃ B : ℝ → ℝ, IntegrableOn B (box R) ∧
    ∀ᶠ n in atTop, ∀ᵐ x ∂volume.restrict (box R), |smoothCost ρ up (packetAmp ρ n (b n)) x| ≤ B x

/-- The remaining construction is entirely in terms of coefficient lists
and their explicit complex amplitudes. There is no hypothesis on polynomial
integrals of the new trials, including integrability of the dual trial. -/
def Build (ρ : ℝ) (up : Bool) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (b : ℕ → Packet) (E : ℝ) (F : ℝ → ℂ),
    (∀ᶠ n in atTop, aligned n up (b n) ∧ 0 ∉ (b n).indices) ∧
    Tendsto (fun n : ℕ => (n : ℝ) * (mass (b n) - 1)) atTop (𝓝 E) ∧
    Measurable F ∧ (∀ᵐ x, Tendsto (fun n => packetAmp ρ n (b n) x) atTop (𝓝 (F x))) ∧
    LocalEnvelope ρ up b ∧ Integrable (smoothCost ρ up F) ∧
    E + (∫ x, smoothCost ρ up F x) < c + ε

def Construction : Prop := ∀ ρ : ℝ, -1 < ρ → ∃ c : ℝ, Build ρ false c ∧ Build ρ true (-c)

theorem ref_meas {ρ : ℝ} (hρ : -1 < ρ) : Measurable (refWeight ρ) := by
  have ha : 0 < refA ρ := by unfold refA; linarith
  have hc : Continuous (fun y => Complex.Gamma (lineArg (refA ρ) y)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hs : ∀ m : ℕ, lineArg (refA ρ) x ≠ -↑m := by
      intro m h
      have hh := arg_real (refA ρ) x
      rw [h, Complex.neg_re,Complex.natCast_re] at hh
      linarith
    exact (Complex.differentiableAt_Gamma _ hs).continuousAt.comp
      (show Continuous (lineArg (refA ρ)) by unfold lineArg; fun_prop).continuousAt
  have hg : Continuous (fun x : ℝ => Complex.Gamma (lineArg (refA ρ) (zed x / 2))) :=
    hc.comp (by unfold zed; fun_prop)
  exact measurable_const.mul (hg.measurable.norm.pow_const (2:ℕ))

theorem weight_meas (ρ : ℝ) : Measurable (weight ρ) :=
  (measurable_id.abs.pow_const ρ).mul (by fun_prop)

theorem change_meas {ρ : ℝ} (hρ : -1 < ρ) (up : Bool) (b : Packet) :
    Measurable (packChange ρ up b) := by
  have hv := ref_meas hρ
  have hw := weight_meas ρ
  have hp := (mix (refFamily ρ) b).continuous.measurable
  cases up
  · exact ((hp.mul hp).mul hw).sub ((hp.mul hp).mul hv)
  · exact (((hp.mul hv).pow_const (2:ℕ)).div hw).sub ((hp.mul hp).mul hv)

theorem cross_int {ρ : ℝ} (hρ : -1 < ρ) {up : Bool} {F : ℝ → ℂ}
    (hf : Measurable F) (hi : Integrable (smoothCost ρ up F)) : Integrable (crossCost ρ up F) := by
  have hv := ref_meas hρ
  have hw := weight_meas ρ
  apply hi.norm.mono'
  · have hm : Measurable (diffW ρ up) := by
      cases up
      · exact (hw.div hv).sub measurable_const
      · exact (hv.div hw).sub measurable_const
    unfold crossCost
    exact ((Complex.measurable_ofReal.comp (measurable_const.mul hm)).mul
      (Complex.continuous_conj.measurable.comp (hf.pow_const (2:ℕ)))).aestronglyMeasurable
  exact Eventually.of_forall fun x => by rw [cross_norm,Real.norm_eq_abs]

theorem change_integrable {ρ : ℝ} (hρ : -1 < ρ) {up : Bool} {b : ℕ → Packet}
    (ha : ∀ᶠ n in atTop, aligned n up (b n) ∧ 0 ∉ (b n).indices) (hb : LocalEnvelope ρ up b) :
    ∀ᶠ n in atTop, Integrable (packChange ρ up (b n)) := by
  obtain ⟨R,h1,h2⟩ := ((radius_limit.eventually (eventually_ge_atTop 1)).and
    (radius_limit.eventually (eventually_ge_atTop (gauge ρ)))).exists
  obtain ⟨B,hB,hb'⟩ := hb R
  have hm := envelope_majorant hρ up R h1 (by nlinarith)
  obtain ⟨_,ho,hv,_,_⟩ := reference_family hρ
  filter_upwards [hb',ha,eventually_gt_atTop (0:ℕ)] with n hn hn' hn0
  have hme := change_meas hρ up (b n)
  have hx : IntegrableOn (packChange ρ up (b n)) (box R) := by
    apply ((hB.const_mul 2).div_const (n:ℝ)).mono' hme.aestronglyMeasurable
    filter_upwards [hn] with x hh
    rw [Real.norm_eq_abs,le_div_iff₀ (by positivity),mul_comm _ (n:ℝ)]
    have ht := packet_control hρ up hn'.2 n x
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n)] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left hh (by norm_num))
  have hy : IntegrableOn (packChange ρ up (b n)) (box R)ᶜ := by
    let u := mix (refFamily ρ) (b n)
    apply ((parseval ho (b n)).1.integrableOn.const_mul (16*gauge ρ/radius R^2)).mono'
      hme.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (measurableSet_Icc.compl : MeasurableSet (box R)ᶜ)] with x hh
    rw [Real.norm_eq_abs]
    exact ((hm.2 x hh).2.2 u).trans (mul_le_mul_of_nonneg_right (hm.2 x hh).2.1
      (mul_nonneg (mul_self_nonneg _) (hv x)))
  simpa only [union_compl_self,integrableOn_univ] using hx.union hy

theorem speed_top : Tendsto speed atTop atTop :=
  center_top.const_mul_atTop (by positivity : (0:ℝ)<2/π^2)

theorem residual_zero {ρ : ℝ} (hρ : -1 < ρ) {up : Bool} {b : ℕ → Packet}
    (ha : ∀ᶠ n in atTop, aligned n up (b n) ∧ 0 ∉ (b n).indices)
    (F : ℝ → ℂ) (x : ℝ)
    (hx : Tendsto (fun n => packetAmp ρ n (b n) x) atTop (𝓝 (F x))) :
    Tendsto (fun n => residual (fun j => packChange ρ up (b j)) speed
      (smoothCost ρ up F) (crossCost ρ up F) n x) atTop (𝓝 0) := by
  let A := fun n => packetAmp ρ n (b n)
  have hs : Tendsto (fun n => smoothCost ρ up (A n) x - smoothCost ρ up F x) atTop (𝓝 0) := by
    simpa only [smoothCost,sub_self] using ((hx.norm.pow 2).const_mul (2*diffW ρ up x)).sub_const
      (smoothCost ρ up F x)
  have hc : Tendsto (fun n => crossCost ρ up (A n) x - crossCost ρ up F x) atTop (𝓝 0) := by
    have h := (((Complex.continuous_conj.tendsto _).comp (hx.pow 2)).const_mul
      (↑(2*diffW ρ up x):ℂ)).sub_const (crossCost ρ up F x)
    simpa only [crossCost,Function.comp_def,sub_self] using h
  have hu := hs.abs.add hc.norm
  rw [abs_zero,norm_zero,zero_add] at hu
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hu
  filter_upwards [ha] with n hn
  let D := fun z => crossCost ρ up (A n) z - crossCost ρ up F z
  have hw := wave_size D n x
  have he : residual (fun j => packChange ρ up (b j)) speed
      (smoothCost ρ up F) (crossCost ρ up F) n x =
      (smoothCost ρ up (A n) x - smoothCost ρ up F x) + (-1:ℝ)^n*(wave (speed n) D x).re := by
    rw [residual,change_formula hρ up hn.2]
    simp only [A,D,wave,smul_sub,Complex.sub_re]
    ring
  rw [Real.norm_eq_abs,he]
  exact (abs_add_le _ _).trans (add_le_add le_rfl hw)

end Comparison

end
end

/-! ## Final -/
section

noncomputable section
open Filter Topology MeasureTheory Set
open scoped Real
open OMA.S_mo_423365_c2
namespace Comparison

theorem build_local {ρ c : ℝ} {up : Bool} (hρ : -1 < ρ) (h : Build ρ up c) :
    LocalPackets ρ (refWeight ρ) (refFamily ρ) up c := by
  intro ε hε
  obtain ⟨b,E,F,ha,he,hf,hx,hb,hi,hc⟩ := h ε hε
  refine ⟨b,E,∫ x, smoothCost ρ up F x,hc,?_,he,?_⟩
  · filter_upwards [ha,change_integrable hρ ha hb] with n hn hn'
    exact ⟨hn.1, hn'⟩
  have hj := cross_int hρ hf hi
  apply oscillatory_local
  refine ⟨speed,smoothCost ρ up F,crossCost ρ up F,speed_top,hi,rfl,hj,?_,?_⟩
  · filter_upwards [hx] with x hh
    exact residual_zero hρ ha F x hh
  intro R
  obtain ⟨B,hB,hB'⟩ := hb R
  refine ⟨fun x => 2*B x + 2*|smoothCost ρ up F x|,
    (hB.const_mul 2).add (hi.abs.integrableOn.const_mul 2),?_⟩
  filter_upwards [ha,hB',change_integrable hρ ha hb] with n hn hn' hni
  constructor
  · exact (hni.integrableOn.1.const_mul _).sub (hi.integrableOn.1.add
      ((wave_integrable hj (speed n)).integrableOn.re.1.const_mul _))
  filter_upwards [hn'] with x hh
  rw [residual,Real.norm_eq_abs]
  apply (abs_sub _ _).trans
  apply add_le_add
  · exact (packet_control hρ up hn.2 n x).trans (mul_le_mul_of_nonneg_left hh (by norm_num))
  · rw [two_mul]
    exact (abs_add_le _ _).trans (add_le_add le_rfl
      ((wave_size _ n x).trans_eq (cross_norm ρ up F x)))

theorem exact_trials {ρ c : ℝ} (hρ : -1 < ρ) (hu : Build ρ false c) (hd : Build ρ true (-c)) :
    Trials ρ (refWeight ρ) (refFamily ρ) c := by
  obtain ⟨hq,ho,_⟩ := reference_family hρ
  exact packet_trials hq ho (globalize hρ (build_local hρ hu)) (globalize hρ (build_local hρ hd))

theorem corrected (h : Construction) : ∀ (ρ : ℝ), -1 < ρ → ∀ (p : ℕ → Polynomial ℝ),
    IsNormalizedFamily ρ p →
    Tendsto (correction p) atTop (nhds (Real.pi * ρ / 8)) := by
  intro ρ hρ p hp
  obtain ⟨c,hu,hd⟩ := h ρ hρ
  obtain ⟨hq,_,_,_,hm⟩ := reference_family hρ
  exact transfer hρ hp hq hm (exact_trials hρ hu hd)

end Comparison

end
end

/-! ## Sampling -/
section

noncomputable section
open Filter Topology Set MeasureTheory
namespace Comparison

def unitBand := Icc (0:ℝ) 1
def node (N i : ℕ) := ((i:ℝ)+1)/(N:ℝ)

theorem node_mem {N i : ℕ} (h : i < N) : node N i ∈ unitBand := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  exact ⟨by unfold node; positivity, (div_le_one hN).mpr (by exact_mod_cast h)⟩

theorem node_limit {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n => node (N n) ⌊(N n:ℝ)*x⌋₊) atTop (𝓝 x) := by
  have hi : Tendsto (fun n => (N n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
  have ht := hi.const_add x
  rw [add_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [hN.eventually (eventually_gt_atTop 0)] with n hn
    rw [node,le_div_iff₀ (by positivity),mul_comm]
    exact (Nat.lt_floor_add_one _).le
  · filter_upwards [hN.eventually (eventually_gt_atTop 0)] with n hn
    rw [node,div_le_iff₀ (by positivity),add_mul,inv_mul_cancel₀ (by positivity), mul_comm x]
    exact add_le_add (Nat.floor_le (by positivity)) le_rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def average (N : ℕ) (f : ℕ → E) := (N:ℝ)⁻¹ • ∑ j ∈ Finset.range N, f j

theorem average_integral (N : ℕ) (hn : 0 < N) (f : ℕ → E) :
    average N f = ∫ x in Ico (0:ℝ) 1, f ⌊(N:ℝ)*x⌋₊ := by
  let a := fun j : ℕ => (j:ℝ)/(N:ℝ)
  let g := fun x : ℝ => f ⌊(N:ℝ)*x⌋₊
  have hp : 0 < (N:ℝ) := by positivity
  have hle (j : ℕ) : a j ≤ a (j+1) := by unfold a;gcongr;omega
  have he (j : ℕ) : g =ᵐ[volume.restrict (Ico (a j) (a (j+1)))] fun _ => f j := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    have hl := (div_le_iff₀ hp).mp hx.1
    have hr := (lt_div_iff₀ hp).mp hx.2
    unfold g
    rw [mul_comm, Nat.floor_eq_iff (by exact hl.trans' (Nat.cast_nonneg j)) |>.mpr
      ⟨hl,by simpa only [Nat.cast_succ] using hr⟩]
  have hint (j : ℕ) (_ : j < N) : IntervalIntegrable g volume (a j) (a (j+1)) := by
    rw [intervalIntegrable_iff_integrableOn_Ico_of_le (hle j)]
    exact (integrableOn_const (C := f j) (s:=Ico (a j) (a (j+1))) (by simp)).congr_fun
      (fun x hx => by
        have hl := (div_le_iff₀ hp).mp hx.1
        have hr := (lt_div_iff₀ hp).mp hx.2
        unfold g
        rw [mul_comm, Nat.floor_eq_iff ((Nat.cast_nonneg _).trans hl) |>.mpr
          ⟨hl,by simpa only [Nat.cast_succ] using hr⟩]) measurableSet_Ico
  have h := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [show a 0 = 0 by simp [a],show a N = 1 by simp [a,hp.ne'],
    intervalIntegral.integral_of_le zero_le_one,← integral_Ico_eq_integral_Ioc] at h
  change average N f = ∫ x in Ico (0:ℝ) 1, g x
  rw [← h,average,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_of_le (hle j),← integral_Ico_eq_integral_Ioc,
    integral_congr_ae (he j),integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (hle j),intervalIntegral.integral_const]
  congr 1
  unfold a
  rw [Nat.cast_succ]
  ring

def Sampled (N : ℕ → ℕ) (V : ℕ → ℕ → E) (f : ℝ → E) : Prop :=
  ∀ (m j : ℕ → ℕ) (x : ℝ), Tendsto m atTop atTop →
  (∀ᶠ l in atTop, j l < N (m l)) → x ∈ unitBand →
  Tendsto (fun l => node (N (m l)) (j l)) atTop (𝓝 x) →
  Tendsto (fun l => V (m l) (j l)) atTop (𝓝 (f x))

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem sampled_bound {N : ℕ → ℕ} {V : ℕ → ℕ → E} {f : ℝ → E}
    (hs : Sampled N V f) : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ j < N n, ‖V n j‖ ≤ B := by
  by_contra! h
  have he (k : ℕ) : ∃ m : ℕ, k ≤ m ∧ ∃ j < N m, (k:ℝ) < ‖V m j‖ :=
    ((frequently_atTop.mp (h k (Nat.cast_nonneg k))) k)
  choose m hm j hj hh using he
  obtain ⟨x,hx,φ,hφ,hlim⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).tendsto_subseq
    (x := fun k => node (N (m k)) (j k)) (fun k => node_mem (hj k))
  have hms := (tendsto_atTop_mono hm tendsto_id).comp hφ.tendsto_atTop
  have hconv := (hs (m ∘ φ) (j ∘ φ) x hms (Eventually.of_forall fun k => hj (φ k)) hx hlim).norm
  have hinf := tendsto_atTop_mono (fun k => (hh (φ k)).le)
    (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
  exact not_tendsto_nhds_of_tendsto_atTop hinf _ hconv

theorem average_limit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {N : ℕ → ℕ} {V : ℕ → ℕ → E} {f : ℝ → E}
    (hN : Tendsto N atTop atTop) (hs : Sampled N V f) :
    Tendsto (fun n => average (N n) (V n)) atTop (𝓝 (∫ x in unitBand, f x)) := by
  obtain ⟨B,_,hb⟩ := sampled_bound hs
  have hj (n : ℕ) (hn : 0 < N n) (x : ℝ) (hx : x ∈ Ico (0:ℝ) 1) : ⌊(N n:ℝ)*x⌋₊ < N n := by
    apply (Nat.floor_lt (by have := hx.1;positivity)).mpr
    exact mul_lt_of_lt_one_right (by positivity) hx.2
  let G := fun (n : ℕ) (x : ℝ) => V n ⌊(N n:ℝ)*x⌋₊
  rw [unitBand,integral_Icc_eq_integral_Ioc,← integral_Ico_eq_integral_Ioc]
  have htop := hN.eventually (eventually_gt_atTop 0)
  have hh : Tendsto (fun n => ∫ x in Ico (0:ℝ) 1, G n x) atTop (𝓝 (∫ x in Ico (0:ℝ) 1, f x)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => B)
    · filter_upwards with n
      exact ((measurable_of_countable (V n)).comp (by fun_prop :
        Measurable (fun x : ℝ => ⌊(N n:ℝ)*x⌋₊))).stronglyMeasurable.aestronglyMeasurable
    · filter_upwards [hb,htop] with n hn hn'
      filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
      exact hn _ (hj n hn' x hx)
    · exact integrableOn_const (by simp)
    · filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
      exact hs id _ x tendsto_id (htop.mono fun n hn => hj n hn x hx)
        ⟨hx.1,hx.2.le⟩ (node_limit hN hx.1)
  exact hh.congr' (htop.mono fun n hn => (average_integral _ hn (V n)).symm)

end Comparison

end
end

/-! ## Band -/
section

noncomputable section
open Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate
open OMA.S_mo_423365_c2
namespace Comparison

structure Strip (up : Bool) where
  L : ℝ
  pos : 0 < L
  down : up = false → L < 1

namespace Strip
variable {u : Bool} (s : Strip u)
def ratio (x : ℝ) := if u then 1+s.L*x else 1-s.L*x
def tau (x : ℝ) := Real.log (s.ratio x)
def count (n : ℕ) := ⌊s.L/2*(n:ℝ)⌋₊
def slot (_s : Strip u) (n j : ℕ) := if u then n+2*(j+1) else n-2*(j+1)
def rel (n j : ℕ) := (s.slot n j:ℝ)/(n:ℝ)
def offset (n j : ℕ) := Real.log (s.rel n j)

theorem ratio_pos {x : ℝ} (hx : x ∈ unitBand) : 0 < s.ratio x := by
  have hp := s.pos
  have hx0 := hx.1
  unfold ratio
  split
  · positivity
  · next h =>
    have := s.down (by simp_all)
    nlinarith [hx.2]

theorem tau_cont : ContinuousOn s.tau unitBand := by
  apply ContinuousOn.log _ (fun x h => (s.ratio_pos h).ne')
  unfold ratio
  split <;> fun_prop

theorem tau_inj : InjOn s.tau unitBand := by
  intro x hx y hy h
  have ht := Real.log_injOn_pos (s.ratio_pos hx) (s.ratio_pos hy) h
  unfold ratio at ht
  split at ht <;> exact mul_left_cancel₀ s.pos.ne' (by linarith)

theorem count_top : Tendsto s.count atTop atTop :=
  tendsto_nat_floor_mul_atTop _ (half_pos s.pos)

theorem count_lim : Tendsto (fun n : ℕ => (s.count n:ℝ)/n) atTop (𝓝 (s.L/2)) :=
  (tendsto_nat_floor_mul_div_atTop (half_pos s.pos).le).comp tendsto_natCast_atTop_atTop

theorem slot_lt {n j : ℕ} (hj : j < s.count n) (hu : u = false) : 2*(j+1) < n := by
  have ht : ((j+1:ℕ):ℝ) ≤ s.L/2*n :=
    le_trans (by exact_mod_cast hj : ((j+1:ℕ):ℝ) ≤ (s.count n:ℝ))
      (Nat.floor_le (mul_nonneg (half_pos s.pos).le (by positivity)))
  have hn : 0 < (n:ℝ) := by
    have hn' : n ≠ 0 := by intro h; simp [count,h] at hj
    positivity
  have h : (2:ℝ)*↑(j+1:ℕ) < (n:ℝ) := by nlinarith [s.down hu]
  exact_mod_cast h

theorem slot_good {n j : ℕ} (hj : j < s.count n) :
    0 < s.slot n j ∧ s.slot n j ≠ n ∧ (if u then n ≤ s.slot n j else s.slot n j ≤ n) := by
  cases u
  · have := s.slot_lt hj rfl
    simp only [slot,Bool.false_eq_true,if_false]; omega
  · simp only [slot,if_true]; omega

theorem slot_inj (n : ℕ) : InjOn (s.slot n) ↑(Finset.range (s.count n)) := by
  intro i hi j hj h
  cases u
  · have := s.slot_lt (Finset.mem_range.mp hi) rfl
    have := s.slot_lt (Finset.mem_range.mp hj) rfl
    simp [slot] at h;omega
  · simp [slot] at h;omega

theorem rel_lim : Sampled s.count s.rel s.ratio := by
  intro m j x hm hj _ hn
  have ht := (s.count_lim.comp hm).const_mul 2 |>.mul hn
  rw [show 2*(s.L/2)*x = s.L*x by ring] at ht
  have he : ∀ᶠ l in atTop, s.rel (m l) (j l) =
      if u then 1+2*((s.count (m l):ℝ)/m l)*node (s.count (m l)) (j l)
      else 1-2*((s.count (m l):ℝ)/m l)*node (s.count (m l)) (j l) := by
    filter_upwards [hj,hm.eventually (eventually_gt_atTop 0)] with l hl hp
    have hh : 0 < s.count (m l) := by omega
    cases u
    · simp only [rel,node,slot,Bool.false_eq_true,if_false,Nat.cast_sub (s.slot_lt hl rfl).le]
      push_cast; field_simp
    · simp only [rel,node,slot,if_true]
      push_cast; field_simp
  apply Tendsto.congr' (EventuallyEq.symm he)
  cases u
  · exact tendsto_const_nhds.sub ht
  · exact tendsto_const_nhds.add ht

theorem off_lim : Sampled s.count s.offset s.tau := by
  intro m j x hm hj hx hn
  exact (s.rel_lim m j x hm hj hx hn).log (s.ratio_pos hx).ne'

theorem slot_top {m j : ℕ → ℕ} {x : ℝ} (hm : Tendsto m atTop atTop)
    (hj : ∀ᶠ l in atTop, j l < s.count (m l)) (hx : x ∈ unitBand)
    (hn : Tendsto (fun l => node (s.count (m l)) (j l)) atTop (𝓝 x)) :
    Tendsto (fun l => s.slot (m l) (j l)) atTop atTop := by
  have ht := (s.rel_lim m j x hm hj hx hn).pos_mul_atTop (s.ratio_pos hx)
    (tendsto_natCast_atTop_atTop.comp hm)
  apply tendsto_natCast_atTop_iff (R:=ℝ) |>.mp
  refine ht.congr' ?_
  filter_upwards [hm.eventually (eventually_gt_atTop 0)] with l hl
  exact div_mul_cancel₀ _ (by positivity : (m l:ℝ) ≠ 0)
end Strip
end Comparison

end
end

/-! ## Jets -/
section

noncomputable section
open Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate
open OMA.S_mo_423365_c2
namespace Comparison

def jet (f : ℝ → ℝ) (w t y : ℝ) : ℕ → ℕ → ℂ
  | 0,j => (w:ℂ) * osc y t * (-Complex.I)^j * harmonics f j y
  | k+1,j => t * jet f w t y k j + jet f w t y k (j+1)

theorem jet_diff {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : Measurable f) (hb : ∀ r, |f r| ≤ ceilingFn a r)
    (w t y : ℝ) (k j : ℕ) :
    HasDerivAt (fun z => jet f w t z k j) (Complex.I * jet f w t y (k+1) j) y := by
  induction k generalizing j with
  | zero =>
    have hd := (((hasDerivAt_id' y).const_mul t).ofReal_comp.mul_const Complex.I).cexp
    convert! (((hd.const_mul (w:ℂ)).mul_const ((-Complex.I)^j)).mul
      (harmonic_diff ha hf hb j y)) using 1
    · simp only [jet,osc,pow_succ]
      push_cast
      linear_combination (-(w:ℂ) * Complex.exp (↑t*↑y*Complex.I) * (-Complex.I)^j *
         harmonics f (j+1) y) * Complex.I_sq
  | succ k ih =>
    convert! (((ih j).const_mul (t:ℂ)).add (ih (j+1))) using 1
    · rw [jet]
      ring

theorem jet_real (f : ℝ → ℝ) (w t : ℝ) (k j : ℕ) :
    ↑(jet f w t 0 k j).re = jet f w t 0 k j := by
  apply Complex.conj_eq_iff_re.mp
  induction k generalizing j with
  | zero =>
    rw [jet,harmonics,← integral_const_mul,← integral_conj]
    congr 1
    ext r
    simp only [tone,osc,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one,
      mul_assoc, map_mul,map_pow,map_neg,Complex.conj_I,Complex.conj_ofReal]
    ring_nf
  | succ k ih => rw [jet,map_add,map_mul,Complex.conj_ofReal,ih,ih]

def raw (ρ : ℝ) (n : ℕ) (t y : ℝ) (k : ℕ) :=
  jet (peak (refA ρ) n) (waveSize (refA ρ) (refC ρ) n) t y k 0

def ideal (ρ t y : ℝ) (k : ℕ) := jet (crest (refA ρ)) (1/π) t y k 0

theorem raw_lim {ρ : ℝ} (hρ : -1 < ρ) {m : ℕ → ℕ} {t y : ℕ → ℝ} {r z : ℝ}
    (hm : Tendsto m atTop atTop) (ht : Tendsto t atTop (𝓝 r)) (hy : Tendsto y atTop (𝓝 z))
    (k : ℕ) : Tendsto (fun i => raw ρ (m i) (t i) (y i) k) atTop (𝓝 (ideal ρ r z k)) := by
  have ha : 0 < refA ρ := by unfold refA;linarith
  have hc : 0 < refC ρ := by unfold refC;positivity
  have hf : Measurable (crest (refA ρ)) := by unfold crest;fun_prop
  unfold raw ideal
  generalize (0:ℕ) = j
  induction k generalizing j with
  | succ k ih =>
    simp only [jet]
    exact ((Complex.continuous_ofReal.continuousAt.tendsto.comp ht).mul (ih j)).add (ih (j+1))
  | zero =>
    simp only [jet]
    have hg : Tendsto (fun i => harmonics (peak (refA ρ) (m i)) j (y i)) atTop
        (𝓝 (harmonics (crest (refA ρ)) j z)) := by
      have h := amplitude_converges ha j
      rw [← crest_gamma ha,harmonic_jet ha hf (crest_bound _)] at h
      have hz := (harmonic_diff ha hf (crest_bound _) j z).continuousAt.tendsto.comp hy
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [hm.eventually (Metric.tendstoUniformly_iff.mp h _ (half_pos hε)),
        hm.eventually (eventually_gt_atTop 0), Metric.tendsto_nhds.mp hz _ (half_pos hε)] with i hi hp hh
      specialize hi (y i)
      rw [amplitude,harmonic_jet ha (peak_measurable _ _) (peak_bound ha hp),dist_comm] at hi
      exact lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add hi hh).trans_eq (add_halves ε))
    have ho : Tendsto (fun i => osc (y i) (t i)) atTop (𝓝 (osc z r)) :=
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp (ht.mul hy)).mul_const Complex.I).cexp
    exact (((Complex.continuous_ofReal.continuousAt.tendsto.comp ((size_limit ha hc).comp hm)).mul
      ho).mul_const _).mul hg

end Comparison

end
end

/-! ## Basis -/
section

noncomputable section
open Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate
open OMA.S_mo_423365_c2
namespace Comparison

open Polynomial

def jPoly (ρ : ℝ) : ℕ → ℕ → Polynomial ℝ
  | 0,j => C (jet (crest (refA ρ)) (1/π) 0 0 0 j).re
  | k+1,j => X * jPoly ρ k j + jPoly ρ k (j+1)

theorem jpoly_eval (ρ t : ℝ) (k j : ℕ) :
    (jPoly ρ k j).eval t = (jet (crest (refA ρ)) (1/π) t 0 k j).re := by
  induction k generalizing j with
  | zero => simp [jPoly,jet,osc]
  | succ k ih => rw [jPoly,eval_add,eval_mul,eval_X,ih,ih,jet,Complex.add_re,Complex.re_ofReal_mul]

theorem jpoly_coeff (ρ : ℝ) (k j n : ℕ) (hn : k ≤ n) :
    (jPoly ρ k j).coeff n = if n=k then (jet (crest (refA ρ)) (1/π) 0 0 0 j).re else 0 := by
  induction k generalizing j n with
  | zero => rw [jPoly,coeff_C]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [jPoly,coeff_add,coeff_X_mul,ih j n (by omega),ih (j+1) (n+1) (by omega),
        if_neg (show n+1 ≠ k by omega),add_zero]
      simp

theorem jpoly_lead {ρ : ℝ} (hρ : -1 < ρ) (k : ℕ) : (jPoly ρ k 0).coeff k ≠ 0 := by
  rw [jpoly_coeff ρ k 0 k le_rfl,if_pos rfl]
  have ha : 0 < refA ρ := by unfold refA;linarith
  intro h
  have ht := jet_real (crest (refA ρ)) (1/π) 0 0 0
  rw [h,Complex.ofReal_zero,jet,crest_gamma ha] at ht
  have hp : 0 < (lineArg (refA ρ) (-(0:ℝ))).re := by rw [arg_real];exact ha
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
    (Complex.exp_ne_zero _)) (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)))
      (Complex.Gamma_ne_zero_of_re_pos hp)) ht.symm

namespace Strip
variable {u : Bool} (s : Strip u)

def rowFn (ρ : ℝ) (k : ℕ) (x : ℝ) := (jPoly ρ k 0).eval (s.tau x)

theorem row_cont (ρ : ℝ) (k : ℕ) : ContinuousOn (s.rowFn ρ k) unitBand :=
  (jPoly ρ k 0).continuous.comp_continuousOn s.tau_cont

theorem row_inj {ρ : ℝ} (hρ : -1 < ρ) {M : ℕ} {v : Fin M → ℝ}
    (h : ∀ x ∈ unitBand, ∑ i : Fin M, v i * s.rowFn ρ i x = 0) : v = 0 := by
  let p := ∑ i : Fin M, C (v i) * jPoly ρ i 0
  have hp : p = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hu : unitBand.Infinite := Icc_infinite zero_lt_one
    apply (hu.image s.tau_inj).mono
    rintro _ ⟨x,hx,rfl⟩
    simpa only [mem_ofPred_eq,p,eval_finsetSum,eval_mul,eval_C,eval_zero,rowFn] using h x hx
  by_contra hv
  let S := Finset.univ.filter fun i => v i ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image S Fin.val hS
  have hc := congrArg (fun q : Polynomial ℝ => q.coeff i) hp
  simp only [p,finsetSum_coeff,coeff_C_mul,coeff_zero] at hc
  rw [Finset.sum_eq_single i] at hc
  · exact mul_ne_zero (Finset.mem_filter.mp hi).2 (jpoly_lead hρ _) hc
  · intro j hj hji
    by_cases hz : v j = 0
    · rw [hz,zero_mul]
    have hle := hmax j (Finset.mem_filter.mpr ⟨hj,hz⟩)
    rw [jpoly_coeff _ _ _ _ hle,if_neg (fun he => hji (Fin.ext he.symm)),mul_zero]
  · simp

def gram (ρ : ℝ) (M : ℕ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j => ∫ x in unitBand, s.rowFn ρ j x * s.rowFn ρ i x

theorem gram_unit {ρ : ℝ} (hρ : -1 < ρ) (M : ℕ) : IsUnit (s.gram ρ M) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  suffices ∀ v : Fin M → ℝ, (s.gram ρ M).mulVec v = 0 → v = 0 by
    intro v w he
    exact sub_eq_zero.mp (this (v-w) (by rw [Matrix.mulVec_sub,he,sub_self]))
  intro v hv
  let f : ℝ → ℝ := fun x => ∑ j : Fin M, v j * s.rowFn ρ j x
  have hf : ContinuousOn f unitBand := continuousOn_finsetSum _ fun j _ =>
    continuousOn_const.mul (s.row_cont ρ j)
  have h0 (i : Fin M) : ∫ x in unitBand, f x * s.rowFn ρ i x = 0 := by
    have he := congrFun hv i
    simp only [gram,Matrix.mulVec,dotProduct,Matrix.of_apply,Pi.zero_apply] at he
    simp only [f,Finset.sum_mul,mul_assoc]
    rw [integral_finsetSum]
    · simp only [integral_const_mul]
      simpa only [mul_comm (v _)] using he
    · intro j _
      exact (continuousOn_const.mul ((s.row_cont ρ j).mul (s.row_cont ρ i))).integrableOn_Icc
  have hsq : ∫ x in unitBand, f x * f x = 0 := by
    conv_lhs => arg 2; ext x;rhs;unfold f
    simp only [Finset.mul_sum,mul_left_comm (f _) (v _)]
    rw [integral_finsetSum]
    · simp only [integral_const_mul,h0,mul_zero,Finset.sum_const_zero]
    · intro i _
      exact (continuousOn_const.mul (hf.mul (s.row_cont ρ i))).integrableOn_Icc
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall (fun x => mul_self_nonneg (f x))) (hf.mul hf).integrableOn_Icc).mp hsq
  have he := Measure.eqOn_Icc_of_ae_eq volume zero_ne_one hae (hf.mul hf) continuousOn_const
  apply s.row_inj hρ
  intro x hx
  exact mul_self_eq_zero.mp (he hx)
end Strip
end Comparison

end
end

/-! ## Lists -/
section

noncomputable section
open Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate
open OMA.S_mo_423365_c2
namespace Comparison

namespace Strip
variable {u : Bool} (s : Strip u)

def make (D : ℕ → ℕ → ℝ) (n : ℕ) : Packet where
  indices := insert n ((Finset.range (s.count n)).image (s.slot n))
  amp i := if i = n then 1 else
    let j := Function.invFunOn (s.slot n) ↑(Finset.range (s.count n)) i
    (-1:ℝ)^(j+1)*(D n j/s.count n)*Real.sqrt i / Real.sqrt n

theorem make_at (D : ℕ → ℕ → ℝ) {n j : ℕ} (hj : j < s.count n) :
    (s.make D n).amp (s.slot n j) =
    (-1:ℝ)^(j+1)*(D n j/s.count n)*Real.sqrt (s.slot n j) / Real.sqrt n := by
  have h := (s.slot_inj n).leftInvOn_invFunOn (x:=j) (Finset.mem_range.mpr hj)
  simp only [make,if_neg (s.slot_good hj).2.1,h]

theorem make_good (D : ℕ → ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    aligned n u (s.make D n) ∧ 0 ∉ (s.make D n).indices := by
  refine ⟨⟨Finset.mem_insert_self _ _,by simp [make],?_⟩,?_⟩
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl|h
    · split <;> exact le_rfl
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    exact (s.slot_good (Finset.mem_range.mp hj)).2.2
  · intro h
    rcases Finset.mem_insert.mp h with h|h
    · omega
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp h
    exact (s.slot_good (Finset.mem_range.mp hj)).1.ne' he

theorem make_sum {E : Type} [AddCommMonoid E] (D : ℕ → ℕ → ℝ) (n : ℕ) (f : ℕ → E) :
    ∑ i ∈ (s.make D n).indices, f i = f n + ∑ j ∈ Finset.range (s.count n), f (s.slot n j) := by
  unfold make
  dsimp
  rw [Finset.sum_insert,Finset.sum_image (s.slot_inj n)]
  intro h
  obtain ⟨j,hj,he⟩ := Finset.mem_image.mp h
  exact (s.slot_good (Finset.mem_range.mp hj)).2.1 he

def energy (d : ℝ → ℝ) := 2/s.L * ∫ x in unitBand, (d x)^2 * s.ratio x

theorem make_mass {D : ℕ → ℕ → ℝ} {d : ℝ → ℝ} (hs : Sampled s.count D d) :
    Tendsto (fun n : ℕ => (n:ℝ)*(mass (s.make D n) - 1)) atTop (𝓝 (s.energy d)) := by
  have ht : Sampled s.count (fun n j => D n j ^2 * s.rel n j) (fun x => d x ^2 * s.ratio x) :=
    fun m j x hm hj hx h =>
      ((hs m j x hm hj hx h).pow 2).mul (s.rel_lim m j x hm hj hx h)
  have hl := (s.count_lim.inv₀ (half_pos s.pos).ne').mul (average_limit s.count_top ht)
  rw [inv_div] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop 0,s.count_top.eventually (eventually_gt_atTop 0)] with n hn hp
  simp only [mass,s.make_sum D n,((s.make_good D hn).1.2.1),one_pow,add_sub_cancel_left,
    average,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [s.make_at D (Finset.mem_range.mp hj)]
  simp only [rel,div_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),
    show ((-1:ℝ)^(j+1))^2 = 1 by rw [← pow_mul,mul_comm,pow_mul];norm_num]
  field_simp

theorem carrier_ratio {n j : ℕ} (hn : 0 < n) (hj : j < s.count n) (x : ℝ) :
    carrier (s.slot n j) x / carrier n x =
    (-1:ℂ)^(j+1) * osc (freq x) (s.offset n j) := by
  have hi := (s.slot_good hj).1
  have hs : s.offset n j = center (s.slot n j) - center n := by
    unfold center offset rel
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp
  have he : (-Complex.I)^(s.slot n j) = (-Complex.I)^n * (-1:ℂ)^(j+1) := by
    have h0 : (-Complex.I)^(2*(j+1)) = (-1:ℂ)^(j+1) := by rw [pow_mul,neg_sq,Complex.I_sq]
    cases u
    · have h1 : n = s.slot n j + 2*(j+1) := by
        unfold slot; simp; have := s.slot_lt hj rfl;omega
      conv_rhs => lhs;rw [h1,pow_add,h0]
      rw [mul_assoc, ← mul_pow];norm_num
    · simp only [slot,if_true,pow_add,h0]
  unfold carrier osc
  rw [he,hs,sub_mul,Complex.ofReal_sub,sub_mul,Complex.exp_sub]
  have hn' := pow_ne_zero n (neg_ne_zero.mpr Complex.I_ne_zero)
  field_simp

end Strip
end Comparison

end
end

/-! ## Discrete -/
section


noncomputable section
open Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate
open OMA.S_mo_423365_c2
namespace Comparison

def divisor (ρ x : ℝ) := ‖Complex.Gamma (lineArg (refA ρ) (freq x))‖

namespace Strip
variable {u : Bool} (s : Strip u)

def series (ρ : ℝ) (D : ℕ → ℕ → ℝ) (n k : ℕ) (y : ℝ) :=
  raw ρ n 0 y k + average (s.count n) fun j =>
    (D n j : ℂ) * raw ρ (s.slot n j) (s.offset n j) y k

def continuousSeries (ρ : ℝ) (d : ℝ → ℝ) (k : ℕ) (y : ℝ) :=
  ideal ρ 0 y k + ∫ z in unitBand, (d z : ℂ) * ideal ρ (s.tau z) y k

theorem series_exact (ρ : ℝ) (D : ℕ → ℕ → ℝ) {n : ℕ} (hn : 0 < n) (x : ℝ) :
    packetAmp ρ n (s.make D n) x = s.series ρ D n 0 (freq x) / ↑(divisor ρ x) := by
  have hc : carrier n x ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)) (Complex.exp_ne_zero _)
  have ht : Real.sqrt n ≠ 0 := by positivity
  unfold packetAmp
  rw [s.make_sum D, (s.make_good D hn).1.2.1,one_mul,div_self ht,div_self hc,Complex.ofReal_one,
    one_mul,one_mul,series,add_div, average,Complex.real_smul,Finset.mul_sum,Finset.sum_div]
  congr 1
  · simp only [atom,divisor,raw,jet,pow_zero,mul_one,osc,zero_mul,Complex.ofReal_zero,
      Complex.exp_zero,Complex.ofReal_div,amplitude,div_mul_eq_mul_div]
  · apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hp := (s.slot_good hj').1
    have hr : Real.sqrt (s.slot n j) ≠ 0 := by positivity
    rw [s.make_at D hj',s.carrier_ratio hn hj',
      show (-1:ℝ)^(j+1)*(D n j/s.count n)*Real.sqrt (s.slot n j) / Real.sqrt n *
        Real.sqrt n / Real.sqrt (s.slot n j) = (-1:ℝ)^(j+1)*(D n j/s.count n)
        by rw [div_mul_cancel₀ _ ht,mul_div_cancel_right₀ _ hr]]
    unfold atom divisor raw amplitude
    rw [jet]
    push_cast
    have h : ((-1:ℂ)^(j+1))^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul];norm_num
    simp only [pow_zero,mul_one,div_eq_mul_inv]
    linear_combination (D n j:ℂ) * (s.count n:ℂ)⁻¹ * osc (freq x) (s.offset n j) *
      (waveSize (refA ρ) (refC ρ) (s.slot n j):ℂ) * (↑‖Complex.Gamma (lineArg (refA ρ) (freq x))‖:ℂ)⁻¹ *
      harmonics (peak (refA ρ) (s.slot n j)) 0 (freq x) * h

theorem series_lim {ρ : ℝ} (hρ : -1 < ρ) {D : ℕ → ℕ → ℝ} {d : ℝ → ℝ}
    (hs : Sampled s.count D d) {m : ℕ → ℕ} {y : ℕ → ℝ} {x : ℝ}
    (hm : Tendsto m atTop atTop) (hy : Tendsto y atTop (𝓝 x)) (k : ℕ) :
    Tendsto (fun l => s.series ρ D (m l) k (y l)) atTop (𝓝 (s.continuousSeries ρ d k x)) := by
  apply (raw_lim hρ hm tendsto_const_nhds hy k).add
  apply average_limit (s.count_top.comp hm)
  intro p j z hp hj hz hn
  have hmp := hm.comp hp
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (hs _ j z hmp hj hz hn)).mul
    (raw_lim hρ (s.slot_top hmp hj hz hn) (s.off_lim _ j z hmp hj hz hn) (hy.comp hp) k)

theorem series_bound {ρ : ℝ} (hρ : -1 < ρ) {D : ℕ → ℕ → ℝ} {d : ℝ → ℝ}
    (hs : Sampled s.count D d) (k : ℕ) (R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ y ∈ Icc (-R) R, ‖s.series ρ D n k y‖ ≤ B := by
  by_contra! h
  have he (l : ℕ) : ∃ m : ℕ, l ≤ m ∧ ∃ y ∈ Icc (-R) R, (l:ℝ) < ‖s.series ρ D m k y‖ :=
    frequently_atTop.mp (h l (Nat.cast_nonneg l)) l
  choose m hm y hy hh using he
  obtain ⟨x,_,φ,hφ,hlim⟩ := isCompact_Icc.tendsto_subseq hy
  have hms := (tendsto_atTop_mono hm tendsto_id).comp hφ.tendsto_atTop
  have hconv := (s.series_lim hρ hs hms hlim k).norm
  have hinf := tendsto_atTop_mono (fun l => (hh (φ l)).le)
    (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
  exact not_tendsto_nhds_of_tendsto_atTop hinf _ hconv

theorem series_diff {ρ : ℝ} (hρ : -1 < ρ) (D : ℕ → ℕ → ℝ)
    {n : ℕ} (hn : 0 < n) (k : ℕ) (y : ℝ) :
    HasDerivAt (s.series ρ D n k) (Complex.I * s.series ρ D n (k+1) y) y := by
  have ha : 0 < refA ρ := by unfold refA; linarith
  have h (m : ℕ) (hm : 0 < m) (t : ℝ) :
      HasDerivAt (fun z => raw ρ m t z k) (Complex.I * raw ρ m t y (k+1)) y :=
    jet_diff ha (peak_measurable _ _) (peak_bound ha hm) _ _ _ _ _
  have hd := HasDerivAt.fun_sum (u:=Finset.range (s.count n)) fun j hj =>
    (h _ (s.slot_good (Finset.mem_range.mp hj)).1 (s.offset n j)).const_mul (D n j:ℂ)
  simp only [series,average,Complex.real_smul]
  convert! (h n hn 0).add (hd.const_mul (↑((s.count n:ℝ)⁻¹):ℂ)) using 1
  rw [mul_add, mul_left_comm Complex.I,Finset.mul_sum]
  simp only [mul_left_comm Complex.I]

end Strip
end Comparison

end
end

/-! ## Correction -/
section


noncomputable section
open Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate
open OMA.S_mo_423365_c2
namespace Comparison

open Polynomial
namespace Strip
variable {u : Bool} (s : Strip u)

def Moments (M : ℕ) (d : ℝ → ℝ) :=
  ∀ i < M, (∫ x in unitBand, d x * s.tau x ^ i) = -(0:ℝ)^i

theorem row_moment {d : ℝ → ℝ} (hd : ContinuousOn d unitBand) {M : ℕ}
    (hm : s.Moments M d) (ρ : ℝ) (k : Fin M) :
    (∫ x in unitBand, d x * s.rowFn ρ k x) = -(ideal ρ 0 0 k).re := by
  have hp : (jPoly ρ k 0).natDegree ≤ k.val := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [jpoly_coeff _ _ _ _ hn.le,if_neg hn.ne']
  change _ = -(jet (crest (refA ρ)) (1/π) 0 0 k 0).re
  rw [← jpoly_eval ρ 0 k 0]
  simp only [rowFn,eval_eq_sum_range,Finset.mul_sum,mul_left_comm (d _) ((jPoly _ _ _).coeff _)]
  rw [integral_finsetSum,← Finset.sum_neg_distrib]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [integral_const_mul,hm i (lt_of_le_of_lt ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hp)
      k.isLt),mul_neg]
  · intro i _
    exact (continuousOn_const.mul (hd.mul (s.tau_cont.pow i))).integrableOn_Icc

def entry (ρ : ℝ) (k n j : ℕ) := (raw ρ (s.slot n j) (s.offset n j) 0 k).re
def readGrid (d : ℝ → ℝ) (n j : ℕ) := d (node (s.count n) j)
def action (ρ : ℝ) (k : ℕ) (d : ℝ → ℝ) (n : ℕ) :=
  average (s.count n) fun j => s.readGrid d n j * s.entry ρ k n j

theorem read_lim {d : ℝ → ℝ} (hd : ContinuousOn d unitBand) :
    Sampled s.count (s.readGrid d) d := by
  intro m j x _ hj hx hn
  exact (hd x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hn,hj.mono fun _ h => node_mem h⟩)

theorem action_lim {ρ : ℝ} (hρ : -1 < ρ) (k : ℕ) {d : ℝ → ℝ} (hd : ContinuousOn d unitBand) :
    Tendsto (s.action ρ k d) atTop (𝓝 (∫ x in unitBand, d x * s.rowFn ρ k x)) := by
  apply average_limit s.count_top
  intro m j x hm hj hx hn
  apply (s.read_lim hd m j x hm hj hx hn).mul
  rw [rowFn,jpoly_eval]
  exact Complex.continuous_re.continuousAt.tendsto.comp
    (raw_lim hρ (s.slot_top hm hj hx hn) (s.off_lim m j x hm hj hx hn) tendsto_const_nhds k)

def system (ρ : ℝ) (M n : ℕ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i k => s.action ρ i (s.rowFn ρ k) n
def defect (ρ : ℝ) (d : ℝ → ℝ) (M n : ℕ) (i : Fin M) :=
  -(raw ρ n 0 0 i).re - s.action ρ i d n
def adjust (ρ : ℝ) (d : ℝ → ℝ) (M n : ℕ) :=
  (s.system ρ M n)⁻¹.mulVec (s.defect ρ d M n)

theorem system_lim {ρ : ℝ} (hρ : -1 < ρ) (M : ℕ) :
    Tendsto (s.system ρ M) atTop (𝓝 (s.gram ρ M)) := by
  change Tendsto (fun n i j => s.system ρ M n i j) atTop (𝓝 (fun i j => s.gram ρ M i j))
  exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
    s.action_lim hρ i (s.row_cont ρ j)

theorem system_unit {ρ : ℝ} (hρ : -1 < ρ) (M : ℕ) :
    ∀ᶠ n in atTop, IsUnit (s.system ρ M n).det := by
  have h : Continuous (fun A : Matrix (Fin M) (Fin M) ℝ => A.det) := continuous_id.matrix_det
  have ht := h.continuousAt.tendsto.comp (s.system_lim hρ M)
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (s.gram_unit hρ M)
  exact (ht.eventually_ne hu.ne_zero).mono fun _ hn => isUnit_iff_ne_zero.mpr hn

theorem adjust_lim {ρ : ℝ} (hρ : -1 < ρ) {d : ℝ → ℝ} (hd : ContinuousOn d unitBand)
    {M : ℕ} (hm : s.Moments M d) :
    Tendsto (s.adjust ρ d M) atTop (𝓝 0) := by
  have hd0 : Tendsto (s.defect ρ d M) atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have ht := (Complex.continuous_re.continuousAt.tendsto.comp
      (raw_lim hρ tendsto_id (tendsto_const_nhds (x:=(0:ℝ))) (tendsto_const_nhds (x:=(0:ℝ))) i)).neg.sub
      (s.action_lim hρ i hd)
    rw [s.row_moment hd hm ρ i,sub_self] at ht
    exact ht
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (s.gram_unit hρ M)
  have hi := continuousAt_matrix_inv (s.gram ρ M) (by
    simp only [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hu.ne_zero)
  have hc : Continuous (fun p : Matrix (Fin M) (Fin M) ℝ × (Fin M → ℝ) => p.1.mulVec p.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  have ht := hc.continuousAt.tendsto.comp ((hi.tendsto.comp (s.system_lim hρ M)).prodMk_nhds hd0)
  simp only [Matrix.mulVec_zero] at ht
  exact ht

def correctedGrid (ρ : ℝ) (d : ℝ → ℝ) (M n j : ℕ) :=
  s.readGrid d n j + ∑ i : Fin M, s.adjust ρ d M n i * s.readGrid (s.rowFn ρ i) n j

theorem grid_lim {ρ : ℝ} (hρ : -1 < ρ) {d : ℝ → ℝ} (hd : ContinuousOn d unitBand)
    {M : ℕ} (hm : s.Moments M d) :
    Sampled s.count (s.correctedGrid ρ d M) d := by
  intro m j x hn hj hx he
  have ht := tendsto_pi_nhds.mp (s.adjust_lim hρ hd hm)
  have h := (s.read_lim hd m j x hn hj hx he).add (tendsto_finsetSum Finset.univ fun i _ =>
    ((ht i).comp hn).mul (s.read_lim (s.row_cont ρ i) m j x hn hj hx he))
  simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero] at h
  exact h

end Strip
end Comparison

end
end

/-! ## Vanish -/
section

noncomputable section
open Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate
open OMA.S_mo_423365_c2
namespace Comparison

namespace Strip
variable {u : Bool} (s : Strip u)

theorem series_at_zero (ρ : ℝ) (D : ℕ → ℕ → ℝ) (n k : ℕ) :
    s.series ρ D n k 0 = (↑((raw ρ n 0 0 k).re + average (s.count n) (fun j =>
      D n j * s.entry ρ k n j)):ℂ) := by
  simp only [series,average,smul_eq_mul,Complex.real_smul,Complex.ofReal_add,
    Complex.ofReal_mul,Complex.ofReal_sum,entry,raw,jet_real]

theorem exact_zeros {ρ : ℝ} (hρ : -1 < ρ) (d : ℝ → ℝ) (M : ℕ) :
    ∀ᶠ n in atTop, ∀ k < M, s.series ρ (s.correctedGrid ρ d M) n k 0 = 0 := by
  filter_upwards [s.system_unit hρ M] with n hn
  intro k hk
  let i : Fin M := ⟨k,hk⟩
  have hs : (s.system ρ M n).mulVec (s.adjust ρ d M n) = s.defect ρ d M n := by
    rw [adjust,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hn,Matrix.one_mulVec]
  have he := congrFun hs i
  have hsum : average (s.count n) (fun j => s.correctedGrid ρ d M n j * s.entry ρ k n j) =
      s.action ρ k d n + (s.system ρ M n).mulVec (s.adjust ρ d M n) i := by
    simp only [correctedGrid,add_mul,Finset.sum_mul,average,smul_eq_mul,Finset.sum_add_distrib,
      mul_add,Matrix.mulVec,dotProduct,system,Matrix.of_apply,action]
    congr 1
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [i]
    ring
  rw [series_at_zero,hsum,he]
  simp only [defect,i]
  rw [show (raw ρ n 0 0 k).re + (s.action ρ k d n +
    (-(raw ρ n 0 0 k).re - s.action ρ k d n)) = 0 by ring,Complex.ofReal_zero]

end Strip

theorem vanish_bound (f : ℕ → ℝ → ℂ)
    (hd : ∀ k y, HasDerivAt (f k) (Complex.I * f (k+1) y) y)
    (M : ℕ) (hz : ∀ k < M, f k 0 = 0)
    {R B : ℝ} (hb : 0 ≤ B) (hh : ∀ z ∈ Icc (-R) R, ‖f M z‖ ≤ B)
    (y : ℝ) (hy : |y| ≤ R) :
    ‖f 0 y‖ ≤ B * |y|^M := by
  have aux (p k : ℕ) (hk : k+p = M) (x : ℝ) (hx : |x| ≤ |y|) :
      ‖f k x‖ ≤ B * |y|^p := by
    induction p generalizing k x with
    | zero =>
      rw [pow_zero,mul_one,show k=M by omega]
      exact hh x (abs_le.mp (hx.trans hy))
    | succ p ih =>
      have h0 : (0:ℝ) ∈ Icc (-|y|) |y| := abs_le.mp (by simp)
      have ht := (convex_Icc (-|y|) |y|).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun z _ => (hd k z).hasDerivWithinAt)
        (C:=B*|y|^p) (fun z hz' => by
          rw [norm_mul,Complex.norm_I,one_mul]
          exact ih (k+1) (by omega) z (abs_le.mpr hz')) h0 (abs_le.mp hx)
      rw [hz k (by omega),sub_zero,sub_zero,Real.norm_eq_abs] at ht
      rw [pow_succ,← mul_assoc]
      exact ht.trans (mul_le_mul_of_nonneg_left hx (by positivity))
  exact aux M 0 (by omega) y le_rfl

namespace Strip
variable {u : Bool} (s : Strip u)
theorem grid_bound {ρ : ℝ} (hρ : -1 < ρ) {d : ℝ → ℝ} (hd : ContinuousOn d unitBand)
    {M : ℕ} (hm : s.Moments M d) (R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ y : ℝ, |y| ≤ R →
      ‖s.series ρ (s.correctedGrid ρ d M) n 0 y‖ ≤ B * |y|^M := by
  obtain ⟨B,hB,he⟩ := s.series_bound hρ (s.grid_lim hρ hd hm) M R
  refine ⟨B,hB,?_⟩
  filter_upwards [he,s.exact_zeros hρ d M,eventually_gt_atTop 0] with n hh hz hn
  exact vanish_bound _ (s.series_diff hρ _ hn) M hz hB hh
end Strip
end Comparison

end
end

/-! ## Mask -/
section

noncomputable section
open Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate
open OMA.S_mo_423365_c2
namespace Comparison

theorem gamma_freq_cont {ρ : ℝ} (hρ : -1 < ρ) :
    Continuous (fun x => Complex.Gamma (lineArg (refA ρ) (freq x))) := by
  have ha : 0 < refA ρ := by unfold refA;linarith
  apply continuous_iff_continuousAt.mpr
  intro x
  have hs : ∀ m : ℕ, lineArg (refA ρ) (freq x) ≠ -↑m := by
    intro m h
    have hh := arg_real (refA ρ) (freq x)
    rw [h,Complex.neg_re,Complex.natCast_re] at hh
    linarith
  exact (Complex.differentiableAt_Gamma _ hs).continuousAt.comp (f:=fun t => lineArg (refA ρ) (freq t))
    (show Continuous (fun t => lineArg (refA ρ) (freq t)) by unfold freq zed lineArg;fun_prop).continuousAt

theorem divisor_pos {ρ : ℝ} (hρ : -1 < ρ) (x : ℝ) : 0 < divisor ρ x := by
  apply norm_pos_iff.mpr
  apply Complex.Gamma_ne_zero_of_re_pos
  rw [arg_real]; unfold refA;linarith

def mask (ρ : ℝ) (u : Bool) (M : ℕ) (x : ℝ) :=
  (if u then |x| ^ ((M*2:ℕ) - ρ) * refWeight ρ x / Real.exp (-2*|x|)
    else |x| ^ ((M*2:ℕ) + ρ) * Real.exp (-2*|x|) / refWeight ρ x) - |x|^(M*2)

theorem mask_cont {ρ : ℝ} (hρ : -1 < ρ) (u : Bool) {M : ℕ}
    (hm : |ρ| ≤ (M:ℝ)*2) : Continuous (mask ρ u M) := by
  have hv : Continuous (refWeight ρ) :=
    continuous_const.mul ((gamma_freq_cont hρ).norm.pow 2)
  have hn := abs_le.mp hm
  apply Continuous.sub _ (continuous_id.abs.pow _)
  cases u
  · exact (((continuous_id.abs.rpow_const (p:=((M*2:ℕ):ℝ)+ρ)
      fun x => Or.inr (by push_cast;linarith)).mul (by fun_prop :
      Continuous (fun x : ℝ => Real.exp (-2*|x|)))).div hv fun x => (ref_positive hρ x).ne')
  · exact ((continuous_id.abs.rpow_const (p:=((M*2:ℕ):ℝ)-ρ)
      fun x => Or.inr (by push_cast;linarith)).mul hv).div (by fun_prop :
      Continuous (fun x : ℝ => Real.exp (-2*|x|))) fun _ => (Real.exp_pos _).ne'

theorem mask_eq (ρ : ℝ) (u : Bool) (M : ℕ) {x : ℝ} (hx : x ≠ 0) :
    mask ρ u M x = diffW ρ u x * |x|^(M*2) := by
  have hw : weight ρ x = |x|^ρ * Real.exp (-2*|x|) := rfl
  cases u <;> simp only [mask,diffW,hw,Bool.false_eq_true,if_false,if_true,
      Real.rpow_add (abs_pos.mpr hx),Real.rpow_sub (abs_pos.mpr hx),Real.rpow_natCast,
      div_eq_mul_inv,mul_inv] <;> ring

theorem freq_abs (x : ℝ) : |freq x| = (scale/2)*|x| := by
  unfold freq zed
  rw [abs_div,abs_mul,abs_of_pos (show 0 < scale by unfold scale;positivity),
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring

namespace Strip
variable {u : Bool} (s : Strip u)

theorem finite_envelope {ρ : ℝ} (hρ : -1 < ρ) {d : ℝ → ℝ} (hd : ContinuousOn d unitBand)
    {M : ℕ} (hm : s.Moments M d) (hp : |ρ| ≤ (M:ℝ)*2) :
    LocalEnvelope ρ u (s.make (s.correctedGrid ρ d M)) := by
  intro R
  obtain ⟨B,_,hb⟩ := s.grid_bound hρ hd hm (scale/2*R)
  let H := fun x => 2 * |mask ρ u M x| * (B * (scale/2)^M / divisor ρ x)^2
  have hc : Continuous H := (continuous_const.mul (mask_cont hρ u hp).abs).mul
    ((continuous_const.div (gamma_freq_cont hρ).norm fun x => (divisor_pos hρ x).ne').pow 2)
  refine ⟨H,hc.continuousOn.integrableOn_Icc,?_⟩
  filter_upwards [hb,eventually_gt_atTop (0:ℕ)] with n hn hn'
  filter_upwards [ae_restrict_mem (show MeasurableSet (box R) from measurableSet_Icc),
    ae_restrict_of_ae (volume.ae_ne (0:ℝ))] with x hx hx'
  have hle : |freq x| ≤ scale/2*R := by
    rw [freq_abs]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr hx) (by unfold scale;positivity)
  have hdiv := divisor_pos hρ x
  rw [smoothCost,s.series_exact ρ _ hn',abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_nonneg (sq_nonneg ‖_ / _‖),norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hdiv]
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (hn _ hle) hdiv.le) 2) (by positivity)) ?_
  dsimp [H]
  rw [mask_eq ρ u M hx',abs_mul,abs_of_nonneg (by positivity : 0 ≤ |x|^(M*2)),freq_abs,
    mul_pow,pow_mul]
  exact le_of_eq (by ring)

end Strip
end Comparison

end
end

/-! ## Spectrum -/
section

noncomputable section
open Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate
open OMA.S_mo_423365_c2
namespace Comparison

namespace Strip
variable {u : Bool} (s : Strip u)
def phi (d : ℝ → ℝ) (x : ℝ) :=
  1 + ∫ z in unitBand, (d z:ℂ) * osc (freq x) (s.tau z)

def spec (ρ : ℝ) (d : ℝ → ℝ) (x : ℝ) :=
  s.continuousSeries ρ d 0 (freq x) / (divisor ρ x:ℂ)

def penalty (ρ : ℝ) (d : ℝ → ℝ) (x : ℝ) :=
  2/π^2 * diffW ρ u x * ‖s.phi d x‖^2

def value (ρ : ℝ) (d : ℝ → ℝ) := s.energy d + ∫ x, s.penalty ρ d x

theorem spec_lim {ρ : ℝ} (hρ : -1 < ρ) {d : ℝ → ℝ} {D : ℕ → ℕ → ℝ}
    (hs : Sampled s.count D d) (x : ℝ) :
    Tendsto (fun n => packetAmp ρ n (s.make D n) x) atTop (𝓝 (s.spec ρ d x)) := by
  apply ((s.series_lim hρ hs tendsto_id (tendsto_const_nhds (x:=freq x)) 0).div_const
    (divisor ρ x:ℂ)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (s.series_exact ρ D hn x).symm

theorem spec_eq {ρ : ℝ} (hρ : -1 < ρ) (d : ℝ → ℝ) (x : ℝ) :
    s.spec ρ d x = ((↑(1/π:ℝ):ℂ) * conj (Complex.Gamma (lineArg (refA ρ) (freq x)))) *
      s.phi d x / (divisor ρ x:ℂ) := by
  have ha : 0 < refA ρ := by unfold refA;linarith
  unfold spec continuousSeries phi
  simp only [ideal,jet,pow_zero,mul_one,crest_gamma ha,conjugate_gamma]
  rw [mul_add,mul_one,← integral_const_mul,show osc (freq x) 0 = 1 by simp [osc],mul_one]
  congr 2
  congr 1
  ext z
  ring

theorem spec_norm {ρ : ℝ} (hρ : -1 < ρ) (d : ℝ → ℝ) (x : ℝ) :
    ‖s.spec ρ d x‖ = 1/π * ‖s.phi d x‖ := by
  have hp := divisor_pos hρ x
  rw [s.spec_eq hρ,norm_div,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 1/π),Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hp]
  change 1/π * divisor ρ x * ‖s.phi d x‖ / divisor ρ x = _
  field_simp

theorem spec_cost {ρ : ℝ} (hρ : -1 < ρ) (d : ℝ → ℝ) :
    smoothCost ρ u (s.spec ρ d) = s.penalty ρ d := by
  ext x
  rw [smoothCost,s.spec_norm hρ,penalty]
  ring

theorem phi_cont {d : ℝ → ℝ} (hd : ContinuousOn d unitBand) : Continuous (s.phi d) := by
  apply continuous_const.add
  apply continuous_of_dominated (bound:=fun z => |d z|)
  · intro x
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Icc
    exact (Complex.continuous_ofReal.comp_continuousOn hd).mul
      ((show Continuous (osc (freq x)) by unfold osc;fun_prop).comp_continuousOn s.tau_cont)
  · intro x
    filter_upwards with z
    rw [norm_mul,osc,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  · exact hd.abs.integrableOn_Icc
  · filter_upwards with z
    unfold osc freq zed
    fun_prop

theorem spec_cont {ρ : ℝ} (hρ : -1 < ρ) {d : ℝ → ℝ} (hd : ContinuousOn d unitBand) :
    Continuous (s.spec ρ d) := by
  rw [funext (s.spec_eq hρ d)]
  exact ((continuous_const.mul ((gamma_freq_cont hρ).star)).mul (s.phi_cont hd)).div
    (Complex.continuous_ofReal.comp (gamma_freq_cont hρ).norm)
    (fun x => Complex.ofReal_ne_zero.mpr (divisor_pos hρ x).ne')

theorem spec_bound {ρ : ℝ} (hρ : -1 < ρ) (d : ℝ → ℝ) (x : ℝ) :
    ‖s.spec ρ d x‖ ≤ 1/π * (1 + ∫ z in unitBand, |d z|) := by
  rw [s.spec_norm hρ,phi]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_add_le _ _).trans
  rw [norm_one]
  apply add_le_add (le_refl _)
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  simp only [norm_mul,osc,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs]

end Strip
end Comparison

end
end

/-! ## FiniteClosure -/
section

noncomputable section
open Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate
open OMA.S_mo_423365_c2
namespace Comparison

theorem limit_integrable {ρ : ℝ} (hρ : -1 < ρ) {u : Bool} {F : ℝ → ℂ}
    {b : ℕ → Packet} (hf : Measurable F)
    (ht : ∀ x, Tendsto (fun n => packetAmp ρ n (b n) x) atTop (𝓝 (F x)))
    (he : LocalEnvelope ρ u b) {K : ℝ} (hk : ∀ x, ‖F x‖ ≤ K) :
    Integrable (smoothCost ρ u F) := by
  have hc : Measurable (smoothCost ρ u F) := by
    have hm : Measurable (diffW ρ u) := by
      cases u
      · exact ((weight_meas ρ).div (ref_meas hρ)).sub measurable_const
      · exact ((ref_meas hρ).div (weight_meas ρ)).sub measurable_const
    exact (measurable_const.mul hm).mul (hf.norm.pow_const (2:ℕ))
  obtain ⟨R,h1,h2⟩ := ((radius_limit.eventually (eventually_ge_atTop 1)).and
    (radius_limit.eventually (eventually_ge_atTop (gauge ρ)))).exists
  rw [← integrableOn_univ,← union_compl_self (box R),integrableOn_union]
  constructor
  · obtain ⟨B,hB,hb⟩ := he R
    obtain ⟨N,hN⟩ := eventually_atTop.mp hb
    apply Integrable.mono' hB hc.aestronglyMeasurable
    have hh : ∀ᵐ x ∂volume.restrict (box R), ∀ n, N ≤ n →
        |smoothCost ρ u (packetAmp ρ n (b n)) x| ≤ B x :=
      ae_all_iff.mpr fun n => ae_all_iff.mpr (hN n)
    filter_upwards [hh] with x hx
    rw [Real.norm_eq_abs]
    exact le_of_tendsto (((ht x).norm.pow 2).const_mul (2*diffW ρ u x)).abs
      ((eventually_ge_atTop N).mono fun n hn => hx n hn)
  · let A := 1+(2/scale)^2
    have hA : 0 < A := by unfold A;positivity
    have hg := gauge_positive hρ
    apply Integrable.mono' ((integrable_inv_one_add_sq.const_mul
      (2*(2*gauge ρ*A)*K^2)).integrableOn) hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (show MeasurableSet (box R)ᶜ from measurableSet_Icc.compl)] with x hx
    have hx' : (R:ℝ) ≤ |x| := le_of_not_gt fun h => hx (abs_le.mp h.le)
    have hs : radius R ≤ argY x := by
      unfold radius argY zed scale
      rw [abs_of_nonneg (Nat.cast_nonneg R)]
      gcongr
    have hy := h1.trans hs
    have hy' : 0 < argY x := by linarith
    have hle : 1+x^2 ≤ A*(argY x)^2 := by
      have h : (2/scale) * argY x = |x| := by unfold scale argY zed scale;field_simp
      unfold A
      rw [add_mul,one_mul,← mul_pow,h,sq_abs]
      nlinarith
    have hw := multiplier_decay hρ hy (by nlinarith)
    have hu : |diffW ρ u x| ≤ 2*gauge ρ*A/(1+x^2) := by
      apply le_trans (b:=2*gauge ρ/(argY x)^2)
      · cases u
        · exact hw.1
        · exact hw.2
      rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc (2*gauge ρ)]
      exact mul_le_mul_of_nonneg_left hle (by positivity)
    rw [Real.norm_eq_abs,smoothCost,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_of_nonneg (sq_nonneg ‖F x‖)]
    exact le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num))
      (pow_le_pow_left₀ (norm_nonneg _) (hk x) 2) (by positivity) (by positivity))
      (le_of_eq (by ring))

namespace Strip
variable {u : Bool} (s : Strip u)

theorem finite_realization {ρ : ℝ} (hρ : -1 < ρ) {d : ℝ → ℝ} (hd : ContinuousOn d unitBand)
    {M : ℕ} (hm : s.Moments M d) (hp : |ρ| ≤ (M:ℝ)*2) :
    ∃ b : ℕ → Packet,
      (∀ᶠ n in atTop, aligned n u (b n) ∧ 0 ∉ (b n).indices) ∧
      Tendsto (fun n : ℕ => (n:ℝ)*(mass (b n)-1)) atTop (𝓝 (s.energy d)) ∧
      Measurable (s.spec ρ d) ∧
      (∀ x, Tendsto (fun n => packetAmp ρ n (b n) x) atTop (𝓝 (s.spec ρ d x))) ∧
      LocalEnvelope ρ u b ∧ Integrable (smoothCost ρ u (s.spec ρ d)) ∧
      s.energy d + (∫ x, smoothCost ρ u (s.spec ρ d) x) = s.value ρ d := by
  have hs := s.grid_lim hρ hd hm
  have hf := (s.spec_cont hρ hd).measurable
  have ht := s.spec_lim hρ hs
  have he := s.finite_envelope hρ hd hm hp
  exact ⟨s.make (s.correctedGrid ρ d M),(eventually_gt_atTop 0).mono fun _ hn => s.make_good _ hn,
    s.make_mass hs,hf,ht,he,limit_integrable hρ hf ht he (s.spec_bound hρ d),by rw [s.spec_cost hρ];rfl⟩

end Strip

theorem realize_values {ρ c : ℝ} (hρ : -1 < ρ) {u : Bool}
    (h : ∀ ε : ℝ, 0 < ε → ∃ (s : Strip u) (M : ℕ) (d : ℝ → ℝ),
      ContinuousOn d unitBand ∧ s.Moments M d ∧ |ρ| ≤ (M:ℝ)*2 ∧ s.value ρ d < c + ε) :
    Build ρ u c := by
  intro ε hε
  obtain ⟨s,M,d,hd,hm,hp,hv⟩ := h ε hε
  obtain ⟨b,ha,hl,hf,ht,he,hi,eq⟩ := s.finite_realization hρ hd hm hp
  exact ⟨b,s.energy d,s.spec ρ d,ha,hl,hf,Eventually.of_forall ht,he,hi,eq.trans_lt hv⟩

end Comparison

end
end

/-! ## HalfLine -/
section

noncomputable section
open Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate
open OMA.S_mo_423365_c2
namespace Comparison

def orientation (u : Bool) : ℝ := if u then 1 else -1

def spanStrip (u : Bool) (T : ℝ) (hT : 0 < T) : Strip u where
  L := if u then Real.exp T - 1 else 1 - Real.exp (-T)
  pos := by
    cases u
    · exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    · exact sub_pos.mpr (Real.one_lt_exp_iff.mpr hT)
  down := by intro h; simp [h,Real.exp_pos]

namespace Strip
variable {u : Bool} (s : Strip u)
def radial (x : ℝ) := orientation u * s.tau x
def jac (x : ℝ) := s.L / s.ratio x
def pull (f : ℝ → ℝ) (x : ℝ) := s.jac x * f (s.radial x)

theorem rcont : ContinuousOn s.ratio unitBand := by unfold ratio;split <;> fun_prop
theorem jcont : ContinuousOn s.jac unitBand :=
  continuousOn_const.div s.rcont (fun _ h => (s.ratio_pos h).ne')

theorem radial_diff {x : ℝ} (hx : x ∈ unitBand) :
    HasDerivAt s.radial (s.jac x) x := by
  have h : HasDerivAt s.ratio (orientation u*s.L) x := by
    unfold ratio
    cases u
    · simpa only [Bool.false_eq_true,if_true,if_false,orientation,neg_one_mul,one_mul,mul_one] using (((hasDerivAt_id' x).const_mul s.L).const_sub 1)
    · simpa only [Bool.false_eq_true,if_true,if_false,orientation,neg_one_mul,one_mul,mul_one] using (((hasDerivAt_id' x).const_mul s.L).const_add 1)
  convert! ((h.log (s.ratio_pos hx).ne').const_mul (orientation u)) using 1
  cases u <;> simp [orientation,jac,neg_div]

theorem radial_zero : s.radial 0 = 0 := by simp [radial,tau,ratio]
theorem radial_tau (x : ℝ) : s.tau x = orientation u * s.radial x := by
  cases u <;> simp [radial,orientation]

theorem pull_cont {f : ℝ → ℝ} (hf : Continuous f) : ContinuousOn (s.pull f) unitBand :=
  s.jcont.mul (hf.comp_continuousOn (continuousOn_const.mul s.tau_cont))

theorem subst_radial {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E}
    (hg : Continuous g) {T : ℝ} (hT : 0 < T) (he : s.radial 1 = T) :
    (∫ x in unitBand, s.jac x • g (s.radial x)) = ∫ r in Icc 0 T, g r := by
  have hu : uIcc (0:ℝ) 1 = unitBand := uIcc_of_le zero_le_one
  have h := intervalIntegral.integral_deriv_smul_comp (f:=s.radial) (f':=s.jac) (a:=0) (b:=1)
    (fun x hx => s.radial_diff (hu ▸ hx)) (by rw [hu];exact s.jcont) hg
  rw [s.radial_zero,he,intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le hT.le,← integral_Icc_eq_integral_Ioc,
    ← integral_Icc_eq_integral_Ioc] at h
  exact h

theorem pull_moments {f : ℝ → ℝ} (hf : Continuous f) {T : ℝ} (hT : 0 < T)
    (he : s.radial 1 = T) {M : ℕ} (hm : ∀ i < M, (∫ r in Icc 0 T, f r * r^i) = -(0:ℝ)^i) :
    s.Moments M (s.pull f) := by
  intro i hi
  calc
    _ = ∫ x in unitBand, s.jac x • (orientation u^i * (f (s.radial x) * s.radial x^i)) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro x _
      simp only [pull,s.radial_tau x,mul_pow,smul_eq_mul]
      ring
    _ = _ := by
      rw [s.subst_radial (g:=fun r => orientation u^i * (f r * r^i)) (by fun_prop) hT he,
        integral_const_mul,hm i hi,mul_neg,← mul_pow,mul_zero]

theorem pull_energy {f : ℝ → ℝ} (hf : Continuous f) {T : ℝ} (hT : 0 < T)
    (he : s.radial 1 = T) :
    s.energy (s.pull f) = 2 * ∫ r in Icc 0 T, (f r)^2 := by
  rw [energy,← s.subst_radial (g:=fun r => (f r)^2) (by fun_prop) hT he,
    ← integral_const_mul,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  have hp := s.ratio_pos hx
  have hl := s.pos
  simp only [pull,smul_eq_mul,jac]
  field_simp

end Strip

theorem span_end (u : Bool) (T : ℝ) (hT : 0 < T) : (spanStrip u T hT).radial 1 = T := by
  cases u <;> simp [Strip.radial,Strip.tau,Strip.ratio,spanStrip,orientation,Real.log_exp]

def halfAmp (u : Bool) (S : Set ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  1 + ∫ r in S, (f r:ℂ) * osc (freq x) (orientation u * r)

def halfFee (ρ : ℝ) (u : Bool) (S : Set ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  2/π^2 * diffW ρ u x * ‖halfAmp u S f x‖^2

def halfCost (ρ : ℝ) (u : Bool) (S : Set ℝ) (f : ℝ → ℝ) :=
  2 * (∫ r in S, (f r)^2) + ∫ x, halfFee ρ u S f x

theorem Strip.pull_value {u : Bool} (s : Strip u) {f : ℝ → ℝ} (hf : Continuous f)
    {T : ℝ} (hT : 0 < T) (he : s.radial 1 = T) (ρ : ℝ) :
    s.value ρ (s.pull f) = halfCost ρ u (Icc 0 T) f := by
  have hphi : s.phi (s.pull f) = halfAmp u (Icc 0 T) f := by
    ext x
    rw [phi,halfAmp,← s.subst_radial (g:=fun r => (f r:ℂ) * osc (freq x) (orientation u * r))
      (by unfold osc;fun_prop) hT he]
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro z _
    simp only [pull,Complex.ofReal_mul,s.radial_tau z,Complex.real_smul,mul_assoc]
  simp only [value,halfCost,s.pull_energy hf hT he,penalty,halfFee,hphi]

end Comparison

end
end

/-! ## Restore -/
section

noncomputable section
open Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate
open OMA.S_mo_423365_c2
namespace Comparison

open Polynomial
def taper (x : ℝ) := max (1-x) 0
def tap (j : ℕ) (x : ℝ) := taper x * x^j
def fixGram (M : ℕ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j => ∫ x in unitBand, tap j x * x^(i:ℕ)
theorem tap_cont (j : ℕ) : Continuous (tap j) := by unfold tap taper;fun_prop

theorem fixGram_unit (M : ℕ) : IsUnit (fixGram M) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  suffices ∀ v : Fin M → ℝ, (fixGram M).mulVec v = 0 → v = 0 by
    intro v w he
    exact sub_eq_zero.mp (this (v-w) (by rw [Matrix.mulVec_sub,he,sub_self]))
  intro v hv
  let f : ℝ → ℝ := fun x => ∑ j : Fin M, v j * x^(j:ℕ)
  have hf : Continuous f := by unfold f;fun_prop
  have ht : Continuous taper := by unfold taper;fun_prop
  have hg : Continuous (fun x => taper x * f x) := ht.mul hf
  have h0 (i : Fin M) : ∫ x in unitBand, taper x * f x * x^(i:ℕ) = 0 := by
    have he := congrFun hv i
    simp only [fixGram,Matrix.mulVec,dotProduct,Matrix.of_apply,Pi.zero_apply] at he
    simp only [f,Finset.mul_sum,Finset.sum_mul]
    rw [integral_finsetSum]
    · simp only [tap,← integral_mul_const] at he
      refine Eq.trans ?_ he
      apply Finset.sum_congr rfl
      intro j _
      congr 1;ext x;ring
    · intro j _
      exact ContinuousOn.integrableOn_Icc (by fun_prop)
  have hsq : ∫ x in unitBand, taper x * f x * f x = 0 := by
    conv_lhs => arg 2; ext x;rhs;unfold f
    simp only [Finset.mul_sum,mul_left_comm (taper _ * f _) (v _)]
    rw [integral_finsetSum]
    · simp only [integral_const_mul,h0,mul_zero,Finset.sum_const_zero]
    · intro i _
      exact ContinuousOn.integrableOn_Icc (by fun_prop)
  have hn (x : ℝ) : 0 ≤ taper x * f x * f x := by
    rw [mul_assoc]; exact mul_nonneg (le_max_right _ _) (mul_self_nonneg _)
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall hn) (hg.mul hf).continuousOn.integrableOn_Icc).mp hsq
  have he := Measure.eqOn_Icc_of_ae_eq volume zero_ne_one hae (hg.mul hf).continuousOn continuousOn_const
  let p := ∑ i : Fin M, C (v i) * X^(i:ℕ)
  have hp : p = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Ioo_infinite (zero_lt_one' ℝ)).mono
    intro x hx
    have hh : taper x * f x * f x = 0 := he (Ioo_subset_Icc_self hx)
    rw [mul_assoc] at hh
    have hx' : 0 < taper x := lt_of_lt_of_le (sub_pos.mpr hx.2) (le_max_left _ _)
    have hu := mul_self_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hx'.ne')
    simpa only [mem_ofPred_eq,p,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,eval_zero,f] using hu
  funext i
  have hc := congrArg (fun q : Polynomial ℝ => q.coeff i) hp
  simp only [p,finsetSum_coeff,coeff_C_mul,coeff_X_pow,coeff_zero] at hc
  rw [Finset.sum_eq_single i] at hc
  · simpa using hc
  · intro j _ hji
    simp [Ne.symm (Fin.ext_iff.ne.mp hji)]
  · simp

def cutBand (n : ℕ) := Icc (0:ℝ) (n:ℝ)
def ray := Ici (0:ℝ)

theorem cut_lim {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hf : IntegrableOn f ray) : Tendsto (fun n => ∫ r in cutBand n, f r) atTop
      (𝓝 (∫ r in ray, f r)) := by
  have he : (⋃ n, cutBand n) = ray := by
    ext x
    simp only [cutBand,ray,mem_iUnion,mem_Icc,mem_Ici]
    exact ⟨fun ⟨_,h,_⟩ => h,fun hx => (exists_nat_ge x).imp fun _ h => ⟨hx,h⟩⟩
  have h : Monotone cutBand := fun _ _ h => Icc_subset_Icc_right (Nat.cast_le.mpr h)
  rw [← he] at hf ⊢
  exact tendsto_setIntegral_of_monotone (fun _ => measurableSet_Icc) h hf

def restRhs (f : ℝ → ℝ) (M n : ℕ) (i : Fin M) :=
  -(0:ℝ)^(i:ℕ) - ∫ r in cutBand n, f r * r^(i:ℕ)
def restCoef (f : ℝ → ℝ) (M n : ℕ) := (fixGram M)⁻¹.mulVec (restRhs f M n)
def restored (f : ℝ → ℝ) (M n : ℕ) (r : ℝ) :=
  f r + ∑ i : Fin M, restCoef f M n i * tap i r
theorem restored_cont {f : ℝ → ℝ} (hf : Continuous f) (M n : ℕ) :
    Continuous (restored f M n) := hf.add (continuous_finsetSum _ fun i _ => continuous_const.mul (tap_cont i))

def halfMom (S : Set ℝ) (M : ℕ) (f : ℝ → ℝ) :=
  ∀ i < M, (∫ r in S, f r * r^i) = -(0:ℝ)^i

theorem restore_exact {f : ℝ → ℝ} (hf : Continuous f) (M : ℕ) {n : ℕ} (hn : 0 < n) :
    halfMom (cutBand n) M (restored f M n) := by
  intro k hk
  let i : Fin M := ⟨k,hk⟩
  have hh : (fixGram M).mulVec (restCoef f M n) = restRhs f M n := by
    rw [restCoef,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (fixGram_unit M)),Matrix.one_mulVec]
  have hT (j : Fin M) : ∫ r in cutBand n, tap j r * r^k = fixGram M i j := by
    rw [← integral_indicator (show MeasurableSet (cutBand n) from measurableSet_Icc)]
    simp only [fixGram,Matrix.of_apply,i]
    rw [← integral_indicator (show MeasurableSet unitBand from measurableSet_Icc)]
    congr 1
    ext r
    have ht : unitBand ⊆ cutBand n := Icc_subset_Icc_right (by exact_mod_cast hn)
    by_cases h : r ∈ unitBand
    · rw [indicator_of_mem h,indicator_of_mem (ht h)]
    rw [indicator_of_notMem h]
    by_cases h' : r ∈ cutBand n
    · have hr : 1 ≤ r := le_of_not_ge fun hle => h ⟨h'.1,hle⟩
      rw [indicator_of_mem h',tap,taper,max_eq_right (by linarith : 1-r ≤ 0),zero_mul,zero_mul]
    exact indicator_of_notMem h' _
  have hs : (∫ r in cutBand n, (∑ j : Fin M, restCoef f M n j * tap j r) * r^k) =
      restRhs f M n i := by
    rw [← hh]
    simp only [Matrix.mulVec,dotProduct,Finset.sum_mul,mul_assoc]
    rw [integral_finsetSum]
    · simp only [integral_const_mul,hT]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · intro j _
      have := tap_cont j
      exact ContinuousOn.integrableOn_Icc (by fun_prop)
  simp only [restored,add_mul]
  rw [integral_add,hs]
  · dsimp [restRhs,i];ring
  · exact ContinuousOn.integrableOn_Icc (by fun_prop)
  · exact ContinuousOn.integrableOn_Icc (by unfold tap taper;fun_prop)

end Comparison

end
end

/-! ## CutLimit -/
section

noncomputable section
open Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate
open OMA.S_mo_423365_c2
namespace Comparison

structure Decay (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  moment : ∀ j : ℕ, IntegrableOn (fun r => f r * r^j) ray
  square : IntegrableOn (fun r => f r ^ 2) ray

theorem restored_lim {f : ℝ → ℝ} (hf : Decay f) {M : ℕ} (hm : halfMom ray M f) :
    Tendsto (restCoef f M) atTop (𝓝 0) := by
  have hr : Tendsto (restRhs f M) atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have ht := (cut_lim (hf.moment i)).const_sub (-(0:ℝ)^(i:ℕ))
    rw [hm i i.isLt,sub_self] at ht
    exact ht
  have hc : Continuous (fun v : Fin M → ℝ => (fixGram M)⁻¹.mulVec v) :=
    continuous_const.matrix_mulVec continuous_id
  have ht := hc.continuousAt.tendsto.comp hr
  simp only [Matrix.mulVec_zero] at ht
  exact ht

theorem restore_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → ℝ} (hf : Decay f) {M : ℕ} (hm : halfMom ray M f)
    (G : ℝ → ℝ → E) (hc : Continuous (Function.uncurry G))
    (hi : IntegrableOn (fun r => G r (f r)) ray) :
    Tendsto (fun n => ∫ r in cutBand n, G r (restored f M n r)) atTop
      (𝓝 (∫ r in ray, G r (f r))) := by
  let H := fun (v : Fin M → ℝ) (r : ℝ) => G r (f r + ∑ i : Fin M, v i * tap i r) - G r (f r)
  have hcont : Continuous (Function.uncurry H) := by
    have ht := hf.cont
    have hh : Continuous (fun p : (Fin M → ℝ) × ℝ => f p.2 + ∑ i : Fin M, p.1 i * tap i p.2) := by
      unfold tap taper; fun_prop
    exact (hc.comp (continuous_snd.prodMk hh)).sub (hc.comp (continuous_snd.prodMk (ht.comp continuous_snd)))
  have ht := (continuous_parametric_integral_of_continuous (μ:=volume)
    (f:=H) hcont (show IsCompact unitBand from isCompact_Icc)).continuousAt.tendsto.comp
      (restored_lim hf hm)
  have hz : (∫ r in unitBand, H 0 r) = 0 := by simp [H]
  have h := (cut_lim hi).add ht
  rw [hz,add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he : (∫ r in unitBand, H (restCoef f M n) r) =
      ∫ r in cutBand n, H (restCoef f M n) r := by
    rw [← integral_indicator (show MeasurableSet unitBand from measurableSet_Icc),
      ← integral_indicator (show MeasurableSet (cutBand n) from measurableSet_Icc)]
    congr 1
    ext r
    have ht' : unitBand ⊆ cutBand n := Icc_subset_Icc_right (by exact_mod_cast hn)
    by_cases hr : r ∈ unitBand
    · rw [indicator_of_mem hr,indicator_of_mem (ht' hr)]
    rw [indicator_of_notMem hr]
    by_cases hr' : r ∈ cutBand n
    · have hle : 1 ≤ r := le_of_not_ge fun hle => hr ⟨hr'.1,hle⟩
      rw [indicator_of_mem hr']
      simp [H,tap,taper,max_eq_right (by linarith : 1-r ≤ 0)]
    rw [indicator_of_notMem hr']
  change _ + (∫ r in unitBand, H (restCoef f M n) r) = _
  rw [he,← integral_add]
  · simp [H,restored]
  · exact hi.mono_set (fun r hr => hr.1)
  · exact (hcont.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_Icc

theorem Decay.absMoment {f : ℝ → ℝ} (hf : Decay f) (k : ℕ) :
    IntegrableOn (fun r => |r|^k * |f r|) ray := by
  simpa only [IntegrableOn,Real.norm_eq_abs,abs_mul,abs_pow,mul_comm] using (hf.moment k).norm

theorem restored_abs {f : ℝ → ℝ} (hf : Decay f) {M : ℕ} (hm : halfMom ray M f) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∫ r in cutBand n, |r|^k * |restored f M n r| ≤ B := by
  have h := restore_integral hf hm (fun r z => |r|^k * |z|) (by unfold Function.uncurry;fun_prop)
    (hf.absMoment k)
  let L := ∫ r in ray, |r|^k * |f r|
  exact ⟨|L|+1,by positivity,h.eventually_le_const (show L < |L|+1 by linarith [le_abs_self L])⟩

theorem restored_amp {f : ℝ → ℝ} (hf : Decay f) {M : ℕ} (hm : halfMom ray M f)
    (u : Bool) (x : ℝ) :
    Tendsto (fun n => halfAmp u (cutBand n) (restored f M n) x) atTop (𝓝 (halfAmp u ray f x)) := by
  apply Tendsto.const_add
  apply restore_integral hf hm (fun r z => (z:ℂ) * osc (freq x) (orientation u * r))
    (by unfold Function.uncurry osc;fun_prop)
  refine Integrable.mono' (hf.absMoment 0) ?_ ?_
  · have := hf.cont
    unfold osc;fun_prop
  filter_upwards with r
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,osc,Complex.norm_exp_ofReal_mul_I,
    mul_one,pow_zero,one_mul]

end Comparison

end
end

/-! ## RayJets -/
section

noncomputable section
open Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate
open OMA.S_mo_423365_c2
namespace Comparison

def rayTone (f : ℝ → ℝ) (k : ℕ) (y r : ℝ) :=
  (↑(f r * r^k):ℂ) * osc y r

def rayJet (f : ℝ → ℝ) (n k : ℕ) (y : ℝ) :=
  (0:ℂ)^k + ∫ r in cutBand n, rayTone f k y r

theorem rayTone_norm (f : ℝ → ℝ) (k : ℕ) (y r : ℝ) :
    ‖rayTone f k y r‖ = |r|^k * |f r| := by
  rw [rayTone,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_pow,osc,
    Complex.norm_exp_ofReal_mul_I,mul_one,mul_comm]

theorem rayTone_diff (f : ℝ → ℝ) (k : ℕ) (y r : ℝ) :
    HasDerivAt (fun z => rayTone f k z r) (Complex.I * rayTone f (k+1) y r) y := by
  have hd := (((hasDerivAt_id' y).const_mul r).ofReal_comp.mul_const Complex.I).cexp
  convert! hd.const_mul (↑(f r * r^k):ℂ) using 1
  unfold rayTone osc
  push_cast
  ring

theorem rayJet_diff {f : ℝ → ℝ} (hf : Continuous f) (n k : ℕ) (y : ℝ) :
    HasDerivAt (rayJet f n k) (Complex.I * rayJet f n (k+1) y) y := by
  have hi (j : ℕ) (z : ℝ) : IntegrableOn (rayTone f j z) (cutBand n) :=
    ContinuousOn.integrableOn_Icc (by unfold rayTone osc;fun_prop)
  have ht : HasDerivAt (fun z => ∫ r in cutBand n, rayTone f k z r)
      (∫ r in cutBand n, Complex.I * rayTone f (k+1) y r) y := by
    have hb : IntegrableOn (fun r => |r|^(k+1) * |f r|) (cutBand n) :=
      ContinuousOn.integrableOn_Icc (by fun_prop)
    apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F:=rayTone f k) (F':=fun z r => Complex.I * rayTone f (k+1) z r) (x₀:=y) univ_mem
      (Eventually.of_forall (fun z => (hi k z).1)) (hi k y)
      ((hi (k+1) y).1.const_mul _) _ hb _).2
    · filter_upwards with r
      intro x _
      rw [norm_mul,Complex.norm_I,one_mul,rayTone_norm]
    · filter_upwards with r
      exact fun x _ => rayTone_diff f k x r
  rw [integral_const_mul] at ht
  rw [rayJet,zero_pow (Nat.succ_ne_zero k),zero_add]
  exact ht.const_add _

theorem rayJet_zero {M n : ℕ} {f : ℝ → ℝ} (hm : halfMom (cutBand n) M f) :
    ∀ k < M, rayJet f n k 0 = 0 := by
  intro k hk
  simp only [rayJet,rayTone,osc,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one]
  have hi : (∫ r in cutBand n, (↑(f r * r^k):ℂ)) = ↑(∫ r in cutBand n, f r * r^k) :=
    integral_ofReal (𝕜:=ℂ) (f:=fun r => f r * r^k)
  rw [hi,hm k hk]
  push_cast;ring

theorem rayJet_norm (f : ℝ → ℝ) (n k : ℕ) (y : ℝ) :
    ‖rayJet f n k y‖ ≤ 1 + ∫ r in cutBand n, |r|^k * |f r| := by
  rw [rayJet]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · exact pow_le_one₀ (norm_nonneg (0:ℂ)) (by simp) (n:=k) |>.trans' (by rw [norm_pow])
  · exact (norm_integral_le_integral_norm _).trans_eq (by simp only [rayTone_norm])

theorem amp_as_jet (u : Bool) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    halfAmp u (cutBand n) f x = rayJet f n 0 (orientation u * freq x) := by
  simp only [halfAmp,rayJet,pow_zero,rayTone,mul_one]
  congr 1
  congr 1
  ext r
  rw [osc,osc,show orientation u * r * freq x = r*(orientation u*freq x) by ring]

end Comparison

end
end

/-! ## RayBounds -/
section


noncomputable section
open Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate
open OMA.S_mo_423365_c2
namespace Comparison

theorem restored_bounds {f : ℝ → ℝ} (hf : Decay f) {M : ℕ} (hm : halfMom ray M f)
    (u : Bool) :
    ∃ K L : ℝ, 0 ≤ K ∧ 0 ≤ L ∧ ∀ᶠ n in atTop, ∀ x : ℝ,
      ‖halfAmp u (cutBand n) (restored f M n) x‖ ≤ K ∧
      ‖halfAmp u (cutBand n) (restored f M n) x‖ ≤ L * |x|^M := by
  obtain ⟨a,ha,ha'⟩ := restored_abs hf hm 0
  obtain ⟨b,hb,hb'⟩ := restored_abs hf hm M
  refine ⟨1+a,(1+b)*(scale/2)^M,by positivity,by unfold scale;positivity,?_⟩
  filter_upwards [ha',hb',eventually_gt_atTop 0] with n hn hn' hn0
  intro x
  rw [amp_as_jet]
  refine ⟨(rayJet_norm _ n 0 _).trans (add_le_add le_rfl hn),?_⟩
  have h : |orientation u * freq x| = scale/2 * |x| := by
    rw [abs_mul,freq_abs];cases u <;> simp [orientation]
  have ht := vanish_bound _ (rayJet_diff (restored_cont hf.cont M n) n) M
    (rayJet_zero (restore_exact hf.cont M hn0)) (by positivity : 0 ≤ 1+b)
    (R:=|orientation u * freq x|) (fun z _ => (rayJet_norm _ _ _ z).trans (add_le_add le_rfl hn'))
      (orientation u * freq x) le_rfl
  rw [h,mul_pow,← mul_assoc] at ht
  exact ht

theorem fee_dom {ρ : ℝ} (hρ : -1 < ρ) (u : Bool) {M : ℕ} (hp : |ρ| ≤ (M:ℝ)*2)
    (K L : ℝ) :
    ∃ W : ℝ → ℝ, Integrable W ∧ ∀ x : ℝ, x ≠ 0 → ∀ z : ℂ, ‖z‖ ≤ K → ‖z‖ ≤ L * |x|^M →
      |2/π^2 * diffW ρ u x * ‖z‖^2| ≤ W x := by
  obtain ⟨R,h1,h2⟩ := ((radius_limit.eventually (eventually_ge_atTop 1)).and
    (radius_limit.eventually (eventually_ge_atTop (gauge ρ)))).exists
  let A := 1+(2/scale)^2
  have hA : 0 < A := by unfold A;positivity
  have hg := gauge_positive hρ
  let W₀ := fun x => 2/π^2 * |mask ρ u M x| * L^2
  let W₁ := fun x : ℝ => (2/π^2*(2*gauge ρ*A)*K^2) * (1+x^2)⁻¹
  have hW₀ : Integrable ((box R).indicator W₀) := by
    rw [integrable_indicator_iff (show MeasurableSet (box R) from measurableSet_Icc)]
    exact ((continuous_const.mul (mask_cont hρ u hp).abs).mul continuous_const).continuousOn.integrableOn_Icc
  have hW₁ : Integrable W₁ := integrable_inv_one_add_sq.const_mul _
  refine ⟨_,hW₀.add hW₁,?_⟩
  intro x hx' z hz hz'
  rw [Pi.add_apply,abs_mul,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2/π^2),
    abs_of_nonneg (sq_nonneg ‖z‖)]
  by_cases hx : x ∈ box R
  · rw [indicator_of_mem hx]
    apply le_add_of_le_of_nonneg _ (by unfold W₁;positivity)
    apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz' 2) (by positivity))
    unfold W₀
    rw [mask_eq ρ u M hx',abs_mul,abs_of_nonneg (by positivity : 0 ≤ |x|^(M*2)),
      mul_pow,pow_mul]
    exact le_of_eq (by ring)
  rw [indicator_of_notMem hx,zero_add]
  have hx'' : (R:ℝ) ≤ |x| := le_of_not_gt fun h => hx (abs_le.mp h.le)
  have hs : radius R ≤ argY x := by
    unfold radius argY zed scale
    rw [abs_of_nonneg (Nat.cast_nonneg R)]
    gcongr
  have hy := h1.trans hs
  have hy' : 0 < argY x := by linarith
  have hle : 1+x^2 ≤ A*(argY x)^2 := by
    have h : (2/scale) * argY x = |x| := by unfold scale argY zed scale;field_simp
    unfold A
    rw [add_mul,one_mul,← mul_pow,h,sq_abs]
    nlinarith
  have hw := multiplier_decay hρ hy (by nlinarith)
  have hu : |diffW ρ u x| ≤ 2*gauge ρ*A/(1+x^2) := by
    apply le_trans (b:=2*gauge ρ/(argY x)^2)
    · cases u
      · exact hw.1
      · exact hw.2
    rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc (2*gauge ρ)]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  unfold W₁
  exact le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hu (by positivity))
    (pow_le_pow_left₀ (norm_nonneg _) hz 2) (by positivity) (by positivity))
    (le_of_eq (by ring))

theorem cutFee_meas {ρ : ℝ} (hρ : -1 < ρ) (u : Bool) (n : ℕ) {f : ℝ → ℝ}
    (hf : Continuous f) : Measurable (halfFee ρ u (cutBand n) f) := by
  have hm : Measurable (diffW ρ u) := by
    cases u
    · exact ((weight_meas ρ).div (ref_meas hρ)).sub measurable_const
    · exact ((ref_meas hρ).div (weight_meas ρ)).sub measurable_const
  have hc : Continuous (halfAmp u (cutBand n) f) := by
    apply continuous_const.add
    exact continuous_parametric_integral_of_continuous
      (f:=fun x r => (f r:ℂ) * osc (freq x) (orientation u * r))
      (by unfold Function.uncurry osc freq zed;fun_prop) isCompact_Icc
  exact (measurable_const.mul hm).mul (hc.norm.measurable.pow_const (2:ℕ))

end Comparison

end
end

/-! ## HalfTransfer -/
section

noncomputable section
open Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate
open OMA.S_mo_423365_c2
namespace Comparison

theorem truncation_cost {ρ : ℝ} (hρ : -1 < ρ) (u : Bool)
    {f : ℝ → ℝ} (hf : Decay f) {M : ℕ} (hm : halfMom ray M f) (hp : |ρ| ≤ (M:ℝ)*2) :
    Tendsto (fun n => halfCost ρ u (cutBand n) (restored f M n)) atTop (𝓝 (halfCost ρ u ray f)) := by
  obtain ⟨K,L,_,_,hb⟩ := restored_bounds hf hm u
  obtain ⟨W,hW,hw⟩ := fee_dom hρ u hp K L
  have he := restore_integral hf hm (fun _ z => z^2) (by unfold Function.uncurry;fun_prop) hf.square
  apply (he.const_mul 2).add
  apply tendsto_integral_filter_of_dominated_convergence W
  · filter_upwards with n
    exact (cutFee_meas hρ u n (restored_cont hf.cont M n)).aestronglyMeasurable
  · filter_upwards [hb] with n hn
    filter_upwards [volume.ae_ne (0:ℝ)] with x hx
    rw [Real.norm_eq_abs]
    exact hw x hx _ (hn x).1 (hn x).2
  · exact hW
  · filter_upwards with x
    exact ((restored_amp hf hm u x).norm.pow 2).const_mul _

theorem realize_halfline {ρ c : ℝ} (hρ : -1 < ρ) {u : Bool}
    (h : ∀ ε : ℝ, 0 < ε → ∃ (M : ℕ) (f : ℝ → ℝ), Decay f ∧ halfMom ray M f ∧
      |ρ| ≤ (M:ℝ)*2 ∧ halfCost ρ u ray f < c + ε) :
    Build ρ u c := by
  apply realize_values hρ
  intro ε hε
  obtain ⟨M,f,hf,hm,hp,hv⟩ := h ε hε
  obtain ⟨n,hn,hc⟩ := ((eventually_gt_atTop 0).and
    ((truncation_cost hρ u hf hm hp).eventually_lt_const hv)).exists
  have hT : 0 < (n:ℝ) := by positivity
  let s := spanStrip u n hT
  have he := span_end u n hT
  have hg := restored_cont hf.cont M n
  exact ⟨s,M,s.pull (restored f M n),s.pull_cont hg,s.pull_moments hg hT he
    (restore_exact hf.cont M hn),hp,(s.pull_value hg hT he ρ).trans_lt hc⟩

end Comparison

end
end

/-! ## LogScale -/
section

noncomputable section
open Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate
open OMA.S_mo_423365_c2
namespace Comparison

def logRatio (ρ x : ℝ) := ρ * Real.log |x| - 2*|x| - Real.log (refWeight ρ x)

theorem ref_continuous {ρ : ℝ} (hρ : -1 < ρ) : Continuous (refWeight ρ) :=
  continuous_const.mul ((gamma_freq_cont hρ).norm.pow 2)

theorem logRatio_eq {ρ : ℝ} (hρ : -1 < ρ) {x : ℝ} (hx : x ≠ 0) :
    logRatio ρ x = Real.log (weight ρ x / refWeight ρ x) := by
  have hw : weight ρ x = |x|^ρ * Real.exp (-2*|x|) := rfl
  have ha := abs_pos.mpr hx
  rw [hw,Real.log_div (by positivity) (ref_positive hρ x).ne',
    Real.log_mul (by positivity) (by positivity),Real.log_rpow ha,Real.log_exp,logRatio]
  ring

theorem weight_from_log {ρ : ℝ} (hρ : -1 < ρ) (u : Bool) {x : ℝ} (hx : x ≠ 0) :
    diffW ρ u x + 1 = Real.exp (-(orientation u * logRatio ρ x)) := by
  have hw : weight ρ x = |x|^ρ * Real.exp (-2*|x|) := rfl
  have ha := abs_pos.mpr hx
  have hg : 0 < weight ρ x / refWeight ρ x := div_pos (hw.symm ▸ (by positivity :
    (0:ℝ) < |x|^ρ * Real.exp (-2*|x|))) (ref_positive hρ x)
  rw [logRatio_eq hρ hx,diffW,sub_add_cancel]
  cases u <;> simp only [orientation,Bool.false_eq_true,if_false,if_true,neg_one_mul,
    one_mul,neg_neg,Real.exp_neg,Real.exp_log hg,inv_div]

def tailK (ρ : ℝ) := gauge ρ * (1+(2/scale)^2)

theorem logRatio_tail {ρ : ℝ} (hρ : -1 < ρ) {x : ℝ} (hy : 1 ≤ argY x) :
    |logRatio ρ x| ≤ tailK ρ / (1+x^2) := by
  have hg := gauge_positive hρ
  have ha : 0 < argY x := by linarith
  have hx : x ≠ 0 := by intro h; simp [argY,zed,h] at hy;linarith
  have hle : 1+x^2 ≤ (1+(2/scale)^2)*(argY x)^2 := by
    have h : (2/scale) * argY x = |x| := by unfold scale argY zed scale;field_simp
    rw [add_mul,one_mul,← mul_pow,h,sq_abs]
    nlinarith
  rw [logRatio_eq hρ hx]
  apply (log_weight hρ hy).trans
  rw [tailK,div_le_div_iff₀ (by positivity) (by positivity),mul_assoc]
  exact mul_le_mul_of_nonneg_left hle hg.le

theorem logRatio_int {ρ : ℝ} (hρ : -1 < ρ) : Integrable (logRatio ρ) := by
  obtain ⟨R,h1⟩ := (radius_limit.eventually (eventually_ge_atTop 1)).exists
  rw [← integrableOn_univ,← union_compl_self (box R),integrableOn_union]
  have hc : Continuous (fun x => Real.log (refWeight ρ x)) :=
    (ref_continuous hρ).log fun x => (ref_positive hρ x).ne'
  constructor
  · have ht : IntegrableOn Real.log (box R) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by simp : -(R:ℝ) ≤ R)).mp
        intervalIntegral.intervalIntegrable_log'
    unfold logRatio; simp only [Real.log_abs]
    exact ((ht.const_mul ρ).sub (ContinuousOn.integrableOn_Icc (f:=fun x : ℝ => 2*|x|) (by fun_prop))).sub
      hc.continuousOn.integrableOn_Icc
  · apply Integrable.mono' ((integrable_inv_one_add_sq.const_mul (tailK ρ)).integrableOn)
    · exact (show Measurable (logRatio ρ) by unfold logRatio;have := ref_continuous hρ;fun_prop).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (show MeasurableSet (box R)ᶜ from measurableSet_Icc.compl)] with x hx
    have hx' : (R:ℝ) ≤ |x| := le_of_not_gt fun h => hx (abs_le.mp h.le)
    rw [Real.norm_eq_abs,← div_eq_mul_inv]
    apply logRatio_tail hρ
    apply h1.trans
    unfold radius argY zed scale
    rw [abs_of_nonneg (Nat.cast_nonneg R)]
    gcongr

def small (n : ℕ) := ((n:ℝ)+2)⁻¹
def window (n : ℕ) (x : ℝ) := min 1 (max ((n:ℝ)+1-|x|) 0)
def tiny (n : ℕ) (x : ℝ) := small n * (1+x^2)⁻¹
def clip (n : ℕ) (x : ℝ) := Real.log (max |x| (small n)) - Real.log |x|
def targetLog (ρ : ℝ) (u : Bool) (n : ℕ) (x : ℝ) :=
  orientation u * (window n x *
    (ρ * Real.log (max |x| (small n)) - 2*|x| - Real.log (refWeight ρ x)))

theorem small_pos (n : ℕ) : 0 < small n := by unfold small;positivity
theorem small_le (n : ℕ) : small n ≤ 1/2 := by
  rw [small,← one_div];gcongr;linarith [(Nat.cast_nonneg (α:=ℝ) n)]
theorem small_lim : Tendsto small atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
theorem win_bounds (n : ℕ) (x : ℝ) : 0 ≤ window n x ∧ window n x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_right _ _),min_le_left _ _⟩
theorem win_one {n : ℕ} {x : ℝ} (h : |x| ≤ n) : window n x = 1 :=
  min_eq_left (le_max_of_le_left (by linarith))
theorem tiny_bound (n : ℕ) (x : ℝ) : 0 < tiny n x ∧ tiny n x ≤ small n := by
  have hp := small_pos n
  exact ⟨by unfold tiny;positivity,mul_le_of_le_one_right hp.le
    (inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x]))⟩

theorem smooth_log {ρ : ℝ} (hρ : -1 < ρ) (u : Bool) (n : ℕ) :
    ∃ L : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) L ∧ HasCompactSupport L ∧ Function.Even L ∧
      ∀ x, |L x - targetLog ρ u n x| ≤ tiny n x := by
  have ht : Continuous (targetLog ρ u n) := by
    have hh : Continuous (fun x => Real.log (refWeight ρ x)) :=
      (ref_continuous hρ).log fun x => (ref_positive hρ x).ne'
    have hl : Continuous (fun x : ℝ => Real.log (max |x| (small n))) :=
      (continuous_id.abs.max continuous_const).log fun _ =>
        (lt_of_lt_of_le (small_pos n) (le_max_right _ _)).ne'
    unfold targetLog window;fun_prop
  have he : Function.Even (targetLog ρ u n) := by
    intro x
    unfold targetLog window
    rw [abs_neg,show refWeight ρ (-x) = refWeight ρ x from density_even _ _ _]
  have hε : Continuous (tiny n) :=
    continuous_const.mul (((continuous_const (y:=(1:ℝ))).add (continuous_id.pow 2)).inv₀ (by intro x; change (1:ℝ)+x^2 ≠ 0;positivity))
  obtain ⟨g,hg,ha,hs⟩ := ht.exists_contDiff_approx ⊤ hε (fun x => (tiny_bound n x).1)
  refine ⟨fun x => (g x+g (-x))/2,by fun_prop,?_,fun x => by simp [add_comm],?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a:=-((n:ℝ)+1)) (b:=(n:ℝ)+1))
    intro x hx
    by_contra h
    have hh : (n:ℝ)+1 < |x| := lt_of_not_ge fun hle => h (abs_le.mp hle)
    have hz : targetLog ρ u n x = 0 := by
      simp [targetLog,window,max_eq_right (by linarith : (n:ℝ)+1-|x| ≤ 0)]
    have hr : g x = 0 := by by_contra hg';exact hs hg' hz
    have hl : g (-x) = 0 := by by_contra hg';exact hs hg' ((he x).trans hz)
    exact hx (by simp [hr,hl])
  · intro x
    have h := ha x
    have h' := ha (-x)
    rw [Real.dist_eq] at h
    rw [Real.dist_eq,he x,show tiny n (-x) = tiny n x by simp [tiny]] at h'
    rw [abs_le]
    constructor <;> linarith [(abs_lt.mp h).1,(abs_lt.mp h).2,(abs_lt.mp h').1,(abs_lt.mp h').2]

end Comparison

end
end

/-! ## ClipControl -/
section

noncomputable section
open Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate
open OMA.S_mo_423365_c2
namespace Comparison

def spill (ρ : ℝ) (n : ℕ) (x : ℝ) := tiny n x + (1-window n x)*|logRatio ρ x|
def damp (δ : ℝ) (M : ℕ) (x : ℝ) := (x^2/(δ^2+x^2))^M

theorem clip_bound (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    0 ≤ clip n x ∧ clip n x ≤ |Real.log x| := by
  unfold clip
  have hh := abs_pos.mpr hx
  refine ⟨sub_nonneg.mpr (Real.log_le_log hh (le_max_left _ _)),?_⟩
  rcases le_total (small n) |x| with h|h
  · rw [max_eq_left h,sub_self]; exact abs_nonneg _
  · rw [max_eq_right h,Real.log_abs]
    have hh' := Real.log_nonpos (small_pos n).le (by linarith [small_le n])
    linarith [neg_le_abs (Real.log x)]

theorem damp_clip (n M : ℕ) {x : ℝ} (hx : x ≠ 0) :
    Real.exp ((M:ℝ)*2*clip n x) * damp (small n) M x ≤ 1 := by
  have hp := abs_pos.mpr hx
  have hδ := small_pos n
  rw [mul_assoc,Real.exp_nat_mul,damp,← mul_pow]
  apply pow_le_one₀ (by positivity)
  rw [two_mul,Real.exp_add,← sq,clip,Real.exp_sub,
    Real.exp_log (lt_of_lt_of_le hp (le_max_left _ _)),Real.exp_log hp,div_pow,sq_abs,
    show max |x| (small n)^2 / x^2 * (x^2 / (small n^2+x^2)) =
      max |x| (small n)^2 / (small n^2+x^2) by field_simp]
  apply (div_le_one (by positivity)).mpr
  rcases le_total |x| (small n) with h|h
  · rw [max_eq_right h]; nlinarith [sq_nonneg x]
  · rw [max_eq_left h,sq_abs]; nlinarith [sq_nonneg (small n)]

theorem target_gap (ρ : ℝ) (u : Bool) (n : ℕ) (x : ℝ) :
    targetLog ρ u n x - orientation u * logRatio ρ x =
      orientation u * (window n x * (ρ * clip n x) - (1-window n x)*logRatio ρ x) := by
  unfold targetLog logRatio clip
  ring

theorem smooth_gap {ρ : ℝ} {u : Bool} {n : ℕ} {L : ℝ → ℝ}
    (hl : ∀ x, |L x - targetLog ρ u n x| ≤ tiny n x) {x : ℝ} (hx : x ≠ 0) :
    |L x - orientation u * logRatio ρ x| ≤ spill ρ n x + |ρ| *clip n x := by
  have h := abs_sub_le (L x) (targetLog ρ u n x) (orientation u * logRatio ρ x)
  rw [target_gap,abs_mul,show |orientation u| = 1 by cases u <;> simp [orientation],one_mul] at h
  obtain ⟨ha,hb⟩ := win_bounds n x
  have hg := (abs_sub (window n x * (ρ * clip n x)) ((1-window n x)*logRatio ρ x))
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg (clip_bound n hx).1,
    abs_of_nonneg (sub_nonneg.mpr hb)] at hg
  have hh := mul_le_of_le_one_left (mul_nonneg (abs_nonneg ρ) (clip_bound n hx).1) hb
  unfold spill
  linarith [hl x]

theorem spill_nonneg (ρ : ℝ) (n : ℕ) (x : ℝ) : 0 ≤ spill ρ n x :=
  add_nonneg (tiny_bound n x).1.le (mul_nonneg (sub_nonneg.mpr (win_bounds n x).2) (abs_nonneg _))

theorem spill_limit {ρ : ℝ} (hρ : -1 < ρ) :
    Tendsto (fun n => ∫ x, spill ρ n x) atTop (𝓝 0) := by
  have h : Tendsto (fun n => ∫ x, spill ρ n x) atTop (𝓝 (∫ _x : ℝ, (0:ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun x => (1+x^2)⁻¹ + |logRatio ρ x|)
    · filter_upwards with n
      have := ref_continuous hρ
      exact (show Measurable (spill ρ n) by unfold spill tiny window logRatio;fun_prop).aestronglyMeasurable
    · filter_upwards with n
      filter_upwards with x
      rw [Real.norm_eq_abs,abs_of_nonneg (spill_nonneg _ _ _)]
      exact add_le_add (mul_le_of_le_one_left (by positivity) (by linarith [small_le n]))
        (mul_le_of_le_one_left (abs_nonneg _) (by linarith [(win_bounds n x).1]))
    · exact integrable_inv_one_add_sq.add (logRatio_int hρ).abs
    · filter_upwards with x
      have ht := small_lim.mul_const (1+x^2)⁻¹
      rw [zero_mul] at ht
      apply ht.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |x|)] with n hn
      rw [spill,win_one hn,sub_self,zero_mul,add_zero,tiny]
  simpa only [integral_zero] using h

theorem spill_int {ρ : ℝ} (hρ : -1 < ρ) (n : ℕ) : Integrable (spill ρ n) := by
  apply (integrable_inv_one_add_sq.const_mul (small n)).add
  apply (logRatio_int hρ).abs.bdd_mul (c:=1)
  · unfold window;fun_prop
  filter_upwards with x
  obtain ⟨ha,hb⟩ := win_bounds n x
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hb)]
  linarith

theorem spill_small {ρ : ℝ} (hρ : -1 < ρ) :
    ∀ᶠ n in atTop, ∀ x, spill ρ n x ≤ 1 := by
  filter_upwards [radius_limit.eventually (eventually_ge_atTop 1),
    radius_limit.eventually (eventually_ge_atTop (2*gauge ρ))] with n h1 hg
  intro x
  have hs := (tiny_bound n x).2.trans (small_le n)
  unfold spill
  by_cases hx : |x| ≤ n
  · rw [win_one hx,sub_self,zero_mul,add_zero];linarith
  have ha : radius n ≤ argY x := by
    have h : (n:ℝ) ≤ |x| := le_of_not_ge hx
    unfold radius argY zed scale
    rw [abs_of_nonneg (Nat.cast_nonneg n)]
    gcongr
  have hy := h1.trans ha
  have hn : x ≠ 0 := by intro h; simp [argY,zed,h] at hy;linarith
  have hh : |logRatio ρ x| ≤ 1/2 := by
    rw [logRatio_eq hρ hn]
    apply (log_weight hρ hy).trans
    rw [div_le_iff₀ (by have : 0 < argY x := (by linarith); positivity)]
    nlinarith
  have h := mul_le_of_le_one_left (abs_nonneg (logRatio ρ x))
    (by linarith [(win_bounds n x).1] : 1-window n x ≤ 1)
  linarith

theorem clipped_upper {ρ : ℝ} (hρ : -1 < ρ) {u : Bool} {n M : ℕ} {L : ℝ → ℝ}
    (hl : ∀ x, |L x - targetLog ρ u n x| ≤ tiny n x) (hp : |ρ| ≤ (M:ℝ)*2)
    (hs : ∀ x, spill ρ n x ≤ 1) {x : ℝ} (hx : x ≠ 0) :
    (diffW ρ u x+1) * (Real.exp (L x)*damp (small n) M x) - 1 ≤ 2 * spill ρ n x := by
  have hu := (le_abs_self _).trans ((smooth_gap hl hx).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hp (clip_bound n hx).1)))
  have ha := spill_nonneg ρ n x
  have h := Real.abs_exp_sub_one_le (by rw [abs_of_nonneg ha];exact hs x : |spill ρ n x| ≤ 1)
  rw [abs_of_nonneg ha] at h
  rw [weight_from_log hρ u hx,← mul_assoc,← Real.exp_add,neg_add_eq_sub]
  apply le_trans _ ((le_abs_self _).trans h)
  refine sub_le_sub ?_ le_rfl
  calc
    _ ≤ Real.exp (spill ρ n x + (M:ℝ)*2*clip n x) * damp (small n) M x :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hu) (by unfold damp;positivity)
    _ ≤ _ := by
      rw [Real.exp_add,mul_assoc]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (damp_clip n M hx)

end Comparison

end
end

/-! ## LogLimit -/
section

noncomputable section
open Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate
open OMA.S_mo_423365_c2
namespace Comparison

theorem log_limit {ρ : ℝ} (hρ : -1 < ρ) {u : Bool} {L : ℕ → ℝ → ℝ}
    (hc : ∀ n, Continuous (L n))
    (hl : ∀ n x, |L n x - targetLog ρ u n x| ≤ tiny n x) :
    Tendsto (fun n => ∫ x, L n x) atTop (𝓝 (orientation u * ∫ x, logRatio ρ x)) := by
  let H := (Icc (-1:ℝ) 1).indicator (fun x => |Real.log x|)
  have hi : Integrable H := by
    unfold H
    rw [integrable_indicator_iff measurableSet_Icc]
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : -(1:ℝ) ≤ 1)).mp
        intervalIntegral.intervalIntegrable_log').abs
  have hu := (logRatio_int hρ).const_mul (orientation u)
  rw [← integral_const_mul]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun x => (1+x^2)⁻¹ + |logRatio ρ x| + |ρ| * H x + |orientation u * logRatio ρ x|)
  · exact Eventually.of_forall fun n => (hc n).aestronglyMeasurable
  · filter_upwards with n
    filter_upwards [volume.ae_ne (0:ℝ)] with x hx
    have hclip : clip n x ≤ H x := by
      by_cases h : x ∈ Icc (-1:ℝ) 1
      · rw [show H x = |Real.log x| from indicator_of_mem h _]
        exact (clip_bound n hx).2
      · have hx' : 1 ≤ |x| := le_of_not_gt fun hl' => h (abs_le.mp hl'.le)
        unfold H clip
        rw [indicator_of_notMem h, max_eq_left (by linarith [small_le n]),sub_self]
    have hs : spill ρ n x ≤ (1+x^2)⁻¹ + |logRatio ρ x| := by
      unfold spill tiny
      exact add_le_add (mul_le_of_le_one_left (by positivity) (by linarith [small_le n]))
        (mul_le_of_le_one_left (abs_nonneg _) (by linarith [(win_bounds n x).1]))
    rw [Real.norm_eq_abs]
    apply sub_le_iff_le_add.mp
    exact (abs_sub_abs_le_abs_sub (L n x) (orientation u * logRatio ρ x)).trans
      ((smooth_gap (hl n) hx).trans (add_le_add hs (mul_le_mul_of_nonneg_left hclip (abs_nonneg ρ))))

  · exact ((integrable_inv_one_add_sq.add (logRatio_int hρ).abs).add (hi.const_mul _)).add hu.abs
  · filter_upwards [volume.ae_ne (0:ℝ)] with x hx
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [small_lim.eventually_lt_const hε,
      small_lim.eventually_lt_const (abs_pos.mpr hx),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |x|)] with n hn ha hb
    have ht := hl n x
    rw [targetLog,win_one hb,one_mul,max_eq_left ha.le] at ht
    rw [Real.dist_eq]
    exact ht.trans_lt ((tiny_bound _ _).2.trans_lt hn)

def surplus (L : ℝ → ℝ) (δ : ℝ) (M : ℕ) (x : ℝ) :=
  Real.exp (L x) * damp δ M x - 1

theorem surplus_integrable {L : ℝ → ℝ} (hc : Continuous L) (hs : HasCompactSupport L)
    {δ : ℝ} (hδ : 0 < δ) (M : ℕ) : Integrable (surplus L δ M) := by
  have ht : Continuous (damp δ M) := by unfold damp;fun_prop (disch:=intros;positivity)
  have hp : HasCompactSupport (fun x => Real.exp (L x)-1) := by
    apply hs.mono
    intro x hx
    simp only [Function.mem_support] at hx ⊢
    intro h;exact hx (by simp [h])
  have h1 : Integrable (fun x => (Real.exp (L x)-1)*damp δ M x) :=
    (((Real.continuous_exp.comp hc).sub continuous_const).mul ht).integrable_of_hasCompactSupport (hp.mul_right)
  have h2 : Integrable (fun x => damp δ M x - 1) := by
    apply (integrable_inv_one_add_sq.const_mul ((M:ℝ)*(1+δ^2))).mono'
      (ht.sub continuous_const).aestronglyMeasurable
    filter_upwards with x
    let a := x^2/(δ^2+x^2)
    have ha : 0 ≤ a := by unfold a;positivity
    have hb : a ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
    have hg : 1-a^M ≤ (M:ℝ)*(1-a) := by
      have hh := one_add_mul_le_pow (show -2 ≤ a-1 by linarith) M
      rw [add_sub_cancel] at hh
      linarith
    have hh : 1-a ≤ (1+δ^2)/(1+x^2) := by
      unfold a
      field_simp
      nlinarith [sq_nonneg x,sq_nonneg (δ^2)]
    change ‖a^M-1‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (pow_le_one₀ ha hb)),neg_sub]
    apply hg.trans
    exact (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg M)).trans_eq (by ring)
  convert! h1.add h2 using 1
  ext x
  simp only [surplus,Pi.add_apply]
  ring

end Comparison

end
end

/-! ## AutoPower -/
section

noncomputable section
open Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate
open OMA.S_mo_423365_c2
namespace Comparison

open scoped FourierTransform

def causal (f : ℝ → ℝ) := ray.indicator (fun x => (f x:ℂ))
def mirrorC (f : ℝ → ℝ) (x : ℝ) := causal f (-x)
def corr (f : ℝ → ℝ) := convolution (causal f) (mirrorC f) (ContinuousLinearMap.mul ℂ ℂ) volume
def pairKernel (f : ℝ → ℝ) (t : ℝ) := (f |t|:ℂ) + corr f t

theorem causal_int {f : ℝ → ℝ} (hf : Decay f) : Integrable (causal f) := by
  rw [causal,integrable_indicator_iff (show MeasurableSet ray from measurableSet_Ici)]
  have h := hf.moment 0
  simp only [pow_zero,mul_one] at h
  exact h.ofReal

theorem even_ae (f : ℝ → ℝ) :
    (fun t => (f |t|:ℂ)) =ᵐ[volume] (causal f + mirrorC f) := by
  filter_upwards [volume.ae_ne (0:ℝ)] with t ht
  rcases lt_or_gt_of_ne ht with h|h
  · simp [causal,mirrorC,ray,abs_of_neg h,h.not_ge,h.le]
  · simp [causal,mirrorC,ray,abs_of_pos h,h.le,h.not_ge]

theorem corr_int {f : ℝ → ℝ} (hf : Decay f) : Integrable (corr f) :=
  ((causal_int hf).convolution_integrand (ContinuousLinearMap.mul ℂ ℂ)
    (causal_int hf).comp_neg).integral_prod_left

theorem pair_int {f : ℝ → ℝ} (hf : Decay f) : Integrable (pairKernel f) :=
  (((causal_int hf).add (causal_int hf).comp_neg).congr (even_ae f).symm).add (corr_int hf)

theorem pair_cont {f : ℝ → ℝ} (hf : Decay f) {B : ℝ} (hb : ∀ t ∈ ray, |f t| ≤ B) :
    ContinuousAt (pairKernel f) 0 := by
  apply (Complex.continuous_ofReal.comp (hf.cont.comp continuous_id.abs)).continuousAt.add
  have hc : Measurable (causal f) :=
    (Complex.measurable_ofReal.comp hf.cont.measurable).indicator measurableSet_Ici
  have hm : Measurable (mirrorC f) := hc.comp measurable_neg
  apply continuousAt_of_dominated (F:=fun x r => causal f r * mirrorC f (x-r))
    (bound:=fun r => ‖causal f r‖ * B)
  · filter_upwards with x
    exact (hc.mul (hm.comp (by fun_prop : Measurable (fun t : ℝ => x-t)))).aestronglyMeasurable
  · filter_upwards with x
    filter_upwards with r
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    unfold mirrorC causal
    by_cases h : -(x-r) ∈ ray
    · rw [indicator_of_mem h,Complex.norm_real,Real.norm_eq_abs];exact hb _ h
    rw [indicator_of_notMem h,norm_zero]
    exact (abs_nonneg _).trans (hb 0 (mem_Ici.mpr le_rfl))
  · exact (causal_int hf).norm.mul_const _
  · filter_upwards [volume.ae_ne (0:ℝ)] with r hr
    apply continuousAt_const.mul
    rcases lt_or_gt_of_ne hr with h|h
    · apply (continuousAt_const (y:=(0:ℂ))).congr
      filter_upwards [lt_mem_nhds h] with x hx
      exact (indicator_of_notMem (show -(x-r) ∉ ray from
        notMem_Ici.mpr (by linarith)) (fun x => (f x:ℂ))).symm
    · have ht : Continuous (fun x => (f (-(x-r)):ℂ)) :=
        Complex.continuous_ofReal.comp (hf.cont.comp (by fun_prop))
      apply ht.continuousAt.congr
      filter_upwards [gt_mem_nhds h] with x hx
      exact (indicator_of_mem (show -(x-r) ∈ ray from
        mem_Ici.mpr (by linarith)) (fun x => (f x:ℂ))).symm

theorem pair_at_zero (f : ℝ → ℝ) :
    pairKernel f 0 = (↑(f 0 + ∫ r in ray, (f r)^2):ℂ) := by
  rw [pairKernel,abs_zero,Complex.ofReal_add]
  congr 1
  rw [corr,convolution]
  have hi : (↑(∫ r in ray, (f r)^2):ℂ) = ∫ r in ray, (↑((f r)^2):ℂ) :=
    (integral_ofReal (𝕜:=ℂ) (f:=fun r => (f r)^2)).symm
  rw [hi,← integral_indicator (show MeasurableSet ray from measurableSet_Ici)]
  congr 1
  ext t
  simp only [ContinuousLinearMap.mul_apply',mirrorC,zero_sub,neg_neg,causal]
  by_cases h : t ∈ ray
  · rw [indicator_of_mem h,indicator_of_mem h,Complex.ofReal_pow,sq]
  · rw [indicator_of_notMem h,indicator_of_notMem h,mul_zero]

theorem mirror_transform (f : ℝ → ℝ) (w : ℝ) : 𝓕 (mirrorC f) w = conj (𝓕 (causal f) w) := by
  rw [Real.fourier_real_eq_integral_exp_smul,Real.fourier_real_eq_integral_exp_smul,
    ← integral_conj,← integral_neg_eq_self _ volume]
  congr 1
  ext r
  have hs : conj (causal f r) = causal f r := by
    by_cases h : r ∈ ray <;> simp [causal,h]
  simp only [mirrorC,neg_neg,smul_eq_mul,map_mul,hs,← Complex.exp_conj]
  congr 2
  simp only [Complex.conj_ofReal,Complex.conj_I]
  push_cast;ring

theorem ft_add (g h : ℝ → ℂ) (hg : Integrable g) (hh : Integrable h) (w : ℝ) :
    𝓕 (g+h) w = 𝓕 g w + 𝓕 h w := by
  have hi (G : ℝ → ℂ) (hi : Integrable G) :
      Integrable (fun r => Complex.exp (↑(-2*π*r*w) * Complex.I) • G r) := by
    apply hi.norm.mono'
    · exact (show Continuous (fun r : ℝ => Complex.exp (↑(-2*π*r*w) * Complex.I)) by
        fun_prop).aestronglyMeasurable.smul hi.1
    filter_upwards with r
    rw [smul_eq_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  simp only [Real.fourier_real_eq_integral_exp_smul,Pi.add_apply,smul_add]
  exact integral_add (hi g hg) (hi h hh)

theorem pair_transform {f : ℝ → ℝ} (hf : Decay f) (w : ℝ) :
    𝓕 (pairKernel f) w = Complex.ofReal (‖1+𝓕 (causal f) w‖^2-1) := by
  have hc := causal_int hf
  have hm : Integrable (mirrorC f) := hc.comp_neg
  have he : 𝓕 (pairKernel f) w = 𝓕 ((causal f + mirrorC f) + corr f) w := by
    rw [Real.fourier_real_eq_integral_exp_smul,Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae
    filter_upwards [even_ae f] with r hr
    rw [pairKernel,hr];rfl
  rw [he,ft_add _ _ (hc.add hm) (corr_int hf),ft_add _ _ hc hm,corr,
    Real.fourier_mul_convolution_eq hc hm,mirror_transform,Complex.ofReal_sub,
    Complex.ofReal_one,Complex.sq_norm,← Complex.mul_conj,map_add,map_one]
  ring

end Comparison

end
end

/-! ## Endpoint -/
section

noncomputable section
open Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate
open OMA.S_mo_423365_c2
namespace Comparison

open scoped FourierTransform

def freqScale (u : Bool) := -orientation u * π^2
theorem scale_abs (u : Bool) : |(freqScale u)⁻¹| = 1/π^2 := by
  cases u <;> simp [orientation,freqScale,abs_inv,one_div]

theorem fourier_ray (u : Bool) (f : ℝ → ℝ) (w : ℝ) :
    1+𝓕 (causal f) w = halfAmp u ray f (freqScale u * w) := by
  rw [halfAmp,Real.fourier_real_eq_integral_exp_smul,
    ← integral_indicator (show MeasurableSet ray from measurableSet_Ici)]
  congr 1
  congr 1
  ext r
  rw [causal,smul_eq_mul]
  by_cases h : r ∈ ray
  · rw [indicator_of_mem h,indicator_of_mem h,osc,mul_comm]
    have he : orientation u * r * freq (freqScale u * w) = -2*π*r*w := by
      cases u <;> simp only [orientation,freqScale,freq,zed,scale,Bool.false_eq_true,if_true,if_false] <;>
        field_simp <;> ring
    rw [he]
  · rw [indicator_of_notMem h,indicator_of_notMem h,mul_zero]

theorem endpoint_energy {f : ℝ → ℝ} (hf : Decay f) {B : ℝ} (hb : ∀ t ∈ ray, |f t| ≤ B)
    (u : Bool) {P : ℝ → ℝ} (hi : Integrable P)
    (hp : ∀ x, ‖halfAmp u ray f x‖^2-1 = P x) :
    f 0 + (∫ r in ray, (f r)^2) = (1/π^2) * ∫ x, P x := by
  have he : 𝓕 (pairKernel f) = fun w => Complex.ofReal (P (freqScale u*w)) := by
    ext w
    rw [pair_transform hf,fourier_ray u,hp]
  have hh : freqScale u ≠ 0 := by cases u <;> simp [freqScale,orientation,Real.pi_ne_zero]
  have hj : Integrable (𝓕 (pairKernel f)) := by
    rw [he]
    exact ((integrable_comp_mul_left_iff _ hh).mpr hi).ofReal
  have h := (pair_int hf).fourierInv_fourier_eq hj (pair_cont hf hb)
  rw [pair_at_zero,Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul,he] at h
  simp only [neg_zero,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_smul] at h
  have ho : (∫ w : ℝ, Complex.ofReal (P (freqScale u*w))) =
      Complex.ofReal (∫ w : ℝ, P (freqScale u*w)) :=
    integral_ofReal (𝕜:=ℂ) (f:=fun w => P (freqScale u*w))
  rw [ho,Measure.integral_comp_mul_left,scale_abs,smul_eq_mul] at h
  exact Complex.ofReal_injective h.symm

theorem fee_integrable {ρ : ℝ} (hρ : -1 < ρ) (u : Bool) {f : ℝ → ℝ}
    (hf : Decay f) {M : ℕ} (hm : halfMom ray M f) (hp : |ρ| ≤ (M:ℝ)*2) :
    Integrable (halfFee ρ u ray f) := by
  obtain ⟨K,L,_,_,hb⟩ := restored_bounds hf hm u
  obtain ⟨W,hW,hw⟩ := fee_dom hρ u hp K L
  have ht (x : ℝ) :
      Tendsto (fun n => halfFee ρ u (cutBand n) (restored f M n) x) atTop (𝓝 (halfFee ρ u ray f x)) :=
    ((restored_amp hf hm u x).norm.pow 2).const_mul _
  apply hW.mono'
  · exact (measurable_of_tendsto_metrizable
      (fun n => cutFee_meas hρ u n (restored_cont hf.cont M n)) (tendsto_pi_nhds.mpr ht)).aestronglyMeasurable
  filter_upwards [volume.ae_ne (0:ℝ)] with x hx
  rw [Real.norm_eq_abs]
  exact le_of_tendsto (ht x).abs (hb.mono (fun n hn => hw x hx _ (hn x).1 (hn x).2))

end Comparison

end
end

/-! ## Optimize -/
section

noncomputable section
open Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate
open OMA.S_mo_423365_c2
namespace Comparison

def RealFactor : Prop :=
  ∀ (L : ℝ → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) L → HasCompactSupport L → Function.Even L →
  ∀ (δ : ℝ), 0 < δ → ∀ M : ℕ, ∀ u : Bool, ∃ (f : ℝ → ℝ) (B : ℝ),
    Decay f ∧ (∀ t ∈ ray, |f t| ≤ B) ∧ halfMom ray M f ∧
    f 0 = (1/π^2)*(∫ x, L x) - scale/2 * (M:ℝ) * δ ∧
    ∀ x, ‖halfAmp u ray f x‖^2 = Real.exp (L x) * damp δ M x

theorem factor_bound {ρ : ℝ} (hρ : -1 < ρ) (u : Bool) {M n : ℕ}
    (hp : |ρ| ≤ (M:ℝ)*2) {L f : ℝ → ℝ} (hc : Continuous L) (hc' : HasCompactSupport L)
    (hl : ∀ x, |L x - targetLog ρ u n x| ≤ tiny n x) (hs : ∀ x, spill ρ n x ≤ 1)
    (hf : Decay f) {B : ℝ} (hb : ∀ t ∈ ray, |f t| ≤ B) (hm : halfMom ray M f)
    (h0 : f 0 = (1/π^2)*(∫ x, L x) - scale/2 * (M:ℝ) * small n)
    (hpow : ∀ x, ‖halfAmp u ray f x‖^2 = Real.exp (L x) * damp (small n) M x) :
    halfCost ρ u ray f ≤ 2/π^2*(2*(∫ x, spill ρ n x) - (∫ x, L x)) + scale*M*small n := by
  have hsu := surplus_integrable hc hc' (small_pos n) M
  have hh := endpoint_energy hf hb u hsu (fun x => by rw [hpow,surplus])
  have hfe := fee_integrable hρ u hf hm hp
  have hu : (2/π^2) * (∫ x, surplus L (small n) M x) + (∫ x, halfFee ρ u ray f x) ≤
      (2/π^2) * (2 * ∫ x, spill ρ n x) := by
    rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
      ← integral_add (hsu.const_mul _) hfe]
    apply integral_mono_ae ((hsu.const_mul _).add hfe) (((spill_int hρ n).const_mul _).const_mul _)
    filter_upwards [volume.ae_ne (0:ℝ)] with x hx
    have hv := mul_le_mul_of_nonneg_left (clipped_upper hρ hl hp hs hx)
      (show 0 ≤ 2/π^2 by positivity)
    simp only [Pi.add_apply,surplus,halfFee,hpow]
    exact le_trans (le_of_eq (by ring)) hv
  unfold halfCost
  rw [h0] at hh
  simp only [div_eq_mul_inv] at hu hh ⊢
  linarith only [hu,hh]

theorem realize_factor (h : RealFactor) {ρ : ℝ} (hρ : -1 < ρ) (u : Bool) :
    Build ρ u (2/π^2 * (-(orientation u * ∫ x, logRatio ρ x))) := by
  apply realize_halfline hρ
  intro ε hε
  obtain ⟨M,hM⟩ := exists_nat_ge |ρ|
  have hp : |ρ| ≤ (M:ℝ)*2 := by linarith [abs_nonneg ρ]
  choose L hc hs he hl using smooth_log hρ u
  have ht := (((spill_limit hρ).const_mul 2).sub
    (log_limit hρ (fun n => (hc n).continuous) hl)).const_mul (2/π^2)
  have hh := ht.add (small_lim.const_mul (scale*M))
  rw [mul_zero,zero_sub,mul_zero,add_zero] at hh
  obtain ⟨n,hn,hn'⟩ := ((spill_small hρ).and (hh.eventually_lt_const
    (lt_add_of_pos_right _ hε))).exists
  obtain ⟨f,B,hf,hb,hm,h0,ha⟩ := h _ (hc n) (hs n) (he n) _ (small_pos n) M u
  exact ⟨M,f,hf,hm,hp,(factor_bound hρ u hp (hc n).continuous (hs n) (hl n) hn hf hb hm h0 ha).trans_lt hn'⟩

theorem construction_from_factor (h : RealFactor) : Construction := by
  intro ρ hρ
  refine ⟨2/π^2 * (∫ x, logRatio ρ x),?_,?_⟩
  · simpa only [orientation,Bool.false_eq_true,if_false,neg_one_mul,neg_neg] using realize_factor h hρ false
  · simpa only [orientation,if_true,one_mul,mul_neg] using realize_factor h hρ true

end Comparison

end
end

/-! ## Rapid -/
section

noncomputable section
open Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate
open OMA.S_mo_423365_c2
namespace Comparison

def major (k : ℕ) (B : ℝ) (f : ℝ → ℝ) := ∀ r : ℝ, 0 ≤ r → (1+r)^k * |f r| ≤ B
structure Rapid (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  dec : ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ major k B f

theorem rapid_int {k : ℕ} {f : ℝ → ℝ} {B : ℝ} (h : major (k+2) B f)
    {x : ℝ} (hx : 0 ≤ x) : (1+x)^k * |f x| ≤ B * (1+x^2)⁻¹ := by
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  apply le_trans _ (h x hx)
  rw [pow_add,mul_right_comm ((1+x)^k)]
  gcongr
  nlinarith

variable {f g : ℝ → ℝ}
theorem Rapid.wint (hf : Rapid f) (k : ℕ) : IntegrableOn (fun x => (1+x)^k * |f x|) ray := by
  obtain ⟨B,_,hb⟩ := hf.dec (k+2)
  apply Integrable.mono' ((integrable_inv_one_add_sq.const_mul B).integrableOn)
  · have := hf.cont;fun_prop
  filter_upwards [ae_restrict_mem (show MeasurableSet ray from measurableSet_Ici)] with x hx
  have h : 0 ≤ x := hx
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (1+x)^k * |f x|)]
  exact rapid_int hb h

theorem Rapid.bound (hf : Rapid f) : ∃ B : ℝ, 0 ≤ B ∧ ∀ r ∈ ray, |f r| ≤ B := by
  obtain ⟨B,hb,h⟩ := hf.dec 0
  exact ⟨B,hb,fun r hr => by simpa using h r hr⟩

theorem Rapid.decay (hf : Rapid f) : Decay f := by
  have := hf.cont
  have ht (k : ℕ) : IntegrableOn (fun x => f x * x^k) ray := by
    apply Integrable.mono' (hf.wint k) (by fun_prop)
    filter_upwards [ae_restrict_mem (show MeasurableSet ray from measurableSet_Ici)] with x hx
    have hh : 0 ≤ x := hx
    rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg hh,mul_comm]
    gcongr;linarith
  obtain ⟨B,_,hb⟩ := hf.bound
  refine ⟨hf.cont,ht,?_⟩
  have hi := ht 0
  simp only [pow_zero,mul_one] at hi
  simp only [sq]
  exact Integrable.mul_bdd hi hf.cont.aestronglyMeasurable
    ((ae_restrict_mem (show MeasurableSet ray from measurableSet_Ici)).mono fun r hr =>
      (Real.norm_eq_abs _).trans_le (hb r hr))

theorem Rapid.add (hf : Rapid f) (hg : Rapid g) : Rapid (f+g) := by
  refine ⟨hf.cont.add hg.cont,?_⟩
  intro k
  obtain ⟨A,ha,h⟩ := hf.dec k
  obtain ⟨B,hb,h'⟩ := hg.dec k
  refine ⟨A+B,by positivity,fun r hr => ?_⟩
  rw [Pi.add_apply]
  exact (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity : 0 ≤ (1+r)^k)).trans
    (by rw [mul_add];exact add_le_add (h r hr) (h' r hr))

def conv (f g : ℝ → ℝ) (x : ℝ) := ∫ t in (0:ℝ)..x, f t * g (x-t)
theorem conv_cont (hf : Continuous f) (hg : Continuous g) : Continuous (conv f g) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f:=fun x t => f t * g (x-t)) (by unfold Function.uncurry;fun_prop) continuous_id

def budget (f : ℝ → ℝ) (k : ℕ) := ∫ x in ray, (1+x)^k * |f x|
theorem budget_pos (f : ℝ → ℝ) (k : ℕ) : 0 ≤ budget f k := by
  apply setIntegral_nonneg measurableSet_Ici
  intro x hx
  have : 0 ≤ x := hx
  positivity

theorem conv_major (hf : Rapid f) (hg : Continuous g) {k : ℕ} {B : ℝ} (hb : 0 ≤ B)
    (h : major k B g) : major k (budget f k * B) (conv f g) := by
  intro x hx
  rw [conv,intervalIntegral.integral_of_le hx,← Real.norm_eq_abs]
  have hi := hf.wint k
  have ht : Ioc 0 x ⊆ ray := fun _ h => h.1.le
  apply le_trans (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
    (by positivity : 0 ≤ (1+x)^k))
  rw [← integral_const_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (setIntegral_mono_set hi (by
      filter_upwards [ae_restrict_mem (show MeasurableSet ray from measurableSet_Ici)] with r hr
      have : 0 ≤ r := hr;change 0 ≤ (1+r)^k * |f r|;positivity) ht.eventuallyLE) hb)
  rw [← integral_mul_const]
  have := hf.cont
  apply setIntegral_mono_on _ _ measurableSet_Ioc
  · intro t htx
    have ht0 := htx.1
    have hr : 0 ≤ x-t := sub_nonneg.mpr htx.2
    rw [Real.norm_eq_abs,abs_mul]
    calc
      _ ≤ ((1+t)*(1+(x-t)))^k * (|f t| * |g (x-t)|) := by gcongr;nlinarith
      _ = ((1+t)^k * |f t|) * ((1+(x-t))^k * |g (x-t)|) := by rw [mul_pow];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h _ hr) (by positivity)
  · exact (ContinuousOn.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
  · exact (hi.mono_set ht).mul_const _

theorem Rapid.conv (hf : Rapid f) (hg : Rapid g) : Rapid (Comparison.conv f g) := by
  refine ⟨conv_cont hf.cont hg.cont,fun k => ?_⟩
  obtain ⟨B,hb,h⟩ := hg.dec k
  exact ⟨_,mul_nonneg (budget_pos _ _) hb,conv_major hf hg.cont hb h⟩

end Comparison

end
end

/-! ## CausalAlgebra -/
section

noncomputable section
open Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate
open OMA.S_mo_423365_c2
namespace Comparison

def H (f : ℝ → ℝ) (y : ℝ) := ∫ r in ray, (f r:ℂ) * osc y r
def unitH (f : ℝ → ℝ) (y : ℝ) := 1 + H f y

variable {f g : ℝ → ℝ}
theorem Rapid.Hint (hf : Rapid f) (y : ℝ) :
    IntegrableOn (fun r => (f r:ℂ) * osc y r) ray := by
  refine Integrable.mono' (hf.decay.absMoment 0) ?_ ?_
  · have := hf.cont;unfold osc;fun_prop
  filter_upwards with r
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,osc,Complex.norm_exp_ofReal_mul_I,
    mul_one,pow_zero,one_mul]

theorem H_add (hf : Rapid f) (hg : Rapid g) (y : ℝ) : H (f+g) y = H f y + H g y := by
  simp only [H,Pi.add_apply,Complex.ofReal_add,add_mul]
  exact integral_add (hf.Hint y) (hg.Hint y)

theorem H_conv (hf : Rapid f) (hg : Rapid g) (y : ℝ) : H (conv f g) y = H f y * H g y := by
  have h := integral_posConvolution ((hf.Hint y).mono_set Ioi_subset_Ici_self)
    ((hg.Hint y).mono_set Ioi_subset_Ici_self) (ContinuousLinearMap.mul ℝ ℂ)
  unfold H ray
  simp only [integral_Ici_eq_integral_Ioi,ContinuousLinearMap.mul_apply'] at h ⊢
  rw [← h]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx' : 0 ≤ x := hx.le
  simp only [conv,intervalIntegral.integral_of_le hx']
  have hi : Complex.ofReal (∫ t in Ioc 0 x, f t * g (x-t)) =
      ∫ t in Ioc 0 x, Complex.ofReal (f t * g (x-t)) :=
    (integral_ofReal (𝕜:=ℂ) (f:=fun t => f t * g (x-t))).symm
  rw [hi,← integral_mul_const]
  congr 1
  ext t
  rw [Complex.ofReal_mul,show osc y x = osc y t * osc y (x-t) by
    rw [osc,osc,osc,← Complex.exp_add];congr 1;push_cast;ring]
  ring

def starProd (f g : ℝ → ℝ) := f + g + conv f g
theorem Rapid.starProd (hf : Rapid f) (hg : Rapid g) : Rapid (Comparison.starProd f g) :=
  (hf.add hg).add (hf.conv hg)
theorem unitH_prod (hf : Rapid f) (hg : Rapid g) (y : ℝ) :
    unitH (starProd f g) y = unitH f y * unitH g y := by
  unfold unitH starProd
  rw [H_add (hf.add hg) (hf.conv hg),H_add hf hg,H_conv hf hg];ring
theorem star_zero (f g : ℝ → ℝ) : starProd f g 0 = f 0 + g 0 := by simp [starProd,conv]

def cpowH (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => 0
  | 1 => f
  | n+2 => conv f (cpowH f (n+1))

theorem rapid_zero : Rapid 0 := by
  refine ⟨continuous_const,fun k => ⟨0,le_rfl,fun r _ => ?_⟩⟩
  simp

theorem cpow_rapid (hf : Rapid f) (n : ℕ) : Rapid (cpowH f n) := by
  induction n with
  | zero => exact rapid_zero
  | succ n ih =>
    cases n
    · exact hf
    · exact hf.conv ih

theorem cpow_trans (hf : Rapid f) (n : ℕ) (y : ℝ) :
    H (cpowH f (n+1)) y = H f y ^ (n+1) := by
  induction n with
  | zero => rw [pow_one];rfl
  | succ n ih => rw [cpowH,H_conv hf (cpow_rapid hf _),ih,pow_succ' _ (n+1)]

theorem cpow_bound (hf : Rapid f) {k : ℕ} {B : ℝ} (hB : 0 ≤ B) (hb : major k B f) (n : ℕ) :
    major k ((1+B+budget f k)^n) (cpowH f n) := by
  have ht := budget_pos f k
  induction n with
  | zero => intro r _;simp [cpowH]
  | succ n ih =>
    cases n with
    | zero => intro r hr;rw [pow_one]; exact (hb r hr).trans (by linarith)
    | succ n =>
      intro x hx
      exact (conv_major hf (cpow_rapid hf _).cont (by positivity) ih x hx).trans
        (by rw [pow_succ' _ (n+1)];gcongr;linarith)

def expH (f : ℝ → ℝ) (x : ℝ) := ∑' n : ℕ, cpowH f n |x| / n.factorial

theorem exp_sum_bound (hf : Rapid f) (k : ℕ) :
    ∃ b : ℕ → ℝ, Summable b ∧ (∀ n, 0 ≤ b n) ∧
      ∀ n, major k (b n) (fun t => cpowH f n t / n.factorial) := by
  obtain ⟨B,hB,hb⟩ := hf.dec k
  have ht := budget_pos f k
  refine ⟨_,Real.summable_pow_div_factorial (1+B+budget f k),fun _ => by positivity,?_⟩
  intro n t ht'
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg n.factorial : (0:ℝ) ≤ ↑n.factorial),← mul_div_assoc]
  exact div_le_div_of_nonneg_right (cpow_bound hf hB hb n t ht') (by positivity)

theorem exp_summable (hf : Rapid f) (x : ℝ) :
    Summable (fun n => cpowH f n |x| / n.factorial) := by
  obtain ⟨_,hb,_,h⟩ := exp_sum_bound hf 0
  exact Summable.of_norm_bounded hb fun n => by simpa only [pow_zero,one_mul,Real.norm_eq_abs] using h n |x| (abs_nonneg x)

theorem exp_rapid (hf : Rapid f) : Rapid (expH f) := by
  constructor
  · obtain ⟨_,hb,_,h⟩ := exp_sum_bound hf 0
    exact continuous_tsum (fun n => ((cpow_rapid hf n).cont.comp continuous_id.abs).div_const _) hb
      fun n x => by simpa only [pow_zero,one_mul,Real.norm_eq_abs] using h n |x| (abs_nonneg x)
  · intro k
    obtain ⟨b,hb,hb',h⟩ := exp_sum_bound hf k
    refine ⟨∑' n, b n,tsum_nonneg hb',fun x hx => ?_⟩
    have ht := (exp_summable hf x).mul_left ((1+x)^k)
    rw [expH,← abs_of_nonneg (show 0 ≤ (1+x)^k by positivity),← abs_mul,← tsum_mul_left,
      ← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm ht.norm).trans (ht.norm.tsum_le_tsum ?_ hb)
    intro n
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (1+x)^k),abs_of_nonneg hx]
    exact h n x hx
end Comparison

end
end

/-! ## CausalExp -/
section

noncomputable section
open Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate
open OMA.S_mo_423365_c2
namespace Comparison

theorem exp_zero (f : ℝ → ℝ) : expH f 0 = f 0 := by
  unfold expH
  rw [tsum_eq_single 1]
  · simp [cpowH]
  intro n hn
  match n with
  | 0 => simp [cpowH]
  | 1 => contradiction
  | n+2 => simp [cpowH,conv]

theorem H_exp {f : ℝ → ℝ} (hf : Rapid f) (y : ℝ) :
    unitH (expH f) y = Complex.exp (H f y) := by
  let F := fun n r => ((cpowH f n r:ℂ) * osc y r) / n.factorial
  have hi (n : ℕ) : IntegrableOn (F n) ray := ((cpow_rapid hf n).Hint y).div_const _
  obtain ⟨b,hb,_,h⟩ := exp_sum_bound hf 2
  have hj : Summable (fun n => ∫ r in ray, ‖F n r‖) := by
    have ht := integrable_inv_one_add_sq.integrableOn (s:=ray)
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      ?_ (hb.mul_right (∫ r in ray, (1+r^2)⁻¹))
    intro n
    rw [← integral_const_mul]
    apply integral_mono_ae (hi n).norm (ht.const_mul _)
    filter_upwards [ae_restrict_mem (show MeasurableSet ray from measurableSet_Ici)] with r hr
    have hh := rapid_int (k:=0) (h n) (x:=r) hr
    simp only [pow_zero,one_mul,abs_div,abs_of_nonneg (Nat.cast_nonneg n.factorial : (0:ℝ) ≤ ↑n.factorial)] at hh
    simpa only [F,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,osc,
      Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_natCast] using hh
  have hs := hasSum_integral_of_summable_integral_norm (F:=F) hi hj
  have he : H (expH f) y = ∑' n, ∫ r in ray, F n r := by
    rw [hs.tsum_eq]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (show MeasurableSet ray from measurableSet_Ici)] with r hr
    rw [expH,abs_of_nonneg (show 0 ≤ r from hr),Complex.ofReal_tsum,← tsum_mul_right]
    apply tsum_congr
    intro n
    unfold F;push_cast;ring
  have hq := NormedSpace.expSeries_div_hasSum_exp (H f y)
  rw [unitH,he,hs.summable.tsum_eq_zero_add,Complex.exp_eq_exp_ℂ,← hq.tsum_eq,
    hq.summable.tsum_eq_zero_add]
  simp only [F,integral_div,show cpowH f 0 = 0 from rfl,Pi.zero_apply,Complex.ofReal_zero,zero_mul,
    integral_zero,zero_add,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one]
  congr 1
  exact tsum_congr fun n => congrArg (fun z : ℂ => z / (↑(n+1).factorial:ℂ)) (cpow_trans hf n y)

end Comparison

end
end

/-! ## MomLift -/
section

noncomputable section
open Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate
open OMA.S_mo_423365_c2
namespace Comparison

def bigJet (f : ℝ → ℝ) (k : ℕ) (y : ℝ) :=
  (0:ℂ)^k + ∫ r in ray, rayTone f k y r

variable {f g : ℝ → ℝ}
theorem big_diff (hf : Rapid f) (k : ℕ) (y : ℝ) :
    HasDerivAt (bigJet f k) (Complex.I * bigJet f (k+1) y) y := by
  have hi (j : ℕ) (z : ℝ) : IntegrableOn (rayTone f j z) ray := by
    apply Integrable.mono' (hf.decay.absMoment j)
    · have := hf.cont;unfold rayTone osc;fun_prop
    exact Eventually.of_forall fun r => (rayTone_norm _ _ _ _).le
  have ht : HasDerivAt (fun z => ∫ r in ray, rayTone f k z r)
      (∫ r in ray, Complex.I * rayTone f (k+1) y r) y := by
    apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F:=rayTone f k) (F':=fun z r => Complex.I * rayTone f (k+1) z r) (x₀:=y) univ_mem
      (Eventually.of_forall (fun z => (hi k z).1)) (hi k y)
      ((hi (k+1) y).1.const_mul _) _ (hf.decay.absMoment (k+1)) _).2
    · filter_upwards with r
      intro x _
      rw [norm_mul,Complex.norm_I,one_mul,rayTone_norm]
    · filter_upwards with r
      exact fun x _ => rayTone_diff f k x r
  rw [integral_const_mul] at ht
  rw [bigJet,zero_pow (Nat.succ_ne_zero k),zero_add]
  exact ht.const_add _

theorem unitH_jet (hf : Rapid f) (k : ℕ) :
    iteratedDeriv k (unitH f) = fun y => Complex.I^k * bigJet f k y := by
  induction k with
  | zero => ext y;simp only [iteratedDeriv_zero,pow_zero,one_mul,bigJet,rayTone,mul_one,unitH,H]
  | succ k ih =>
    rw [iteratedDeriv_succ,ih]
    ext y
    rw [((big_diff hf k y).const_mul (Complex.I^k)).deriv,pow_succ,mul_assoc]

theorem unitH_smooth (hf : Rapid f) (k : ℕ) : ContDiff ℝ k (unitH f) := by
  apply contDiff_of_differentiable_iteratedDeriv (n:=(k:ℕ∞))
  intro m _ x
  rw [unitH_jet hf]
  exact ((big_diff hf m x).const_mul _).differentiableAt

theorem mom_iff (hf : Rapid f) (M : ℕ) :
    halfMom ray M f ↔ ∀ k < M, iteratedDeriv k (unitH f) 0 = 0 := by
  unfold halfMom
  apply forall_congr'
  intro k
  apply forall_congr'
  intro _
  rw [unitH_jet hf, mul_eq_zero,or_iff_right (pow_ne_zero _ Complex.I_ne_zero)]
  simp only [bigJet,rayTone,osc,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one]
  have hi : (∫ r in ray, (↑(f r * r^k):ℂ)) = ↑(∫ r in ray, f r * r^k) :=
    integral_ofReal (𝕜:=ℂ) (f:=fun r => f r * r^k)
  rw [hi,add_comm,add_eq_zero_iff_eq_neg]
  exact ⟨fun h => by rw [h];push_cast;rfl,fun h => Complex.ofReal_injective (by push_cast;exact h)⟩

theorem mom_raise (hf : Rapid f) (hg : Rapid g) {M : ℕ}
    (hm : halfMom ray M f) (hz : unitH g 0 = 0) : halfMom ray (M+1) (starProd f g) := by
  rw [mom_iff (hf.starProd hg)]
  intro k hk
  have he : unitH (starProd f g) = unitH f * unitH g := funext (unitH_prod hf hg)
  rw [he,iteratedDeriv_mul (hf:= (unitH_smooth hf k).contDiffAt)
    (hg:=(unitH_smooth hg k).contDiffAt)]
  apply Finset.sum_eq_zero
  intro i hi
  have hi' := Finset.mem_range.mp hi
  by_cases h : i < M
  · rw [(mom_iff hf M).mp hm i h,mul_zero,zero_mul]
  rw [show k-i=0 by omega,iteratedDeriv_zero,hz,mul_zero]

end Comparison

end
end

/-! ## Rational -/
section

noncomputable section
open Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate
open OMA.S_mo_423365_c2
namespace Comparison

def notch (a r : ℝ) := -a * Real.exp (-a*r)

theorem notch_rapid {a : ℝ} (ha : 0 < a) : Rapid (notch a) := by
  refine ⟨by unfold notch;fun_prop,?_⟩
  intro k
  refine ⟨a*Real.exp a*k.factorial/a^k,by positivity,fun r hr => ?_⟩
  have hh := Real.pow_div_factorial_le_exp (a*(1+r)) (by positivity) k
  have h : a^k * (1+r)^k ≤ Real.exp a * Real.exp (a*r) * k.factorial := by
    rw [mul_pow,mul_add,mul_one,Real.exp_add,div_le_iff₀ (by positivity)] at hh
    exact hh
  rw [notch,abs_mul,abs_neg,abs_of_pos ha,abs_of_pos (Real.exp_pos _),neg_mul,Real.exp_neg]
  field_simp
  rw [mul_comm r a];linarith only [h]

theorem notch_trans {a : ℝ} (ha : 0 < a) (y : ℝ) :
    unitH (notch a) y = (y:ℂ)*Complex.I / (-↑a + ↑y*Complex.I) := by
  let z := -(a:ℂ)+(y:ℂ)*Complex.I
  have hz : z.re < 0 := by simp [z,ha]
  have hn : z ≠ 0 := by intro h;rw [h,Complex.zero_re] at hz;linarith
  have he : H (notch a) y = -(a:ℂ) * ∫ r in Ioi (0:ℝ), Complex.exp (z*r) := by
    rw [H,ray,integral_Ici_eq_integral_Ioi,← integral_const_mul]
    congr 1
    ext r
    rw [notch,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_exp,osc,mul_assoc,
      ← Complex.exp_add]
    unfold z
    push_cast;ring_nf
  rw [unitH,he,integral_exp_mul_complex_Ioi hz,Complex.ofReal_zero,mul_zero,Complex.exp_zero]
  change _ = _ / z
  field_simp
  unfold z;ring

theorem notch_zero {a : ℝ} (ha : 0 < a) : unitH (notch a) 0 = 0 := by
  rw [notch_trans ha];simp

theorem notch_sq {a : ℝ} (ha : 0 < a) (y : ℝ) :
    ‖unitH (notch a) y‖^2 = y^2/(a^2+y^2) := by
  rw [notch_trans ha,norm_div,div_pow,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp
  ring

theorem half_unit (u : Bool) (f : ℝ → ℝ) (x : ℝ) :
    halfAmp u ray f x = unitH f (orientation u * freq x) := by
  unfold halfAmp unitH H
  congr 1
  congr 1
  ext r
  rw [osc,osc,show orientation u * r * freq x = r*(orientation u*freq x) by ring]

theorem notch_scaled {δ : ℝ} (hδ : 0 < δ) (u : Bool) (x : ℝ) :
    ‖unitH (notch (scale/2*δ)) (orientation u * freq x)‖^2 = x^2/(δ^2+x^2) := by
  have hs : 0 < scale/2 := by unfold scale;positivity
  rw [notch_sq (mul_pos hs hδ),mul_pow,show orientation u^2=1 by cases u <;> simp [orientation],
    one_mul,show freq x=scale/2*x by unfold freq zed;ring,mul_pow,mul_pow,← mul_add]
  exact mul_div_mul_left _ _ (by positivity)

theorem notch_lift {δ : ℝ} (hδ : 0 < δ) (u : Bool)
    {L f : ℝ → ℝ} (hf : Rapid f)
    (hpow : ∀ x, ‖halfAmp u ray f x‖^2 = Real.exp (L x)) (M : ℕ) :
    ∃ g : ℝ → ℝ, Rapid g ∧ halfMom ray M g ∧
      g 0 = f 0 - scale/2 * (M:ℝ)*δ ∧
      ∀ x, ‖halfAmp u ray g x‖^2 = Real.exp (L x)*damp δ M x := by
  induction M with
  | zero =>
    exact ⟨f,hf,fun _ h => by omega,by simp,fun x => by simp [damp,hpow]⟩
  | succ M ih =>
    obtain ⟨g,hg,hm,he,h⟩ := ih
    have hp : 0 < scale/2*δ := by unfold scale;positivity
    refine ⟨_,hg.starProd (notch_rapid hp),mom_raise hg (notch_rapid hp) hm (notch_zero hp),?_,?_⟩
    · rw [star_zero,he,notch,mul_zero,Real.exp_zero,Nat.cast_succ];ring
    intro x
    rw [half_unit,unitH_prod hg (notch_rapid hp),norm_mul,mul_pow,notch_scaled hδ,← half_unit,h,
      damp,damp,pow_succ _ M,mul_assoc]

end Comparison

end
end

/-! ## SchwartzLift -/
section


noncomputable section
open Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate
open OMA.S_mo_423365_c2
namespace Comparison

open scoped FourierTransform

theorem re_rapid (G : SchwartzMap ℝ ℂ) : Rapid (fun x => (G x).re) := by
  refine ⟨Complex.continuous_re.comp G.continuous,fun k => ?_⟩
  obtain ⟨B,hB,hb⟩ := G.decay 0 0
  obtain ⟨C,hC,hc⟩ := G.decay k 0
  simp only [norm_iteratedFDeriv_zero,pow_zero,one_mul,Real.norm_eq_abs] at hb hc
  refine ⟨2^k * (B+C),by positivity,fun r hr => ?_⟩
  apply le_trans (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity))
  rcases le_total r 1 with h|h
  · exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) k)
      ((hb r).trans (by linarith)) (norm_nonneg _) (by positivity)
  · have h1 := hc r
    rw [abs_of_nonneg hr] at h1
    apply le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith : 1+r ≤ 2*r) k) (norm_nonneg _))
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h1.trans (by linarith)) (by positivity)

theorem symm_inv {W : ℝ → ℂ} (he : Function.Even W) (hr : ∀ t, conj (W t) = W t)
    (x : ℝ) : 𝓕⁻ W (-x) = 𝓕⁻ W x ∧ conj (𝓕⁻ W x) = 𝓕⁻ W x := by
  have h : 𝓕 W x = 𝓕 W (-x) := by
    rw [Real.fourier_real_eq_integral_exp_smul,Real.fourier_real_eq_integral_exp_smul,
      ← integral_neg_eq_self _ volume]
    congr 1
    ext r
    rw [he r,show -2*π*(-r)*x = -2*π*r*(-x) by ring]
  rw [Real.fourierInv_eq_fourier_neg,Real.fourierInv_eq_fourier_neg,neg_neg,← h]
  refine ⟨rfl,?_⟩
  apply Eq.trans _ h.symm
  rw [Real.fourier_real_eq_integral_exp_smul,Real.fourier_real_eq_integral_exp_smul,
    ← integral_conj]
  congr 1
  ext r
  rw [smul_eq_mul,map_mul,hr,← Complex.exp_conj,smul_eq_mul,map_mul,Complex.conj_ofReal,
    Complex.conj_I]
  push_cast;ring_nf

theorem log_lift {L : ℝ → ℝ} (hc : ContDiff ℝ (↑(⊤ : ℕ∞)) L)
    (hs : HasCompactSupport L) (he : Function.Even L) (u : Bool) :
    ∃ f : ℝ → ℝ, Rapid f ∧ f 0 = (1/π^2)*(∫ x, L x) ∧
      ∀ x, 2*(H f (orientation u * freq x)).re = L x := by
  have hn : freqScale u ≠ 0 := by cases u <;> simp [freqScale,orientation,Real.pi_ne_zero]
  let W := fun w => Complex.ofReal (L (freqScale u*w))
  have ws : HasCompactSupport W :=
    (hs.comp_homeomorph (Homeomorph.mulLeft₀ _ hn)).comp_left Complex.ofReal_zero
  have wc : ContDiff ℝ (↑(⊤ : ℕ∞)) W :=
    Complex.ofRealCLM.contDiff.comp (hc.comp (contDiff_const.mul contDiff_id))
  have we : Function.Even W := fun w => by simp only [W,mul_neg,he _]
  have wr : ∀ w, conj (W w) = W w := fun _ => Complex.conj_ofReal _
  let G := 𝓕⁻ (ws.toSchwartzMap wc)
  have hg : (G : ℝ → ℂ) = 𝓕⁻ W := SchwartzMap.fourierInv_coe _
  have ht : 𝓕 (G : ℝ → ℂ) = W := by
    rw [← SchwartzMap.fourier_coe]
    unfold G
    rw [FourierTransform.fourier_fourierInv_eq]
    rfl
  let f := fun r => (G r).re
  have hf : Rapid f := re_rapid G
  have hre (r : ℝ) : (f r:ℂ) = G r := by
    apply Complex.conj_eq_iff_re.mp
    rw [hg];exact (symm_inv we wr r).2
  have habs (r : ℝ) : (f |r|:ℂ) = G r := by
    rw [hre,hg]
    rcases le_total 0 r with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h];exact (symm_inv we wr r).1
  refine ⟨f,hf,?_,?_⟩
  · apply Complex.ofReal_injective
    rw [hre,hg,Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul]
    simp only [neg_zero,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_smul,W]
    have hi : (∫ w, Complex.ofReal (L (freqScale u*w))) =
        Complex.ofReal (∫ w, L (freqScale u*w)) :=
      integral_ofReal (𝕜:=ℂ) (f:=fun w => L (freqScale u*w))
    rw [hi,Measure.integral_comp_mul_left,scale_abs,smul_eq_mul]
  · intro x
    let w := x / freqScale u
    have hw : freqScale u * w = x := mul_div_cancel₀ _ hn
    have hv : H f (orientation u * freq x) = 𝓕 (causal f) w := by
      have h := fourier_ray u f w
      rw [hw,half_unit,unitH] at h
      exact (add_left_cancel h).symm
    have hh : 𝓕 (G : ℝ → ℂ) w = 𝓕 (causal f + mirrorC f) w := by
      rw [Real.fourier_real_eq_integral_exp_smul,Real.fourier_real_eq_integral_exp_smul]
      apply integral_congr_ae
      filter_upwards [even_ae f] with r hr
      rw [← habs r,hr]
    rw [ht,ft_add (causal f) (mirrorC f) (causal_int hf.decay) (causal_int hf.decay).comp_neg,
        mirror_transform,Complex.add_conj,← hv] at hh
    dsimp only [W] at hh
    rw [hw] at hh
    exact Complex.ofReal_injective hh.symm

theorem factor_exists : RealFactor := by
  intro L hc hs he δ hδ M u
  obtain ⟨k,hk,h0,ht⟩ := log_lift hc hs he u
  have hpow (x : ℝ) : ‖halfAmp u ray (expH k) x‖^2 = Real.exp (L x) := by
    rw [half_unit,H_exp hk,Complex.norm_exp,sq,← Real.exp_add,← two_mul,ht]
  obtain ⟨g,hg,hm,hz,ha⟩ := notch_lift hδ u (exp_rapid hk) hpow M
  obtain ⟨B,_,hb⟩ := hg.bound
  rw [exp_zero,h0] at hz
  exact ⟨g,B,hg.decay,hb,hm,hz,ha⟩

theorem constructed : Construction := construction_from_factor factor_exists

theorem singular_limit : ∀ (ρ : ℝ), -1 < ρ → ∀ (p : ℕ → Polynomial ℝ),
    IsNormalizedFamily ρ p →
    Tendsto (correction p) atTop (nhds (Real.pi * ρ / 8)) :=
  corrected constructed

end Comparison

end
end

theorem OMA.solution : type_of% @OMA.S_mo_423365_c2.main := by
  exact Comparison.singular_limit
