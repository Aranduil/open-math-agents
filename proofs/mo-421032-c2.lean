import OMAStatements.S_mo_421032_c2
namespace OMA.P_mo_421032_c2
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable def Phi (s q x : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ (s - 1) * Real.exp ((1 - q) * t - x * (Real.exp t - 1)))

noncomputable def pw (k : ℕ) (x : ℝ) : ℝ := Real.exp (-x) * x ^ k / (k.factorial : ℝ)

lemma meas_Phi (s q : ℝ) : Measurable (Phi s q) := by
  unfold Phi; exact Measurable.lintegral_prod_right (by fun_prop)

lemma meas_pg (k : ℕ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    Measurable (fun x => ENNReal.ofReal (pw k x) * g x) := by unfold pw; fun_prop

lemma pw_pos (k : ℕ) {x : ℝ} (hx : 0 < x) : 0 < pw k x := by unfold pw; positivity

lemma tsum_pw {x : ℝ} (hx : 0 ≤ x) : HasSum (fun k => pw k x) 1 :=
  hasSum_one_poissonMeasure ⟨x, hx⟩

lemma gam {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (x ^ (a - 1) * Real.exp (-(r * x)))
      = ENNReal.ofReal ((1 / r) ^ a * Real.Gamma a) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr
  have := Real.Gamma_pos_of_pos ha
  rw [← h, ofReal_integral_eq_lintegral_ofReal (.of_integral_ne_zero (by rw [h]; positivity))
    ((ae_restrict_mem measurableSet_Ioi).mono fun x (hx : 0 < x) => by dsimp; positivity)]

lemma mix (s q : ℝ) (k : ℕ) :
    ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (pw k x) * Phi s q x
      = ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ (s - 1) * Real.exp (-((k + q) * t))) := by
  simp_rw [Phi, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [lintegral_lintegral_swap (by unfold pw; fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  have h : ∀ x, pw k x * (t ^ (s - 1) * Real.exp ((1 - q) * t - x * (Real.exp t - 1)))
      = t ^ (s - 1) * Real.exp ((1 - q) * t) / k.factorial * (x ^ (((k:ℝ) + 1) - 1) * Real.exp (-(Real.exp t * x))) := fun x => by
    have : Real.exp (-x) * Real.exp ((1 - q) * t - x * (Real.exp t - 1)) = Real.exp ((1 - q) * t) * Real.exp (-(Real.exp t * x)) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    rw [add_sub_cancel_right, Real.rpow_natCast, pw]
    linear_combination (t ^ (s - 1) * x ^ k / k.factorial) * this
  simp_rw [← ENNReal.ofReal_mul' (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le), h,
    ENNReal.ofReal_mul (show 0 ≤ t ^ (s - 1) * Real.exp ((1 - q) * t) / k.factorial by positivity)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, gam (by positivity) (Real.exp_pos t),
    ← ENNReal.ofReal_mul (by positivity), Real.Gamma_nat_eq_factorial, one_div, ← Real.exp_neg, ← Real.exp_mul,
    show -((k + q) * t) = (1 - q) * t + -t * (k + 1) by ring, Real.exp_add]
  congr 1; field_simp

lemma mix' {s q : ℝ} (hs : 1 < s) (k : ℕ) (hq : 0 < k + q) :
    ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (pw k x) * Phi s q x
      = ENNReal.ofReal (Real.Gamma s * ((k:ℝ) + q) ^ (-s)) := by
  rw [mix, gam (by linarith) hq, one_div, Real.inv_rpow hq.le, Real.rpow_neg hq.le, mul_comm]

lemma ser {g : ℝ → ℝ≥0∞} (hg : Measurable g) (c : ℕ → ℝ) (m : ℕ → ℕ) (hc : ∀ n, 0 ≤ c n) (F : ℝ → ℝ)
    (h : ∀ x, 0 < x → HasSum (fun n => c n * pw (m n) x) (F x)) :
    ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (F x) * g x
      = ∑' n, ENNReal.ofReal (c n) * ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (pw (m n) x) * g x := by
  simp_rw [← lintegral_const_mul _ (meas_pg _ hg), ← mul_assoc, ← ENNReal.ofReal_mul (hc _)]
  rw [← lintegral_tsum fun n => by unfold pw; fun_prop]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  simp only [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg
    (fun n => mul_nonneg (hc n) (pw_pos _ hx).le) (h x hx).summable, (h x hx).tsum_eq]

noncomputable def nu (g : ℝ → ℝ≥0∞) : Measure ℝ :=
  (volume.restrict (Ioi (0:ℝ))).withDensity (fun x => ENNReal.ofReal (pw 1 x) * g x)

lemma expand (g : ℝ → ℝ≥0∞) (hg : Measurable g) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(nu g) =
      ∑' n : ℕ, ENNReal.ofReal (t ^ n * (n + 1)) *
        ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (pw (n+1) x) * g x := by
  rw [nu, lintegral_withDensity_eq_lintegral_mul _ (meas_pg 1 hg) (by fun_prop)]
  refine Eq.trans (setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_)
    (ser hg _ _ (fun n => by positivity) (fun x => pw 1 x * Real.exp (t * x)) fun x hx => ?_)
  · simp only [Pi.mul_apply, ENNReal.ofReal_mul (pw_pos 1 hx).le]; ring
  rw [← mul_one (pw 1 x * Real.exp (t * x))]
  refine ((tsum_pw (mul_nonneg ht hx.le)).mul_left _).congr_fun fun n => ?_
  simp only [pw, Nat.factorial_succ n, Nat.factorial_one, Real.exp_neg (t * x)]; push_cast; field_simp; ring

lemma fin_exp (g : ℝ → ℝ≥0∞) (hg : Measurable g) (hfin : ∫⁻ x in Ioi (0:ℝ), g x ≠ ⊤)
    {t : ℝ} (ht : t < 1) : ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(nu g) ≠ ⊤ := by
  rw [nu, lintegral_withDensity_eq_lintegral_mul _ (meas_pg 1 hg) (by fun_prop)]
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 1 / (1 - t))) hfin) ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioi fun x (hx : 0 < x) => ?_
  rw [Pi.mul_apply, mul_right_comm, ← ENNReal.ofReal_mul (pw_pos 1 hx).le]
  gcongr
  have := (Real.mul_exp_neg_le_exp_neg_one ((1 - t) * x)).trans (Real.exp_le_one_iff.2 (by norm_num))
  rw [show -((1 - t) * x) = -x + t * x by ring, Real.exp_add] at this
  rw [le_div_iff₀ (by linarith)]
  simp [pw]; linarith

lemma integ_exp (μ : Measure ℝ) {t : ℝ} (h : ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂μ ≠ ⊤) :
    Integrable (fun x => Real.exp (t * x)) μ :=
  (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (ae_of_all _ fun x => (Real.exp_pos _).le)).1 h

lemma uniq (f g : ℝ → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g)
    (hfin : ∫⁻ x in Ioi (0:ℝ), f x ≠ ⊤)
    (h : ∀ n : ℕ, ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (pw (n+1) x) * f x
      = ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (pw (n+1) x) * g x) :
    ∀ᵐ x ∂(volume.restrict (Ioi (0:ℝ))), f x = g x := by
  have hE : ∀ t : ℝ, 0 ≤ t → ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(nu f)
      = ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(nu g) := fun t ht => by
    simp_rw [expand f hf ht, expand g hg ht, h]
  have hIf : ∀ t < 1, Integrable (fun x => Real.exp (t * x)) (nu f) := fun t ht =>
    integ_exp _ (fin_exp f hf hfin ht)
  have hIg : ∀ t < 1, Integrable (fun x => Real.exp (t * x)) (nu g) := fun t ht => by
    refine (integ_exp _ ((hE _ (le_max_right t 0)).symm.trans_ne
        (fin_exp f hf hfin (max_lt ht one_pos)))).mono' (by fun_prop) ?_
    filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)] with x (hx : 0 < x)
    simpa using mul_le_mul_of_nonneg_right (le_max_left t 0) hx.le
  have : IsFiniteMeasure (nu f) := by simpa [integrable_const_iff] using hIf 0 one_pos
  have : IsFiniteMeasure (nu g) := by simpa [integrable_const_iff] using hIg 0 one_pos
  have hsf : Iio (1:ℝ) ⊆ interior (integrableExpSet id (nu f)) := interior_maximal hIf isOpen_Iio
  have e : ∀ (μ : Measure ℝ) (t : ℝ), mgf id μ t = (∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂μ).toReal :=
    fun μ t => integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => (Real.exp_pos _).le) (by fun_prop)
  have hpos : ∀ t : ℝ, 0 ≤ t → mgf id (nu f) t = mgf id (nu g) t := fun t ht => by
    rw [e, e, hE t ht]
  have hloc := (analyticOnNhd_mgf.mono hsf).eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_mgf.mono (interior_maximal hIg isOpen_Iio)) isPreconnected_Iio (z₀ := 1/2) (by norm_num)
    (Filter.mem_of_superset (Ioi_mem_nhds one_half_pos) fun t ht => hpos t (le_of_lt ht))
  have hnu : nu f = nu g := Measure.ext_of_charFun <| funext fun t => by
    simp_rw [← complexMGF_id_mul_I]
    refine eqOn_complexMGF_of_mgf' (funext fun t => (le_or_gt 0 t).elim (hpos t) fun h => hloc (h.trans one_pos))
      (by simp [← Measure.measure_univ_eq_zero, nu, withDensity_apply, h 0])
      (by simpa using hsf (one_pos : (0:ℝ) < 1))
  filter_upwards [(withDensity_eq_iff_of_sigmaFinite (meas_pg 1 hf).aemeasurable (meas_pg 1 hg).aemeasurable).1 hnu,
    ae_restrict_mem measurableSet_Ioi] with x hx (hx0 : 0 < x)
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 (pw_pos 1 hx0)).ne' ENNReal.ofReal_ne_top).1 hx

end OMA.P_mo_421032_c2

open MeasureTheory ProbabilityTheory Set OMA.P_mo_421032_c2 OMA.S_mo_421032_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_421032_c2.main := by
  refine ⟨fun s q hs hq => ?_, fun s hs ⟨f, ⟨hf, hf0, hf1⟩, c, hc, h⟩ => ?_⟩
  · set Z := ∑' j : ℕ, ((j:ℝ) + q) ^ (-s)
    have hp : ∀ k : ℕ, 0 < (k:ℝ) + q := fun k => by positivity
    have hS : Summable (fun j : ℕ => ((j:ℝ) + q) ^ (-s)) :=
      ((Real.summable_one_div_nat_add_rpow q s).2 hs).congr fun j => by
        rw [abs_of_pos (hp j), Real.rpow_neg (hp j).le, one_div]
    have hZ0 : 0 < Z := hS.tsum_pos (fun k => (Real.rpow_pos_of_pos (hp k) _).le) 0 (Real.rpow_pos_of_pos (hp 0) _)
    have hG : 0 < Real.Gamma s := Real.Gamma_pos_of_pos (by linarith)
    have hm : ∫⁻ x in Ioi (0:ℝ), Phi s q x = ENNReal.ofReal (Real.Gamma s * Z) := by
      have := ser (meas_Phi s q) 1 id (fun _ => zero_le_one) 1 fun x hx => by simpa using tsum_pw hx.le
      simp only [Pi.one_apply, ENNReal.ofReal_one, one_mul, id, fun k => mix' hs k (hp k)] at this
      rw [this, ← ENNReal.ofReal_tsum_of_nonneg (fun k => by have := hp k; positivity) (hS.mul_left _), tsum_mul_left]
    have hfin : ∀ᵐ x ∂(volume.restrict (Ioi (0:ℝ))), Phi s q x < ⊤ :=
      ae_lt_top (meas_Phi s q) (hm ▸ ENNReal.ofReal_ne_top)
    have key : ∀ k : ℕ, ∫ x in Ioi (0:ℝ), pw k x * (Phi s q x).toReal = Real.Gamma s * ((k:ℝ) + q) ^ (-s) := fun k => by
      rw [setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => show
        pw k x * (Phi s q x).toReal = (ENNReal.ofReal (pw k x) * Phi s q x).toReal by
          simp [(pw_pos k hx).le], integral_toReal (meas_pg k (meas_Phi s q)).aemeasurable
        (hfin.mono fun x => ENNReal.mul_lt_top ENNReal.ofReal_lt_top), mix' hs k (hp k),
        ENNReal.toReal_ofReal (by have := hp k; positivity)]
    refine ⟨fun x => (Phi s q x).toReal / (Real.Gamma s * Z),
      ⟨(meas_Phi s q).ennreal_toReal.div_const _, fun x => by positivity, ?_⟩, fun k => ?_⟩
    · rw [integral_div, integral_toReal (meas_Phi s q).aemeasurable hfin, hm,
        ENNReal.toReal_ofReal (by positivity), div_self (by positivity)]
    · unfold mixedPoisson
      simp_rw [← mul_div_assoc]
      rw [integral_div]
      erw [key]
      field_simp
  · have hG : 0 < Real.Gamma s := Real.Gamma_pos_of_pos (by linarith)
    have hfl : ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (f x) = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal (.of_integral_ne_zero (by simp [hf1])) (ae_of_all _ hf0), hf1,
        ENNReal.ofReal_one]
    have hu := uniq (fun x => ENNReal.ofReal (f x)) (fun x => ENNReal.ofReal (c / Real.Gamma s) * Phi s 0 x)
      hf.ennreal_ofReal ((meas_Phi s 0).const_mul _) (by simp [hfl]) fun n => by
        have e : ∫ x in Ioi (0:ℝ), pw (n+1) x * f x = c * ((n + 1 : ℕ) : ℝ) ^ (-s) := h (n+1) (by omega)
        simp_rw [← ENNReal.ofReal_mul' (hf0 _), mul_left_comm (ENNReal.ofReal (pw (n+1) _))]
        rw [← ofReal_integral_eq_lintegral_ofReal (.of_integral_ne_zero (by rw [e]; positivity))
          ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => mul_nonneg (pw_pos _ hx).le (hf0 x)), e,
          lintegral_const_mul _ (meas_pg _ (meas_Phi s 0)), mix' hs (n+1) (by positivity),
          ← ENNReal.ofReal_mul (by positivity), add_zero, ← mul_assoc, div_mul_cancel₀ c hG.ne']
    have h3 : ∫⁻ x in Ioi (0:ℝ), Phi s 0 x = ⊤ := by
      refine top_le_iff.1 (le_trans ?_ (setLIntegral_mono' measurableSet_Ioi fun x hx => mul_le_of_le_one_left'
        (ENNReal.ofReal_le_one.2 (le_hasSum (tsum_pw (le_of_lt hx)) 0 fun k _ => (pw_pos k hx).le))))
      rw [mix]
      refine le_trans ?_ (lintegral_mono_set (Ioi_subset_Ioi zero_le_one))
      refine le_trans (by simp : ⊤ ≤ ∫⁻ t in Ioi (1:ℝ), 1)
        (setLIntegral_mono' measurableSet_Ioi fun t (ht : 1 < t) => ?_)
      simpa using Real.one_le_rpow ht.le (by linarith : 0 ≤ s - 1)
    rw [lintegral_congr_ae hu, lintegral_const_mul _ (meas_Phi s 0), h3, ENNReal.mul_top (by simp; positivity)] at hfl
    exact ENNReal.top_ne_one hfl
