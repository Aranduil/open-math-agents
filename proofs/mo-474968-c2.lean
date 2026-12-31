import OMAStatements.S_mo_474968_c2

namespace MO474968C2Proof

open MeasureTheory ProbabilityTheory Set

/-! ### Section 1: Elementary Gamma, Exponential, and Lebesgue integral helpers -/

lemma measurable_gammaPDF (a r : ℝ) : Measurable (gammaPDF a r) :=
  ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal a r)

lemma measurable_exponentialPDF (r : ℝ) : Measurable (exponentialPDF r) :=
  ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal r)

lemma measurable_ofReal_pow (m : ℕ) :
    Measurable (fun x : ℝ => ENNReal.ofReal (x ^ m)) :=
  ENNReal.measurable_ofReal.comp (measurable_id.pow_const m)

lemma measurable_ofReal_exp_mul (c : ℝ) :
    Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (c * x))) :=
  ENNReal.measurable_ofReal.comp ((measurable_const.mul measurable_id).exp)

lemma ae_ne_volume (c : ℝ) : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ c := by
  rw [ae_iff]
  simp

lemma hasLaw_measure_preimage {Ω 𝓧 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧]
    {P : Measure Ω} {μ : Measure 𝓧} {X : Ω → 𝓧} (hX : HasLaw X μ P)
    {s : Set 𝓧} (hs : MeasurableSet s) :
    P {ω | X ω ∈ s} = μ s := by
  have h := Measure.map_apply_of_aemeasurable hX.aemeasurable hs
  rw [hX.map_eq] at h
  exact h.symm

lemma measurable_indicator_Gamma_Ioi :
    Measurable ((Ioi (0 : ℝ)).indicator Real.Gamma) := by
  classical
  have hcont : ContinuousOn Real.Gamma (Ioi (0 : ℝ)) :=
    Real.differentiableOn_Gamma_Ioi.continuousOn
  refine measurable_of_isOpen fun U hU => ?_
  have hpre :
      ((Ioi (0 : ℝ)).indicator Real.Gamma) ⁻¹' U =
        (Ioi (0 : ℝ) ∩ Real.Gamma ⁻¹' U) ∪
          ((Ioi (0 : ℝ))ᶜ ∩ if (0 : ℝ) ∈ U then univ else ∅) := by
    ext x
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · have hnot : ¬ x ≤ 0 := not_le.mpr hx
      simp [hx, hnot]
    · have hle : x ≤ 0 := not_lt.mp hx
      by_cases h0 : (0 : ℝ) ∈ U <;> simp [hx, h0, hle]
  rw [hpre]
  refine MeasurableSet.union ?_ ?_
  · exact (hcont.isOpen_inter_preimage isOpen_Ioi hU).measurableSet
  · refine measurableSet_Ioi.compl.inter ?_
    split_ifs <;> simp

noncomputable def gammaPDFPos (α β : ℝ) (p : ℝ × ℝ) : ENNReal :=
  ENNReal.ofReal
    (if 0 ≤ p.2 then
      β ^ (α * p.1) / ((Ioi (0 : ℝ)).indicator Real.Gamma (α * p.1)) *
        p.2 ^ (α * p.1 - 1) * Real.exp (-(β * p.2))
    else 0)

lemma measurable_gammaPDFPos (α β : ℝ) : Measurable (gammaPDFPos α β) := by
  unfold gammaPDFPos
  refine ENNReal.measurable_ofReal.comp ?_
  refine Measurable.ite (measurableSet_Ici.preimage measurable_snd) ?_ measurable_const
  have h1 : Measurable (fun p : ℝ × ℝ => α * p.1) :=
    measurable_const.mul measurable_fst
  have h2 : Measurable (fun p : ℝ × ℝ => β ^ (α * p.1)) :=
    measurable_const.pow h1
  have h3 : Measurable (fun p : ℝ × ℝ => (Ioi (0 : ℝ)).indicator Real.Gamma (α * p.1)) :=
    measurable_indicator_Gamma_Ioi.comp h1
  have h4 : Measurable (fun p : ℝ × ℝ => p.2 ^ (α * p.1 - 1)) :=
    measurable_snd.pow (h1.sub measurable_const)
  have h5 : Measurable (fun p : ℝ × ℝ => Real.exp (-(β * p.2))) :=
    ((measurable_const.mul measurable_snd).neg).exp
  exact ((h2.div h3).mul h4).mul h5

lemma gammaPDFPos_eq {α β t s : ℝ} (hα : 0 < α) (ht : 0 < t) :
    gammaPDFPos α β (t, s) = gammaPDF (α * t) β s := by
  have hat : α * t ∈ Ioi (0 : ℝ) := mul_pos hα ht
  simp only [gammaPDFPos, gammaPDF_eq, Set.indicator_of_mem hat]

lemma gammaPDFReal_nat_succ (m : ℕ) {r x : ℝ} (hx : 0 ≤ x) :
    gammaPDFReal ((m + 1 : ℕ) : ℝ) r x =
      r ^ (m + 1) / (m.factorial : ℝ) * x ^ m * Real.exp (-(r * x)) := by
  simp only [gammaPDFReal, if_pos hx, Real.Gamma_nat_eq_factorial, Nat.cast_add, Nat.cast_one,
    add_sub_cancel_right]
  rw [show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, Real.rpow_natCast]

lemma lintegral_Ioi_gammaPDF_eq_one {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫⁻ x in Ioi (0 : ℝ), gammaPDF a r x = 1 := by
  have hleft : ∫⁻ x in Iic (0 : ℝ), gammaPDF a r x = 0 := by
    rw [Measure.restrict_congr_set Iio_ae_eq_Iic.symm]
    exact lintegral_gammaPDF_of_nonpos le_rfl
  have hsum := lintegral_add_compl (gammaPDF a r) (measurableSet_Iic (a := (0 : ℝ))) (μ := volume)
  rw [compl_Iic, hleft, zero_add, lintegral_gammaPDF_eq_one ha hr] at hsum
  exact hsum

lemma lintegral_Ioi_exponentialPDF {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) :
    ∫⁻ w in Ioi a, exponentialPDF r w = ENNReal.ofReal (Real.exp (-(r * a))) := by
  have hsum := lintegral_add_compl (exponentialPDF r) (measurableSet_Iic (a := a)) (μ := volume)
  rw [compl_Iic, lintegral_exponentialPDF_eq_one hr,
    lintegral_exponentialPDF_eq_antiDeriv hr a, if_pos ha] at hsum
  have hle : Real.exp (-(r * a)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have hadd :
      ENNReal.ofReal (1 - Real.exp (-(r * a))) + ENNReal.ofReal (Real.exp (-(r * a))) = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hle) (Real.exp_pos _).le]
    simp
  have hne : ENNReal.ofReal (1 - Real.exp (-(r * a))) ≠ ⊤ := ENNReal.ofReal_ne_top
  exact (ENNReal.add_right_inj hne).mp (hsum.trans hadd.symm)

lemma lintegral_Ioo_pow (m : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ x in Ioo (0 : ℝ) a, ENNReal.ofReal (x ^ m) =
      ENNReal.ofReal (a ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hint : IntegrableOn (fun x : ℝ => x ^ m) (Ioc 0 a) volume :=
    ((continuous_pow m).intervalIntegrable 0 a).1
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 a)] (fun x : ℝ => x ^ m) := by
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    exact ae_of_all _ fun x hx => pow_nonneg hx.1.le m
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le ha,
    integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero]
  push_cast
  rfl

lemma lintegral_gammaPDF_mul_exponentialPDF (m : ℕ) {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    ∫⁻ x, gammaPDF ((m + 1 : ℕ) : ℝ) lam x * exponentialPDF lam (t - x) =
      gammaPDF ((m + 2 : ℕ) : ℝ) lam t := by
  have hmeas_prod : Measurable (fun x : ℝ =>
      gammaPDF ((m + 1 : ℕ) : ℝ) lam x * exponentialPDF lam (t - x)) :=
    (measurable_gammaPDF _ _).mul ((measurable_exponentialPDF _).comp (measurable_const.sub measurable_id))
  by_cases ht : 0 < t
  · have hzero : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ Ioo (0 : ℝ) t →
        gammaPDF ((m + 1 : ℕ) : ℝ) lam x * exponentialPDF lam (t - x) = 0 := by
      filter_upwards [ae_ne_volume (0 : ℝ), ae_ne_volume t] with x hx0 hxt hxnot
      rcases lt_or_gt_of_ne hx0 with hxneg | hxpos
      · rw [gammaPDF_of_neg hxneg, zero_mul]
      · have hgt : t < x := by
          rcases lt_or_gt_of_ne hxt with hlt | hgt
          · exfalso; exact hxnot ⟨hxpos, hlt⟩
          · exact hgt
        rw [exponentialPDF_of_neg (sub_neg.mpr hgt), mul_zero]
    have hsplit :
        ∫⁻ x, gammaPDF ((m + 1 : ℕ) : ℝ) lam x * exponentialPDF lam (t - x) =
          ∫⁻ x in Ioo (0 : ℝ) t, gammaPDF ((m + 1 : ℕ) : ℝ) lam x * exponentialPDF lam (t - x) := by
      rw [← lintegral_add_compl _ (measurableSet_Ioo (a := (0 : ℝ)) (b := t))]
      have hc : ∫⁻ x in (Ioo (0 : ℝ) t)ᶜ,
          gammaPDF ((m + 1 : ℕ) : ℝ) lam x * exponentialPDF lam (t - x) = 0 := by
        rw [lintegral_eq_zero_iff hmeas_prod]
        change ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) t)ᶜ,
          gammaPDF ((m + 1 : ℕ) : ℝ) lam x * exponentialPDF lam (t - x) = 0
        rw [ae_restrict_iff' measurableSet_Ioo.compl]
        exact hzero
      rw [hc, add_zero]
    rw [hsplit]
    have hcongr :
        ∫⁻ x in Ioo (0 : ℝ) t, gammaPDF ((m + 1 : ℕ) : ℝ) lam x * exponentialPDF lam (t - x) =
          ∫⁻ x in Ioo (0 : ℝ) t,
            ENNReal.ofReal (lam ^ (m + 2) / (m.factorial : ℝ) * Real.exp (-(lam * t))) *
              ENNReal.ofReal (x ^ m) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
      have hx0 : 0 ≤ x := hx.1.le
      have hxt : 0 ≤ t - x := sub_nonneg.mpr hx.2.le
      rw [gammaPDF, gammaPDFReal_nat_succ m hx0, exponentialPDF_of_nonneg hxt,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hexp : Real.exp (-(lam * x)) * Real.exp (-(lam * (t - x))) = Real.exp (-(lam * t)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        lam ^ (m + 1) / (m.factorial : ℝ) * x ^ m * Real.exp (-(lam * x)) *
            (lam * Real.exp (-(lam * (t - x))))
          = lam ^ (m + 1) * lam / (m.factorial : ℝ) *
              (Real.exp (-(lam * x)) * Real.exp (-(lam * (t - x)))) * x ^ m := by ring
        _ = lam ^ (m + 2) / (m.factorial : ℝ) * Real.exp (-(lam * t)) * x ^ m := by
            rw [hexp]; ring
    rw [hcongr, lintegral_const_mul _ (measurable_ofReal_pow m),
      lintegral_Ioo_pow m ht.le, ← ENNReal.ofReal_mul (by positivity),
      gammaPDF, gammaPDFReal_nat_succ (m + 1) ht.le]
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  · push Not at ht
    have hrhs : gammaPDF ((m + 2 : ℕ) : ℝ) lam t = 0 := by
      rcases lt_or_eq_of_le ht with htneg | rfl
      · exact gammaPDF_of_neg htneg
      · rw [gammaPDF, gammaPDFReal_nat_succ (m + 1) le_rfl]
        simp [zero_pow (Nat.succ_ne_zero m)]
    rw [hrhs, lintegral_eq_zero_iff hmeas_prod]
    change ∀ᵐ x ∂(volume : Measure ℝ),
      gammaPDF ((m + 1 : ℕ) : ℝ) lam x * exponentialPDF lam (t - x) = 0
    filter_upwards [ae_ne_volume (0 : ℝ)] with x hx0
    rcases lt_or_gt_of_ne hx0 with hxneg | hxpos
    · rw [gammaPDF_of_neg hxneg, zero_mul]
    · rw [exponentialPDF_of_neg (by linarith), mul_zero]

/-! ### Section 2: Gamma convolution and law of finite sums of `W` -/

lemma gammaMeasure_conv_expMeasure (m : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    Measure.conv (gammaMeasure ((m + 1 : ℕ) : ℝ) lam) (expMeasure lam) =
      gammaMeasure ((m + 2 : ℕ) : ℝ) lam := by
  have : IsProbabilityMeasure (gammaMeasure ((m + 1 : ℕ) : ℝ) lam) :=
    isProbabilityMeasure_gammaMeasure (by positivity) hlam
  have : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  refine Measure.ext fun S hS => ?_
  have hS1 : Measurable (S.indicator (1 : ℝ → ENNReal)) := measurable_const.indicator hS
  have hlhs :
      Measure.conv (gammaMeasure ((m + 1 : ℕ) : ℝ) lam) (expMeasure lam) S =
        ∫⁻ z, S.indicator 1 z ∂(Measure.conv (gammaMeasure ((m + 1 : ℕ) : ℝ) lam) (expMeasure lam)) := by
    rw [lintegral_indicator_one hS]
  rw [hlhs, Measure.lintegral_conv hS1]
  have hexp_eq : expMeasure lam = volume.withDensity (exponentialPDF lam) := rfl
  have hgam_eq : gammaMeasure ((m + 1 : ℕ) : ℝ) lam =
      volume.withDensity (gammaPDF ((m + 1 : ℕ) : ℝ) lam) := rfl
  have hmeas_g : Measurable (gammaPDF ((m + 1 : ℕ) : ℝ) lam) := measurable_gammaPDF _ _
  have hmeas_e : Measurable (exponentialPDF lam) := measurable_exponentialPDF lam
  rw [hgam_eq, hexp_eq]
  have hinner : ∀ x : ℝ,
      ∫⁻ y, S.indicator 1 (x + y) ∂(volume.withDensity (exponentialPDF lam)) =
        ∫⁻ t, exponentialPDF lam (t - x) * S.indicator 1 t := by
    intro x
    have hmeas_shift : Measurable (fun y : ℝ => S.indicator (1 : ℝ → ENNReal) (x + y)) :=
      hS1.comp (measurable_const.add measurable_id)
    rw [lintegral_withDensity_eq_lintegral_mul volume hmeas_e hmeas_shift]
    have hshift := lintegral_add_left_eq_self (μ := volume)
      (fun t => exponentialPDF lam (t - x) * S.indicator (1 : ℝ → ENNReal) t) x
    simpa [add_sub_cancel_left] using hshift
  simp_rw [hinner]
  have hmeas_inner : Measurable (fun x : ℝ =>
      ∫⁻ t, exponentialPDF lam (t - x) * S.indicator (1 : ℝ → ENNReal) t) :=
    ((hmeas_e.comp (measurable_snd.sub measurable_fst)).mul
      (hS1.comp measurable_snd)).lintegral_prod_right'
  rw [lintegral_withDensity_eq_lintegral_mul volume hmeas_g hmeas_inner]
  simp_rw [Pi.mul_apply]
  have hpull : ∀ x : ℝ,
      gammaPDF ((m + 1 : ℕ) : ℝ) lam x *
          ∫⁻ t, exponentialPDF lam (t - x) * S.indicator (1 : ℝ → ENNReal) t =
        ∫⁻ t, gammaPDF ((m + 1 : ℕ) : ℝ) lam x *
          (exponentialPDF lam (t - x) * S.indicator (1 : ℝ → ENNReal) t) := by
    intro x
    exact (lintegral_const_mul _
      ((hmeas_e.comp (measurable_id.sub measurable_const)).mul hS1)).symm
  simp_rw [hpull]
  rw [lintegral_lintegral_swap]
  · have hfact : ∀ t : ℝ,
        ∫⁻ x, gammaPDF ((m + 1 : ℕ) : ℝ) lam x *
            (exponentialPDF lam (t - x) * S.indicator (1 : ℝ → ENNReal) t) =
          S.indicator 1 t *
            ∫⁻ x, gammaPDF ((m + 1 : ℕ) : ℝ) lam x * exponentialPDF lam (t - x) := by
      intro t
      have hmeas_x : Measurable (fun x : ℝ =>
          gammaPDF ((m + 1 : ℕ) : ℝ) lam x * exponentialPDF lam (t - x)) :=
        hmeas_g.mul (hmeas_e.comp (measurable_const.sub measurable_id))
      rw [← lintegral_const_mul _ hmeas_x]
      congr 1; ext x; ring
    simp_rw [hfact, lintegral_gammaPDF_mul_exponentialPDF m hlam]
    rw [gammaMeasure, withDensity_apply _ hS, ← lintegral_indicator hS]
    congr 1; ext t
    by_cases ht : t ∈ S <;> simp [ht]
  · exact ((hmeas_g.comp measurable_fst).mul
      ((hmeas_e.comp (measurable_snd.sub measurable_fst)).mul
        (hS1.comp measurable_snd))).aemeasurable

lemma aemeasurable_finset_sum_W
    {Ω₁ : Type*} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁}
    {lam : ℝ} {W : ℕ → Ω₁ → ℝ}
    (hW_law : ∀ i : ℕ, HasLaw (W i) (expMeasure lam) P₁)
    (S : Finset ℕ) :
    AEMeasurable (fun ω₁ => ∑ i ∈ S, W i ω₁) P₁ := by
  have h := Finset.aemeasurable_sum S fun i _ => (hW_law i).aemeasurable
  have heq : (∑ i ∈ S, W i) = fun ω₁ => ∑ i ∈ S, W i ω₁ := by
    ext ω₁; exact Finset.sum_apply ω₁ S W
  rwa [heq] at h

lemma indepFun_sum_of_notMem
    {Ω₁ : Type*} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁}
    {lam : ℝ} {W : ℕ → Ω₁ → ℝ}
    (hW_indep : iIndepFun W P₁)
    (hW_law : ∀ i : ℕ, HasLaw (W i) (expMeasure lam) P₁)
    {S : Finset ℕ} {a : ℕ} (ha : a ∉ S) :
    IndepFun (fun ω₁ => ∑ i ∈ S, W i ω₁) (W a) P₁ := by
  have h := hW_indep.indepFun_finsetSum_of_notMem₀ (fun i => (hW_law i).aemeasurable) ha
  have heq : (∑ i ∈ S, W i) = fun ω₁ => ∑ i ∈ S, W i ω₁ := by
    ext ω₁; exact Finset.sum_apply ω₁ S W
  rwa [heq] at h

lemma hasLaw_finset_sum_W
    {Ω₁ : Type*} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {lam : ℝ} (hlam : 0 < lam) {W : ℕ → Ω₁ → ℝ}
    (hW_indep : iIndepFun W P₁)
    (hW_law : ∀ i : ℕ, HasLaw (W i) (expMeasure lam) P₁)
    (s : Finset ℕ) (hs : s.Nonempty) :
    HasLaw (fun ω₁ => ∑ i ∈ s, W i ω₁) (gammaMeasure (s.card : ℝ) lam) P₁ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a t hat ih =>
    by_cases ht : t.Nonempty
    · have hih := ih ht
      have hcard : 0 < t.card := Finset.card_pos.mpr ht
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hcard.ne'
      have hI : IndepFun (fun ω₁ => ∑ i ∈ t, W i ω₁) (W a) P₁ :=
        indepFun_sum_of_notMem hW_indep hW_law hat
      have : IsProbabilityMeasure (gammaMeasure (t.card : ℝ) lam) :=
        isProbabilityMeasure_gammaMeasure (by positivity) hlam
      have : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
      have hadd := hI.hasLaw_fun_add hih (hW_law a)
      have hconv :
          Measure.conv (gammaMeasure (t.card : ℝ) lam) (expMeasure lam) =
            gammaMeasure ((insert a t).card : ℝ) lam := by
        rw [Finset.card_insert_of_notMem hat, hm]
        exact gammaMeasure_conv_expMeasure m hlam
      rw [hconv] at hadd
      refine hadd.congr (ae_of_all _ fun ω₁ => ?_)
      dsimp only
      rw [Finset.sum_insert hat, add_comm]
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      simpa [expMeasure] using hW_law a

lemma hasLaw_T
    {Ω₁ : Type*} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {lam : ℝ} (hlam : 0 < lam) {W : ℕ → Ω₁ → ℝ} {T : ℕ → Ω₁ → ℝ}
    (hW_indep : iIndepFun W P₁)
    (hW_law : ∀ i : ℕ, HasLaw (W i) (expMeasure lam) P₁)
    (hT : ∀ n : ℕ, ∀ ω₁ : Ω₁, T n ω₁ = ∑ i ∈ Finset.range n, W i ω₁)
    {n : ℕ} (hn : 0 < n) :
    HasLaw (T n) (gammaMeasure (n : ℝ) lam) P₁ := by
  have hsum := hasLaw_finset_sum_W hlam hW_indep hW_law (Finset.range n)
    (Finset.nonempty_range_iff.mpr hn.ne')
  rw [Finset.card_range] at hsum
  exact hsum.congr (ae_of_all _ fun ω₁ => hT n ω₁)

/-! ### Section 3: Poisson marginal, pathwise identities, and exponential moment on intervals -/

lemma prob_sum_le_lt_add
    {Ω₁ : Type*} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {lam : ℝ} (hlam : 0 < lam) {W : ℕ → Ω₁ → ℝ}
    (hW_indep : iIndepFun W P₁)
    (hW_law : ∀ i : ℕ, HasLaw (W i) (expMeasure lam) P₁)
    (S : Finset ℕ) {j : ℕ} (hj : j ∉ S) {s : ℝ} (hs : 0 < s) :
    P₁ {ω₁ | (∑ i ∈ S, W i ω₁) ≤ s ∧ s < (∑ i ∈ S, W i ω₁) + W j ω₁} =
      ENNReal.ofReal (Real.exp (-(lam * s)) * (lam * s) ^ S.card / (S.card.factorial : ℝ)) := by
  by_cases hS : S.Nonempty
  · have hcard : 0 < S.card := Finset.card_pos.mpr hS
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hcard.ne'
    have hU_law : HasLaw (fun ω₁ => ∑ i ∈ S, W i ω₁) (gammaMeasure (S.card : ℝ) lam) P₁ :=
      hasLaw_finset_sum_W hlam hW_indep hW_law S hS
    have hI : IndepFun (fun ω₁ => ∑ i ∈ S, W i ω₁) (W j) P₁ :=
      indepFun_sum_of_notMem hW_indep hW_law hj
    have hprod_law :
        HasLaw (fun ω₁ => (∑ i ∈ S, W i ω₁, W j ω₁))
          ((gammaMeasure (S.card : ℝ) lam).prod (expMeasure lam)) P₁ :=
      hI.hasLaw_prod hU_law (hW_law j)
    have hset_meas : MeasurableSet {p : ℝ × ℝ | p.1 ≤ s ∧ s < p.1 + p.2} :=
      (measurableSet_Iic.preimage measurable_fst).inter
        (measurableSet_Ioi.preimage measurable_add)
    have hmeas_eq := hasLaw_measure_preimage hprod_law hset_meas
    change P₁ {ω | (∑ i ∈ S, W i ω, W j ω) ∈ {p : ℝ × ℝ | p.1 ≤ s ∧ s < p.1 + p.2}} = _
    rw [hmeas_eq]
    have : IsProbabilityMeasure (gammaMeasure (S.card : ℝ) lam) :=
      isProbabilityMeasure_gammaMeasure (by positivity) hlam
    have : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
    rw [Measure.prod_apply hset_meas]
    have hsec : ∀ u : ℝ,
        expMeasure lam (Prod.mk u ⁻¹' {p : ℝ × ℝ | p.1 ≤ s ∧ s < p.1 + p.2}) =
          if u ≤ s then ∫⁻ w in Ioi (s - u), exponentialPDF lam w else 0 := by
      intro u
      by_cases hus : u ≤ s
      · rw [if_pos hus]
        have hpre : Prod.mk u ⁻¹' {p : ℝ × ℝ | p.1 ≤ s ∧ s < p.1 + p.2} = Ioi (s - u) := by
          ext w; simp [hus]; constructor <;> intro h <;> linarith
        rw [hpre, expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Ioi]
        rfl
      · rw [if_neg hus]
        have hpre : Prod.mk u ⁻¹' {p : ℝ × ℝ | p.1 ≤ s ∧ s < p.1 + p.2} = ∅ := by
          ext w; simp [hus]
        rw [hpre, measure_empty]
    simp_rw [hsec]
    have hmeas_ite : Measurable (fun u : ℝ =>
        if u ≤ s then ∫⁻ w in Ioi (s - u), exponentialPDF lam w else 0) := by
      refine Measurable.ite measurableSet_Iic ?_ measurable_const
      have hmeas_ind : Measurable (fun p : ℝ × ℝ =>
          Set.indicator {q : ℝ × ℝ | s - q.1 < q.2} (fun q => exponentialPDF lam q.2) p) := by
        refine ((measurable_exponentialPDF lam).comp measurable_snd).indicator ?_
        exact measurableSet_lt (measurable_const.sub measurable_fst) measurable_snd
      have heq : (fun u => ∫⁻ w in Ioi (s - u), exponentialPDF lam w) =
          fun u => ∫⁻ w, Set.indicator {q : ℝ × ℝ | s - q.1 < q.2}
            (fun q => exponentialPDF lam q.2) (u, w) := by
        ext u
        rw [← lintegral_indicator measurableSet_Ioi]
        congr 1
      rw [heq]
      exact hmeas_ind.lintegral_prod_right'
    rw [hm, gammaMeasure, lintegral_withDensity_eq_lintegral_mul volume
      (measurable_gammaPDF _ _) hmeas_ite]
    simp_rw [Pi.mul_apply]
    have hzero : ∀ᵐ u ∂(volume : Measure ℝ), u ∉ Ioo (0 : ℝ) s →
        gammaPDF ((m + 1 : ℕ) : ℝ) lam u *
          (if u ≤ s then ∫⁻ w in Ioi (s - u), exponentialPDF lam w else 0) = 0 := by
      filter_upwards [ae_ne_volume (0 : ℝ), ae_ne_volume s] with u hu0 hus hnot
      rcases lt_or_gt_of_ne hu0 with huneg | hupos
      · rw [gammaPDF_of_neg huneg, zero_mul]
      · have hgt : s < u := by
          rcases lt_or_gt_of_ne hus with hlt | hgt
          · exfalso; exact hnot ⟨hupos, hlt⟩
          · exact hgt
        rw [if_neg (not_le.mpr hgt), mul_zero]
    have hmeas_prod : Measurable (fun u : ℝ =>
        gammaPDF ((m + 1 : ℕ) : ℝ) lam u *
          (if u ≤ s then ∫⁻ w in Ioi (s - u), exponentialPDF lam w else 0)) :=
      (measurable_gammaPDF _ _).mul hmeas_ite
    have hsplit :
        ∫⁻ u, gammaPDF ((m + 1 : ℕ) : ℝ) lam u *
            (if u ≤ s then ∫⁻ w in Ioi (s - u), exponentialPDF lam w else 0) =
          ∫⁻ u in Ioo (0 : ℝ) s, gammaPDF ((m + 1 : ℕ) : ℝ) lam u *
            (if u ≤ s then ∫⁻ w in Ioi (s - u), exponentialPDF lam w else 0) := by
      rw [← lintegral_add_compl _ (measurableSet_Ioo (a := (0 : ℝ)) (b := s))]
      have hc : ∫⁻ u in (Ioo (0 : ℝ) s)ᶜ,
          gammaPDF ((m + 1 : ℕ) : ℝ) lam u *
            (if u ≤ s then ∫⁻ w in Ioi (s - u), exponentialPDF lam w else 0) = 0 := by
        rw [lintegral_eq_zero_iff hmeas_prod]
        change ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) s)ᶜ,
          gammaPDF ((m + 1 : ℕ) : ℝ) lam u *
            (if u ≤ s then ∫⁻ w in Ioi (s - u), exponentialPDF lam w else 0) = 0
        rw [ae_restrict_iff' measurableSet_Ioo.compl]
        exact hzero
      rw [hc, add_zero]
    rw [hsplit]
    have hcongr :
        ∫⁻ u in Ioo (0 : ℝ) s, gammaPDF ((m + 1 : ℕ) : ℝ) lam u *
            (if u ≤ s then ∫⁻ w in Ioi (s - u), exponentialPDF lam w else 0) =
          ∫⁻ u in Ioo (0 : ℝ) s,
            ENNReal.ofReal (lam ^ (m + 1) / (m.factorial : ℝ) * Real.exp (-(lam * s))) *
              ENNReal.ofReal (u ^ m) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      have hu0 : 0 ≤ u := hu.1.le
      have hus : 0 ≤ s - u := sub_nonneg.mpr hu.2.le
      rw [if_pos hu.2.le, lintegral_Ioi_exponentialPDF hlam hus,
        gammaPDF, gammaPDFReal_nat_succ m hu0, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hexp : Real.exp (-(lam * u)) * Real.exp (-(lam * (s - u))) = Real.exp (-(lam * s)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc
        lam ^ (m + 1) / (m.factorial : ℝ) * u ^ m * Real.exp (-(lam * u)) *
            Real.exp (-(lam * (s - u)))
          = lam ^ (m + 1) / (m.factorial : ℝ) *
              (Real.exp (-(lam * u)) * Real.exp (-(lam * (s - u)))) * u ^ m := by ring
        _ = lam ^ (m + 1) / (m.factorial : ℝ) * Real.exp (-(lam * s)) * u ^ m := by rw [hexp]
    rw [hcongr, lintegral_const_mul _ (measurable_ofReal_pow m),
      lintegral_Ioo_pow m hs.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Nat.factorial_succ, mul_pow]
    push_cast
    field_simp
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    simp only [Finset.sum_empty, zero_add, Finset.card_empty, pow_zero, mul_one,
      Nat.factorial_zero, Nat.cast_one, div_one]
    have hset : {ω₁ : Ω₁ | (0 : ℝ) ≤ s ∧ s < W j ω₁} = {ω₁ : Ω₁ | W j ω₁ ∈ Ioi s} := by
      ext ω₁; simp [hs.le]
    rw [hset, hasLaw_measure_preimage (hW_law j) measurableSet_Ioi]
    rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Ioi]
    exact lintegral_Ioi_exponentialPDF hlam hs.le

lemma lintegral_exp_Iic_map_sum_W
    {Ω₁ : Type*} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {lam : ℝ} (hlam : 0 < lam) {W : ℕ → Ω₁ → ℝ}
    (hW_indep : iIndepFun W P₁)
    (hW_law : ∀ i : ℕ, HasLaw (W i) (expMeasure lam) P₁)
    (S : Finset ℕ) {u : ℝ} (hu : 0 < u) :
    ∫⁻ x in Iic u, ENNReal.ofReal (Real.exp (lam * x))
      ∂(P₁.map (fun ω₁ => ∑ i ∈ S, W i ω₁)) =
      ENNReal.ofReal ((lam * u) ^ S.card / (S.card.factorial : ℝ)) := by
  by_cases hS : S.Nonempty
  · have hcard : 0 < S.card := Finset.card_pos.mpr hS
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hcard.ne'
    have hlaw := hasLaw_finset_sum_W hlam hW_indep hW_law S hS
    rw [hlaw.map_eq, hm, gammaMeasure,
      setLIntegral_withDensity_eq_setLIntegral_mul _
        (measurable_gammaPDF _ _) (measurable_ofReal_exp_mul lam) measurableSet_Iic]
    simp_rw [Pi.mul_apply]
    have hsplit :
        ∫⁻ x in Iic u, gammaPDF ((m + 1 : ℕ) : ℝ) lam x * ENNReal.ofReal (Real.exp (lam * x)) =
          ∫⁻ x in Ioo (0 : ℝ) u,
            gammaPDF ((m + 1 : ℕ) : ℝ) lam x * ENNReal.ofReal (Real.exp (lam * x)) := by
      have hsub : Iic u = Iio (0 : ℝ) ∪ Icc (0 : ℝ) u := (Iio_union_Icc_eq_Iic hu.le).symm
      rw [hsub, lintegral_union measurableSet_Icc]
      · have hneg : ∫⁻ x in Iio (0 : ℝ),
            gammaPDF ((m + 1 : ℕ) : ℝ) lam x * ENNReal.ofReal (Real.exp (lam * x)) = 0 := by
          rw [setLIntegral_congr_fun measurableSet_Iio (g := fun _ => 0)]
          · exact lintegral_zero
          · intro x (hx : x < 0)
            dsimp only
            rw [gammaPDF_of_neg hx, zero_mul]
        rw [hneg, zero_add, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      · rw [Set.disjoint_iff_forall_ne]
        intro a ha b hb
        exact ne_of_lt (lt_of_lt_of_le ha hb.1)
    rw [hsplit]
    have hcongr :
        ∫⁻ x in Ioo (0 : ℝ) u,
            gammaPDF ((m + 1 : ℕ) : ℝ) lam x * ENNReal.ofReal (Real.exp (lam * x)) =
          ∫⁻ x in Ioo (0 : ℝ) u,
            ENNReal.ofReal (lam ^ (m + 1) / (m.factorial : ℝ)) * ENNReal.ofReal (x ^ m) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
      have hx0 : 0 ≤ x := hx.1.le
      rw [gammaPDF, gammaPDFReal_nat_succ m hx0, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hexp : Real.exp (-(lam * x)) * Real.exp (lam * x) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc
        lam ^ (m + 1) / (m.factorial : ℝ) * x ^ m * Real.exp (-(lam * x)) * Real.exp (lam * x)
          = lam ^ (m + 1) / (m.factorial : ℝ) * x ^ m *
              (Real.exp (-(lam * x)) * Real.exp (lam * x)) := by ring
        _ = lam ^ (m + 1) / (m.factorial : ℝ) * x ^ m := by rw [hexp, mul_one]
    rw [hcongr, lintegral_const_mul _ (measurable_ofReal_pow m),
      lintegral_Ioo_pow m hu.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Nat.factorial_succ, mul_pow]
    push_cast
    field_simp
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    simp only [Finset.sum_empty, Finset.card_empty, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one]
    have hmap : P₁.map (fun _ : Ω₁ => (0 : ℝ)) = Measure.dirac (0 : ℝ) := by
      rw [Measure.map_const, measure_univ, one_smul]
    rw [hmap, ← lintegral_indicator measurableSet_Iic, lintegral_dirac]
    simp [Set.indicator_of_mem (mem_Iic.mpr hu.le)]

lemma lintegral_exp_Iio_map_sum_W
    {Ω₁ : Type*} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {lam : ℝ} (hlam : 0 < lam) {W : ℕ → Ω₁ → ℝ}
    (hW_indep : iIndepFun W P₁)
    (hW_law : ∀ i : ℕ, HasLaw (W i) (expMeasure lam) P₁)
    (S : Finset ℕ) {u : ℝ} (hu : 0 < u) :
    ∫⁻ x in Iio u, ENNReal.ofReal (Real.exp (lam * x))
      ∂(P₁.map (fun ω₁ => ∑ i ∈ S, W i ω₁)) =
      ENNReal.ofReal ((lam * u) ^ S.card / (S.card.factorial : ℝ)) := by
  by_cases hS : S.Nonempty
  · have hlaw := hasLaw_finset_sum_W hlam hW_indep hW_law S hS
    have hIio :
        (Iio u : Set ℝ) =ᵐ[gammaMeasure (S.card : ℝ) lam] (Iic u : Set ℝ) :=
      (withDensity_absolutelyContinuous volume (gammaPDF (S.card : ℝ) lam)).ae_eq Iio_ae_eq_Iic
    rw [← lintegral_exp_Iic_map_sum_W hlam hW_indep hW_law S hu, hlaw.map_eq,
      Measure.restrict_congr_set hIio]
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    simp only [Finset.sum_empty, Finset.card_empty, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one]
    have hmap : P₁.map (fun _ : Ω₁ => (0 : ℝ)) = Measure.dirac (0 : ℝ) := by
      rw [Measure.map_const, measure_univ, one_smul]
    rw [hmap, ← lintegral_indicator measurableSet_Iio, lintegral_dirac]
    simp [Set.indicator_of_mem (mem_Iio.mpr hu)]

lemma N_eq_iff_T_mem
    {Ω₁ : Type*} {T : ℕ → Ω₁ → ℝ} {N : ℝ → Ω₁ → ℕ}
    (hN : ∀ k : ℕ, ∀ s : ℝ, 0 ≤ s → ∀ ω₁ : Ω₁, T k ω₁ ≤ s ↔ k ≤ N s ω₁)
    {s : ℝ} (hs : 0 ≤ s) (k : ℕ) (ω₁ : Ω₁) :
    N s ω₁ = k ↔ T k ω₁ ≤ s ∧ s < T (k + 1) ω₁ := by
  have h1 := hN k s hs ω₁
  have h2 := hN (k + 1) s hs ω₁
  constructor
  · intro h
    refine ⟨h1.mpr (le_of_eq h.symm), not_le.mp ?_⟩
    intro hle
    have := h2.mp hle
    omega
  · rintro ⟨hle, hlt⟩
    have hge : k ≤ N s ω₁ := h1.mp hle
    have hnot : ¬ (k + 1 ≤ N s ω₁) := fun h => not_le.mpr hlt (h2.mpr h)
    omega

lemma T_pos
    {Ω₁ : Type*} {W : ℕ → Ω₁ → ℝ} {T : ℕ → Ω₁ → ℝ}
    (hW_pos : ∀ i : ℕ, ∀ ω₁ : Ω₁, 0 < W i ω₁)
    (hT : ∀ n : ℕ, ∀ ω₁ : Ω₁, T n ω₁ = ∑ i ∈ Finset.range n, W i ω₁)
    {n : ℕ} (hn : 0 < n) (ω₁ : Ω₁) : 0 < T n ω₁ := by
  rw [hT n ω₁]
  exact Finset.sum_pos (fun i _ => hW_pos i ω₁) (Finset.nonempty_range_iff.mpr hn.ne')

lemma T_nonneg
    {Ω₁ : Type*} {W : ℕ → Ω₁ → ℝ} {T : ℕ → Ω₁ → ℝ}
    (hW_pos : ∀ i : ℕ, ∀ ω₁ : Ω₁, 0 < W i ω₁)
    (hT : ∀ n : ℕ, ∀ ω₁ : Ω₁, T n ω₁ = ∑ i ∈ Finset.range n, W i ω₁)
    (n : ℕ) (ω₁ : Ω₁) : 0 ≤ T n ω₁ := by
  rw [hT n ω₁]
  exact Finset.sum_nonneg fun i _ => (hW_pos i ω₁).le

lemma N_T_eq
    {Ω₁ : Type*} {W : ℕ → Ω₁ → ℝ} {T : ℕ → Ω₁ → ℝ} {N : ℝ → Ω₁ → ℕ}
    (hW_pos : ∀ i : ℕ, ∀ ω₁ : Ω₁, 0 < W i ω₁)
    (hT : ∀ n : ℕ, ∀ ω₁ : Ω₁, T n ω₁ = ∑ i ∈ Finset.range n, W i ω₁)
    (hN : ∀ k : ℕ, ∀ s : ℝ, 0 ≤ s → ∀ ω₁ : Ω₁, T k ω₁ ≤ s ↔ k ≤ N s ω₁)
    (n : ℕ) (ω₁ : Ω₁) : N (T n ω₁) ω₁ = n := by
  rw [N_eq_iff_T_mem hN (T_nonneg hW_pos hT n ω₁)]
  refine ⟨le_rfl, ?_⟩
  rw [hT (n + 1) ω₁, Finset.sum_range_succ, ← hT n ω₁]
  linarith [hW_pos n ω₁]

lemma poisson_marginal
    {Ω₁ : Type*} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {lam : ℝ} (hlam : 0 < lam) {W : ℕ → Ω₁ → ℝ} {T : ℕ → Ω₁ → ℝ} {N : ℝ → Ω₁ → ℕ}
    (hW_indep : iIndepFun W P₁)
    (hW_law : ∀ i : ℕ, HasLaw (W i) (expMeasure lam) P₁)
    (hT : ∀ n : ℕ, ∀ ω₁ : Ω₁, T n ω₁ = ∑ i ∈ Finset.range n, W i ω₁)
    (hN : ∀ k : ℕ, ∀ s : ℝ, 0 ≤ s → ∀ ω₁ : Ω₁, T k ω₁ ≤ s ↔ k ≤ N s ω₁)
    {s : ℝ} (hs : 0 < s) (k : ℕ) :
    P₁ {ω₁ | N s ω₁ = k} =
      ENNReal.ofReal (Real.exp (-(lam * s)) * (lam * s) ^ k / (k.factorial : ℝ)) := by
  have hset :
      {ω₁ : Ω₁ | N s ω₁ = k} =
        {ω₁ : Ω₁ | (∑ i ∈ Finset.range k, W i ω₁) ≤ s ∧
          s < (∑ i ∈ Finset.range k, W i ω₁) + W k ω₁} := by
    ext ω₁
    change N s ω₁ = k ↔
      (∑ i ∈ Finset.range k, W i ω₁) ≤ s ∧ s < (∑ i ∈ Finset.range k, W i ω₁) + W k ω₁
    rw [N_eq_iff_T_mem hN hs.le k ω₁, hT k ω₁, hT (k + 1) ω₁, Finset.sum_range_succ]
  rw [hset]
  simpa [Finset.card_range] using
    prob_sum_le_lt_add hlam hW_indep hW_law (Finset.range k) Finset.notMem_range_self hs

/-! ### Section 4: Tonelli reduction and subordinated PMF -/

lemma indepFun_finset_sum_pair
    {Ω₁ : Type*} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {W : ℕ → Ω₁ → ℝ}
    (hW_indep : iIndepFun W P₁)
    (hW_ae : ∀ i : ℕ, AEMeasurable (W i) P₁)
    (A B : Finset ℕ) (j : ℕ) (hAB : Disjoint A B) (hjA : j ∉ A) :
    IndepFun (fun ω₁ => ∑ i ∈ A, W i ω₁)
      (fun ω₁ => (∑ i ∈ B, W i ω₁, W j ω₁)) P₁ := by
  classical
  let C : Finset ℕ := insert j B
  have hdisj : Disjoint A C := by
    rw [Finset.disjoint_insert_right]
    exact ⟨hjA, hAB⟩
  have hfin := hW_indep.indepFun_finset₀ A C hdisj hW_ae
  let g₁ : (A → ℝ) → ℝ := fun f => ∑ i : A, f i
  let g₂ : (C → ℝ) → ℝ × ℝ :=
    fun f => (∑ i ∈ B.attach, f ⟨i.1, Finset.mem_insert_of_mem i.2⟩,
      f ⟨j, Finset.mem_insert_self j B⟩)
  have hg₁ : Measurable g₁ :=
    Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i
  have hg₂ : Measurable g₂ :=
    (Finset.measurable_sum B.attach fun i _ =>
        measurable_pi_apply (⟨i.1, Finset.mem_insert_of_mem i.2⟩ : C)).prodMk
      (measurable_pi_apply (⟨j, Finset.mem_insert_self j B⟩ : C))
  have hcomp := hfin.comp hg₁ hg₂
  have heq₁ : (g₁ ∘ fun ω₁ (i : A) => W i ω₁) = fun ω₁ => ∑ i ∈ A, W i ω₁ := by
    ext ω₁
    simp only [Function.comp_apply, g₁]
    exact Finset.sum_coe_sort A (fun i => W i ω₁)
  have heq₂ : (g₂ ∘ fun ω₁ (i : C) => W i ω₁) =
      fun ω₁ => (∑ i ∈ B, W i ω₁, W j ω₁) := by
    funext ω₁
    simp only [Function.comp_apply, g₂, Prod.mk.injEq]
    exact ⟨Finset.sum_attach B (fun i => W i ω₁), trivial⟩
  rw [heq₁, heq₂] at hcomp
  exact hcomp

lemma prod_event_nullMeasurable_and_double
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {lam α β : ℝ} (hα : 0 < α)
    {W : ℕ → Ω₁ → ℝ} {T : ℕ → Ω₁ → ℝ} {N : ℝ → Ω₁ → ℕ} {G : ℝ → Ω₂ → ℝ}
    (hW_law : ∀ i : ℕ, HasLaw (W i) (expMeasure lam) P₁)
    (hW_pos : ∀ i : ℕ, ∀ ω₁ : Ω₁, 0 < W i ω₁)
    (hT : ∀ n : ℕ, ∀ ω₁ : Ω₁, T n ω₁ = ∑ i ∈ Finset.range n, W i ω₁)
    (hN : ∀ k : ℕ, ∀ s : ℝ, 0 ≤ s → ∀ ω₁ : Ω₁, T k ω₁ ≤ s ↔ k ≤ N s ω₁)
    (hG_meas : Measurable (Function.uncurry G))
    (hG_nonneg : ∀ t : ℝ, ∀ ω₂ : Ω₂, 0 ≤ G t ω₂)
    (hG_law : ∀ t : ℝ, 0 < t → HasLaw (G t) (gammaMeasure (α * t) β) P₂)
    {n : ℕ} (hn : 0 < n) (k : ℕ) :
    NullMeasurableSet {p : Ω₁ × Ω₂ | N (G (T n p.1) p.2) p.1 = k} (P₁.prod P₂) ∧
    (P₁.prod P₂) {p : Ω₁ × Ω₂ | N (G (T n p.1) p.2) p.1 = k} =
      ∫⁻ s in Ioi (0 : ℝ),
        ∫⁻ ω₁, Set.indicator {ω₁ | T k ω₁ ≤ s ∧ s < T (k + 1) ω₁}
          (fun ω₁ => gammaPDF (α * T n ω₁) β s) ω₁ ∂P₁ := by
  let W' : ℕ → Ω₁ → ℝ := fun i => (hW_law i).aemeasurable.mk (W i)
  let T' : ℕ → Ω₁ → ℝ := fun m ω₁ => ∑ i ∈ Finset.range m, W' i ω₁
  have hW'_meas : ∀ i, Measurable (W' i) := fun i => (hW_law i).aemeasurable.measurable_mk
  have hT'_meas : ∀ m, Measurable (T' m) := fun m =>
    Finset.measurable_sum (Finset.range m) fun i _ => hW'_meas i
  have hW'_ae : ∀ᵐ ω₁ ∂P₁, ∀ i, W i ω₁ = W' i ω₁ :=
    ae_all_iff.mpr fun i => (hW_law i).aemeasurable.ae_eq_mk
  have hT'_ae : ∀ᵐ ω₁ ∂P₁, ∀ m, T m ω₁ = T' m ω₁ := by
    filter_upwards [hW'_ae] with ω₁ hω m
    rw [hT m ω₁]
    exact Finset.sum_congr rfl fun i _ => hω i
  let E : Set (Ω₁ × Ω₂) := {p | N (G (T n p.1) p.2) p.1 = k}
  let E' : Set (Ω₁ × Ω₂) := {p | T' k p.1 ≤ G (T' n p.1) p.2 ∧ G (T' n p.1) p.2 < T' (k + 1) p.1}
  have hG_comp : Measurable (fun p : Ω₁ × Ω₂ => G (T' n p.1) p.2) :=
    hG_meas.comp (((hT'_meas n).comp measurable_fst).prodMk measurable_snd)
  have hE'_meas : MeasurableSet E' :=
    (measurableSet_le ((hT'_meas k).comp measurable_fst) hG_comp).inter
      (measurableSet_lt hG_comp ((hT'_meas (k + 1)).comp measurable_fst))
  have hEE'_ae : E =ᵐ[P₁.prod P₂] E' := by
    have hfst : ∀ᵐ p ∂(P₁.prod P₂), ∀ m, T m p.1 = T' m p.1 :=
      Measure.quasiMeasurePreserving_fst.ae hT'_ae
    filter_upwards [hfst] with p hp
    simp only [eq_iff_iff]
    change N (G (T n p.1) p.2) p.1 = k ↔
      T' k p.1 ≤ G (T' n p.1) p.2 ∧ G (T' n p.1) p.2 < T' (k + 1) p.1
    rw [N_eq_iff_T_mem hN (hG_nonneg _ _) k p.1, hp k, hp n, hp (k + 1)]
  refine ⟨hE'_meas.nullMeasurableSet.congr hEE'_ae.symm, ?_⟩
  rw [measure_congr hEE'_ae, Measure.prod_apply hE'_meas]
  let F : Ω₁ → ℝ → ENNReal := fun ω₁ s =>
    Set.indicator {q : Ω₁ × ℝ | T' k q.1 ≤ q.2 ∧ q.2 < T' (k + 1) q.1}
      (fun q => gammaPDFPos α β (T' n q.1, q.2)) (ω₁, s)
  have hF_meas : Measurable (Function.uncurry F) := by
    have hset : MeasurableSet {q : Ω₁ × ℝ | T' k q.1 ≤ q.2 ∧ q.2 < T' (k + 1) q.1} :=
      (measurableSet_le ((hT'_meas k).comp measurable_fst) measurable_snd).inter
        (measurableSet_lt measurable_snd ((hT'_meas (k + 1)).comp measurable_fst))
    exact ((measurable_gammaPDFPos α β).comp
      (((hT'_meas n).comp measurable_fst).prodMk measurable_snd)).indicator hset
  have hP2_ae : ∀ᵐ ω₁ ∂P₁, P₂ (Prod.mk ω₁ ⁻¹' E') = ∫⁻ s, F ω₁ s := by
    filter_upwards [hT'_ae] with ω₁ hω
    have hpre : Prod.mk ω₁ ⁻¹' E' = {ω₂ | G (T n ω₁) ω₂ ∈ Ico (T k ω₁) (T (k + 1) ω₁)} := by
      ext ω₂
      change T' k ω₁ ≤ G (T' n ω₁) ω₂ ∧ G (T' n ω₁) ω₂ < T' (k + 1) ω₁ ↔
        T k ω₁ ≤ G (T n ω₁) ω₂ ∧ G (T n ω₁) ω₂ < T (k + 1) ω₁
      rw [hω k, hω n, hω (k + 1)]
    rw [hpre, hasLaw_measure_preimage (hG_law (T n ω₁) (T_pos hW_pos hT hn ω₁)) measurableSet_Ico,
      gammaMeasure, withDensity_apply _ measurableSet_Ico, ← lintegral_indicator measurableSet_Ico]
    congr 1; ext s
    by_cases hs : T k ω₁ ≤ s ∧ s < T (k + 1) ω₁
    · have hs1 : s ∈ Ico (T k ω₁) (T (k + 1) ω₁) := hs
      have hs2 : (ω₁, s) ∈ {q : Ω₁ × ℝ | T' k q.1 ≤ q.2 ∧ q.2 < T' (k + 1) q.1} := by
        change T' k ω₁ ≤ s ∧ s < T' (k + 1) ω₁
        rwa [← hω k, ← hω (k + 1)]
      simp only [F, Set.indicator_of_mem hs1, Set.indicator_of_mem hs2, ← hω n]
      exact (gammaPDFPos_eq hα (T_pos hW_pos hT hn ω₁)).symm
    · have hs1 : s ∉ Ico (T k ω₁) (T (k + 1) ω₁) := hs
      have hs2 : (ω₁, s) ∉ {q : Ω₁ × ℝ | T' k q.1 ≤ q.2 ∧ q.2 < T' (k + 1) q.1} := by
        change ¬ (T' k ω₁ ≤ s ∧ s < T' (k + 1) ω₁)
        rwa [← hω k, ← hω (k + 1)]
      simp [F, Set.indicator_of_notMem hs1, Set.indicator_of_notMem hs2]
  rw [lintegral_congr_ae hP2_ae, lintegral_lintegral_swap hF_meas.aemeasurable]
  have hinner_eq : ∀ s : ℝ,
      ∫⁻ ω₁, F ω₁ s ∂P₁ =
        ∫⁻ ω₁, Set.indicator {ω₁ | T k ω₁ ≤ s ∧ s < T (k + 1) ω₁}
          (fun ω₁ => gammaPDF (α * T n ω₁) β s) ω₁ ∂P₁ := by
    intro s
    refine lintegral_congr_ae ?_
    filter_upwards [hT'_ae] with ω₁ hω
    by_cases hs : T k ω₁ ≤ s ∧ s < T (k + 1) ω₁
    · have hs1 : ω₁ ∈ {ω₁ | T k ω₁ ≤ s ∧ s < T (k + 1) ω₁} := hs
      have hs2 : (ω₁, s) ∈ {q : Ω₁ × ℝ | T' k q.1 ≤ q.2 ∧ q.2 < T' (k + 1) q.1} := by
        change T' k ω₁ ≤ s ∧ s < T' (k + 1) ω₁
        rwa [← hω k, ← hω (k + 1)]
      simp only [F, Set.indicator_of_mem hs1, Set.indicator_of_mem hs2, ← hω n]
      exact gammaPDFPos_eq hα (T_pos hW_pos hT hn ω₁)
    · have hs1 : ω₁ ∉ {ω₁ | T k ω₁ ≤ s ∧ s < T (k + 1) ω₁} := hs
      have hs2 : (ω₁, s) ∉ {q : Ω₁ × ℝ | T' k q.1 ≤ q.2 ∧ q.2 < T' (k + 1) q.1} := by
        change ¬ (T' k ω₁ ≤ s ∧ s < T' (k + 1) ω₁)
        rwa [← hω k, ← hω (k + 1)]
      simp [F, Set.indicator_of_notMem hs1, Set.indicator_of_notMem hs2]
  simp_rw [hinner_eq]
  rw [← lintegral_add_compl _ (measurableSet_Ioi (a := (0 : ℝ)))]
  have hcompl :
      ∫⁻ s in (Ioi (0 : ℝ))ᶜ,
        ∫⁻ ω₁, Set.indicator {ω₁ | T k ω₁ ≤ s ∧ s < T (k + 1) ω₁}
          (fun ω₁ => gammaPDF (α * T n ω₁) β s) ω₁ ∂P₁ = 0 := by
    have hnonpos :
        ∫⁻ s in (Ioi (0 : ℝ))ᶜ,
          ∫⁻ ω₁, Set.indicator {ω₁ | T k ω₁ ≤ s ∧ s < T (k + 1) ω₁}
            (fun ω₁ => gammaPDF (α * T n ω₁) β s) ω₁ ∂P₁ =
        ∫⁻ s in Iio (0 : ℝ),
          ∫⁻ ω₁, Set.indicator {ω₁ | T k ω₁ ≤ s ∧ s < T (k + 1) ω₁}
            (fun ω₁ => gammaPDF (α * T n ω₁) β s) ω₁ ∂P₁ := by
      rw [compl_Ioi, Measure.restrict_congr_set Iio_ae_eq_Iic.symm]
    rw [hnonpos, setLIntegral_congr_fun measurableSet_Iio (g := fun _ => 0)]
    · exact lintegral_zero
    · intro s (hs : s < 0)
      have hzero : ∀ ω₁ : Ω₁,
          Set.indicator {ω₁ | T k ω₁ ≤ s ∧ s < T (k + 1) ω₁}
            (fun ω₁ => gammaPDF (α * T n ω₁) β s) ω₁ = 0 := by
        intro ω₁
        have hnot : ω₁ ∉ {ω₁ | T k ω₁ ≤ s ∧ s < T (k + 1) ω₁} := by
          intro h
          linarith [T_nonneg hW_pos hT k ω₁, h.1]
        exact Set.indicator_of_notMem hnot _
      simp_rw [hzero]
      exact lintegral_zero
  rw [hcompl, add_zero]

lemma subordinated_ge
    {Ω₁ : Type*} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {lam α β : ℝ} (hlam : 0 < lam) (hα : 0 < α)
    {W : ℕ → Ω₁ → ℝ} {T : ℕ → Ω₁ → ℝ}
    (hW_indep : iIndepFun W P₁)
    (hW_law : ∀ i : ℕ, HasLaw (W i) (expMeasure lam) P₁)
    (hW_pos : ∀ i : ℕ, ∀ ω₁ : Ω₁, 0 < W i ω₁)
    (hT : ∀ n : ℕ, ∀ ω₁ : Ω₁, T n ω₁ = ∑ i ∈ Finset.range n, W i ω₁)
    {n k : ℕ} (hn : 0 < n) (hnk : n ≤ k) :
    ∫⁻ s in Ioi (0 : ℝ),
      ∫⁻ ω₁, Set.indicator {ω₁ | T k ω₁ ≤ s ∧ s < T (k + 1) ω₁}
        (fun ω₁ => gammaPDF (α * T n ω₁) β s) ω₁ ∂P₁ =
    OMA.S_mo_474968_c2.subordinatedPMF lam α β n k := by
  have : IsProbabilityMeasure (gammaMeasure (n : ℝ) lam) :=
    isProbabilityMeasure_gammaMeasure (by positivity) hlam
  let U : Ω₁ → ℝ := fun ω₁ => ∑ i ∈ Finset.Ico n k, W i ω₁
  let Y : Ω₁ → ℝ × ℝ := fun ω₁ => (U ω₁, W k ω₁)
  have hY_ae : AEMeasurable Y P₁ :=
    (aemeasurable_finset_sum_W hW_law (Finset.Ico n k)).prodMk (hW_law k).aemeasurable
  have hdisj : Disjoint (Finset.range n) (Finset.Ico n k) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rw [Finset.mem_range] at hi1
    rw [Finset.mem_Ico] at hi2
    omega
  have hk_not : k ∉ Finset.range n := by
    rw [Finset.mem_range]; omega
  have hI : IndepFun (T n) Y P₁ := by
    have h := indepFun_finset_sum_pair hW_indep (fun i => (hW_law i).aemeasurable)
      (Finset.range n) (Finset.Ico n k) k hdisj hk_not
    have heq : (fun ω₁ => ∑ i ∈ Finset.range n, W i ω₁) = T n := by
      ext ω₁; exact (hT n ω₁).symm
    rwa [heq] at h
  have hTn_law : HasLaw (T n) (gammaMeasure (n : ℝ) lam) P₁ :=
    hasLaw_T hlam hW_indep hW_law hT hn
  have hprod_map : P₁.map (fun ω₁ => (T n ω₁, Y ω₁)) =
      (gammaMeasure (n : ℝ) lam).prod (P₁.map Y) := by
    rw [hI.map_prod_eq_prod_map_map hTn_law.aemeasurable hY_ae, hTn_law.map_eq]
  have : IsProbabilityMeasure (P₁.map Y) := Measure.isProbabilityMeasure_map hY_ae
  have hTk_eq : ∀ ω₁, T k ω₁ = T n ω₁ + U ω₁ := by
    intro ω₁
    rw [hT k ω₁, hT n ω₁]
    exact (Finset.sum_range_add_sum_Ico (fun i => W i ω₁) hnk).symm
  have hTk1_eq : ∀ ω₁, T (k + 1) ω₁ = T n ω₁ + U ω₁ + W k ω₁ := by
    intro ω₁
    rw [hT (k + 1) ω₁, Finset.sum_range_succ, ← hT k ω₁, hTk_eq ω₁]
  have hinner : ∀ s : ℝ, 0 < s →
      ∫⁻ ω₁, Set.indicator {ω₁ | T k ω₁ ≤ s ∧ s < T (k + 1) ω₁}
        (fun ω₁ => gammaPDF (α * T n ω₁) β s) ω₁ ∂P₁ =
      ∫⁻ t in Ioo (0 : ℝ) s,
        gammaPDF (n : ℝ) lam t *
          (ENNReal.ofReal
            (Real.exp (-(lam * (s - t))) * (lam * (s - t)) ^ (k - n) /
              ((k - n).factorial : ℝ)) *
            gammaPDF (α * t) β s) := by
    intro s hs
    let h : ℝ × (ℝ × ℝ) → ENNReal := fun p =>
      Set.indicator {q : ℝ × (ℝ × ℝ) | q.1 + q.2.1 ≤ s ∧ s < q.1 + q.2.1 + q.2.2}
        (fun q => gammaPDFPos α β (q.1, s)) p
    have hh_meas : Measurable h := by
      have hset : MeasurableSet {q : ℝ × (ℝ × ℝ) | q.1 + q.2.1 ≤ s ∧ s < q.1 + q.2.1 + q.2.2} :=
        (measurableSet_Iic.preimage (measurable_fst.add (measurable_fst.comp measurable_snd))).inter
          (measurableSet_Ioi.preimage
            ((measurable_fst.add (measurable_fst.comp measurable_snd)).add
              (measurable_snd.comp measurable_snd)))
      exact ((measurable_gammaPDFPos α β).comp
        (measurable_fst.prodMk measurable_const)).indicator hset
    have hcomp_eq :
        (fun ω₁ => Set.indicator {ω₁ | T k ω₁ ≤ s ∧ s < T (k + 1) ω₁}
          (fun ω₁ => gammaPDF (α * T n ω₁) β s) ω₁) =
        fun ω₁ => h (T n ω₁, Y ω₁) := by
      ext ω₁
      by_cases hcond : T k ω₁ ≤ s ∧ s < T (k + 1) ω₁
      · have hc1 : ω₁ ∈ {ω₁ | T k ω₁ ≤ s ∧ s < T (k + 1) ω₁} := hcond
        have hc2 : (T n ω₁, Y ω₁) ∈
            {q : ℝ × (ℝ × ℝ) | q.1 + q.2.1 ≤ s ∧ s < q.1 + q.2.1 + q.2.2} := by
          change T n ω₁ + U ω₁ ≤ s ∧ s < T n ω₁ + U ω₁ + W k ω₁
          rwa [← hTk1_eq ω₁, ← hTk_eq ω₁]
        simp only [h, Set.indicator_of_mem hc1, Set.indicator_of_mem hc2]
        exact (gammaPDFPos_eq hα (T_pos hW_pos hT hn ω₁)).symm
      · have hc1 : ω₁ ∉ {ω₁ | T k ω₁ ≤ s ∧ s < T (k + 1) ω₁} := hcond
        have hc2 : (T n ω₁, Y ω₁) ∉
            {q : ℝ × (ℝ × ℝ) | q.1 + q.2.1 ≤ s ∧ s < q.1 + q.2.1 + q.2.2} := by
          change ¬ (T n ω₁ + U ω₁ ≤ s ∧ s < T n ω₁ + U ω₁ + W k ω₁)
          rwa [← hTk1_eq ω₁, ← hTk_eq ω₁]
        simp [h, Set.indicator_of_notMem hc1, Set.indicator_of_notMem hc2]
    rw [hcomp_eq, ← lintegral_map' hh_meas.aemeasurable (hTn_law.aemeasurable.prodMk hY_ae),
      hprod_map, lintegral_prod _ hh_meas.aemeasurable]
    have hsec : ∀ t : ℝ,
        ∫⁻ q, h (t, q) ∂(P₁.map Y) =
          ∫⁻ ω₁, h (t, Y ω₁) ∂P₁ := by
      intro t
      exact lintegral_map' (hh_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable hY_ae
    simp_rw [hsec]
    have hmeas_sec : Measurable (fun t : ℝ => ∫⁻ ω₁, h (t, Y ω₁) ∂P₁) := by
      have heq : (fun t => ∫⁻ ω₁, h (t, Y ω₁) ∂P₁) = fun t => ∫⁻ q, h (t, q) ∂(P₁.map Y) := by
        ext t; exact (hsec t).symm
      rw [heq]
      exact hh_meas.lintegral_prod_right'
    rw [gammaMeasure, lintegral_withDensity_eq_lintegral_mul volume
      (measurable_gammaPDF _ _) hmeas_sec]
    simp_rw [Pi.mul_apply]
    have hzero : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ Ioo (0 : ℝ) s →
        gammaPDF (n : ℝ) lam t * ∫⁻ ω₁, h (t, Y ω₁) ∂P₁ = 0 := by
      filter_upwards [ae_ne_volume (0 : ℝ), ae_ne_volume s] with t ht0 hts hnot
      rcases lt_or_gt_of_ne ht0 with htneg | htpos
      · rw [gammaPDF_of_neg htneg, zero_mul]
      · have hgt : s < t := by
          rcases lt_or_gt_of_ne hts with hlt | hgt
          · exfalso; exact hnot ⟨htpos, hlt⟩
          · exact hgt
        have h0 : ∀ ω₁, h (t, Y ω₁) = 0 := by
          intro ω₁
          have hU_nn : 0 ≤ U ω₁ := Finset.sum_nonneg fun i _ => (hW_pos i ω₁).le
          have hnot' : (t, Y ω₁) ∉
              {q : ℝ × (ℝ × ℝ) | q.1 + q.2.1 ≤ s ∧ s < q.1 + q.2.1 + q.2.2} := by
            intro hc; linarith [hc.1]
          exact Set.indicator_of_notMem hnot' _
        simp [h0]
    have hmeas_prod : Measurable (fun t : ℝ => gammaPDF (n : ℝ) lam t * ∫⁻ ω₁, h (t, Y ω₁) ∂P₁) :=
      (measurable_gammaPDF _ _).mul hmeas_sec
    have hsplit :
        ∫⁻ t, gammaPDF (n : ℝ) lam t * ∫⁻ ω₁, h (t, Y ω₁) ∂P₁ =
          ∫⁻ t in Ioo (0 : ℝ) s, gammaPDF (n : ℝ) lam t * ∫⁻ ω₁, h (t, Y ω₁) ∂P₁ := by
      rw [← lintegral_add_compl _ (measurableSet_Ioo (a := (0 : ℝ)) (b := s))]
      have hc : ∫⁻ t in (Ioo (0 : ℝ) s)ᶜ,
          gammaPDF (n : ℝ) lam t * ∫⁻ ω₁, h (t, Y ω₁) ∂P₁ = 0 := by
        rw [lintegral_eq_zero_iff hmeas_prod]
        change ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) s)ᶜ,
          gammaPDF (n : ℝ) lam t * ∫⁻ ω₁, h (t, Y ω₁) ∂P₁ = 0
        rw [ae_restrict_iff' measurableSet_Ioo.compl]
        exact hzero
      rw [hc, add_zero]
    rw [hsplit]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have hst : 0 < s - t := sub_pos.mpr ht.2
    have hk_not_Ico : k ∉ Finset.Ico n k := by simp
    have hprob := prob_sum_le_lt_add hlam hW_indep hW_law (Finset.Ico n k) hk_not_Ico hst
    rw [Nat.card_Ico] at hprob
    have hint_h :
        ∫⁻ ω₁, h (t, Y ω₁) ∂P₁ =
          gammaPDF (α * t) β s *
            P₁ {ω₁ | U ω₁ ≤ s - t ∧ s - t < U ω₁ + W k ω₁} := by
      have heq_set :
          {ω₁ : Ω₁ | U ω₁ ≤ s - t ∧ s - t < U ω₁ + W k ω₁} =
            Y ⁻¹' {q : ℝ × ℝ | t + q.1 ≤ s ∧ s < t + q.1 + q.2} := by
        ext ω₁
        change (U ω₁ ≤ s - t ∧ s - t < U ω₁ + W k ω₁) ↔
          (t + U ω₁ ≤ s ∧ s < t + U ω₁ + W k ω₁)
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      have hq_meas : MeasurableSet {q : ℝ × ℝ | t + q.1 ≤ s ∧ s < t + q.1 + q.2} :=
        (measurableSet_Iic.preimage (measurable_const.add measurable_fst)).inter
          (measurableSet_Ioi.preimage ((measurable_const.add measurable_fst).add measurable_snd))
      have hfun : (fun ω₁ => h (t, Y ω₁)) =
          fun ω₁ => gammaPDF (α * t) β s *
            {q : ℝ × ℝ | t + q.1 ≤ s ∧ s < t + q.1 + q.2}.indicator 1 (Y ω₁) := by
        ext ω₁
        by_cases hc : t + U ω₁ ≤ s ∧ s < t + U ω₁ + W k ω₁
        · have hc1 : (t, Y ω₁) ∈
              {q : ℝ × (ℝ × ℝ) | q.1 + q.2.1 ≤ s ∧ s < q.1 + q.2.1 + q.2.2} := hc
          have hc2 : Y ω₁ ∈ {q : ℝ × ℝ | t + q.1 ≤ s ∧ s < t + q.1 + q.2} := hc
          simp only [h, Set.indicator_of_mem hc1, Set.indicator_of_mem hc2, Pi.one_apply, mul_one]
          exact gammaPDFPos_eq hα ht.1
        · have hc1 : (t, Y ω₁) ∉
              {q : ℝ × (ℝ × ℝ) | q.1 + q.2.1 ≤ s ∧ s < q.1 + q.2.1 + q.2.2} := hc
          have hc2 : Y ω₁ ∉ {q : ℝ × ℝ | t + q.1 ≤ s ∧ s < t + q.1 + q.2} := hc
          simp [h, Set.indicator_of_notMem hc1, Set.indicator_of_notMem hc2]
      have hq1 : Measurable
          ({q : ℝ × ℝ | t + q.1 ≤ s ∧ s < t + q.1 + q.2}.indicator (1 : ℝ × ℝ → ENNReal)) :=
        measurable_const.indicator hq_meas
      have hmeas_ind : AEMeasurable
          (fun ω₁ : Ω₁ => {q : ℝ × ℝ | t + q.1 ≤ s ∧ s < t + q.1 + q.2}.indicator
            (1 : ℝ × ℝ → ENNReal) (Y ω₁)) P₁ :=
        hq1.comp_aemeasurable hY_ae
      rw [hfun, lintegral_const_mul'' _ hmeas_ind,
        ← lintegral_map' hq1.aemeasurable hY_ae,
        lintegral_indicator_one hq_meas, Measure.map_apply_of_aemeasurable hY_ae hq_meas,
        ← heq_set]
    rw [hint_h, hprob, mul_comm (gammaPDF (α * t) β s)]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
  rw [OMA.S_mo_474968_c2.subordinatedPMF, if_neg (not_lt.mpr hnk)]
  let K : ℝ → ℝ → ENNReal := fun s t =>
    Set.indicator {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}
      (fun p => gammaPDF (n : ℝ) lam p.2 *
        (ENNReal.ofReal
          (Real.exp (-(lam * (p.1 - p.2))) * (lam * (p.1 - p.2)) ^ (k - n) /
            ((k - n).factorial : ℝ)) *
          gammaPDFPos α β (p.2, p.1))) (s, t)
  have hK_meas : Measurable (Function.uncurry K) := by
    have hset : MeasurableSet {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1} :=
      (measurableSet_Ioi.preimage measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst)
    have hf1 : Measurable (fun p : ℝ × ℝ => gammaPDF (n : ℝ) lam p.2) :=
      (measurable_gammaPDF _ _).comp measurable_snd
    have hf2 : Measurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal
          (Real.exp (-(lam * (p.1 - p.2))) * (lam * (p.1 - p.2)) ^ (k - n) /
            ((k - n).factorial : ℝ))) := by
      refine ENNReal.measurable_ofReal.comp ?_
      have hd : Measurable (fun p : ℝ × ℝ => lam * (p.1 - p.2)) :=
        measurable_const.mul (measurable_fst.sub measurable_snd)
      exact ((hd.neg.exp).mul (hd.pow_const (k - n))).div_const _
    have hf3 : Measurable (fun p : ℝ × ℝ => gammaPDFPos α β (p.2, p.1)) :=
      (measurable_gammaPDFPos α β).comp measurable_swap
    exact (hf1.mul (hf2.mul hf3)).indicator hset
  have hlhs_K :
      ∫⁻ s in Ioi (0 : ℝ),
        ∫⁻ t in Ioo (0 : ℝ) s,
          gammaPDF (n : ℝ) lam t *
            (ENNReal.ofReal
              (Real.exp (-(lam * (s - t))) * (lam * (s - t)) ^ (k - n) /
                ((k - n).factorial : ℝ)) *
              gammaPDF (α * t) β s) =
      ∫⁻ s, ∫⁻ t, K s t := by
    rw [← lintegral_indicator measurableSet_Ioi]
    congr 1; ext s
    by_cases hs : 0 < s
    · have hs' : s ∈ Ioi (0 : ℝ) := hs
      rw [Set.indicator_of_mem hs', ← lintegral_indicator measurableSet_Ioo]
      congr 1; ext t
      by_cases ht : 0 < t ∧ t < s
      · have ht1 : t ∈ Ioo (0 : ℝ) s := ht
        have ht2 : (s, t) ∈ {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1} := ht
        simp only [K, Set.indicator_of_mem ht1, Set.indicator_of_mem ht2, gammaPDFPos_eq hα ht.1]
      · have ht1 : t ∉ Ioo (0 : ℝ) s := ht
        have ht2 : (s, t) ∉ {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1} := ht
        simp [K, Set.indicator_of_notMem ht1, Set.indicator_of_notMem ht2]
    · have hs' : s ∉ Ioi (0 : ℝ) := hs
      rw [Set.indicator_of_notMem hs']
      have h0 : ∀ t : ℝ, K s t = 0 := by
        intro t
        have hnot : (s, t) ∉ {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1} := by
          rintro ⟨h1, h2⟩; exact hs (lt_trans h1 h2)
        exact Set.indicator_of_notMem hnot _
      simp [h0]
  rw [hlhs_K, lintegral_lintegral_swap hK_meas.aemeasurable]
  rw [← lintegral_indicator measurableSet_Ioi]
  congr 1; ext t
  by_cases ht : 0 < t
  · have ht' : t ∈ Ioi (0 : ℝ) := ht
    have hmeas_s : Measurable (fun s : ℝ =>
        ENNReal.ofReal
          (Real.exp (-(lam * (s - t))) * (lam * (s - t)) ^ (k - n) /
            ((k - n).factorial : ℝ)) *
          gammaPDF (α * t) β s) := by
      have hd : Measurable (fun s : ℝ => lam * (s - t)) :=
        measurable_const.mul (measurable_id.sub measurable_const)
      exact (ENNReal.measurable_ofReal.comp
        (((hd.neg.exp).mul (hd.pow_const (k - n))).div_const _)).mul
        (measurable_gammaPDF _ _)
    rw [Set.indicator_of_mem ht', ← lintegral_const_mul _ hmeas_s,
      ← lintegral_indicator measurableSet_Ioi]
    congr 1; ext s
    by_cases hs : t < s
    · have hs1 : s ∈ Ioi t := hs
      have hs2 : (s, t) ∈ {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1} := ⟨ht, hs⟩
      simp only [K, Set.indicator_of_mem hs1, Set.indicator_of_mem hs2, gammaPDFPos_eq hα ht]
    · have hs1 : s ∉ Ioi t := hs
      have hs2 : (s, t) ∉ {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1} := by
        rintro ⟨_, h2⟩; exact hs h2
      simp [K, Set.indicator_of_notMem hs1, Set.indicator_of_notMem hs2]
  · have ht' : t ∉ Ioi (0 : ℝ) := ht
    rw [Set.indicator_of_notMem ht']
    have h0 : ∀ s : ℝ, K s t = 0 := by
      intro s
      have hnot : (s, t) ∉ {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1} := by
        rintro ⟨h1, _⟩; exact ht h1
      exact Set.indicator_of_notMem hnot _
    simp [h0]

lemma subordinated_lt
    {Ω₁ : Type*} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {lam α β : ℝ} (hlam : 0 < lam) (hα : 0 < α)
    {W : ℕ → Ω₁ → ℝ} {T : ℕ → Ω₁ → ℝ}
    (hW_indep : iIndepFun W P₁)
    (hW_law : ∀ i : ℕ, HasLaw (W i) (expMeasure lam) P₁)
    (hW_pos : ∀ i : ℕ, ∀ ω₁ : Ω₁, 0 < W i ω₁)
    (hT : ∀ n : ℕ, ∀ ω₁ : Ω₁, T n ω₁ = ∑ i ∈ Finset.range n, W i ω₁)
    {n k : ℕ} (hn : 0 < n) (hkn : k < n) :
    ∫⁻ s in Ioi (0 : ℝ),
      ∫⁻ ω₁, Set.indicator {ω₁ | T k ω₁ ≤ s ∧ s < T (k + 1) ω₁}
        (fun ω₁ => gammaPDF (α * T n ω₁) β s) ω₁ ∂P₁ =
    OMA.S_mo_474968_c2.subordinatedPMF lam α β n k := by
  let A : Ω₁ → ℝ := fun ω₁ => ∑ i ∈ Finset.range k, W i ω₁
  let B : Ω₁ → ℝ := W k
  let C : Ω₁ → ℝ := fun ω₁ => ∑ i ∈ Finset.Ico (k + 1) n, W i ω₁
  have hA_ae : AEMeasurable A P₁ := aemeasurable_finset_sum_W hW_law (Finset.range k)
  have hB_ae : AEMeasurable B P₁ := (hW_law k).aemeasurable
  have hC_ae : AEMeasurable C P₁ := aemeasurable_finset_sum_W hW_law (Finset.Ico (k + 1) n)
  have : IsProbabilityMeasure (P₁.map A) := Measure.isProbabilityMeasure_map hA_ae
  have : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have : IsProbabilityMeasure (P₁.map C) := Measure.isProbabilityMeasure_map hC_ae
  have hdisj_AC : Disjoint (Finset.range k) (Finset.Ico (k + 1) n) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rw [Finset.mem_range] at hi1
    rw [Finset.mem_Ico] at hi2
    omega
  have hI_A_CB : IndepFun A (fun ω₁ => (C ω₁, B ω₁)) P₁ :=
    indepFun_finset_sum_pair hW_indep (fun i => (hW_law i).aemeasurable)
      (Finset.range k) (Finset.Ico (k + 1) n) k hdisj_AC Finset.notMem_range_self
  have hk_not_C : k ∉ Finset.Ico (k + 1) n := by simp
  have hI_CB : IndepFun C B P₁ := indepFun_sum_of_notMem hW_indep hW_law hk_not_C
  have hprod_map : P₁.map (fun ω₁ => (A ω₁, (C ω₁, B ω₁))) =
      (P₁.map A).prod ((P₁.map C).prod (expMeasure lam)) := by
    rw [hI_A_CB.map_prod_eq_prod_map_map hA_ae (hC_ae.prodMk hB_ae),
      hI_CB.map_prod_eq_prod_map_map hC_ae hB_ae, (hW_law k).map_eq]
  have hTn_eq : ∀ ω₁, T n ω₁ = A ω₁ + B ω₁ + C ω₁ := by
    intro ω₁
    rw [hT n ω₁, ← Finset.sum_range_add_sum_Ico (fun i => W i ω₁) hkn, Finset.sum_range_succ]
  have hTk_eq : ∀ ω₁, T k ω₁ = A ω₁ := fun ω₁ => hT k ω₁
  have hTk1_eq : ∀ ω₁, T (k + 1) ω₁ = A ω₁ + B ω₁ := by
    intro ω₁; rw [hT (k + 1) ω₁, Finset.sum_range_succ]
  have hinner : ∀ s : ℝ, 0 < s →
      ∫⁻ ω₁, Set.indicator {ω₁ | T k ω₁ ≤ s ∧ s < T (k + 1) ω₁}
        (fun ω₁ => gammaPDF (α * T n ω₁) β s) ω₁ ∂P₁ =
      ∫⁻ t in Ioi s,
        gammaPDF (n : ℝ) lam t *
          (ENNReal.ofReal
            (((n - 1).choose k : ℝ) * (s / t) ^ k * (1 - s / t) ^ (n - 1 - k)) *
            gammaPDF (α * t) β s) := by
    intro s hs
    let h : ℝ × (ℝ × ℝ) → ENNReal := fun p =>
      Set.indicator {q : ℝ × (ℝ × ℝ) | q.1 ≤ s ∧ s < q.1 + q.2.2}
        (fun q => gammaPDFPos α β (q.1 + q.2.2 + q.2.1, s)) p
    have hh_meas : Measurable h := by
      have hset : MeasurableSet {q : ℝ × (ℝ × ℝ) | q.1 ≤ s ∧ s < q.1 + q.2.2} :=
        (measurableSet_Iic.preimage measurable_fst).inter
          (measurableSet_Ioi.preimage (measurable_fst.add (measurable_snd.comp measurable_snd)))
      exact ((measurable_gammaPDFPos α β).comp
        (((measurable_fst.add (measurable_snd.comp measurable_snd)).add
          (measurable_fst.comp measurable_snd)).prodMk measurable_const)).indicator hset
    have hcomp_eq :
        (fun ω₁ => Set.indicator {ω₁ | T k ω₁ ≤ s ∧ s < T (k + 1) ω₁}
          (fun ω₁ => gammaPDF (α * T n ω₁) β s) ω₁) =
        fun ω₁ => h (A ω₁, (C ω₁, B ω₁)) := by
      ext ω₁
      by_cases hc : T k ω₁ ≤ s ∧ s < T (k + 1) ω₁
      · have hc1 : ω₁ ∈ {ω₁ | T k ω₁ ≤ s ∧ s < T (k + 1) ω₁} := hc
        have hc2 : (A ω₁, (C ω₁, B ω₁)) ∈
            {q : ℝ × (ℝ × ℝ) | q.1 ≤ s ∧ s < q.1 + q.2.2} := by
          change A ω₁ ≤ s ∧ s < A ω₁ + B ω₁
          rwa [← hTk1_eq ω₁, ← hTk_eq ω₁]
        simp only [h, Set.indicator_of_mem hc1, Set.indicator_of_mem hc2, ← hTn_eq ω₁]
        exact (gammaPDFPos_eq hα (T_pos hW_pos hT hn ω₁)).symm
      · have hc1 : ω₁ ∉ {ω₁ | T k ω₁ ≤ s ∧ s < T (k + 1) ω₁} := hc
        have hc2 : (A ω₁, (C ω₁, B ω₁)) ∉
            {q : ℝ × (ℝ × ℝ) | q.1 ≤ s ∧ s < q.1 + q.2.2} := by
          change ¬ (A ω₁ ≤ s ∧ s < A ω₁ + B ω₁)
          rwa [← hTk1_eq ω₁, ← hTk_eq ω₁]
        simp [h, Set.indicator_of_notMem hc1, Set.indicator_of_notMem hc2]
    rw [hcomp_eq, ← lintegral_map' hh_meas.aemeasurable (hA_ae.prodMk (hC_ae.prodMk hB_ae)),
      hprod_map, lintegral_prod _ hh_meas.aemeasurable]
    have hprod2 : ∀ a : ℝ,
        ∫⁻ q, h (a, q) ∂((P₁.map C).prod (expMeasure lam)) =
          ∫⁻ c, ∫⁻ b, h (a, (c, b)) ∂(expMeasure lam) ∂(P₁.map C) := fun a =>
      lintegral_prod _ (hh_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable
    simp_rw [hprod2]
    have hmeas_e : Measurable (exponentialPDF lam) := measurable_exponentialPDF lam
    let M : (ℝ × ℝ) → ℝ → ENNReal := fun ac t =>
      Set.indicator {q : (ℝ × ℝ) × ℝ | q.1.1 ≤ s ∧ s < q.2 - q.1.2}
        (fun q => gammaPDFPos α β (q.2, s) * exponentialPDF lam (q.2 - q.1.1 - q.1.2)) (ac, t)
    have hM_meas : Measurable (Function.uncurry M) := by
      have hset : MeasurableSet {q : (ℝ × ℝ) × ℝ | q.1.1 ≤ s ∧ s < q.2 - q.1.2} :=
        (measurableSet_Iic.preimage (measurable_fst.comp measurable_fst)).inter
          (measurableSet_Ioi.preimage (measurable_snd.sub (measurable_snd.comp measurable_fst)))
      have hf1 : Measurable (fun q : (ℝ × ℝ) × ℝ => gammaPDFPos α β (q.2, s)) :=
        (measurable_gammaPDFPos α β).comp (measurable_snd.prodMk measurable_const)
      have hf2 : Measurable (fun q : (ℝ × ℝ) × ℝ => exponentialPDF lam (q.2 - q.1.1 - q.1.2)) :=
        hmeas_e.comp ((measurable_snd.sub (measurable_fst.comp measurable_fst)).sub
          (measurable_snd.comp measurable_fst))
      exact (hf1.mul hf2).indicator hset
    have hb_shift : ∀ a c : ℝ,
        ∫⁻ b, h (a, (c, b)) ∂(expMeasure lam) = ∫⁻ t, M (a, c) t := by
      intro a c
      have hexp_eq : expMeasure lam = volume.withDensity (exponentialPDF lam) := rfl
      have hmeas_b : Measurable (fun b : ℝ => h (a, (c, b))) :=
        hh_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      rw [hexp_eq, lintegral_withDensity_eq_lintegral_mul volume hmeas_e hmeas_b]
      simp_rw [Pi.mul_apply]
      have hsub := lintegral_add_left_eq_self (μ := volume) (fun t => M (a, c) t) (a + c)
      rw [← hsub]
      congr 1; ext b
      have h1 : a + c + b - c = a + b := by ring
      have h2 : a + c + b - a - c = b := by ring
      have h3 : a + b + c = a + c + b := by ring
      by_cases hc : a ≤ s ∧ s < a + b
      · have hc1 : (a, (c, b)) ∈ {q : ℝ × (ℝ × ℝ) | q.1 ≤ s ∧ s < q.1 + q.2.2} := hc
        have hc2 : ((a, c), a + c + b) ∈ {q : (ℝ × ℝ) × ℝ | q.1.1 ≤ s ∧ s < q.2 - q.1.2} := by
          change a ≤ s ∧ s < a + c + b - c; rwa [h1]
        simp only [h, M, Set.indicator_of_mem hc1, Set.indicator_of_mem hc2, h2, h3, mul_comm]
      · have hc1 : (a, (c, b)) ∉ {q : ℝ × (ℝ × ℝ) | q.1 ≤ s ∧ s < q.1 + q.2.2} := hc
        have hc2 : ((a, c), a + c + b) ∉ {q : (ℝ × ℝ) × ℝ | q.1.1 ≤ s ∧ s < q.2 - q.1.2} := by
          change ¬ (a ≤ s ∧ s < a + c + b - c); rwa [h1]
        simp [h, M, Set.indicator_of_notMem hc1, Set.indicator_of_notMem hc2]
    simp_rw [hb_shift]
    have hpack :
        ∫⁻ a, ∫⁻ c, ∫⁻ t, M (a, c) t ∂volume ∂(P₁.map C) ∂(P₁.map A) =
          ∫⁻ ac, ∫⁻ t, M ac t ∂volume ∂((P₁.map A).prod (P₁.map C)) := by
      have hmeas_ac : Measurable (fun ac : ℝ × ℝ => ∫⁻ t, M ac t ∂volume) :=
        hM_meas.lintegral_prod_right'
      exact (lintegral_prod (fun ac => ∫⁻ t, M ac t ∂volume) hmeas_ac.aemeasurable).symm
    rw [hpack, lintegral_lintegral_swap hM_meas.aemeasurable]
    have hunpack : ∀ t : ℝ,
        ∫⁻ ac, M ac t ∂((P₁.map A).prod (P₁.map C)) =
          ∫⁻ a, ∫⁻ c, M (a, c) t ∂(P₁.map C) ∂(P₁.map A) := fun t =>
      lintegral_prod _ (hM_meas.comp (measurable_id.prodMk measurable_const)).aemeasurable
    simp_rw [hunpack]
    have hzero_t : ∀ t : ℝ, t ≤ s →
        ∫⁻ a, ∫⁻ c, M (a, c) t ∂(P₁.map C) ∂(P₁.map A) = 0 := by
      intro t hts
      have hC_ae : ∀ᵐ c ∂(P₁.map C), 0 ≤ c := by
        rw [ae_map_iff hC_ae measurableSet_Ici]
        exact ae_of_all _ fun ω₁ => Finset.sum_nonneg fun i _ => (hW_pos i ω₁).le
      have h0 : ∀ a : ℝ, ∫⁻ c, M (a, c) t ∂(P₁.map C) = 0 := by
        intro a
        have hmeas_c : Measurable (fun c : ℝ => M (a, c) t) :=
          hM_meas.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
        rw [lintegral_eq_zero_iff hmeas_c]
        change ∀ᵐ c ∂(P₁.map C), M (a, c) t = 0
        filter_upwards [hC_ae] with c hc
        have hnot : ((a, c), t) ∉ {q : (ℝ × ℝ) × ℝ | q.1.1 ≤ s ∧ s < q.2 - q.1.2} := by
          rintro ⟨_, h2⟩; linarith
        exact Set.indicator_of_notMem hnot _
      simp [h0]
    rw [← lintegral_add_compl _ (measurableSet_Ioi (a := s))]
    have hcompl :
        ∫⁻ t in (Ioi s)ᶜ, ∫⁻ a, ∫⁻ c, M (a, c) t ∂(P₁.map C) ∂(P₁.map A) = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Ioi.compl (g := fun _ => 0)]
      · exact lintegral_zero
      · intro t ht
        exact hzero_t t (not_lt.mp ht)
    rw [hcompl, add_zero]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t (hts : s < t) => ?_
    have ht_pos : 0 < t := lt_trans hs hts
    have hts_pos : 0 < t - s := sub_pos.mpr hts
    have hfactor : ∀ a : ℝ,
        ∫⁻ c, M (a, c) t ∂(P₁.map C) =
          Set.indicator (Iic s)
            (fun a => gammaPDF (α * t) β s * ENNReal.ofReal (lam * Real.exp (-(lam * t))) *
              ENNReal.ofReal (Real.exp (lam * a)) *
              ∫⁻ c in Iio (t - s), ENNReal.ofReal (Real.exp (lam * c)) ∂(P₁.map C)) a := by
      intro a
      by_cases has : a ≤ s
      · have has' : a ∈ Iic s := has
        rw [Set.indicator_of_mem has']
        rw [← lintegral_const_mul _ (measurable_ofReal_exp_mul lam),
          ← lintegral_indicator measurableSet_Iio]
        congr 1; ext c
        by_cases hc : c < t - s
        · have hc1 : ((a, c), t) ∈ {q : (ℝ × ℝ) × ℝ | q.1.1 ≤ s ∧ s < q.2 - q.1.2} :=
            ⟨has, by linarith⟩
          have hc2 : c ∈ Iio (t - s) := hc
          have hpos_tac : 0 ≤ t - a - c := by linarith
          simp only [M, Set.indicator_of_mem hc1, Set.indicator_of_mem hc2,
            gammaPDFPos_eq hα ht_pos, exponentialPDF_of_nonneg hpos_tac]
          rw [mul_assoc, mul_assoc]
          congr 1
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          calc
            lam * Real.exp (-(lam * (t - a - c)))
              = lam * (Real.exp (-(lam * t)) * Real.exp (lam * a) * Real.exp (lam * c)) := by
                  rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
            _ = lam * Real.exp (-(lam * t)) * (Real.exp (lam * a) * Real.exp (lam * c)) := by ring
        · have hc1 : ((a, c), t) ∉ {q : (ℝ × ℝ) × ℝ | q.1.1 ≤ s ∧ s < q.2 - q.1.2} := by
            rintro ⟨_, h2⟩; exact hc (by linarith)
          have hc2 : c ∉ Iio (t - s) := hc
          simp [M, Set.indicator_of_notMem hc1, Set.indicator_of_notMem hc2]
      · have has' : a ∉ Iic s := has
        rw [Set.indicator_of_notMem has']
        have h0 : ∀ c : ℝ, M (a, c) t = 0 := by
          intro c
          have hc' : ((a, c), t) ∉ {q : (ℝ × ℝ) × ℝ | q.1.1 ≤ s ∧ s < q.2 - q.1.2} := by
            rintro ⟨h1, _⟩; exact has h1
          exact Set.indicator_of_notMem hc' _
        simp [h0]
    simp_rw [hfactor]
    rw [lintegral_indicator measurableSet_Iic]
    have hpull_a :
        ∫⁻ a in Iic s,
          gammaPDF (α * t) β s * ENNReal.ofReal (lam * Real.exp (-(lam * t))) *
            ENNReal.ofReal (Real.exp (lam * a)) *
            ∫⁻ c in Iio (t - s), ENNReal.ofReal (Real.exp (lam * c)) ∂(P₁.map C) ∂(P₁.map A) =
        gammaPDF (α * t) β s * ENNReal.ofReal (lam * Real.exp (-(lam * t))) *
          (∫⁻ c in Iio (t - s), ENNReal.ofReal (Real.exp (lam * c)) ∂(P₁.map C)) *
          ∫⁻ a in Iic s, ENNReal.ofReal (Real.exp (lam * a)) ∂(P₁.map A) := by
      rw [← lintegral_const_mul _ (measurable_ofReal_exp_mul lam)]
      congr 1; ext a; ring
    rw [hpull_a,
      lintegral_exp_Iic_map_sum_W hlam hW_indep hW_law (Finset.range k) hs,
      lintegral_exp_Iio_map_sum_W hlam hW_indep hW_law (Finset.Ico (k + 1) n) hts_pos,
      Finset.card_range, Nat.card_Ico]
    have hsub_eq : n - (k + 1) = n - 1 - k := by omega
    rw [hsub_eq]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hkm : k ≤ m := Nat.lt_succ_iff.mp hkn
    have hadd_m : k + (m - k) = m := Nat.add_sub_of_le hkm
    change gammaPDF (α * t) β s * ENNReal.ofReal (lam * Real.exp (-(lam * t))) *
        ENNReal.ofReal ((lam * (t - s)) ^ (m - k) / ((m - k).factorial : ℝ)) *
        ENNReal.ofReal ((lam * s) ^ k / (k.factorial : ℝ)) =
      gammaPDF ((m + 1 : ℕ) : ℝ) lam t *
        (ENNReal.ofReal ((m.choose k : ℝ) * (s / t) ^ k * (1 - s / t) ^ (m - k)) *
          gammaPDF (α * t) β s)
    rw [show gammaPDF ((m + 1 : ℕ) : ℝ) lam t =
        ENNReal.ofReal (gammaPDFReal ((m + 1 : ℕ) : ℝ) lam t) from rfl,
      gammaPDFReal_nat_succ m ht_pos.le]
    have hchoose : ((m.choose k : ℝ) * (k.factorial : ℝ) * ((m - k).factorial : ℝ)) =
        (m.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
    have hprod_real :
        ENNReal.ofReal (lam * Real.exp (-(lam * t))) *
          ENNReal.ofReal ((lam * (t - s)) ^ (m - k) / ((m - k).factorial : ℝ)) *
          ENNReal.ofReal ((lam * s) ^ k / (k.factorial : ℝ)) =
        ENNReal.ofReal (lam ^ (m + 1) / (m.factorial : ℝ) * t ^ m * Real.exp (-(lam * t))) *
          ENNReal.ofReal ((m.choose k : ℝ) * (s / t) ^ k * (1 - s / t) ^ (m - k)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hts_div : 1 - s / t = (t - s) / t := by field_simp
      rw [hts_div, div_pow, div_pow, mul_pow, mul_pow]
      have hpow_lam : lam * lam ^ (m - k) * lam ^ k = lam ^ (m + 1) := by
        calc
          lam * lam ^ (m - k) * lam ^ k = lam * (lam ^ k * lam ^ (m - k)) := by ring
          _ = lam * lam ^ (k + (m - k)) := by rw [← pow_add]
          _ = lam ^ (m + 1) := by rw [hadd_m, pow_succ']
      have hpow_t : t ^ k * t ^ (m - k) = t ^ m := by
        rw [← pow_add, hadd_m]
      have hfac_k : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hfac_mk : ((m - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfac_m : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have ht_ne : t ≠ 0 := ht_pos.ne'
      have htk_ne : t ^ k ≠ 0 := pow_ne_zero k ht_ne
      have htmk_ne : t ^ (m - k) ≠ 0 := pow_ne_zero (m - k) ht_ne
      have hchoose_ne : (m.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkm).ne'
      rw [← hchoose]
      field_simp
      rw [mul_assoc (lam * lam ^ (m - k) * lam ^ k), ← hpow_t, hpow_lam]
    calc
      gammaPDF (α * t) β s * ENNReal.ofReal (lam * Real.exp (-(lam * t))) *
          ENNReal.ofReal ((lam * (t - s)) ^ (m - k) / ((m - k).factorial : ℝ)) *
          ENNReal.ofReal ((lam * s) ^ k / (k.factorial : ℝ))
        = gammaPDF (α * t) β s *
            (ENNReal.ofReal (lam * Real.exp (-(lam * t))) *
              ENNReal.ofReal ((lam * (t - s)) ^ (m - k) / ((m - k).factorial : ℝ)) *
              ENNReal.ofReal ((lam * s) ^ k / (k.factorial : ℝ))) := by ring
      _ = gammaPDF (α * t) β s *
            (ENNReal.ofReal (lam ^ (m + 1) / (m.factorial : ℝ) * t ^ m * Real.exp (-(lam * t))) *
              ENNReal.ofReal ((m.choose k : ℝ) * (s / t) ^ k * (1 - s / t) ^ (m - k))) := by
            rw [hprod_real]
      _ = ENNReal.ofReal (lam ^ (m + 1) / (m.factorial : ℝ) * t ^ m * Real.exp (-(lam * t))) *
            (ENNReal.ofReal ((m.choose k : ℝ) * (s / t) ^ k * (1 - s / t) ^ (m - k)) *
              gammaPDF (α * t) β s) := by ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
  rw [OMA.S_mo_474968_c2.subordinatedPMF, if_pos hkn]
  let K : ℝ → ℝ → ENNReal := fun s t =>
    Set.indicator {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2}
      (fun p => gammaPDF (n : ℝ) lam p.2 *
        (ENNReal.ofReal
          (((n - 1).choose k : ℝ) * (p.1 / p.2) ^ k * (1 - p.1 / p.2) ^ (n - 1 - k)) *
          gammaPDFPos α β (p.2, p.1))) (s, t)
  have hK_meas : Measurable (Function.uncurry K) := by
    have hset : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} :=
      (measurableSet_Ioi.preimage measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_snd)
    have hf1 : Measurable (fun p : ℝ × ℝ => gammaPDF (n : ℝ) lam p.2) :=
      (measurable_gammaPDF _ _).comp measurable_snd
    have hf2 : Measurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal
          (((n - 1).choose k : ℝ) * (p.1 / p.2) ^ k * (1 - p.1 / p.2) ^ (n - 1 - k))) := by
      refine ENNReal.measurable_ofReal.comp ?_
      have hdiv : Measurable (fun p : ℝ × ℝ => p.1 / p.2) := measurable_fst.div measurable_snd
      exact ((measurable_const.mul (hdiv.pow_const k)).mul
        ((measurable_const.sub hdiv).pow_const (n - 1 - k)))
    have hf3 : Measurable (fun p : ℝ × ℝ => gammaPDFPos α β (p.2, p.1)) :=
      (measurable_gammaPDFPos α β).comp measurable_swap
    exact (hf1.mul (hf2.mul hf3)).indicator hset
  have hlhs_K :
      ∫⁻ s in Ioi (0 : ℝ),
        ∫⁻ t in Ioi s,
          gammaPDF (n : ℝ) lam t *
            (ENNReal.ofReal
              (((n - 1).choose k : ℝ) * (s / t) ^ k * (1 - s / t) ^ (n - 1 - k)) *
              gammaPDF (α * t) β s) =
      ∫⁻ s, ∫⁻ t, K s t := by
    rw [← lintegral_indicator measurableSet_Ioi]
    congr 1; ext s
    by_cases hs : 0 < s
    · have hs' : s ∈ Ioi (0 : ℝ) := hs
      rw [Set.indicator_of_mem hs', ← lintegral_indicator measurableSet_Ioi]
      congr 1; ext t
      by_cases hst : s < t
      · have hst1 : t ∈ Ioi s := hst
        have hst2 : (s, t) ∈ {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} := ⟨hs, hst⟩
        simp only [K, Set.indicator_of_mem hst1, Set.indicator_of_mem hst2,
          gammaPDFPos_eq hα (lt_trans hs hst)]
      · have hst1 : t ∉ Ioi s := hst
        have hst2 : (s, t) ∉ {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} := by
          rintro ⟨_, h2⟩; exact hst h2
        simp [K, Set.indicator_of_notMem hst1, Set.indicator_of_notMem hst2]
    · have hs' : s ∉ Ioi (0 : ℝ) := hs
      rw [Set.indicator_of_notMem hs']
      have h0 : ∀ t : ℝ, K s t = 0 := by
        intro t
        have hcond : (s, t) ∉ {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} := by
          rintro ⟨h1, _⟩; exact hs h1
        exact Set.indicator_of_notMem hcond _
      simp [h0]
  rw [hlhs_K, lintegral_lintegral_swap hK_meas.aemeasurable]
  rw [← lintegral_indicator measurableSet_Ioi]
  congr 1; ext t
  by_cases ht : 0 < t
  · have ht' : t ∈ Ioi (0 : ℝ) := ht
    rw [Set.indicator_of_mem ht']
    have hmeas_s : Measurable (fun s : ℝ =>
        ENNReal.ofReal
          (((n - 1).choose k : ℝ) * (s / t) ^ k * (1 - s / t) ^ (n - 1 - k)) *
          gammaPDF (α * t) β s) := by
      have hdiv : Measurable (fun s : ℝ => s / t) := measurable_id.div_const t
      exact (ENNReal.measurable_ofReal.comp
        ((measurable_const.mul (hdiv.pow_const k)).mul
          ((measurable_const.sub hdiv).pow_const (n - 1 - k)))).mul
        (measurable_gammaPDF _ _)
    rw [← lintegral_const_mul _ hmeas_s, ← lintegral_indicator measurableSet_Ioo]
    congr 1; ext s
    by_cases hs : 0 < s ∧ s < t
    · have hs1 : s ∈ Ioo (0 : ℝ) t := hs
      have hs2 : (s, t) ∈ {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} := hs
      simp only [K, Set.indicator_of_mem hs1, Set.indicator_of_mem hs2, gammaPDFPos_eq hα ht]
    · have hs1 : s ∉ Ioo (0 : ℝ) t := hs
      have hs2 : (s, t) ∉ {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} := hs
      simp [K, Set.indicator_of_notMem hs1, Set.indicator_of_notMem hs2]
  · have ht' : t ∉ Ioi (0 : ℝ) := ht
    rw [Set.indicator_of_notMem ht']
    have h0 : ∀ s : ℝ, K s t = 0 := by
      intro s
      have hcond : (s, t) ∉ {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} := by
        rintro ⟨h1, h2⟩; exact ht (lt_trans h1 h2)
      exact Set.indicator_of_notMem hcond _
    simp [h0]

/-! ### Section 5: Positivity, sum to 1, and regime probabilities -/

lemma setLIntegral_pos_of_pos_on_Ioo {f : ℝ → ENNReal} {a b : ℝ} (hab : a < b)
    (hf : Measurable f) (hpos : ∀ x ∈ Ioo a b, 0 < f x) :
    0 < ∫⁻ x in Ioo a b, f x := by
  rw [lintegral_pos_iff_support hf]
  have hsub : Ioo a b ⊆ Function.support f := fun x hx => (hpos x hx).ne'
  have hvol : 0 < volume (Ioo a b) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  have hmeas_eq : volume.restrict (Ioo a b) (Function.support f) = volume (Ioo a b) := by
    rw [Measure.restrict_apply' measurableSet_Ioo, inter_eq_right.mpr hsub]
  rw [hmeas_eq]
  exact hvol

lemma setLIntegral_pos_of_pos_on_Ioi {f : ℝ → ENNReal} (a : ℝ)
    (hf : Measurable f) (hpos : ∀ x ∈ Ioi a, 0 < f x) :
    0 < ∫⁻ x in Ioi a, f x := by
  have hsub : Ioo a (a + 1) ⊆ Ioi a := fun x hx => hx.1
  refine lt_of_lt_of_le (setLIntegral_pos_of_pos_on_Ioo (by linarith) hf
    (fun x hx => hpos x (hsub hx))) ?_
  exact lintegral_mono_set hsub

lemma subordinatedPMF_pos
    {lam α β : ℝ} (hlam : 0 < lam) (hα : 0 < α) (hβ : 0 < β)
    {n : ℕ} (hn : 0 < n) (k : ℕ) :
    0 < OMA.S_mo_474968_c2.subordinatedPMF lam α β n k := by
  unfold OMA.S_mo_474968_c2.subordinatedPMF
  split_ifs with hkn
  · have hF_meas : Measurable (fun p : ℝ × ℝ =>
        Set.indicator {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1}
          (fun q => ENNReal.ofReal
            (((n - 1).choose k : ℝ) * (q.2 / q.1) ^ k * (1 - q.2 / q.1) ^ (n - 1 - k)) *
            gammaPDFPos α β (q.1, q.2)) p) := by
      have hset : MeasurableSet {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1} :=
        (measurableSet_Ioi.preimage measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_fst)
      have hdiv : Measurable (fun q : ℝ × ℝ => q.2 / q.1) := measurable_snd.div measurable_fst
      exact ((ENNReal.measurable_ofReal.comp
        ((measurable_const.mul (hdiv.pow_const k)).mul
          ((measurable_const.sub hdiv).pow_const (n - 1 - k)))).mul
        (measurable_gammaPDFPos α β)).indicator hset
    have houter_eq :
        ∫⁻ t in Ioi (0 : ℝ),
          gammaPDF (n : ℝ) lam t *
            ∫⁻ s in Ioo (0 : ℝ) t,
              ENNReal.ofReal
                (((n - 1).choose k : ℝ) * (s / t) ^ k * (1 - s / t) ^ (n - 1 - k)) *
              gammaPDF (α * t) β s =
        ∫⁻ t in Ioi (0 : ℝ),
          gammaPDF (n : ℝ) lam t *
            ∫⁻ s, Set.indicator {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1}
              (fun q => ENNReal.ofReal
                (((n - 1).choose k : ℝ) * (q.2 / q.1) ^ k * (1 - q.2 / q.1) ^ (n - 1 - k)) *
                gammaPDFPos α β (q.1, q.2)) (t, s) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      congr 1
      rw [← lintegral_indicator measurableSet_Ioo]
      congr 1; ext s
      by_cases hs : 0 < s ∧ s < t
      · have hs1 : s ∈ Ioo (0 : ℝ) t := hs
        have hs2 : (t, s) ∈ {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1} := hs
        simp only [Set.indicator_of_mem hs1, Set.indicator_of_mem hs2, gammaPDFPos_eq hα ht]
      · have hs1 : s ∉ Ioo (0 : ℝ) t := hs
        have hs2 : (t, s) ∉ {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1} := hs
        simp [Set.indicator_of_notMem hs1, Set.indicator_of_notMem hs2]
    rw [houter_eq]
    refine setLIntegral_pos_of_pos_on_Ioi (0 : ℝ)
      ((measurable_gammaPDF _ _).mul hF_meas.lintegral_prod_right') ?_
    intro t (ht : 0 < t)
    refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (gammaPDFReal_pos (by positivity) hlam ht)).ne' ?_
    have hinner_eq :
        ∫⁻ s, Set.indicator {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1}
          (fun q => ENNReal.ofReal
            (((n - 1).choose k : ℝ) * (q.2 / q.1) ^ k * (1 - q.2 / q.1) ^ (n - 1 - k)) *
            gammaPDFPos α β (q.1, q.2)) (t, s) =
        ∫⁻ s in Ioo (0 : ℝ) t,
          ENNReal.ofReal
            (((n - 1).choose k : ℝ) * (s / t) ^ k * (1 - s / t) ^ (n - 1 - k)) *
          gammaPDF (α * t) β s := by
      rw [← lintegral_indicator measurableSet_Ioo]
      congr 1; ext s
      by_cases hs : 0 < s ∧ s < t
      · have hs1 : s ∈ Ioo (0 : ℝ) t := hs
        have hs2 : (t, s) ∈ {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1} := hs
        simp only [Set.indicator_of_mem hs1, Set.indicator_of_mem hs2, gammaPDFPos_eq hα ht]
      · have hs1 : s ∉ Ioo (0 : ℝ) t := hs
        have hs2 : (t, s) ∉ {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1} := hs
        simp [Set.indicator_of_notMem hs1, Set.indicator_of_notMem hs2]
    rw [hinner_eq]
    have hmeas_s : Measurable (fun s : ℝ =>
        ENNReal.ofReal
          (((n - 1).choose k : ℝ) * (s / t) ^ k * (1 - s / t) ^ (n - 1 - k)) *
          gammaPDF (α * t) β s) := by
      have hdiv : Measurable (fun s : ℝ => s / t) := measurable_id.div_const t
      exact (ENNReal.measurable_ofReal.comp
        ((measurable_const.mul (hdiv.pow_const k)).mul
          ((measurable_const.sub hdiv).pow_const (n - 1 - k)))).mul
        (measurable_gammaPDF _ _)
    refine (setLIntegral_pos_of_pos_on_Ioo ht hmeas_s fun s hs => ?_).ne'
    have hchoose_pos : 0 < ((n - 1).choose k : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_sub_one_of_lt hkn))
    have hst_pos : 0 < s / t := div_pos hs.1 ht
    have h1_sub : 0 < 1 - s / t := sub_pos.mpr ((div_lt_one ht).mpr hs.2)
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      (ENNReal.ofReal_pos.mpr (gammaPDFReal_pos (mul_pos hα ht) hβ hs.1)).ne'
  · have hF_meas : Measurable (fun p : ℝ × ℝ =>
        Set.indicator {q : ℝ × ℝ | q.1 < q.2}
          (fun q => ENNReal.ofReal
            (Real.exp (-(lam * (q.2 - q.1))) * (lam * (q.2 - q.1)) ^ (k - n) /
              ((k - n).factorial : ℝ)) *
            gammaPDFPos α β (q.1, q.2)) p) := by
      have hset : MeasurableSet {q : ℝ × ℝ | q.1 < q.2} :=
        measurableSet_lt measurable_fst measurable_snd
      have hd : Measurable (fun q : ℝ × ℝ => lam * (q.2 - q.1)) :=
        measurable_const.mul (measurable_snd.sub measurable_fst)
      exact ((ENNReal.measurable_ofReal.comp
        (((hd.neg.exp).mul (hd.pow_const (k - n))).div_const _)).mul
        (measurable_gammaPDFPos α β)).indicator hset
    have houter_eq :
        ∫⁻ t in Ioi (0 : ℝ),
          gammaPDF (n : ℝ) lam t *
            ∫⁻ s in Ioi t,
              ENNReal.ofReal
                (Real.exp (-(lam * (s - t))) * (lam * (s - t)) ^ (k - n) /
                  ((k - n).factorial : ℝ)) *
              gammaPDF (α * t) β s =
        ∫⁻ t in Ioi (0 : ℝ),
          gammaPDF (n : ℝ) lam t *
            ∫⁻ s, Set.indicator {q : ℝ × ℝ | q.1 < q.2}
              (fun q => ENNReal.ofReal
                (Real.exp (-(lam * (q.2 - q.1))) * (lam * (q.2 - q.1)) ^ (k - n) /
                  ((k - n).factorial : ℝ)) *
                gammaPDFPos α β (q.1, q.2)) (t, s) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      congr 1
      rw [← lintegral_indicator measurableSet_Ioi]
      congr 1; ext s
      by_cases hs : t < s
      · have hs1 : s ∈ Ioi t := hs
        have hs2 : (t, s) ∈ {q : ℝ × ℝ | q.1 < q.2} := hs
        simp only [Set.indicator_of_mem hs1, Set.indicator_of_mem hs2, gammaPDFPos_eq hα ht]
      · have hs1 : s ∉ Ioi t := hs
        have hs2 : (t, s) ∉ {q : ℝ × ℝ | q.1 < q.2} := hs
        simp [Set.indicator_of_notMem hs1, Set.indicator_of_notMem hs2]
    rw [houter_eq]
    refine setLIntegral_pos_of_pos_on_Ioi (0 : ℝ)
      ((measurable_gammaPDF _ _).mul hF_meas.lintegral_prod_right') ?_
    intro t (ht : 0 < t)
    refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (gammaPDFReal_pos (by positivity) hlam ht)).ne' ?_
    have hinner_eq :
        ∫⁻ s, Set.indicator {q : ℝ × ℝ | q.1 < q.2}
          (fun q => ENNReal.ofReal
            (Real.exp (-(lam * (q.2 - q.1))) * (lam * (q.2 - q.1)) ^ (k - n) /
              ((k - n).factorial : ℝ)) *
            gammaPDFPos α β (q.1, q.2)) (t, s) =
        ∫⁻ s in Ioi t,
          ENNReal.ofReal
            (Real.exp (-(lam * (s - t))) * (lam * (s - t)) ^ (k - n) /
              ((k - n).factorial : ℝ)) *
          gammaPDF (α * t) β s := by
      rw [← lintegral_indicator measurableSet_Ioi]
      congr 1; ext s
      by_cases hs : t < s
      · have hs1 : s ∈ Ioi t := hs
        have hs2 : (t, s) ∈ {q : ℝ × ℝ | q.1 < q.2} := hs
        simp only [Set.indicator_of_mem hs1, Set.indicator_of_mem hs2, gammaPDFPos_eq hα ht]
      · have hs1 : s ∉ Ioi t := hs
        have hs2 : (t, s) ∉ {q : ℝ × ℝ | q.1 < q.2} := hs
        simp [Set.indicator_of_notMem hs1, Set.indicator_of_notMem hs2]
    rw [hinner_eq]
    have hmeas_s : Measurable (fun s : ℝ =>
        ENNReal.ofReal
          (Real.exp (-(lam * (s - t))) * (lam * (s - t)) ^ (k - n) /
            ((k - n).factorial : ℝ)) *
          gammaPDF (α * t) β s) := by
      have hd : Measurable (fun s : ℝ => lam * (s - t)) :=
        measurable_const.mul (measurable_id.sub measurable_const)
      exact (ENNReal.measurable_ofReal.comp
        (((hd.neg.exp).mul (hd.pow_const (k - n))).div_const _)).mul
        (measurable_gammaPDF _ _)
    refine (setLIntegral_pos_of_pos_on_Ioi t hmeas_s fun s (hs : t < s) => ?_).ne'
    have hst : 0 < s - t := sub_pos.mpr hs
    have hs_pos : 0 < s := lt_trans ht hs
    have hfac : 0 < ((k - n).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      (ENNReal.ofReal_pos.mpr (gammaPDFReal_pos (mul_pos hα ht) hβ hs_pos)).ne'

lemma regime_lt_int
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {lam α β : ℝ} (hlam : 0 < lam) (hα : 0 < α)
    {W : ℕ → Ω₁ → ℝ} {T : ℕ → Ω₁ → ℝ} {G : ℝ → Ω₂ → ℝ}
    (hW_indep : iIndepFun W P₁)
    (hW_law : ∀ i : ℕ, HasLaw (W i) (expMeasure lam) P₁)
    (hW_pos : ∀ i : ℕ, ∀ ω₁ : Ω₁, 0 < W i ω₁)
    (hT : ∀ n : ℕ, ∀ ω₁ : Ω₁, T n ω₁ = ∑ i ∈ Finset.range n, W i ω₁)
    (hG_meas : Measurable (Function.uncurry G))
    (hG_law : ∀ t : ℝ, 0 < t → HasLaw (G t) (gammaMeasure (α * t) β) P₂)
    {n : ℕ} (hn : 0 < n) :
    (P₁.prod P₂) {p : Ω₁ × Ω₂ | G (T n p.1) p.2 < T n p.1} =
      ∫⁻ t in Ioi (0 : ℝ),
        gammaPDF (n : ℝ) lam t * ∫⁻ s in Ioo (0 : ℝ) t, gammaPDF (α * t) β s := by
  have hTn_law : HasLaw (T n) (gammaMeasure (n : ℝ) lam) P₁ :=
    hasLaw_T hlam hW_indep hW_law hT hn
  let Tn' : Ω₁ → ℝ := hTn_law.aemeasurable.mk (T n)
  have hTn'_meas : Measurable Tn' := hTn_law.aemeasurable.measurable_mk
  have hTn'_ae : T n =ᵐ[P₁] Tn' := hTn_law.aemeasurable.ae_eq_mk
  let E : Set (Ω₁ × Ω₂) := {p | G (T n p.1) p.2 < T n p.1}
  let E' : Set (Ω₁ × Ω₂) := {p | G (Tn' p.1) p.2 < Tn' p.1}
  have hE'_meas : MeasurableSet E' :=
    measurableSet_lt (hG_meas.comp ((hTn'_meas.comp measurable_fst).prodMk measurable_snd))
      (hTn'_meas.comp measurable_fst)
  have hEE'_ae : E =ᵐ[P₁.prod P₂] E' := by
    have hfst : ∀ᵐ p ∂(P₁.prod P₂), T n p.1 = Tn' p.1 :=
      Measure.quasiMeasurePreserving_fst.ae hTn'_ae
    filter_upwards [hfst] with p hp
    simp only [eq_iff_iff]
    change G (T n p.1) p.2 < T n p.1 ↔ G (Tn' p.1) p.2 < Tn' p.1
    rw [hp]
  rw [measure_congr hEE'_ae, Measure.prod_apply hE'_meas]
  let g : ℝ → ENNReal := fun t =>
    ∫⁻ s, Set.indicator {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1}
      (fun q => gammaPDFPos α β (q.1, q.2)) (t, s)
  have hg_meas : Measurable g := by
    have hset : MeasurableSet {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1} :=
      (measurableSet_Ioi.preimage measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst)
    exact ((measurable_gammaPDFPos α β).indicator hset).lintegral_prod_right'
  have hsec : ∀ᵐ ω₁ ∂P₁, P₂ (Prod.mk ω₁ ⁻¹' E') = g (T n ω₁) := by
    filter_upwards [hTn'_ae] with ω₁ hω
    have hpos : 0 < T n ω₁ := T_pos hW_pos hT hn ω₁
    have hpre : Prod.mk ω₁ ⁻¹' E' = {ω₂ | G (T n ω₁) ω₂ ∈ Iio (T n ω₁)} := by
      ext ω₂
      change G (Tn' ω₁) ω₂ < Tn' ω₁ ↔ G (T n ω₁) ω₂ < T n ω₁
      rw [hω]
    rw [hpre, hasLaw_measure_preimage (hG_law (T n ω₁) hpos) measurableSet_Iio,
      gammaMeasure, withDensity_apply _ measurableSet_Iio]
    have hsplit : Iio (T n ω₁) = Iic (0 : ℝ) ∪ Ioo (0 : ℝ) (T n ω₁) := by
      ext s
      simp only [mem_Iio, mem_union, mem_Iic, mem_Ioo]
      constructor
      · intro hs
        by_cases h0 : s ≤ 0
        · exact Or.inl h0
        · exact Or.inr ⟨not_le.mp h0, hs⟩
      · rintro (h0 | ⟨_, h2⟩)
        · exact lt_of_le_of_lt h0 hpos
        · exact h2
    rw [hsplit, lintegral_union measurableSet_Ioo]
    · have hzero : ∫⁻ s in Iic (0 : ℝ), gammaPDF (α * T n ω₁) β s = 0 := by
        rw [Measure.restrict_congr_set Iio_ae_eq_Iic.symm]
        exact lintegral_gammaPDF_of_nonpos le_rfl
      rw [hzero, zero_add, ← lintegral_indicator measurableSet_Ioo]
      congr 1; ext s
      by_cases hs : 0 < s ∧ s < T n ω₁
      · have hs1 : s ∈ Ioo (0 : ℝ) (T n ω₁) := hs
        have hs2 : (T n ω₁, s) ∈ {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1} := hs
        simp only [Set.indicator_of_mem hs1, Set.indicator_of_mem hs2, gammaPDFPos_eq hα hpos]
      · have hs1 : s ∉ Ioo (0 : ℝ) (T n ω₁) := hs
        have hs2 : (T n ω₁, s) ∉ {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1} := hs
        simp [Set.indicator_of_notMem hs1, Set.indicator_of_notMem hs2]
    · rw [Set.disjoint_iff_forall_ne]
      intro a ha b hb; exact ne_of_lt (lt_of_le_of_lt ha hb.1)
  rw [lintegral_congr_ae hsec, hTn_law.lintegral_comp hg_meas.aemeasurable,
    gammaMeasure, lintegral_withDensity_eq_lintegral_mul volume (measurable_gammaPDF _ _) hg_meas]
  simp_rw [Pi.mul_apply]
  rw [← lintegral_add_compl _ (measurableSet_Ioi (a := (0 : ℝ)))]
  have hcompl : ∫⁻ t in (Ioi (0 : ℝ))ᶜ, gammaPDF (n : ℝ) lam t * g t = 0 := by
    rw [compl_Ioi, Measure.restrict_congr_set Iio_ae_eq_Iic.symm]
    rw [setLIntegral_congr_fun measurableSet_Iio (g := fun _ => 0)]
    · exact lintegral_zero
    · intro t (ht : t < 0); dsimp only; rw [gammaPDF_of_neg ht, zero_mul]
  rw [hcompl, add_zero]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  dsimp only [g]
  congr 1
  rw [← lintegral_indicator measurableSet_Ioo]
  congr 1; ext s
  by_cases hs : 0 < s ∧ s < t
  · have hs1 : s ∈ Ioo (0 : ℝ) t := hs
    have hs2 : (t, s) ∈ {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1} := hs
    simp only [Set.indicator_of_mem hs1, Set.indicator_of_mem hs2, gammaPDFPos_eq hα ht]
  · have hs1 : s ∉ Ioo (0 : ℝ) t := hs
    have hs2 : (t, s) ∉ {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1} := hs
    simp [Set.indicator_of_notMem hs1, Set.indicator_of_notMem hs2]

lemma regime_ge_int
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {lam α β : ℝ} (hlam : 0 < lam) (hα : 0 < α)
    {W : ℕ → Ω₁ → ℝ} {T : ℕ → Ω₁ → ℝ} {N : ℝ → Ω₁ → ℕ} {G : ℝ → Ω₂ → ℝ}
    (hW_indep : iIndepFun W P₁)
    (hW_law : ∀ i : ℕ, HasLaw (W i) (expMeasure lam) P₁)
    (hW_pos : ∀ i : ℕ, ∀ ω₁ : Ω₁, 0 < W i ω₁)
    (hT : ∀ n : ℕ, ∀ ω₁ : Ω₁, T n ω₁ = ∑ i ∈ Finset.range n, W i ω₁)
    (hN : ∀ k : ℕ, ∀ s : ℝ, 0 ≤ s → ∀ ω₁ : Ω₁, T k ω₁ ≤ s ↔ k ≤ N s ω₁)
    (hG_meas : Measurable (Function.uncurry G))
    (hG_nonneg : ∀ t : ℝ, ∀ ω₂ : Ω₂, 0 ≤ G t ω₂)
    (hG_law : ∀ t : ℝ, 0 < t → HasLaw (G t) (gammaMeasure (α * t) β) P₂)
    {n : ℕ} (hn : 0 < n) :
    (P₁.prod P₂) {p : Ω₁ × Ω₂ | n ≤ N (G (T n p.1) p.2) p.1} =
      ∫⁻ t in Ioi (0 : ℝ),
        gammaPDF (n : ℝ) lam t * ∫⁻ s in Ioi t, gammaPDF (α * t) β s := by
  have hset_eq :
      {p : Ω₁ × Ω₂ | n ≤ N (G (T n p.1) p.2) p.1} =
        {p : Ω₁ × Ω₂ | T n p.1 ≤ G (T n p.1) p.2} := by
    ext p
    exact (hN n (G (T n p.1) p.2) (hG_nonneg _ _) p.1).symm
  rw [hset_eq]
  have hTn_law : HasLaw (T n) (gammaMeasure (n : ℝ) lam) P₁ :=
    hasLaw_T hlam hW_indep hW_law hT hn
  let Tn' : Ω₁ → ℝ := hTn_law.aemeasurable.mk (T n)
  have hTn'_meas : Measurable Tn' := hTn_law.aemeasurable.measurable_mk
  have hTn'_ae : T n =ᵐ[P₁] Tn' := hTn_law.aemeasurable.ae_eq_mk
  let E : Set (Ω₁ × Ω₂) := {p | T n p.1 ≤ G (T n p.1) p.2}
  let E' : Set (Ω₁ × Ω₂) := {p | Tn' p.1 ≤ G (Tn' p.1) p.2}
  have hE'_meas : MeasurableSet E' :=
    measurableSet_le (hTn'_meas.comp measurable_fst)
      (hG_meas.comp ((hTn'_meas.comp measurable_fst).prodMk measurable_snd))
  have hEE'_ae : E =ᵐ[P₁.prod P₂] E' := by
    have hfst : ∀ᵐ p ∂(P₁.prod P₂), T n p.1 = Tn' p.1 :=
      Measure.quasiMeasurePreserving_fst.ae hTn'_ae
    filter_upwards [hfst] with p hp
    simp only [eq_iff_iff]
    change T n p.1 ≤ G (T n p.1) p.2 ↔ Tn' p.1 ≤ G (Tn' p.1) p.2
    rw [hp]
  rw [measure_congr hEE'_ae, Measure.prod_apply hE'_meas]
  let g : ℝ → ENNReal := fun t =>
    ∫⁻ s, Set.indicator {q : ℝ × ℝ | q.1 < q.2}
      (fun q => gammaPDFPos α β (q.1, q.2)) (t, s)
  have hg_meas : Measurable g := by
    have hset : MeasurableSet {q : ℝ × ℝ | q.1 < q.2} :=
      measurableSet_lt measurable_fst measurable_snd
    exact ((measurable_gammaPDFPos α β).indicator hset).lintegral_prod_right'
  have hsec : ∀ᵐ ω₁ ∂P₁, P₂ (Prod.mk ω₁ ⁻¹' E') = g (T n ω₁) := by
    filter_upwards [hTn'_ae] with ω₁ hω
    have hpos : 0 < T n ω₁ := T_pos hW_pos hT hn ω₁
    have hpre : Prod.mk ω₁ ⁻¹' E' = {ω₂ | G (T n ω₁) ω₂ ∈ Ici (T n ω₁)} := by
      ext ω₂
      change Tn' ω₁ ≤ G (Tn' ω₁) ω₂ ↔ T n ω₁ ≤ G (T n ω₁) ω₂
      rw [hω]
    rw [hpre, hasLaw_measure_preimage (hG_law (T n ω₁) hpos) measurableSet_Ici,
      gammaMeasure, withDensity_apply _ measurableSet_Ici,
      Measure.restrict_congr_set Ioi_ae_eq_Ici.symm, ← lintegral_indicator measurableSet_Ioi]
    congr 1; ext s
    by_cases hs : T n ω₁ < s
    · have hs1 : s ∈ Ioi (T n ω₁) := hs
      have hs2 : (T n ω₁, s) ∈ {q : ℝ × ℝ | q.1 < q.2} := hs
      simp only [Set.indicator_of_mem hs1, Set.indicator_of_mem hs2, gammaPDFPos_eq hα hpos]
    · have hs1 : s ∉ Ioi (T n ω₁) := hs
      have hs2 : (T n ω₁, s) ∉ {q : ℝ × ℝ | q.1 < q.2} := hs
      simp [Set.indicator_of_notMem hs1, Set.indicator_of_notMem hs2]
  rw [lintegral_congr_ae hsec, hTn_law.lintegral_comp hg_meas.aemeasurable,
    gammaMeasure, lintegral_withDensity_eq_lintegral_mul volume (measurable_gammaPDF _ _) hg_meas]
  simp_rw [Pi.mul_apply]
  rw [← lintegral_add_compl _ (measurableSet_Ioi (a := (0 : ℝ)))]
  have hcompl : ∫⁻ t in (Ioi (0 : ℝ))ᶜ, gammaPDF (n : ℝ) lam t * g t = 0 := by
    rw [compl_Ioi, Measure.restrict_congr_set Iio_ae_eq_Iic.symm]
    rw [setLIntegral_congr_fun measurableSet_Iio (g := fun _ => 0)]
    · exact lintegral_zero
    · intro t (ht : t < 0); dsimp only; rw [gammaPDF_of_neg ht, zero_mul]
  rw [hcompl, add_zero]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  dsimp only [g]
  congr 1
  rw [← lintegral_indicator measurableSet_Ioi]
  congr 1; ext s
  by_cases hs : t < s
  · have hs1 : s ∈ Ioi t := hs
    have hs2 : (t, s) ∈ {q : ℝ × ℝ | q.1 < q.2} := hs
    simp only [Set.indicator_of_mem hs1, Set.indicator_of_mem hs2, gammaPDFPos_eq hα ht]
  · have hs1 : s ∉ Ioi t := hs
    have hs2 : (t, s) ∉ {q : ℝ × ℝ | q.1 < q.2} := hs
    simp [Set.indicator_of_notMem hs1, Set.indicator_of_notMem hs2]

/-! ### Section 6: Independent-copy Laplace closed form and strict separation -/

lemma lintegral_exp_mul_gammaPDF {a r c : ℝ} (ha : 0 < a) (hr : 0 < r) (hc : 0 < c) :
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(c * x))) * gammaPDF a r x =
      ENNReal.ofReal ((r / (r + c)) ^ a) := by
  have hrc : 0 < r + c := by linarith
  have hcongr :
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(c * x))) * gammaPDF a r x =
        ∫⁻ x in Ioi (0 : ℝ),
          ENNReal.ofReal ((r / (r + c)) ^ a) * gammaPDF a (r + c) x := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
    rw [gammaPDF_of_nonneg hx.le, gammaPDF_of_nonneg hx.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hpow : (r / (r + c)) ^ a * (r + c) ^ a = r ^ a := by
      rw [Real.div_rpow hr.le hrc.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hrc a).ne']
    have hexp : Real.exp (-(c * x)) * Real.exp (-(r * x)) = Real.exp (-((r + c) * x)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      Real.exp (-(c * x)) * (r ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(r * x)))
        = r ^ a / Real.Gamma a * x ^ (a - 1) * (Real.exp (-(c * x)) * Real.exp (-(r * x))) := by ring
      _ = ((r / (r + c)) ^ a * (r + c) ^ a) / Real.Gamma a * x ^ (a - 1) *
            Real.exp (-((r + c) * x)) := by rw [hpow, hexp]
      _ = (r / (r + c)) ^ a * ((r + c) ^ a / Real.Gamma a * x ^ (a - 1) *
            Real.exp (-((r + c) * x))) := by ring
  rw [hcongr, lintegral_const_mul _ (measurable_gammaPDF a (r + c)),
    lintegral_Ioi_gammaPDF_eq_one ha hrc, mul_one]

lemma indep_copy_laplace
    (lam α β : ℝ) (hlam : 0 < lam) (hα : 0 < α) (hβ : 0 < β) (n : ℕ) (hn : 0 < n) :
    ∫⁻ t in Ioi (0 : ℝ),
      gammaPDF (n : ℝ) lam t *
        ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(lam * s))) * gammaPDF (α * t) β s =
      ENNReal.ofReal ((lam / (lam + α * Real.log (1 + lam / β))) ^ n) := by
  have hlog_pos : 0 < Real.log (1 + lam / β) :=
    Real.log_pos (by linarith [div_pos hlam hβ])
  have hc_pos : 0 < α * Real.log (1 + lam / β) := mul_pos hα hlog_pos
  have hcongr :
      ∫⁻ t in Ioi (0 : ℝ),
        gammaPDF (n : ℝ) lam t *
          ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(lam * s))) * gammaPDF (α * t) β s =
      ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-(α * Real.log (1 + lam / β) * t))) *
          gammaPDF (n : ℝ) lam t := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    rw [lintegral_exp_mul_gammaPDF (mul_pos hα ht) hβ hlam, mul_comm]
    congr 2
    have hfrac : β / (β + lam) = (1 + lam / β)⁻¹ := by
      have hβne : β ≠ 0 := hβ.ne'
      have hbl : β + lam ≠ 0 := by linarith
      field_simp
    have hpos_frac : 0 < β / (β + lam) := div_pos hβ (by linarith)
    rw [Real.rpow_def_of_pos hpos_frac, hfrac, Real.log_inv]
    congr 1
    ring
  rw [hcongr, lintegral_exp_mul_gammaPDF (Nat.cast_pos.mpr hn) hlam hc_pos, Real.rpow_natCast]

lemma strict_separation :
    OMA.S_mo_474968_c2.subordinatedPMF 1 10 1 1 0 <
      ENNReal.ofReal (1 / (1 + 10 * Real.log (1 + 1 / 1))) := by
  have hexp_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hlog3_gt1 : (1 : ℝ) < Real.log 3 := by
    have := Real.log_lt_log (Real.exp_pos 1) hexp_lt3
    rwa [Real.log_exp] at this
  have hc0 : (0 : ℝ) < 10 * Real.log 3 - 2 := by linarith
  have hsub_le :
      OMA.S_mo_474968_c2.subordinatedPMF 1 10 1 1 0 ≤
        ENNReal.ofReal (1 / (10 * Real.log 3 - 1)) := by
    unfold OMA.S_mo_474968_c2.subordinatedPMF
    rw [if_pos (by decide : 0 < 1)]
    calc
      ∫⁻ t in Ioi (0 : ℝ),
        gammaPDF ((1 : ℕ) : ℝ) 1 t *
          ∫⁻ s in Ioo (0 : ℝ) t,
            ENNReal.ofReal
              (((1 - 1).choose 0 : ℝ) * (s / t) ^ 0 * (1 - s / t) ^ (1 - 1 - 0)) *
            gammaPDF (10 * t) 1 s
        = ∫⁻ t in Ioi (0 : ℝ),
            gammaPDF (1 : ℝ) 1 t * ∫⁻ s in Ioo (0 : ℝ) t, gammaPDF (10 * t) 1 s := by
            simp
      _ ≤ ∫⁻ t in Ioi (0 : ℝ),
            ENNReal.ofReal (Real.exp (-((10 * Real.log 3 - 2) * t))) * gammaPDF (1 : ℝ) 1 t := by
            refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun t (ht : 0 < t) => ?_)
            rw [mul_comm (ENNReal.ofReal _)]
            gcongr
            have hstep1 :
                ∫⁻ s in Ioo (0 : ℝ) t, gammaPDF (10 * t) 1 s ≤
                  ∫⁻ s in Ioo (0 : ℝ) t,
                    ENNReal.ofReal (Real.exp (2 * t)) *
                      (ENNReal.ofReal (Real.exp (-(2 * s))) * gammaPDF (10 * t) 1 s) := by
              refine setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun s hs => ?_)
              have hone : (1 : ENNReal) ≤
                  ENNReal.ofReal (Real.exp (2 * t)) * ENNReal.ofReal (Real.exp (-(2 * s))) := by
                rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one]
                exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by linarith [hs.2]))
              calc
                gammaPDF (10 * t) 1 s = 1 * gammaPDF (10 * t) 1 s := (one_mul _).symm
                _ ≤ (ENNReal.ofReal (Real.exp (2 * t)) * ENNReal.ofReal (Real.exp (-(2 * s)))) *
                      gammaPDF (10 * t) 1 s := by gcongr
                _ = ENNReal.ofReal (Real.exp (2 * t)) *
                      (ENNReal.ofReal (Real.exp (-(2 * s))) * gammaPDF (10 * t) 1 s) := by
                      rw [mul_assoc]
            have hstep2 :
                ∫⁻ s in Ioo (0 : ℝ) t,
                  ENNReal.ofReal (Real.exp (2 * t)) *
                    (ENNReal.ofReal (Real.exp (-(2 * s))) * gammaPDF (10 * t) 1 s) ≤
                ENNReal.ofReal (Real.exp (2 * t)) *
                  ∫⁻ s in Ioi (0 : ℝ),
                    ENNReal.ofReal (Real.exp (-(2 * s))) * gammaPDF (10 * t) 1 s := by
              have hmeas_s : Measurable (fun s : ℝ =>
                  ENNReal.ofReal (Real.exp (-(2 * s))) * gammaPDF (10 * t) 1 s) :=
                (ENNReal.measurable_ofReal.comp
                  ((measurable_const.mul measurable_id).neg.exp)).mul
                  (measurable_gammaPDF _ _)
              rw [lintegral_const_mul _ hmeas_s]
              gcongr
              exact fun s hs => hs.1
            refine le_trans (le_trans hstep1 hstep2) ?_
            rw [lintegral_exp_mul_gammaPDF (by positivity) (by norm_num) (by norm_num)]
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
            apply le_of_eq
            congr 1
            have h3 : (1 : ℝ) / (1 + 2) = (3 : ℝ)⁻¹ := by norm_num
            rw [h3, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < (3 : ℝ)⁻¹),
              Real.log_inv, ← Real.exp_add]
            congr 1
            ring
      _ = ENNReal.ofReal ((1 / (1 + (10 * Real.log 3 - 2))) ^ (1 : ℝ)) :=
            lintegral_exp_mul_gammaPDF (by norm_num) (by norm_num) hc0
      _ = ENNReal.ofReal (1 / (10 * Real.log 3 - 1)) := by
            rw [Real.rpow_one]
            congr 2
            ring
  refine lt_of_le_of_lt hsub_le ?_
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden2 : 0 < 1 + 10 * Real.log (1 + 1 / 1) := by
    norm_num
    linarith
  rw [ENNReal.ofReal_lt_ofReal_iff (div_pos one_pos hden2)]
  have hlt : 1 + 10 * Real.log (1 + 1 / 1) < 10 * Real.log 3 - 1 := by
    have hpow : Real.exp 1 < (3 / 2 : ℝ) ^ (5 : ℕ) := by
      have : (3 : ℝ) < (3 / 2 : ℝ) ^ (5 : ℕ) := by norm_num
      linarith
    have hlog := Real.log_lt_log (Real.exp_pos 1) hpow
    rw [Real.log_exp, Real.log_pow, Real.log_div (by norm_num) (by norm_num)] at hlog
    norm_num at hlog ⊢
    linarith
  exact one_div_lt_one_div_of_lt hden2 hlt

end MO474968C2Proof

theorem OMA.solution : type_of% @OMA.S_mo_474968_c2.main := by
  refine ⟨?_, ?_, MO474968C2Proof.strict_separation⟩
  · intro Ω₁ Ω₂ _ _ P₁ _ P₂ _ lam α β hlam hα hβ W T N G
      hW_indep hW_law hW_pos hT hN hG_meas hG_nonneg hG_law n hn
    have h_pmf_all : ∀ k : ℕ,
        MeasureTheory.NullMeasurableSet
          {p : Ω₁ × Ω₂ | N (G (T n p.1) p.2) p.1 = k} (P₁.prod P₂) ∧
        (P₁.prod P₂) {p : Ω₁ × Ω₂ | N (G (T n p.1) p.2) p.1 = k} =
          OMA.S_mo_474968_c2.subordinatedPMF lam α β n k := by
      intro k
      have ⟨hnm, hdbl⟩ := MO474968C2Proof.prod_event_nullMeasurable_and_double
        hα hW_law hW_pos hT hN hG_meas hG_nonneg hG_law hn k
      refine ⟨hnm, hdbl.trans ?_⟩
      by_cases hkn : k < n
      · exact MO474968C2Proof.subordinated_lt hlam hα hW_indep hW_law hW_pos hT hn hkn
      · exact MO474968C2Proof.subordinated_ge hlam hα hW_indep hW_law hW_pos hT hn (not_lt.mp hkn)
    have h_pos_all : ∀ k : ℕ,
        0 < (P₁.prod P₂) {p : Ω₁ × Ω₂ | N (G (T n p.1) p.2) p.1 = k} := fun k => by
      rw [(h_pmf_all k).2]
      exact MO474968C2Proof.subordinatedPMF_pos hlam hα hβ hn k
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro s hs k
      exact MO474968C2Proof.poisson_marginal hlam hW_indep hW_law hT hN hs k
    · exact MO474968C2Proof.hasLaw_T hlam hW_indep hW_law hT hn
    · intro ω₁
      exact MO474968C2Proof.N_T_eq hW_pos hT hN n ω₁
    · intro k
      exact (h_pmf_all k).2
    · exact h_pos_all
    · refine lt_of_lt_of_le (h_pos_all (n + 1)) (MeasureTheory.measure_mono ?_)
      intro p hp
      change N (G (T n p.1) p.2) p.1 ≠ n
      change N (G (T n p.1) p.2) p.1 = n + 1 at hp
      omega
    · have htsum :
          ∑' k : ℕ, OMA.S_mo_474968_c2.subordinatedPMF lam α β n k =
            ∑' k : ℕ, (P₁.prod P₂) {p : Ω₁ × Ω₂ | N (G (T n p.1) p.2) p.1 = k} :=
        tsum_congr fun k => (h_pmf_all k).2.symm
      rw [htsum]
      have hdisj : Pairwise (Function.onFun Disjoint fun k : ℕ =>
          {p : Ω₁ × Ω₂ | N (G (T n p.1) p.2) p.1 = k}) := by
        intro i j hij
        change Disjoint _ _
        rw [Set.disjoint_left]
        intro p hpi hpj
        exact hij (hpi.symm.trans hpj)
      have hunion : (⋃ k : ℕ, {p : Ω₁ × Ω₂ | N (G (T n p.1) p.2) p.1 = k}) = Set.univ := by
        ext p
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        exact ⟨N (G (T n p.1) p.2) p.1, rfl⟩
      rw [← MeasureTheory.measure_iUnion₀
          (hdisj.mono fun _ _ h => h.aedisjoint)
          (fun k => (h_pmf_all k).1),
        hunion, MeasureTheory.measure_univ]
    · congr 1
      ext p
      change N (G (T n p.1) p.2) p.1 < n ↔ G (T n p.1) p.2 < T n p.1
      have hiff := hN n (G (T n p.1) p.2) (hG_nonneg _ _) p.1
      constructor <;> intro h
      · exact not_le.mp fun hle => not_le.mpr h (hiff.mp hle)
      · exact not_le.mp fun hle => not_le.mpr h (hiff.mpr hle)
    · exact MO474968C2Proof.regime_lt_int hlam hα hW_indep hW_law hW_pos hT hG_meas hG_law hn
    · exact MO474968C2Proof.regime_ge_int hlam hα hW_indep hW_law hW_pos hT hN hG_meas hG_nonneg
        hG_law hn
  · exact MO474968C2Proof.indep_copy_laplace
