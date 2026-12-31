import OMAStatements.S_finance_calibrated_lsv_wellposed

-- Reduction finance-calibrated-lsv-wellposed.R1 of Uniqueness in law for the calibrated Heston-type local stochastic volatility model
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_finance_calibrated_lsv_wellposed_R1

open OMA.S_finance_calibrated_lsv_wellposed MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

-- Expectation identity for a single price process. The normalized flux
-- hypothesis below is proved from calibration in the argument.
def H1 : Prop :=
  ∀ (T a b : ℝ), 0 < T → 0 < a → a < b →
    ∀ (σ : ℝ × ℝ → ℝ), IsLocalVol T a b σ →
    ∀ {Ω : Type} {M : MeasurableSpace Ω} (P : Measure Ω) (F : Filtration ℝ≥0 M)
      (B X V : ℝ≥0 → Ω → ℝ), IsBrownianSetup P F B →
    (∀ s, Measurable[F s] (X s)) → (∀ s, Measurable[F s] (V s)) →
    (∀ w, Continuous fun s => X s w) → (∀ w, Continuous fun s => V s w) →
    (∀ s w, 0 ≤ V s w) → ∀ m : ℝ × ℝ → ℝ, Measurable m → (∀ z, 0 < m z) →
    (∀ᵐ r ∂volume.restrict (Set.Icc 0 T), ∀ f : ℝ → ℝ≥0∞, Measurable f →
      (∫⁻ w, ENNReal.ofReal (V r.toNNReal w / m (r, X r.toNNReal w)) *
        f (X r.toNNReal w) ∂P) = ∫⁻ w, f (X r.toNNReal w) ∂P) →
    let d := fun (r x v : ℝ) => σ (r,x) * √(v / m (r,x))
    (∀ t : ℝ≥0, (t : ℝ) ≤ T → ∃ I, IsItoIntegral P F B
      (fun s w => (Set.Ioo (0 : ℝ) t).indicator
        (fun r => d r (X r.toNNReal w) (V r.toNNReal w)) s) I ∧
      ∀ᵐ w ∂P, X t w = X 0 w + (∫ r in (0 : ℝ)..t,
        -(1/2) * d r (X r.toNNReal w) (V r.toNNReal w) ^ 2) + I w) →
    ∀ t ∈ Set.Ioc 0 T, ∀ u : ℝ × ℝ → ℂ,
    (ContDiffOn ℝ 2 u (Set.Icc 0 t ×ˢ Set.univ) ∧
      (∃ L : ℝ, ∀ r ∈ Set.Icc 0 t, ∀ x, ‖u (r,x)‖ ≤ L ∧
        ‖deriv (fun y => u (r,y)) x‖ ≤ L ∧ ‖deriv (deriv (fun y => u (r,y))) x‖ ≤ L) ∧
      ∀ r ∈ Set.Ioo 0 t, ∀ x, deriv (fun s => u (s,x)) r + (σ (r,x)^2 / 2) •
        (deriv (deriv (fun y => u (r,y))) x - deriv (fun y => u (r,y)) x) = 0) →
      (∫ w, u (t, X t.toNNReal w) ∂P) = ∫ w, u (0, X 0 w) ∂P

-- Deterministic backward equation with a single terminal Fourier mode.
def H2 : Prop :=
  ∀ (T a b : ℝ), 0 < T → 0 < a → a < b →
    ∀ (σ : ℝ × ℝ → ℝ), IsLocalVol T a b σ →
    ∀ t ∈ Set.Ioc 0 T, ∀ q : ℚ, ∃ u : ℝ × ℝ → ℂ,
    (∀ x : ℝ, u (t,x) = Complex.exp ((q : ℝ) * (x : ℂ) * Complex.I)) ∧
    ContDiffOn ℝ 2 u (Set.Icc 0 t ×ˢ Set.univ) ∧
      (∃ L : ℝ, ∀ r ∈ Set.Icc 0 t, ∀ x, ‖u (r,x)‖ ≤ L ∧
        ‖deriv (fun y => u (r,y)) x‖ ≤ L ∧ ‖deriv (deriv (fun y => u (r,y))) x‖ ≤ L) ∧
      ∀ r ∈ Set.Ioo 0 t, ∀ x, deriv (fun s => u (s,x)) r + (σ (r,x)^2 / 2) •
        (deriv (deriv (fun y => u (r,y))) x - deriv (fun y => u (r,y)) x) = 0

-- One variance-weighted mode at a time, assuming equal price marginals.
-- Its exceptional set of times may depend on the frequency.
def H3 : Prop :=
  ∀ (T a b k θ ξ ρ : ℝ), 0 < T → 0 < a → a < b → 0 < k → 0 < θ → 0 < ξ →
    -1 < ρ → ρ < 1 → ∀ (σ : ℝ × ℝ → ℝ), IsLocalVol T a b σ →
    ∀ μ, IsInitialLaw μ →
    ∀ {Ω : Type} {M : MeasurableSpace Ω} (P : Measure Ω) (F : Filtration ℝ≥0 M)
      (B W X V : ℝ≥0 → Ω → ℝ), IsWeakSolution T σ k θ ξ ρ μ P F B W X V →
    ∀ {Ω' : Type} {M' : MeasurableSpace Ω'} (Q : Measure Ω') (G : Filtration ℝ≥0 M')
      (C U Y Z : ℝ≥0 → Ω' → ℝ), IsWeakSolution T σ k θ ξ ρ μ Q G C U Y Z →
    (∀ r ∈ Set.Icc 0 T, P.map (X r.toNNReal) = Q.map (Y r.toNNReal)) →
    ∀ q : ℚ, ∀ᵐ r ∂volume.restrict (Set.Icc 0 T),
      (∫ w, V r.toNNReal w • Complex.exp ((q : ℝ) * (X r.toNNReal w : ℂ) * Complex.I) ∂P) =
      ∫ w, Z r.toNNReal w • Complex.exp ((q : ℝ) * (Y r.toNNReal w : ℂ) * Complex.I) ∂Q

-- Propagate equal subprobability laws with a common deterministic coefficient.
-- Only the original processes are calibrated. The past events select mass
-- without changing the coefficient in the equation.
def H4 : Prop :=
  ∀ (T a b k θ ξ ρ : ℝ), 0 < T → 0 < a → a < b → 0 < k → 0 < θ → 0 < ξ →
    -1 < ρ → ρ < 1 → ∀ (σ : ℝ × ℝ → ℝ), IsLocalVol T a b σ →
    ∀ μ, IsInitialLaw μ →
    ∀ {Ω : Type} {M : MeasurableSpace Ω} (P : Measure Ω) (F : Filtration ℝ≥0 M)
      (B W X V), IsWeakSolution T σ k θ ξ ρ μ P F B W X V →
    ∀ {Ω' : Type} {M' : MeasurableSpace Ω'} (Q : Measure Ω') (G : Filtration ℝ≥0 M')
      (C U Y Z), IsWeakSolution T σ k θ ξ ρ μ Q G C U Y Z →
    ∀ m : ℝ × ℝ → ℝ, Measurable m → (∀ z, 0 < m z) →
    (∀ᵐ r ∂volume.restrict (Set.Icc 0 T),
      (fun w => m (r, X r.toNNReal w)) =ᵐ[P] P[V r.toNNReal | MeasurableSpace.comap (X r.toNNReal) inferInstance] ∧
      (fun w => m (r, Y r.toNNReal w)) =ᵐ[Q] Q[Z r.toNNReal | MeasurableSpace.comap (Y r.toNNReal) inferInstance]) →
    let d := fun (r x v : ℝ) => σ (r,x) * √(v / m (r,x))
    (∀ t : ℝ≥0, (t : ℝ) ≤ T → ∃ I, IsItoIntegral P F B
      (fun s w => (Set.Ioo (0 : ℝ) t).indicator
        (fun r => d r (X r.toNNReal w) (V r.toNNReal w)) s) I ∧
      ∀ᵐ w ∂P, X t w = X 0 w + (∫ r in (0 : ℝ)..t,
        -(1/2) * d r (X r.toNNReal w) (V r.toNNReal w) ^ 2) + I w) →
    (∀ t : ℝ≥0, (t : ℝ) ≤ T → ∃ I, IsItoIntegral Q G C
      (fun s w => (Set.Ioo (0 : ℝ) t).indicator
        (fun r => d r (Y r.toNNReal w) (Z r.toNNReal w)) s) I ∧
      ∀ᵐ w ∂Q, Y t w = Y 0 w + (∫ r in (0 : ℝ)..t,
        -(1/2) * d r (Y r.toNNReal w) (Z r.toNNReal w) ^ 2) + I w) →
    ∀ (s t : ℝ≥0), s ≤ t → (t : ℝ) ≤ T →
    ∀ (A : Set Ω) (D : Set Ω'), MeasurableSet[F s] A → MeasurableSet[G s] D →
      (P.restrict A).map (fun w => (X s w, V s w)) =
      (Q.restrict D).map (fun w => (Y s w, Z s w)) →
      (P.restrict A).map (fun w => (X t w, V t w)) =
      (Q.restrict D).map (fun w => (Y t w, Z t w))

section

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {P' : Measure Ω'}
  {X V : Ω → ℝ} {X' V' : Ω' → ℝ} {m n : ℝ → ℝ}

-- Countably many modes suffice, so their null sets can be combined.
lemma by_modes {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ q : ℚ, charFun μ (q : ℝ) = charFun ν (q : ℝ)) : μ = ν :=
  Measure.ext_of_charFun (Rat.denseRange_cast.equalizer continuous_charFun continuous_charFun
    (funext h))

lemma price_mode (hX : Measurable X) (P : Measure Ω) (q : ℚ) :
    charFun (P.map X) (q : ℝ) =
    ∫ w, Complex.exp ((q : ℝ) * (X w : ℂ) * Complex.I) ∂P := by
  rw [charFun_apply_real, integral_map hX.aemeasurable]
  exact (by fun_prop : Measurable (fun x : ℝ =>
    Complex.exp ((q : ℝ) * (x : ℂ) * Complex.I))).aestronglyMeasurable

lemma weighted_mode (hX : Measurable X) (hV : Measurable V) (hv : ∀ w, 0 ≤ V w)
    (P : Measure Ω) (q : ℚ) :
    charFun ((P.withDensity (fun w => ENNReal.ofReal (V w))).map X) (q : ℝ) =
    ∫ w, V w • Complex.exp ((q : ℝ) * (X w : ℂ) * Complex.I) ∂P := by
  rw [price_mode hX,
    integral_withDensity_eq_integral_toReal_smul hV.ennreal_ofReal
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  exact integral_congr_ae (Filter.Eventually.of_forall fun w => by
    simp only [ENNReal.toReal_ofReal (hv w)])

lemma weighted_set {R : Measure Ω} (hX : Measurable X) (hv : ∀ w, 0 ≤ V w) (hi : Integrable V R)
    (A : Set ℝ) (ha : MeasurableSet A) :
    ∫ w in X ⁻¹' A, V w ∂ R =
    (((R.withDensity (fun w => ENNReal.ofReal (V w))).map X) A).toReal := by
  rw [Measure.map_apply hX ha, withDensity_apply _ (hX ha),
    ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (Filter.Eventually.of_forall hv),
    ENNReal.toReal_ofReal (integral_nonneg hv)]

lemma recover_weighted
    (hX : Measurable X) (hV : Measurable V) (hv : ∀ w, 0 ≤ V w) (hi : Integrable V P)
    (hY : Measurable X') (hZ : Measurable V') (hz : ∀ w, 0 ≤ V' w) (hj : Integrable V' P')
    (h : ∀ q : ℚ, (∫ w, V w • Complex.exp ((q : ℝ) * (X w : ℂ) * Complex.I) ∂P) =
      ∫ w, V' w • Complex.exp ((q : ℝ) * (X' w : ℂ) * Complex.I) ∂P') :
    ∀ A : Set ℝ, MeasurableSet A →
      ∫ w in X ⁻¹' A, V w ∂P = ∫ w in X' ⁻¹' A, V' w ∂P' := by
  have _finiteP := isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
  have _finiteQ := isFiniteMeasure_withDensity_ofReal hj.hasFiniteIntegral
  have e : (P.withDensity (fun w => ENNReal.ofReal (V w))).map X =
      (P'.withDensity (fun w => ENNReal.ofReal (V' w))).map X' := by
    apply by_modes
    intro q
    rw [weighted_mode hX hV hv, weighted_mode hY hZ hz, h q]
  intro A ha
  rw [weighted_set hX hv hi A ha, weighted_set hY hz hj A ha, e]

variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']

-- A positive conditional mean rules out the nonintegrable default.
lemma finite_moment
    (hm : ∀ x, 0 < m x)
    (hc : (fun w => m (X w)) =ᵐ[P] P[V | MeasurableSpace.comap X inferInstance]) :
    Integrable V P := by
  by_contra h
  rw [condExp_of_not_integrable h] at hc
  obtain ⟨w, hw⟩ := hc.exists
  exact (hm (X w)).ne' hw

lemma projected_moment
    (hX : Measurable X) (hm : Measurable m) (hp : ∀ x, 0 < m x)
    (hc : (fun w => m (X w)) =ᵐ[P] P[V | MeasurableSpace.comap X inferInstance]) :
    Integrable m (P.map X) ∧ ∀ A : Set ℝ, MeasurableSet A →
      ∫ x in A, m x ∂(P.map X) = ∫ w in X ⁻¹' A, V w ∂P := by
  have hi := finite_moment hp hc
  constructor
  · exact (integrable_map_measure hm.aestronglyMeasurable hX.aemeasurable).mpr
      (integrable_condExp.congr hc.symm)
  · intro A hA
    rw [setIntegral_map hA hm.aestronglyMeasurable hX.aemeasurable]
    refine (integral_congr_ae (ae_restrict_of_ae hc)).trans ?_
    exact setIntegral_condExp hX.comap_le hi ⟨A, hA, rfl⟩

lemma identify_mean
    (hX : Measurable X) (hY : Measurable X')
    (hm : Measurable m) (hp : ∀ x, 0 < m x)
    (hn : Measurable n) (hq : ∀ x, 0 < n x)
    (hc : (fun w => m (X w)) =ᵐ[P] P[V | MeasurableSpace.comap X inferInstance])
    (hd : (fun w => n (X' w)) =ᵐ[P'] P'[V' | MeasurableSpace.comap X' inferInstance])
    (hl : P.map X = P'.map X')
    (hw : ∀ A : Set ℝ, MeasurableSet A →
      ∫ w in X ⁻¹' A, V w ∂P = ∫ w in X' ⁻¹' A, V' w ∂P') :
    ∀ᵐ w ∂P', n (X' w) = m (X' w) := by
  have h := projected_moment hX hm hp hc
  rw [hl] at h
  have h' := projected_moment hY hn hq hd
  have he : n =ᵐ[P'.map X'] m := by
    apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ h'.1 h.1
    intro A hA _
    rw [h.2 A hA, h'.2 A hA, hw A hA]
  exact ae_of_ae_map hY.aemeasurable he

lemma time_swap {Y : ℝ≥0 → Ω → ℝ} {f g : ℝ × ℝ → ℝ} {T : ℝ}
    (hY : ∀ t, Measurable (Y t)) (hc : ∀ w, Continuous fun t => Y t w)
    (hf : Measurable f) (hg : Measurable g)
    (he : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), ∀ᵐ w ∂P,
      f (t, Y t.toNNReal w) = g (t, Y t.toNNReal w)) :
    ∀ᵐ w ∂P, ∀ᵐ t ∂volume, t ∈ Set.Icc 0 T →
      f (t, Y t.toNNReal w) = g (t, Y t.toNNReal w) := by
  have hy : Measurable (fun z : ℝ × Ω => (z.1, Y z.1.toNNReal z.2)) :=
    measurable_fst.prodMk ((measurable_uncurry_of_continuous_of_measurable hc hY).comp
      ((measurable_fst.real_toNNReal).prodMk measurable_snd))
  have hp := (Measure.ae_ae_comm (p := fun t w => f (t, Y t.toNNReal w) = g (t, Y t.toNNReal w))
    (measurableSet_eq_fun (hf.comp hy) (hg.comp hy))).mp he
  filter_upwards [hp] with w hw using (ae_restrict_iff' measurableSet_Icc).mp hw

-- Push forward the measure with density V, then test with f / m.
-- This avoids a uniform lower bound on m.
lemma calibration_flux
    (hX : Measurable X) (hV : Measurable V) (hv : ∀ w, 0 ≤ V w)
    (hm : Measurable m) (hp : ∀ x, 0 < m x)
    (hc : (fun w => m (X w)) =ᵐ[P] P[V | MeasurableSpace.comap X inferInstance]) :
    ∀ f : ℝ → ℝ≥0∞, Measurable f →
      (∫⁻ w, ENNReal.ofReal (V w / m (X w)) * f (X w) ∂P) = ∫⁻ w, f (X w) ∂P := by
  have h := projected_moment hX hm hp hc
  have hi := finite_moment hp hc
  have hmap : (P.withDensity (fun w => ENNReal.ofReal (V w))).map X =
      (P.map X).withDensity (fun x => ENNReal.ofReal (m x)) := by
    ext A hA
    rw [Measure.map_apply hX hA, withDensity_apply _ (hX hA), withDensity_apply _ hA,
      ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn
        (Filter.Eventually.of_forall hv),
      ← ofReal_integral_eq_lintegral_ofReal h.1.integrableOn
        (Filter.Eventually.of_forall fun x => (hp x).le), h.2 A hA]
  intro f hf
  let g := fun x => f x / ENNReal.ofReal (m x)
  have hg : Measurable g := hf.div hm.ennreal_ofReal
  have e := congrArg (fun μ : Measure ℝ => ∫⁻ x, g x ∂μ) hmap
  rw [lintegral_map hg hX,
    lintegral_withDensity_eq_lintegral_mul _ hV.ennreal_ofReal (g := fun w => g (X w)) (hg.comp hX),
    lintegral_withDensity_eq_lintegral_mul _ hm.ennreal_ofReal hg] at e
  refine Eq.trans (b := ∫⁻ w, ((fun w => ENNReal.ofReal (V w)) * (g ∘ X)) w ∂P) ?_
    (e.trans ?_)
  · apply lintegral_congr
    intro w
    rw [ENNReal.ofReal_div_of_pos (hp _)]
    simp only [Pi.mul_apply, Function.comp_apply, g, div_eq_mul_inv]
    ac_rfl
  · rw [← lintegral_map hf hX]
    apply lintegral_congr
    intro x
    simp only [Pi.mul_apply, g]
    rw [mul_comm, ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr (hp x)).ne' ENNReal.ofReal_ne_top]

end

-- An exceptional set of paths has zero mass in both probability estimates.
-- Keep the very same simple processes and stochastic integral.
lemma ito_transfer {Ω : Type*} {M : MeasurableSpace Ω} {P : Measure Ω}
    {F : Filtration ℝ≥0 M} {B : ℝ≥0 → Ω → ℝ} {g h : ℝ → Ω → ℝ} {I : Ω → ℝ}
    (hi : IsItoIntegral P F B g I)
    (he : ∀ᵐ w ∂P, ∀ᵐ s ∂volume, g s w = h s w) :
    IsItoIntegral P F B h I := by
  intro ε hε
  obtain ⟨J, hJ, hI⟩ := hi ε hε
  refine ⟨J, ?_, hI⟩
  refine le_trans (le_of_eq (measure_congr ?_)) hJ
  filter_upwards [he] with w hw
  have e : (∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal ((J.val s w - h s w) ^ 2)) =
      ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal ((J.val s w - g s w) ^ 2) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae hw] with s hs
    simp only [hs]
  exact congrArg (ε ≤ ·) e

lemma freeze_equation {Ω : Type*} {M : MeasurableSpace Ω} {P : Measure Ω}
    {F : Filtration ℝ≥0 M} {B X V : ℝ≥0 → Ω → ℝ} {T : ℝ} {σ m n : ℝ × ℝ → ℝ}
    (hV : ∀ t w, 0 ≤ V t w) (hn : ∀ z, 0 < n z)
    (he : ∀ᵐ w ∂P, ∀ᵐ r ∂volume, r ∈ Set.Icc 0 T →
      m (r, X r.toNNReal w) = n (r, X r.toNNReal w))
    (hx : ∀ t : ℝ≥0, (t : ℝ) ≤ T → ∃ I, IsItoIntegral P F B
      (fun s w => (Set.Ioo (0 : ℝ) t).indicator (fun r =>
        σ (r, X r.toNNReal w) * √(V r.toNNReal w / m (r, X r.toNNReal w))) s) I ∧
      ∀ᵐ w ∂P, X t w = X 0 w + (∫ r in (0 : ℝ)..t,
        -(1/2) * σ (r, X r.toNNReal w) ^ 2 * (V r.toNNReal w / m (r, X r.toNNReal w))) + I w) :
    let d := fun (r x v : ℝ) => σ (r,x) * √(v / n (r,x))
    ∀ t : ℝ≥0, (t : ℝ) ≤ T → ∃ I, IsItoIntegral P F B
      (fun s w => (Set.Ioo (0 : ℝ) t).indicator
        (fun r => d r (X r.toNNReal w) (V r.toNNReal w)) s) I ∧
      ∀ᵐ w ∂P, X t w = X 0 w + (∫ r in (0 : ℝ)..t,
        -(1/2) * d r (X r.toNNReal w) (V r.toNNReal w) ^ 2) + I w := by
  intro d t ht
  obtain ⟨I, hi, ho⟩ := hx t ht
  refine ⟨I, ito_transfer hi ?_, ?_⟩
  · filter_upwards [he] with w hw
    filter_upwards [hw] with s hs
    by_cases h : s ∈ Set.Ioo (0 : ℝ) t
    · simp only [Set.indicator_of_mem h, d, hs ⟨h.1.le, h.2.le.trans ht⟩]
    · simp only [Set.indicator_of_notMem h]
  · filter_upwards [ho, he] with w hw hew
    rw [hw]
    congr 2
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hew] with r hr
    rw [Set.uIoc_of_le t.coe_nonneg]
    intro h
    dsimp only [d]
    rw [hr ⟨h.1.le, h.2.trans ht⟩, mul_pow, Real.sq_sqrt (div_nonneg (hV _ _) (hn _).le),
      mul_assoc]

-- Insert observations in time order and keep the law at a later time.
-- Restriction to a cylinder need not give a probability measure.
lemma extend_history
    {Ω E ι : Type*} [DecidableEq ι] [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}
    (Y : Ω → ι → E) (a : ι) (J : Finset ι) (D : ι → Set E)
    (ha : Measurable fun w => Y w a) (hD : MeasurableSet (D a)) :
    P.restrict (Y ⁻¹' (↑(insert a J : Finset ι) : Set ι).pi D) =
      (P.restrict (Y ⁻¹' (J : Set ι).pi D)).restrict ((fun w => Y w a) ⁻¹' D a) := by
  rw [Measure.restrict_restrict (ha hD)]
  congr 1
  ext w
  simp [Set.mem_pi]

lemma propagate_cylinders
    {ι E Ω Ω' : Type*} [LinearOrder ι] [MeasurableSpace E]
    {M : MeasurableSpace Ω} {M' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'}
    {F : ι → MeasurableSpace Ω} {G : ι → MeasurableSpace Ω'}
    (hf : Monotone F) (hg : Monotone G)
    (lf : ∀ i, F i ≤ M) (lg : ∀ i, G i ≤ M')
    (Y : Ω → ι → E) (Z : Ω' → ι → E)
    (hy : ∀ i, Measurable[F i] (fun w => Y w i))
    (hz : ∀ i, Measurable[G i] (fun w => Z w i))
    (b : ι) (hb : ∀ i, b ≤ i)
    (init : P.map (fun w => Y w b) = Q.map (fun w => Z w b))
    (step : ∀ s t, s ≤ t → ∀ (A : Set Ω) (D : Set Ω'),
      MeasurableSet[F s] A → MeasurableSet[G s] D →
      (P.restrict A).map (fun w => Y w s) = (Q.restrict D).map (fun w => Z w s) →
      (P.restrict A).map (fun w => Y w t) = (Q.restrict D).map (fun w => Z w t))
    (D : ι → Set E) (hd : ∀ i, MeasurableSet (D i)) (J : Finset ι) :
    ∀ t, (∀ i ∈ J, i ≤ t) →
      MeasurableSet[F t] (Y ⁻¹' (J : Set ι).pi D) ∧
      MeasurableSet[G t] (Z ⁻¹' (J : Set ι).pi D) ∧
      (P.restrict (Y ⁻¹' (J : Set ι).pi D)).map (fun w => Y w t) =
      (Q.restrict (Z ⁻¹' (J : Set ι).pi D)).map (fun w => Z w t) := by
  induction J using Finset.induction_on_max with
  | empty =>
    intro t _
    have ib := step b t (hb t) Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ
      (by simpa only [Measure.restrict_univ] using init)
    simpa [Set.pi] using And.intro (MeasurableSet.univ (m := F t))
      (And.intro (MeasurableSet.univ (m := G t)) ib)
  | insert a J hlt ih =>
    intro t ht
    have hat : a ≤ t := ht a (Finset.mem_insert_self a J)
    obtain ⟨hA, hB, he⟩ := ih a (fun i hi => (hlt i hi).le)
    have ay : MeasurableSet[F a] (Y ⁻¹' (↑(insert a J : Finset ι) : Set ι).pi D) := by
      convert ((hy a (hd a)).inter hA) using 1
      ext w
      simp [Set.mem_pi]
    have az : MeasurableSet[G a] (Z ⁻¹' (↑(insert a J : Finset ι) : Set ι).pi D) := by
      convert ((hz a (hd a)).inter hB) using 1
      ext w
      simp [Set.mem_pi]
    refine ⟨hf hat _ ay, hg hat _ az, step a t hat _ _ ay az ?_⟩
    have my := (hy a).mono (lf a) le_rfl
    have mz := (hz a).mono (lg a) le_rfl
    rw [extend_history Y a J D my (hd a), extend_history Z a J D mz (hd a),
      ← Measure.restrict_map my (hd a), ← Measure.restrict_map mz (hd a), he]

lemma law_of_propagation
    {ι E Ω Ω' : Type*} [LinearOrder ι] [MeasurableSpace E]
    {M : MeasurableSpace Ω} {M' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : ι → MeasurableSpace Ω} {G : ι → MeasurableSpace Ω'}
    (hf : Monotone F) (hg : Monotone G)
    (lf : ∀ i, F i ≤ M) (lg : ∀ i, G i ≤ M')
    (Y : Ω → ι → E) (Z : Ω' → ι → E)
    (hy : ∀ i, Measurable[F i] (fun w => Y w i))
    (hz : ∀ i, Measurable[G i] (fun w => Z w i))
    (b : ι) (hb : ∀ i, b ≤ i) (u : ι) (hu : ∀ i, i ≤ u)
    (init : P.map (fun w => Y w b) = Q.map (fun w => Z w b))
    (step : ∀ s t, s ≤ t → ∀ (A : Set Ω) (D : Set Ω'),
      MeasurableSet[F s] A → MeasurableSet[G s] D →
      (P.restrict A).map (fun w => Y w s) = (Q.restrict D).map (fun w => Z w s) →
      (P.restrict A).map (fun w => Y w t) = (Q.restrict D).map (fun w => Z w t)) :
    P.map Y = Q.map Z := by
  have my := measurable_pi_lambda Y fun i => (hy i).mono (lf i) le_rfl
  have mz := measurable_pi_lambda Z fun i => (hz i).mono (lg i) le_rfl
  refine Measure.ext_of_generateFrom_of_iUnion
    (squareCylinders fun _ : ι => {s : Set E | MeasurableSet s}) (fun _ => Set.univ)
    generateFrom_squareCylinders.symm ?_
    (Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨0, Set.mem_univ x⟩) ?_ (fun _ => measure_ne_top _ _) ?_
  · apply isPiSystem_squareCylinders _ (fun _ => MeasurableSet.univ)
    exact fun _ A hA B hB _ => MeasurableSet.inter hA hB
  · intro _
    exact ⟨∅, fun _ => Set.univ, fun _ _ => MeasurableSet.univ, by simp [Set.pi]⟩
  · rintro _ ⟨J, D, hD, rfl⟩
    have hd : ∀ i, MeasurableSet (D i) := fun i => hD i (Set.mem_univ i)
    have hset := MeasurableSet.pi J.countable_toSet (fun i _ => hd i)
    rw [Measure.map_apply my hset, Measure.map_apply mz hset]
    have eq := (propagate_cylinders hf hg lf lg Y Z hy hz b hb init step D hd J u
      (fun i _ => hu i)).2.2
    have eq' := congrArg (fun μ : Measure E => μ Set.univ) eq
    simpa only [Measure.map_apply ((hy u).mono (lf u) le_rfl) MeasurableSet.univ,
      Measure.map_apply ((hz u).mono (lg u) le_rfl) MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] using eq'

lemma path_ext {T : ℝ} (hT : 0 < T)
    {Ω Ω' : Type*} {M : MeasurableSpace Ω} {M' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 M} {G : Filtration ℝ≥0 M'}
    {X V : ℝ≥0 → Ω → ℝ} {Y Z : ℝ≥0 → Ω' → ℝ}
    (hx : ∀ s, Measurable[F s] (X s)) (hv : ∀ s, Measurable[F s] (V s))
    (hy : ∀ s, Measurable[G s] (Y s)) (hz : ∀ s, Measurable[G s] (Z s))
    (init : P.map (fun w => (X 0 w, V 0 w)) = Q.map (fun w => (Y 0 w, Z 0 w)))
    (step : ∀ (s t : ℝ≥0), s ≤ t → (t : ℝ) ≤ T →
    ∀ (A : Set Ω) (D : Set Ω'), MeasurableSet[F s] A → MeasurableSet[G s] D →
      (P.restrict A).map (fun w => (X s w, V s w)) =
      (Q.restrict D).map (fun w => (Y s w, Z s w)) →
      (P.restrict A).map (fun w => (X t w, V t w)) =
      (Q.restrict D).map (fun w => (Y t w, Z t w))) :
    pathLaw T P X V = pathLaw T Q Y Z := by
  let i := fun t : Set.Icc (0 : ℝ) T => t.val.toNNReal
  have hi : Monotone i := fun _ _ h => Real.toNNReal_mono h
  refine law_of_propagation (F := fun t => F (i t)) (G := fun t => G (i t))
    (fun _ _ h => F.mono (hi h)) (fun _ _ h => G.mono (hi h))
    (fun t => F.le (i t)) (fun t => G.le (i t))
    (fun w t => (X (i t) w, V (i t) w)) (fun w t => (Y (i t) w, Z (i t) w))
    (fun t => (hx _).prodMk (hv _)) (fun t => (hy _).prodMk (hz _))
    ⟨0, le_rfl, hT.le⟩ (fun t => t.property.1)
    ⟨T, hT.le, le_rfl⟩ (fun t => t.property.2) ?_ ?_
  · simpa [i] using init
  · intro s t h
    apply step (i s) (i t) (hi h)
    exact (Real.coe_toNNReal _ t.property.1).le.trans t.property.2

-- Recover all price marginals by testing both processes against the
-- same backward solution and using their common initial distribution.
lemma dual_price (dynkin : H1)
    {T a b k θ ξ ρ : ℝ} {σ : ℝ × ℝ → ℝ} {μ : Measure (ℝ × ℝ)}
    (hT : 0 < T) (ha : 0 < a) (hb : a < b) (hσ : IsLocalVol T a b σ)
    {Ω : Type} {M : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 M}
    {B W X V : ℝ≥0 → Ω → ℝ} (sol : IsWeakSolution T σ k θ ξ ρ μ P F B W X V)
    {t : ℝ} (ht : t ∈ Set.Ioc 0 T) (q : ℚ) (u : ℝ × ℝ → ℂ)
    (hu : ∀ x : ℝ, u (t,x) = Complex.exp ((q : ℝ) * (x : ℂ) * Complex.I))
    (hpde : ContDiffOn ℝ 2 u (Set.Icc 0 t ×ˢ Set.univ) ∧
      (∃ L : ℝ, ∀ r ∈ Set.Icc 0 t, ∀ x, ‖u (r,x)‖ ≤ L ∧
        ‖deriv (fun y => u (r,y)) x‖ ≤ L ∧ ‖deriv (deriv (fun y => u (r,y))) x‖ ≤ L) ∧
      ∀ r ∈ Set.Ioo 0 t, ∀ x, deriv (fun s => u (s,x)) r + (σ (r,x)^2 / 2) •
        (deriv (deriv (fun y => u (r,y))) x - deriv (fun y => u (r,y)) x) = 0) :
    charFun (P.map (X t.toNNReal)) (q : ℝ) = ∫ z, u (0,z.1) ∂μ := by
  have inst := sol.brownian_x.prob
  have hX := fun r => (sol.adapted_X r).mono (F.le r) le_rfl
  have hV := fun r => (sol.adapted_V r).mono (F.le r) le_rfl
  obtain ⟨m, hm, hpos, hc, hx⟩ := sol.equation_X
  have hflux : ∀ᵐ r ∂volume.restrict (Set.Icc 0 T), ∀ f : ℝ → ℝ≥0∞, Measurable f →
      (∫⁻ w, ENNReal.ofReal (V r.toNNReal w / m (r, X r.toNNReal w)) *
        f (X r.toNNReal w) ∂P) = ∫⁻ w, f (X r.toNNReal w) ∂P := by
    filter_upwards [hc] with r hr
    exact calibration_flux (hX _) (hV _) (sol.nonneg_V _)
      (hm.comp (measurable_const.prodMk measurable_id)) (fun x => hpos (r,x)) hr
  have fx := freeze_equation sol.nonneg_V hpos (m := m)
    (Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall fun _ _ => rfl) hx
  have hd := dynkin T a b hT ha hb σ hσ P F B X V sol.brownian_x sol.adapted_X
    sol.adapted_V sol.continuous_X sol.continuous_V sol.nonneg_V m hm hpos hflux fx t ht u hpde
  have hu0 : Continuous (fun z : ℝ × ℝ => u (0,z.1)) :=
    hpde.1.continuousOn.comp_continuous (continuous_const.prodMk continuous_fst)
      (fun _ => ⟨⟨le_rfl, ht.1.le⟩, Set.mem_univ _⟩)
  rw [price_mode (hX _), ← sol.initial, integral_map ((hX 0).prodMk (hV 0)).aemeasurable
    hu0.measurable.aestronglyMeasurable]
  simpa only [hu] using hd

lemma price_projection (dynkin : H1) (backward : H2)
    {T a b k θ ξ ρ : ℝ} {σ : ℝ × ℝ → ℝ} {μ : Measure (ℝ × ℝ)}
    (hT : 0 < T) (ha : 0 < a) (hb : a < b) (hσ : IsLocalVol T a b σ)
    {Ω Ω' : Type} {M : MeasurableSpace Ω} {M' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'} {F : Filtration ℝ≥0 M} {G : Filtration ℝ≥0 M'}
    {B W X V : ℝ≥0 → Ω → ℝ} {C U Y Z : ℝ≥0 → Ω' → ℝ}
    (sol : IsWeakSolution T σ k θ ξ ρ μ P F B W X V)
    (sol' : IsWeakSolution T σ k θ ξ ρ μ Q G C U Y Z) :
    ∀ r ∈ Set.Icc 0 T, P.map (X r.toNNReal) = Q.map (Y r.toNNReal) := by
  have ip := sol.brownian_x.prob
  have iq := sol'.brownian_x.prob
  intro t ht
  rcases ht.1.eq_or_lt with h | h
  · subst t
    have hp := (sol.adapted_X 0).prodMk (sol.adapted_V 0)
    have hq := (sol'.adapted_X 0).prodMk (sol'.adapted_V 0)
    have eq := congrArg (fun ν : Measure (ℝ × ℝ) => ν.map Prod.fst)
      (sol.initial.trans sol'.initial.symm)
    rw [Measure.map_map measurable_fst (hp.mono (F.le 0) le_rfl),
      Measure.map_map measurable_fst (hq.mono (G.le 0) le_rfl)] at eq
    rw [Real.toNNReal_zero]
    exact eq
  · have ht' : t ∈ Set.Ioc 0 T := ⟨h, ht.2⟩
    apply by_modes
    intro q
    obtain ⟨u, hu, hpde⟩ := backward T a b hT ha hb σ hσ t ht' q
    exact (dual_price dynkin hT ha hb hσ sol ht' q u hu hpde).trans
      (dual_price dynkin hT ha hb hσ sol' ht' q u hu hpde).symm

-- Realize an arbitrary weak solution on a sample space in Type, retaining
-- every witness required by the stochastic integrals. The measurable sets
-- of the image are exactly those with measurable preimage.
section

variable {Ω : Type*} {M : MeasurableSpace Ω} {A : Type} {F : Filtration ℝ≥0 M}
  {P : Measure Ω}

lemma project_meas {B : Type*} [MeasurableSpace B] {f : Ω → B} (p : Ω → A) (r : A → Ω)
    (hf : Measurable f) (he : ∀ w, f (r (p w)) = f w) :
    Measurable[M.map p] (fun a => f (r a)) := by
  intro S hS
  change MeasurableSet ((fun w => f (r (p w))) ⁻¹' S)
  rw [show (fun w => f (r (p w))) = f from funext he]
  exact hf hS

lemma project_ae (p : Ω → A) (r : A → Ω)
    (h : ∀ s : Set Ω, P s = 0 → MeasurableSet s)
    (q : Ω → Prop) (he : ∀ w, q (r (p w)) ↔ q w) (hq : ∀ᵐ w ∂P, q w) :
    letI : MeasurableSpace A := M.map p
    ∀ᵐ a ∂P.map p, q (r a) := by
  let _ : MeasurableSpace A := M.map p
  have hp : Measurable p := fun _ hs => hs
  have h0 : P (p ⁻¹' {a | ¬ q (r a)}) = 0 := by
    apply ae_iff.mp
    simpa only [he] using hq
  exact ae_iff.mpr ((Measure.map_apply hp (show MeasurableSet {a | ¬ q (r a)} from h _ h0)).trans h0)

lemma project_law {B : Type*} [MeasurableSpace B] (p : Ω → A) (r : A → Ω)
    (P : Measure Ω) (f : Ω → B) (hf : Measurable f) (he : ∀ w, f (r (p w)) = f w) :
    letI : MeasurableSpace A := M.map p
    (P.map p).map (fun a => f (r a)) = P.map f := by
  let _ : MeasurableSpace A := M.map p
  have hp : Measurable p := fun _ hs => hs
  rw [Measure.map_map (project_meas p r hf he) hp,
    show (fun a => f (r a)) ∘ p = f from funext he]

lemma project_right (p : Ω → A) (G : Filtration ℝ≥0 (M.map p))
    (hg : ∀ t, G t = (F t).map p) (h : F.IsRightContinuous) :
    G.IsRightContinuous := by
  constructor
  intro t S hs
  rw [hg]
  change MeasurableSet[F t] (p ⁻¹' S)
  apply h.RC t
  rw [F.rightCont_eq, MeasurableSpace.measurableSet_iInf]
  intro u
  rw [MeasurableSpace.measurableSet_iInf]
  intro hu
  rw [G.rightCont_eq, MeasurableSpace.measurableSet_iInf] at hs
  have hh := hs u
  rw [MeasurableSpace.measurableSet_iInf] at hh
  have hh' := hh hu
  rw [hg] at hh'
  exact hh'

lemma project_cond {Ω : Type*} {L M : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (p : Ω → A) (r : A → Ω)
    {f g : Ω → ℝ} (K : MeasurableSpace A)
    (hl : L ≤ M) (hk : K ≤ M.map p) (hkl : ∀ S : Set A, MeasurableSet[K] S →
      MeasurableSet[L] (p ⁻¹' S))
    (hf : Measurable f) (hg : Measurable[K] (fun a => g (r a)))
    (ef : ∀ w, f (r (p w)) = f w) (eg : ∀ w, g (r (p w)) = g w)
    (hi : Integrable f P) (he : g =ᵐ[P] P[f | L]) :
    letI : MeasurableSpace A := M.map p
    (fun a => g (r a)) =ᵐ[P.map p] (P.map p)[(fun a => f (r a)) | K] := by
  let _ : MeasurableSpace A := M.map p
  have hp : Measurable p := fun _ hs => hs
  have inst : IsProbabilityMeasure (P.map p) := ⟨by
    rw [Measure.map_apply hp MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have mf := project_meas p r hf ef
  have mg := hg.mono hk le_rfl
  have if' : Integrable (fun a => f (r a)) (P.map p) := by
    rw [integrable_map_measure mf.aestronglyMeasurable hp.aemeasurable]
    simpa only [Function.comp_def, ef] using hi
  have ig' : Integrable (fun a => g (r a)) (P.map p) := by
    rw [integrable_map_measure mg.aestronglyMeasurable hp.aemeasurable]
    simpa only [Function.comp_def, eg] using (integrable_condExp.congr he.symm)
  apply ae_eq_condExp_of_forall_setIntegral_eq hk if' (fun _ _ _ => ig'.integrableOn) _
    hg.aestronglyMeasurable
  intro S hS _
  rw [setIntegral_map (hk S hS) mg.aestronglyMeasurable hp.aemeasurable,
    setIntegral_map (hk S hS) mf.aestronglyMeasurable hp.aemeasurable]
  simp only [eg, ef]
  exact (integral_congr_ae (ae_restrict_of_ae he)).trans
    (setIntegral_condExp hl hi (hkl S hS))

lemma project_martingale [IsProbabilityMeasure P] (p : Ω → A) (r : A → Ω)
    (G : Filtration ℝ≥0 (M.map p)) (hg : ∀ t, G t = (F t).map p)
    (f : ℝ≥0 → Ω → ℝ) (hf : Martingale f F P)
    (he : ∀ t w, f t (r (p w)) = f t w) :
    letI : MeasurableSpace A := M.map p
    Martingale (fun t a => f t (r a)) G (P.map p) := by
  have hm : ∀ t, Measurable[G t] (fun a => f t (r a)) := by
    intro t
    rw [hg]
    exact project_meas p r (hf.1 t).measurable (he t)
  refine ⟨fun t => (hm t).stronglyMeasurable, ?_⟩
  intro i j hij
  exact (project_cond p r (f := f j) (g := f i) (G i) (F.le i) (G.le i)
    (fun S hs => by rw [hg] at hs; exact hs) ((hf.1 j).measurable.mono (F.le j) le_rfl)
    (hm i) (he j) (he i) (hf.integrable j) (hf.2 i j hij).symm).symm

lemma project_brownian (p : Ω → A) (r : A → Ω)
    (G : Filtration ℝ≥0 (M.map p)) (hg : ∀ t, G t = (F t).map p)
    (B : ℝ≥0 → Ω → ℝ) (hb : IsBrownianSetup P F B)
    (he : ∀ t w, B t (r (p w)) = B t w) :
    letI : MeasurableSpace A := M.map p
    IsBrownianSetup (P.map p) G (fun t a => B t (r a)) := by
  let _ : MeasurableSpace A := M.map p
  have hp : Measurable p := fun _ hs => hs
  have ip := hb.prob
  have hm : ∀ t, Measurable[G t] (fun a => B t (r a)) := by
    intro t
    rw [hg]
    exact project_meas p r (hb.adapted t) (he t)
  have ma := fun t => (hm t).mono (G.le t) le_rfl
  have mb := fun t => (hb.adapted t).mono (F.le t) le_rfl
  refine ⟨⟨by rw [Measure.map_apply hp MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩,
    ?_, project_right p G hg hb.rightCont, ⟨⟨?_⟩, ?_⟩, hm, ?_⟩
  · intro S hs
    rw [hg]
    exact hb.complete (p ⁻¹' S) (le_zero_iff.mp ((Measure.le_map_apply hp.aemeasurable S).trans_eq hs))
  · intro J
    have mf : Measurable (fun w => J.restrict (fun t => B t w)) :=
      J.measurable_restrict.comp (measurable_pi_lambda _ mb)
    refine ⟨(J.measurable_restrict.comp (measurable_pi_lambda _ ma)).aemeasurable, ?_⟩
    exact (project_law p r P _ mf (fun w => by simp only [he])).trans
      (hb.brownian.hasLaw J).map_eq
  · exact project_ae p r (fun S hS => F.le 0 S (hb.complete S hS))
      (fun w => Continuous fun t => B t w) (fun w => by simp only [he]) hb.brownian.cont
  · intro s t hst
    apply (Indep_iff _ _ _).mpr
    rintro _ D ⟨E, hE, rfl⟩ hD
    have mE : MeasurableSet ((fun a => B t (r a) - B s (r a)) ⁻¹' E) :=
      ((ma t).sub (ma s)) hE
    have mD := G.le s D hD
    rw [Measure.map_apply hp (mE.inter mD), Measure.map_apply hp mE, Measure.map_apply hp mD,
      Set.preimage_inter]
    rw [hg] at hD
    apply (Indep_iff _ _ _).mp (hb.indep s t hst) _ _ _ hD
    exact ⟨E, hE, by ext w; simp only [Set.mem_preimage, he]⟩

-- Error events need not be measurable. Include membership in a measurable
-- hull of each error event in the code, so its outer bound descends.
lemma project_bound (p : Ω → A) (r : A → Ω) (P : Measure Ω) (S : Set Ω)
    (he : ∀ w, r (p w) ∈ toMeasurable P S ↔ w ∈ toMeasurable P S) :
    letI : MeasurableSpace A := M.map p
    (P.map p) (r ⁻¹' S) ≤ P S := by
  let _ : MeasurableSpace A := M.map p
  have hp : Measurable p := fun _ hs => hs
  have h : p ⁻¹' (r ⁻¹' toMeasurable P S) = toMeasurable P S := Set.ext he
  have hm : MeasurableSet (r ⁻¹' toMeasurable P S) := by
    change MeasurableSet (p ⁻¹' (r ⁻¹' toMeasurable P S))
    rw [h]
    exact measurableSet_toMeasurable P S
  apply le_trans (measure_mono (Set.preimage_mono (f := r) (subset_toMeasurable P S)))
  rw [Measure.map_apply hp hm, h, measure_toMeasurable]

-- Retain one elementary approximation and two hulls per tolerance.
lemma encode_ito {B : ℝ≥0 → Ω → ℝ} {H : ℝ → Ω → ℝ} {I : Ω → ℝ}
    (hi : IsItoIntegral P F B H I) :
    ∃ code : Ω → (∀ ε : ℝ≥0∞, 0 < ε → (ℕ → ℝ) × Prop × Prop),
    ∀ {A : Type} (p : Ω → A) (r : A → Ω) (G : Filtration ℝ≥0 (M.map p)),
      (∀ t, G t = (F t).map p) → (∀ w, code (r (p w)) = code w) →
      letI : MeasurableSpace A := M.map p
      IsItoIntegral (P.map p) G (fun t a => B t (r a)) (fun t a => H t (r a))
        (fun a => I (r a)) := by
  classical
  unfold IsItoIntegral at hi
  choose J hJ hI using hi
  let S := fun ε h => {w | ε ≤ ∫⁻ s in Set.Ioi (0 : ℝ),
    ENNReal.ofReal (((J ε h).val s w - H s w) ^ 2)}
  let D := fun ε h => {w | ε ≤ ENNReal.ofReal |(J ε h).integ B w - I w|}
  let coeff := fun (ε : ℝ≥0∞) (h : 0 < ε) (w : Ω) (i : ℕ) =>
    if k : i < (J ε h).n then (J ε h).coef ⟨i,k⟩ w else 0
  refine ⟨fun w ε h => (coeff ε h w, w ∈ toMeasurable P (S ε h), w ∈ toMeasurable P (D ε h)), ?_⟩
  intro A p r G hg he
  let _ : MeasurableSpace A := M.map p
  intro ε h
  have ec (w : Ω) := congrFun (congrFun (he w) ε) h
  let K : SimpleProcess G := {
    n := (J ε h).n
    l := (J ε h).l
    r := (J ε h).r
    le := (J ε h).le
    coef := fun i a => (J ε h).coef i (r a)
    meas := by
      intro i
      rw [hg]
      apply project_meas p r ((J ε h).meas i)
      intro w
      have eq := congrFun (congrArg Prod.fst (ec w)) i.val
      simpa only [coeff, dif_pos i.isLt] using eq }
  refine ⟨K, ?_, ?_⟩
  · exact (project_bound p r P (S ε h) (fun w =>
      Iff.of_eq (congrArg (fun z => z.2.1) (ec w)))).trans (hJ ε h)
  · exact (project_bound p r P (D ε h) (fun w =>
      Iff.of_eq (congrArg (fun z => z.2.2) (ec w)))).trans (hI ε h)

-- Include an integral value for each time as well as its approximation data.
lemma encode_equation (hP : ∀ S : Set Ω, P S = 0 → MeasurableSet S)
    {T : ℝ} {B : ℝ≥0 → Ω → ℝ}
    (H : ℝ≥0 → ℝ → Ω → ℝ) (L : ℝ≥0 → Ω → ℝ → Prop)
    (hx : ∀ t : ℝ≥0, (t : ℝ) ≤ T → ∃ I, IsItoIntegral P F B (H t) I ∧
      ∀ᵐ w ∂P, L t w (I w)) :
    ∃ code : Ω → (∀ t : ℝ≥0, (t : ℝ) ≤ T → ℝ ×
        (∀ ε : ℝ≥0∞, 0 < ε → (ℕ → ℝ) × Prop × Prop)),
    ∀ {A : Type} (p : Ω → A) (r : A → Ω) (G : Filtration ℝ≥0 (M.map p)),
      (∀ t, G t = (F t).map p) → (∀ w, code (r (p w)) = code w) →
      (∀ t w z, L t (r (p w)) z ↔ L t w z) →
      letI : MeasurableSpace A := M.map p
      ∀ t : ℝ≥0, (t : ℝ) ≤ T → ∃ I, IsItoIntegral (P.map p) G (fun s a => B s (r a))
        (fun s a => H t s (r a)) I ∧ ∀ᵐ a ∂P.map p, L t (r a) (I a) := by
  choose I hi hl using hx
  choose c hc using fun t ht => encode_ito (hi t ht)
  refine ⟨fun w t h => (I t h w, c t h w), ?_⟩
  intro A p r G hg he heq
  let _ : MeasurableSpace A := M.map p
  intro t ht
  have e (w : Ω) := congrFun (congrFun (he w) t) ht
  refine ⟨fun a => I t ht (r a), hc t ht p r G hg (fun w => congrArg Prod.snd (e w)), ?_⟩
  refine project_ae p r hP (fun w => L t w (I t ht w)) ?_ (hl t ht)
  intro w
  have ee : I t ht (r (p w)) = I t ht w := congrArg Prod.fst (e w)
  rw [ee, heq]

lemma project_calibration [IsProbabilityMeasure P] (p : Ω → A) (r : A → Ω)
    {X V : Ω → ℝ} {m : ℝ → ℝ}
    (hx : Measurable X) (hv : Measurable V) (hm : Measurable m)
    (hpos : ∀ x, 0 < m x) (ex : ∀ w, X (r (p w)) = X w)
    (ev : ∀ w, V (r (p w)) = V w)
    (hc : (fun w => m (X w)) =ᵐ[P] P[V | MeasurableSpace.comap X inferInstance]) :
    letI : MeasurableSpace A := M.map p
    (fun a => m (X (r a))) =ᵐ[P.map p] (P.map p)[(fun a => V (r a)) |
      MeasurableSpace.comap (fun a => X (r a)) inferInstance] := by
  have hi := finite_moment hpos hc
  apply project_cond p r (g := fun w => m (X w)) _ hx.comap_le
    (project_meas p r hx ex).comap_le _ hv _ ev (fun w => congrArg m (ex w)) hi hc
  · rintro _ ⟨S, hs, rfl⟩
    exact ⟨S, hs, by ext w; simp only [Set.mem_preimage, ex]⟩
  · exact hm.comp (show Measurable[MeasurableSpace.comap (fun a => X (r a)) inferInstance]
      (fun a => X (r a)) from fun S hS => ⟨S, hS, rfl⟩)

-- The four processes and both sets of witnesses take values in small types.
-- Evaluate them at a representative of each fiber of their joint map.
set_option maxHeartbeats 1000000 in
lemma small_realization {T k θ ξ ρ : ℝ} {σ : ℝ × ℝ → ℝ} {μ : Measure (ℝ × ℝ)}
    {B W X V : ℝ≥0 → Ω → ℝ} (sol : IsWeakSolution T σ k θ ξ ρ μ P F B W X V) :
    ∃ (A : Type) (N : MeasurableSpace A) (Q : Measure A) (G : Filtration ℝ≥0 N)
      (C U Y Z : ℝ≥0 → A → ℝ), IsWeakSolution T σ k θ ξ ρ μ Q G C U Y Z ∧
      pathLaw T P X V = pathLaw T Q Y Z := by
  classical
  have ip := sol.brownian_x.prob
  have hP : ∀ S : Set Ω, P S = 0 → MeasurableSet S :=
    fun S hS => F.le 0 S (sol.brownian_x.complete S hS)
  obtain ⟨m, hm, hp, hc, hx⟩ := sol.equation_X
  obtain ⟨cx, hx'⟩ := encode_equation hP
    (fun t s w => (Set.Ioo (0 : ℝ) t).indicator (fun u =>
        σ (u, X u.toNNReal w) * √(V u.toNNReal w / m (u, X u.toNNReal w))) s)
    (fun t w z => X t w = X 0 w + (∫ u in (0 : ℝ)..t, -(1 / 2) * σ (u, X u.toNNReal w)^2 *
        (V u.toNNReal w / m (u, X u.toNNReal w))) + z) hx
  obtain ⟨cv, hv'⟩ := encode_equation hP
    (fun t s w => (Set.Ioo (0 : ℝ) t).indicator (fun u => √(V u.toNNReal w)) s)
    (fun t w z => V t w = V 0 w +
        (∫ s in (0 : ℝ)..t, k * (θ - V s.toNNReal w)) + ξ * z) sol.equation_V
  let c := fun w => ((fun t => (B t w, W t w, X t w, V t w)), cx w, cv w)
  let A := Set.range c
  let p : Ω → A := fun w => ⟨c w, w, rfl⟩
  let r : A → Ω := fun a => a.property.choose
  have ec (w : Ω) : c (r (p w)) = c w := (p w).property.choose_spec
  have e (t : ℝ≥0) (w : Ω) := congrFun (congrArg Prod.fst (ec w)) t
  have eb (t : ℝ≥0) (w : Ω) : B t (r (p w)) = B t w := congrArg Prod.fst (e t w)
  have ew (t : ℝ≥0) (w : Ω) : W t (r (p w)) = W t w := congrArg (fun z => z.2.1) (e t w)
  have ex (t : ℝ≥0) (w : Ω) : X t (r (p w)) = X t w := congrArg (fun z => z.2.2.1) (e t w)
  have ev (t : ℝ≥0) (w : Ω) : V t (r (p w)) = V t w := congrArg (fun z => z.2.2.2) (e t w)
  let _ : MeasurableSpace A := M.map p
  let G : Filtration ℝ≥0 (M.map p) := {
    seq := fun t => (F t).map p
    mono' := fun _ _ h => MeasurableSpace.map_mono (F.mono h)
    le' := fun t => MeasurableSpace.map_mono (F.le t) }
  have hg : ∀ t, G t = (F t).map p := fun _ => rfl
  have mx := fun t => (sol.adapted_X t).mono (F.le t) le_rfl
  have mv := fun t => (sol.adapted_V t).mono (F.le t) le_rfl
  refine ⟨A, M.map p, P.map p, G, (fun t a => B t (r a)), (fun t a => W t (r a)),
    (fun t a => X t (r a)), (fun t a => V t (r a)), ?_, ?_⟩
  · refine ⟨project_brownian p r G hg B sol.brownian_x eb,
      project_brownian p r G hg W sol.brownian_v ew,
      project_martingale p r G hg _ sol.covariation (fun t w => by simp only [eb, ew]),
      fun t => project_meas p r (sol.adapted_X t) (ex t),
      fun t => project_meas p r (sol.adapted_V t) (ev t),
      fun a => sol.continuous_X (r a), fun a => sol.continuous_V (r a),
      fun t a => sol.nonneg_V t (r a), ?_, ⟨m, hm, hp, ?_, ?_⟩, ?_⟩
    · exact (project_law p r P (fun w => (X 0 w, V 0 w)) ((mx 0).prodMk (mv 0))
        (fun w => by simp only [ex, ev])).trans sol.initial
    · filter_upwards [hc] with t h
      exact project_calibration p r (m := fun x => m (t,x)) (mx _) (mv _)
        (hm.comp (measurable_const.prodMk measurable_id)) (fun x => hp _) (ex _) (ev _) h
    · exact hx' p r G hg (fun w => congrArg (fun z => z.2.1) (ec w))
        (fun t w z => by simp only [ex, ev])
    · exact hv' p r G hg (fun w => congrArg (fun z => z.2.2) (ec w))
        (fun t w z => by simp only [ev])
  · exact (project_law p r P (fun w (t : Set.Icc 0 T) =>
      (X t.val.toNNReal w, V t.val.toNNReal w))
      (measurable_pi_lambda _ (fun _ => (mx _).prodMk (mv _)))
      (fun w => by simp only [ex, ev])).symm

end

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_finance_calibrated_lsv_wellposed.main := by
  intro h1 h2 h3 h4 T a b k θ ξ ρ hT ha hb hk hθ hξ hlo hhi σ hσ μ hμ
    _ _ _ _ _ _ _ _ original _ _ _ _ _ _ _ _ original'
  obtain ⟨Ω, M, P, F, B, W, X, V, sol, hpath⟩ := small_realization original
  obtain ⟨Ω', M', Q, G, C, U, Y, Z, sol', hpath'⟩ := small_realization original'
  rw [hpath, hpath']
  have ip := sol.brownian_x.prob
  have iq := sol'.brownian_x.prob
  have hx := fun s => (sol.adapted_X s).mono (F.le s) le_rfl
  have hv := fun s => (sol.adapted_V s).mono (F.le s) le_rfl
  have hy := fun s => (sol'.adapted_X s).mono (G.le s) le_rfl
  have hz := fun s => (sol'.adapted_V s).mono (G.le s) le_rfl
  have price := price_projection h1 h2 hT ha hb hσ sol sol'
  have modes := ae_all_iff.mpr (h3 T a b k θ ξ ρ hT ha hb hk hθ hξ hlo hhi σ hσ μ hμ
    P F B W X V sol Q G C U Y Z sol' price)
  obtain ⟨m, hm, hp, hc, he⟩ := sol.equation_X
  obtain ⟨n, hn, hq, hd, hf⟩ := sol'.equation_X
  have same : ∀ᵐ r ∂volume.restrict (Set.Icc 0 T), ∀ᵐ w ∂Q,
      n (r, Y r.toNNReal w) = m (r, Y r.toNNReal w) := by
    filter_upwards [hc, hd, modes, ae_restrict_mem measurableSet_Icc] with r hr hs hu ht
    have i := finite_moment (m := fun x => m (r,x)) (fun _ => hp _) hr
    have j := finite_moment (m := fun x => n (r,x)) (fun _ => hq _) hs
    have hw := recover_weighted (hx _) (hv _) (sol.nonneg_V _) i
      (hy _) (hz _) (sol'.nonneg_V _) j hu
    exact identify_mean (m := fun x => m (r,x)) (n := fun x => n (r,x)) (hx _) (hy _)
      (hm.comp (measurable_const.prodMk measurable_id)) (fun _ => hp _)
      (hn.comp (measurable_const.prodMk measurable_id)) (fun _ => hq _) hr hs (price r ht) hw
  have first := freeze_equation sol.nonneg_V hp (m := m)
    (Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall fun _ _ => rfl) he
  have second := freeze_equation sol'.nonneg_V hp (time_swap hy sol'.continuous_X hn hm same) hf
  apply path_ext hT sol.adapted_X sol.adapted_V sol'.adapted_X sol'.adapted_V
    (sol.initial.trans sol'.initial.symm)
  refine h4 T a b k θ ξ ρ hT ha hb hk hθ hξ hlo hhi σ hσ μ hμ P F B W X V sol
    Q G C U Y Z sol' m hm hp ?_ first second
  filter_upwards [hc, hd, same] with r hr hs heq
  exact ⟨hr, Filter.EventuallyEq.trans (Filter.EventuallyEq.symm heq) hs⟩

end OMA.R_finance_calibrated_lsv_wellposed_R1
