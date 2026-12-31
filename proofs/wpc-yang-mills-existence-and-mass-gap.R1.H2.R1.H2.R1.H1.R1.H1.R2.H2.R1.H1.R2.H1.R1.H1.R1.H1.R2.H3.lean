import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R1_H1_R2

-- Step wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H1.R1.H1.R2.H3: hypothesis H3 of reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H1.R1.H1.R2
-- Credit: @vince-gonzalez

/-!
# Exchange of two neighbours at equal times

1. Smear a tempered continuation in the tube with a compactly supported smooth test. The result extends
   to the closed tube (`mE`), is holomorphic along lines in it (`lineD`), and a real time shift moves the
   test (`mE_shift`).
2. Take heights where the two neighbours agree and smear with a product whose two factors have spacelike
   separated supports. Along the ray of heights the difference of the two orders is holomorphic above the
   real line, where it vanishes by local commutativity. Hence it is zero (`zero_above`, `edge_eq`).
3. In the relative time of the pair, the two orders give the two halves of a disc, and their averages
   over narrow products glue to holomorphic functions (`half`, `avg`).
4. The maximum principle, with a weight that cancels the growth at the two real points of the circle,
   makes these averages uniformly close, so both orders have one common limit at the centre (`glue`).
-/

namespace OMA.YMExchange
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Metric SchwartzMap
open scoped Topology ContDiff

noncomputable section

section General
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def lc {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (f : A →ₗ[ℝ] B) : A →L[ℝ] B := LinearMap.toContinuousLinearMap f

/-- Smooth one-parameter families of tests with common compact support. -/
structure Cls (F : ℝ × E → ℂ) : Prop where
  sm : ContDiff ℝ ∞ F
  sup : ∃ K : Set (E), IsCompact K ∧ ∀ p ∈ Ioo (-2 : ℝ) 2, ∀ x ∉ K, F (p, x) = 0

lemma Cls.dir {F : ℝ × E → ℂ} (hF : Cls F) (v : ℝ × E) : Cls fun q => fderiv ℝ F q v := by
  refine ⟨(hF.sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, ?_⟩
  obtain ⟨K, hK, h⟩ := hF.sup
  refine ⟨K, hK, fun p hp x hx => ?_⟩
  have h1 : F =ᶠ[𝓝 (p, x)] fun _ => 0 := by
    filter_upwards [(isOpen_Ioo.prod hK.isClosed.isOpen_compl).mem_nhds (⟨hp, hx⟩ : (p, x) ∈ Ioo (-2 : ℝ) 2 ×ˢ Kᶜ)] with q hq
    exact h q.1 hq.1 q.2 hq.2
  rw [h1.fderiv_eq]; simp

lemma Cls.slice {F : ℝ × E → ℂ} (hF : Cls F) (p : ℝ) : ContDiff ℝ ∞ fun x => F (p, x) :=
  hF.sm.comp (contDiff_prodMk_right p)

lemma Cls.slice_d {F : ℝ × E → ℂ} (hF : Cls F) (p : ℝ) (x v : E) :
    fderiv ℝ (fun x => F (p, x)) x v = fderiv ℝ F (p, x) (0, v) := by
  have h1 : HasFDerivAt (fun x : E => (p, x)) (ContinuousLinearMap.inr ℝ ℝ (E)) x := hasFDerivAt_prodMk_right p x
  have h2 := ((hF.sm.differentiable (by simp)) (p, x)).hasFDerivAt.comp x h1
  exact congrArg (fun L => L v) h2.fderiv

lemma Cls.comp {F : ℝ × E → ℂ} (hF : Cls F) {p : ℝ} (hp : p ∈ Ioo (-2 : ℝ) 2) :
    HasCompactSupport fun x => F (p, x) := by
  obtain ⟨K, hK, h⟩ := hF.sup
  exact HasCompactSupport.intro hK fun x hx => h p hp x hx

variable [MeasureSpace E] [BorelSpace E] [SecondCountableTopology E] [IsFiniteMeasureOnCompacts (volume : Measure E)]

lemma intb {K : Set (E)} (hK : IsCompact K) {g : E → ℂ} {M : ℝ} (h : ∀ x ∈ K, ‖g x‖ ≤ M)
    (h0 : ∀ x ∉ K, g x = 0) : ‖∫ x, g x‖ ≤ M * volume.real K := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  exact norm_setIntegral_le_of_norm_le_const hK.measure_lt_top h

/-- Differentiation under a compactly supported integral. -/
lemma pd {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 ℂ] {U : Set 𝕜} (hU : IsOpen U) {g g' : 𝕜 → E → ℂ}
    (hg : ContinuousOn (fun q : 𝕜 × E => g q.1 q.2) (U ×ˢ univ))
    (hg' : ContinuousOn (fun q : 𝕜 × E => g' q.1 q.2) (U ×ˢ univ))
    (hd : ∀ w ∈ U, ∀ x, HasDerivAt (fun w => g w x) (g' w x) w)
    {K : Set (E)} (hK : IsCompact K) (h0 : ∀ w ∈ U, ∀ x ∉ K, g w x = 0) (h0' : ∀ w ∈ U, ∀ x ∉ K, g' w x = 0)
    {w0 : 𝕜} (hw : w0 ∈ U) : HasDerivAt (fun w => ∫ x, g w x) (∫ x, g' w0 x) w0 := by
  obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hw)
  have hc : IsCompact (closedBall w0 r ×ˢ K) := (isCompact_closedBall w0 r).prod hK
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn (hg'.mono (prod_mono hb (subset_univ _)))
  have sl : ∀ {f : 𝕜 → E → ℂ}, ContinuousOn (fun q : 𝕜 × E => f q.1 q.2) (U ×ˢ univ) →
      ∀ w ∈ U, Continuous (f w) := fun hf w hw => by
    rw [← continuousOn_univ]
    exact hf.comp (f := fun x => (w, x)) (by fun_prop) fun x _ => ⟨hw, mem_univ _⟩
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := K.indicator fun _ => M)
    (closedBall_mem_nhds w0 hr) ?_ ?_ (sl hg' w0 hw).aestronglyMeasurable ?_ ?_ ?_).2
  · filter_upwards [hU.mem_nhds hw] with w hw using (sl hg w hw).aestronglyMeasurable
  · exact (sl hg w0 hw).integrable_of_hasCompactSupport (HasCompactSupport.intro hK fun x hx => h0 w0 hw x hx)
  · refine Eventually.of_forall fun x w hw => ?_
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]; exact hM (w, x) ⟨hw, hx⟩
    · rw [indicator_of_notMem hx, h0' w (hb hw) x hx, norm_zero]
  · exact (integrable_indicator_iff hK.measurableSet).2 (integrableOn_const hK.measure_lt_top.ne)
  · exact Eventually.of_forall fun x w hw => hd w (hb hw) x

end General

/-- A function analytic above a real interval and tending to zero there vanishes near its middle. -/
lemma zero_above {g : ℂ → ℂ} {δ : ℝ} (hδ : 0 < δ) {U : Set ℂ}
    (hU : ∀ w : ℂ, 0 < w.im → ‖w + Complex.I‖ ≤ 1 + 2 * δ → w ∈ U)
    (hg : DifferentiableOn ℂ g U) (hUo : IsOpen U)
    (h0 : ∀ w : ℂ, w.im = 0 → ‖w + Complex.I‖ ≤ 1 + 2 * δ → Tendsto g (𝓝[{w | 0 < w.im}] w) (𝓝 0)) :
    g (δ * Complex.I) = 0 := by
  classical
  let g' : ℂ → ℂ := fun w => if 0 < w.im then g w else 0
  let D : Set ℂ := {w | 0 < w.im} ∩ ball (-Complex.I) (1 + 2 * δ)
  have hup : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hDo : IsOpen D := hup.inter isOpen_ball
  have hdist : ∀ w : ℂ, dist w (-Complex.I) = ‖w + Complex.I‖ := fun w => by rw [dist_eq_norm, sub_neg_eq_add]
  have hcl : closure D ⊆ {w | 0 ≤ w.im ∧ ‖w + Complex.I‖ ≤ 1 + 2 * δ} := by
    refine closure_minimal (fun w hw => ⟨le_of_lt hw.1, ?_⟩) ?_
    · have := hw.2; rw [mem_ball, hdist] at this; exact this.le
    · exact (isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le (continuous_id.add continuous_const).norm continuous_const)
  have hcont : ContinuousOn g' (closure D) := by
    intro w hw
    obtain ⟨h1, h2⟩ := hcl hw
    rcases h1.lt_or_eq with h1 | h1
    · refine ContinuousAt.continuousWithinAt ?_
      refine ((hg.differentiableAt (hUo.mem_nhds (hU w h1 h2))).continuousAt).congr ?_
      filter_upwards [hup.mem_nhds h1] with v hv
      exact (if_pos hv).symm
    · have h3 : g' w = 0 := if_neg (by rw [← h1]; exact lt_irrefl _)
      rw [ContinuousWithinAt, h3]
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      have h4 := h0 w h1.symm h2
      rw [Metric.tendsto_nhdsWithin_nhds] at h4
      rw [Metric.tendsto_nhds_nhds]
      intro ε hε
      obtain ⟨η, hη, h5⟩ := h4 ε hε
      refine ⟨η, hη, fun {v} hv => ?_⟩
      by_cases h6 : 0 < v.im
      · have : g' v = g v := if_pos h6
        rw [this]; exact h5 h6 hv
      · have : g' v = 0 := if_neg h6
        rw [this, dist_self]; exact hε
  have hne : ∀ w ∈ {w : ℂ | 0 ≤ w.im}, w + Complex.I ≠ 0 := by
    intro w hw h
    have h1 := congrArg Complex.im h
    simp at h1
    have : 0 ≤ w.im := hw
    linarith
  have hbd : Bornology.IsBounded D := isBounded_ball.subset inter_subset_right
  have hcomp : IsCompact (closure D) := hbd.isCompact_closure
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont
  have hM0 : 0 ≤ |M| := abs_nonneg M
  let w0 : ℂ := δ * Complex.I
  have hw0i : w0.im = δ := by simp [w0]
  have hw0n : ‖w0 + Complex.I‖ = 1 + δ := by
    have : w0 + Complex.I = ((1 + δ : ℝ) : ℂ) * Complex.I := by simp only [w0]; push_cast; ring
    rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hw0 : w0 ∈ D := by
    refine ⟨by change 0 < w0.im; rw [hw0i]; exact hδ, ?_⟩
    rw [mem_ball, hdist, hw0n]; linarith
  have key : ∀ N : ℕ, ‖g w0‖ ≤ |M| * ((1 + δ) / (1 + 2 * δ)) ^ N := by
    intro N
    let F : ℂ → ℂ := fun w => g' w * ((w + Complex.I)⁻¹) ^ N
    have hFd : DiffContOnCl ℂ F D := by
      refine ⟨fun w hw => ?_, ?_⟩
      · have h1 : w ∈ U := hU w hw.1 (by have := hw.2; rw [mem_ball, hdist] at this; exact this.le)
        have h2 : DifferentiableAt ℂ g' w := by
          refine (hg.differentiableAt (hUo.mem_nhds h1)).congr_of_eventuallyEq ?_
          filter_upwards [hup.mem_nhds hw.1] with v hv
          exact if_pos hv
        have h3 : w + Complex.I ≠ 0 := hne w (show 0 ≤ w.im from le_of_lt hw.1)
        have h4 : DifferentiableAt ℂ (fun v : ℂ => v + Complex.I) w := by fun_prop
        have h5 : DifferentiableAt ℂ (fun v : ℂ => ((v + Complex.I)⁻¹) ^ N) w := (h4.fun_inv h3).fun_pow N
        exact (h2.mul h5).differentiableWithinAt
      · refine hcont.mul (ContinuousOn.pow (ContinuousOn.inv₀ (by fun_prop) fun w hw => ?_) N)
        exact hne w (hcl hw).1
    have h1 := Complex.norm_le_of_forall_mem_frontier_norm_le hbd hFd (C := |M| * ((1 + 2 * δ)⁻¹) ^ N) (fun w hw => by
      have hw1 := hcl (frontier_subset_closure hw)
      by_cases h : 0 < w.im
      · have h2 : ‖w + Complex.I‖ = 1 + 2 * δ := by
          refine le_antisymm hw1.2 (not_lt.1 fun h3 => ?_)
          rw [hDo.frontier_eq] at hw
          exact hw.2 ⟨h, by rw [mem_ball, hdist]; exact h3⟩
        rw [norm_mul, norm_pow, norm_inv, h2]
        exact mul_le_mul_of_nonneg_right ((hM w (frontier_subset_closure hw)).trans (le_abs_self M)) (by positivity)
      · have : g' w = 0 := if_neg h
        simp only [F, this, zero_mul, norm_zero]
        positivity) (subset_closure hw0)
    have h2 : g' w0 = g w0 := if_pos hw0.1
    simp only [F, norm_mul, norm_pow, norm_inv, hw0n, h2] at h1
    have h3 : 0 < (1 + δ) ^ N := by positivity
    calc ‖g w0‖ = (‖g w0‖ * ((1 + δ)⁻¹) ^ N) * (1 + δ) ^ N := by
          rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ (by linarith), one_pow, mul_one]
      _ ≤ (|M| * ((1 + 2 * δ)⁻¹) ^ N) * (1 + δ) ^ N := mul_le_mul_of_nonneg_right h1 h3.le
      _ = _ := by rw [mul_assoc, ← mul_pow]; congr 2; rw [div_eq_mul_inv, mul_comm]
  have hq : (1 + δ) / (1 + 2 * δ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq).const_mul |M|
  rw [mul_zero] at h1
  exact norm_le_zero_iff.1 (ge_of_tendsto' h1 key)

section Smear
open scoped ContDiff
variable {n : ℕ} {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- A pure time vector. -/
def tm (κ : Fin n → ℂ) : (Fin n → ℂ) × (S) := (κ, 0)

lemma tubeO (n : ℕ) : IsOpen (Hierarchy.orderedTube n) := by
  have : Hierarchy.orderedTube n = ⋂ (i : Fin n) (j : Fin n) (_ : i < j), {z | (z i).im < (z j).im} := by
    ext z; simp [Hierarchy.orderedTube, StrictMono]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
    isOpen_lt (Complex.continuous_im.comp (continuous_apply i)) (Complex.continuous_im.comp (continuous_apply j))

/-- The tube with all positions. -/
def Om (n : ℕ) (S : Type*) : Set ((Fin n → ℂ) × S) := Hierarchy.orderedTube n ×ˢ univ

lemma Om_open (n : ℕ) : IsOpen (Om n S) := (tubeO n).prod isOpen_univ

/-- A tempered continuation. -/
structure Ok (A : (Fin n → ℂ) × (S) → ℂ) : Prop where
  sm : ContDiffOn ℝ ∞ A (Om n S)
  hol : ∀ X, DifferentiableOn ℂ (fun z => A (z, X)) (Hierarchy.orderedTube n)
  gr : ∃ (C : ℝ) (K : ℕ), ∀ (z : Fin n → ℂ), ∀ δ ∈ Ioc (0 : ℝ) 1,
      (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X : S,
        ‖A (z, X)‖ ≤ C * ((1 + ‖z‖ + ‖X‖) / δ) ^ K

lemma tm_add (a b : Fin n → ℂ) : tm (S := S) (a + b) = tm a + tm b := Prod.ext rfl (add_zero (0 : S)).symm
lemma tm_cont {X : Type*} [TopologicalSpace X] {f : X → Fin n → ℂ} (h : Continuous f) :
    Continuous fun x => tm (S := S) (f x) := h.prodMk continuous_const
lemma tm_zero : tm (S := S) (0 : Fin n → ℂ) = 0 := rfl

/-- Coordinates of configurations. -/
structure Geo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (tl : E →L[ℝ] (Fin n → ℂ) × S)
    (Tv : Fin n → E) : Prop where
  im : ∀ x i, ((tl x).1 i).im = 0
  Tv : ∀ i, tl (Tv i) = tm (Pi.single i 1)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {tl : E →L[ℝ] (Fin n → ℂ) × S} {Tv : Fin n → E}

/-- Time derivative of a family. -/
def dT (Tv : Fin n → E) (i : Fin n) (F : ℝ × E → ℂ) : ℝ × E → ℂ := fun q => fderiv ℝ F q (0, Tv i)
def dP (F : ℝ × E → ℂ) : ℝ × E → ℂ := fun q => fderiv ℝ F q (1, 0)

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- The continuation, moved by complex times and smeared. -/
def Sm (tl : E →L[ℝ] (Fin n → ℂ) × S) (A : (Fin n → ℂ) × (S) → ℂ) (ζ : Fin n → ℂ) (F : ℝ × E → ℂ) (p : ℝ) : ℂ :=
  ∫ x : E, A (tl x + tm (ζ)) * F (p, x)

lemma tl_mem (hG : Geo tl Tv) {ζ : Fin n → ℂ} (h : ζ ∈ Hierarchy.orderedTube n) (x : E) : tl x + tm (ζ) ∈ Om n S := by
  refine ⟨?_, mem_univ _⟩
  have : (fun i => ((tl x + tm ζ).1 i).im) = fun i => (ζ i).im := funext fun i => by
    change ((tl x).1 i + ζ i).im = _
    rw [Complex.add_im, hG.im, zero_add]
  change StrictMono fun i => ((tl x + tm ζ).1 i).im
  rw [this]; exact h

variable {A : (Fin n → ℂ) × (S) → ℂ}

/-- The complex derivative in the times is the real one. -/
lemma cder (hA : Ok A) {q : (Fin n → ℂ) × (S)} (κ : Fin n → ℂ) (w : ℂ)
    (h : q + tm (w • κ) ∈ Om n S) :
    HasDerivAt (fun w : ℂ => A (q + tm (w • κ))) (fderiv ℝ A (q + tm (w • κ)) (tm κ)) w := by
  have h1 := ((hA.hol q.2 _ h.1).differentiableAt ((tubeO n).mem_nhds h.1)).hasFDerivAt
  have h2 : HasDerivAt (fun w : ℂ => q.1 + w • κ) κ w := by
    simpa using ((hasDerivAt_id w).smul_const κ).const_add q.1
  have e : ∀ w : ℂ, q + tm (w • κ) = (q.1 + w • κ, q.2) := fun w => by ext1 <;> simp [tm]
  have h3 := h1.comp_hasDerivAt w h2
  have h4 : HasFDerivAt (fun z : Fin n → ℂ => A (z, q.2)) ((fderiv ℝ A (q + tm (w • κ))).comp
      (ContinuousLinearMap.inl ℝ (Fin n → ℂ) (S))) (q.1 + w • κ) := by
    have h5 := ((hA.sm.differentiableOn (by simp) _ h).differentiableAt ((Om_open n).mem_nhds h)).hasFDerivAt
    rw [e] at h5 ⊢
    exact h5.comp (q.1 + w • κ) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (q.1 + w • κ) q.2)
  have h6 := congrArg (fun L => L κ) ((h1.restrictScalars ℝ).unique h4)
  simp only [e] at h6 ⊢
  exact h3.congr_deriv h6

lemma dcont (hA : Ok A) (v : (Fin n → ℂ) × (S)) : ContinuousOn (fun q => fderiv ℝ A q v) (Om n S) :=
  (hA.sm.continuousOn_fderiv_of_isOpen (Om_open n) (by simp)).clm_apply continuousOn_const

lemma gder (hG : Geo tl Tv) (hA : Ok A) {ζ : Fin n → ℂ} (h : ζ ∈ Hierarchy.orderedTube n) (x : E) :
    HasFDerivAt (fun x => A (tl x + tm (ζ))) ((fderiv ℝ A (tl x + tm (ζ))).comp tl) x := by
  have h5 := ((hA.sm.differentiableOn (by simp) _ (tl_mem hG h x)).differentiableAt
    ((Om_open n).mem_nhds (tl_mem hG h x))).hasFDerivAt
  exact h5.comp x (tl.hasFDerivAt.add_const _)

lemma gcont (hG : Geo tl Tv) (hA : Ok A) {ζ : Fin n → ℂ} (h : ζ ∈ Hierarchy.orderedTube n) :
    Continuous fun x => A (tl x + tm (ζ)) :=
  continuous_iff_continuousAt.2 fun x => (gder hG hA h x).continuousAt

/-- Integration by parts against a test. -/
lemma parts (hG : Geo tl Tv) (hA : Ok A) {ζ : Fin n → ℂ} (h : ζ ∈ Hierarchy.orderedTube n) (v : E)
    {m : E → ℝ} (hm : ContDiff ℝ ∞ m) (hm0 : ∀ x, fderiv ℝ m x v = 0)
    {f : E → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∫ x, fderiv ℝ A (tl x + tm (ζ)) (tl v) * (m x * f x) =
      -∫ x, A (tl x + tm (ζ)) * (m x * fderiv ℝ f x v) := by
  have hf1 : Continuous fun x => fderiv ℝ f x v :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hc1 : HasCompactSupport fun x => fderiv ℝ f x v := hc.fderiv_apply ℝ v
  have hd1 : Continuous fun x => fderiv ℝ A (tl x + tm (ζ)) (tl v) := by
    rw [← continuousOn_univ]
    exact (dcont hA _).comp (f := fun x => tl x + tm (ζ)) (by fun_prop) fun x _ => tl_mem hG h x
  have hmc : Continuous fun x => (m x : ℂ) := Complex.continuous_ofReal.comp hm.continuous
  have hg : ∀ x, HasFDerivAt (fun x => (m x : ℂ) * f x)
      ((m x : ℂ) • fderiv ℝ f x + (f x) • (Complex.ofRealCLM.comp (fderiv ℝ m x))) x := fun x =>
    (Complex.ofRealCLM.hasFDerivAt.comp x (hm.differentiable (by simp) x).hasFDerivAt).mul
      (hf.differentiable (by simp) x).hasFDerivAt
  have hg1 : ∀ x, fderiv ℝ (fun x => (m x : ℂ) * f x) x v = m x * fderiv ℝ f x v := fun x => by
    rw [(hg x).fderiv]
    simp [hm0]
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (E)))
    (f := fun x => A (tl x + tm (ζ))) (g := fun x => (m x : ℂ) * f x) (v := v) ?_ ?_ ?_
    (fun x _ => (gder hG hA h x).differentiableAt) (fun x _ => (hg x).differentiableAt)
  · simp only [hg1] at key
    rw [key, neg_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [(gder hG hA h x).fderiv]; rfl
  · simp only [(gder hG hA h _).fderiv]
    exact (hd1.mul (hmc.mul hf.continuous)).integrable_of_hasCompactSupport ((hc.mul_left).mul_left)
  · simp only [hg1]
    exact ((gcont hG hA h).mul (hmc.mul hf1)).integrable_of_hasCompactSupport ((hc1.mul_left).mul_left)
  · exact ((gcont hG hA h).mul (hmc.mul hf.continuous)).integrable_of_hasCompactSupport ((hc.mul_left).mul_left)

/-- Moving the times differentiates the test. -/
lemma Sm_deriv (hG : Geo tl Tv) (hA : Ok A) {F : ℝ × E → ℂ} (hF : Cls F) {p : ℝ} (hp : p ∈ Ioo (-2 : ℝ) 2)
    (ζ κ : Fin n → ℂ) {w : ℂ} (hw : ζ + w • κ ∈ Hierarchy.orderedTube n) :
    HasDerivAt (fun w : ℂ => Sm tl A (ζ + w • κ) F p) (-∑ i, κ i * Sm tl A (ζ + w • κ) (dT Tv i F) p) w := by
  obtain ⟨K, hK, hK0⟩ := hF.sup
  let U : Set ℂ := {w | ζ + w • κ ∈ Hierarchy.orderedTube n}
  have hU : IsOpen U := (tubeO n).preimage (by fun_prop)
  have e : ∀ (w : ℂ) (x : E), tl x + tm (ζ + w • κ) = tl x + tm (ζ) + tm (w • κ) := fun w x => by
    rw [add_assoc, ← tm_add]
  have hm : MapsTo (fun q : ℂ × E => tl q.2 + tm (ζ + q.1 • κ)) (U ×ˢ univ) (Om n S) :=
    fun q hq => tl_mem hG hq.1 q.2
  have hac : Continuous fun q : ℂ × E => tl q.2 + tm (S := S) (ζ + q.1 • κ) :=
    (tl.continuous.comp continuous_snd).add (tm_cont (by fun_prop))
  have hFc : Continuous fun q : ℂ × E => F (p, q.2) := hF.sm.continuous.comp (by fun_prop)
  have h1 := pd hU (g := fun w x => A (tl x + tm (ζ + w • κ)) * F (p, x))
    (g' := fun w x => fderiv ℝ A (tl x + tm (ζ + w • κ)) (tm κ) * F (p, x))
    ((hA.sm.continuousOn.comp hac.continuousOn hm).mul hFc.continuousOn)
    (((dcont hA _).comp hac.continuousOn hm).mul hFc.continuousOn)
    (fun w hw x => by
      have h2 := cder hA (q := tl x + tm (ζ)) κ w (by rw [← e]; exact tl_mem hG hw x)
      simp only [← e] at h2
      exact h2.mul_const _) hK (fun w _ x hx => by rw [hK0 p hp x hx, mul_zero])
    (fun w _ x hx => by rw [hK0 p hp x hx, mul_zero]) hw
  refine h1.congr_deriv ?_
  have h3 : ∀ i, ∫ x, fderiv ℝ A (tl x + tm (ζ + w • κ)) (tl (Tv i)) * F (p, x) =
      -Sm tl A (ζ + w • κ) (dT Tv i F) p := fun i => by
    have := parts hG hA hw (Tv i) (m := fun _ => 1) contDiff_const (fun x => by simp) (hF.slice p) (hF.comp hp)
    simp only [Complex.ofReal_one, one_mul, hF.slice_d] at this
    exact this
  have h4 : ∀ x, fderiv ℝ A (tl x + tm (ζ + w • κ)) (tm κ) * F (p, x) =
      ∑ i, κ i * (fderiv ℝ A (tl x + tm (ζ + w • κ)) (tl (Tv i)) * F (p, x)) := fun x => by
    let q := tl x + tm (ζ + w • κ)
    have hq : q + tm ((0 : ℂ) • κ) ∈ Om n S := by rw [zero_smul, tm_zero, add_zero]; exact tl_mem hG hw x
    have h5 := ((hA.hol q.2 q.1 (tl_mem hG hw x).1).differentiableAt ((tubeO n).mem_nhds (tl_mem hG hw x).1)).hasFDerivAt
    have h6 : ∀ κ : Fin n → ℂ, fderiv ℝ A q (tm κ) = fderiv ℂ (fun z => A (z, q.2)) q.1 κ := fun κ => by
      have h7 := cder hA (q := q) κ 0 (by rw [zero_smul, tm_zero, add_zero]; exact tl_mem hG hw x)
      rw [zero_smul, tm_zero, add_zero] at h7
      have h8 : HasDerivAt (fun w : ℂ => q.1 + w • κ) κ 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const κ).const_add q.1
      have h9 := (show HasFDerivAt (fun z => A (z, q.2)) _ (q.1 + (0 : ℂ) • κ) by rw [zero_smul, add_zero]; exact h5).comp_hasDerivAt (0 : ℂ) h8
      refine h7.unique (h9.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_))
      change A (q + tm (w • κ)) = A (q.1 + w • κ, q.2)
      congr 1; ext1 <;> simp [tm]
    change fderiv ℝ A q (tm κ) * _ = ∑ i, κ i * (fderiv ℝ A q (tl (Tv i)) * _)
    simp only [hG.Tv, h6]
    conv_lhs => rw [pi_eq_sum_univ κ, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_assoc]
    congr 4
    funext j
    simp [Pi.single_apply, eq_comm]
  simp only [h4]
  have hi : ∀ i, Integrable fun x => fderiv ℝ A (tl x + tm (ζ + w • κ)) (tl (Tv i)) * F (p, x) := fun i => by
    have hd1 : Continuous fun x => fderiv ℝ A (tl x + tm (ζ + w • κ)) (tl (Tv i)) := by
      rw [← continuousOn_univ]
      exact (dcont hA _).comp (f := fun x => tl x + tm (ζ + w • κ)) (by fun_prop) fun x _ => tl_mem hG hw x
    exact (hd1.mul (hF.slice p).continuous).integrable_of_hasCompactSupport (hF.comp hp).mul_left
  rw [integral_finsetSum _ fun i _ => (hi i).const_mul _, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, h3, mul_neg]

/-- Moving the parameter differentiates the test. -/
lemma Sm_param (hG : Geo tl Tv) (hA : Ok A) {F : ℝ × E → ℂ} (hF : Cls F) {p : ℝ} (hp : p ∈ Ioo (-2 : ℝ) 2)
    {ζ : Fin n → ℂ} (hw : ζ ∈ Hierarchy.orderedTube n) :
    HasDerivAt (fun p => Sm tl A ζ F p) (Sm tl A ζ (dP F) p) p := by
  obtain ⟨K, hK, hK0⟩ := hF.sup
  have hG : Continuous fun q : ℝ × E => A (tl q.2 + tm (ζ)) := (gcont hG hA hw).comp continuous_snd
  have hd := hF.dir (1, 0)
  have hz : ∀ p ∈ Ioo (-2 : ℝ) 2, ∀ x ∉ K, fderiv ℝ F (p, x) (1, 0) = 0 := fun p hp x hx => by
    have h1 : F =ᶠ[𝓝 (p, x)] fun _ => 0 := by
      filter_upwards [(isOpen_Ioo.prod hK.isClosed.isOpen_compl).mem_nhds (⟨hp, hx⟩ : (p, x) ∈ Ioo (-2 : ℝ) 2 ×ˢ Kᶜ)] with q hq
      exact hK0 q.1 hq.1 q.2 hq.2
    rw [h1.fderiv_eq]; simp
  refine pd (𝕜 := ℝ) isOpen_Ioo (g := fun p x => A (tl x + tm (ζ)) * F (p, x))
    (g' := fun p x => A (tl x + tm (ζ)) * dP F (p, x)) (hG.mul hF.sm.continuous).continuousOn
    (hG.mul hd.sm.continuous).continuousOn (fun p hp x => ?_) hK
    (fun p hp x hx => by rw [hK0 p hp x hx, mul_zero]) (fun p hp x hx => by
      change _ * fderiv ℝ F (p, x) (1, 0) = 0; rw [hz p hp x hx, mul_zero]) hp
  have h1 : HasDerivAt (fun p : ℝ => (p, x)) (1, 0) p := (hasDerivAt_id p).prodMk (hasDerivAt_const p x)
  exact (((hF.sm.differentiable (by simp)) (p, x)).hasFDerivAt.comp_hasDerivAt p h1).const_mul _

end Smear

section OneDim
/-- Integrating a power bound. -/
lemma stepS {Φ Φ' : ℝ → ℂ} {M D : ℝ} (j : ℕ) (hM : 0 ≤ M) (hD : 0 ≤ D) (h : ∀ y, 1 ≤ y → HasDerivAt Φ (Φ' y) y)
    (h1 : ‖Φ 1‖ ≤ M) (h2 : ∀ y, 1 ≤ y → ‖Φ' y‖ ≤ D * y ^ (2 * j)) {y : ℝ} (hy : 1 ≤ y) :
    ‖Φ y‖ ≤ (M + D) * y ^ (2 * j + 1) := by
  have h3 := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := Φ) (f' := Φ') (a := 1) (b := y)
    (B := fun y => M + D * y ^ (2 * j + 1)) (B' := fun y => D * ((2 * j + 1 : ℕ) * y ^ (2 * j)))
    (fun x hx => (h x hx.1).continuousAt.continuousWithinAt) (fun x hx => (h x hx.1).hasDerivWithinAt)
    (by simpa using h1.trans (by linarith)) (fun x => by
      simpa using ((hasDerivAt_pow (2 * j + 1) x).const_mul D).const_add M)
    (fun x hx => (h2 x hx.1).trans (mul_le_mul_of_nonneg_left (by
      have : 0 ≤ x ^ (2 * j) := pow_nonneg (by linarith [hx.1]) _
      have h4 : (1 : ℝ) ≤ (2 * j + 1 : ℕ) := by exact_mod_cast Nat.le_add_left 1 (2 * j)
      nlinarith) hD)) (right_mem_Icc.2 hy)
  refine h3.trans ?_
  have : (1 : ℝ) ≤ y ^ (2 * j + 1) := one_le_pow₀ hy
  nlinarith

lemma step0 {Φ Φ' : ℝ → ℂ} {M D : ℝ} (hD : 0 ≤ D) (h : ∀ y, 1 ≤ y → HasDerivAt Φ (Φ' y) y)
    (h1 : ‖Φ 1‖ ≤ M) (h2 : ∀ y, 1 ≤ y → ‖Φ' y‖ ≤ D * (y ^ 2)⁻¹) {y : ℝ} (hy : 1 ≤ y) :
    ‖Φ y‖ ≤ M + D := by
  have h0 : ∀ x ∈ Icc 1 y, HasDerivAt (fun y => M + D * (1 - y⁻¹)) (D * (x ^ 2)⁻¹) x := fun x hx => by
    have := (((hasDerivAt_inv (x := x) (by linarith [hx.1])).const_sub 1).const_mul D).const_add M
    simpa using this
  have h3 := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := Φ) (f' := Φ') (a := 1) (b := y)
    (B := fun y => M + D * (1 - y⁻¹)) (B' := fun y => D * (y ^ 2)⁻¹)
    (fun x hx => (h x hx.1).continuousAt.continuousWithinAt) (fun x hx => (h x hx.1).hasDerivWithinAt)
    (by simpa using h1) (fun x hx => (h0 x hx).continuousAt.continuousWithinAt)
    (fun x hx => (h0 x ⟨hx.1, hx.2.le⟩).hasDerivWithinAt)
    (fun x hx => h2 x hx.1) (right_mem_Icc.2 hy)
  have : 0 ≤ y⁻¹ := inv_nonneg.2 (by linarith)
  nlinarith
end OneDim

section Bounds
open scoped ContDiff
variable {n : ℕ} {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {tl : E →L[ℝ] (Fin n → ℂ) × S} {Tv : Fin n → E}
variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
variable {A : (Fin n → ℂ) × S → ℂ}

/-- A standard direction into the tube. -/
def iv (n : ℕ) : Fin n → ℂ := fun i => ((i : ℕ) : ℂ) * Complex.I

lemma iv_im (i : Fin n) : (iv n i).im = (i : ℕ) := by simp [iv]
lemma iv_le (i : Fin n) : ‖iv n i‖ ≤ n := by
  simp only [iv, norm_mul, Complex.norm_natCast, Complex.norm_I, mul_one]
  exact_mod_cast i.2.le
lemma iv_norm : ‖iv n‖ ≤ n := (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg n)).2 iv_le

/-- The point at height `y ^ (-2)` over a base point. -/
def up (ζ : Fin n → ℂ) (y : ℝ) : Fin n → ℂ := ζ + (((y ^ 2)⁻¹ : ℝ) : ℂ) • iv n

lemma up_im (ζ : Fin n → ℂ) (y : ℝ) (i : Fin n) : (up ζ y i).im = (ζ i).im + (y ^ 2)⁻¹ * (i : ℕ) := by
  simp only [up, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.add_im, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, iv_im]

lemma up_gap {ζ : Fin n → ℂ} (h : Monotone fun i => (ζ i).im) (y : ℝ) {i j : Fin n} (hij : i < j) :
    (y ^ 2)⁻¹ ≤ (up ζ y j).im - (up ζ y i).im := by
  rw [up_im, up_im]
  have h1 : (ζ i).im ≤ (ζ j).im := h hij.le
  have h2 : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hij
  have h3 : 0 ≤ (y ^ 2)⁻¹ := by positivity
  nlinarith

lemma up_mem {ζ : Fin n → ℂ} (h : Monotone fun i => (ζ i).im) {y : ℝ} (hy : 1 ≤ y) :
    up ζ y ∈ Hierarchy.orderedTube n := fun i j hij => by
  have h1 := up_gap h y hij
  have h2 : 0 < (y ^ 2)⁻¹ := by positivity
  change (up ζ y i).im < (up ζ y j).im
  linarith

lemma base (hG : Geo tl Tv) (hA : Ok A) : ∃ K : ℕ, ∀ F : ℝ × E → ℂ, Cls F → ∀ R, 0 ≤ R → ∃ L, 0 ≤ L ∧
    ∀ p ∈ Icc (-1 : ℝ) 1, ∀ ζ : Fin n → ℂ, (Monotone fun i => (ζ i).im) → ‖ζ‖ ≤ R → ∀ y, 1 ≤ y →
      ‖Sm tl A (up ζ y) F p‖ ≤ L * y ^ (2 * K + 1) := by
  obtain ⟨C, K, hC⟩ := hA.gr
  refine ⟨K, fun F hF R hR => ?_⟩
  obtain ⟨Q, hQ, hQ0⟩ := hF.sup
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hQ).exists_bound_of_continuousOn
    (s := Icc (-1 : ℝ) 1 ×ˢ Q) hF.sm.continuous.continuousOn
  obtain ⟨B, hB⟩ := hQ.exists_bound_of_continuousOn tl.continuous.continuousOn
  let W := 1 + (|B| + (R + n)) + |B|
  have hW : 0 ≤ W := by positivity
  refine ⟨|C| * W ^ K * |M| * volume.real Q, by positivity, fun p hp ζ hζ hζR y hy => ?_⟩
  have hp2 : p ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hy2 : 1 ≤ y ^ 2 := one_le_pow₀ hy
  have hyi : (y ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hy2
  have h1 : ∀ x ∈ Q, ‖A (tl x + tm (up ζ y)) * F (p, x)‖ ≤ |C| * (W * y ^ 2) ^ K * |M| := fun x hx => by
    rw [norm_mul]
    refine mul_le_mul ?_ ((hM (p, x) ⟨hp, hx⟩).trans (le_abs_self M)) (norm_nonneg _) (by positivity)
    have hb : ‖tl x‖ ≤ |B| := (hB x hx).trans (le_abs_self B)
    have h2 := hC (tl x + tm (up ζ y)).1 (y ^ 2)⁻¹ ⟨by positivity, hyi⟩ (fun i j hij => by
      have h3 := up_gap hζ y hij
      change _ ≤ ((tl x).1 j + up ζ y j).im - ((tl x).1 i + up ζ y i).im
      rw [Complex.add_im, Complex.add_im, hG.im, hG.im]; linarith) (tl x + tm (up ζ y)).2
    refine h2.trans (mul_le_mul (le_abs_self C) ?_ (by positivity) (abs_nonneg C))
    rw [div_inv_eq_mul]
    refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ?_ (by positivity)) K
    have h4 : ‖up ζ y‖ ≤ R + n := by
      refine (norm_add_le _ _).trans (add_le_add hζR ?_)
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul hyi iv_norm (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
    have h5 : ‖(tl x + tm (up ζ y)).1‖ ≤ |B| + (R + n) :=
      (norm_add_le _ _).trans (add_le_add ((norm_fst_le _).trans hb) h4)
    have h6 : ‖(tl x + tm (up ζ y)).2‖ ≤ |B| := by
      change ‖(tl x).2 + 0‖ ≤ _; rw [add_zero]; exact (norm_snd_le _).trans hb
    exact add_le_add (add_le_add le_rfl h5) h6
  refine (intb hQ h1 fun x hx => by rw [hQ0 p hp2 x hx, mul_zero]).trans ?_
  have h7 : (y ^ 2) ^ K ≤ y ^ (2 * K + 1) := by rw [← pow_mul]; exact pow_le_pow_right₀ hy (by omega)
  rw [mul_pow]
  calc |C| * (W ^ K * (y ^ 2) ^ K) * |M| * volume.real Q = |C| * W ^ K * |M| * volume.real Q * (y ^ 2) ^ K := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h7 (by positivity)

lemma Cls.dT {F : ℝ × E → ℂ} (hF : Cls F) (i : Fin n) : Cls (dT Tv i F) := hF.dir _
lemma Cls.dP {F : ℝ × E → ℂ} (hF : Cls F) : Cls (dP F) := hF.dir _

lemma up_deriv (hG : Geo tl Tv) (hA : Ok A) {F : ℝ × E → ℂ} (hF : Cls F) {p : ℝ} (hp : p ∈ Icc (-1 : ℝ) 1)
    {ζ : Fin n → ℂ} (h : Monotone fun i => (ζ i).im) {y : ℝ} (hy : 1 ≤ y) :
    HasDerivAt (fun y => Sm tl A (up ζ y) F p)
      (((-(2 * y) / (y ^ 2) ^ 2 : ℝ) : ℂ) * -∑ i, iv n i * Sm tl A (up ζ y) (dT Tv i F) p) y := by
  have hp2 : p ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have h1 := (Sm_deriv hG hA hF hp2 ζ (iv n) (w := (((y ^ 2)⁻¹ : ℝ) : ℂ)) (up_mem h hy)).comp_ofReal
  have h2 : HasDerivAt (fun y : ℝ => (y ^ 2)⁻¹) (-(2 * y) / (y ^ 2) ^ 2) y := by
    simpa using (hasDerivAt_pow 2 y).fun_inv (by positivity)
  have h3 := h1.scomp y h2
  rw [Complex.real_smul] at h3
  exact h3

/-- Smeared continuations are bounded up to the edge. -/
lemma bdd0 (hG : Geo tl Tv) (hA : Ok A) {F : ℝ × E → ℂ} (hF : Cls F) {R : ℝ} (hR : 0 ≤ R) : ∃ L, 0 ≤ L ∧
    ∀ p ∈ Icc (-1 : ℝ) 1, ∀ ζ : Fin n → ℂ, (Monotone fun i => (ζ i).im) → ‖ζ‖ ≤ R → ∀ y, 1 ≤ y →
      ‖Sm tl A (up ζ y) F p‖ ≤ L := by
  obtain ⟨K, hK⟩ := base hG hA
  have key : ∀ j : ℕ, (∀ F : ℝ × E → ℂ, Cls F → ∃ L, 0 ≤ L ∧
    ∀ p ∈ Icc (-1 : ℝ) 1, ∀ ζ : Fin n → ℂ, (Monotone fun i => (ζ i).im) → ‖ζ‖ ≤ R → ∀ y, 1 ≤ y →
      ‖Sm tl A (up ζ y) F p‖ ≤ L * y ^ (2 * j + 1)) → ∀ F : ℝ × E → ℂ, Cls F → ∃ L, 0 ≤ L ∧
    ∀ p ∈ Icc (-1 : ℝ) 1, ∀ ζ : Fin n → ℂ, (Monotone fun i => (ζ i).im) → ‖ζ‖ ≤ R → ∀ y, 1 ≤ y →
      ‖Sm tl A (up ζ y) F p‖ ≤ L := by
    have der : ∀ j : ℕ, (∀ F : ℝ × E → ℂ, Cls F → ∃ L, 0 ≤ L ∧
      ∀ p ∈ Icc (-1 : ℝ) 1, ∀ ζ : Fin n → ℂ, (Monotone fun i => (ζ i).im) → ‖ζ‖ ≤ R → ∀ y, 1 ≤ y →
        ‖Sm tl A (up ζ y) F p‖ ≤ L * y ^ (2 * j + 1)) → ∀ F : ℝ × E → ℂ, Cls F → ∃ D, 0 ≤ D ∧
      ∀ p ∈ Icc (-1 : ℝ) 1, ∀ ζ : Fin n → ℂ, (Monotone fun i => (ζ i).im) → ‖ζ‖ ≤ R → ∀ y, 1 ≤ y →
        ‖((-(2 * y) / (y ^ 2) ^ 2 : ℝ) : ℂ) * -∑ i, iv n i * Sm tl A (up ζ y) (dT Tv i F) p‖ ≤
          D * (y ^ (2 * j + 1) / y ^ 3) := by
      intro j ih F hF
      choose L hL0 hL using fun i => ih _ (hF.dT (Tv := Tv) i)
      refine ⟨2 * ∑ i, n * L i, mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg n) (hL0 i)), fun p hp ζ hζ hζR y hy => ?_⟩
      have hy0 : 0 < y := by linarith
      have h1 : ‖∑ i, iv n i * Sm tl A (up ζ y) (dT Tv i F) p‖ ≤ (∑ i, n * L i) * y ^ (2 * j + 1) := by
        rw [Finset.sum_mul]
        refine norm_sum_le_of_le _ fun i _ => ?_
        rw [norm_mul, mul_assoc]
        exact mul_le_mul (iv_le i) (hL i p hp ζ hζ hζR y hy) (norm_nonneg _) (Nat.cast_nonneg n)
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (by positivity),
        abs_of_pos (by positivity)]
      calc _ ≤ 2 * y / (y ^ 2) ^ 2 * ((∑ i, n * L i) * y ^ (2 * j + 1)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by field_simp
    have one : ∀ j : ℕ, (∀ F : ℝ × E → ℂ, Cls F → ∃ L, 0 ≤ L ∧
      ∀ p ∈ Icc (-1 : ℝ) 1, ∀ ζ : Fin n → ℂ, (Monotone fun i => (ζ i).im) → ‖ζ‖ ≤ R → ∀ y, 1 ≤ y →
        ‖Sm tl A (up ζ y) F p‖ ≤ L * y ^ (2 * j + 1)) → ∀ F : ℝ × E → ℂ, Cls F → ∃ M, 0 ≤ M ∧
      ∀ p ∈ Icc (-1 : ℝ) 1, ∀ ζ : Fin n → ℂ, (Monotone fun i => (ζ i).im) → ‖ζ‖ ≤ R →
        ‖Sm tl A (up ζ 1) F p‖ ≤ M := by
      intro j ih F hF
      obtain ⟨L, h1, h2⟩ := ih F hF
      exact ⟨L, h1, fun p hp ζ hζ hζR => by simpa using h2 p hp ζ hζ hζR 1 le_rfl⟩
    intro j
    induction j with
    | zero =>
      intro ih F hF
      obtain ⟨D, hD, h1⟩ := der _ ih F hF
      obtain ⟨M, hM, h2⟩ := one _ ih F hF
      refine ⟨M + D, by positivity, fun p hp ζ hζ hζR y hy => ?_⟩
      refine step0 (Φ := fun y => Sm tl A (up ζ y) F p) hD (fun y hy => up_deriv hG hA hF hp hζ hy)
        (h2 p hp ζ hζ hζR) (fun y hy => (h1 p hp ζ hζ hζR y hy).trans (le_of_eq ?_)) hy
      have : y ≠ 0 := by linarith
      rw [mul_zero, zero_add, pow_one]
      field_simp
    | succ j jh =>
      intro ih
      refine jh fun F hF => ?_
      obtain ⟨D, hD, h1⟩ := der _ ih F hF
      obtain ⟨M, hM, h2⟩ := one _ ih F hF
      refine ⟨M + D, by positivity, fun p hp ζ hζ hζR y hy => ?_⟩
      refine stepS (Φ := fun y => Sm tl A (up ζ y) F p) j hM hD (fun y hy => up_deriv hG hA hF hp hζ hy)
        (h2 p hp ζ hζ hζR) (fun y hy => (h1 p hp ζ hζ hζR y hy).trans (le_of_eq ?_)) hy
      have : y ≠ 0 := by linarith
      rw [show 2 * (j + 1) + 1 = 2 * j + 3 by ring, pow_add]
      field_simp
  exact key K (fun F hF => hK F hF R hR) F hF

lemma bdd (hG : Geo tl Tv) (hA : Ok A) {F : ℝ × E → ℂ} (hF : Cls F) {R : ℝ} (hR : 0 ≤ R) : ∃ L, 0 ≤ L ∧
    ∀ p ∈ Icc (-1 : ℝ) 1, ∀ ζ ∈ Hierarchy.orderedTube n, ‖ζ‖ ≤ R → ‖Sm tl A ζ F p‖ ≤ L := by
  obtain ⟨L, h0, h⟩ := bdd0 hG hA hF (R := R + n) (by positivity)
  refine ⟨L, h0, fun p hp ζ hζ hζR => ?_⟩
  have h1 : Tendsto (fun y : ℝ => ζ - (((y ^ 2)⁻¹ : ℝ) : ℂ) • iv n) atTop (𝓝 ζ) := by
    have h2 : Tendsto (fun y : ℝ => (((y ^ 2)⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero))
    simpa using tendsto_const_nhds.sub (h2.smul_const (iv n))
  obtain ⟨y, hy, hy1⟩ := ((h1.eventually ((tubeO n).mem_nhds hζ)).and (eventually_ge_atTop 1)).exists
  have h3 : up (ζ - (((y ^ 2)⁻¹ : ℝ) : ℂ) • iv n) y = ζ := sub_add_cancel _ _
  have h4 := h p hp (ζ - (((y ^ 2)⁻¹ : ℝ) : ℂ) • iv n) (StrictMono.monotone hy) (by
    refine (norm_sub_le _ _).trans (add_le_add hζR ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul (inv_le_one_of_one_le₀ (one_le_pow₀ hy1)) iv_norm (norm_nonneg _) zero_le_one).trans
      (by rw [one_mul])) y hy1
  rwa [h3] at h4

lemma tube_convex (n : ℕ) : Convex ℝ (Hierarchy.orderedTube n) := by
  intro a ha b hb s t hs ht hst i j hij
  have h1 : (a i).im < (a j).im := ha hij
  have h2 : (b i).im < (b j).im := hb hij
  change ((s • a + t • b) i).im < ((s • a + t • b) j).im
  simp only [Pi.add_apply, Pi.smul_apply, Complex.add_im, Complex.smul_im, smul_eq_mul]
  rcases hs.eq_or_lt with h | h
  · have : t = 1 := by linarith
    subst this; subst h; linarith
  · nlinarith [mul_lt_mul_of_pos_left h1 h, mul_le_mul_of_nonneg_left h2.le ht]

/-- Smeared continuations are Lipschitz up to the edge. -/
lemma lip (hG : Geo tl Tv) (hA : Ok A) {F : ℝ × E → ℂ} (hF : Cls F) {R : ℝ} (hR : 0 ≤ R) : ∃ L, 0 ≤ L ∧
    ∀ p ∈ Icc (-1 : ℝ) 1, ∀ ζ ∈ Hierarchy.orderedTube n, ‖ζ‖ ≤ R → ∀ ξ ∈ Hierarchy.orderedTube n, ‖ξ‖ ≤ R →
      ‖Sm tl A ξ F p - Sm tl A ζ F p‖ ≤ L * ‖ξ - ζ‖ := by
  choose L hL0 hL using fun i => bdd hG hA (hF.dT (Tv := Tv) i) hR
  refine ⟨∑ i, L i, Finset.sum_nonneg fun i _ => hL0 i, fun p hp ζ hζ hζR ξ hξ hξR => ?_⟩
  have hp2 : p ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have e : ∀ r : ℝ, ζ + (r : ℂ) • (ξ - ζ) = (1 - r) • ζ + r • ξ := fun r => by
    ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Complex.real_smul]
    push_cast; ring
  have hm : ∀ r ∈ Icc (0 : ℝ) 1, ζ + (r : ℂ) • (ξ - ζ) ∈ Hierarchy.orderedTube n := fun r hr => by
    rw [e]; exact tube_convex n hζ hξ (by linarith [hr.2]) hr.1 (by ring)
  have hn : ∀ r ∈ Icc (0 : ℝ) 1, ‖ζ + (r : ℂ) • (ξ - ζ)‖ ≤ R := fun r hr => by
    have h1 := convex_closedBall (0 : Fin n → ℂ) R (by simpa using hζR) (by simpa using hξR)
      (show 0 ≤ 1 - r by linarith [hr.2]) hr.1 (by ring)
    rw [e]; simpa using h1
  have key := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r : ℝ => Sm tl A (ζ + (r : ℂ) • (ξ - ζ)) F p) (C := (∑ i, L i) * ‖ξ - ζ‖)
    (fun r hr => ((Sm_deriv hG hA hF hp2 ζ (ξ - ζ) (hm r hr)).comp_ofReal).hasDerivWithinAt)
    (fun r hr => by
      rw [norm_neg, Finset.sum_mul]
      refine norm_sum_le_of_le _ fun i _ => ?_
      rw [norm_mul, mul_comm]
      exact mul_le_mul (hL i p hp _ (hm r hr) (hn r hr)) (norm_le_pi_norm _ i) (norm_nonneg _) (hL0 i))
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  simpa using key

/-- A Lipschitz function has limits at the closure. -/
lemma lim_of_lip {V : Type*} [NormedAddCommGroup V] {D : Set V} {f : V → ℂ} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ x ∈ D, ∀ y ∈ D, ‖f y - f x‖ ≤ L * ‖y - x‖) {x0 : V} (hx : x0 ∈ closure D) :
    ∃ m, ∀ x ∈ D, ‖f x - m‖ ≤ L * ‖x - x0‖ := by
  obtain ⟨u, hu, hu0⟩ := mem_closure_iff_seq_limit.1 hx
  have h1 : CauchySeq fun k => f (u k) := by
    have h2 := hu0.cauchySeq
    rw [Metric.cauchySeq_iff] at h2 ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := h2 (ε / (L + 1)) (by positivity)
    refine ⟨N, fun k hk m hm => ?_⟩
    have h3 := hN k hk m hm
    rw [dist_eq_norm] at h3 ⊢
    rw [lt_div_iff₀ (by positivity)] at h3
    have := h _ (hu m) _ (hu k)
    nlinarith [norm_nonneg (u k - u m)]
  obtain ⟨m, hm⟩ := cauchySeq_tendsto_of_complete h1
  refine ⟨m, fun x hx => ?_⟩
  exact le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub hm).norm ((tendsto_const_nhds.sub hu0).norm.const_mul L)
    fun k => h _ (hu k) _ hx

/-- Edge values of smeared continuations. -/
lemma edge (hG : Geo tl Tv) (hA : Ok A) {F : ℝ × E → ℂ} (hF : Cls F) {R : ℝ} (hR : 0 ≤ R) : ∃ L, 0 ≤ L ∧
    ∀ p ∈ Icc (-1 : ℝ) 1, ∀ ζ0 ∈ closure (Hierarchy.orderedTube n), ‖ζ0‖ < R → ∃ m,
      ∀ ζ ∈ Hierarchy.orderedTube n, ‖ζ‖ ≤ R → ‖Sm tl A ζ F p - m‖ ≤ L * ‖ζ - ζ0‖ := by
  obtain ⟨L, h0, h⟩ := lip hG hA hF hR
  refine ⟨L, h0, fun p hp ζ0 h1 h2 => ?_⟩
  obtain ⟨m, hm⟩ := lim_of_lip (D := Hierarchy.orderedTube n ∩ {ζ | ‖ζ‖ ≤ R}) (f := fun ζ => Sm tl A ζ F p) h0
    (fun x hx y hy => h p hp x hx.1 hx.2 y hy.1 hy.2) (x0 := ζ0) (by
      rw [mem_closure_iff_nhds]
      intro t ht
      obtain ⟨z, ⟨hz1, hz2⟩, hz3⟩ := mem_closure_iff_nhds.1 h1 (t ∩ {ζ | ‖ζ‖ < R})
        (inter_mem ht ((isOpen_lt continuous_norm continuous_const).mem_nhds h2))
      exact ⟨z, hz1, hz3, show ‖z‖ ≤ R from le_of_lt hz2⟩)
  exact ⟨m, fun ζ h3 h4 => hm ζ ⟨h3, h4⟩⟩

end Bounds

section Rotation
open scoped ContDiff
variable {n : ℕ} {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {tl : E →L[ℝ] (Fin n → ℂ) × S} {Tv : Fin n → E}

/-- Coordinates in the plane of the time and one space direction. -/
structure Rot (tl : E →L[ℝ] (Fin n → ℂ) × S) (Tv : Fin n → E) (t u : Fin n → E →L[ℝ] ℝ) (Ev : Fin n → E)
    (e : Fin n → S) : Prop where
  ht : ∀ x i, (tl x).1 i = (t i x : ℂ)
  tT : ∀ i j, t i (Tv j) = if i = j then 1 else 0
  tE : ∀ i j, t i (Ev j) = 0
  uT : ∀ i j, u i (Tv j) = 0
  uE : ∀ i j, u i (Ev j) = if i = j then 1 else 0
  Ev : ∀ i, tl (Ev i) = (0, e i)

variable {t u : Fin n → E →L[ℝ] ℝ} {Ev : Fin n → E} {e : Fin n → S}

/-- The simultaneous boost. -/
def bo (Tv : Fin n → E) (t u : Fin n → E →L[ℝ] ℝ) (Ev : Fin n → E) (χ : ℝ) (x : E) : E :=
  x + ∑ i, (((Real.cosh χ - 1) * t i x + Real.sinh χ * u i x) • Tv i +
    ((Real.cosh χ - 1) * u i x + Real.sinh χ * t i x) • Ev i)

lemma bo_t (hR : Rot tl Tv t u Ev e) (χ : ℝ) (x : E) (i : Fin n) :
    t i (bo Tv t u Ev χ x) = Real.cosh χ * t i x + Real.sinh χ * u i x := by
  simp only [bo, map_add, map_sum, map_smul, hR.tT, hR.tE, smul_eq_mul, mul_ite, mul_one, mul_zero, add_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

lemma bo_u (hR : Rot tl Tv t u Ev e) (χ : ℝ) (x : E) (i : Fin n) :
    u i (bo Tv t u Ev χ x) = Real.cosh χ * u i x + Real.sinh χ * t i x := by
  simp only [bo, map_add, map_sum, map_smul, hR.uT, hR.uE, smul_eq_mul, mul_ite, mul_one, mul_zero, zero_add,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

lemma bo_inv (hR : Rot tl Tv t u Ev e) (χ : ℝ) (x : E) : bo Tv t u Ev χ (bo Tv t u Ev (-χ) x) = x := by
  have h := Real.cosh_sq χ
  rw [bo]
  simp only [bo_t hR, bo_u hR, Real.cosh_neg, Real.sinh_neg]
  rw [bo, add_assoc, ← Finset.sum_add_distrib]
  refine (congrArg _ (Finset.sum_eq_zero fun i _ => ?_)).trans (add_zero x)
  simp only [Real.cosh_neg, Real.sinh_neg]
  have h1 : ∀ a b c d : ℝ, a + c = 0 → b + d = 0 → a • Tv i + b • Ev i + (c • Tv i + d • Ev i) = 0 := by
    intro a b c d h1 h2
    rw [add_add_add_comm, ← add_smul, ← add_smul, h1, h2, zero_smul, zero_smul, add_zero]
  exact h1 _ _ _ _ (by linear_combination (t i x) * h) (by linear_combination (u i x) * h)

lemma bo_smooth : ContDiff ℝ ∞ fun q : ℝ × E => bo Tv t u Ev q.1 q.2 := by
  unfold bo
  have hc : ContDiff ℝ ∞ fun q : ℝ × E => Real.cosh q.1 := Real.contDiff_cosh.comp contDiff_fst
  have hs : ContDiff ℝ ∞ fun q : ℝ × E => Real.sinh q.1 := Real.contDiff_sinh.comp contDiff_fst
  have ht : ∀ i, ContDiff ℝ ∞ fun q : ℝ × E => t i q.2 := fun i => (t i).contDiff.comp contDiff_snd
  have hu : ∀ i, ContDiff ℝ ∞ fun q : ℝ × E => u i q.2 := fun i => (u i).contDiff.comp contDiff_snd
  exact contDiff_snd.add (ContDiff.sum fun i _ =>
    ((((hc.sub contDiff_const).mul (ht i)).add (hs.mul (hu i))).smul contDiff_const).add
      ((((hc.sub contDiff_const).mul (hu i)).add (hs.mul (ht i))).smul contDiff_const))

/-- The boosted tests. -/
def fam (Tv : Fin n → E) (t u : Fin n → E →L[ℝ] ℝ) (Ev : Fin n → E) (f : E → ℂ) : ℝ × E → ℂ :=
  fun q => f (bo Tv t u Ev (-q.1) q.2)

lemma fam_cls (hR : Rot tl Tv t u Ev e) {f : E → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Cls (fam Tv t u Ev f) := by
  refine ⟨hf.comp (bo_smooth.comp (contDiff_fst.neg.prodMk contDiff_snd)),
    (fun q : ℝ × E => bo Tv t u Ev q.1 q.2) '' (Icc (-2) 2 ×ˢ tsupport f),
    (isCompact_Icc.prod hc).image bo_smooth.continuous, fun p hp x hx => ?_⟩
  by_contra h
  exact hx ⟨(p, bo Tv t u Ev (-p) x), ⟨⟨hp.1.le, hp.2.le⟩, subset_tsupport _ h⟩, bo_inv hR p x⟩

/-- The generator on tests. -/
def gN (Tv : Fin n → E) (t u : Fin n → E →L[ℝ] ℝ) (Ev : Fin n → E) (f : E → ℂ) (x : E) : ℂ :=
  -∑ i, ((u i x : ℂ) * fderiv ℝ f x (Tv i) + (t i x : ℂ) * fderiv ℝ f x (Ev i))

lemma bo_zero (x : E) : bo Tv t u Ev 0 x = x := by simp [bo]

lemma fam_dP {f : E → ℂ} (hf : ContDiff ℝ ∞ f) (x : E) :
    dP (fam Tv t u Ev f) (0, x) = gN Tv t u Ev f x := by
  have h1 : HasDerivAt (fun p : ℝ => bo Tv t u Ev (-p) x)
      (∑ i, ((-u i x) • Tv i + (-t i x) • Ev i)) 0 := by
    unfold bo
    refine (HasDerivAt.fun_sum fun i _ => ?_).const_add x
    have hc : HasDerivAt (fun p : ℝ => Real.cosh (-p)) 0 0 := by
      exact ((Real.hasDerivAt_cosh (-0)).comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).congr_deriv (by simp)
    have hs : HasDerivAt (fun p : ℝ => Real.sinh (-p)) (-1) 0 := by
      exact ((Real.hasDerivAt_sinh (-0)).comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).congr_deriv (by simp)
    refine HasDerivAt.add (HasDerivAt.smul_const ?_ _) (HasDerivAt.smul_const ?_ _)
    · exact (((hc.sub_const 1).mul_const (t i x)).add (hs.mul_const (u i x))).congr_deriv (by ring)
    · exact (((hc.sub_const 1).mul_const (u i x)).add (hs.mul_const (t i x))).congr_deriv (by ring)
  have hF : ContDiff ℝ ∞ (fam Tv t u Ev f) := hf.comp (bo_smooth.comp (contDiff_fst.neg.prodMk contDiff_snd))
  have h2 : HasDerivAt (fun p : ℝ => (p, x)) (1, 0) 0 := (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x)
  have h3 := (hF.differentiable (by simp) (0, x)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
  have h5 : HasFDerivAt f (fderiv ℝ f x) (bo Tv t u Ev (-0) x) := by
    rw [neg_zero, bo_zero]; exact (hf.differentiable (by simp) x).hasFDerivAt
  have h4 := h5.comp_hasDerivAt (0 : ℝ) h1
  refine (h3.unique h4).trans ?_
  simp only [map_sum, map_add, map_smul, Complex.real_smul, gN, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast; ring

/-- A quadratic error from a bounded second derivative. -/
lemma quad {Φ Φ1 Φ2 : ℝ → ℂ} {L : ℝ} (h1 : ∀ p ∈ Icc (-1 : ℝ) 1, HasDerivAt Φ (Φ1 p) p)
    (h2 : ∀ p ∈ Icc (-1 : ℝ) 1, HasDerivAt Φ1 (Φ2 p) p) (h3 : ∀ p ∈ Icc (-1 : ℝ) 1, ‖Φ2 p‖ ≤ L) {p : ℝ}
    (hp : p ∈ Icc (-1 : ℝ) 1) : ‖Φ p - Φ 0 - p * Φ1 0‖ ≤ L * |p| ^ 2 := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have hL : 0 ≤ L := (norm_nonneg _).trans (h3 0 h0)
  let D : Set ℝ := {r | |r| ≤ |p|}
  have hD : Convex ℝ D := by
    have : D = closedBall 0 |p| := by ext; simp [D]
    rw [this]; exact convex_closedBall _ _
  have hD1 : D ⊆ Icc (-1) 1 := fun r hr => abs_le.1 (le_trans hr (abs_le.2 hp))
  have h4 : ∀ r ∈ D, ‖Φ1 r - Φ1 0‖ ≤ L * |p| := fun r hr => by
    have := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun q hq => (h2 q hq).hasDerivWithinAt) h3 h0 (hD1 hr)
    rw [sub_zero, Real.norm_eq_abs] at this
    exact this.trans (mul_le_mul_of_nonneg_left hr hL)
  have h5 := hD.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun r => Φ r - r * Φ1 0)
    (f' := fun r => Φ1 r - Φ1 0) (C := L * |p|) (fun r hr => by
      have h6 : HasDerivAt (fun r : ℝ => (r : ℂ) * Φ1 0) (Φ1 0) r := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const (Φ1 0)
      exact ((h1 r (hD1 hr)).sub h6).hasDerivWithinAt) h4 (show (0 : ℝ) ∈ D by simp [D]) (show p ∈ D from le_refl |p|)
  rw [sub_zero, Real.norm_eq_abs] at h5
  calc _ = ‖Φ p - p * Φ1 0 - (Φ 0 - ((0 : ℝ) : ℂ) * Φ1 0)‖ := by congr 1; push_cast; ring
    _ ≤ _ := h5
    _ = _ := by ring

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- Values at the corner of the tube depend smoothly on the parameter. -/
lemma corner (hG : Geo tl Tv) {A : (Fin n → ℂ) × S → ℂ} (hA : Ok A) {F : ℝ × E → ℂ} (hF : Cls F)
    {η : ℝ → Fin n → ℂ} (hη : ∀ᶠ r in 𝓝[>] (0 : ℝ), η r ∈ Hierarchy.orderedTube n)
    (hη0 : Tendsto η (𝓝[>] 0) (𝓝 0)) {v : ℝ → ℂ}
    (hv : ∀ χ ∈ Icc (-1 : ℝ) 1, Tendsto (fun r => Sm tl A (η r) F χ) (𝓝[>] 0) (𝓝 (v χ))) :
    ∃ v', Tendsto (fun r => Sm tl A (η r) (dP F) 0) (𝓝[>] 0) (𝓝 v') ∧ HasDerivAt v v' 0 := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have hcl : (0 : Fin n → ℂ) ∈ closure (Hierarchy.orderedTube n) := mem_closure_of_tendsto hη0 hη
  obtain ⟨L1, hL1, h1⟩ := edge hG hA hF.dP (R := 1) zero_le_one
  obtain ⟨v', hv'⟩ := h1 0 h0 0 hcl (by simp)
  obtain ⟨L, hL, h2⟩ := bdd hG hA hF.dP.dP (R := 1) zero_le_one
  have hn : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖η r‖ ≤ 1 := by
    have := hη0.norm; rw [norm_zero] at this
    exact this.eventually (ge_mem_nhds zero_lt_one)
  have t1 : Tendsto (fun r => Sm tl A (η r) (dP F) 0) (𝓝[>] 0) (𝓝 v') := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h3 : Tendsto (fun r => L1 * ‖η r - 0‖) (𝓝[>] 0) (𝓝 0) := by
      have := ((hη0.sub_const 0).norm).const_mul L1
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h3
    filter_upwards [hη, hn] with r a b using hv' _ a b
  refine ⟨v', t1, ?_⟩
  have key : ∀ χ ∈ Icc (-1 : ℝ) 1, ‖v χ - v 0 - χ * v'‖ ≤ L * |χ| ^ 2 := fun χ hχ => by
    refine le_of_tendsto (((hv χ hχ).sub (hv 0 h0)).sub (t1.const_mul (χ : ℂ))).norm ?_
    filter_upwards [hη, hn] with r a b
    have m2 : ∀ p ∈ Icc (-1 : ℝ) 1, p ∈ Ioo (-2 : ℝ) 2 := fun p hp => ⟨by linarith [hp.1], by linarith [hp.2]⟩
    exact quad (fun p hp => Sm_param hG hA hF (m2 p hp) a) (fun p hp => Sm_param hG hA hF.dP (m2 p hp) a)
      (fun p hp => h2 p hp _ a b) hχ
  rw [hasDerivAt_iff_isLittleO]
  have h4 : (fun χ : ℝ => v χ - v 0 - (χ - 0) • v') =O[𝓝 0] fun χ : ℝ => χ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound L ?_
    filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)] with χ hχ
    rw [sub_zero, Complex.real_smul, norm_pow, Real.norm_eq_abs]
    exact key χ hχ
  refine h4.trans_isLittleO ?_
  simpa using Asymptotics.isLittleO_pow_id (𝕜 := ℝ) (n := 2) (by norm_num)

/-- Infinitesimal covariance at the corner. -/
lemma inf_inv (hG : Geo tl Tv) {J : Type*} [Fintype J] [DecidableEq J] {A : J → (Fin n → ℂ) × S → ℂ}
    (hA : ∀ b, Ok (A b)) {F : ℝ × E → ℂ} (hF : Cls F)
    {η : ℝ → Fin n → ℂ} (hη : ∀ᶠ r in 𝓝[>] (0 : ℝ), η r ∈ Hierarchy.orderedTube n)
    (hη0 : Tendsto η (𝓝[>] 0) (𝓝 0)) {v : J → ℝ → ℂ}
    (hv : ∀ b, ∀ χ ∈ Icc (-1 : ℝ) 1, Tendsto (fun r => Sm tl (A b) (η r) F χ) (𝓝[>] 0) (𝓝 (v b χ)))
    {M : ℝ → J → ℂ} {K : J → ℂ} (hM : ∀ b, HasDerivAt (fun χ => M χ b) (K b) 0) (a : J)
    (hM0 : ∀ b, M 0 b = if b = a then 1 else 0) (hc : ∀ χ ∈ Icc (-1 : ℝ) 1, v a 0 = ∑ b, M χ b * v b χ) :
    Tendsto (fun r => ∑ b, K b * Sm tl (A b) (η r) F 0 + Sm tl (A a) (η r) (dP F) 0) (𝓝[>] 0) (𝓝 0) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  choose v' hv1 hv2 using fun b => corner hG (hA b) hF hη hη0 (hv b)
  have h1 : HasDerivAt (fun χ => ∑ b, M χ b * v b χ) (∑ b, (K b * v b 0 + M 0 b * v' b)) 0 :=
    HasDerivAt.fun_sum fun b _ => (hM b).mul (hv2 b)
  have h2 : HasDerivAt (fun χ => ∑ b, M χ b * v b χ) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ) (v a 0)).congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)] with χ hχ
    exact (hc χ hχ).symm
  have h3 := h1.unique h2
  rw [Finset.sum_add_distrib] at h3
  simp only [hM0, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h3
  rw [← h3]
  exact (tendsto_finsetSum _ fun b _ => (hv b 0 h0).const_mul (K b)).add (hv1 a)

end Rotation

section Pde
open scoped ContDiff
variable {n : ℕ} {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {tl : E →L[ℝ] (Fin n → ℂ) × S} {Tv : Fin n → E}
variable {t u : Fin n → E →L[ℝ] ℝ} {Ev : Fin n → E} {e : Fin n → S}

/-- A single test as a constant family. -/
def cst (f : E → ℂ) : ℝ × E → ℂ := fun q => f q.2

lemma cst_cls {f : E → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : Cls (cst f) :=
  ⟨hf.comp contDiff_snd, tsupport f, hc, fun _ _ x hx => image_eq_zero_of_notMem_tsupport (f := f) (x := x) hx⟩

/-- Smooth tests of compact support. -/
structure Tst (f : E → ℂ) : Prop where
  sm : ContDiff ℝ ∞ f
  cs : HasCompactSupport f

lemma Tst.cls {f : E → ℂ} (h : Tst f) : Cls (cst f) := cst_cls h.sm h.cs
lemma Tst.der {f : E → ℂ} (h : Tst f) (v : E) : Tst fun x => fderiv ℝ f x v :=
  ⟨(h.sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, h.cs.fderiv_apply ℝ v⟩
lemma Tst.mul {f : E → ℂ} (h : Tst f) (m : E →L[ℝ] ℝ) : Tst fun x => (m x : ℂ) * f x :=
  ⟨(Complex.ofRealCLM.contDiff.comp m.contDiff).mul h.sm, h.cs.mul_left⟩
lemma Tst.add {f g : E → ℂ} (h : Tst f) (h' : Tst g) : Tst fun x => f x + g x := ⟨h.sm.add h'.sm, h.cs.add h'.cs⟩
lemma Tst.zero : Tst fun _ : E => (0 : ℂ) := ⟨contDiff_const, HasCompactSupport.zero⟩
lemma Tst.sum {ι : Type*} (s : Finset ι) {f : ι → E → ℂ} (h : ∀ i, Tst (f i)) : Tst fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Tst.zero
  | insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih
lemma Tst.smul {f : E → ℂ} (h : Tst f) (c : ℂ) : Tst fun x => c * f x := ⟨contDiff_const.mul h.sm, h.cs.mul_left⟩
lemma Tst.gen {f : E → ℂ} (h : Tst f) : Tst (gN Tv t u Ev f) := by
  have h1 := (Tst.sum Finset.univ fun i => ((h.der (Tv i)).mul (u i)).add ((h.der (Ev i)).mul (t i))).smul (-1)
  have e : (gN Tv t u Ev f) = fun x => (-1 : ℂ) * ∑ i, ((u i x : ℂ) * fderiv ℝ f x (Tv i) + (t i x : ℂ) * fderiv ℝ f x (Ev i)) :=
    funext fun x => by rw [gN, neg_one_mul]
  rw [e]; exact h1
lemma Tst.shift {f : E → ℂ} (h : Tst f) (y : E) : Tst fun x => f (x - y) :=
  ⟨h.sm.comp (contDiff_id.sub contDiff_const), by
    have h1 := h.cs.comp_homeomorph (Homeomorph.addRight (-y))
    have e : (fun x => f (x - y)) = f ∘ (Homeomorph.addRight (-y)) := funext fun x => by simp [sub_eq_add_neg]
    rw [e]; exact h1⟩

/-- The shifted generator. -/
lemma gN_shift (hR : Rot tl Tv t u Ev e) (f : E → ℂ) (h : Fin n → ℝ) (s : ℝ) (x : E) :
    gN Tv t u Ev f (x - s • ∑ i, h i • Tv i) = gN Tv t u Ev (fun x => f (x - s • ∑ i, h i • Tv i)) x +
      ∑ i, (s * h i : ℂ) * fderiv ℝ (fun x => f (x - s • ∑ i, h i • Tv i)) x (Ev i) := by
  have ht : ∀ i, t i (∑ i, h i • Tv i) = h i := fun i => by simp [hR.tT]
  have hu : ∀ i, u i (∑ i, h i • Tv i) = 0 := fun i => by simp [hR.uT]
  simp only [gN, fderiv_comp_sub, map_sub, map_smul, ht, hu, smul_eq_mul, mul_zero, sub_zero]
  rw [← sub_eq_iff_eq_add', sub_neg_eq_add, neg_add_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast; ring

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
variable {A : (Fin n → ℂ) × S → ℂ}

lemma Sm_int (hG : Geo tl Tv) (hA : Ok A) {ζ : Fin n → ℂ} (h : ζ ∈ Hierarchy.orderedTube n) {f : E → ℂ}
    (hf : Tst f) : Integrable fun x => A (tl x + tm ζ) * f x :=
  ((gcont hG hA h).mul hf.sm.continuous).integrable_of_hasCompactSupport hf.cs.mul_left

lemma Sm_add (hG : Geo tl Tv) (hA : Ok A) {ζ : Fin n → ℂ} (h : ζ ∈ Hierarchy.orderedTube n) {f g : E → ℂ}
    (hf : Tst f) (hg : Tst g) : Sm tl A ζ (cst fun x => f x + g x) 0 = Sm tl A ζ (cst f) 0 + Sm tl A ζ (cst g) 0 := by
  unfold Sm cst
  rw [← integral_add (Sm_int hG hA h hf) (Sm_int hG hA h hg)]
  exact integral_congr_ae (Eventually.of_forall fun x => mul_add _ _ _)

lemma Sm_smul (ζ : Fin n → ℂ) (c : ℂ) (f : E → ℂ) :
    Sm tl A ζ (cst fun x => c * f x) 0 = c * Sm tl A ζ (cst f) 0 := by
  unfold Sm cst
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => mul_left_comm _ _ _)

lemma Sm_sum (hG : Geo tl Tv) (hA : Ok A) {ζ : Fin n → ℂ} (h : ζ ∈ Hierarchy.orderedTube n) {ι : Type*} (s : Finset ι)
    {f : ι → E → ℂ} (hf : ∀ i, Tst (f i)) :
    Sm tl A ζ (cst fun x => ∑ i ∈ s, f i x) 0 = ∑ i ∈ s, Sm tl A ζ (cst (f i)) 0 := by
  unfold Sm cst
  rw [← integral_finsetSum _ fun i _ => Sm_int hG hA h (hf i)]
  exact integral_congr_ae (Eventually.of_forall fun x => Finset.mul_sum _ _ _)

/-- A real shift of the times moves the test. -/
lemma Sm_shift (ζ κ : Fin n → ℂ) (H : E) (hH : tl H = tm κ) (s : ℝ) (f : E → ℂ) :
    Sm tl A (ζ + (s : ℂ) • κ) (cst f) 0 = Sm tl A ζ (cst fun x => f (x - s • H)) 0 := by
  unfold Sm cst
  rw [← integral_add_right_eq_self (fun x => A (tl x + tm ζ) * f (x - s • H)) (s • H)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have h1 : tl (x + s • H) + tm ζ = tl x + tm (ζ + (s : ℂ) • κ) := by
    rw [map_add, map_smul, hH, tm_add, add_assoc]
    congr 1
    rw [add_comm]
    congr 1
    refine Prod.ext (funext fun i => ?_) (smul_zero s)
    exact Complex.real_smul
  simp only [h1, add_sub_cancel_right]

/-- Limits at real points of a line of times. -/
lemma edgeT (hG : Geo tl Tv) (hA : Ok A) {F : ℝ × E → ℂ} (hF : Cls F) {h : Fin n → ℝ} (hh : StrictMono h) (s : ℂ)
    (hs : s.im = 0) : ∃ m, Tendsto (fun w : ℂ => Sm tl A (w • fun i => (h i : ℂ)) F 0) (𝓝[{w | 0 < w.im}] s) (𝓝 m) := by
  let κ : Fin n → ℂ := fun i => (h i : ℂ)
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have hm : ∀ w : ℂ, 0 < w.im → w • κ ∈ Hierarchy.orderedTube n := fun w hw i j hij => by
    change (w * (h i : ℂ)).im < (w * (h j : ℂ)).im
    rw [Complex.im_mul_ofReal, Complex.im_mul_ofReal]
    exact mul_lt_mul_of_pos_left (hh hij) hw
  have hc : Tendsto (fun w : ℂ => w • κ) (𝓝[{w | 0 < w.im}] s) (𝓝 (s • κ)) :=
    ((continuous_id.smul continuous_const).tendsto s).mono_left nhdsWithin_le_nhds
  have hne : (𝓝[{w : ℂ | 0 < w.im}] s).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, Complex.closure_setOf_lt_im]
    exact hs.ge
  have hu : ∀ᶠ w in 𝓝[{w : ℂ | 0 < w.im}] s, w • κ ∈ Hierarchy.orderedTube n := by
    filter_upwards [self_mem_nhdsWithin] with w hw using hm w hw
  obtain ⟨L, hL, h1⟩ := edge hG hA hF (R := ‖s • κ‖ + 1) (by positivity)
  obtain ⟨m, h2⟩ := h1 0 h0 (s • κ) (mem_closure_of_tendsto hc hu) (by linarith)
  refine ⟨m, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h3 : Tendsto (fun w : ℂ => L * ‖w • κ - s • κ‖) (𝓝[{w | 0 < w.im}] s) (𝓝 0) := by
    simpa using ((hc.sub_const (s • κ)).norm).const_mul L
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h3
  filter_upwards [hu, hc.norm.eventually (ge_mem_nhds (show ‖s • κ‖ < ‖s • κ‖ + 1 by linarith))] with w a b
  exact h2 _ a b

/-- Imaginary times. -/
def ih (h : Fin n → ℝ) : Fin n → ℂ := fun i => (h i : ℂ) * Complex.I

lemma ih_mem {h : Fin n → ℝ} (hh : StrictMono h) : ih h ∈ Hierarchy.orderedTube n := by
  change StrictMono fun i => ((h i : ℂ) * Complex.I).im
  simpa using hh

/-- The residual of the infinitesimal covariance. -/
def res (tl : E →L[ℝ] (Fin n → ℂ) × S) (Tv : Fin n → E) (t u : Fin n → E →L[ℝ] ℝ) (Ev : Fin n → E)
    {J : Type*} [Fintype J] (A : J → (Fin n → ℂ) × S → ℂ) (K : J → ℂ) (a : J) (h : Fin n → ℝ) (x : E) : ℂ :=
  ∑ b, K b * A b (tl x + tm (ih h)) +
    ∑ i, ((u i x : ℂ) * fderiv ℝ (A a) (tl x + tm (ih h)) (tl (Tv i)) +
      ((t i x : ℂ) + (h i : ℂ) * Complex.I) * fderiv ℝ (A a) (tl x + tm (ih h)) (tl (Ev i)))

/-- The smeared residual. -/
lemma res_int (hG : Geo tl Tv) (hR : Rot tl Tv t u Ev e) {J : Type*} [Fintype J] {A : J → (Fin n → ℂ) × S → ℂ}
    (hA : ∀ b, Ok (A b)) (K : J → ℂ) (a : J) {h : Fin n → ℝ} (hh : StrictMono h) {f : E → ℂ} (hf : Tst f) :
    ∫ x, res tl Tv t u Ev A K a h x * f x = ∑ b, K b * Sm tl (A b) (ih h) (cst f) 0 +
      Sm tl (A a) (ih h) (cst (gN Tv t u Ev f)) 0 -
        ∑ i, (h i * Complex.I) * Sm tl (A a) (ih h) (cst fun x => fderiv ℝ f x (Ev i)) 0 := by
  have hm := ih_mem hh
  have hd : ∀ v, Continuous fun x => fderiv ℝ (A a) (tl x + tm (ih h)) v := fun v => by
    rw [← continuousOn_univ]
    exact (dcont (hA a) v).comp (f := fun x => tl x + tm (ih h)) (by fun_prop) fun x _ => tl_mem hG hm x
  have hi : ∀ v (g : E → ℂ), Tst g → Integrable fun x => fderiv ℝ (A a) (tl x + tm (ih h)) v * g x := fun v g hg =>
    ((hd v).mul hg.sm.continuous).integrable_of_hasCompactSupport hg.cs.mul_left
  have p1 : ∀ i, ∫ x, fderiv ℝ (A a) (tl x + tm (ih h)) (tl (Tv i)) * ((u i x : ℂ) * f x) =
      -∫ x, A a (tl x + tm (ih h)) * ((u i x : ℂ) * fderiv ℝ f x (Tv i)) := fun i =>
    parts hG (hA a) hm (Tv i) (u i).contDiff (fun x => by rw [(u i).fderiv, hR.uT]) hf.sm hf.cs
  have p2 : ∀ i, ∫ x, fderiv ℝ (A a) (tl x + tm (ih h)) (tl (Ev i)) * ((t i x : ℂ) * f x) =
      -∫ x, A a (tl x + tm (ih h)) * ((t i x : ℂ) * fderiv ℝ f x (Ev i)) := fun i =>
    parts hG (hA a) hm (Ev i) (t i).contDiff (fun x => by rw [(t i).fderiv, hR.tE]) hf.sm hf.cs
  have p3 : ∀ i, ∫ x, fderiv ℝ (A a) (tl x + tm (ih h)) (tl (Ev i)) * f x =
      -∫ x, A a (tl x + tm (ih h)) * fderiv ℝ f x (Ev i) := fun i => by
    have := parts hG (hA a) hm (Ev i) (m := fun _ => 1) contDiff_const (fun x => by simp) hf.sm hf.cs
    simpa using this
  have e1 : ∀ x, res tl Tv t u Ev A K a h x * f x = ∑ b, K b * (A b (tl x + tm (ih h)) * f x) +
      ∑ i, (fderiv ℝ (A a) (tl x + tm (ih h)) (tl (Tv i)) * ((u i x : ℂ) * f x) +
        fderiv ℝ (A a) (tl x + tm (ih h)) (tl (Ev i)) * ((t i x : ℂ) * f x) +
          (h i * Complex.I) * (fderiv ℝ (A a) (tl x + tm (ih h)) (tl (Ev i)) * f x)) := fun x => by
    rw [res, add_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun b _ => by ring
    · exact Finset.sum_congr rfl fun b _ => by ring
  simp only [e1]
  have i1 := fun i => hi (tl (Tv i)) _ (hf.mul (u i))
  have i2 := fun i => hi (tl (Ev i)) _ (hf.mul (t i))
  have i3 := fun i => (hi (tl (Ev i)) _ hf).const_mul (h i * Complex.I)
  have i4 : ∀ i, Integrable fun x => fderiv ℝ (A a) (tl x + tm (ih h)) (tl (Tv i)) * ((u i x : ℂ) * f x) +
        fderiv ℝ (A a) (tl x + tm (ih h)) (tl (Ev i)) * ((t i x : ℂ) * f x) +
          (h i * Complex.I) * (fderiv ℝ (A a) (tl x + tm (ih h)) (tl (Ev i)) * f x) :=
    fun i => ((i1 i).add (i2 i)).add (i3 i)
  rw [integral_add (integrable_finsetSum _ fun b _ => (Sm_int hG (hA b) hm hf).const_mul _)
    (integrable_finsetSum _ fun i _ => i4 i),
    integral_finsetSum _ (fun b _ => (Sm_int hG (hA b) hm hf).const_mul _),
    integral_finsetSum _ (fun i _ => i4 i), add_sub_assoc]
  congr 1
  · exact Finset.sum_congr rfl fun b _ => integral_const_mul _ _
  · have q1 : ∀ i, Tst fun x => (u i x : ℂ) * fderiv ℝ f x (Tv i) + (t i x : ℂ) * fderiv ℝ f x (Ev i) :=
      fun i => ((hf.der (Tv i)).mul (u i)).add ((hf.der (Ev i)).mul (t i))
    have q2 : Sm tl (A a) (ih h) (cst (gN Tv t u Ev f)) 0 = ∑ i, -((∫ x, A a (tl x + tm (ih h)) *
        ((u i x : ℂ) * fderiv ℝ f x (Tv i))) + ∫ x, A a (tl x + tm (ih h)) * ((t i x : ℂ) * fderiv ℝ f x (Ev i))) := by
      have e2 : gN Tv t u Ev f = fun x => (-1 : ℂ) * ∑ i, ((u i x : ℂ) * fderiv ℝ f x (Tv i) + (t i x : ℂ) * fderiv ℝ f x (Ev i)) :=
        funext fun x => by rw [gN, neg_one_mul]
      rw [e2, Sm_smul, Sm_sum hG (hA a) hm _ q1, neg_one_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Sm_add hG (hA a) hm ((hf.der (Tv i)).mul (u i)) ((hf.der (Ev i)).mul (t i))]
      rfl
    rw [q2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have a1 := integral_add ((i1 i).add (i2 i)) (i3 i)
    have a2 := integral_add (i1 i) (i2 i)
    refine a1.trans ?_
    have a3 : ∫ x, (h i * Complex.I) * (fderiv ℝ (A a) (tl x + tm (ih h)) (tl (Ev i)) * f x) =
      (h i * Complex.I) * -∫ x, A a (tl x + tm (ih h)) * fderiv ℝ f x (Ev i) := by
      rw [integral_const_mul, p3]
    refine (congrArg₂ (· + ·) a2 a3).trans ?_
    rw [p1, p2]
    change _ = _ - _ * ∫ x, A a (tl x + tm (ih h)) * fderiv ℝ f x (Ev i)
    ring

end Pde

section Points
variable {n : ℕ}

def tll (n : ℕ) : Points n →ₗ[ℝ] (Fin n → ℂ) × (Fin n → Space) where
  toFun x := (fun i => (YangMills.time (x.ofLp i) : ℂ), Hierarchy.spatialPoints x)
  map_add' x y := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · exact Complex.ofReal_add _ _
    · ext a; rfl
  map_smul' c x := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · exact (Complex.ofReal_mul _ _).trans (Complex.real_smul (x := c) (z := (YangMills.time (x.ofLp i) : ℂ))).symm
    · ext a; rfl

/-- Times and positions of a configuration. -/
def tl (n : ℕ) : Points n →L[ℝ] (Fin n → ℂ) × (Fin n → Space) := lc (tll n)

lemma tl_apply (x : Points n) : tl n x =
    (fun i => (YangMills.time (x.ofLp i) : ℂ), Hierarchy.spatialPoints x) := rfl

/-- Unit time vector in one slot. -/
def Tv (i : Fin n) : Points n := PiLp.single 2 i (EuclideanSpace.single timeAxis (1 : ℝ))

lemma tl_Tv (i : Fin n) : tl n (Tv i) = tm (Pi.single i 1) := by
  rw [tl_apply]
  unfold tm
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · by_cases h : j = i
    · subst h; simp [Tv, YangMills.time]
    · simp [Tv, YangMills.time, h]
  · ext a
    by_cases h : j = i
    · subst h
      simp [Tv, Hierarchy.spatialPoints, YangMills.spatial, (Fin.castSucc_lt_last a).ne]
    · simp [Tv, Hierarchy.spatialPoints, YangMills.spatial, h]

lemma geo (n : ℕ) : Geo (tl n) (Tv (n := n)) := ⟨fun x i => Complex.ofReal_im _, tl_Tv⟩

end Points

section Schw
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Pointwise continuity of all derivatives and local bounds give continuity in Schwartz space. -/
lemma schwartz_cont {F : ℝ → 𝓢(E, ℂ)} (hb : ∀ (k m : ℕ) (χ0 : ℝ), ∃ C, ∀ᶠ χ in 𝓝 χ0, ∀ x,
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ m (F χ) x‖ ≤ C)
    (hc : ∀ m : ℕ, Continuous fun q : ℝ × E => iteratedFDeriv ℝ m (F q.1) q.2) : Continuous F := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  refine continuous_iff_continuousAt.2 fun χ0 => ?_
  refine ((schwartz_withSeminorms ℂ E ℂ).tendsto_nhds _ _).2 fun ⟨k, m⟩ ε hε => ?_
  obtain ⟨C, hC⟩ := hb (k + 1) m χ0
  have hC0 : 0 ≤ C := by
    have := hC.self_of_nhds 0
    exact (by positivity : (0 : ℝ) ≤ _).trans this
  let R : ℝ := 4 * C / ε + 1
  have hR : 0 < R := by positivity
  have h1 : ∀ᶠ χ in 𝓝 χ0, ∀ x ∈ closedBall (0 : E) R,
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ m (F χ) x - iteratedFDeriv ℝ m (F χ0) x‖ < ε / 2 := by
    refine (isCompact_closedBall (0 : E) R).eventually_forall_of_forall_eventually fun x _ => ?_
    have h2 : Continuous fun q : ℝ × E => ‖q.2‖ ^ k * ‖iteratedFDeriv ℝ m (F q.1) q.2 - iteratedFDeriv ℝ m (F χ0) q.2‖ :=
      (continuous_snd.norm.pow k).mul (((hc m).sub ((hc m).comp (continuous_const.prodMk continuous_snd))).norm)
    have h3 := h2.tendsto (χ0, x)
    simp only [sub_self, norm_zero, mul_zero] at h3
    exact h3.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [h1, hC] with χ a b
  refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℂ k m _ (half_pos hε).le fun x => ?_) (half_lt_self hε)
  have e : iteratedFDeriv ℝ m (F χ - F χ0 : 𝓢(E, ℂ)) x = iteratedFDeriv ℝ m (F χ) x - iteratedFDeriv ℝ m (F χ0) x := by
    exact iteratedFDeriv_sub_apply (((F χ).smooth m).contDiffAt) (((F χ0).smooth m).contDiffAt)
  rw [e]
  by_cases hx : x ∈ closedBall (0 : E) R
  · exact (a x hx).le
  · have hx1 : R < ‖x‖ := by simpa using hx
    have hx0 : 0 < ‖x‖ := hR.trans hx1
    have h4 := b x
    have h5 := hC.self_of_nhds x
    have h6 : ‖x‖ ^ k * ‖iteratedFDeriv ℝ m (F χ) x - iteratedFDeriv ℝ m (F χ0) x‖ * ‖x‖ ≤ 2 * C := by
      have := norm_sub_le (iteratedFDeriv ℝ m (F χ) x) (iteratedFDeriv ℝ m (F χ0) x)
      calc _ ≤ ‖x‖ ^ k * (‖iteratedFDeriv ℝ m (F χ) x‖ + ‖iteratedFDeriv ℝ m (F χ0) x‖) * ‖x‖ := by gcongr
        _ = ‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ m (F χ) x‖ + ‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ m (F χ0) x‖ := by ring
        _ ≤ _ := by linarith
    have h7 : 2 * C ≤ ε / 2 * ‖x‖ := by
      have : 4 * C / ε ≤ ‖x‖ := by simp only [R] at hx1; linarith
      rw [div_le_iff₀ hε] at this
      linarith
    exact le_of_mul_le_mul_right (h6.trans h7) hx0

/-- Composition with a continuous family of linear changes of variables. -/
lemma linear_cont {F : ℝ → 𝓢(E, ℂ)} {f : 𝓢(E, ℂ)} {Lm Li : ℝ → E →L[ℝ] E} (hL : Continuous Lm) (hLi : Continuous Li)
    (hi : ∀ χ x, Li χ (Lm χ x) = x) (hF : ∀ χ x, F χ x = f (Lm χ x)) : Continuous F := by
  have e : ∀ (m : ℕ) (χ : ℝ) x, iteratedFDeriv ℝ m (F χ) x =
      (iteratedFDeriv ℝ m f (Lm χ x)).compContinuousLinearMap fun _ => Lm χ := fun m χ x => by
    have : (⇑(F χ) : E → ℂ) = f ∘ Lm χ := funext (hF χ)
    rw [this]
    exact (Lm χ).iteratedFDeriv_comp_right (f.smooth m) x le_rfl
  refine schwartz_cont (fun k m χ0 => ?_) fun m => ?_
  · obtain ⟨C, hC0, hC⟩ := f.decay k m
    let N := ‖Lm χ0‖ + 1
    let N' := ‖Li χ0‖ + 1
    refine ⟨N' ^ k * C * N ^ m, ?_⟩
    filter_upwards [hL.norm.continuousAt.eventually (ge_mem_nhds (show ‖Lm χ0‖ < N by simp [N])),
      hLi.norm.continuousAt.eventually (ge_mem_nhds (show ‖Li χ0‖ < N' by simp [N']))] with χ a b x
    have h1 : ‖x‖ ≤ N' * ‖Lm χ x‖ := by
      conv_lhs => rw [← hi χ x]
      exact ((Li χ).le_opNorm _).trans (mul_le_mul_of_nonneg_right b (norm_nonneg _))
    have h2 : ‖iteratedFDeriv ℝ m (F χ) x‖ ≤ ‖iteratedFDeriv ℝ m f (Lm χ x)‖ * N ^ m := by
      rw [e]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) a m) (norm_nonneg _)
    calc _ ≤ (N' * ‖Lm χ x‖) ^ k * (‖iteratedFDeriv ℝ m f (Lm χ x)‖ * N ^ m) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 k) h2 (norm_nonneg _) (by positivity)
      _ = N' ^ k * (‖Lm χ x‖ ^ k * ‖iteratedFDeriv ℝ m f (Lm χ x)‖) * N ^ m := by ring
      _ ≤ _ := by gcongr; exact hC _
  · simp only [e]
    have h1 : Continuous fun q : ℝ × E => Lm q.1 q.2 := (hL.comp continuous_fst).clm_apply continuous_snd
    have h2 : Continuous fun q : ℝ × E => iteratedFDeriv ℝ m f (Lm q.1 q.2) :=
      ((f.smooth m).continuous_iteratedFDeriv le_rfl).comp h1
    have h3 : Continuous fun q : ℝ × E => ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
        (fun _ : Fin m => E) (fun _ : Fin m => E) ℂ (fun _ => Lm q.1) :=
      (ContinuousMultilinearMap.cont _).comp (continuous_pi fun _ => hL.comp continuous_fst)
    exact h3.clm_apply h2

end Schw

section BoostE
open YangMills

/-- Unit time vector. -/
def e0 : Spacetime := EuclideanSpace.single timeAxis 1
/-- A space vector as a spacetime vector. -/
def sv (e : Space) : Spacetime := WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun a => e a) 0)

lemma sv_time (e : Space) : sv e timeAxis = 0 := by change Fin.snoc (α := fun _ => ℝ) (fun a => e a) 0 (Fin.last 3) = _; exact Fin.snoc_last _ _
lemma sv_space (e : Space) (a : SpaceAxis) : sv e a.castSucc = e a := by
  change Fin.snoc (α := fun _ => ℝ) (fun a => e a) 0 a.castSucc = _; simp
lemma e0_time : e0 timeAxis = 1 := by simp [e0]
lemma e0_space (a : SpaceAxis) : e0 a.castSucc = 0 := by simp [e0, (Fin.castSucc_lt_last a).ne]

lemma in4 (x y : Spacetime) : inner ℝ x y = ∑ a : SpaceAxis, x a.castSucc * y a.castSucc + x timeAxis * y timeAxis := by
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
  simp [mul_comm]
  rfl
lemma in3 (x y : Space) : inner ℝ x y = ∑ a : SpaceAxis, x a * y a := by
  rw [PiLp.inner_apply]; simp [mul_comm]

lemma in_e0 (x : Spacetime) : inner ℝ e0 x = time x := by rw [in4]; simp [e0_time, e0_space, time]
lemma in_sv (e : Space) (x : Spacetime) : inner ℝ (sv e) x = inner ℝ e (spatial x) := by
  rw [in4, in3]; simp [sv_time, sv_space, spatial]
lemma sv_spatial (e : Space) : spatial (sv e) = e := by ext a; exact sv_space e a
lemma e0_spatial : spatial e0 = 0 := by ext a; exact e0_space a

/-- Time and the space component. -/
def tc : Spacetime →L[ℝ] ℝ := innerSL ℝ e0
def uc (e : Space) : Spacetime →L[ℝ] ℝ := innerSL ℝ (sv e)
lemma tc_apply (x : Spacetime) : tc x = time x := in_e0 x
lemma uc_apply (e : Space) (x : Spacetime) : uc e x = inner ℝ e (spatial x) := in_sv e x

lemma mink4 (x : Spacetime) : minkowskiSquare x = 2 * time x ^ 2 - inner ℝ x x := by
  have h : inner ℝ x x = inner ℝ (spatial x) (spatial x) + time x * time x := by rw [in4, in3]; rfl
  rw [h, real_inner_self_eq_norm_sq, minkowskiSquare]; ring

def Pr (e : Space) : Spacetime →L[ℝ] Spacetime := tc.smulRight e0 + (uc e).smulRight (sv e)
def Br (e : Space) : Spacetime →L[ℝ] Spacetime := (uc e).smulRight e0 + tc.smulRight (sv e)

/-- The boost in direction `e`. -/
def bE (e : Space) (χ : ℝ) : Spacetime →L[ℝ] Spacetime := 1 + ((Real.cosh χ - 1) • Pr e + Real.sinh χ • Br e)

lemma bE_apply (e : Space) (χ : ℝ) (x : Spacetime) : bE e χ x = x +
    (((Real.cosh χ - 1) * time x + Real.sinh χ * inner ℝ e (spatial x)) • e0 +
      ((Real.cosh χ - 1) * inner ℝ e (spatial x) + Real.sinh χ * time x) • sv e) := by
  change x + ((Real.cosh χ - 1) • (tc x • e0 + uc e x • sv e) + Real.sinh χ • (uc e x • e0 + tc x • sv e)) = _
  rw [tc_apply, uc_apply]
  congr 1
  module

lemma bE_cont (e : Space) : Continuous (bE e) := by
  unfold bE
  exact continuous_const.add (((Real.continuous_cosh.sub continuous_const).smul continuous_const).add
    (Real.continuous_sinh.smul continuous_const))

variable {e : Space} (he : ‖e‖ = 1)
include he

lemma ee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he]; norm_num

lemma bE_t (χ : ℝ) (x : Spacetime) : time (bE e χ x) = Real.cosh χ * time x + Real.sinh χ * inner ℝ e (spatial x) := by
  have h1 : tc e0 = 1 := by rw [tc_apply]; exact e0_time
  have h2 : tc (sv e) = 0 := by rw [tc_apply]; exact sv_time e
  rw [← tc_apply, bE_apply]
  simp only [map_add, map_smul, h1, h2, tc_apply, smul_eq_mul]; ring

lemma bE_u (χ : ℝ) (x : Spacetime) : inner ℝ e (spatial (bE e χ x)) =
    Real.cosh χ * inner ℝ e (spatial x) + Real.sinh χ * time x := by
  have h1 : uc e e0 = 0 := by rw [uc_apply, e0_spatial, inner_zero_right]
  have h2 : uc e (sv e) = 1 := by rw [uc_apply, sv_spatial, ee he]
  rw [← uc_apply, bE_apply]
  simp only [map_add, map_smul, h1, h2, uc_apply, smul_eq_mul]; ring

lemma bE_add (χ ψ : ℝ) (x : Spacetime) : bE e (χ + ψ) x = bE e χ (bE e ψ x) := by
  rw [bE_apply e χ (bE e ψ x), bE_t he, bE_u he, bE_apply, bE_apply, Real.cosh_add, Real.sinh_add]
  module

lemma bE_zero (x : Spacetime) : bE e 0 x = x := by rw [bE_apply]; simp

lemma bE_mink (χ : ℝ) (x : Spacetime) : minkowskiSquare (bE e χ x) = minkowskiSquare x := by
  have h1 : (inner ℝ e0 e0 : ℝ) = 1 := by rw [in_e0]; exact e0_time
  have h2 : (inner ℝ (sv e) (sv e) : ℝ) = 1 := by rw [in_sv, sv_spatial, ee he]
  have h3 : (inner ℝ e0 (sv e) : ℝ) = 0 := by rw [in_e0]; exact sv_time e
  have key : ∀ α β : ℝ, inner ℝ (x + (α • e0 + β • sv e)) (x + (α • e0 + β • sv e)) =
      inner ℝ x x + 2 * α * time x + 2 * β * inner ℝ e (spatial x) + α ^ 2 + β ^ 2 := fun α β => by
    have h4 : (inner ℝ x e0 : ℝ) = time x := by rw [real_inner_comm, in_e0]
    have h5 : (inner ℝ x (sv e) : ℝ) = inner ℝ e (spatial x) := by rw [real_inner_comm, in_sv]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h1, h2, h3, h4, h5,
      real_inner_comm e0 (sv e), in_e0, in_sv, RCLike.conj_to_real]
    ring
  rw [mink4, mink4, bE_t he, bE_apply, key]
  linear_combination ((time x) ^ 2 - (inner ℝ e (spatial x)) ^ 2) * Real.cosh_sq χ

lemma bE_cone (χ : ℝ) {x : Spacetime} (hx : x ∈ forwardCone) : bE e χ x ∈ forwardCone := by
  have h0 : ‖spatial x‖ ≤ time x := hx
  have hu : |inner ℝ e (spatial x)| ≤ time x := by
    have := abs_real_inner_le_norm e (spatial x)
    rw [he, one_mul] at this; exact this.trans h0
  have h2 : |Real.sinh χ| ≤ Real.cosh χ := abs_le_of_sq_le_sq (by linarith [Real.cosh_sq χ]) (Real.cosh_pos χ).le
  have h3 : |Real.sinh χ * inner ℝ e (spatial x)| ≤ Real.cosh χ * time x := by
    rw [abs_mul]; exact mul_le_mul h2 hu (abs_nonneg _) (Real.cosh_pos χ).le
  have h4 : 0 ≤ time (bE e χ x) := by
    rw [bE_t he]; linarith [neg_abs_le (Real.sinh χ * inner ℝ e (spatial x))]
  have h5 := bE_mink he χ x
  have h6 : 0 ≤ minkowskiSquare x := by unfold minkowskiSquare; nlinarith [norm_nonneg (spatial x)]
  rw [← h5] at h6
  unfold minkowskiSquare at h6
  exact (abs_le_of_sq_le_sq' (by linarith) h4).2

lemma bE_det (χ : ℝ) : LinearMap.det (bE e χ : Spacetime →ₗ[ℝ] Spacetime) = 1 := by
  let R : Spacetime →ₗ[ℝ] Spacetime := LinearMap.id - (2 : ℝ) • ((uc e).smulRight (sv e) : Spacetime →L[ℝ] Spacetime).toLinearMap
  have hR : ∀ x, R x = x - (2 : ℝ) • (inner ℝ e (spatial x) • sv e) := fun x => by
    change x - (2 : ℝ) • (uc e x • sv e) = _; rw [uc_apply]
  have hRt : ∀ x, time (R x) = time x := fun x => by
    rw [hR, ← tc_apply, map_sub, map_smul, map_smul, tc_apply, tc_apply]
    rw [show time (sv e) = 0 from sv_time e]; simp
  have hRu : ∀ x, inner ℝ e (spatial (R x)) = -inner ℝ e (spatial x) := fun x => by
    rw [hR, ← uc_apply, map_sub, map_smul, map_smul, uc_apply, uc_apply, sv_spatial, ee he, smul_eq_mul, smul_eq_mul]; ring
  have hRR : R * R = 1 := LinearMap.ext fun x => by
    change R (R x) = x
    rw [hR (R x), hRu, hR]; module
  have hc : ∀ s, R * (bE e s : Spacetime →ₗ[ℝ] Spacetime) * R = (bE e (-s) : Spacetime →ₗ[ℝ] Spacetime) := fun s =>
    LinearMap.ext fun x => by
      change R (bE e s (R x)) = bE e (-s) x
      rw [hR (bE e s (R x)), bE_u he, hRu, hRt, bE_apply, bE_apply, hRu, hRt, hR, Real.cosh_neg, Real.sinh_neg]
      module
  have h1 : ∀ s, LinearMap.det (bE e s : Spacetime →ₗ[ℝ] Spacetime) * LinearMap.det (bE e s : Spacetime →ₗ[ℝ] Spacetime) = 1 := fun s => by
    have h2 : LinearMap.det (bE e (-s) : Spacetime →ₗ[ℝ] Spacetime) = LinearMap.det (bE e s : Spacetime →ₗ[ℝ] Spacetime) := by
      have h3 : LinearMap.det R * LinearMap.det R = 1 := by rw [← map_mul, hRR, map_one]
      rw [← hc, map_mul, map_mul, mul_comm, ← mul_assoc, h3, one_mul]
    have h4 : (bE e s : Spacetime →ₗ[ℝ] Spacetime) * (bE e (-s) : Spacetime →ₗ[ℝ] Spacetime) = 1 := LinearMap.ext fun x => by
      change bE e s (bE e (-s) x) = x
      rw [← bE_add he, add_neg_cancel, bE_zero he]
    calc _ = LinearMap.det (bE e s : Spacetime →ₗ[ℝ] Spacetime) * LinearMap.det (bE e (-s) : Spacetime →ₗ[ℝ] Spacetime) := by rw [h2]
      _ = 1 := by rw [← map_mul, h4, map_one]
  have h5 : (bE e χ : Spacetime →ₗ[ℝ] Spacetime) = (bE e (χ / 2) : Spacetime →ₗ[ℝ] Spacetime) * (bE e (χ / 2) : Spacetime →ₗ[ℝ] Spacetime) :=
    LinearMap.ext fun x => by
      change bE e χ x = bE e (χ / 2) (bE e (χ / 2) x)
      rw [← bE_add he, add_halves]
  rw [h5, map_mul, h1]

/-- The boost as a proper Lorentz transformation. -/
def lorE (χ : ℝ) : ProperLorentz :=
  ⟨⟨bE e χ, bE e (-χ), by ext1 x; change bE e χ (bE e (-χ) x) = x; rw [← bE_add he, add_neg_cancel, bE_zero he], by
      ext1 x; change bE e (-χ) (bE e χ x) = x; rw [← bE_add he, neg_add_cancel, bE_zero he]⟩,
    bE_det he χ, bE_mink he χ, fun x => ⟨fun h => by
      have h1 := bE_cone he (-χ) h
      change bE e (-χ) (bE e χ x) ∈ _ at h1
      rwa [← bE_add he, neg_add_cancel, bE_zero he] at h1, bE_cone he χ⟩⟩

lemma lorE_cont : Continuous (lorE he) := by
  have h1 : Continuous fun χ => (lorE he χ).1 := Units.continuous_iff.2
    (show Continuous (bE e) ∧ Continuous fun χ => bE e (-χ) from ⟨bE_cont e, (bE_cont e).comp continuous_neg⟩)
  exact h1.subtype_mk _

end BoostE

section Tensors
open scoped ContDiff
variable {n : ℕ}

lemma tensor_smooth {N : ℕ} (t : Fin N → YangMills.TestFunction) :
    ContDiff ℝ ∞ (Hierarchy.tensorTest t) := by
  unfold Hierarchy.tensorTest
  refine contDiff_prod fun i _ => ?_
  exact ((t i).smooth ⊤).comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N => Spacetime) i).contDiff

lemma tensor_compact {N : ℕ} {t : Fin N → YangMills.TestFunction}
    (ht : ∀ i, HasCompactSupport (t i : Spacetime → ℂ)) :
    HasCompactSupport (Hierarchy.tensorTest t) := by
  have h1 : IsCompact (univ.pi fun i => tsupport (t i : Spacetime → ℂ)) :=
    isCompact_univ_pi fun i => ht i
  refine HasCompactSupport.intro (h1.image
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin N => Spacetime).symm.continuous) fun x hx => ?_
  by_contra h
  refine hx ⟨x.ofLp, fun i _ => subset_tsupport _ ?_, rfl⟩
  exact fun h0 => h (Finset.prod_eq_zero (Finset.mem_univ i) h0)

lemma tensor_tr {n : ℕ} (v : Points n) (f : Fin n → YangMills.TestFunction) (x : Points n) :
    Hierarchy.tensorTest f (x - v) =
      Hierarchy.tensorTest (fun i => SchwartzMap.compSubConstCLM ℂ (v.ofLp i) (f i)) x := rfl

/-- A narrow product bump of integral one. -/
lemma bump (n : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ (φ : 𝓢(Points n, ℂ)) (c : ℂ)
    (f : Fin n → YangMills.TestFunction), (∀ x, φ x = c * Hierarchy.tensorTest f x) ∧
    ∫ v, φ v = 1 ∧ ∫ v, ‖φ v‖ = 1 ∧ (∀ v, φ v ≠ 0 → ‖v‖ < δ) ∧ ∀ i, HasCompactSupport (f i : Spacetime → ℂ) := by
  have he : 0 < δ / (n + 1) := by positivity
  let b : ContDiffBump (0 : Spacetime) := ⟨δ / (n + 1) / 2, δ / (n + 1), by positivity, by linarith⟩
  have hbs : HasCompactSupport fun x => (b x : ℂ) := b.hasCompactSupport.comp_left Complex.ofReal_zero
  let f0 : YangMills.TestFunction :=
    hbs.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff)
  let f : Fin n → YangMills.TestFunction := fun _ => f0
  have hf0 : ∀ x, f0 x = (b x : ℂ) := fun _ => rfl
  let ρ : Points n → ℝ := fun x => ∏ i, b (x.ofLp i)
  have hρ : ∀ x, Hierarchy.tensorTest f x = (ρ x : ℂ) := by
    intro x
    simp only [ρ, Complex.ofReal_prod]
    rfl
  have hc : HasCompactSupport (Hierarchy.tensorTest f) := tensor_compact fun _ => hbs
  have hρ0 : ∀ x, 0 ≤ ρ x := fun x => Finset.prod_nonneg fun i _ => b.nonneg
  have hρe : ρ = fun x => (Hierarchy.tensorTest f x).re := by
    funext x; rw [hρ, Complex.ofReal_re]
  have hρc : Continuous ρ := by
    rw [hρe]; exact Complex.continuous_re.comp (tensor_smooth f).continuous
  have hρs : HasCompactSupport ρ := by
    rw [hρe]; exact hc.comp_left Complex.zero_re
  have hpos : 0 < ∫ x, ρ x := by
    refine hρc.integral_pos_of_hasCompactSupport_nonneg_nonzero hρs hρ0 (x := 0) ?_
    refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    change b (0 : Spacetime) ≠ 0
    exact (b.pos_of_mem_ball (mem_ball_self b.rOut_pos)).ne'
  let ψ : 𝓢(Points n, ℂ) := hc.toSchwartzMap (tensor_smooth f)
  have hψ : ∀ x, ψ x = (ρ x : ℂ) := hρ
  let c : ℝ := (∫ x, ρ x)⁻¹
  have hc0 : 0 < c := inv_pos.2 hpos
  refine ⟨(c : ℂ) • ψ, c, f, fun x => rfl, ?_, ?_, fun v hv => ?_, fun _ => hbs⟩
  · have h1 : ∀ v, ((c : ℂ) • ψ) v = ((c * ρ v : ℝ) : ℂ) := fun v => by
      rw [SchwartzMap.smul_apply, hψ, smul_eq_mul, Complex.ofReal_mul]
    simp only [h1]
    rw [integral_complex_ofReal, integral_const_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
  · have h1 : ∀ v, ‖((c : ℂ) • ψ) v‖ = c * ρ v := fun v => by
      rw [SchwartzMap.smul_apply, hψ, smul_eq_mul, ← Complex.ofReal_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg hc0.le (hρ0 v))]
    simp only [h1]
    rw [integral_const_mul, inv_mul_cancel₀ hpos.ne']
  · have h1 : ρ v ≠ 0 := fun h => hv (by rw [SchwartzMap.smul_apply, hψ, h]; simp)
    have h2 : ∀ i, ‖v.ofLp i‖ ≤ δ / (n + 1) := by
      intro i
      have h3 : b (v.ofLp i) ≠ 0 := Finset.prod_ne_zero_iff.1 h1 i (Finset.mem_univ i)
      have h4 : v.ofLp i ∈ Function.support b := h3
      rw [b.support_eq, mem_ball_zero_iff] at h4
      exact h4.le
    have h5 : v = ∑ i, PiLp.single 2 i (v.ofLp i) := by
      ext j : 1
      simp [PiLp.single_apply]
    have h6 : ‖v‖ ≤ n * (δ / (n + 1)) := by
      rw [h5]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (δ / (n + 1)) fun i _ => ?_).trans ?_)
      · rw [PiLp.norm_single]; exact h2 i
      · simp
    refine h6.trans_lt ?_
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith

/-- Products of compactly supported tests. -/
def Qt (n : ℕ) : Set (Points n → ℂ) := {f | ∃ g : Fin n → YangMills.TestFunction,
  (∀ i, HasCompactSupport (g i : Spacetime → ℂ)) ∧ f = Hierarchy.tensorTest g}

lemma Qt_tst : ∀ f ∈ Qt n, Tst f := by
  rintro f ⟨g, hg, rfl⟩
  exact ⟨tensor_smooth g, tensor_compact hg⟩

lemma tr_comp (a : Spacetime) (g : YangMills.TestFunction) (hg : HasCompactSupport (g : Spacetime → ℂ)) :
    HasCompactSupport (SchwartzMap.compSubConstCLM ℂ a g : Spacetime → ℂ) := by
  have h1 := hg.comp_homeomorph (Homeomorph.addRight (-a))
  have e : (SchwartzMap.compSubConstCLM ℂ a g : Spacetime → ℂ) = g ∘ (Homeomorph.addRight (-a)) :=
    funext fun x => by simp [sub_eq_add_neg]
  rw [e]; exact h1

lemma Qt_shift : ∀ f ∈ Qt n, ∀ y, (fun x => f (x - y)) ∈ Qt n := by
  rintro f ⟨g, hg, rfl⟩ y
  exact ⟨fun i => SchwartzMap.compSubConstCLM ℂ (y.ofLp i) (g i), fun i => tr_comp _ _ (hg i), funext fun x => tensor_tr y g x⟩

/-- Products of tests detect continuous functions. -/
lemma Qt_dense (R : Points n → ℂ) (hR : Continuous R) (h : ∀ f ∈ Qt n, ∫ x, R x * f x = 0) (x : Points n) : R x = 0 := by
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  rw [zero_add]
  obtain ⟨δ, hδ, h1⟩ := Metric.continuousAt_iff.1 (hR.continuousAt (x := x)) ε hε
  obtain ⟨φ, c, f, h2, h3, h4, h5, h6⟩ := bump n hδ
  have hφc : Continuous φ := φ.continuous
  have hφs : HasCompactSupport φ := by
    have : (φ : Points n → ℂ) = fun x => c * Hierarchy.tensorTest f x := funext h2
    rw [this]; exact (tensor_compact h6).mul_left
  have h7 : ∫ v, R (x + v) * φ v = 0 := by
    have h8 := h _ (Qt_shift _ ⟨f, h6, rfl⟩ x)
    have h9 : ∫ v, R (x + v) * φ v = ∫ v, (fun y => R y * φ (y - x)) (v + x) := by
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      simp only [add_sub_cancel_right, add_comm x v]
    rw [h9, integral_add_right_eq_self (fun y => R y * φ (y - x)) x]
    have h10 : ∀ y, R y * φ (y - x) = c * (R y * Hierarchy.tensorTest f (y - x)) := fun y => by rw [h2]; ring
    simp only [h10]
    rw [integral_const_mul, h8, mul_zero]
  have i1 : Integrable fun v => R x * φ v := (hφc.integrable_of_hasCompactSupport hφs).const_mul _
  have i2 : Integrable fun v => R (x + v) * φ v :=
    ((hR.comp (continuous_const.add continuous_id)).mul hφc).integrable_of_hasCompactSupport hφs.mul_left
  have h11 : R x = ∫ v, (R x - R (x + v)) * φ v := by
    simp only [sub_mul]
    rw [integral_sub i1 i2, h7, sub_zero, integral_const_mul, h3, mul_one]
  rw [h11]
  calc _ ≤ ∫ v, ε * ‖φ v‖ := by
        refine norm_integral_le_of_norm_le ((hφc.integrable_of_hasCompactSupport hφs).norm.const_mul ε)
          (Eventually.of_forall fun v => ?_)
        rw [norm_mul]
        by_cases hv : φ v = 0
        · rw [hv, norm_zero, mul_zero, mul_zero]
        · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have := h1 (x := x + v) (by rw [dist_eq_norm, add_sub_cancel_left]; exact h5 v hv)
          rw [dist_comm, dist_eq_norm] at this
          exact this.le
    _ = ε := by rw [integral_const_mul, h4, mul_one]

end Tensors

section Concrete
open scoped ContDiff
variable {n : ℕ}

def tP (i : Fin n) : Points n →L[ℝ] ℝ := tc.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => Spacetime) i)
def uP (e : Space) (i : Fin n) : Points n →L[ℝ] ℝ := (uc e).comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => Spacetime) i)
def EvP (e : Space) (i : Fin n) : Points n := PiLp.single 2 i (sv e)

lemma tP_apply (i : Fin n) (x : Points n) : tP i x = YangMills.time (x.ofLp i) := tc_apply _
lemma uP_apply (e : Space) (i : Fin n) (x : Points n) : uP e i x = inner ℝ e (YangMills.spatial (x.ofLp i)) := uc_apply _ _

lemma rotP {e : Space} (he : ‖e‖ = 1) : Rot (tl n) Tv tP (uP e) (EvP e) (fun i => Pi.single i e) where
  ht x i := by rw [tP_apply]; rfl
  tT i j := by
    rw [tP_apply]
    by_cases h : i = j
    · subst h; simp [Tv, YangMills.time]
    · simp [Tv, YangMills.time, h]
  tE i j := by
    rw [tP_apply]
    by_cases h : i = j
    · subst h; simpa [EvP, YangMills.time] using sv_time e
    · simp [EvP, YangMills.time, h]
  uT i j := by
    rw [uP_apply]
    by_cases h : i = j
    · subst h
      have : YangMills.spatial ((Tv i).ofLp i) = 0 := by
        have : (Tv i).ofLp i = e0 := by simp [Tv, e0]
        rw [this, e0_spatial]
      rw [this, inner_zero_right]
    · have : YangMills.spatial ((Tv j).ofLp i) = 0 := by ext a; simp [Tv, YangMills.spatial, h]
      rw [this, inner_zero_right]
  uE i j := by
    rw [uP_apply]
    by_cases h : i = j
    · subst h
      have : (EvP e i).ofLp i = sv e := by simp [EvP]
      rw [this, sv_spatial, ee he, if_pos rfl]
    · have : YangMills.spatial ((EvP e j).ofLp i) = 0 := by ext a; simp [EvP, YangMills.spatial, h]
      rw [this, inner_zero_right, if_neg h]
  Ev i := by
    rw [tl_apply]
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · by_cases h : j = i
      · subst h
        have : (EvP e j).ofLp j = sv e := by simp [EvP]
        change ((YangMills.time ((EvP e j).ofLp j) : ℝ) : ℂ) = 0
        rw [this, show YangMills.time (sv e) = 0 from sv_time e, Complex.ofReal_zero]
      · simp [EvP, YangMills.time, h]
    · by_cases h : j = i
      · subst h
        have : (EvP e j).ofLp j = sv e := by simp [EvP]
        change YangMills.spatial ((EvP e j).ofLp j) = (Pi.single j e : Fin n → Space) j
        rw [this, sv_spatial, Pi.single_eq_same]
      · change YangMills.spatial ((EvP e i).ofLp j) = (Pi.single i e : Fin n → Space) j
        rw [Pi.single_eq_of_ne h]
        ext a; simp [EvP, YangMills.spatial, h]

lemma bo_slot (e : Space) (χ : ℝ) (x : Points n) (i : Fin n) :
    (bo Tv tP (uP e) (EvP e) χ x).ofLp i = bE e χ (x.ofLp i) := by
  rw [bE_apply, bo]
  have h : ∀ (a b : Fin n → ℝ), (∑ j, (a j • Tv j + b j • EvP e j) : Points n).ofLp i = a i • e0 + b i • sv e := fun a b => by
    have h1 : (∑ j, (a j • Tv j + b j • EvP e j) : Points n) = WithLp.toLp 2 fun i => a i • e0 + b i • sv e := by
      refine PiLp.ext fun k => ?_
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      rw [Finset.sum_eq_single k]
      · simp [Tv, EvP, e0]
      · intro j _ hj
        simp [Tv, EvP, Ne.symm hj]
      · simp
    rw [h1]
  change x.ofLp i + (∑ j, _ : Points n).ofLp i = _
  rw [h]
  simp only [tP_apply, uP_apply]

lemma Sm_vev (G : (Fin n → ℂ) → (Fin n → Space) → ℂ) (r : ℝ) (h : Fin n → ℝ) (g : Fin n → YangMills.TestFunction) :
    Sm (tl n) (fun q => G q.1 q.2) ((r * Complex.I) • fun i => (h i : ℂ)) (cst (Hierarchy.tensorTest g)) 0 =
      ∫ x : Points n, G (Hierarchy.complexShift r h x) (Hierarchy.spatialPoints x) * Hierarchy.tensorTest g x := by
  unfold Sm cst
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have e1 : (tl n x + tm ((r * Complex.I) • fun i => (h i : ℂ))).1 = Hierarchy.complexShift r h x := funext fun i => by
    change (YangMills.time (x.ofLp i) : ℂ) + (r * Complex.I) * (h i : ℂ) = _ + ((r * h i : ℝ) : ℂ) * Complex.I
    push_cast; ring
  have e2 : (tl n x + tm ((r * Complex.I) • fun i => (h i : ℂ))).2 = Hierarchy.spatialPoints x := add_zero _
  change G _ _ * _ = _
  rw [e1, e2]

end Concrete

section Extension
open scoped ContDiff
variable {n : ℕ} {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {tl : E →L[ℝ] (Fin n → ℂ) × S} {Tv : Fin n → E}
variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
variable {A : (Fin n → ℂ) × S → ℂ}

/-- The smeared continuation, extended to the closed tube. -/
def mE (tl : E →L[ℝ] (Fin n → ℂ) × S) (A : (Fin n → ℂ) × S → ℂ) (F : ℝ × E → ℂ) : (Fin n → ℂ) → ℂ :=
  extendFrom (Hierarchy.orderedTube n) fun ζ => Sm tl A ζ F 0

lemma mE_ex (hG : Geo tl Tv) (hA : Ok A) {F : ℝ × E → ℂ} (hF : Cls F) {ζ : Fin n → ℂ}
    (h : ζ ∈ closure (Hierarchy.orderedTube n)) :
    ∃ m, Tendsto (fun ζ => Sm tl A ζ F 0) (𝓝[Hierarchy.orderedTube n] ζ) (𝓝 m) := by
  obtain ⟨L, hL, h1⟩ := edge hG hA hF (R := ‖ζ‖ + 1) (by positivity)
  obtain ⟨m, h2⟩ := h1 0 (by constructor <;> norm_num) ζ h (by linarith)
  refine ⟨m, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hc : Tendsto (fun ξ : Fin n → ℂ => ξ) (𝓝[Hierarchy.orderedTube n] ζ) (𝓝 ζ) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun ξ : Fin n → ℂ => L * ‖ξ - ζ‖) (𝓝[Hierarchy.orderedTube n] ζ) (𝓝 0) := by
    simpa using ((hc.sub_const ζ).norm).const_mul L
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h3
  filter_upwards [self_mem_nhdsWithin, hc.norm.eventually (ge_mem_nhds (show ‖ζ‖ < ‖ζ‖ + 1 by linarith))] with ξ a b
  exact h2 _ a b

lemma mE_lim (hG : Geo tl Tv) (hA : Ok A) {F : ℝ × E → ℂ} (hF : Cls F) {ζ : Fin n → ℂ}
    (h : ζ ∈ closure (Hierarchy.orderedTube n)) :
    Tendsto (fun ζ => Sm tl A ζ F 0) (𝓝[Hierarchy.orderedTube n] ζ) (𝓝 (mE tl A F ζ)) :=
  tendsto_extendFrom (mE_ex hG hA hF h)

lemma mE_cont (hG : Geo tl Tv) (hA : Ok A) {F : ℝ × E → ℂ} (hF : Cls F) :
    ContinuousOn (mE tl A F) (closure (Hierarchy.orderedTube n)) :=
  continuousOn_extendFrom le_rfl fun _ h => mE_ex hG hA hF h

lemma mE_eq (hG : Geo tl Tv) (hA : Ok A) {F : ℝ × E → ℂ} (hF : Cls F) {ζ : Fin n → ℂ}
    (h : ζ ∈ Hierarchy.orderedTube n) : mE tl A F ζ = Sm tl A ζ F 0 := by
  have h1 := mE_lim hG hA hF (subset_closure h)
  rw [(tubeO n).nhdsWithin_eq h] at h1
  have h2 := (Sm_deriv hG hA hF (p := 0) (by constructor <;> norm_num) ζ (iv n) (w := 0) (by simpa using h)).continuousAt
  have h3 : Tendsto (fun w : ℂ => ζ + w • iv n) (𝓝 0) (𝓝 ζ) := by
    have : Continuous fun w : ℂ => ζ + w • iv n := by fun_prop
    simpa using this.tendsto 0
  have h4 := h1.comp h3
  have h5 := h2.tendsto
  simp only [zero_smul, add_zero] at h5
  exact tendsto_nhds_unique h4 h5

lemma mono_closure {ζ : Fin n → ℂ} (h : Monotone fun i => (ζ i).im) : ζ ∈ closure (Hierarchy.orderedTube n) := by
  have h1 : Tendsto (fun y : ℝ => up ζ y) atTop (𝓝 ζ) := by
    have h2 : Tendsto (fun y : ℝ => (((y ^ 2)⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero))
    simpa [up] using tendsto_const_nhds.add (h2.smul_const (iv n))
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [eventually_ge_atTop 1] with y hy using up_mem h hy

/-- A quadratic error on the unit interval. -/
lemma quad01 {Φ Φ1 Φ2 : ℝ → ℂ} {L : ℝ} (h1 : ∀ p ∈ Icc (0 : ℝ) 1, HasDerivAt Φ (Φ1 p) p)
    (h2 : ∀ p ∈ Icc (0 : ℝ) 1, HasDerivAt Φ1 (Φ2 p) p) (h3 : ∀ p ∈ Icc (0 : ℝ) 1, ‖Φ2 p‖ ≤ L) :
    ‖Φ 1 - Φ 0 - Φ1 0‖ ≤ L := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hL : 0 ≤ L := (norm_nonneg _).trans (h3 0 h0)
  have h4 : ∀ r ∈ Icc (0 : ℝ) 1, ‖Φ1 r - Φ1 0‖ ≤ L := fun r hr => by
    have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun q hq => (h2 q hq).hasDerivWithinAt) h3 h0 hr
    rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg hr.1] at this
    exact this.trans (mul_le_of_le_one_right hL hr.2)
  have h5 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun r => Φ r - r * Φ1 0)
    (f' := fun r => Φ1 r - Φ1 0) (C := L) (fun r hr => by
      have h6 : HasDerivAt (fun r : ℝ => (r : ℂ) * Φ1 0) (Φ1 0) r := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const (Φ1 0)
      exact ((h1 r hr).sub h6).hasDerivWithinAt) h4 h0 h01
  simp only [sub_zero, norm_one, mul_one] at h5
  calc _ = ‖Φ 1 - ((1 : ℝ) : ℂ) * Φ1 0 - (Φ 0 - ((0 : ℝ) : ℂ) * Φ1 0)‖ := by congr 1; push_cast; ring
    _ ≤ _ := h5

/-- Second-order expansion in the tube. -/
lemma taylor (hG : Geo tl Tv) (hA : Ok A) {F : ℝ × E → ℂ} (hF : Cls F) {R : ℝ} (hR : 0 ≤ R) : ∃ L, 0 ≤ L ∧
    ∀ ζ ∈ Hierarchy.orderedTube n, ‖ζ‖ ≤ R → ∀ ξ ∈ Hierarchy.orderedTube n, ‖ξ‖ ≤ R →
      ‖Sm tl A ξ F 0 - Sm tl A ζ F 0 + ∑ i, (ξ - ζ) i * Sm tl A ζ (dT Tv i F) 0‖ ≤ L * ‖ξ - ζ‖ ^ 2 := by
  choose L hL0 hL using fun q : Fin n × Fin n => bdd hG hA ((hF.dT (Tv := Tv) q.1).dT (Tv := Tv) q.2) hR
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have hp2 : (0 : ℝ) ∈ Ioo (-2 : ℝ) 2 := by constructor <;> norm_num
  refine ⟨∑ i, ∑ k, L (i, k), Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => hL0 _, fun ζ hζ hζR ξ hξ hξR => ?_⟩
  let κ := ξ - ζ
  have e : ∀ r : ℝ, ζ + (r : ℂ) • κ = (1 - r) • ζ + r • ξ := fun r => by
    ext i; simp only [κ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Complex.real_smul]
    push_cast; ring
  have hm : ∀ r ∈ Icc (0 : ℝ) 1, ζ + (r : ℂ) • κ ∈ Hierarchy.orderedTube n := fun r hr => by
    rw [e]; exact tube_convex n hζ hξ (by linarith [hr.2]) hr.1 (by ring)
  have hn : ∀ r ∈ Icc (0 : ℝ) 1, ‖ζ + (r : ℂ) • κ‖ ≤ R := fun r hr => by
    have h1 := convex_closedBall (0 : Fin n → ℂ) R (by simpa using hζR) (by simpa using hξR)
      (show 0 ≤ 1 - r by linarith [hr.2]) hr.1 (by ring)
    rw [e]; simpa using h1
  have key := quad01 (Φ := fun r : ℝ => Sm tl A (ζ + (r : ℂ) • κ) F 0)
    (Φ1 := fun r : ℝ => -∑ i, κ i * Sm tl A (ζ + (r : ℂ) • κ) (dT Tv i F) 0)
    (Φ2 := fun r : ℝ => -∑ i, κ i * -∑ k, κ k * Sm tl A (ζ + (r : ℂ) • κ) (dT Tv k (dT Tv i F)) 0)
    (L := (∑ i, ∑ k, L (i, k)) * ‖κ‖ ^ 2)
    (fun r hr => (Sm_deriv hG hA hF hp2 ζ κ (hm r hr)).comp_ofReal)
    (fun r hr => (HasDerivAt.fun_sum fun i _ =>
      ((Sm_deriv hG hA (hF.dT i) hp2 ζ κ (hm r hr)).comp_ofReal).const_mul (κ i)).neg)
    (fun r hr => by
      rw [norm_neg, Finset.sum_mul]
      refine norm_sum_le_of_le _ fun i _ => ?_
      rw [norm_mul, norm_neg, Finset.sum_mul]
      calc _ ≤ ‖κ‖ * ∑ k, ‖κ‖ * L (i, k) := by
            refine mul_le_mul (norm_le_pi_norm κ i) (norm_sum_le_of_le _ fun k _ => ?_) (norm_nonneg _) (norm_nonneg _)
            rw [norm_mul]
            exact mul_le_mul (norm_le_pi_norm κ k) (hL (i, k) 0 h0 _ (hm r hr) (hn r hr)) (norm_nonneg _) (norm_nonneg _)
        _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring)
  have e1 : ζ + ((1 : ℝ) : ℂ) • κ = ξ := by rw [Complex.ofReal_one, one_smul]; exact add_sub_cancel _ _
  have e0 : ζ + ((0 : ℝ) : ℂ) • κ = ζ := by rw [Complex.ofReal_zero, zero_smul, add_zero]
  simp only [e1, e0, sub_neg_eq_add] at key
  exact key

/-- The expansion holds up to the edge. -/
lemma taylorE (hG : Geo tl Tv) (hA : Ok A) {F : ℝ × E → ℂ} (hF : Cls F) {R : ℝ} (hR : 0 ≤ R) : ∃ L, 0 ≤ L ∧
    ∀ ζ ∈ closure (Hierarchy.orderedTube n), ‖ζ‖ < R → ∀ ξ ∈ closure (Hierarchy.orderedTube n), ‖ξ‖ < R →
      ‖mE tl A F ξ - mE tl A F ζ + ∑ i, (ξ - ζ) i * mE tl A (dT Tv i F) ζ‖ ≤ L * ‖ξ - ζ‖ ^ 2 := by
  obtain ⟨L, hL, h⟩ := taylor hG hA hF hR
  refine ⟨L, hL, fun ζ hζ hζR ξ hξ hξR => ?_⟩
  have n1 : (𝓝[Hierarchy.orderedTube n] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hζ
  have n2 : (𝓝[Hierarchy.orderedTube n] ξ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hξ
  let Fl := 𝓝[Hierarchy.orderedTube n] ξ ×ˢ 𝓝[Hierarchy.orderedTube n] ζ
  have t1 : Tendsto (fun q : (Fin n → ℂ) × (Fin n → ℂ) => q.1) Fl (𝓝 ξ) := tendsto_fst.mono_right nhdsWithin_le_nhds
  have t2 : Tendsto (fun q : (Fin n → ℂ) × (Fin n → ℂ) => q.2) Fl (𝓝 ζ) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have t3 := t1.sub t2
  have T : Tendsto (fun q : (Fin n → ℂ) × (Fin n → ℂ) => ‖Sm tl A q.1 F 0 - Sm tl A q.2 F 0 +
      ∑ i, (q.1 - q.2) i * Sm tl A q.2 (dT Tv i F) 0‖) Fl
      (𝓝 ‖mE tl A F ξ - mE tl A F ζ + ∑ i, (ξ - ζ) i * mE tl A (dT Tv i F) ζ‖) :=
    ((((mE_lim hG hA hF hξ).comp tendsto_fst).sub ((mE_lim hG hA hF hζ).comp tendsto_snd)).add
      (tendsto_finsetSum _ fun i _ => ((tendsto_pi_nhds.1 t3 i)).mul ((mE_lim hG hA (hF.dT i) hζ).comp tendsto_snd))).norm
  refine le_of_tendsto_of_tendsto T ((t3.norm.pow 2).const_mul L) ?_
  filter_upwards [tendsto_fst.eventually (self_mem_nhdsWithin (a := ξ) (s := Hierarchy.orderedTube n)),
    tendsto_snd.eventually (self_mem_nhdsWithin (a := ζ) (s := Hierarchy.orderedTube n)),
    t1.norm.eventually (ge_mem_nhds hξR), t2.norm.eventually (ge_mem_nhds hζR)] with q a b c d
  exact h q.2 b d q.1 a c

/-- Lines in the closed tube carry holomorphic functions. -/
lemma lineD (hG : Geo tl Tv) (hA : Ok A) {F : ℝ × E → ℂ} (hF : Cls F) (ζ κ : Fin n → ℂ) {D : Set ℂ}
    (hD : ∀ w ∈ D, ζ + w • κ ∈ closure (Hierarchy.orderedTube n)) {w0 : ℂ} (h0 : w0 ∈ D) :
    HasDerivWithinAt (fun w : ℂ => mE tl A F (ζ + w • κ)) (-∑ i, κ i * mE tl A (dT Tv i F) (ζ + w0 • κ)) D w0 := by
  let R := ‖ζ + w0 • κ‖ + 1
  obtain ⟨L, hL, h⟩ := taylorE hG hA hF (R := R) (by positivity)
  rw [hasDerivWithinAt_iff_isLittleO]
  have h4 : (fun w : ℂ => mE tl A F (ζ + w • κ) - mE tl A F (ζ + w0 • κ) - (w - w0) •
      -∑ i, κ i * mE tl A (dT Tv i F) (ζ + w0 • κ)) =O[𝓝[D] w0] fun w : ℂ => (w - w0) ^ 2 := by
    refine Asymptotics.IsBigO.of_bound (L * ‖κ‖ ^ 2) ?_
    have hc : Tendsto (fun w : ℂ => ζ + w • κ) (𝓝[D] w0) (𝓝 (ζ + w0 • κ)) :=
      ((by fun_prop : Continuous fun w : ℂ => ζ + w • κ).tendsto w0).mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hc.norm.eventually (gt_mem_nhds (show ‖ζ + w0 • κ‖ < R by simp [R]))] with w a b
    have h5 := h _ (hD w0 h0) (by simp [R]) _ (hD w a) b
    have e : ζ + w • κ - (ζ + w0 • κ) = (w - w0) • κ := by rw [sub_smul]; abel
    rw [e, norm_smul, mul_pow] at h5
    have e2 : ∑ i, ((w - w0) • κ) i * mE tl A (dT Tv i F) (ζ + w0 • κ) =
        -((w - w0) • -∑ i, κ i * mE tl A (dT Tv i F) (ζ + w0 • κ)) := by
      rw [smul_neg, neg_neg, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp [mul_assoc]
    rw [e2, ← sub_eq_add_neg] at h5
    rw [norm_pow]
    exact h5.trans (le_of_eq (by ring))
  refine h4.trans_isLittleO ?_
  have h6 : (fun w : ℂ => w ^ 2) =o[𝓝 0] fun w : ℂ => w := by
    simpa using Asymptotics.isLittleO_pow_id (𝕜 := ℂ) (n := 2) (by norm_num)
  have h7 : Tendsto (fun w : ℂ => w - w0) (𝓝[D] w0) (𝓝 0) := by
    have h8 : Tendsto (fun w : ℂ => w - w0) (𝓝 w0) (𝓝 (w0 - w0)) := (continuous_id.sub continuous_const).tendsto w0
    rw [sub_self] at h8
    exact h8.mono_left nhdsWithin_le_nhds
  exact h6.comp_tendsto h7

/-- Real shifts of the times move the test. -/
lemma mE_shift (hG : Geo tl Tv) (hA : Ok A) {f : E → ℂ} (hf : Tst f) {κ : Fin n → ℂ} (hκ : ∀ i, (κ i).im = 0) (H : E)
    (hH : tl H = tm κ) (s : ℝ) {ζ : Fin n → ℂ} (hζ : ζ ∈ closure (Hierarchy.orderedTube n)) :
    mE tl A (cst f) (ζ + (s : ℂ) • κ) = mE tl A (cst fun x => f (x - s • H)) ζ := by
  have hi : ∀ ξ : Fin n → ℂ, ξ ∈ Hierarchy.orderedTube n → ξ + (s : ℂ) • κ ∈ Hierarchy.orderedTube n := fun ξ h i j hij => by
    have h1 : (ξ i).im < (ξ j).im := h hij
    change ((ξ i) + s * κ i).im < ((ξ j) + s * κ j).im
    rw [Complex.add_im, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, hκ, hκ]
    simpa using h1
  have n1 : (𝓝[Hierarchy.orderedTube n] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hζ
  have t1 : Tendsto (fun ξ : Fin n → ℂ => ξ + (s : ℂ) • κ) (𝓝[Hierarchy.orderedTube n] ζ)
      (𝓝[Hierarchy.orderedTube n] (ζ + (s : ℂ) • κ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((by fun_prop : Continuous fun ξ : Fin n → ℂ => ξ + (s : ℂ) • κ).tendsto ζ).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ξ h using hi ξ h
  have h2 := (mE_lim hG hA hf.cls (mem_closure_of_tendsto (t1.mono_right nhdsWithin_le_nhds)
    (by filter_upwards [self_mem_nhdsWithin] with ξ h using hi ξ h))).comp t1
  have h3 := mE_lim hG hA (hf.shift (s • H)).cls hζ
  refine tendsto_nhds_unique h2 (h3.congr fun ξ => ?_)
  exact (Sm_shift ξ κ H hH s f).symm

end Extension

section Disc

lemma sph {r : ℝ} {w : ℂ} (hw : ‖w‖ = r) : ‖w ^ 2 - (r : ℂ) ^ 2‖ = 2 * r * |w.im| := by
  have h1 : w ^ 2 - (r : ℂ) ^ 2 = w * (2 * w.im * Complex.I) := by
    have h2 : (r : ℂ) ^ 2 = w * starRingEnd ℂ w := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]; push_cast; ring
    have h3 : w - starRingEnd ℂ w = 2 * w.im * Complex.I := by
      apply Complex.ext <;> simp <;> ring
    rw [h2, ← h3]; ring
  rw [h1]
  simp [hw]; ring

/-- Maximum principle with a weight vanishing at the two real points of the circle. -/
lemma disc {r : ℝ} (hr : 0 < r) (K : ℕ) {g : ℂ → ℂ} (hg : DiffContOnCl ℂ g (ball 0 r)) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ w : ℂ, ‖w‖ = r → w.im ≠ 0 → ‖w ^ 2 - (r : ℂ) ^ 2‖ ^ (K + 1) * ‖g w‖ ≤ M) {w : ℂ} (hw : ‖w‖ ≤ r / 2) :
    (3 * r ^ 2 / 4) ^ (K + 1) * ‖g w‖ ≤ M := by
  have h1 : DiffContOnCl ℂ (fun w : ℂ => (w ^ 2 - (r : ℂ) ^ 2) ^ (K + 1) * g w) (ball 0 r) := by
    have h2 : Differentiable ℂ fun w : ℂ => (w ^ 2 - (r : ℂ) ^ 2) ^ (K + 1) := by fun_prop
    exact h2.diffContOnCl.smul hg
  have h3 := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball h1 (C := M) (fun z hz => by
    rw [frontier_ball _ hr.ne', mem_sphere_zero_iff_norm] at hz
    rw [norm_mul, norm_pow]
    by_cases h4 : z.im = 0
    · rw [sph hz, h4, abs_zero, mul_zero, zero_pow (Nat.succ_ne_zero K), zero_mul]; exact hM
    · exact h z hz h4) (z := w) (subset_closure (by rw [mem_ball_zero_iff]; linarith))
  rw [norm_mul, norm_pow] at h3
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (norm_nonneg _)) h3
  have h5 := norm_sub_norm_le ((r : ℂ) ^ 2) (w ^ 2)
  rw [norm_sub_rev, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at h5
  nlinarith [norm_nonneg w]

/-- A function on two half discs, whose averages glue to holomorphic functions, has a limit at the centre. -/
lemma glue {Q : Type*} [PseudoMetricSpace Q] {q0 : Q} {a : Q → ℂ → ℂ} {r B ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) {K : ℕ}
    (hbd : ∀ q, dist q q0 < ρ → ∀ w : ℂ, ‖w‖ ≤ r → w.im ≠ 0 → ‖a q w‖ * |w.im| ^ K ≤ B)
    (hc : ∀ q, dist q q0 < ρ → ∀ w : ℂ, ‖w‖ ≤ r → w.im ≠ 0 → ContinuousAt (fun p : Q × ℂ => a p.1 p.2) (q, w))
    (hg : ∀ q, dist q q0 < ρ → ∀ ε > 0, ∃ g : ℂ → ℂ, DiffContOnCl ℂ g (ball 0 r) ∧ ∀ w : ℂ, ‖w‖ ≤ r → w.im ≠ 0 →
      ∀ c η, (∀ q', dist q' q < ε → ‖a q' w - c‖ ≤ η) → ‖g w - c‖ ≤ η) :
    ∃ L, Tendsto (fun p : Q × ℂ => a p.1 p.2) (𝓝[{p | p.2.im ≠ 0}] (q0, 0)) (𝓝 L) := by
  have key : ∀ η > 0, ∃ δ > 0, ∃ g0 : ℂ → ℂ, ContinuousAt g0 0 ∧ ∀ q, dist q q0 < δ → ∀ w : ℂ, ‖w‖ ≤ r / 2 → w.im ≠ 0 →
      ‖a q w - g0 w‖ ≤ η := by
    intro η hη
    let P : ℝ := (3 * r ^ 2 / 4) ^ (K + 1)
    have hP : 0 < P := by positivity
    let η' : ℝ := P * (η / 3)
    have hη' : 0 < η' := by positivity
    let N : ℂ → ℝ := fun w => ‖w ^ 2 - (r : ℂ) ^ 2‖ ^ (K + 1)
    have hN0 : ∀ w, 0 ≤ N w := fun w => by positivity
    let D : ℝ := (2 * r) ^ (K + 1) * (2 * |B|) + 1
    have hD : 0 < D := by positivity
    let η1 : ℝ := η' / D
    have hη1 : 0 < η1 := by positivity
    have h1 : ∀ᶠ q in 𝓝 q0, ∀ w ∈ sphere (0 : ℂ) r ∩ {w | η1 ≤ |w.im|}, N w * ‖a q w - a q0 w‖ < η' := by
      have hK : IsCompact (sphere (0 : ℂ) r ∩ {w | η1 ≤ |w.im|}) :=
        (isCompact_sphere _ _).inter_right (isClosed_le continuous_const Complex.continuous_im.abs)
      refine hK.eventually_forall_of_forall_eventually fun w hw => ?_
      have hw1 : ‖w‖ = r := by simpa using hw.1
      have hw2 : w.im ≠ 0 := fun h => by
        have : η1 ≤ |w.im| := hw.2
        rw [h, abs_zero] at this; linarith
      have c1 := hc q0 (by rwa [dist_self]) w hw1.le hw2
      have c2 : ContinuousAt (fun p : Q × ℂ => a q0 p.2) (q0, w) :=
        ContinuousAt.comp (f := fun p : Q × ℂ => (q0, p.2)) (g := fun p : Q × ℂ => a p.1 p.2) c1
          (by fun_prop)
      have c3 : ContinuousAt (fun p : Q × ℂ => N p.2) (q0, w) := by
        have : Continuous fun p : Q × ℂ => N p.2 := by simp only [N]; fun_prop
        exact this.continuousAt
      have c4 : Tendsto (fun p : Q × ℂ => N p.2 * ‖a p.1 p.2 - a q0 p.2‖) (𝓝 (q0, w)) (𝓝 (N w * ‖a q0 w - a q0 w‖)) :=
        (c3.mul (c1.sub c2).norm).tendsto
      rw [sub_self, norm_zero, mul_zero] at c4
      exact c4.eventually (gt_mem_nhds hη')
    obtain ⟨δ0, hδ0, h2⟩ := Metric.eventually_nhds_iff.1 h1
    let δ := min δ0 ρ
    have hδ : 0 < δ := lt_min hδ0 hρ
    have h3 : ∀ q, dist q q0 < δ → ∀ w : ℂ, ‖w‖ = r → w.im ≠ 0 → N w * ‖a q w - a q0 w‖ ≤ η' := by
      intro q hq w hw hw2
      by_cases h4 : η1 ≤ |w.im|
      · exact (h2 (hq.trans_le (min_le_left _ _)) w ⟨by simpa using hw, h4⟩).le
      · rw [not_le] at h4
        have b1 := hbd q (hq.trans_le (min_le_right _ _)) w hw.le hw2
        have b2 := hbd q0 (by rwa [dist_self]) w hw.le hw2
        have b3 : N w = (2 * r) ^ (K + 1) * (|w.im| * |w.im| ^ K) := by
          simp only [N]; rw [sph hw, mul_pow, ← pow_succ']
        calc N w * ‖a q w - a q0 w‖ ≤ N w * (‖a q w‖ + ‖a q0 w‖) := by gcongr; exact norm_sub_le _ _
          _ = (2 * r) ^ (K + 1) * |w.im| * (‖a q w‖ * |w.im| ^ K + ‖a q0 w‖ * |w.im| ^ K) := by rw [b3]; ring
          _ ≤ (2 * r) ^ (K + 1) * |w.im| * (2 * |B|) := by
              gcongr; linarith [le_abs_self B]
          _ = ((2 * r) ^ (K + 1) * (2 * |B|)) * |w.im| := by ring
          _ ≤ D * η1 := by gcongr; simp only [D]; linarith
          _ = η' := by simp only [η1]; field_simp
    have h5 : ∀ q, dist q q0 < δ / 2 → ∀ ε, 0 < ε → ε ≤ δ / 2 → ∀ g : ℂ → ℂ, (∀ w : ℂ, ‖w‖ ≤ r → w.im ≠ 0 →
        ∀ c η, (∀ q', dist q' q < ε → ‖a q' w - c‖ ≤ η) → ‖g w - c‖ ≤ η) → ∀ w : ℂ, ‖w‖ = r → w.im ≠ 0 →
        N w * ‖g w - a q0 w‖ ≤ η' := by
      intro q hq ε _ hε g hgg w hw hw2
      have hN : 0 < N w := by
        have h6 : 0 < |w.im| := abs_pos.2 hw2
        simp only [N]; rw [sph hw]; positivity
      have h7 := hgg w hw.le hw2 (a q0 w) (η' / N w) fun q' hq' => by
        rw [le_div_iff₀ hN, mul_comm]
        exact h3 q' (by linarith [dist_triangle q' q q0]) w hw hw2
      rw [le_div_iff₀ hN, mul_comm] at h7
      exact h7
    have hδρ : δ / 2 < ρ := by linarith [min_le_right δ0 ρ]
    obtain ⟨g0, hg0, hg1⟩ := hg q0 (by rwa [dist_self]) (δ / 2) (half_pos hδ)
    refine ⟨δ / 2, half_pos hδ, g0, ?_, fun q hq w hw hw2 => ?_⟩
    · exact (hg0.differentiableOn.differentiableAt (ball_mem_nhds 0 hr)).continuousAt
    · have hwr : ‖w‖ ≤ r := by linarith
      have c1 : ContinuousAt (fun q' => a q' w) q :=
        ContinuousAt.comp (f := fun q' : Q => (q', w)) (g := fun p : Q × ℂ => a p.1 p.2) (hc q (hq.trans hδρ) w hwr hw2)
          (by fun_prop)
      obtain ⟨ε, hε, h6⟩ := Metric.continuousAt_iff.1 c1 (η / 3) (by positivity)
      obtain ⟨g, hg2, hg3⟩ := hg q (hq.trans hδρ) (min ε (δ / 2)) (lt_min hε (half_pos hδ))
      have h7 : ‖g w - a q w‖ ≤ η / 3 := hg3 w hwr hw2 _ _ fun q' hq' => by
        rw [← dist_eq_norm]; exact (h6 (hq'.trans_le (min_le_left _ _))).le
      have h8 := disc hr K (hg2.sub hg0) (M := 2 * η') (by positivity) (fun z hz hz2 => by
        have e1 := h5 q hq _ (lt_min hε (half_pos hδ)) (min_le_right _ _) g hg3 z hz hz2
        have e2 := h5 q0 (by rw [dist_self]; exact half_pos hδ) _ (half_pos hδ) le_rfl g0 hg1 z hz hz2
        have e3 : ‖(g - g0) z‖ ≤ ‖g z - a q0 z‖ + ‖g0 z - a q0 z‖ := by
          have : (g - g0) z = (g z - a q0 z) - (g0 z - a q0 z) := by simp
          rw [this]; exact norm_sub_le _ _
        calc _ ≤ N z * (‖g z - a q0 z‖ + ‖g0 z - a q0 z‖) := mul_le_mul_of_nonneg_left e3 (hN0 z)
          _ ≤ _ := by rw [mul_add]; linarith) hw
      have h9 : ‖g w - g0 w‖ ≤ 2 * (η / 3) := by
        have : P * ‖g w - g0 w‖ ≤ P * (2 * (η / 3)) := by
          refine h8.trans (le_of_eq ?_); simp only [η']; ring
        exact le_of_mul_le_mul_left this hP
      calc ‖a q w - g0 w‖ = ‖(g w - g0 w) - (g w - a q w)‖ := by congr 1; ring
        _ ≤ ‖g w - g0 w‖ + ‖g w - a q w‖ := norm_sub_le _ _
        _ ≤ η := by linarith
  rcases (𝓝[{p : Q × ℂ | p.2.im ≠ 0}] (q0, (0 : ℂ))).eq_or_neBot with h | h
  · exact ⟨0, by rw [h]; exact tendsto_bot⟩
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩)
  obtain ⟨δ, hδ, g0, h1, h2⟩ := key (ε / 8) (by positivity)
  obtain ⟨δ', hδ', h3⟩ := Metric.continuousAt_iff.1 h1 (ε / 8) (by positivity)
  let V : Set (Q × ℂ) := {p | dist p.1 q0 < δ ∧ ‖p.2‖ < min δ' (r / 2) ∧ p.2.im ≠ 0}
  have hV : V ∈ 𝓝[{p : Q × ℂ | p.2.im ≠ 0}] (q0, (0 : ℂ)) := by
    have o1 : IsOpen {p : Q × ℂ | dist p.1 q0 < δ} := isOpen_lt (by fun_prop) continuous_const
    have o2 : IsOpen {p : Q × ℂ | ‖p.2‖ < min δ' (r / 2)} := isOpen_lt (by fun_prop) continuous_const
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (o1.mem_nhds (show dist q0 q0 < δ by rwa [dist_self])),
      mem_nhdsWithin_of_mem_nhds (o2.mem_nhds (show ‖(0 : ℂ)‖ < _ by rw [norm_zero]; exact lt_min hδ' (half_pos hr)))]
      with p a b c using ⟨b, c, a⟩
  have h4 : ∀ p ∈ V, ‖a p.1 p.2 - g0 0‖ ≤ ε / 4 := fun p hp => by
    have e1 := h2 p.1 hp.1 p.2 (hp.2.1.le.trans (min_le_right _ _)) hp.2.2
    have e2 : ‖g0 p.2 - g0 0‖ < ε / 8 := by
      rw [← dist_eq_norm]; exact h3 (by rw [dist_zero_right]; exact hp.2.1.trans_le (min_le_left _ _))
    calc _ = ‖(a p.1 p.2 - g0 p.2) + (g0 p.2 - g0 0)‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  refine ⟨_, image_mem_map hV, ?_⟩
  rintro _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩
  have e1 := h4 p hp
  have e2 := h4 p' hp'
  rw [dist_eq_norm]
  calc _ = ‖(a p.1 p.2 - g0 0) - (a p'.1 p'.2 - g0 0)‖ := by congr 1; ring
    _ ≤ _ := norm_sub_le _ _
    _ < ε := by linarith

end Disc

section Loc
open YangMills
variable {H : HilbertSpace} {Lb : FieldLabels}

lemma vec_swap (F : FieldSystem H Lb) (hL : F.LocalCommutativity) : ∀ (n : ℕ) (l : Fin n → Lb.carrier)
    (g : Fin n → YangMills.TestFunction) (i j : Fin n), i.val + 1 = j.val → FieldSystem.SpacelikeSeparated (g i) (g j) →
    F.vector (List.ofFn fun a => (l a, g a)) =
      F.vector (List.ofFn fun a => (l (Equiv.swap i j a), g (Equiv.swap i j a))) := by
  intro n
  induction n with
  | zero => intro l g i; exact i.elim0
  | succ n ih =>
    intro l g i
    refine Fin.cases ?_ (fun i' => ?_) i
    · intro j hij hs
      cases n with
      | zero => exact absurd hij (by have := j.2; simp only [Fin.val_zero]; omega)
      | succ m =>
        have hj : j = (0 : Fin (m + 1)).succ := Fin.ext (by simpa using hij.symm)
        subst hj
        rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ]
        have e : ∀ a : Fin m, Equiv.swap (0 : Fin (m + 2)) (0 : Fin (m + 1)).succ a.succ.succ = a.succ.succ := fun a =>
          Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (fun h => Fin.succ_ne_zero a (Fin.succ_injective _ h))
        simp only [e, Equiv.swap_apply_left, Equiv.swap_apply_right]
        exact hL _ _ _ _ hs _
    · intro j hij hs
      have hj0 : j ≠ 0 := fun h => by rw [h] at hij; simp at hij
      obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 hj0
      rw [List.ofFn_succ, List.ofFn_succ]
      have e0 : Equiv.swap i'.succ j'.succ 0 = 0 :=
        Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm
      have e : ∀ a : Fin n, Equiv.swap i'.succ j'.succ a.succ = (Equiv.swap i' j' a).succ := fun a =>
        ((Fin.succ_injective n).swap_apply i' j' a)
      simp only [e, e0]
      change F.field (l 0) (g 0) _ = F.field (l 0) (g 0) _
      exact congrArg _ (ih (fun a => l a.succ) (fun a => g a.succ) i' j' (by simpa using hij) hs)

lemma vev_swap (T : WightmanTheory H Lb) (hT : T.Axioms) {n : ℕ} (l : Fin n → Lb.carrier) (g : Fin n → YangMills.TestFunction)
    {i j : Fin n} (hij : i.val + 1 = j.val) (hs : FieldSystem.SpacelikeSeparated (g i) (g j)) :
    T.fields.vacuumExpectation l g = T.fields.vacuumExpectation (l ∘ Equiv.swap i j) fun a => g (Equiv.swap i j a) := by
  unfold FieldSystem.vacuumExpectation
  rw [vec_swap T.fields hT.w3.locality n l g i j hij hs]
  rfl

end Loc

section EdgeEq
open scoped ContDiff
variable {n : ℕ}

/-- Exchange of two points. -/
def pm (i j : Fin n) : Points n ≃ₗᵢ[ℝ] Points n := LinearIsometryEquiv.piLpCongrLeft 2 ℝ Spacetime (Equiv.swap i j)

lemma pm_apply (i j : Fin n) (x : Points n) (a : Fin n) : (pm i j x).ofLp a = x.ofLp (Equiv.swap i j a) := by
  change (LinearIsometryEquiv.piLpCongrLeft 2 ℝ Spacetime (Equiv.swap i j) x).ofLp a = _
  rw [LinearIsometryEquiv.piLpCongrLeft_apply]
  simp [Equiv.piCongrLeft', Equiv.symm_swap]

lemma pm_pm (i j : Fin n) (x : Points n) : pm i j (pm i j x) = x :=
  PiLp.ext fun a => by rw [pm_apply, pm_apply, Equiv.swap_apply_self]

lemma pm_int (i j : Fin n) (f : Points n → ℂ) : ∫ x, f (pm i j x) = ∫ x, f x :=
  (pm i j).measurePreserving.integral_comp (pm i j).toHomeomorph.measurableEmbedding f

lemma tensor_pm (i j : Fin n) (g : Fin n → YangMills.TestFunction) (x : Points n) :
    Hierarchy.tensorTest g (pm i j x) = Hierarchy.tensorTest (fun a => g (Equiv.swap i j a)) x := by
  unfold Hierarchy.tensorTest
  rw [← Equiv.prod_comp (Equiv.swap i j)]
  exact Finset.prod_congr rfl fun a _ => by rw [pm_apply, Equiv.swap_apply_self]

/-- A time shift of the configuration. -/
def Kt (h : Fin n → ℝ) : Points n := WithLp.toLp 2 fun a => h a • e0

lemma tl_Kt (h : Fin n → ℝ) : tl n (Kt h) = tm fun a => (h a : ℂ) := by
  rw [tl_apply]
  refine Prod.ext (funext fun a => ?_) (funext fun a => ?_)
  · change ((YangMills.time (h a • e0) : ℝ) : ℂ) = _
    rw [← tc_apply, map_smul, tc_apply, show YangMills.time e0 = 1 from e0_time, smul_eq_mul, mul_one]; rfl
  · change YangMills.spatial (h a • e0) = 0
    ext b
    change h a * e0 b.castSucc = 0
    rw [e0_space, mul_zero]

variable {A A1 A2 : (Fin n → ℂ) × (Fin n → Space) → ℂ} {v v1 v2 : (Fin n → YangMills.TestFunction) → ℂ}

/-- Boundary values of a continuation. -/
def Bv (A : (Fin n → ℂ) × (Fin n → Space) → ℂ) (v : (Fin n → YangMills.TestFunction) → ℂ) : Prop :=
  ∀ g (h : Fin n → ℝ), StrictMono h → Tendsto (fun r : ℝ =>
    Sm (tl n) A ((r * Complex.I) • fun i => (h i : ℂ)) (cst (Hierarchy.tensorTest g)) 0) (𝓝[>] 0) (𝓝 (v g))

lemma tens_tst {g : Fin n → YangMills.TestFunction} (hg : ∀ i, HasCompactSupport (g i : Spacetime → ℂ)) :
    Tst (Hierarchy.tensorTest g) := ⟨tensor_smooth g, tensor_compact hg⟩

lemma mE_zero (hA : Ok A) (hv : Bv A v) {g : Fin n → YangMills.TestFunction}
    (hg : ∀ i, HasCompactSupport (g i : Spacetime → ℂ)) : mE (tl n) A (cst (Hierarchy.tensorTest g)) 0 = v g := by
  let h : Fin n → ℝ := fun i => ((i : ℕ) : ℝ)
  have hh : StrictMono h := fun a b hab => Nat.cast_lt.2 hab
  have h0 : (0 : Fin n → ℂ) ∈ closure (Hierarchy.orderedTube n) := mono_closure fun a b _ => le_rfl
  have h1 := mE_lim (geo n) hA (tens_tst hg).cls h0
  have h2 : Tendsto (fun r : ℝ => (r * Complex.I) • fun i => (h i : ℂ)) (𝓝[>] 0) (𝓝[Hierarchy.orderedTube n] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h3 : Continuous fun r : ℝ => ((r : ℂ) * Complex.I) • fun i => (h i : ℂ) := by fun_prop
      have h4 := h3.tendsto 0
      rw [Complex.ofReal_zero, zero_mul, zero_smul] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr a b hab
      have hr' : 0 < r := hr
      change ((r * Complex.I) * (h a : ℂ)).im < ((r * Complex.I) * (h b : ℂ)).im
      rw [Complex.im_mul_ofReal, Complex.im_mul_ofReal]
      have h5 : 0 < (r * Complex.I).im := by simpa using hr'
      exact mul_lt_mul_of_pos_left (show h a < h b from hh hab) h5
  exact tendsto_nhds_unique (h1.comp h2) (hv g h hh)

lemma sup_shift (a : Spacetime) (f : YangMills.TestFunction) {x : Spacetime}
    (hx : x ∈ tsupport (SchwartzMap.compSubConstCLM ℂ a f)) : x - a ∈ tsupport f := by
  have e : (SchwartzMap.compSubConstCLM ℂ a f : Spacetime → ℂ) = f ∘ fun x => x - a := funext fun x => by simp
  rw [e] at hx
  exact tsupport_comp_subset_preimage (f : Spacetime → ℂ) (f := fun x : Spacetime => x - a) (by fun_prop) hx

/-- **Exchange at equal heights.** -/
lemma edge_eq (h1 : Ok A1) (h2 : Ok A2) (b1 : Bv A1 v1) (b2 : Bv A2 v2) {i j : Fin n}
    (hsw : ∀ g, FieldSystem.SpacelikeSeparated (g i) (g j) → v1 g = v2 fun a => g (Equiv.swap i j a))
    {h : Fin n → ℝ} (hm : Monotone h) (he : h i = h j) {g : Fin n → YangMills.TestFunction}
    (hg : ∀ a, HasCompactSupport (g a : Spacetime → ℂ)) (hs : FieldSystem.SpacelikeSeparated (g i) (g j)) :
    mE (tl n) A1 (cst (Hierarchy.tensorTest g)) (ih h) =
      mE (tl n) A2 (cst (Hierarchy.tensorTest fun a => g (Equiv.swap i j a))) (ih h) := by
  have hh : ∀ a, h (Equiv.swap i j a) = h a := fun a => by
    rcases eq_or_ne a i with rfl | h1
    · rw [Equiv.swap_apply_left, he]
    · rcases eq_or_ne a j with rfl | h2
      · rw [Equiv.swap_apply_right, he]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  let κ : Fin n → ℂ := fun a => (h a : ℂ)
  have hg' : ∀ a, HasCompactSupport (g (Equiv.swap i j a) : Spacetime → ℂ) := fun a => hg _
  let D : Set ℂ := {w | 0 ≤ w.im}
  have hD : ∀ w ∈ D, 0 + w • κ ∈ closure (Hierarchy.orderedTube n) := fun w hw => mono_closure fun a b hab => by
    have hw' : 0 ≤ w.im := hw
    change (0 + w * (h a : ℂ)).im ≤ (0 + w * (h b : ℂ)).im
    rw [zero_add, zero_add, Complex.im_mul_ofReal, Complex.im_mul_ofReal]
    exact mul_le_mul_of_nonneg_left (hm hab) hw'
  let f1 : ℂ → ℂ := fun w => mE (tl n) A1 (cst (Hierarchy.tensorTest g)) (0 + w • κ)
  let f2 : ℂ → ℂ := fun w => mE (tl n) A2 (cst (Hierarchy.tensorTest fun a => g (Equiv.swap i j a))) (0 + w • κ)
  have d1 := fun w (hw : w ∈ D) => (lineD (geo n) h1 (tens_tst hg).cls 0 κ hD hw).sub
    (lineD (geo n) h2 (tens_tst hg').cls 0 κ hD hw)
  have hr : ∀ s : ℝ, f1 s - f2 s = 0 := fun s => by
    have hz : (0 : Fin n → ℂ) ∈ closure (Hierarchy.orderedTube n) := mono_closure fun a b _ => le_rfl
    have hκ : ∀ a, (κ a).im = 0 := fun a => Complex.ofReal_im _
    have e1 := mE_shift (geo n) h1 (tens_tst hg) hκ (Kt h) (tl_Kt h) s hz
    have e2 := mE_shift (geo n) h2 (tens_tst hg') hκ (Kt h) (tl_Kt h) s hz
    have e3 : ∀ g : Fin n → YangMills.TestFunction, (fun x => Hierarchy.tensorTest g (x - s • Kt h)) =
        Hierarchy.tensorTest fun a => SchwartzMap.compSubConstCLM ℂ (s • h a • e0) (g a) := fun g =>
      funext fun x => tensor_tr (s • Kt h) g x
    rw [e3, mE_zero h1 b1 fun a => tr_comp _ _ (hg a)] at e1
    rw [e3, mE_zero h2 b2 fun a => tr_comp _ _ (hg' a)] at e2
    rw [hsw _ fun x hx y hy => by
      have := hs _ (sup_shift _ _ hx) _ (sup_shift _ _ hy)
      rwa [he, sub_sub_sub_cancel_right] at this] at e1
    simp only [hh] at e1
    change mE _ _ _ _ - mE _ _ _ _ = 0
    rw [e1, e2, sub_self]
  have key := zero_above (g := fun w => f1 w - f2 w) one_pos (U := {w : ℂ | 0 < w.im}) (fun w hw _ => hw)
    (fun w hw => (((d1 w (show 0 ≤ w.im from le_of_lt hw)).mono fun z (hz : 0 < z.im) => (show 0 ≤ z.im from le_of_lt hz)).differentiableWithinAt))
    (isOpen_lt continuous_const Complex.continuous_im) (fun w hw _ => by
      have h3 := (d1 w (show 0 ≤ w.im from hw.ge)).continuousWithinAt.mono (t := D) (s := {w : ℂ | 0 < w.im}) fun z (hz : 0 < z.im) => (show 0 ≤ z.im from le_of_lt hz)
      have h4 : f1 w - f2 w = 0 := by
        have : w = ((w.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using hw)
        rw [this]; exact hr _
      have h5 := h3.tendsto
      change Tendsto (fun w => f1 w - f2 w) _ (𝓝 (f1 w - f2 w)) at h5
      rwa [h4] at h5)
  have e : (0 : Fin n → ℂ) + (((1 : ℝ) : ℂ) * Complex.I) • κ = ih h := funext fun a => by
    change 0 + (((1 : ℝ) : ℂ) * Complex.I) * (h a : ℂ) = (h a : ℂ) * Complex.I
    push_cast; ring
  simp only [f1, f2, e] at key
  exact sub_eq_zero.1 key

end EdgeEq

section Swap
open scoped ContDiff
variable {n : ℕ}

/-- The relative direction of the pair. -/
def kk (i j : Fin n) : Fin n → ℝ := fun a => if a = j then 1 else if a = i then -1 else 0
/-- Heights with the pair moved to its mean. -/
def dg (i j : Fin n) (h : Fin n → ℝ) : Fin n → ℝ := fun a => if a = i ∨ a = j then (h i + h j) / 2 else h a
/-- Heights near a coincidence. -/
def Zz (i j : Fin n) (h : Fin n → ℝ) (w : ℂ) : Fin n → ℂ := ih (dg i j h) + w • fun a => (kk i j a : ℂ)

lemma Zz_cont (i j : Fin n) : Continuous fun p : (Fin n → ℝ) × ℂ => Zz i j p.1 p.2 := by
  refine continuous_pi fun a => ?_
  have h1 : Continuous fun p : (Fin n → ℝ) × ℂ => dg i j p.1 a := by
    unfold dg; split_ifs <;> fun_prop
  change Continuous fun p : (Fin n → ℝ) × ℂ => (dg i j p.1 a : ℂ) * Complex.I + p.2 * (kk i j a : ℂ)
  fun_prop

lemma Zz_im (i j : Fin n) (h : Fin n → ℝ) (w : ℂ) (a : Fin n) : (Zz i j h w a).im = dg i j h a + w.im * kk i j a := by
  change ((dg i j h a : ℂ) * Complex.I + w * (kk i j a : ℂ)).im = _
  rw [Complex.add_im, Complex.im_mul_ofReal]; simp

lemma kk_abs (i j a : Fin n) : |kk i j a| ≤ 1 := by unfold kk; split_ifs <;> simp

lemma dg_near {i j : Fin n} {h h0 : Fin n → ℝ} (he : h0 i = h0 j) {γ : ℝ} (hh : dist h h0 < γ) (a : Fin n) :
    |dg i j h a - h0 a| ≤ γ := by
  have h1 : ∀ b, |h b - h0 b| ≤ γ := fun b => by rw [← Real.dist_eq]; exact (dist_le_pi_dist h h0 b).trans hh.le
  have hi := abs_le.1 (h1 i)
  have hj := abs_le.1 (h1 j)
  unfold dg
  split_ifs with hc
  · have : h0 a = h0 i := by rcases hc with rfl | rfl; exacts [rfl, he.symm]
    rw [this, abs_le]; constructor <;> linarith
  · exact h1 a

lemma gap {i j : Fin n} (hij : i < j) {h0 : Fin n → ℝ} (hs : ∀ a b, a < b → ¬ (a = i ∧ b = j) → h0 a < h0 b) (he : h0 i = h0 j) :
    ∃ γ > 0, γ ≤ 1 / 2 ∧ ∀ h, dist h h0 < γ → ∀ w : ℂ, ‖w‖ ≤ γ → 0 ≤ w.im → ∀ a b, a < b →
      2 * w.im ≤ (Zz i j h w b).im - (Zz i j h w a).im := by
  have h1 : ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ a b, a < b → ¬ (a = i ∧ b = j) → c ≤ h0 b - h0 a := by
    refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
    by_cases hc : a < b ∧ ¬ (a = i ∧ b = j)
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.2 (hs a b hc.1 hc.2)))] with c hc' _ _ using le_of_lt hc'
    · exact Eventually.of_forall fun c h2 h3 => absurd ⟨h2, h3⟩ hc
  obtain ⟨c, hc, hc0⟩ := (h1.and self_mem_nhdsWithin).exists
  have hc0' : 0 < c := hc0
  refine ⟨min (c / 8) (1 / 2), by positivity, min_le_right _ _, fun h hh w hw hw0 a b hab => ?_⟩
  have g1 := min_le_left (c / 8) (1 / 2)
  have hwi : w.im ≤ min (c / 8) (1 / 2) := (le_abs_self _).trans ((Complex.abs_im_le_norm w).trans hw)
  rw [Zz_im, Zz_im]
  by_cases h2 : a = i ∧ b = j
  · obtain ⟨rfl, rfl⟩ := h2
    have e1 : dg a b h a = dg a b h b := by simp [dg]
    have e2 : kk a b b = 1 := by simp [kk]
    have e3 : kk a b a = -1 := by simp [kk, hab.ne]
    rw [e1, e2, e3]; linarith
  · have h3 := hc a b hab h2
    have h4 := abs_le.1 (dg_near he hh a)
    have h5 := abs_le.1 (dg_near he hh b)
    have h6 := abs_le.1 (kk_abs i j a)
    have h7 := abs_le.1 (kk_abs i j b)
    nlinarith [mul_le_mul_of_nonneg_left h6.2 hw0, mul_le_mul_of_nonneg_left h7.1 hw0]

/-- A spatial configuration at time zero. -/
def pxx (X : Fin n → Space) : Points n := WithLp.toLp 2 fun a => sv (X a)

lemma tl_pxx (X : Fin n → Space) : tl n (pxx X) = (0, X) := by
  rw [tl_apply]
  refine Prod.ext (funext fun i => ?_) (funext fun i => sv_spatial (X i))
  change ((YangMills.time (sv (X i)) : ℝ) : ℂ) = 0
  rw [show YangMills.time (sv (X i)) = 0 from sv_time _, Complex.ofReal_zero]

lemma pxx_cont : Continuous (pxx (n := n)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => (PiLp.continuous_toLp 2 _).comp (continuous_pi fun b => ?_))
  refine Fin.lastCases ?_ (fun b => ?_) b
  · simp only [Fin.snoc_last]; exact continuous_const
  · simp only [Fin.snoc_castSucc]; fun_prop

lemma pm_pxx (i j : Fin n) (X : Fin n → Space) : pm i j (pxx X) = pxx (X ∘ Equiv.swap i j) :=
  PiLp.ext fun a => by rw [pm_apply]; rfl

/-- The two halves. -/
def aa (i j : Fin n) (A1 A2 : (Fin n → ℂ) × (Fin n → Space) → ℂ) (q : (Fin n → ℝ) × Points n) (w : ℂ) : ℂ :=
  if 0 < w.im then A1 (tl n q.2 + tm (Zz i j q.1 w)) else A2 (tl n (pm i j q.2) + tm (Zz i j q.1 (-w)))

lemma arg_mem (x : Points n) {ζ : Fin n → ℂ} (h : ζ ∈ Hierarchy.orderedTube n) : tl n x + tm ζ ∈ Om n (Fin n → Space) := by
  refine ⟨fun a b hab => ?_, mem_univ _⟩
  have h1 : (ζ a).im < (ζ b).im := h hab
  change ((tl n x).1 a + ζ a).im < ((tl n x).1 b + ζ b).im
  rw [Complex.add_im, Complex.add_im, (geo n).im, (geo n).im]; linarith

/-- Two holomorphic halves agreeing on the real line glue. -/
lemma half {u v : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D) (hu : DifferentiableOn ℂ u (D ∩ {w | 0 ≤ w.im}))
    (hv : DifferentiableOn ℂ v (D ∩ {w | w.im ≤ 0})) (h : ∀ s : ℝ, (s : ℂ) ∈ D → u s = v s) :
    DifferentiableOn ℂ (fun w => if 0 ≤ w.im then u w else v w) D := by
  intro w hw
  have hDw := hD.mem_nhds hw
  refine DifferentiableAt.differentiableWithinAt ?_
  rcases lt_trichotomy w.im 0 with h1 | h1 | h1
  · have o : {w : ℂ | w.im < 0} ∈ 𝓝 w := (isOpen_lt Complex.continuous_im continuous_const).mem_nhds h1
    have h2 := (hv w ⟨hw, h1.le⟩).differentiableAt (by
      filter_upwards [hDw, o] with z a b using ⟨a, le_of_lt b⟩)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [o] with z hz using if_neg (not_le.2 hz)
  · have hwr : w = ((w.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using h1)
    have huv : u w = v w := by rw [hwr]; exact h _ (hwr ▸ hw)
    have d1 := (hu w ⟨hw, h1.ge⟩).hasDerivWithinAt
    have d2 := (hv w ⟨hw, h1.le⟩).hasDerivWithinAt
    let R : Set ℂ := D ∩ {w | w.im = 0}
    have acc : UniqueDiffWithinAt ℂ R w := by
      rw [uniqueDiffWithinAt_iff_accPt, accPt_iff_frequently]
      have t : Tendsto (fun s : ℝ => w + (s : ℂ)) (𝓝[>] 0) (𝓝 w) := by
        have : Continuous fun s : ℝ => w + (s : ℂ) := by fun_prop
        have := this.tendsto 0
        rw [Complex.ofReal_zero, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine t.frequently (Eventually.frequently ?_)
      filter_upwards [self_mem_nhdsWithin, t.eventually hDw] with s hs hs2
      have hs' : (0 : ℝ) < s := hs
      refine ⟨fun h3 => ?_, hs2, ?_⟩
      · have : (s : ℂ) = 0 := by simpa using h3
        exact hs'.ne' (by exact_mod_cast this)
      · change (w + (s : ℂ)).im = 0; simp [h1]
    have r1 : R ⊆ D ∩ {w | 0 ≤ w.im} := fun z hz => ⟨hz.1, (show z.im = 0 from hz.2).ge⟩
    have r2 : R ⊆ D ∩ {w | w.im ≤ 0} := fun z hz => ⟨hz.1, (show z.im = 0 from hz.2).le⟩
    have e := acc.eq_deriv _ (d1.mono r1) ((d2.mono r2).congr (fun z hz => by
        have hz2 : z.im = 0 := hz.2
        have : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using hz2)
        rw [this]; exact h _ (this ▸ hz.1)) huv)
    let g : ℂ → ℂ := fun w => if 0 ≤ w.im then u w else v w
    have g1 : HasDerivWithinAt g (derivWithin u (D ∩ {w | 0 ≤ w.im}) w) (D ∩ {w | 0 ≤ w.im}) w :=
      d1.congr (fun z hz => if_pos hz.2) (if_pos h1.ge)
    have g2 : HasDerivWithinAt g (derivWithin u (D ∩ {w | 0 ≤ w.im}) w) (D ∩ {w | w.im ≤ 0}) w := by
      rw [e]
      refine d2.congr (fun z hz => ?_) ((if_pos h1.ge).trans huv)
      by_cases h3 : 0 ≤ z.im
      · have hz2 : z.im = 0 := le_antisymm hz.2 h3
        have : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using hz2)
        refine (if_pos h3).trans ?_
        rw [this]; exact h _ (this ▸ hz.1)
      · exact if_neg h3
    exact ((g1.union g2).hasDerivAt (by
      filter_upwards [hDw] with z hz
      rcases le_total 0 z.im with h3 | h3
      · exact Or.inl ⟨hz, h3⟩
      · exact Or.inr ⟨hz, h3⟩)).differentiableAt
  · have o : {w : ℂ | 0 < w.im} ∈ 𝓝 w := (isOpen_lt continuous_const Complex.continuous_im).mem_nhds h1
    have h2 := (hu w ⟨hw, h1.le⟩).differentiableAt (by
      filter_upwards [hDw, o] with z a b using ⟨a, le_of_lt b⟩)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [o] with z hz using if_pos (le_of_lt hz)

/-- Growth near a coincidence. -/
lemma half_bd {A : (Fin n → ℂ) × (Fin n → Space) → ℂ} (hA : Ok A) {i j : Fin n} {h0 : Fin n → ℝ} (he : h0 i = h0 j) {γ : ℝ}
    (hγ1 : γ ≤ 1 / 2) (hg : ∀ h, dist h h0 < γ → ∀ w : ℂ, ‖w‖ ≤ γ → 0 ≤ w.im → ∀ a b, a < b →
      2 * w.im ≤ (Zz i j h w b).im - (Zz i j h w a).im) (R : ℝ) :
    ∃ (B : ℝ) (K : ℕ), 0 ≤ B ∧ ∀ h, dist h h0 < γ → ∀ x : Points n, ‖x‖ ≤ R → ∀ w : ℂ, ‖w‖ ≤ γ → 0 < w.im →
      ‖A (tl n x + tm (Zz i j h w))‖ * w.im ^ K ≤ B := by
  obtain ⟨C, K, hC⟩ := hA.gr
  let M : ℝ := ‖tl n‖ * |R| + (‖h0‖ + 2)
  have hM : 0 ≤ M := by positivity
  refine ⟨|C| * (1 + M + M) ^ K, K, by positivity, fun h hh x hx w hw hw0 => ?_⟩
  have hwi : w.im ≤ γ := (le_abs_self _).trans ((Complex.abs_im_le_norm w).trans hw)
  have h1 : ‖Zz i j h w‖ ≤ ‖h0‖ + 2 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
    change ‖(dg i j h a : ℂ) * Complex.I + w * (kk i j a : ℂ)‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have h2 := dg_near he hh a
    have h3 : |h0 a| ≤ ‖h0‖ := norm_le_pi_norm h0 a
    have h4 : |dg i j h a| ≤ |dg i j h a - h0 a| + |h0 a| := by
      have := abs_add_le (dg i j h a - h0 a) (h0 a); rwa [sub_add_cancel] at this
    have h5 : ‖w‖ * |kk i j a| ≤ γ * 1 := mul_le_mul hw (kk_abs i j a) (abs_nonneg _) ((norm_nonneg _).trans hw)
    linarith
  have h2 : ‖tl n x + tm (Zz i j h w)‖ ≤ M := by
    refine (norm_add_le _ _).trans (add_le_add (((tl n).le_opNorm x).trans ?_) ?_)
    · exact mul_le_mul_of_nonneg_left (hx.trans (le_abs_self R)) (norm_nonneg _)
    · change max ‖Zz i j h w‖ ‖(0 : Fin n → Space)‖ ≤ _
      rw [norm_zero]; exact max_le h1 (by positivity)
  have h3 := hC (tl n x + tm (Zz i j h w)).1 (2 * w.im) ⟨by linarith, by linarith⟩ (fun a b hab => by
    change _ ≤ ((tl n x).1 b + Zz i j h w b).im - ((tl n x).1 a + Zz i j h w a).im
    rw [Complex.add_im, Complex.add_im, (geo n).im, (geo n).im]
    linarith [hg h hh w hw hw0.le a b hab]) (tl n x + tm (Zz i j h w)).2
  have h4 : (1 + ‖(tl n x + tm (Zz i j h w)).1‖ + ‖(tl n x + tm (Zz i j h w)).2‖) / (2 * w.im) ≤ (1 + M + M) / w.im := by
    have e1 := (norm_fst_le (tl n x + tm (Zz i j h w))).trans h2
    have e2 := (norm_snd_le (tl n x + tm (Zz i j h w))).trans h2
    gcongr
    linarith
  have h5 : ‖A (tl n x + tm (Zz i j h w))‖ ≤ |C| * ((1 + M + M) / w.im) ^ K := by
    refine h3.trans ?_
    refine mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) h4 K) (by positivity) (abs_nonneg _)
  calc _ ≤ |C| * ((1 + M + M) / w.im) ^ K * w.im ^ K := by gcongr
    _ = _ := by rw [mul_assoc, ← mul_pow, div_mul_cancel₀ _ hw0.ne']

lemma sup_small {f : YangMills.TestFunction} {ε : ℝ} (h : ∀ u, f u ≠ 0 → ‖u‖ < ε) {x : Spacetime} (hx : x ∈ tsupport f) :
    ‖x‖ ≤ ε := by
  have : tsupport (f : Spacetime → ℂ) ⊆ closedBall 0 ε :=
    closure_minimal (fun u hu => by rw [mem_closedBall_zero_iff]; exact (h u hu).le) isClosed_closedBall
  simpa using this hx

/-- The factors of a narrow product are narrow. -/
lemma factor_small {f : Fin n → YangMills.TestFunction} {φ : 𝓢(Points n, ℂ)} {c : ℂ} {ε : ℝ}
    (h1 : ∀ x, φ x = c * Hierarchy.tensorTest f x) (h2 : ∫ v, φ v = 1) (h3 : ∀ v, φ v ≠ 0 → ‖v‖ < ε) (a : Fin n) (u : Spacetime)
    (hu : f a u ≠ 0) : ‖u‖ < ε := by
  classical
  obtain ⟨v, hv⟩ : ∃ v, φ v ≠ 0 := by
    by_contra h; push Not at h; simp [h] at h2
  rw [h1] at hv
  have hc := left_ne_zero_of_mul hv
  have hf := Finset.prod_ne_zero_iff.1 (show ∏ b, f b (v.ofLp b) ≠ 0 from right_ne_zero_of_mul hv)
  let v' : Points n := WithLp.toLp 2 (Function.update v.ofLp a u)
  have h4 : φ v' ≠ 0 := by
    rw [h1]
    refine mul_ne_zero hc (Finset.prod_ne_zero_iff.2 fun b _ => ?_)
    change f b (Function.update v.ofLp a u b) ≠ 0
    by_cases hb : b = a
    · subst hb; rwa [Function.update_self]
    · rw [Function.update_of_ne hb]; exact hf b (Finset.mem_univ b)
  have h5 := PiLp.norm_apply_le v' a
  have h6 : v'.ofLp a = u := Function.update_self a u v.ofLp
  rw [h6] at h5
  exact h5.trans_lt (h3 _ h4)

end Swap

section SwapMain
open scoped ContDiff
variable {n : ℕ} {A1 A2 : (Fin n → ℂ) × (Fin n → Space) → ℂ} {v1 v2 : (Fin n → YangMills.TestFunction) → ℂ}

lemma Zz_edge {i j : Fin n} {h : Fin n → ℝ} (s : ℝ) : Zz i j h s = ih (dg i j h) + (s : ℂ) • fun a => (kk i j a : ℂ) := rfl

/-- The averages of the two halves form one holomorphic function. -/
lemma avg (h1 : Ok A1) (h2 : Ok A2) (b1 : Bv A1 v1) (b2 : Bv A2 v2) {i j : Fin n} (hij : i < j)
    (hsw : ∀ g, FieldSystem.SpacelikeSeparated (g i) (g j) → v1 g = v2 fun a => g (Equiv.swap i j a))
    {h : Fin n → ℝ} {γ r : ℝ} (hr : r < γ) (hγ : 0 < γ)
    (hg : ∀ w : ℂ, ‖w‖ ≤ γ → 0 ≤ w.im → ∀ a b, a < b → 2 * w.im ≤ (Zz i j h w b).im - (Zz i j h w a).im)
    {x : Points n} {ε : ℝ} (hε : 0 < ε)
    (hsp : ∀ y : Spacetime, ‖y - (x.ofLp i - x.ofLp j)‖ ≤ 2 * ε + 2 * γ → y ∈ YangMills.spacelike) :
    ∃ g : ℂ → ℂ, DiffContOnCl ℂ g (ball 0 r) ∧ ∀ w : ℂ, ‖w‖ ≤ r → w.im ≠ 0 →
      ∀ c η, (∀ y, dist y x < ε → ‖aa i j A1 A2 (h, y) w - c‖ ≤ η) → ‖g w - c‖ ≤ η := by
  obtain ⟨φ, c0, f, p1, p2, p3, p4, p5⟩ := bump n hε
  have hfs : ∀ a u, f a u ≠ 0 → ‖u‖ < ε := fun a u => factor_small p1 p2 p4 a u
  let g : Fin n → YangMills.TestFunction := fun a => SchwartzMap.compSubConstCLM ℂ (x.ofLp a) (f a)
  have hgc : ∀ a, HasCompactSupport (g a : Spacetime → ℂ) := fun a => tr_comp _ _ (p5 a)
  let g2 : Fin n → YangMills.TestFunction := fun a => g (Equiv.swap i j a)
  have hgc2 : ∀ a, HasCompactSupport (g2 a : Spacetime → ℂ) := fun a => hgc _
  have hφ : ∀ y, φ (y - x) = c0 * Hierarchy.tensorTest g y := fun y => by rw [p1, tensor_tr]
  let κ : Fin n → ℂ := fun a => (kk i j a : ℂ)
  let u : ℂ → ℂ := fun w => mE (tl n) A1 (cst (Hierarchy.tensorTest g)) (Zz i j h w)
  let v : ℂ → ℂ := fun w => mE (tl n) A2 (cst (Hierarchy.tensorTest g2)) (Zz i j h (-w))
  have hcl : ∀ w : ℂ, ‖w‖ ≤ γ → 0 ≤ w.im → Zz i j h w ∈ closure (Hierarchy.orderedTube n) := fun w hw hw0 =>
    mono_closure fun a b hab => by
      rcases hab.eq_or_lt with rfl | hab
      · exact le_rfl
      · change (Zz i j h w a).im ≤ (Zz i j h w b).im; linarith [hg w hw hw0 a b hab]
  have htu : ∀ w : ℂ, ‖w‖ ≤ γ → 0 < w.im → Zz i j h w ∈ Hierarchy.orderedTube n := fun w hw hw0 a b hab => by
    change (Zz i j h w a).im < (Zz i j h w b).im; linarith [hg w hw hw0.le a b hab]
  have du : DifferentiableOn ℂ u (ball 0 γ ∩ {w | 0 ≤ w.im}) := fun w hw =>
    (lineD (geo n) h1 (tens_tst hgc).cls (ih (dg i j h)) κ (fun z hz => hcl z (by simpa using (mem_ball_zero_iff.1 hz.1).le) hz.2) hw).differentiableWithinAt
  have dv : DifferentiableOn ℂ v (ball 0 γ ∩ {w | w.im ≤ 0}) := fun w hw => by
    have e : ∀ z : ℂ, Zz i j h (-z) = ih (dg i j h) + z • -κ := fun z => by simp only [Zz, κ]; rw [neg_smul, smul_neg]
    have h3 := lineD (geo n) h2 (tens_tst hgc2).cls (ih (dg i j h)) (-κ) (D := ball 0 γ ∩ {w | w.im ≤ 0}) (fun z hz => by
      rw [← e]
      have hz2 : z.im ≤ 0 := hz.2
      exact hcl (-z) (by rw [norm_neg]; exact (mem_ball_zero_iff.1 hz.1).le) (by simpa using hz2)) hw
    simp only [← e] at h3
    exact h3.differentiableWithinAt
  have hkk : ∀ a, kk i j (Equiv.swap i j a) = -kk i j a := fun a => by
    rcases eq_or_ne a i with rfl | h3
    · rw [Equiv.swap_apply_left]; simp [kk, hij.ne]
    · rcases eq_or_ne a j with rfl | h4
      · rw [Equiv.swap_apply_right]; simp [kk, hij.ne]
      · rw [Equiv.swap_apply_of_ne_of_ne h3 h4]; simp [kk, h3, h4]
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have hm : Monotone (dg i j h) := fun a b hab => by
    rcases hab.eq_or_lt with rfl | hab
    · exact le_rfl
    · have := hg 0 (by rw [norm_zero]; exact hγ.le) (by simp) a b hab
      rw [Zz_im, Zz_im] at this; simp at this; exact this
  have huv : ∀ s : ℝ, (s : ℂ) ∈ ball (0 : ℂ) γ → u s = v s := fun s hs => by
    have hsγ : |s| < γ := by simpa using hs
    have hz : ih (dg i j h) ∈ closure (Hierarchy.orderedTube n) := mono_closure fun a b hab => by
      change (ih (dg i j h) a).im ≤ (ih (dg i j h) b).im
      simpa [ih] using hm hab
    have hκ : ∀ a, (κ a).im = 0 := fun a => Complex.ofReal_im _
    have e1 := mE_shift (geo n) h1 (tens_tst hgc) hκ (Kt (kk i j)) (tl_Kt _) s hz
    have e2 := mE_shift (geo n) h2 (tens_tst hgc2) hκ (Kt (kk i j)) (tl_Kt _) (-s) hz
    have e3 : ∀ (s : ℝ) (g : Fin n → YangMills.TestFunction), (fun x => Hierarchy.tensorTest g (x - s • Kt (kk i j))) =
        Hierarchy.tensorTest fun a => SchwartzMap.compSubConstCLM ℂ (s • kk i j a • e0) (g a) := fun s g =>
      funext fun x => tensor_tr (s • Kt (kk i j)) g x
    rw [e3] at e1 e2
    have hdg : dg i j h i = dg i j h j := by simp [dg]
    have key := edge_eq h1 h2 b1 b2 hsw hm hdg (g := fun a => SchwartzMap.compSubConstCLM ℂ (s • kk i j a • e0) (g a))
      (fun a => tr_comp _ _ (hgc a)) (fun y hy z hz => by
        have y1 := sup_small (hfs i) (sup_shift _ _ (sup_shift _ _ hy))
        have z1 := sup_small (hfs j) (sup_shift _ _ (sup_shift _ _ hz))
        have n1 : ∀ a, ‖s • kk i j a • e0‖ ≤ γ := fun a => by
          rw [norm_smul, norm_smul, he0, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
          nlinarith [kk_abs i j a, abs_nonneg s, abs_nonneg (kk i j a)]
        refine hsp _ ?_
        have e4 : y - z - (x.ofLp i - x.ofLp j) = (y - s • kk i j i • e0 - x.ofLp i) - (z - s • kk i j j • e0 - x.ofLp j) +
            (s • kk i j i • e0 - s • kk i j j • e0) := by abel
        rw [e4]
        refine (norm_add_le _ _).trans ?_
        have := norm_sub_le (y - s • kk i j i • e0 - x.ofLp i) (z - s • kk i j j • e0 - x.ofLp j)
        have := norm_sub_le (s • kk i j i • e0) (s • kk i j j • e0)
        linarith [n1 i, n1 j])
    have e5 : (fun a => SchwartzMap.compSubConstCLM ℂ (s • kk i j (Equiv.swap i j a) • e0) (g (Equiv.swap i j a))) =
        fun a => SchwartzMap.compSubConstCLM ℂ (-s • kk i j a • e0) (g2 a) := funext fun a => by
      rw [hkk, neg_smul, smul_neg, neg_smul]
    rw [e5] at key
    have e6 : v s = mE (tl n) A2 (cst (Hierarchy.tensorTest g2)) (ih (dg i j h) + ((-s : ℝ) : ℂ) • κ) := by
      simp only [v, Zz, κ]; push_cast; rfl
    rw [e6, e2, ← key]
    exact e1
  let G : ℂ → ℂ := fun w => c0 * if 0 ≤ w.im then u w else v w
  have hG : DifferentiableOn ℂ G (ball 0 γ) := (half isOpen_ball du dv huv).const_mul c0
  refine ⟨G, DifferentiableOn.diffContOnCl (hG.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball hr))), ?_⟩
  intro w hw hw0 c η hη
  have hwγ : ‖w‖ ≤ γ := hw.trans hr.le
  let q : Points n → ℂ := fun y => aa i j A1 A2 (h, y) w
  have hq : Continuous q := by
    rcases lt_or_gt_of_ne hw0 with h3 | h3
    · have e : q = fun y => A2 (tl n (pm i j y) + tm (Zz i j h (-w))) := funext fun y => if_neg (not_lt.2 h3.le)
      rw [e]
      exact h2.sm.continuousOn.comp_continuous (((tl n).continuous.comp (pm i j).continuous).add continuous_const)
        fun y => arg_mem _ (htu _ (by rwa [norm_neg]) (by simpa using h3))
    · have e : q = fun y => A1 (tl n y + tm (Zz i j h w)) := funext fun y => if_pos h3
      rw [e]
      exact h1.sm.continuousOn.comp_continuous ((tl n).continuous.add continuous_const) fun y => arg_mem _ (htu _ hwγ h3)
  have hGw : G w = ∫ y, q y * φ (y - x) := by
    have e0 : ∀ y, q y * φ (y - x) = c0 * (q y * Hierarchy.tensorTest g y) := fun y => by rw [hφ]; ring
    simp only [e0]
    rw [integral_const_mul]
    simp only [G]
    congr 1
    rcases lt_or_gt_of_ne hw0 with h3 | h3
    · rw [if_neg (not_le.2 h3)]
      simp only [v]
      rw [mE_eq (geo n) h2 (tens_tst hgc2).cls (htu _ (by rwa [norm_neg]) (by simpa using h3)),
        ← pm_int i j fun y => q y * Hierarchy.tensorTest g y]
      unfold Sm cst
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      have e : q (pm i j y) = A2 (tl n y + tm (Zz i j h (-w))) := by
        refine (if_neg (not_lt.2 h3.le)).trans ?_
        rw [pm_pm]
      simp only [e, tensor_pm]; rfl
    · rw [if_pos h3.le]
      simp only [u]
      rw [mE_eq (geo n) h1 (tens_tst hgc).cls (htu _ hwγ h3)]
      unfold Sm cst
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      have e : q y = A1 (tl n y + tm (Zz i j h w)) := if_pos h3
      simp only [e]
  have hψc : Continuous fun y => φ (y - x) := φ.continuous.comp (continuous_id.sub continuous_const)
  have hψs : HasCompactSupport fun y => φ (y - x) := by
    have : (fun y => φ (y - x)) = fun y => c0 * Hierarchy.tensorTest g y := funext hφ
    rw [this]; exact (tensor_compact hgc).mul_left
  have i0 := hψc.integrable_of_hasCompactSupport hψs (μ := volume)
  have i1 : Integrable fun y => q y * φ (y - x) := (hq.mul hψc).integrable_of_hasCompactSupport hψs.mul_left
  have t1 : ∫ y, φ (y - x) = 1 := by rw [integral_sub_right_eq_self (fun y => φ y) x, p2]
  have t2 : ∫ y, ‖φ (y - x)‖ = 1 := by rw [integral_sub_right_eq_self (fun y => ‖φ y‖) x, p3]
  have hd : G w - c = ∫ y, (q y - c) * φ (y - x) := by
    simp only [sub_mul]
    rw [integral_sub i1 (i0.const_mul c), integral_const_mul, t1, mul_one, hGw]
  rw [hd]
  calc _ ≤ ∫ y, η * ‖φ (y - x)‖ := by
        refine norm_integral_le_of_norm_le (i0.norm.const_mul η) (Eventually.of_forall fun y => ?_)
        rw [norm_mul]
        by_cases hy : φ (y - x) = 0
        · rw [hy, norm_zero, mul_zero, mul_zero]
        · exact mul_le_mul_of_nonneg_right (hη y (by rw [dist_eq_norm]; exact p4 _ hy)) (norm_nonneg _)
    _ = η := by rw [integral_const_mul, t2, mul_one]

/-- **Exchange of two neighbours at equal times.** -/
theorem exchange (H : HilbertSpace) (L : FieldLabels) (T : WightmanTheory H L) (hT : T.Axioms)
    (G : ∀ n, (Fin n → L.carrier) → (Fin n → ℂ) → (Fin n → Space) → ℂ)
    (ha : ∀ n (l : Fin n → L.carrier) (X : Fin n → Space),
      DifferentiableOn ℂ (fun z => G n l z X) (Hierarchy.orderedTube n))
    (hsm : ∀ n (l : Fin n → L.carrier), ContDiffOn ℝ ∞ (fun p : (Fin n → ℂ) × (Fin n → Space) =>
      G n l p.1 p.2) (Hierarchy.orderedTube n ×ˢ univ))
    (hg : ∀ n (l : Fin n → L.carrier), ∃ (A : ℝ) (K : ℕ), ∀ (z : Fin n → ℂ), ∀ δ ∈ Ioc (0 : ℝ) 1,
      (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X : Fin n → Space,
        ‖G n l z X‖ ≤ A * ((1 + ‖z‖ + ‖X‖) / δ) ^ K)
    (hb : ∀ n (l : Fin n → L.carrier) (height : Fin n → ℝ), StrictMono height →
      ∀ tests : Fin n → YangMills.TestFunction,
      Tendsto (fun r => ∫ x : Points n, G n l (Hierarchy.complexShift r height x)
        (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x) (𝓝[>] 0)
        (𝓝 (T.fields.vacuumExpectation l tests)))
    (n : ℕ) (l : Fin n → L.carrier) (i j : Fin n) (hij : i.val + 1 = j.val) (p : (Fin n → ℝ) × (Fin n → Space))
    (hs : ∀ a b, a < b → ¬ (a = i ∧ b = j) → p.1 a < p.1 b) (he : p.1 i = p.1 j) (hX : p.2 i ≠ p.2 j) :
    ∃ w, Tendsto (fun p : (Fin n → ℝ) × (Fin n → Space) => G n l (fun k => p.1 k * Complex.I) p.2)
        (𝓝[{p | StrictMono p.1}] p) (𝓝 w) ∧
      Tendsto (fun p : (Fin n → ℝ) × (Fin n → Space) => G n (l ∘ Equiv.swap i j)
        (fun k => p.1 (Equiv.swap i j k) * Complex.I) (p.2 ∘ Equiv.swap i j))
        (𝓝[{p | StrictMono (p.1 ∘ Equiv.swap i j)}] p) (𝓝 w) := by
  have hlt : i < j := Fin.lt_def.2 (by omega)
  let A1 : (Fin n → ℂ) × (Fin n → Space) → ℂ := fun q => G n l q.1 q.2
  let A2 : (Fin n → ℂ) × (Fin n → Space) → ℂ := fun q => G n (l ∘ Equiv.swap i j) q.1 q.2
  have hO : ∀ l : Fin n → L.carrier, Ok (fun q : (Fin n → ℂ) × (Fin n → Space) => G n l q.1 q.2) := fun l =>
    ⟨hsm n l, ha n l, hg n l⟩
  have hB : ∀ l : Fin n → L.carrier, Bv (fun q : (Fin n → ℂ) × (Fin n → Space) => G n l q.1 q.2)
      (T.fields.vacuumExpectation l) := fun l g h hh => (hb n l h hh g).congr fun r => (Sm_vev _ r h g).symm
  have h1 : Ok A1 := hO _
  have h2 : Ok A2 := hO _
  obtain ⟨γ0, hγ0, hγ1, hgap⟩ := gap hlt hs he
  let x0 : Points n := pxx p.2
  have hsp0 : x0.ofLp i - x0.ofLp j ∈ YangMills.spacelike := by
    have e : x0.ofLp i - x0.ofLp j = sv (p.2 i) - sv (p.2 j) := rfl
    have e1 : YangMills.time (sv (p.2 i) - sv (p.2 j)) = 0 := by
      rw [← tc_apply, map_sub, tc_apply, tc_apply, show YangMills.time (sv (p.2 i)) = 0 from sv_time _,
        show YangMills.time (sv (p.2 j)) = 0 from sv_time _, sub_zero]
    have e2 : YangMills.spatial (sv (p.2 i) - sv (p.2 j)) = p.2 i - p.2 j := by
      ext a
      change sv (p.2 i) a.castSucc - sv (p.2 j) a.castSucc = p.2 i a - p.2 j a
      rw [sv_space, sv_space]
    change YangMills.minkowskiSquare _ < 0
    rw [e, YangMills.minkowskiSquare, e1, e2]
    have : 0 < ‖p.2 i - p.2 j‖ := norm_pos_iff.2 (sub_ne_zero.2 hX)
    nlinarith
  have hop : IsOpen YangMills.spacelike := by
    have : Continuous fun x : Spacetime => YangMills.minkowskiSquare x := by
      simp only [mink4, ← tc_apply]; fun_prop
    exact isOpen_lt this continuous_const
  obtain ⟨ρ0, hρ0, hball⟩ := Metric.isOpen_iff.1 hop _ hsp0
  let γ := min γ0 (ρ0 / 8)
  have hγ : 0 < γ := lt_min hγ0 (by positivity)
  have g0 : γ ≤ γ0 := min_le_left _ _
  have g1 : γ ≤ ρ0 / 8 := min_le_right _ _
  have hgap' : ∀ h, dist h p.1 < γ → ∀ w : ℂ, ‖w‖ ≤ γ → 0 ≤ w.im → ∀ a b, a < b →
      2 * w.im ≤ (Zz i j h w b).im - (Zz i j h w a).im := fun h hh w hw => hgap h (hh.trans_le g0) w (hw.trans g0)
  obtain ⟨B1, K1, hB1, k1⟩ := half_bd h1 he (g0.trans hγ1) hgap' (‖x0‖ + 1)
  obtain ⟨B2, K2, hB2, k2⟩ := half_bd h2 he (g0.trans hγ1) hgap' (‖x0‖ + 1)
  have hp1 : γ ≤ 1 / 2 := g0.trans hγ1
  have htu : ∀ h, dist h p.1 < γ → ∀ w : ℂ, ‖w‖ ≤ γ → 0 < w.im → Zz i j h w ∈ Hierarchy.orderedTube n :=
    fun h hh w hw hw0 a b hab => by
      change (Zz i j h w a).im < (Zz i j h w b).im; linarith [hgap' h hh w hw hw0.le a b hab]
  have hd : ∀ q : (Fin n → ℝ) × Points n, dist q (p.1, x0) < γ → dist q.1 p.1 < γ ∧ dist q.2 x0 < γ := fun q hq =>
    max_lt_iff.1 hq
  obtain ⟨W, hW⟩ := glue (q0 := (p.1, x0)) (a := aa i j A1 A2) (r := γ / 2) (B := B1 + B2) (K := K1 + K2) (half_pos hγ) hγ
    (fun q hq w hw hw0 => by
      obtain ⟨d1, d2⟩ := hd q hq
      have hn : ‖q.2‖ ≤ ‖x0‖ + 1 := by
        have := norm_sub_norm_le q.2 x0
        rw [dist_eq_norm] at d2; linarith
      have hw' : ‖w‖ ≤ γ := by linarith
      have hi : |w.im| ≤ 1 := by linarith [Complex.abs_im_le_norm w]
      have hi1 : ∀ K, |w.im| ^ K ≤ 1 := fun K => pow_le_one₀ (abs_nonneg _) hi
      rcases lt_or_gt_of_ne hw0 with h3 | h3
      · have e : aa i j A1 A2 q w = A2 (tl n (pm i j q.2) + tm (Zz i j q.1 (-w))) := if_neg (not_lt.2 h3.le)
        have := k2 q.1 d1 (pm i j q.2) (by rwa [(pm i j).norm_map]) (-w) (by rwa [norm_neg]) (by simpa using h3)
        rw [e, pow_add, abs_of_neg h3]
        rw [Complex.neg_im] at this
        have h4 := hi1 K1
        rw [abs_of_neg h3] at h4
        have h5 : 0 ≤ (-w.im) ^ K1 := pow_nonneg (by linarith) _
        nlinarith
      · have e : aa i j A1 A2 q w = A1 (tl n q.2 + tm (Zz i j q.1 w)) := if_pos h3
        have := k1 q.1 d1 q.2 hn w hw' h3
        rw [e, pow_add, abs_of_pos h3]
        have h4 := hi1 K2
        rw [abs_of_pos h3] at h4
        have h5 : 0 ≤ w.im ^ K2 := pow_nonneg h3.le _
        nlinarith)
    (fun q hq w hw hw0 => by
      obtain ⟨d1, d2⟩ := hd q hq
      have hw' : ‖w‖ ≤ γ := by linarith
      rcases lt_or_gt_of_ne hw0 with h3 | h3
      · have m := arg_mem (pm i j q.2) (htu q.1 d1 (-w) (by rwa [norm_neg]) (by simpa using h3))
        have c1 := h2.sm.continuousOn.continuousAt ((Om_open n (S := Fin n → Space)).mem_nhds m)
        have c2 : Continuous fun z : ((Fin n → ℝ) × Points n) × ℂ => tl n (pm i j z.1.2) + tm (S := Fin n → Space) (Zz i j z.1.1 (-z.2)) :=
          ((tl n).continuous.comp ((pm i j).continuous.comp (by fun_prop))).add
            (tm_cont ((Zz_cont i j).comp (f := fun z : ((Fin n → ℝ) × Points n) × ℂ => (z.1.1, -z.2)) (by fun_prop)))
        refine (ContinuousAt.comp (x := (q, w)) (f := fun z : ((Fin n → ℝ) × Points n) × ℂ => tl n (pm i j z.1.2) + tm (S := Fin n → Space) (Zz i j z.1.1 (-z.2)))
          (g := A2) c1 c2.continuousAt).congr ?_
        have o : IsOpen {z : ((Fin n → ℝ) × Points n) × ℂ | z.2.im < 0} := isOpen_lt (by fun_prop) continuous_const
        filter_upwards [o.mem_nhds (show (q, w).2.im < 0 from h3)] with z hz
        exact (if_neg (not_lt.2 (le_of_lt hz))).symm
      · have m := arg_mem q.2 (htu q.1 d1 w hw' h3)
        have c1 := h1.sm.continuousOn.continuousAt ((Om_open n (S := Fin n → Space)).mem_nhds m)
        have c2 : Continuous fun z : ((Fin n → ℝ) × Points n) × ℂ => tl n z.1.2 + tm (S := Fin n → Space) (Zz i j z.1.1 z.2) :=
          ((tl n).continuous.comp (by fun_prop)).add
            (tm_cont ((Zz_cont i j).comp (f := fun z : ((Fin n → ℝ) × Points n) × ℂ => (z.1.1, z.2)) (by fun_prop)))
        refine (ContinuousAt.comp (x := (q, w)) (f := fun z : ((Fin n → ℝ) × Points n) × ℂ => tl n z.1.2 + tm (S := Fin n → Space) (Zz i j z.1.1 z.2))
          (g := A1) c1 c2.continuousAt).congr ?_
        have o : IsOpen {z : ((Fin n → ℝ) × Points n) × ℂ | 0 < z.2.im} := isOpen_lt continuous_const (by fun_prop)
        filter_upwards [o.mem_nhds (show 0 < (q, w).2.im from h3)] with z hz
        exact (if_pos hz).symm)
    (fun q hq ε hε => by
      obtain ⟨d1, d2⟩ := hd q hq
      obtain ⟨g, k3, k4⟩ := avg h1 h2 (hB l) (hB (l ∘ Equiv.swap i j)) hlt
        (fun g hg => vev_swap T hT l g hij hg) (h := q.1) (γ := γ) (r := γ / 2) (by linarith) hγ (hgap' q.1 d1) (x := q.2)
        (ε := min ε (ρ0 / 8)) (lt_min hε (by positivity)) (fun y hy => hball (by
          rw [mem_ball, dist_eq_norm]
          have n1 : ∀ a, ‖q.2.ofLp a - x0.ofLp a‖ ≤ γ := fun a => by
            have := PiLp.norm_apply_le (q.2 - x0) a
            rw [dist_eq_norm] at d2
            exact this.trans d2.le
          have e : y - (x0.ofLp i - x0.ofLp j) = (y - (q.2.ofLp i - q.2.ofLp j)) +
            ((q.2.ofLp i - x0.ofLp i) - (q.2.ofLp j - x0.ofLp j)) := by abel
          rw [e]
          have t1 := norm_add_le (y - (q.2.ofLp i - q.2.ofLp j)) ((q.2.ofLp i - x0.ofLp i) - (q.2.ofLp j - x0.ofLp j))
          have t2 := norm_sub_le (q.2.ofLp i - x0.ofLp i) (q.2.ofLp j - x0.ofLp j)
          have t3 := min_le_right ε (ρ0 / 8)
          have hγs : γ ≤ ρ0 / 8 := g1
          have : ‖y - (x0.ofLp i - x0.ofLp j)‖ ≤ 6 * (ρ0 / 8) := by rw [e]; linarith [n1 i, n1 j]
          rw [← e]; linarith))
      refine ⟨g, k3, fun w hw hw0 c η hη => k4 w hw hw0 c η fun y hy => hη (q.1, y) ?_⟩
      change max (dist q.1 q.1) (dist y q.2) < ε
      rw [dist_self]; exact max_lt hε (hy.trans_le (min_le_left _ _)))
  let Ψ : (Fin n → ℝ) × (Fin n → Space) → ((Fin n → ℝ) × Points n) × ℂ := fun p =>
    ((p.1, pxx p.2), (((p.1 j - p.1 i) / 2 : ℝ) : ℂ) * Complex.I)
  have hΨ : Continuous Ψ := by
    refine (continuous_fst.prodMk (pxx_cont.comp continuous_snd)).prodMk ?_
    fun_prop
  have hΨ0 : Ψ p = ((p.1, x0), 0) := by simp [Ψ, he, x0]
  have him : ∀ p' : (Fin n → ℝ) × (Fin n → Space), (Ψ p').2.im = (p'.1 j - p'.1 i) / 2 := fun p' => by
    change ((((p'.1 j - p'.1 i) / 2 : ℝ) : ℂ) * Complex.I).im = _; simp
  have ht : ∀ s : Set ((Fin n → ℝ) × (Fin n → Space)), (∀ p' ∈ s, p'.1 j - p'.1 i ≠ 0) →
      Tendsto (fun p' => aa i j A1 A2 (Ψ p').1 (Ψ p').2) (𝓝[s] p) (𝓝 W) := fun s hs => by
    refine hW.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · rw [← hΨ0]; exact (hΨ.tendsto p).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with p' hp'
      change (Ψ p').2.im ≠ 0
      rw [him]; exact div_ne_zero (hs p' hp') two_ne_zero
  have hZ1 : ∀ (h : Fin n → ℝ) a, Zz i j h ((((h j - h i) / 2 : ℝ) : ℂ) * Complex.I) a = h a * Complex.I := fun h a => by
    change (dg i j h a : ℂ) * Complex.I + ((((h j - h i) / 2 : ℝ) : ℂ) * Complex.I) * (kk i j a : ℂ) = _
    rcases eq_or_ne a i with rfl | h3
    · simp only [dg, kk, hlt.ne, true_or, if_true, if_false]; push_cast; ring
    · rcases eq_or_ne a j with rfl | h4
      · simp only [dg, kk, or_true, if_true]; push_cast; ring
      · simp only [dg, kk, h3, h4, or_self, if_false]; push_cast; ring
  have hZ2 : ∀ (h : Fin n → ℝ) a, Zz i j h (-((((h j - h i) / 2 : ℝ) : ℂ) * Complex.I)) a = h (Equiv.swap i j a) * Complex.I := fun h a => by
    change (dg i j h a : ℂ) * Complex.I + (-((((h j - h i) / 2 : ℝ) : ℂ) * Complex.I)) * (kk i j a : ℂ) = _
    rcases eq_or_ne a i with rfl | h3
    · rw [Equiv.swap_apply_left]; simp only [dg, kk, hlt.ne, true_or, if_true, if_false]; push_cast; ring
    · rcases eq_or_ne a j with rfl | h4
      · rw [Equiv.swap_apply_right]; simp only [dg, kk, or_true, if_true]; push_cast; ring
      · rw [Equiv.swap_apply_of_ne_of_ne h3 h4]; simp only [dg, kk, h3, h4, or_self, if_false]; push_cast; ring
  refine ⟨W, (ht {p | StrictMono p.1} fun p' hp' => (sub_pos.2 (hp' hlt)).ne').congr' ?_, (ht {p | StrictMono (p.1 ∘ Equiv.swap i j)} fun p' hp' => ?_).congr' ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with p' hp'
    have h3 : 0 < (Ψ p').2.im := by rw [him]; exact half_pos (sub_pos.2 (hp' hlt))
    refine (if_pos h3).trans ?_
    have e : tl n (Ψ p').1.2 + tm (Zz i j (Ψ p').1.1 (Ψ p').2) = (fun k => (p'.1 k : ℂ) * Complex.I, p'.2) := by
      change tl n (pxx p'.2) + _ = _
      rw [tl_pxx]
      exact Prod.ext ((zero_add _).trans (funext (hZ1 p'.1))) (add_zero _)
    rw [e]
  · have := hp' hlt
    simp only [Function.comp, Equiv.swap_apply_left, Equiv.swap_apply_right] at this
    exact (sub_neg.2 this).ne
  · filter_upwards [self_mem_nhdsWithin] with p' hp'
    have h4 := hp' hlt
    simp only [Function.comp, Equiv.swap_apply_left, Equiv.swap_apply_right] at h4
    have h3 : (Ψ p').2.im < 0 := by rw [him]; linarith
    refine (if_neg (not_lt.2 h3.le)).trans ?_
    have e : tl n (pm i j (Ψ p').1.2) + tm (Zz i j (Ψ p').1.1 (-(Ψ p').2)) =
        (fun k => (p'.1 (Equiv.swap i j k) : ℂ) * Complex.I, p'.2 ∘ Equiv.swap i j) := by
      change tl n (pm i j (pxx p'.2)) + _ = _
      rw [pm_pxx, tl_pxx]
      exact Prod.ext ((zero_add _).trans (funext (hZ2 p'.1))) (add_zero _)
    rw [e]

end SwapMain

end

end OMA.YMExchange

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R1_H1_R2.H3 :=
  fun H L T hT G ha hsm hg hb n l i j hij p hs he hX => OMA.YMExchange.exchange H L T hT G ha hsm hg hb n l i j hij p hs he hX
