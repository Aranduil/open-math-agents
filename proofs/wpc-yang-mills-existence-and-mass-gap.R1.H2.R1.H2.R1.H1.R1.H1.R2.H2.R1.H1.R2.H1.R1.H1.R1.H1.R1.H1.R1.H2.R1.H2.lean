import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

-- Step wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1
-- Credit: @vince-gonzalez

/-!
# The kernel theorem for tempered distributions

Fix a window `φ`. A wave packet is `φ` moved to a position and a momentum (`packet`).

1. A test is the integral of its wave packets (`rebuild`). The coefficients decay in the position
   directly, and in the momentum by the same estimate for the Fourier transform (`coef_decay`).
   Seminorms of wave packets grow at most like a power (`packet_growth`).
2. A tempered functional passes under an integral of tests (`weak_int`). Hence a multilinear form
   with a joint seminorm bound is the integral of its values on tuples of packets (`multi`).
3. The coefficients of a product are products of coefficients (`coef_tensor`). So the form is given
   by the distribution that integrates the coefficients of a test in all variables against the
   values of the form on tuples of packets (`kernel`).
-/

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Metric SchwartzMap
open scoped Topology ContDiff

noncomputable section

namespace OMA.YMKernel

section Translate
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma split_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    (a + b) ^ k ≤ (1 + b) ^ k * (a ^ k + 1) := by
  have h1 : a + b ≤ (1 + b) * max a 1 := by
    have h2 := le_max_left a 1
    have h3 := le_max_right a 1
    nlinarith
  refine (pow_le_pow_left₀ (by positivity) h1 k).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases max_choice a 1 with h | h
  · rw [h]; linarith
  · rw [h, one_pow]; linarith [pow_nonneg ha k]

/-- Decay of a derivative at a nearby point. -/
lemma near_decay (F : 𝓢(E, ℂ)) (k m : ℕ) {x y : E} {c : ℝ} (hc : 0 ≤ c) (h : ‖x‖ ≤ ‖y‖ + c) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ m F y‖ ≤
      (1 + c) ^ k * (SchwartzMap.seminorm ℂ k m F + SchwartzMap.seminorm ℂ 0 m F) := by
  have h1 := SchwartzMap.le_seminorm ℂ k m F y
  have h2 := SchwartzMap.le_seminorm ℂ 0 m F y
  rw [pow_zero, one_mul] at h2
  have h3 : ‖x‖ ^ k ≤ (1 + c) ^ k * (‖y‖ ^ k + 1) :=
    (pow_le_pow_left₀ (norm_nonneg x) h k).trans (split_pow (norm_nonneg y) hc k)
  calc _ ≤ ((1 + c) ^ k * (‖y‖ ^ k + 1)) * ‖iteratedFDeriv ℝ m F y‖ :=
        mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
    _ = (1 + c) ^ k * (‖y‖ ^ k * ‖iteratedFDeriv ℝ m F y‖ + ‖iteratedFDeriv ℝ m F y‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)

lemma tr_iter (F : 𝓢(E, ℂ)) (m : ℕ) (v x : E) :
    iteratedFDeriv ℝ m (⇑(SchwartzMap.compSubConstCLM ℂ v F)) x = iteratedFDeriv ℝ m F (x - v) := by
  have h : (⇑(SchwartzMap.compSubConstCLM ℂ v F) : E → ℂ) = fun x => F (x - v) := rfl
  rw [h, iteratedFDeriv_comp_sub]

/-- Translation costs a power of the distance. -/
lemma tr_semi (F : 𝓢(E, ℂ)) (k m : ℕ) (v : E) :
    SchwartzMap.seminorm ℂ k m (SchwartzMap.compSubConstCLM ℂ v F) ≤
      (1 + ‖v‖) ^ k * (SchwartzMap.seminorm ℂ k m F + SchwartzMap.seminorm ℂ 0 m F) := by
  refine SchwartzMap.seminorm_le_bound ℂ k m _ (by positivity) fun x => ?_
  rw [tr_iter]
  refine near_decay F k m (norm_nonneg v) ?_
  have := norm_add_le (x - v) v
  rwa [sub_add_cancel] at this

lemma tr_small (F : 𝓢(E, ℂ)) (k m : ℕ) (v : E) :
    SchwartzMap.seminorm ℂ k m (SchwartzMap.compSubConstCLM ℂ v F - F) ≤
      (1 + ‖v‖) ^ k * (SchwartzMap.seminorm ℂ k (m + 1) F + SchwartzMap.seminorm ℂ 0 (m + 1) F) *
        ‖v‖ := by
  refine SchwartzMap.seminorm_le_bound ℂ k m _ (by positivity) fun x => ?_
  have h6 : iteratedFDeriv ℝ m (⇑(SchwartzMap.compSubConstCLM ℂ v F - F)) x =
      iteratedFDeriv ℝ m F (x - v) - iteratedFDeriv ℝ m F x := by
    have h7 : (⇑(SchwartzMap.compSubConstCLM ℂ v F - F) : E → ℂ) =
        ⇑(SchwartzMap.compSubConstCLM ℂ v F) - ⇑F := rfl
    rw [h7, iteratedFDeriv_sub_apply ((SchwartzMap.compSubConstCLM ℂ v F).smooth m).contDiffAt
      (F.smooth m).contDiffAt, tr_iter]
  rw [h6]
  have hd : Differentiable ℝ (iteratedFDeriv ℝ m F) :=
    (F.smooth ⊤).differentiable_iteratedFDeriv (by exact_mod_cast ENat.coe_lt_top m)
  by_cases hx : ‖x‖ ^ k = 0
  · rw [hx, zero_mul]; positivity
  have hx0 : 0 < ‖x‖ ^ k := lt_of_le_of_ne (by positivity) (Ne.symm hx)
  set D := (1 + ‖v‖) ^ k * (SchwartzMap.seminorm ℂ k (m + 1) F + SchwartzMap.seminorm ℂ 0 (m + 1) F)
  have h1 := (convex_segment x (x - v)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := iteratedFDeriv ℝ m F) (C := D / ‖x‖ ^ k) (fun y _ => hd y) (fun y hy => by
      rw [norm_fderiv_iteratedFDeriv, le_div_iff₀ hx0, mul_comm]
      refine near_decay F k (m + 1) (norm_nonneg v) ?_
      have h2 : ‖x - y‖ ≤ ‖v‖ := by
        have h3 := norm_sub_le_of_mem_segment hy
        rw [sub_sub_cancel_left, norm_neg] at h3
        rwa [norm_sub_rev]
      have := norm_add_le (x - y) y
      rw [sub_add_cancel] at this
      linarith) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  rw [sub_sub_cancel_left, norm_neg, div_mul_eq_mul_div, le_div_iff₀ hx0, mul_comm] at h1
  exact h1

lemma tr_cont (F : 𝓢(E, ℂ)) : Continuous fun v : E => SchwartzMap.compSubConstCLM ℂ v F := by
  refine continuous_iff_continuousAt.2 fun b => ?_
  refine ((schwartz_withSeminorms ℂ E ℂ).tendsto_nhds _ _).2 fun ⟨k, m⟩ ε hε => ?_
  let G := SchwartzMap.compSubConstCLM ℂ b F
  have h1 : Tendsto (fun a : E => (1 + ‖a - b‖) ^ k *
      (SchwartzMap.seminorm ℂ k (m + 1) G + SchwartzMap.seminorm ℂ 0 (m + 1) G) * ‖a - b‖)
      (𝓝 b) (𝓝 0) := by
    have : Continuous fun a : E => (1 + ‖a - b‖) ^ k *
      (SchwartzMap.seminorm ℂ k (m + 1) G + SchwartzMap.seminorm ℂ 0 (m + 1) G) * ‖a - b‖ := by
      fun_prop
    simpa using this.tendsto b
  filter_upwards [h1.eventually (gt_mem_nhds hε)] with a ha
  refine lt_of_le_of_lt ?_ ha
  have h2 : SchwartzMap.compSubConstCLM ℂ a F = SchwartzMap.compSubConstCLM ℂ (a - b) G := by
    ext x
    simp only [G, SchwartzMap.compSubConstCLM_apply]
    congr 1
    abel
  change SchwartzMap.seminorm ℂ k m (SchwartzMap.compSubConstCLM ℂ a F - G) ≤ _
  rw [h2]
  exact tr_small G k m (a - b)

/-- A tempered distribution grows at most like a power under translations. -/
lemma dist_growth (Λ : 𝓢(E, ℂ) →L[ℂ] ℂ) : ∃ (K : ℕ) (q : Seminorm ℂ 𝓢(E, ℂ)), Continuous q ∧
    ∀ v F, ‖Λ (SchwartzMap.compSubConstCLM ℂ v F)‖ ≤ (1 + ‖v‖) ^ K * q F := by
  obtain ⟨s, C, _, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ E ℂ)
    ((normSeminorm ℂ ℂ).comp Λ.toLinearMap) (continuous_norm.comp Λ.continuous)
  let q : Seminorm ℂ 𝓢(E, ℂ) := C • ∑ i ∈ s,
    (SchwartzMap.seminorm ℂ i.1 i.2 + SchwartzMap.seminorm ℂ 0 i.2)
  have hq : ∀ F, q F = C * ∑ i ∈ s,
      (SchwartzMap.seminorm ℂ i.1 i.2 F + SchwartzMap.seminorm ℂ 0 i.2 F) := by
    intro F
    have h1 : ∀ r : Finset (ℕ × ℕ), (∑ i ∈ r, (SchwartzMap.seminorm ℂ i.1 i.2 +
        SchwartzMap.seminorm ℂ 0 i.2) : Seminorm ℂ 𝓢(E, ℂ)) F =
        ∑ i ∈ r, (SchwartzMap.seminorm ℂ i.1 i.2 F + SchwartzMap.seminorm ℂ 0 i.2 F) := by
      intro r
      induction r using Finset.induction_on with
      | empty => simp
      | insert i r hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]; rfl
    rw [← h1]
    rfl
  refine ⟨s.sup Prod.fst, q, ?_, fun v F => ?_⟩
  · have : (⇑q : 𝓢(E, ℂ) → ℝ) = fun F => C * ∑ i ∈ s,
      (SchwartzMap.seminorm ℂ i.1 i.2 F + SchwartzMap.seminorm ℂ 0 i.2 F) := funext hq
    rw [this]
    refine continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
    exact ((schwartz_withSeminorms ℂ E ℂ).continuous_seminorm (i.1, i.2)).add
      ((schwartz_withSeminorms ℂ E ℂ).continuous_seminorm (0, i.2))
  · refine (hC _).trans ?_
    rw [hq, ← mul_assoc, mul_comm _ (C : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ C.2
    refine Seminorm.finset_sup_apply_le (by positivity) fun i hi => ?_
    refine (tr_semi F i.1 i.2 v).trans ?_
    refine mul_le_mul (pow_le_pow_right₀ (by linarith [norm_nonneg v]) (Finset.le_sup hi)) ?_
      (by positivity) (by positivity)
    exact Finset.single_le_sum (f := fun i : ℕ × ℕ => SchwartzMap.seminorm ℂ i.1 i.2 F +
      SchwartzMap.seminorm ℂ 0 i.2 F) (fun _ _ => by positivity) hi

end Translate

section Mollify
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma iter_cont (F : 𝓢(E, ℂ)) (m : ℕ) : Continuous (iteratedFDeriv ℝ m F) :=
  (F.smooth ⊤).continuous_iteratedFDeriv (by exact_mod_cast le_top)

lemma iter_diff (F : 𝓢(E, ℂ)) (m : ℕ) : Differentiable ℝ (iteratedFDeriv ℝ m F) :=
  (F.smooth ⊤).differentiable_iteratedFDeriv (by exact_mod_cast ENat.coe_lt_top m)

lemma iter_le (F : 𝓢(E, ℂ)) (m : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ m F x‖ ≤ SchwartzMap.seminorm ℂ 0 m F := by
  simpa using SchwartzMap.le_seminorm ℂ 0 m F x

/-- Bounded continuous functions with values in the `m`-th derivatives. -/
def Jet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) : Type _ :=
  BoundedContinuousFunction E (E [×m]→L[ℝ] ℂ)

instance (m : ℕ) : NormedAddCommGroup (Jet E m) :=
  inferInstanceAs (NormedAddCommGroup (BoundedContinuousFunction E (E [×m]→L[ℝ] ℂ)))

instance (m : ℕ) : NormedSpace ℂ (Jet E m) :=
  inferInstanceAs (NormedSpace ℂ (BoundedContinuousFunction E (E [×m]→L[ℝ] ℂ)))

instance (m : ℕ) : CompleteSpace (Jet E m) :=
  inferInstanceAs (CompleteSpace (BoundedContinuousFunction E (E [×m]→L[ℝ] ℂ)))

/-- Evaluation at a point. -/
def Jet.ev (m : ℕ) (x : E) : Jet E m →L[ℂ] (E [×m]→L[ℝ] ℂ) :=
  BoundedContinuousFunction.evalCLM ℂ x

lemma Jet.ext {m : ℕ} {f g : Jet E m} (h : ∀ x, Jet.ev m x f = Jet.ev m x g) : f = g :=
  BoundedContinuousFunction.ext h

lemma Jet.le {m : ℕ} {f : Jet E m} {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ‖Jet.ev m x f‖ ≤ C) : ‖f‖ ≤ C :=
  (BoundedContinuousFunction.norm_le (f := f) hC).2 h

lemma Jet.ev_le {m : ℕ} (f : Jet E m) (x : E) : ‖Jet.ev m x f‖ ≤ ‖f‖ :=
  BoundedContinuousFunction.norm_coe_le_norm f x

lemma smul_meas {X V : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f : X → ℂ} {g : X → V} (hf : Continuous f) (hg : Continuous g) :
    AEStronglyMeasurable (fun x => f x • g x) μ :=
  (hf.smul hg).aestronglyMeasurable

lemma iso_int {X A B : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup A]
    [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] (L : A ≃ₗᵢ[ℝ] B) (f : X → A) :
    L (∫ v, f v ∂μ) = ∫ v, L (f v) ∂μ :=
  (L.toContinuousLinearEquiv.integral_comp_comm f).symm

/-- A weighted derivative of a test as a bounded continuous function. -/
def jet (k m : ℕ) : 𝓢(E, ℂ) →ₗ[ℂ] Jet E m where
  toFun F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => ‖x‖ ^ k • iteratedFDeriv ℝ m F x)
    ((continuous_norm.pow k).smul (iter_cont F m)) (SchwartzMap.seminorm ℂ k m F) (fun x => by
      rw [norm_smul, norm_pow, norm_norm]
      exact SchwartzMap.le_seminorm ℂ k m F x)
  map_add' F G := by
    refine Jet.ext fun x => ?_
    change ‖x‖ ^ k • iteratedFDeriv ℝ m (⇑F + ⇑G) x = ‖x‖ ^ k • iteratedFDeriv ℝ m F x +
      ‖x‖ ^ k • iteratedFDeriv ℝ m G x
    rw [iteratedFDeriv_add_apply (F.smooth m).contDiffAt (G.smooth m).contDiffAt, smul_add]
  map_smul' c F := by
    refine Jet.ext fun x => ?_
    change ‖x‖ ^ k • iteratedFDeriv ℝ m (c • ⇑F) x = c • (‖x‖ ^ k • iteratedFDeriv ℝ m F x)
    rw [iteratedFDeriv_const_smul_apply (F.smooth m).contDiffAt, smul_comm]

lemma jet_apply (k m : ℕ) (F : 𝓢(E, ℂ)) (x : E) :
    Jet.ev m x (jet k m F) = ‖x‖ ^ k • iteratedFDeriv ℝ m F x := rfl

lemma jet_le (k m : ℕ) (F : 𝓢(E, ℂ)) : ‖jet k m F‖ ≤ SchwartzMap.seminorm ℂ k m F :=
  Jet.le (apply_nonneg _ _) fun x => by
    rw [jet_apply, norm_smul, norm_pow, norm_norm]
    exact SchwartzMap.le_seminorm ℂ k m F x

lemma le_jet (k m : ℕ) (F : 𝓢(E, ℂ)) : SchwartzMap.seminorm ℂ k m F ≤ ‖jet k m F‖ :=
  SchwartzMap.seminorm_le_bound ℂ k m F (norm_nonneg _) fun x => by
    have := Jet.ev_le (jet k m F) x
    rwa [jet_apply, norm_smul, norm_pow, norm_norm] at this

lemma jet_cont (k m : ℕ) (F : 𝓢(E, ℂ)) :
    Continuous fun v : E => jet k m (SchwartzMap.compSubConstCLM ℂ v F) := by
  refine continuous_iff_continuousAt.2 fun b => ?_
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h1 : Continuous fun v : E => SchwartzMap.seminorm ℂ k m
      (SchwartzMap.compSubConstCLM ℂ v F - SchwartzMap.compSubConstCLM ℂ b F) :=
    ((schwartz_withSeminorms ℂ E ℂ).continuous_seminorm (k, m)).comp
      ((tr_cont F).sub continuous_const)
  have h2 := h1.tendsto b
  simp only [sub_self, map_zero] at h2
  refine squeeze_zero (fun _ => norm_nonneg _) (fun v => ?_) h2
  rw [← map_sub]
  exact jet_le k m _

variable [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [SecondCountableTopology E]
  [(volume : Measure E).IsAddHaarMeasure]

lemma conv_int (f g : 𝓢(E, ℂ)) (m : ℕ) (x : E) :
    Integrable fun v => f v • iteratedFDeriv ℝ m g (x - v) := by
  refine (f.integrable.norm.mul_const (SchwartzMap.seminorm ℂ 0 m g)).mono'
    (f.continuous.smul ((iter_cont g m).comp
      (continuous_const.sub continuous_id))).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (iter_le g m _) (norm_nonneg _)

/-- The derivatives of a convolution fall on the second factor. -/
lemma conv_deriv (f g : 𝓢(E, ℂ)) (m : ℕ) :
    iteratedFDeriv ℝ m (fun x => ∫ v, f v * g (x - v)) =
      fun x => ∫ v, f v • iteratedFDeriv ℝ m g (x - v) := by
  induction m with
  | zero =>
    funext x
    rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    let L := (continuousMultilinearCurryFin0 ℝ E ℂ).symm
    change L _ = ∫ v, f v • L (g (x - v))
    refine (iso_int L fun v => f v * g (x - v)).trans (integral_congr_ae (Eventually.of_forall fun v => ?_))
    ext w
    rfl
  | succ m ih =>
    funext x
    have hd : HasFDerivAt (fun x => ∫ v, f v • iteratedFDeriv ℝ m g (x - v))
        (∫ v, f v • fderiv ℝ (iteratedFDeriv ℝ m g) (x - v)) x := by
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (s := univ)
        (F' := fun x v => f v • fderiv ℝ (iteratedFDeriv ℝ m g) (x - v))
        (bound := fun v => ‖f v‖ * SchwartzMap.seminorm ℂ 0 (m + 1) g) univ_mem
        (Eventually.of_forall fun y => (conv_int f g m y).aestronglyMeasurable) (conv_int f g m x)
        ?_ (Eventually.of_forall fun v y _ => ?_) (f.integrable.norm.mul_const _)
        (Eventually.of_forall fun v y _ => ?_)
      · have h1 : Continuous (fderiv ℝ (iteratedFDeriv ℝ m g)) := by
          rw [fderiv_iteratedFDeriv]
          exact (LinearIsometryEquiv.continuous _).comp (iter_cont g (m + 1))
        exact smul_meas f.continuous (h1.comp (continuous_const.sub continuous_id))
      · rw [norm_smul, norm_fderiv_iteratedFDeriv]
        exact mul_le_mul_of_nonneg_left (iter_le g (m + 1) _) (norm_nonneg _)
      · have h1 := (iter_diff g m (y - v)).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const v)
        exact h1.const_smul (f v)
    rw [iteratedFDeriv_succ_eq_comp_left, ih, Function.comp_apply, hd.fderiv]
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) ℂ).symm
    change L _ = ∫ v, f v • L (fderiv ℝ (iteratedFDeriv ℝ m g) (x - v))
    refine (iso_int L fun v => f v • fderiv ℝ (iteratedFDeriv ℝ m g) (x - v)).trans
      (integral_congr_ae (Eventually.of_forall fun v => ?_))
    ext w
    rfl

lemma conv_symm (f g : 𝓢(E, ℂ)) (m : ℕ) (x : E) :
    ∫ v, f v • iteratedFDeriv ℝ m g (x - v) = ∫ v, g v • iteratedFDeriv ℝ m f (x - v) := by
  have h : (fun x => ∫ v, f v * g (x - v)) = fun x => ∫ v, g v * f (x - v) := by
    funext x
    rw [← integral_sub_left_eq_self (fun v => f v * g (x - v)) volume x]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only
    rw [sub_sub_cancel, mul_comm]
  have h1 := congrFun (conv_deriv f g m) x
  rw [h, conv_deriv g f m] at h1
  exact h1.symm

lemma poly_int (f : 𝓢(E, ℂ)) (K : ℕ) : Integrable fun v => ‖f v‖ * (1 + ‖v‖) ^ K := by
  have h1 := (f.integrable.norm.const_mul ((1 + 1) ^ K)).add
    ((f.integrable_pow_mul volume K).const_mul ((1 + 1) ^ K))
  have hf := f.continuous
  refine h1.mono' (by fun_prop : Continuous fun v => ‖f v‖ * (1 + ‖v‖) ^ K).aestronglyMeasurable
    (Eventually.of_forall fun a => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h2 := split_pow (norm_nonneg a) zero_le_one K
  rw [add_comm ‖a‖ 1] at h2
  have h4 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (f a))
  simp only [Pi.add_apply]
  linarith

lemma jet_int (F φ : 𝓢(E, ℂ)) (k m : ℕ) :
    Integrable fun v => F v • jet k m (SchwartzMap.compSubConstCLM ℂ v φ) := by
  refine ((poly_int F k).mul_const (SchwartzMap.seminorm ℂ k m φ +
    SchwartzMap.seminorm ℂ 0 m φ)).mono'
    (F.continuous.smul (jet_cont k m φ)).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
  rw [norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((jet_le k m _).trans (tr_semi φ k m v)) (norm_nonneg _)

/-- Averaging the translates of a narrow bump with weight `F` gives nearly `F`. -/
lemma jet_near (F φ : 𝓢(E, ℂ)) (k m : ℕ) {η : ℝ} (hη : 0 ≤ η) (h1 : ∫ v, φ v = 1)
    (h2 : ∫ v, ‖φ v‖ = 1) (h3 : ∀ v, φ v ≠ 0 →
      SchwartzMap.seminorm ℂ k m (SchwartzMap.compSubConstCLM ℂ v F - F) ≤ η) :
    ‖(∫ v, F v • jet k m (SchwartzMap.compSubConstCLM ℂ v φ)) - jet k m F‖ ≤ η := by
  refine Jet.le hη fun x => ?_
  have e1 : Jet.ev m x (∫ v, F v • jet k m (SchwartzMap.compSubConstCLM ℂ v φ)) =
      ‖x‖ ^ k • ∫ v, φ v • iteratedFDeriv ℝ m F (x - v) := by
    have h4 := (Jet.ev m x).integral_comp_comm (jet_int F φ k m)
    refine h4.symm.trans ?_
    rw [← conv_symm F φ m x, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    change F v • (‖x‖ ^ k • iteratedFDeriv ℝ m (⇑(SchwartzMap.compSubConstCLM ℂ v φ)) x) = _
    rw [tr_iter, smul_comm]
  have e2 : iteratedFDeriv ℝ m F x = ∫ v, φ v • iteratedFDeriv ℝ m F x := by
    rw [integral_smul_const, h1, one_smul]
  rw [map_sub, e1, jet_apply]
  refine (congrArg norm (smul_sub (‖x‖ ^ k) (∫ v, φ v • iteratedFDeriv ℝ m F (x - v))
    (iteratedFDeriv ℝ m F x)).symm).trans_le ?_
  conv_lhs => rw [e2]
  rw [← integral_sub (conv_int φ F m x) (φ.integrable.smul_const _), ← integral_smul]
  have h5 : η = ∫ v, ‖φ v‖ * η := by rw [integral_mul_const, h2, one_mul]
  rw [h5]
  refine norm_integral_le_of_norm_le (φ.integrable.norm.mul_const η)
    (Eventually.of_forall fun v => ?_)
  by_cases hv : φ v = 0
  · simp [hv]
  rw [← smul_sub, smul_comm, norm_smul]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (h3 v hv)) (norm_nonneg _)
  have h6 := SchwartzMap.le_seminorm ℂ k m (SchwartzMap.compSubConstCLM ℂ v F - F) x
  have h7 : iteratedFDeriv ℝ m (⇑(SchwartzMap.compSubConstCLM ℂ v F - F)) x =
      iteratedFDeriv ℝ m F (x - v) - iteratedFDeriv ℝ m F x := by
    have h8 : (⇑(SchwartzMap.compSubConstCLM ℂ v F - F) : E → ℂ) =
        ⇑(SchwartzMap.compSubConstCLM ℂ v F) - ⇑F := rfl
    rw [h8, iteratedFDeriv_sub_apply ((SchwartzMap.compSubConstCLM ℂ v F).smooth m).contDiffAt
      (F.smooth m).contDiffAt, tr_iter]
  rw [h7] at h6
  rwa [norm_smul, norm_pow, norm_norm]

/-- A space of tests with arbitrarily narrow bumps and all their translates is dense. -/
theorem mollify (D : Submodule ℂ 𝓢(E, ℂ)) (hD : ∀ δ > 0, ∃ φ : 𝓢(E, ℂ), ∫ v, φ v = 1 ∧
    ∫ v, ‖φ v‖ = 1 ∧ (∀ v, φ v ≠ 0 → ‖v‖ < δ) ∧ ∀ v, SchwartzMap.compSubConstCLM ℂ v φ ∈ D) :
    Dense (D : Set 𝓢(E, ℂ)) := by
  intro F
  refine mem_closure_iff_nhds.2 fun U hU => ?_
  obtain ⟨s, r, hr, hs⟩ := ((schwartz_withSeminorms ℂ E ℂ).mem_nhds_iff F U).1 hU
  have h1 : ∀ᶠ v in 𝓝 (0 : E), ∀ i ∈ s,
      SchwartzMap.seminorm ℂ i.1 i.2 (SchwartzMap.compSubConstCLM ℂ v F - F) < r / 4 := by
    refine (Finset.eventually_all s).2 fun i _ => ?_
    have h2 : Continuous fun v : E => SchwartzMap.seminorm ℂ i.1 i.2
        (SchwartzMap.compSubConstCLM ℂ v F - F) :=
      ((schwartz_withSeminorms ℂ E ℂ).continuous_seminorm i).comp
        ((tr_cont F).sub continuous_const)
    have h3 := h2.tendsto 0
    rw [SchwartzMap.compSubConstCLM_zero] at h3
    simp only [ContinuousLinearMap.id_apply, sub_self, map_zero] at h3
    exact h3.eventually (gt_mem_nhds (by positivity))
  obtain ⟨δ, hδ, hδ1⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨φ, hφ1, hφ2, hφ3, hφ4⟩ := hD δ hδ
  let W := ∀ i : s, Jet E i.1.2
  let J : 𝓢(E, ℂ) →ₗ[ℂ] W := LinearMap.pi fun i : s => jet i.1.1 i.1.2
  let K : Submodule ℂ W := (D.map J).topologicalClosure
  have hK : IsClosed (K : Set W) := Submodule.isClosed_topologicalClosure _
  have hi : Integrable fun v => F v • J (SchwartzMap.compSubConstCLM ℂ v φ) :=
    Integrable.of_eval fun i => jet_int F φ i.1.1 i.1.2
  let I : W := ∫ v, F v • J (SchwartzMap.compSubConstCLM ℂ v φ)
  have hI : I ∈ K := by
    have h2 := K.mkQL.integral_comp_comm hi
    have h3 : ∀ v, K.mkQL (F v • J (SchwartzMap.compSubConstCLM ℂ v φ)) = 0 := fun v =>
      (Submodule.Quotient.mk_eq_zero K).2 (K.smul_mem _ (Submodule.le_topologicalClosure _
        (Submodule.mem_map_of_mem (hφ4 v))))
    simp only [h3, integral_zero] at h2
    exact (Submodule.Quotient.mk_eq_zero K).1 h2.symm
  obtain ⟨w, hw, hw1⟩ := Metric.mem_closure_iff.1 hI (r / 4) (by positivity)
  obtain ⟨G, hG, rfl⟩ := hw
  refine ⟨G, hs ?_, hG⟩
  rw [Seminorm.mem_ball]
  refine Seminorm.finset_sup_apply_lt hr fun i hi' => ?_
  change SchwartzMap.seminorm ℂ i.1 i.2 (G - F) < r
  refine (le_jet i.1 i.2 _).trans_lt ?_
  have h4 : ‖I ⟨i, hi'⟩ - jet i.1 i.2 F‖ ≤ r / 4 := by
    have h5 : I ⟨i, hi'⟩ = ∫ v, F v • jet i.1 i.2 (SchwartzMap.compSubConstCLM ℂ v φ) :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun i : s =>
        Jet E i.1.2) ⟨i, hi'⟩).integral_comp_comm hi).symm
    rw [h5]
    refine jet_near F φ i.1 i.2 (by positivity) hφ1 hφ2 fun v hv => (hδ1 ?_ i hi').le
    rw [dist_zero_right]
    exact hφ3 v hv
  have h6 : ‖I ⟨i, hi'⟩ - jet i.1 i.2 G‖ < r / 4 := by
    rw [dist_eq_norm] at hw1
    exact (norm_le_pi_norm (I - J G) ⟨i, hi'⟩).trans_lt hw1
  have h7 : jet i.1 i.2 (G - F) = (I ⟨i, hi'⟩ - jet i.1 i.2 F) - (I ⟨i, hi'⟩ - jet i.1 i.2 G) := by
    rw [map_sub]; abel
  rw [h7]
  exact (norm_sub_le _ _).trans_lt (by linarith)

end Mollify

lemma tensor_smooth {N : ℕ} (t : Fin N → YangMills.TestFunction) :
    ContDiff ℝ ∞ (Hierarchy.tensorTest t) := by
  unfold Hierarchy.tensorTest
  refine contDiff_prod fun i _ => ?_
  exact ((t i).smooth ⊤).comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N => Spacetime) i).contDiff


section Weak
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous seminorm grows at most like a power under translations. -/
lemma semi_growth (p : Seminorm ℂ 𝓢(E, ℂ)) (hp : Continuous p) :
    ∃ (K : ℕ) (q : Seminorm ℂ 𝓢(E, ℂ)), Continuous q ∧
    ∀ v F, p (SchwartzMap.compSubConstCLM ℂ v F) ≤ (1 + ‖v‖) ^ K * q F := by
  obtain ⟨s, C, _, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ E ℂ) p hp
  let q : Seminorm ℂ 𝓢(E, ℂ) := C • ∑ i ∈ s,
    (SchwartzMap.seminorm ℂ i.1 i.2 + SchwartzMap.seminorm ℂ 0 i.2)
  have hq : ∀ F, q F = C * ∑ i ∈ s,
      (SchwartzMap.seminorm ℂ i.1 i.2 F + SchwartzMap.seminorm ℂ 0 i.2 F) := by
    intro F
    have h1 : ∀ r : Finset (ℕ × ℕ), (∑ i ∈ r, (SchwartzMap.seminorm ℂ i.1 i.2 +
        SchwartzMap.seminorm ℂ 0 i.2) : Seminorm ℂ 𝓢(E, ℂ)) F =
        ∑ i ∈ r, (SchwartzMap.seminorm ℂ i.1 i.2 F + SchwartzMap.seminorm ℂ 0 i.2 F) := by
      intro r
      induction r using Finset.induction_on with
      | empty => simp
      | insert i r hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]; rfl
    rw [← h1]
    rfl
  refine ⟨s.sup Prod.fst, q, ?_, fun v F => ?_⟩
  · have : (⇑q : 𝓢(E, ℂ) → ℝ) = fun F => C * ∑ i ∈ s,
      (SchwartzMap.seminorm ℂ i.1 i.2 F + SchwartzMap.seminorm ℂ 0 i.2 F) := funext hq
    rw [this]
    refine continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
    exact ((schwartz_withSeminorms ℂ E ℂ).continuous_seminorm (i.1, i.2)).add
      ((schwartz_withSeminorms ℂ E ℂ).continuous_seminorm (0, i.2))
  · refine (hC _).trans ?_
    rw [hq, ← mul_assoc, mul_comm _ (C : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ C.2
    refine Seminorm.finset_sup_apply_le (by positivity) fun i hi => ?_
    refine (tr_semi F i.1 i.2 v).trans ?_
    refine mul_le_mul (pow_le_pow_right₀ (by linarith [norm_nonneg v]) (Finset.le_sup hi)) ?_
      (by positivity) (by positivity)
    exact Finset.single_le_sum (f := fun i : ℕ × ℕ => SchwartzMap.seminorm ℂ i.1 i.2 F +
      SchwartzMap.seminorm ℂ 0 i.2 F) (fun _ _ => by positivity) hi

lemma seminorm_cont (k m : ℕ) : Continuous (SchwartzMap.seminorm ℂ (E := E) (F := ℂ) k m) :=
  (schwartz_withSeminorms ℂ E ℂ).continuous_seminorm (k, m)

/-- Translation is jointly continuous. -/
lemma tr_joint {X : Type*} [TopologicalSpace X] {v : X → E} {G : X → 𝓢(E, ℂ)} (hv : Continuous v)
    (hG : Continuous G) : Continuous fun x => SchwartzMap.compSubConstCLM ℂ (v x) (G x) := by
  refine continuous_iff_continuousAt.2 fun b => ?_
  have h1 : Tendsto (fun x => SchwartzMap.compSubConstCLM ℂ (v x) (G x - G b)) (𝓝 b) (𝓝 0) := by
    refine ((schwartz_withSeminorms ℂ E ℂ).tendsto_nhds _ _).2 fun i ε hε => ?_
    obtain ⟨K, q, hq, hb⟩ := semi_growth _ ((schwartz_withSeminorms ℂ E ℂ).continuous_seminorm i)
    have h2 : Continuous fun x => (1 + ‖v x‖) ^ K * q (G x - G b) :=
      ((continuous_const.add hv.norm).pow K).mul (hq.comp (hG.sub continuous_const))
    have h3 := h2.tendsto b
    simp only [sub_self, map_zero, mul_zero] at h3
    filter_upwards [h3.eventually (gt_mem_nhds hε)] with x hx
    rw [sub_zero]
    exact (hb _ _).trans_lt hx
  have h4 := h1.add (((tr_cont (G b)).comp hv).tendsto b)
  rw [zero_add] at h4
  refine h4.congr fun x => ?_
  simp only [Function.comp_apply, map_sub, sub_add_cancel]

lemma lin_cont {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (l : 𝓢(E, ℂ) →ₗ[ℂ] V)
    (p : Seminorm ℂ 𝓢(E, ℂ)) (hp : Continuous p) (h : ∀ g, ‖l g‖ ≤ p g) : Continuous l := by
  refine continuous_iff_continuousAt.2 fun b => ?_
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h2 : Tendsto (fun g => p (g - b)) (𝓝 b) (𝓝 (p (b - b))) :=
    (hp.comp (continuous_id.sub continuous_const)).tendsto b
  rw [sub_self, map_zero] at h2
  refine squeeze_zero (fun _ => norm_nonneg _) (fun g => ?_) h2
  rw [← map_sub]
  exact h _

lemma jet_continuous (k m : ℕ) : Continuous (jet (E := E) k m) :=
  lin_cont _ _ (seminorm_cont k m) (jet_le k m)

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {μ : Measure X} {c : X → ℂ} {G : X → 𝓢(E, ℂ)}

lemma iter_param (hG : Continuous G) (m : ℕ) (y : E) :
    Continuous fun x => iteratedFDeriv ℝ m (G x) y := by
  have h1 := (Jet.ev m y).continuous.comp ((jet_continuous 0 m).comp hG)
  refine h1.congr fun x => ?_
  simp only [Function.comp_apply, jet_apply, pow_zero, one_smul]

lemma par_int (hc : Continuous c) (hG : Continuous G)
    (hi : ∀ p : Seminorm ℂ 𝓢(E, ℂ), Continuous p → Integrable (fun x => ‖c x‖ * p (G x)) μ)
    (m : ℕ) (y : E) : Integrable (fun x => c x • iteratedFDeriv ℝ m (G x) y) μ := by
  refine (hi _ (seminorm_cont 0 m)).mono' (smul_meas hc (iter_param hG m y))
    (Eventually.of_forall fun x => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (iter_le _ m _) (norm_nonneg _)

/-- Differentiation under the integral. -/
lemma par_deriv (hc : Continuous c) (hG : Continuous G)
    (hi : ∀ p : Seminorm ℂ 𝓢(E, ℂ), Continuous p → Integrable (fun x => ‖c x‖ * p (G x)) μ)
    (m : ℕ) : iteratedFDeriv ℝ m (fun y => ∫ x, c x * G x y ∂μ) =
      fun y => ∫ x, c x • iteratedFDeriv ℝ m (G x) y ∂μ := by
  induction m with
  | zero =>
    funext y
    rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    let L := (continuousMultilinearCurryFin0 ℝ E ℂ).symm
    change L _ = ∫ x, c x • L (G x y) ∂μ
    refine (iso_int L fun x => c x * G x y).trans
      (integral_congr_ae (Eventually.of_forall fun v => ?_))
    ext w
    rfl
  | succ m ih =>
    funext y
    have hd : HasFDerivAt (fun y => ∫ x, c x • iteratedFDeriv ℝ m (G x) y ∂μ)
        (∫ x, c x • fderiv ℝ (iteratedFDeriv ℝ m (G x)) y ∂μ) y := by
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (s := univ)
        (F' := fun y x => c x • fderiv ℝ (iteratedFDeriv ℝ m (G x)) y)
        (bound := fun x => ‖c x‖ * SchwartzMap.seminorm ℂ 0 (m + 1) (G x)) univ_mem
        (Eventually.of_forall fun y => (par_int hc hG hi m y).aestronglyMeasurable)
        (par_int hc hG hi m y)
        ?_ (Eventually.of_forall fun v y _ => ?_) (hi _ (seminorm_cont 0 (m + 1)))
        (Eventually.of_forall fun x y _ => ?_)
      · have h1 : Continuous fun x => fderiv ℝ (iteratedFDeriv ℝ m (G x)) y := by
          simp only [fderiv_iteratedFDeriv, Function.comp_apply]
          exact (LinearIsometryEquiv.continuous _).comp (iter_param hG (m + 1) y)
        exact smul_meas hc h1
      · rw [norm_smul, norm_fderiv_iteratedFDeriv]
        exact mul_le_mul_of_nonneg_left (iter_le _ (m + 1) _) (norm_nonneg _)
      · exact (iter_diff (G x) m y).hasFDerivAt.const_smul (c x)
    rw [iteratedFDeriv_succ_eq_comp_left, ih, Function.comp_apply, hd.fderiv]
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) ℂ).symm
    change L _ = ∫ x, c x • L (fderiv ℝ (iteratedFDeriv ℝ m (G x)) y) ∂μ
    refine (iso_int L fun x => c x • fderiv ℝ (iteratedFDeriv ℝ m (G x)) y).trans
      (integral_congr_ae (Eventually.of_forall fun v => ?_))
    ext w
    rfl

lemma int_mem {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    (K : Submodule ℂ W) (hK : IsClosed (K : Set W)) {g : X → W} (hg : Integrable g μ)
    (h : ∀ x, g x ∈ K) : ∫ x, g x ∂μ ∈ K := by
  have h2 := K.mkQL.integral_comp_comm hg
  have h3 : ∀ v, K.mkQL (g v) = 0 := fun v => (Submodule.Quotient.mk_eq_zero K).2 (h v)
  simp only [h3, integral_zero] at h2
  exact (Submodule.Quotient.mk_eq_zero K).1 h2.symm

/-- A tempered functional passes under an integral of tests. -/
theorem weak_int (hc : Continuous c) (hG : Continuous G)
    (hi : ∀ p : Seminorm ℂ 𝓢(E, ℂ), Continuous p → Integrable (fun x => ‖c x‖ * p (G x)) μ)
    (f : 𝓢(E, ℂ)) (hf : ∀ y, f y = ∫ x, c x * G x y ∂μ) (l : 𝓢(E, ℂ) →ₗ[ℂ] ℂ)
    (p : Seminorm ℂ 𝓢(E, ℂ)) (hp : Continuous p) (hl : ∀ g, ‖l g‖ ≤ p g) :
    l f = ∫ x, c x * l (G x) ∂μ := by
  obtain ⟨s, C, _, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ E ℂ) p hp
  let W := ∀ i : s, Jet E i.1.2
  let J : 𝓢(E, ℂ) →ₗ[ℂ] W := LinearMap.pi fun i : s => jet i.1.1 i.1.2
  let Γ : 𝓢(E, ℂ) →ₗ[ℂ] W × ℂ := J.prod l
  let K : Submodule ℂ (W × ℂ) := (LinearMap.range Γ).topologicalClosure
  have hff : (⇑f : E → ℂ) = fun y => ∫ x, c x * G x y ∂μ := funext hf
  have i1 : ∀ i : s, Integrable (fun x => c x • jet i.1.1 i.1.2 (G x)) μ := fun i => by
    refine (hi _ (seminorm_cont i.1.1 i.1.2)).mono'
      (smul_meas hc ((jet_continuous _ _).comp hG)) (Eventually.of_forall fun x => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (jet_le _ _ _) (norm_nonneg _)
  have i2 : Integrable (fun x => c x • J (G x)) μ := Integrable.of_eval i1
  have i3 : Integrable (fun x => c x * l (G x)) μ := by
    refine (hi p hp).mono' (smul_meas hc ((lin_cont l p hp hl).comp hG))
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hl _) (norm_nonneg _)
  have i4 : Integrable (fun x => c x • Γ (G x)) μ := i2.prodMk i3
  have hI := int_mem K (Submodule.isClosed_topologicalClosure _) i4 fun x =>
    K.smul_mem _ (Submodule.le_topologicalClosure _ ⟨G x, rfl⟩)
  have e1 : ∫ x, c x • J (G x) ∂μ = J f := by
    funext i
    have h5 : (∫ x, c x • J (G x) ∂μ) i = ∫ x, c x • jet i.1.1 i.1.2 (G x) ∂μ :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun i : s => Jet E i.1.2) i).integral_comp_comm
        i2).symm
    rw [h5]
    refine Jet.ext fun y => ?_
    refine ((Jet.ev i.1.2 y).integral_comp_comm (i1 i)).symm.trans ?_
    change _ = ‖y‖ ^ i.1.1 • iteratedFDeriv ℝ i.1.2 (⇑f) y
    rw [hff, par_deriv hc hG hi i.1.2, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    change c v • (‖y‖ ^ i.1.1 • iteratedFDeriv ℝ i.1.2 (G v) y) = _
    rw [smul_comm]
  have e2 : ∫ x, c x • Γ (G x) ∂μ = (J f, ∫ x, c x * l (G x) ∂μ) := by
    rw [← e1]
    exact integral_pair i2 i3
  rw [e2] at hI
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hC0 : (0 : ℝ) ≤ C := C.2
  obtain ⟨_, ⟨g, rfl⟩, hg⟩ := Metric.mem_closure_iff.1 hI (ε / (C + 1)) (by positivity)
  rw [Prod.dist_eq, max_lt_iff] at hg
  have h1 : ‖J f - J g‖ < ε / (C + 1) := by rw [← dist_eq_norm]; exact hg.1
  have h2 : ‖(∫ x, c x * l (G x) ∂μ) - l g‖ < ε / (C + 1) := by rw [← dist_eq_norm]; exact hg.2
  have h3 : ‖l (f - g)‖ ≤ C * (ε / (C + 1)) := by
    refine (hl _).trans ((hC _).trans (mul_le_mul_of_nonneg_left ?_ hC0))
    refine Seminorm.finset_sup_apply_le (by positivity) fun i hi' => ?_
    refine (le_jet i.1 i.2 _).trans ?_
    rw [map_sub]
    exact (norm_le_pi_norm (J f - J g) ⟨i, hi'⟩).trans h1.le
  have h4 : l f - ∫ x, c x * l (G x) ∂μ =
      l (f - g) - ((∫ x, c x * l (G x) ∂μ) - l g) := by rw [map_sub]; ring
  rw [h4, zero_add]
  refine (norm_sub_le _ _).trans ((add_le_add h3 h2.le).trans (le_of_eq ?_))
  field_simp

end Weak

section Packet
open scoped FourierTransform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The plane wave. -/
def wav (k x : E) : ℂ := Complex.exp ((2 * Real.pi * inner ℝ k x : ℝ) * Complex.I)

lemma wav_norm (k x : E) : ‖wav k x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma wav_add (k l x : E) : wav (k + l) x = wav k x * wav l x := by
  unfold wav
  rw [← Complex.exp_add, inner_add_left]
  congr 1
  push_cast
  ring

lemma wav_comm (k x : E) : wav k x = wav x k := by unfold wav; rw [real_inner_comm]

lemma wav_neg (k x : E) : wav (-k) x = wav k (-x) := by unfold wav; rw [inner_neg_left, inner_neg_right]

lemma wav_cont (k : E) : Continuous (wav k) := by unfold wav; fun_prop

lemma fourier_wav (f : E → ℂ) (w : E) : 𝓕 f w = ∫ v, wav (-w) v * f v := by
  rw [Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  dsimp only [wav]
  rw [smul_eq_mul, inner_neg_left, real_inner_comm]
  congr 3
  ring

lemma fourierInv_wav (f : E → ℂ) (w : E) : 𝓕⁻ f w = ∫ v, wav v w * f v := by
  rw [Real.fourierInv_eq']
  rfl

/-- The wave packet: the window `φ` moved to position `a` and momentum `k`. -/
def packet (φ : 𝓢(E, ℂ)) (a k : E) : 𝓢(E, ℂ) :=
  𝓕⁻ (SchwartzMap.compSubConstCLM ℂ k (𝓕 (SchwartzMap.compSubConstCLM ℂ a φ)))

lemma packet_apply (φ : 𝓢(E, ℂ)) (a k y : E) : packet φ a k y = wav k y * φ (y - a) := by
  let h := SchwartzMap.compSubConstCLM ℂ a φ
  have h1 : packet φ a k y = ∫ v, wav v y * (𝓕 h : 𝓢(E, ℂ)) (v - k) := by
    unfold packet
    rw [SchwartzMap.fourierInv_coe, fourierInv_wav]
    rfl
  have h2 : ∫ v, wav v y * (𝓕 h : 𝓢(E, ℂ)) (v - k) = ∫ v, wav (v + k) y * (𝓕 h : 𝓢(E, ℂ)) v := by
    rw [← integral_sub_right_eq_self (fun v => wav (v + k) y * (𝓕 h : 𝓢(E, ℂ)) v) k]
    simp only [sub_add_cancel]
  have h3 : (𝓕⁻ (𝓕 h : 𝓢(E, ℂ)) : 𝓢(E, ℂ)) y = ∫ v, wav v y * (𝓕 h : 𝓢(E, ℂ)) v := by
    rw [SchwartzMap.fourierInv_coe, fourierInv_wav]
  have h4 : (𝓕⁻ (𝓕 h : 𝓢(E, ℂ)) : 𝓢(E, ℂ)) = h := FourierTransform.fourierInv_fourier_eq h
  rw [h4] at h3
  rw [h1, h2]
  have h5 : ∀ v, wav (v + k) y * (𝓕 h : 𝓢(E, ℂ)) v = wav k y * (wav v y * (𝓕 h : 𝓢(E, ℂ)) v) := by
    intro v; rw [wav_add]; ring
  simp only [h5]
  rw [integral_const_mul, ← h3]
  rfl

lemma packet_cont (φ : 𝓢(E, ℂ)) : Continuous fun z : E × E => packet φ z.1 z.2 :=
  (FourierTransform.fourierInvCLM ℂ 𝓢(E, ℂ)).continuous.comp (tr_joint continuous_snd
    ((FourierTransform.fourierCLM ℂ 𝓢(E, ℂ)).continuous.comp ((tr_cont φ).comp continuous_fst)))

lemma packet_growth (φ : 𝓢(E, ℂ)) (p : Seminorm ℂ 𝓢(E, ℂ)) (hp : Continuous p) :
    ∃ (K : ℕ) (D : ℝ), 0 ≤ D ∧ ∀ a k, p (packet φ a k) ≤ D * ((1 + ‖a‖) ^ K * (1 + ‖k‖) ^ K) := by
  let I := FourierTransform.fourierInvCLM ℂ 𝓢(E, ℂ)
  let T := FourierTransform.fourierCLM ℂ 𝓢(E, ℂ)
  obtain ⟨K, q, hq, h1⟩ := semi_growth (p.comp I.toLinearMap) (hp.comp I.continuous)
  obtain ⟨L, r, hr, h2⟩ := semi_growth (q.comp T.toLinearMap) (hq.comp T.continuous)
  refine ⟨K + L, r φ, apply_nonneg _ _, fun a k => ?_⟩
  have h3 : p (packet φ a k) ≤ (1 + ‖k‖) ^ K * q (T (SchwartzMap.compSubConstCLM ℂ a φ)) := h1 _ _
  have h4 : q (T (SchwartzMap.compSubConstCLM ℂ a φ)) ≤ (1 + ‖a‖) ^ L * r φ := h2 _ _
  have h5 : (1 + ‖k‖) ^ K ≤ (1 + ‖k‖) ^ (K + L) :=
    pow_le_pow_right₀ (by linarith [norm_nonneg k]) (by omega)
  have h6 : (1 + ‖a‖) ^ L ≤ (1 + ‖a‖) ^ (K + L) :=
    pow_le_pow_right₀ (by linarith [norm_nonneg a]) (by omega)
  have h7 : 0 ≤ r φ := apply_nonneg _ _
  calc _ ≤ (1 + ‖k‖) ^ K * ((1 + ‖a‖) ^ L * r φ) := h3.trans (by gcongr)
    _ ≤ (1 + ‖k‖) ^ (K + L) * ((1 + ‖a‖) ^ (K + L) * r φ) := by gcongr
    _ = _ := by ring

/-- The coefficient of `F` at a wave packet. -/
def coef (φ F : 𝓢(E, ℂ)) (a k : E) : ℂ := ∫ x, F x * packet φ a (-k) x

lemma prod_int (F G : 𝓢(E, ℂ)) : Integrable fun x => F x * G x := by
  refine (F.integrable.norm.mul_const (SchwartzMap.seminorm ℂ 0 0 G)).mono'
    (F.continuous.mul G.continuous).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℂ G x) (norm_nonneg _)

/-- Integration against a test, as a functional. -/
def pair (F : 𝓢(E, ℂ)) : 𝓢(E, ℂ) →ₗ[ℂ] ℂ where
  toFun G := ∫ x, F x * G x
  map_add' G H := by
    rw [← integral_add (prod_int F G) (prod_int F H)]
    exact integral_congr_ae (Eventually.of_forall fun x => mul_add _ _ _)
  map_smul' c G := by
    rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => mul_left_comm _ _ _)

lemma pair_cont (F : 𝓢(E, ℂ)) : Continuous (pair F) := by
  let C : NNReal := ⟨∫ x, ‖F x‖, integral_nonneg fun _ => norm_nonneg _⟩
  refine lin_cont _ (C • SchwartzMap.seminorm ℂ 0 0) ((seminorm_cont 0 0).const_smul C) fun G => ?_
  change ‖∫ x, F x * G x‖ ≤ (∫ x, ‖F x‖) * SchwartzMap.seminorm ℂ 0 0 G
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (F.integrable.norm.mul_const _) (Eventually.of_forall fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℂ G x) (norm_nonneg _)

lemma coef_cont (φ F : 𝓢(E, ℂ)) : Continuous fun z : E × E => coef φ F z.1 z.2 := by
  have h1 : Continuous fun z : E × E => (z.1, -z.2) := by fun_prop
  have h2 := (packet_cont φ).comp h1
  exact (pair_cont F).comp h2

/-- Overlaps with a moved window decay in its position. -/
lemma overlap (φ : 𝓢(E, ℂ)) (M : ℕ) : ∃ q : Seminorm ℂ 𝓢(E, ℂ), Continuous q ∧
    ∀ (F : 𝓢(E, ℂ)) (a : E) (u : E → ℂ), (∀ x, ‖u x‖ ≤ 1) →
      ‖∫ x, F x * (u x * φ (x - a))‖ * (1 + ‖a‖) ^ M ≤ q F := by
  let I : ℝ := ∫ x, ‖φ x‖ * (1 + ‖x‖) ^ M
  have hI : 0 ≤ I := integral_nonneg fun _ => by positivity
  let C : NNReal := ⟨(1 + 1) ^ M * I, by positivity⟩
  refine ⟨C • (SchwartzMap.seminorm ℂ M 0 + SchwartzMap.seminorm ℂ 0 0),
    ((seminorm_cont M 0).add (seminorm_cont 0 0)).const_smul C, fun F a u hu => ?_⟩
  change _ ≤ ((1 + 1) ^ M * I) * (SchwartzMap.seminorm ℂ M 0 F + SchwartzMap.seminorm ℂ 0 0 F)
  set S := SchwartzMap.seminorm ℂ M 0 F + SchwartzMap.seminorm ℂ 0 0 F
  have h1 : ∀ x, ‖F x‖ * (1 + ‖x‖) ^ M ≤ (1 + 1) ^ M * S := by
    intro x
    have h2 := split_pow (norm_nonneg x) zero_le_one M
    rw [add_comm ‖x‖ 1] at h2
    have h3 := SchwartzMap.norm_pow_mul_le_seminorm ℂ F M x
    have h4 := SchwartzMap.norm_le_seminorm ℂ F x
    calc _ ≤ ‖F x‖ * ((1 + 1) ^ M * (‖x‖ ^ M + 1)) := by gcongr
      _ = (1 + 1) ^ M * (‖x‖ ^ M * ‖F x‖ + ‖F x‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add h3 h4) (by positivity)
  have h5 : ∫ x, ‖φ (x - a)‖ * (1 + ‖x - a‖) ^ M = I :=
    integral_sub_right_eq_self (fun x => ‖φ x‖ * (1 + ‖x‖) ^ M) a
  have h6 : Integrable fun x => ‖φ (x - a)‖ * (1 + ‖x - a‖) ^ M :=
    (poly_int φ M).comp_sub_right a
  have h7 : ((1 + 1) ^ M * I) * S = ∫ x, (1 + 1) ^ M * S * (‖φ (x - a)‖ * (1 + ‖x - a‖) ^ M) := by
    rw [integral_const_mul, h5]; ring
  rw [h7]
  have h8 : ‖∫ x, F x * (u x * φ (x - a))‖ * (1 + ‖a‖) ^ M =
      ‖∫ x, (((1 + ‖a‖) ^ M : ℝ) : ℂ) * (F x * (u x * φ (x - a)))‖ := by
    rw [integral_const_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_comm]
  rw [h8]
  refine norm_integral_le_of_norm_le (h6.const_mul _) (Eventually.of_forall fun x => ?_)
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h9 : 1 + ‖a‖ ≤ (1 + ‖x‖) * (1 + ‖x - a‖) := by
    have := norm_sub_le x (x - a)
    rw [sub_sub_cancel] at this
    nlinarith [norm_nonneg x, norm_nonneg (x - a), mul_nonneg (norm_nonneg x) (norm_nonneg (x - a))]
  calc _ ≤ ((1 + ‖x‖) * (1 + ‖x - a‖)) ^ M * (‖F x‖ * (1 * ‖φ (x - a)‖)) := by
        gcongr; exact hu x
    _ = (‖F x‖ * (1 + ‖x‖) ^ M) * (‖φ (x - a)‖ * (1 + ‖x - a‖) ^ M) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (h1 x) (by positivity)

lemma fourier_tr (φ : 𝓢(E, ℂ)) (a w : E) :
    (𝓕 (SchwartzMap.compSubConstCLM ℂ a φ) : 𝓢(E, ℂ)) w = wav (-w) a * (𝓕 φ : 𝓢(E, ℂ)) w := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, fourier_wav, fourier_wav,
    ← integral_const_mul, ← integral_sub_right_eq_self (fun v => wav (-w) a * (wav (-w) v * φ v)) a]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  dsimp only
  rw [← mul_assoc, wav_comm (-w) a, wav_comm (-w) (v - a), ← wav_add, add_sub_cancel, wav_comm]
  rfl

/-- The coefficients decay in position and in momentum. -/
lemma coef_decay (φ : 𝓢(E, ℂ)) (M : ℕ) : ∃ q : Seminorm ℂ 𝓢(E, ℂ), Continuous q ∧
    ∀ F a k, ‖coef φ F a k‖ * ((1 + ‖a‖) ^ M * (1 + ‖k‖) ^ M) ≤ q F := by
  let I := FourierTransform.fourierInvCLM ℂ 𝓢(E, ℂ)
  obtain ⟨q1, hq1, h1⟩ := overlap φ (2 * M)
  obtain ⟨q2, hq2, h2⟩ := overlap (𝓕 φ : 𝓢(E, ℂ)) (2 * M)
  refine ⟨q1 + q2.comp I.toLinearMap, hq1.add (hq2.comp I.continuous), fun F a k => ?_⟩
  change _ ≤ q1 F + q2 (I F)
  have h3 : ‖coef φ F a k‖ * (1 + ‖a‖) ^ (2 * M) ≤ q1 F := by
    have := h1 F a (fun x => wav (-k) x) fun x => (wav_norm _ _).le
    unfold coef
    simpa only [packet_apply] using this
  have h4 : ‖coef φ F a k‖ * (1 + ‖k‖) ^ (2 * M) ≤ q2 (I F) := by
    have h5 := h2 (I F) (-k) (fun x => wav (-(x - -k)) a) fun x => (wav_norm _ _).le
    rw [norm_neg] at h5
    have h6 : coef φ F a k = ∫ x, I F x * (wav (-(x - -k)) a * (𝓕 φ : 𝓢(E, ℂ)) (x - -k)) := by
      have h7 : (𝓕 (I F) : 𝓢(E, ℂ)) = F := FourierTransform.fourier_fourierInv_eq F
      have h8 := SchwartzMap.integral_fourier_mul_eq (I F) (packet φ a (-k))
      rw [h7] at h8
      refine h8.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
      dsimp only
      have h9 : (𝓕 (packet φ a (-k)) : 𝓢(E, ℂ)) = SchwartzMap.compSubConstCLM ℂ (-k)
          (𝓕 (SchwartzMap.compSubConstCLM ℂ a φ)) := FourierTransform.fourier_fourierInv_eq _
      rw [h9, SchwartzMap.compSubConstCLM_apply, fourier_tr]
    rw [h6]
    exact h5
  have h10 := norm_nonneg (coef φ F a k)
  rw [pow_mul'] at h3 h4
  nlinarith [mul_nonneg h10 (sq_nonneg ((1 + ‖a‖) ^ M - (1 + ‖k‖) ^ M)),
    apply_nonneg q1 F, apply_nonneg q2 (I F)]

/-- An integrable weight. -/
def wt (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : E) : ℝ :=
  ((1 + ‖x‖) ^ (Module.finrank ℝ E + 1))⁻¹

lemma wt_int : Integrable (wt E) := by
  have h := integrable_one_add_norm (E := E) (μ := volume) (r := (Module.finrank ℝ E + 1 : ℕ))
    (by push_cast; linarith)
  refine h.congr (Eventually.of_forall fun x => ?_)
  dsimp only [wt]
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]

lemma wt2_int : Integrable fun z : E × E => wt E z.1 * wt E z.2 := wt_int.mul_prod wt_int

/-- Coefficients against anything of polynomial growth. -/
lemma coef_int (φ : 𝓢(E, ℂ)) (p : Seminorm ℂ 𝓢(E, ℂ)) (hp : Continuous p) (F : 𝓢(E, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : E × E, ‖coef φ F z.1 z.2‖ * p (packet φ z.1 z.2) ≤
      C * (wt E z.1 * wt E z.2) := by
  obtain ⟨K, D, hD, h1⟩ := packet_growth φ p hp
  obtain ⟨q, _, h2⟩ := coef_decay φ (K + (Module.finrank ℝ E + 1))
  refine ⟨q F * D, mul_nonneg (apply_nonneg _ _) hD, fun z => ?_⟩
  have h3 := h2 F z.1 z.2
  have h4 := h1 z.1 z.2
  unfold wt
  rw [← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc _ ≤ ‖coef φ F z.1 z.2‖ * (D * ((1 + ‖z.1‖) ^ K * (1 + ‖z.2‖) ^ K)) *
        ((1 + ‖z.1‖) ^ (Module.finrank ℝ E + 1) * (1 + ‖z.2‖) ^ (Module.finrank ℝ E + 1)) := by
        gcongr
    _ = ‖coef φ F z.1 z.2‖ * ((1 + ‖z.1‖) ^ (K + (Module.finrank ℝ E + 1)) *
        (1 + ‖z.2‖) ^ (K + (Module.finrank ℝ E + 1))) * D := by rw [pow_add, pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 hD

lemma coef_int' (φ : 𝓢(E, ℂ)) (F : 𝓢(E, ℂ)) (p : Seminorm ℂ 𝓢(E, ℂ)) (hp : Continuous p) :
    Integrable fun z : E × E => ‖coef φ F z.1 z.2‖ * p (packet φ z.1 z.2) := by
  obtain ⟨C, _, h⟩ := coef_int φ p hp F
  refine (wt2_int.const_mul C).mono' ((coef_cont φ F).norm.mul
    (hp.comp (packet_cont φ))).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (apply_nonneg _ _))]
  exact h z

/-- A test is the integral of its wave packets. -/
lemma rebuild (φ : 𝓢(E, ℂ)) (hφ : ∫ x, φ x * φ x = 1) (f : 𝓢(E, ℂ)) (y : E) :
    f y = ∫ z : E × E, coef φ f z.1 z.2 * packet φ z.1 z.2 y := by
  have hi : Integrable fun z : E × E => coef φ f z.1 z.2 * packet φ z.1 z.2 y := by
    refine (coef_int' φ f _ (seminorm_cont 0 0)).mono' ((coef_cont φ f).mul ?_).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    · simp only [packet_apply]
      have := φ.continuous
      unfold wav
      fun_prop
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℂ _ y) (norm_nonneg _)
  rw [Measure.volume_eq_prod, integral_prod _ hi]
  have h1 : ∀ a, ∫ k, coef φ f a k * packet φ a k y = f y * (φ (y - a) * φ (y - a)) := by
    intro a
    let h : E → ℂ := fun x => f x * φ (x - a)
    have hh : Continuous h := f.continuous.mul (φ.continuous.comp (continuous_id.sub continuous_const))
    have hhi : Integrable h := prod_int f (SchwartzMap.compSubConstCLM ℂ a φ)
    have h2 : 𝓕 h = fun k => coef φ f a k := by
      funext k
      rw [fourier_wav]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only [h]
      rw [packet_apply]
      ring
    have h3 : Integrable (𝓕 h) := by
      rw [h2]
      obtain ⟨q, _, hq⟩ := coef_decay φ (Module.finrank ℝ E + 1)
      refine (wt_int.const_mul (q f)).mono' ((coef_cont φ f).comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (Eventually.of_forall fun k => ?_)
      unfold wt
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (hq f a k)
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith [norm_nonneg a]))
    have h4 := congrFun (hh.fourierInv_fourier_eq hhi h3) y
    rw [fourierInv_wav, h2] at h4
    have h5 : ∀ k, coef φ f a k * packet φ a k y = φ (y - a) * (wav k y * coef φ f a k) := by
      intro k; rw [packet_apply]; ring
    simp only [h5]
    rw [integral_const_mul, h4]
    dsimp only [h]
    ring
  simp only [h1]
  rw [integral_const_mul, integral_sub_left_eq_self (fun x => φ x * φ x) volume y, hφ, mul_one]

/-- A tempered functional is the integral of its values on wave packets. -/
theorem slot (φ : 𝓢(E, ℂ)) (hφ : ∫ x, φ x * φ x = 1) (f : 𝓢(E, ℂ)) (l : 𝓢(E, ℂ) →ₗ[ℂ] ℂ)
    (p : Seminorm ℂ 𝓢(E, ℂ)) (hp : Continuous p) (hl : ∀ g, ‖l g‖ ≤ p g) :
    l f = ∫ z : E × E, coef φ f z.1 z.2 * l (packet φ z.1 z.2) :=
  weak_int (coef_cont φ f) (packet_cont φ) (coef_int' φ f) f (rebuild φ hφ f) l p hp hl

end Packet

section Multi
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma curry_bound {n : ℕ} (B : MultilinearMap ℂ (fun _ : Fin (n + 1) => 𝓢(E, ℂ)) ℂ)
    (p : Seminorm ℂ 𝓢(E, ℂ)) {A : ℝ} (hB : ∀ f, ‖B f‖ ≤ A * ∏ i, p (f i)) (g : 𝓢(E, ℂ))
    (t : Fin n → 𝓢(E, ℂ)) : ‖B.curryLeft g t‖ ≤ A * p g * ∏ i, p (t i) := by
  have h := hB (Fin.cons g t)
  rw [Fin.prod_univ_succ] at h
  simp only [Fin.cons_zero, Fin.cons_succ] at h
  rw [mul_assoc]
  exact h

lemma multi_cont {X : Type*} [TopologicalSpace X] (p : Seminorm ℂ 𝓢(E, ℂ)) (hp : Continuous p) :
    ∀ (n : ℕ) (B : MultilinearMap ℂ (fun _ : Fin n => 𝓢(E, ℂ)) ℂ) (A : ℝ),
      (∀ f, ‖B f‖ ≤ A * ∏ i, p (f i)) → ∀ G : X → Fin n → 𝓢(E, ℂ),
      (∀ i, Continuous fun x => G x i) → Continuous fun x => B (G x) := by
  intro n
  induction n with
  | zero => exact fun B A _ G _ => continuous_of_const fun x y => congrArg B (Subsingleton.elim _ _)
  | succ n ih =>
    intro B A hB G hG
    refine continuous_iff_continuousAt.2 fun b => ?_
    have e : ∀ x, B (G x) = B.curryLeft (G x 0 - G b 0) (Fin.tail (G x)) +
        B.curryLeft (G b 0) (Fin.tail (G x)) := by
      intro x
      rw [← MultilinearMap.add_apply, ← map_add, sub_add_cancel, MultilinearMap.curryLeft_apply,
        Fin.cons_self_tail]
    have h1 := (ih (B.curryLeft (G b 0)) (A * p (G b 0)) (curry_bound B p hB _)
      (fun x => Fin.tail (G x)) fun i => hG i.succ).tendsto b
    have h2 : Tendsto (fun x => B.curryLeft (G x 0 - G b 0) (Fin.tail (G x))) (𝓝 b) (𝓝 0) := by
      have h3 : Continuous fun x => A * p (G x 0 - G b 0) * ∏ i, p (Fin.tail (G x) i) :=
        (continuous_const.mul (hp.comp ((hG 0).sub continuous_const))).mul
          (continuous_finsetProd _ fun i _ => hp.comp (hG i.succ))
      have h4 := h3.tendsto b
      simp only [sub_self, map_zero, mul_zero, zero_mul] at h4
      exact squeeze_zero_norm (fun x => curry_bound B p hB _ _) h4
    have h5 := h2.add h1
    rw [zero_add] at h5
    have h6 : B.curryLeft (G b 0) (Fin.tail (G b)) = B (G b) := by
      rw [MultilinearMap.curryLeft_apply, Fin.cons_self_tail]
    rw [h6] at h5
    exact h5.congr fun x => (e x).symm

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The wave packets at a tuple of positions and momenta. -/
def packs (φ : 𝓢(E, ℂ)) {n : ℕ} (z : Fin n → E × E) : Fin n → 𝓢(E, ℂ) :=
  fun i => packet φ (z i).1 (z i).2

lemma packs_cont (φ : 𝓢(E, ℂ)) {n : ℕ} (i : Fin n) :
    Continuous fun z : Fin n → E × E => packs φ z i :=
  (packet_cont φ).comp (continuous_apply i)

lemma multi_int (φ : 𝓢(E, ℂ)) (p : Seminorm ℂ 𝓢(E, ℂ)) (hp : Continuous p) {n : ℕ}
    (B : MultilinearMap ℂ (fun _ : Fin n => 𝓢(E, ℂ)) ℂ) {A : ℝ}
    (hB : ∀ f, ‖B f‖ ≤ A * ∏ i, p (f i)) (f : Fin n → 𝓢(E, ℂ)) :
    Integrable fun z : Fin n → E × E =>
      (∏ i, coef φ (f i) (z i).1 (z i).2) * B (packs φ z) := by
  have h1 : Integrable fun z : Fin n → E × E =>
      ∏ i, ‖coef φ (f i) (z i).1 (z i).2‖ * p (packet φ (z i).1 (z i).2) :=
    Integrable.fintype_prod (f := fun i (z : E × E) => ‖coef φ (f i) z.1 z.2‖ *
      p (packet φ z.1 z.2)) fun i => coef_int' φ (f i) p hp
  refine (h1.const_mul A).mono' ?_ (Eventually.of_forall fun z => ?_)
  · refine Continuous.aestronglyMeasurable (Continuous.mul ?_
      (multi_cont p hp n B A hB _ (packs_cont φ)))
    exact continuous_finsetProd _ fun i _ => (coef_cont φ (f i)).comp (continuous_apply i)
  · rw [norm_mul, norm_prod, Finset.prod_mul_distrib]
    calc _ ≤ (∏ i, ‖coef φ (f i) (z i).1 (z i).2‖) * (A * ∏ i, p (packs φ z i)) :=
          mul_le_mul_of_nonneg_left (hB _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      _ = _ := by unfold packs; ring

/-- A bounded multilinear form is the integral of its values on wave packets. -/
theorem multi (φ : 𝓢(E, ℂ)) (hφ : ∫ x, φ x * φ x = 1) (p : Seminorm ℂ 𝓢(E, ℂ))
    (hp : Continuous p) : ∀ (n : ℕ) (B : MultilinearMap ℂ (fun _ : Fin n => 𝓢(E, ℂ)) ℂ) (A : ℝ),
      0 ≤ A → (∀ f, ‖B f‖ ≤ A * ∏ i, p (f i)) → ∀ f : Fin n → 𝓢(E, ℂ),
      B f = ∫ z : Fin n → E × E, (∏ i, coef φ (f i) (z i).1 (z i).2) * B (packs φ z) := by
  intro n
  induction n with
  | zero =>
    intro B A _ _ f
    have h : ∀ z : Fin 0 → E × E, (∏ i, coef φ (f i) (z i).1 (z i).2) * B (packs φ z) = B f := by
      intro z
      rw [Fin.prod_univ_zero, one_mul]
      exact congrArg B (Subsingleton.elim _ _)
    simp only [h]
    rw [volume_pi, Measure.pi_of_empty, integral_dirac]
  | succ n ih =>
    intro B A hA hB f
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E × E) 0
    have he : MeasurePreserving e.symm :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => E × E) 0).symm
    have hes : ∀ (a : E × E) (t : Fin n → E × E), e.symm (a, t) = Fin.cons a t := by
      intro a t
      rw [MeasurableEquiv.symm_apply_eq]
      exact Prod.ext rfl (funext fun j => rfl)
    let Ψ : (Fin (n + 1) → E × E) → ℂ := fun z =>
      (∏ i, coef φ (f i) (z i).1 (z i).2) * B (packs φ z)
    have hΨ : Integrable Ψ := multi_int φ p hp B hB f
    have hΨ' : Integrable fun w => Ψ (e.symm w) :=
      (he.integrable_comp_emb e.symm.measurableEmbedding).2 hΨ
    have h1 : ∫ z, Ψ z = ∫ a, ∫ t, Ψ (e.symm (a, t)) := by
      rw [← he.integral_comp' Ψ, Measure.volume_eq_prod, integral_prod _ hΨ']
    change B f = ∫ z, Ψ z
    rw [h1]
    let l : 𝓢(E, ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun g => B.curryLeft g (Fin.tail f)
        map_add' := fun g h => by rw [map_add, MultilinearMap.add_apply]
        map_smul' := fun c g => by rw [map_smul, MultilinearMap.smul_apply, RingHom.id_apply] }
    have hc : 0 ≤ A * ∏ i, p (Fin.tail f i) :=
      mul_nonneg hA (Finset.prod_nonneg fun _ _ => apply_nonneg _ _)
    let C : NNReal := ⟨A * ∏ i, p (Fin.tail f i), hc⟩
    have h2 := slot φ hφ (f 0) l (C • p) (hp.const_smul C) fun g => by
      refine (curry_bound B p hB g (Fin.tail f)).trans (le_of_eq ?_)
      change _ = (A * ∏ i, p (Fin.tail f i)) * p g
      ring
    have h3 : l (f 0) = B f := by
      change B.curryLeft (f 0) (Fin.tail f) = _
      rw [MultilinearMap.curryLeft_apply, Fin.cons_self_tail]
    rw [← h3, h2]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    dsimp only
    have h4 := ih (B.curryLeft (packet φ a.1 a.2)) (A * p (packet φ a.1 a.2))
      (mul_nonneg hA (apply_nonneg _ _)) (curry_bound B p hB _) (Fin.tail f)
    change _ * B.curryLeft (packet φ a.1 a.2) (Fin.tail f) = _
    rw [h4, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only [Ψ]
    rw [hes, Fin.prod_univ_succ, MultilinearMap.curryLeft_apply]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← mul_assoc]
    congr 2
    funext i
    refine Fin.cases rfl (fun j => rfl) i

end Multi

section Kernel

lemma one_add_sum_le {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have h1 : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg fun i _ => ha i
    nlinarith [ha i, mul_nonneg (ha i) h1]

lemma pts_norm {n : ℕ} (x : Points n) : ‖x‖ ≤ ∏ i, (1 + ‖x.ofLp i‖) := by
  have h5 : x = ∑ i, PiLp.single 2 i (x.ofLp i) := by
    ext j : 1
    simp
  have h6 : ‖x‖ ≤ ∑ i, ‖x.ofLp i‖ := by
    conv_lhs => rw [h5]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [PiLp.norm_single]
  have h7 := one_add_sum_le Finset.univ (fun i => ‖x.ofLp i‖) fun i => norm_nonneg _
  linarith

/-- The derivatives of one factor. -/
lemma factor_iter {n : ℕ} (f : YangMills.TestFunction) (i : Fin n) (m : ℕ) (x : Points n) :
    ‖iteratedFDeriv ℝ m (fun x : Points n => f (x.ofLp i)) x‖ ≤ ‖iteratedFDeriv ℝ m f (x.ofLp i)‖ := by
  let L : Points n →L[ℝ] Spacetime := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => Spacetime) i
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun y => by
    rw [one_mul]; exact PiLp.norm_apply_le y i
  have h := L.iteratedFDeriv_comp_right (f.smooth m) x le_rfl
  change ‖iteratedFDeriv ℝ m (⇑f ∘ ⇑L) x‖ ≤ _
  rw [h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => hL

lemma factor_decay (f : YangMills.TestFunction) (k m : ℕ) (y : Spacetime) :
    (1 + ‖y‖) ^ k * ‖iteratedFDeriv ℝ m f y‖ ≤
      (1 + 1) ^ k * (SchwartzMap.seminorm ℂ k m f + SchwartzMap.seminorm ℂ 0 m f) := by
  have h2 := split_pow (norm_nonneg y) zero_le_one k
  rw [add_comm ‖y‖ 1] at h2
  have h3 := SchwartzMap.le_seminorm ℂ k m f y
  have h4 := iter_le f m y
  calc _ ≤ ((1 + 1) ^ k * (‖y‖ ^ k + 1)) * ‖iteratedFDeriv ℝ m f y‖ :=
        mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    _ = (1 + 1) ^ k * (‖y‖ ^ k * ‖iteratedFDeriv ℝ m f y‖ + ‖iteratedFDeriv ℝ m f y‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add h3 h4) (by positivity)

/-- The product of tests in the single variables, as a test. -/
def tensorS {n : ℕ} (f : Fin n → YangMills.TestFunction) : 𝓢(Points n, ℂ) where
  toFun := Hierarchy.tensorTest f
  smooth' := tensor_smooth f
  decay' := by
    classical
    intro k m
    let C : Fin n → ℕ → ℝ := fun i j =>
      (1 + 1) ^ k * (SchwartzMap.seminorm ℂ k j (f i) + SchwartzMap.seminorm ℂ 0 j (f i))
    refine ⟨∑ p ∈ (Finset.univ : Finset (Fin n)).sym m, ((p : Multiset (Fin n)).countPerms : ℝ) *
      ∏ i, C i ((p : Multiset (Fin n)).count i), fun x => ?_⟩
    have hs : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        ContDiff ℝ m (fun x : Points n => f i (x.ofLp i)) := fun i _ =>
      ((f i).smooth m).comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => Spacetime) i).contDiff
    have h1 := norm_iteratedFDeriv_prod_le (𝕜 := ℝ) hs (x := x) (n := m) le_rfl
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h2 : ‖x‖ ^ k ≤ ∏ i, (1 + ‖x.ofLp i‖) ^ k := by
      rw [Finset.prod_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (pts_norm x) k
    refine (mul_le_mul_of_nonneg_right h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _)).trans ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => ?_
    exact (mul_le_mul_of_nonneg_left (factor_iter (f i) i _ x) (by positivity)).trans
      (factor_decay (f i) k _ _)

lemma tensorS_apply {n : ℕ} (f : Fin n → YangMills.TestFunction) (x : Points n) :
    tensorS f x = ∏ i, f i (x.ofLp i) := rfl

/-- Fubini for products, up to the normalisation of the volume. -/
lemma pts_int (n : ℕ) : ∃ c : ℂ, c ≠ 0 ∧ ∀ f : Fin n → Spacetime → ℂ,
    ∫ x : Points n, ∏ i, f i (x.ofLp i) = c * ∏ i, ∫ y, f i y := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => Spacetime)
  let μ : Measure (Fin n → Spacetime) := (volume : Measure (Points n)).map e
  have : μ.IsAddHaarMeasure := e.isAddHaarMeasure_map volume
  let c := Measure.addHaarScalarFactor μ (volume : Measure (Fin n → Spacetime))
  have hc : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  refine ⟨((c : ℝ) : ℂ), by exact_mod_cast hc.ne', fun f => ?_⟩
  have h1 : ∫ x : Points n, ∏ i, f i (x.ofLp i) = ∫ y, ∏ i, f i (y i) ∂μ :=
    (e.toHomeomorph.measurableEmbedding.integral_map fun y : Fin n → Spacetime => ∏ i, f i (y i)).symm
  have h2 : μ = c • (volume : Measure (Fin n → Spacetime)) :=
    Measure.isAddLeftInvariant_eq_smul _ _
  rw [h1, h2, integral_smul_nnreal_measure, integral_fintype_prod_volume_eq_prod]
  rfl

/-- The positions of a tuple of packets. -/
def posn {n : ℕ} (z : Fin n → Spacetime × Spacetime) : Points n := WithLp.toLp 2 fun i => (z i).1

/-- The momenta of a tuple of packets. -/
def momn {n : ℕ} (z : Fin n → Spacetime × Spacetime) : Points n := WithLp.toLp 2 fun i => (z i).2

lemma wav_prod {n : ℕ} (k x : Points n) : wav k x = ∏ i, wav (k.ofLp i) (x.ofLp i) := by
  unfold wav
  rw [← Complex.exp_sum, PiLp.inner_apply]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]

lemma coef_tensor {n : ℕ} {c : ℂ} (hc : ∀ f : Fin n → Spacetime → ℂ,
    ∫ x : Points n, ∏ i, f i (x.ofLp i) = c * ∏ i, ∫ y, f i y) (φ : YangMills.TestFunction)
    (f : Fin n → YangMills.TestFunction) (z : Fin n → Spacetime × Spacetime) :
    coef (tensorS fun _ => φ) (tensorS f) (posn z) (momn z) =
      c * ∏ i, coef φ (f i) (z i).1 (z i).2 := by
  unfold coef
  rw [← hc fun i y => f i y * packet φ (z i).1 (-(z i).2) y]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [packet_apply, tensorS_apply, tensorS_apply, wav_prod, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [packet_apply]
  rfl

lemma window : ∃ φ : YangMills.TestFunction, ∫ x, φ x * φ x = 1 := by
  let b : ContDiffBump (0 : Spacetime) := ⟨1, 2, one_pos, one_lt_two⟩
  have hbs : HasCompactSupport fun x => (b x : ℂ) := b.hasCompactSupport.comp_left Complex.ofReal_zero
  let g : YangMills.TestFunction :=
    hbs.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have hpos : 0 < ∫ x, b x * b x := by
    refine (b.continuous.mul b.continuous).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (b.hasCompactSupport.mul_right) (fun x => mul_self_nonneg _) (x := 0) ?_
    have := b.pos_of_mem_ball (mem_ball_self b.rOut_pos)
    exact (mul_pos this this).ne'
  let I : ℝ := ∫ x, b x * b x
  let c : ℝ := (Real.sqrt I)⁻¹
  have hc : c * c * I = 1 := by
    have h1 : Real.sqrt I * Real.sqrt I = I := Real.mul_self_sqrt hpos.le
    have h2 : Real.sqrt I ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    dsimp only [c]
    rw [← mul_inv, h1, inv_mul_cancel₀ hpos.ne']
  refine ⟨(c : ℂ) • g, ?_⟩
  have h1 : ∀ x, ((c : ℂ) • g) x * ((c : ℂ) • g) x = ((c * c * (b x * b x) : ℝ) : ℂ) := by
    intro x
    change ((c : ℂ) * (b x : ℂ)) * ((c : ℂ) * (b x : ℂ)) = _
    push_cast
    ring
  simp only [h1]
  rw [integral_complex_ofReal, integral_const_mul]
  exact_mod_cast hc

lemma sup_cont (s : Finset (ℕ × ℕ)) :
    Continuous (⇑(s.sup (schwartzSeminormFamily ℂ Spacetime ℂ) :
      Seminorm ℂ YangMills.TestFunction)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty]
    exact continuous_zero
  | insert i s hi ih =>
    rw [Finset.sup_insert]
    exact ((schwartz_withSeminorms ℂ Spacetime ℂ).continuous_seminorm i).sup ih

lemma coef_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (φ F G : 𝓢(E, ℂ)) (a k : E) :
    coef φ (F + G) a k = coef φ F a k + coef φ G a k := by
  unfold coef
  rw [← integral_add (prod_int F _) (prod_int G _)]
  exact integral_congr_ae (Eventually.of_forall fun x => add_mul _ _ _)

lemma coef_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (φ F : 𝓢(E, ℂ)) (c : ℂ) (a k : E) :
    coef φ (c • F) a k = c * coef φ F a k := by
  unfold coef
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => mul_assoc _ _ _)

lemma prod_weight {n : ℕ} (s : ℕ) (x : Points n) :
    ∏ i, (1 + ‖x.ofLp i‖) ^ s ≤ (1 + ‖x‖) ^ (s * n) := by
  have h : ∏ i : Fin n, (1 + ‖x.ofLp i‖) ^ s ≤ ∏ _i : Fin n, (1 + ‖x‖) ^ s :=
    Finset.prod_le_prod (fun _ _ => by positivity) fun i _ =>
      pow_le_pow_left₀ (by positivity) (by linarith [PiLp.norm_apply_le x i]) s
  refine h.trans (le_of_eq ?_)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]

lemma posn_cont {n : ℕ} : Continuous (posn (n := n)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (continuous_apply i).fst)

lemma momn_cont {n : ℕ} : Continuous (momn (n := n)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (continuous_apply i).snd)

lemma coef_comp {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace X] (φ F : 𝓢(E, ℂ))
    {u v : X → E} (hu : Continuous u) (hv : Continuous v) :
    Continuous fun x => coef φ F (u x) (v x) := by
  have h1 : Continuous fun x => (u x, v x) := hu.prodMk hv
  have h2 := (coef_cont φ F).comp h1
  exact h2

/-- The integrable weight of a tuple of packets. -/
def wtn {n : ℕ} (z : Fin n → Spacetime × Spacetime) : ℝ :=
  ∏ i, (wt Spacetime (z i).1 * wt Spacetime (z i).2)

lemma wtn_nonneg {n : ℕ} (z : Fin n → Spacetime × Spacetime) : 0 ≤ wtn z :=
  Finset.prod_nonneg fun i _ => by unfold wt; positivity

lemma kern_bound {n K : ℕ} (B : MultilinearMap ℂ (fun _ : Fin n => YangMills.TestFunction) ℂ)
    (p : Seminorm ℂ YangMills.TestFunction) {A D : ℝ} (hA : 0 ≤ A)
    (hB : ∀ f, ‖B f‖ ≤ A * ∏ i, p (f i)) {φ : YangMills.TestFunction} (Φ : 𝓢(Points n, ℂ))
    (hD : 0 ≤ D) (h1 : ∀ a k, p (packet φ a k) ≤ D * ((1 + ‖a‖) ^ K * (1 + ‖k‖) ^ K))
    {q : Seminorm ℂ 𝓢(Points n, ℂ)}
    (h2 : ∀ F a k, ‖coef Φ F a k‖ * ((1 + ‖a‖) ^ ((K + (Module.finrank ℝ Spacetime + 1)) * n) *
      (1 + ‖k‖) ^ ((K + (Module.finrank ℝ Spacetime + 1)) * n)) ≤ q F)
    (F : 𝓢(Points n, ℂ)) (z : Fin n → Spacetime × Spacetime) :
    ‖coef Φ F (posn z) (momn z) * B (packs φ z)‖ ≤ (A * D ^ n * wtn z) * q F := by
  have h3 : ‖B (packs φ z)‖ ≤ A * ∏ i, (D * ((1 + ‖(z i).1‖) ^ K * (1 + ‖(z i).2‖) ^ K)) :=
    (hB _).trans (mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod (fun _ _ => apply_nonneg _ _) fun i _ => h1 _ _) hA)
  have h4 : ∀ y : Spacetime, (1 + ‖y‖) ^ K = (1 + ‖y‖) ^ (K + (Module.finrank ℝ Spacetime + 1)) * wt Spacetime y := by
    intro y
    unfold wt
    rw [pow_add, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  have h5 : ∏ i, (D * ((1 + ‖(z i).1‖) ^ K * (1 + ‖(z i).2‖) ^ K)) =
      D ^ n * ((∏ i, (1 + ‖(posn z).ofLp i‖) ^ (K + (Module.finrank ℝ Spacetime + 1))) *
        (∏ i, (1 + ‖(momn z).ofLp i‖) ^ (K + (Module.finrank ℝ Spacetime + 1))) * wtn z) := by
    unfold wtn
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [h4 (z i).1, h4 (z i).2]
    change _ = (1 + ‖(z i).1‖) ^ (K + (Module.finrank ℝ Spacetime + 1)) * (1 + ‖(z i).2‖) ^ (K + (Module.finrank ℝ Spacetime + 1)) * _
    ring
  have hw0 : 0 ≤ wtn z := Finset.prod_nonneg fun i _ => by unfold wt; positivity
  have h6 : (∏ i, (1 + ‖(posn z).ofLp i‖) ^ (K + (Module.finrank ℝ Spacetime + 1))) * (∏ i, (1 + ‖(momn z).ofLp i‖) ^ (K + (Module.finrank ℝ Spacetime + 1))) ≤
      (1 + ‖posn z‖) ^ ((K + (Module.finrank ℝ Spacetime + 1)) * n) * (1 + ‖momn z‖) ^ ((K + (Module.finrank ℝ Spacetime + 1)) * n) :=
    mul_le_mul (prod_weight _ _) (prod_weight _ _)
      (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
  rw [norm_mul]
  rw [h5] at h3
  calc _ ≤ ‖coef Φ F (posn z) (momn z)‖ * (A * (D ^ n * (((1 + ‖posn z‖) ^ ((K + (Module.finrank ℝ Spacetime + 1)) * n) *
        (1 + ‖momn z‖) ^ ((K + (Module.finrank ℝ Spacetime + 1)) * n)) * wtn z))) := by
        refine mul_le_mul_of_nonneg_left (h3.trans ?_) (norm_nonneg _)
        refine mul_le_mul_of_nonneg_left ?_ hA
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hD n)
        exact mul_le_mul_of_nonneg_right h6 hw0
    _ = (A * D ^ n * wtn z) * (‖coef Φ F (posn z) (momn z)‖ * ((1 + ‖posn z‖) ^ ((K + (Module.finrank ℝ Spacetime + 1)) * n) *
        (1 + ‖momn z‖) ^ ((K + (Module.finrank ℝ Spacetime + 1)) * n))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h2 F _ _)
        (mul_nonneg (mul_nonneg hA (pow_nonneg hD n)) hw0)

/-- **The kernel theorem.** A multilinear form in the tests with a joint seminorm bound is given on
products by a tempered distribution. -/
theorem kernel (n : ℕ) (B : MultilinearMap ℂ (fun _ : Fin n => YangMills.TestFunction) ℂ)
    (hB : ∃ (A : ℝ) (j : ℕ), ∀ f : Fin n → YangMills.TestFunction,
      ‖B f‖ ≤ A * ∏ i, (Finset.Iic (j, j)).sup (schwartzSeminormFamily ℂ Spacetime ℂ) (f i)) :
    ∃ Λ : 𝓢(Points n, ℂ) →L[ℂ] ℂ, ∀ f : Fin n → YangMills.TestFunction, Λ (tensorS f) = B f := by
  obtain ⟨A₀, j, hB₀⟩ := hB
  let p : Seminorm ℂ YangMills.TestFunction :=
    (Finset.Iic (j, j)).sup (schwartzSeminormFamily ℂ Spacetime ℂ)
  have hp : Continuous p := sup_cont _
  let A : ℝ := max A₀ 0
  have hA : 0 ≤ A := le_max_right _ _
  have hB : ∀ f, ‖B f‖ ≤ A * ∏ i, p (f i) := fun f => (hB₀ f).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Finset.prod_nonneg fun _ _ => apply_nonneg _ _))
  obtain ⟨φ, hφ⟩ := window
  obtain ⟨c, hc0, hc⟩ := pts_int n
  let Φ : 𝓢(Points n, ℂ) := tensorS fun _ => φ
  obtain ⟨K, D, hD, h1⟩ := packet_growth φ p hp
  obtain ⟨q, hq, h2⟩ := coef_decay Φ ((K + (Module.finrank ℝ Spacetime + 1)) * n)
  have hw : Integrable (wtn (n := n)) := Integrable.fintype_prod
    (f := fun _ (z : Spacetime × Spacetime) => wt Spacetime z.1 * wt Spacetime z.2) fun _ => wt2_int
  have hbd : ∀ F z, ‖coef Φ F (posn z) (momn z) * B (packs φ z)‖ ≤ (A * D ^ n * wtn z) * q F :=
    fun F z => kern_bound B p hA hB Φ hD h1 h2 F z
  have hint : ∀ F, Integrable fun z => coef Φ F (posn z) (momn z) * B (packs φ z) := fun F => by
    have h3 : Continuous fun z => coef Φ F (posn z) (momn z) :=
      coef_comp Φ F posn_cont momn_cont
    exact ((hw.const_mul (A * D ^ n)).mul_const (q F)).mono'
      (h3.mul (multi_cont p hp n B A hB _ (packs_cont φ))).aestronglyMeasurable
      (Eventually.of_forall (hbd F))
  let Λ₀ : 𝓢(Points n, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun F => ∫ z, coef Φ F (posn z) (momn z) * B (packs φ z)
      map_add' := fun F G => by
        rw [← integral_add (hint F) (hint G)]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only
        rw [coef_add, add_mul]
      map_smul' := fun a F => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only
        rw [coef_smul, mul_assoc] }
  have hw1 : 0 ≤ ∫ z : Fin n → Spacetime × Spacetime, A * D ^ n * wtn z := integral_nonneg fun z =>
    mul_nonneg (mul_nonneg hA (pow_nonneg hD n)) (wtn_nonneg z)
  let C : NNReal := ⟨∫ z : Fin n → Spacetime × Spacetime, A * D ^ n * wtn z, hw1⟩
  have hΛ : Continuous Λ₀ := by
    refine lin_cont Λ₀ (C • q) (hq.const_smul C) fun F => ?_
    change ‖∫ z, coef Φ F (posn z) (momn z) * B (packs φ z)‖ ≤
      (∫ z : Fin n → Spacetime × Spacetime, A * D ^ n * wtn z) * q F
    rw [← integral_mul_const]
    exact norm_integral_le_of_norm_le ((hw.const_mul _).mul_const _) (Eventually.of_forall (hbd F))
  refine ⟨c⁻¹ • (⟨Λ₀, hΛ⟩ : 𝓢(Points n, ℂ) →L[ℂ] ℂ), fun f => ?_⟩
  change c⁻¹ * ∫ z, coef Φ (tensorS f) (posn z) (momn z) * B (packs φ z) = B f
  have h7 : ∀ z, coef Φ (tensorS f) (posn z) (momn z) * B (packs φ z) =
      c * ((∏ i, coef φ (f i) (z i).1 (z i).2) * B (packs φ z)) := by
    intro z
    rw [coef_tensor hc φ f z, mul_assoc]
  simp only [h7]
  rw [integral_const_mul, inv_mul_cancel_left₀ hc0, ← multi φ hφ p hp n B A hA hB f]

end Kernel

end OMA.YMKernel

end

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro n B hB
  obtain ⟨Λ, h⟩ := OMA.YMKernel.kernel n B hB
  exact ⟨Λ, fun f => ⟨OMA.YMKernel.tensorS f, fun _ => rfl, h f⟩⟩
