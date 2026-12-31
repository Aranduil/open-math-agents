import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

-- Step wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1
-- Credit: @vince-gonzalez

/-!
# Products of tests in the single variables span a dense space

The convolution of a test `F` with a narrow product bump is an average of translates of the bump,
and each translate is again a product. The average is taken in a Banach space of finitely many
weighted derivatives, so it lies in the closed span of products. The derivatives of a convolution
fall on either factor (`conv_deriv`, `conv_symm`), so the average is near `F` when the bump is
narrow (`jet_near`). Hence the span is dense (`mollify`).
-/

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Metric SchwartzMap
open scoped Topology ContDiff

noncomputable section

namespace OMA.YMDense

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

section Products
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
    ∫ v, φ v = 1 ∧ ∫ v, ‖φ v‖ = 1 ∧ ∀ v, φ v ≠ 0 → ‖v‖ < δ := by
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
  refine ⟨(c : ℂ) • ψ, c, f, fun x => rfl, ?_, ?_, fun v hv => ?_⟩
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

theorem products_dense (n : ℕ) : Dense (Submodule.span ℂ {F : 𝓢(Points n, ℂ) |
    ∃ f : Fin n → YangMills.TestFunction, ∀ x, F x = Hierarchy.tensorTest f x} :
      Set 𝓢(Points n, ℂ)) := by
  refine mollify _ fun δ hδ => ?_
  obtain ⟨φ, c, f, h1, h2, h3, h4⟩ := bump n hδ
  refine ⟨φ, h2, h3, h4, fun v => ?_⟩
  by_cases hc : c = 0
  · exfalso
    have : ∀ x, φ x = 0 := fun x => by rw [h1, hc, zero_mul]
    simp [this] at h2
  have h5 : c⁻¹ • SchwartzMap.compSubConstCLM ℂ v φ ∈ {F : 𝓢(Points n, ℂ) |
      ∃ f : Fin n → YangMills.TestFunction, ∀ x, F x = Hierarchy.tensorTest f x} := by
    refine ⟨fun i => SchwartzMap.compSubConstCLM ℂ (v.ofLp i) (f i), fun x => ?_⟩
    rw [← tensor_tr, SchwartzMap.smul_apply, SchwartzMap.compSubConstCLM_apply, h1, smul_eq_mul,
      inv_mul_cancel_left₀ hc]
  have h6 := Submodule.smul_mem _ c (Submodule.subset_span (R := ℂ) h5)
  rwa [smul_inv_smul₀ hc] at h6

end Products

end OMA.YMDense

end

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 :=
  fun n => OMA.YMDense.products_dense n
