import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1

-- Step wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H1.R1.H2.R1
-- Credit: @vince-gonzalez

/-!
# The energy gap of a field passes to its adjoint

Let `u = φ(l) g̅ Ω` and `u' = φ(l*) g Ω` with `g` compactly supported.

1. By locality `⟨u', U(x) u'⟩ = ⟨u, U(-x) u⟩` once `x` moves the support of `g` to spacelike distance
   (`swap_adj`, `char_eq`).
2. Take `x` at distance `R` along a boosted axis and time `t` in the boosted frame. The left side extends
   to the upper half plane in `t` by positivity of the energy. The right side extends to the lower half
   plane and decays there, by the gap of `φ(l)`. They agree for `|t| < R - C`, so they glue to one
   holomorphic function, and the maximum principle gives exponential decay in `R` at `t = 0`
   (`wedge`, `adj_decay`).
3. Decay along an arc of boosted axes excludes low energy, by Jensen's inequality on the disk of complex
   directions (`low_arc`). The threshold depends only on the gap of `φ(l)`, not on `g`.
4. Compactly supported tests are dense and the field is tempered, so the gap holds for all tests
   (`adj_gap`).
-/

namespace OMA.YMAdjointGap
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Metric SchwartzMap
open scoped Topology ContDiff

noncomputable section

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


section Wedge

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

lemma uni_up (z : ℂ) (hz : 0 ≤ z.im) : UniqueDiffWithinAt ℂ {w : ℂ | 0 ≤ w.im} z := by
  rw [uniqueDiffWithinAt_iff_accPt, accPt_iff_frequently]
  have t : Tendsto (fun s : ℝ => z + (s : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 z) := by
    have : Continuous fun s : ℝ => z + (s : ℂ) * Complex.I := by fun_prop
    have := this.tendsto 0
    rw [Complex.ofReal_zero, zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine t.frequently (Eventually.frequently ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : (0 : ℝ) < s := hs
  refine ⟨fun h => ?_, ?_⟩
  · have := congrArg Complex.im h
    simp at this; exact hs'.ne' this
  · change 0 ≤ (z + (s : ℂ) * Complex.I).im
    simp; linarith

lemma uni_dn (z : ℂ) (hz : z.im ≤ 0) : UniqueDiffWithinAt ℂ {w : ℂ | w.im ≤ 0} z := by
  rw [uniqueDiffWithinAt_iff_accPt, accPt_iff_frequently]
  have t : Tendsto (fun s : ℝ => z - (s : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 z) := by
    have : Continuous fun s : ℝ => z - (s : ℂ) * Complex.I := by fun_prop
    have := this.tendsto 0
    rw [Complex.ofReal_zero, zero_mul, sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine t.frequently (Eventually.frequently ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : (0 : ℝ) < s := hs
  refine ⟨fun h => ?_, ?_⟩
  · have := congrArg Complex.im h
    simp at this; exact hs'.ne' this
  · change (z - (s : ℂ) * Complex.I).im ≤ 0
    simp; linarith

/-- Two functions, holomorphic above and below a real interval on which they agree, one of them decaying:
the value in the middle is small. -/
lemma wedge {F1 F2 Θ1 Θ2 : ℂ → ℂ} {M c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) (hM : 0 ≤ M)
    (h1 : ∀ z : ℂ, 0 ≤ z.im → HasDerivWithinAt Θ1 (F1 z) {w | 0 ≤ w.im} z)
    (h2 : ∀ z : ℂ, z.im ≤ 0 → HasDerivWithinAt Θ2 (F2 z) {w | w.im ≤ 0} z)
    (b1 : ∀ z : ℂ, 0 ≤ z.im → ‖F1 z‖ ≤ M) (b2 : ∀ z : ℂ, z.im ≤ 0 → ‖F2 z‖ ≤ M * Real.exp (c * z.im))
    (he : ∀ t : ℝ, |t| < ρ → F1 t = F2 t) : ‖F1 0‖ ≤ M * Real.exp (-(c * ρ / 8)) := by
  let u : ℂ → ℂ := fun z => Θ1 z - Θ1 0
  let v : ℂ → ℂ := fun z => Θ2 z - Θ2 0
  let D : Set ℂ := ball 0 ρ
  have hu : ∀ z : ℂ, 0 ≤ z.im → HasDerivWithinAt u (F1 z) {w | 0 ≤ w.im} z := fun z hz => (h1 z hz).sub_const _
  have hv : ∀ z : ℂ, z.im ≤ 0 → HasDerivWithinAt v (F2 z) {w | w.im ≤ 0} z := fun z hz => (h2 z hz).sub_const _
  have huv : ∀ s : ℝ, (s : ℂ) ∈ D → u s = v s := by
    intro s hs
    have hs' : |s| < ρ := by simpa [D] using hs
    have d : ∀ t ∈ Ioo (-ρ) ρ, HasDerivWithinAt (fun t : ℝ => u t - v t) (0 : ℂ) (Ioo (-ρ) ρ) t := fun t ht => by
      have e1 : HasDerivAt (fun t : ℝ => u t) (F1 t) t := by
        have := (hu t (by simp)).comp_hasDerivAt t (Complex.ofRealCLM.hasDerivAt (x := t)) (Eventually.of_forall fun s => by
          change 0 ≤ ((s : ℝ) : ℂ).im; simp)
        simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] at this
        exact this
      have e2 : HasDerivAt (fun t : ℝ => v t) (F2 t) t := by
        have := (hv t (by simp)).comp_hasDerivAt t (Complex.ofRealCLM.hasDerivAt (x := t)) (Eventually.of_forall fun s => by
          change ((s : ℝ) : ℂ).im ≤ 0; simp)
        simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] at this
        exact this
      have e3 := e1.sub e2
      rw [he t (abs_lt.2 ht), sub_self] at e3
      exact e3.hasDerivWithinAt
    have := (convex_Ioo (-ρ) ρ).norm_image_sub_le_of_norm_hasDerivWithin_le d (C := 0) (fun t _ => by rw [norm_zero])
      (show (0 : ℝ) ∈ Ioo (-ρ) ρ from ⟨by linarith, hρ⟩) (abs_lt.1 hs')
    rw [zero_mul, norm_le_zero_iff] at this
    simp only [Complex.ofReal_zero, u, v, sub_self, sub_zero] at this
    exact sub_eq_zero.1 this
  let G : ℂ → ℂ := fun w => if 0 ≤ w.im then u w else v w
  have hG : DifferentiableOn ℂ G D := half isOpen_ball
    (fun z hz => ((hu z hz.2).mono inter_subset_right).differentiableWithinAt)
    (fun z hz => ((hv z hz.2).mono inter_subset_right).differentiableWithinAt) huv
  have hGa : ∀ z ∈ D, HasDerivAt G (deriv G z) z := fun z hz => (hG.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have e1 : ∀ z ∈ D, 0 ≤ z.im → deriv G z = F1 z := fun z hz h0 =>
    (uni_up z h0).eq_deriv _ (hGa z hz).hasDerivWithinAt ((hu z h0).congr (fun w hw => if_pos hw) (if_pos h0))
  have e2 : ∀ z ∈ D, z.im ≤ 0 → deriv G z = F2 z := fun z hz h0 => by
    have hN : HasDerivWithinAt G (deriv G z) ({w : ℂ | w.im ≤ 0} ∩ D) z := (hGa z hz).hasDerivWithinAt
    have g0 : ∀ w ∈ {w : ℂ | w.im ≤ 0} ∩ D, G w = v w := fun w hw => by
      by_cases h3 : 0 ≤ w.im
      · have h4 : w.im = 0 := le_antisymm hw.1 h3
        have : w = ((w.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using h4)
        refine (if_pos h3).trans ?_
        rw [this]; exact huv _ (this ▸ hw.2)
      · exact if_neg h3
    exact ((uni_dn z h0).inter (isOpen_ball.mem_nhds hz)).eq_deriv _ hN
      (((hv z h0).mono inter_subset_left).congr g0 (g0 z ⟨h0, hz⟩))
  let r := ρ / 2
  have hr : 0 < r := half_pos hρ
  let κ := c * r / 4
  let q : ℂ → ℂ := fun z => Complex.I * (c / 2 : ℝ) * z + ((κ : ℝ) : ℂ) - ((κ / r ^ 2 : ℝ) : ℂ) * z ^ 2
  have hq : ∀ z : ℂ, (q z).re = -(c / 2 * z.im) + κ - κ / r ^ 2 * (z.re ^ 2 - z.im ^ 2) := fun z => by
    simp only [q, Complex.sub_re, Complex.add_re, Complex.ofReal_re, pow_two, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_im]
    ring
  have hrD : closedBall (0 : ℂ) r ⊆ D := closedBall_subset_ball (by simp only [r]; linarith)
  have hK : DiffContOnCl ℂ (fun z => deriv G z * Complex.exp (q z)) (ball 0 r) := by
    refine DifferentiableOn.diffContOnCl ?_
    have hq' : Differentiable ℂ fun z => Complex.exp (q z) := by simp only [q]; fun_prop
    exact ((hG.deriv isOpen_ball).mono (closure_ball_subset_closedBall.trans hrD)).mul hq'.differentiableOn
  have key := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hK (C := M) (fun z hz => by
    rw [frontier_ball _ hr.ne'] at hz
    have hzr : ‖z‖ = r := by simpa using hz
    have hzD : z ∈ D := hrD (sphere_subset_closedBall hz)
    have h5 : z.re ^ 2 + z.im ^ 2 = r ^ 2 := by
      rw [← hzr, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have h6 : (q z).re = -(c / 2 * z.im) + c / 2 * (z.im ^ 2 / r) := by
      rw [hq]
      have : z.re ^ 2 = r ^ 2 - z.im ^ 2 := by linarith
      rw [this]; simp only [κ]; field_simp; ring
    have h7 : |z.im| ≤ r := hzr ▸ Complex.abs_im_le_norm z
    have h8 : z.im ^ 2 / r ≤ |z.im| := by
      rw [div_le_iff₀ hr, ← sq_abs, sq]; exact mul_le_mul_of_nonneg_left h7 (abs_nonneg _)
    rw [norm_mul, Complex.norm_exp, h6]
    rcases le_total 0 z.im with h9 | h9
    · rw [e1 z hzD h9]
      rw [abs_of_nonneg h9] at h8
      calc _ ≤ M * Real.exp 0 := mul_le_mul (b1 z h9) (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_nonneg _) hM
        _ = M := by rw [Real.exp_zero, mul_one]
    · rw [e2 z hzD h9]
      rw [abs_of_nonpos h9] at h8
      calc _ ≤ M * Real.exp (c * z.im) * Real.exp (-(c / 2 * z.im) + c / 2 * (z.im ^ 2 / r)) :=
            mul_le_mul_of_nonneg_right (b2 z h9) (Real.exp_nonneg _)
        _ = M * Real.exp (c * z.im + (-(c / 2 * z.im) + c / 2 * (z.im ^ 2 / r))) := by rw [mul_assoc, ← Real.exp_add]
        _ ≤ M * Real.exp 0 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hM
        _ = M := by rw [Real.exp_zero, mul_one]) (z := 0) (subset_closure (mem_ball_self hr))
  have h0D : (0 : ℂ) ∈ D := mem_ball_self hρ
  rw [norm_mul, Complex.norm_exp, hq, e1 0 h0D (by simp)] at key
  have h9 : -(c / 2 * (0 : ℂ).im) + κ - κ / r ^ 2 * ((0 : ℂ).re ^ 2 - (0 : ℂ).im ^ 2) = c * ρ / 8 := by
    simp [κ, r]; ring
  rw [h9] at key
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact key

end Wedge


section Transform
variable {E : Type*} [MeasurableSpace E] {ν : Measure E} [IsFiniteMeasure ν] {s : E → ℝ}

def ee (q : ℝ) (z : ℂ) : ℂ := Complex.exp (Complex.I * z * q)
def gg (q : ℝ) (z : ℂ) : ℂ := if q = 0 then z else (Complex.exp (Complex.I * z * q) - 1) / (Complex.I * q)

lemma ee_norm (q : ℝ) (z : ℂ) : ‖ee q z‖ = Real.exp (-(z.im * q)) := by
  rw [ee, Complex.norm_exp, Complex.re_mul_ofReal]
  simp

lemma gg_deriv (q : ℝ) (z : ℂ) : HasDerivAt (gg q) (ee q z) z := by
  by_cases h : q = 0
  · subst h
    have e : gg 0 = fun z => z := funext fun z => if_pos rfl
    rw [e]
    have h1 : ee 0 z = 1 := by simp [ee]
    rw [h1]; exact hasDerivAt_id' z
  · have e : gg q = fun z => (Complex.exp (Complex.I * z * q) - 1) / (Complex.I * q) := funext fun z => if_neg h
    have hq : (q : ℂ) ≠ 0 := by exact_mod_cast h
    rw [e]
    have h1 : HasDerivAt (fun z : ℂ => Complex.I * z * q) (Complex.I * 1 * q) z :=
      ((hasDerivAt_id z).const_mul Complex.I).mul_const _
    have h2 := (h1.cexp.sub_const 1).div_const (Complex.I * q)
    refine h2.congr_deriv ?_
    rw [ee]; field_simp [Complex.I_ne_zero]

lemma gg_lip {q : ℝ} (hq : 0 ≤ q) {z w : ℂ} (hz : 0 ≤ z.im) (hw : 0 ≤ w.im) : ‖gg q w - gg q z‖ ≤ 1 * ‖w - z‖ := by
  have hc : Convex ℝ {w : ℂ | 0 ≤ w.im} := (convex_Ici (0 : ℝ)).linear_preimage Complex.imCLM.toLinearMap
  refine hc.norm_image_sub_le_of_norm_hasDerivWithin_le (fun x _ => (gg_deriv q x).hasDerivWithinAt) (fun x hx => ?_) hz hw
  rw [ee_norm, Real.exp_le_one_iff]
  have : 0 ≤ x.im := hx
  nlinarith [mul_nonneg this hq]

lemma gg_zero (q : ℝ) : gg q 0 = 0 := by unfold gg; split_ifs <;> simp

lemma gg_meas (hs : Measurable s) (z : ℂ) : Measurable fun p => gg (s p) z := by
  unfold gg
  exact Measurable.ite (hs (measurableSet_singleton 0)) measurable_const (by fun_prop)

lemma ee_meas (hs : Measurable s) (z : ℂ) : Measurable fun p => ee (s p) z := by unfold ee; fun_prop

lemma PP_deriv (hs : Measurable s) (h0 : ∀ᵐ p ∂ν, 0 ≤ s p) {h : E → ℂ} (hh : Measurable h) (h1' : ∀ p, ‖h p‖ ≤ 1)
    {z : ℂ} (hz : 0 ≤ z.im) :
    HasDerivWithinAt (fun z => ∫ p, h p * gg (s p) z ∂ν) (∫ p, h p * ee (s p) z ∂ν) {w | 0 ≤ w.im} z := by
  have hi : ∀ w : ℂ, 0 ≤ w.im → Integrable (fun p => h p * gg (s p) w) ν := fun w hw => by
    refine Integrable.of_bound (hh.mul (gg_meas hs w)).aestronglyMeasurable (1 * ‖w - 0‖) ?_
    filter_upwards [h0] with p hp
    have := gg_lip hp (z := 0) (w := w) (by simp) hw
    rw [gg_zero, sub_zero] at this
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h1' p)).trans this
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have h1 : Tendsto (fun w => ∫ p, h p * slope (gg (s p)) z w ∂ν) (𝓝[{w | 0 ≤ w.im} \ {z}] z) (𝓝 (∫ p, h p * ee (s p) z ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_ (integrable_const _) ?_
    · refine Eventually.of_forall fun w => ?_
      simp only [slope_def_field]
      exact (hh.mul (((gg_meas hs w).sub (gg_meas hs z)).div_const _)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with w hw
      filter_upwards [h0] with p hp
      rw [norm_mul, slope_def_field, norm_div]
      exact (mul_le_of_le_one_left (div_nonneg (norm_nonneg _) (norm_nonneg _)) (h1' p)).trans
        (div_le_of_le_mul₀ (norm_nonneg _) zero_le_one (gg_lip hp hz hw.1))
    · refine Eventually.of_forall fun p => ?_
      exact (hasDerivWithinAt_iff_tendsto_slope.1 (gg_deriv (s p) z).hasDerivWithinAt).const_mul _
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  simp only [slope_def_field, mul_div_assoc', mul_sub]
  rw [integral_div, integral_sub (hi w hw.1) (hi z hz)]

lemma EE_bd {h : E → ℂ} (h1' : ∀ p, ‖h p‖ ≤ 1) {m : ℝ} (h0 : ∀ᵐ p ∂ν, m ≤ s p) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖∫ p, h p * ee (s p) z ∂ν‖ ≤ ν.real univ * Real.exp (-(m * z.im)) := by
  refine (norm_integral_le_of_norm_le (integrable_const (Real.exp (-(m * z.im)))) ?_).trans ?_
  · filter_upwards [h0] with p hp
    rw [norm_mul, ee_norm]
    exact (mul_le_of_le_one_left (Real.exp_nonneg _) (h1' p)).trans
      (Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_right hp hz]))
  · rw [integral_const, smul_eq_mul]

end Transform


section Arc
open scoped Real
/-- Jensen's inequality for the positive logarithm. -/
lemma jensen_posLog {F : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hF : AnalyticOnNhd ℂ F (closedBall 0 r)) (h0 : F 0 ≠ 0) :
    Real.log ‖F 0‖ ≤ Real.circleAverage (fun z => Real.posLog ‖F z‖) 0 r := by
  have hF' : AnalyticOnNhd ℂ F (closedBall 0 |r|) := by rwa [abs_of_pos hr]
  have hj := hF'.circleAverage_log_norm hr.ne' h0
  have hn : 0 ≤ ∑ᶠ u, (MeromorphicOn.divisor F (closedBall 0 |r|) u : ℝ) *
      Real.log (r * ‖(0 : ℂ) - u‖⁻¹) := by
    refine finsum_nonneg fun u => ?_
    by_cases hu : u ∈ closedBall (0 : ℂ) |r|
    · refine mul_nonneg (by exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hF' u) ?_
      rcases eq_or_ne u 0 with rfl | hne
      · simp
      · have hp : 0 < ‖(0 : ℂ) - u‖ := by simpa using hne
        apply Real.log_nonneg
        rw [← div_eq_mul_inv, one_le_div hp]
        simpa [abs_of_pos hr] using hu
    · simp [hu]
  have h1 : Real.log ‖F 0‖ ≤ Real.circleAverage (fun z => Real.log ‖F z‖) 0 r := by
    rw [hj]
    linarith
  refine h1.trans (Real.circleAverage_mono ?_ ?_ fun z _ => le_max_right 0 _)
  · exact (hF'.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  · apply ContinuousOn.circleIntegrable hr.le
    exact Real.continuous_posLog.comp_continuousOn
      ((hF.continuousOn.mono sphere_subset_closedBall).norm)

/-- Jensen's inequality up to the unit circle, for a bounded function that may fail to
extend continuously at `1` and `-1`. -/
lemma jensen_boundary {F : ℂ → ℂ} {M : ℝ} (hd : DifferentiableOn ℂ F (ball 0 1))
    (hc : ContinuousOn F (closedBall 0 1 \ {1, -1})) (hM : ∀ w ∈ closedBall (0 : ℂ) 1, ‖F w‖ ≤ M)
    (h0 : F 0 ≠ 0) :
    Real.log ‖F 0‖ ≤ (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, Real.posLog ‖F (circleMap 0 1 θ)‖ := by
  let r : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hr0 : ∀ n, 0 < r n := fun n => by
    have : 1 / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    simp only [r]
    linarith
  have hr1 : ∀ n, r n < 1 := fun n => by
    have : 0 < 1 / ((n : ℝ) + 2) := by positivity
    simp only [r]
    linarith
  have hrl : Tendsto r atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_atTop_add_const_right _ (2 : ℝ) tendsto_natCast_atTop_atTop))
    simpa [r] using h
  have hmem : ∀ n θ, circleMap 0 (r n) θ ∈ ball (0 : ℂ) 1 := fun n θ => by
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos (hr0 n)]
    exact hr1 n
  have hnice : ∀ w ∈ ball (0 : ℂ) 1, w ∈ closedBall (0 : ℂ) 1 \ {1, -1} := by
    intro w hw
    refine ⟨ball_subset_closedBall hw, ?_⟩
    rintro (h | h) <;> · rw [h] at hw; simp at hw
  have hj : ∀ n, Real.log ‖F 0‖ ≤
      (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, Real.posLog ‖F (circleMap 0 (r n) θ)‖ := by
    intro n
    exact jensen_posLog (hr0 n)
      ((hd.analyticOnNhd isOpen_ball).mono (closedBall_subset_ball (hr1 n))) h0
  have hbad : ∀ᵐ θ : ℝ, circleMap 0 1 θ ∈ closedBall (0 : ℂ) 1 \ {1, -1} := by
    have hcount : ({θ : ℝ | circleMap 0 1 θ ∈ ({1, -1} : Set ℂ)}).Countable := by
      refine (Set.countable_range fun n : ℤ => (n : ℝ) * π).mono ?_
      intro θ hθ
      have hs : Real.sin θ = 0 := by
        have him := congrArg Complex.im (show circleMap 0 1 θ = Complex.exp (θ * Complex.I) by
          simp [circleMap])
        rw [Complex.exp_ofReal_mul_I_im] at him
        rw [← him]
        rcases hθ with h | h
        · rw [h]; simp
        · rw [h]; simp
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hs
      exact ⟨n, hn⟩
    filter_upwards [hcount.ae_notMem volume] with θ hθ
    exact ⟨by simp [circleMap], hθ⟩
  have hlim : Tendsto (fun n => ∫ θ in (0 : ℝ)..2 * π, Real.posLog ‖F (circleMap 0 (r n) θ)‖)
      atTop (𝓝 (∫ θ in (0 : ℝ)..2 * π, Real.posLog ‖F (circleMap 0 1 θ)‖)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => Real.posLog M) ?_ ?_ intervalIntegrable_const ?_
    · refine Eventually.of_forall fun n => ?_
      have : Continuous fun θ => Real.posLog ‖F (circleMap 0 (r n) θ)‖ :=
        Real.continuous_posLog.comp (continuous_norm.comp
          (hd.continuousOn.comp_continuous (continuous_circleMap 0 (r n)) (hmem n)))
      exact this.aestronglyMeasurable
    · refine Eventually.of_forall fun n => Eventually.of_forall fun θ _ => ?_
      rw [Real.norm_of_nonneg Real.posLog_nonneg]
      exact Real.posLog_le_posLog (norm_nonneg _) (hM _ (ball_subset_closedBall (hmem n θ)))
    · filter_upwards [hbad] with θ hθ _
      have h1 : Tendsto (fun n => circleMap 0 (r n) θ) atTop
          (𝓝[closedBall (0 : ℂ) 1 \ {1, -1}] (circleMap 0 1 θ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => hnice _ (hmem n θ)⟩
        have : Continuous fun ρ : ℝ => circleMap 0 ρ θ := by
          unfold circleMap
          fun_prop
        exact (this.tendsto 1).comp hrl
      exact (Real.continuous_posLog.tendsto _).comp ((hc _ hθ).tendsto.comp h1).norm
  exact ge_of_tendsto' (hlim.const_mul _) hj

lemma cayley_re (w : ℂ) : ((1 + w) / (1 - w)).re =
    (1 - Complex.normSq w) / Complex.normSq (1 - w) := by
  rw [Complex.div_re, ← add_div]
  congr 1
  simp [Complex.normSq_apply]
  ring

lemma cayley_re' (w : ℂ) : ((1 - w) / (1 + w)).re =
    (1 - Complex.normSq w) / Complex.normSq (1 + w) := by
  have := cayley_re (-w)
  simpa [sub_eq_add_neg] using this

/-- The complexified plane wave, on the disk of complex unit directions. -/
def wave (R x y : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (-(R / 2 : ℂ) * (x * ((1 + w) / (1 - w)) + y * ((1 - w) / (1 + w))))

lemma wave_norm {R x y : ℝ} (hR : 0 ≤ R) (hx : 0 ≤ x) (hy : 0 ≤ y) {w : ℂ}
    (hw : w ∈ closedBall (0 : ℂ) 1) : ‖wave R x y w‖ ≤ 1 := by
  have h1 : 0 ≤ 1 - Complex.normSq w := by
    rw [mem_closedBall_zero_iff] at hw
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg w]
  have ha : 0 ≤ ((1 + w) / (1 - w)).re := by
    rw [cayley_re]
    exact div_nonneg h1 (Complex.normSq_nonneg _)
  have hb : 0 ≤ ((1 - w) / (1 + w)).re := by
    rw [cayley_re']
    exact div_nonneg h1 (Complex.normSq_nonneg _)
  rw [wave, Complex.norm_exp, Real.exp_le_one_iff]
  have he : (-(R / 2 : ℂ) * (x * ((1 + w) / (1 - w)) + y * ((1 - w) / (1 + w)))).re =
      -((R / 2) * (x * ((1 + w) / (1 - w)).re + y * ((1 - w) / (1 + w)).re)) := by
    have : (-(R / 2 : ℂ)) = ((-(R / 2) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    ring
  rw [he]
  have := mul_nonneg (by linarith : (0 : ℝ) ≤ R / 2)
    (add_nonneg (mul_nonneg hx ha) (mul_nonneg hy hb))
  linarith

lemma wave_measurable {E : Type*} [MeasurableSpace E] {x y : E → ℝ} (hx : Measurable x)
    (hy : Measurable y) (R : ℝ) (w : ℂ) : Measurable fun p => wave R (x p) (y p) w := by
  unfold wave
  fun_prop

lemma wave_diff (R x y : ℝ) {w : ℂ} (h1 : 1 - w ≠ 0) (h2 : 1 + w ≠ 0) :
    HasDerivAt (wave R x y) (wave R x y w * (-(R / 2 : ℂ) *
      (x * deriv (fun w : ℂ => (1 + w) / (1 - w)) w +
        y * deriv (fun w : ℂ => (1 - w) / (1 + w)) w))) w := by
  have ha : DifferentiableAt ℂ (fun w : ℂ => (1 + w) / (1 - w)) w :=
    DifferentiableAt.div (by fun_prop) (by fun_prop) h1
  have hb : DifferentiableAt ℂ (fun w : ℂ => (1 - w) / (1 + w)) w :=
    DifferentiableAt.div (by fun_prop) (by fun_prop) h2
  exact (((ha.hasDerivAt.const_mul (x : ℂ)).add (hb.hasDerivAt.const_mul (y : ℂ))).const_mul
    (-(R / 2 : ℂ))).cexp

lemma ne_of_mem_disk {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1 \ {1, -1}) :
    1 - w ≠ 0 ∧ 1 + w ≠ 0 := by
  refine ⟨fun h => hw.2 (Or.inl (sub_eq_zero.1 h).symm), fun h => hw.2 (Or.inr ?_)⟩
  exact (neg_eq_of_add_eq_zero_right h).symm

lemma ball_nice {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : w ∈ closedBall (0 : ℂ) 1 \ {1, -1} := by
  refine ⟨ball_subset_closedBall hw, ?_⟩
  rintro (h | h) <;> · rw [h] at hw; simp at hw

section
/-- The boost parameter of a boundary direction. -/
def bp (θ : ℝ) : ℝ := -(((1 + circleMap 0 1 θ) / (1 - circleMap 0 1 θ)).im - (((1 + circleMap 0 1 θ) / (1 - circleMap 0 1 θ)).im)⁻¹) / 2

lemma bp_meas : Measurable bp := by
  have h : Measurable fun θ : ℝ => ((1 + circleMap 0 1 θ) / (1 - circleMap 0 1 θ)).im := by
    have := (continuous_circleMap 0 1).measurable
    exact Complex.measurable_im.comp ((measurable_const.add this).div (measurable_const.sub this))
  exact ((h.sub h.inv).neg).div_const _

/-- The rate on the arc of moderate boosts, zero elsewhere. -/
def kap (c θ : ℝ) : ℝ := if |bp θ| ≤ 3 / 4 then c else 0

lemma kap_meas (c : ℝ) : Measurable (kap c) :=
  Measurable.ite (measurableSet_le (continuous_abs.measurable.comp bp_meas) measurable_const) measurable_const measurable_const

lemma kap_bd {c : ℝ} (hc : 0 < c) (θ : ℝ) : 0 ≤ kap c θ ∧ kap c θ ≤ c := by
  unfold kap; split_ifs <;> constructor <;> linarith

lemma kap_int {c : ℝ} (hc : 0 < c) (a b : ℝ) : IntervalIntegrable (kap c) volume a b := by
  refine (intervalIntegrable_const (c := c)).mono_fun (kap_meas c).aestronglyMeasurable (Eventually.of_forall fun θ => ?_)
  change ‖kap c θ‖ ≤ ‖c‖
  rw [Real.norm_of_nonneg (kap_bd hc θ).1, Real.norm_of_nonneg hc.le]
  exact (kap_bd hc θ).2

lemma kap_pos {c : ℝ} (hc : 0 < c) : 0 < ∫ θ in (0 : ℝ)..2 * π, kap c θ := by
  have hw : circleMap 0 1 (π / 2) = Complex.I := by
    simp [circleMap, Complex.exp_pi_div_two_mul_I]
  have hn : (1 : ℂ) - Complex.I ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
  have hv : (1 + Complex.I) / (1 - Complex.I) = Complex.I := by
    rw [div_eq_iff hn, mul_sub, Complex.I_mul_I]; ring
  have hc1 : ContinuousAt (fun θ : ℝ => ((1 + circleMap 0 1 θ) / (1 - circleMap 0 1 θ)).im) (π / 2) := by
    have h := (continuous_circleMap 0 1).continuousAt (x := π / 2)
    refine Complex.continuous_im.continuousAt.comp ((continuousAt_const.add h).div (continuousAt_const.sub h) ?_)
    rw [hw]; exact hn
  have hc2 : ContinuousAt bp (π / 2) := by
    refine ((hc1.sub (hc1.inv₀ ?_)).neg).div_const _
    rw [hw, hv]; simp
  have h0 : bp (π / 2) = 0 := by unfold bp; rw [hw, hv]; simp
  have hN : ∀ᶠ θ in 𝓝 (π / 2), |bp θ| < 3 / 4 := by
    have := hc2.abs
    rw [ContinuousAt, h0, abs_zero] at this
    exact this.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 hN
  let d := min (ε / 2) 1
  have hd : 0 < d := lt_min (half_pos hε) one_pos
  have hd1 : d ≤ 1 := min_le_right _ _
  have hd2 : d ≤ ε / 2 := min_le_left _ _
  have hpi := Real.pi_gt_three
  calc 0 < ∫ θ in (π / 2)..(π / 2 + d), c := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring_nf; positivity
    _ = ∫ θ in (π / 2)..(π / 2 + d), kap c θ := by
        refine intervalIntegral.integral_congr fun θ hθ => ?_
        rw [uIcc_of_le (by linarith)] at hθ
        have : θ ∈ ball (π / 2) ε := by
          rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hθ.1])]; linarith [hθ.2]
        exact (if_pos (hb θ this).le).symm
    _ ≤ _ := intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
        (Eventually.of_forall fun θ => (kap_bd hc θ).1) (kap_int hc _ _)

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} [IsFiniteMeasure ν] {x y : E → ℝ}

lemma wave_int_diff (hx : Measurable x) (hy : Measurable y) (hx0 : ∀ᵐ p ∂ν, 0 ≤ x p)
    (hy0 : ∀ᵐ p ∂ν, 0 ≤ y p) {R : ℝ} (hR : 0 ≤ R) :
    DifferentiableOn ℂ (fun w => ∫ p, wave R (x p) (y p) w ∂ν) (ball 0 1) := by
  intro w₀ hw₀
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 isOpen_ball w₀ hw₀
  have hin : ∀ w ∈ ball w₀ (ε / 2), closedBall w (ε / 4) ⊆ ball (0 : ℂ) 1 := by
    intro w hw z hz
    apply hsub
    rw [mem_ball] at hw ⊢
    rw [mem_closedBall] at hz
    linarith [dist_triangle z w w₀]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν)
    (F := fun w p => wave R (x p) (y p) w)
    (F' := fun w p => wave R (x p) (y p) w * (-(R / 2 : ℂ) *
      (x p * deriv (fun w : ℂ => (1 + w) / (1 - w)) w +
        y p * deriv (fun w : ℂ => (1 - w) / (1 + w)) w)))
    (bound := fun _ => 1 / (ε / 4)) (ball_mem_nhds w₀ (half_pos hε)) ?_ ?_ ?_ ?_
    (integrable_const _) ?_).2.differentiableAt.differentiableWithinAt
  · exact Eventually.of_forall fun w => (wave_measurable hx hy R w).aestronglyMeasurable
  · refine Integrable.of_bound (wave_measurable hx hy R w₀).aestronglyMeasurable 1 ?_
    filter_upwards [hx0, hy0] with p h1 h2
    exact wave_norm hR h1 h2 (ball_subset_closedBall hw₀)
  · refine Measurable.aestronglyMeasurable ?_
    have := wave_measurable hx hy R w₀
    fun_prop
  · filter_upwards [hx0, hy0] with p h1 h2 w hw
    have hwin : w ∈ ball (0 : ℂ) 1 := hin w hw (mem_closedBall_self (by linarith))
    obtain ⟨n1, n2⟩ := ne_of_mem_disk (ball_nice hwin)
    rw [← (wave_diff R (x p) (y p) n1 n2).deriv]
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith) ?_ ?_
    · refine DifferentiableOn.diffContOnCl fun z hz => ?_
      have hz' : z ∈ ball (0 : ℂ) 1 := hin w hw (closure_ball_subset_closedBall hz)
      obtain ⟨m1, m2⟩ := ne_of_mem_disk (ball_nice hz')
      exact (wave_diff R (x p) (y p) m1 m2).differentiableAt.differentiableWithinAt
    · intro z hz
      exact wave_norm hR h1 h2 (ball_subset_closedBall (hin w hw (sphere_subset_closedBall hz)))
  · refine Eventually.of_forall fun p w hw => ?_
    have hwin : w ∈ ball (0 : ℂ) 1 := hin w hw (mem_closedBall_self (by linarith))
    obtain ⟨n1, n2⟩ := ne_of_mem_disk (ball_nice hwin)
    exact wave_diff R (x p) (y p) n1 n2

lemma wave_int_cont (hx : Measurable x) (hy : Measurable y) (hx0 : ∀ᵐ p ∂ν, 0 ≤ x p)
    (hy0 : ∀ᵐ p ∂ν, 0 ≤ y p) {R : ℝ} (hR : 0 ≤ R) :
    ContinuousOn (fun w => ∫ p, wave R (x p) (y p) w ∂ν) (closedBall 0 1 \ {1, -1}) := by
  intro w hw
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_
    (integrable_const _) ?_
  · exact Eventually.of_forall fun w => (wave_measurable hx hy R w).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with z hz
    filter_upwards [hx0, hy0] with p h1 h2
    exact wave_norm hR h1 h2 hz.1
  · refine Eventually.of_forall fun p => ?_
    obtain ⟨n1, n2⟩ := ne_of_mem_disk hw
    exact (wave_diff R (x p) (y p) n1 n2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- Decay at one rate along moderately boosted directions leaves no low energy. -/
theorem low_arc {t s : E → ℝ} (ht : Measurable t) (hs : Measurable s)
    (hcone : ∀ᵐ p ∂ν, |s p| ≤ t p) {c : ℝ} (hc : 0 < c)
    (hdec : ∀ a b : ℝ, b ^ 2 - a ^ 2 = 1 → |a| ≤ 3 / 4 → ∃ A : ℝ, ∀ R : ℝ, 0 ≤ R →
      ‖∫ p, Complex.exp (((R * (a * t p + b * s p) : ℝ) : ℂ) * Complex.I) ∂ν‖ ≤
        A * Real.exp (-(c * R))) :
    ν {p | t p < (2 * π)⁻¹ * (∫ θ in (0 : ℝ)..2 * π, kap c θ) / 2} = 0 := by
  set η : ℝ := (2 * π)⁻¹ * (∫ θ in (0 : ℝ)..2 * π, kap c θ) / 2 with hη
  have hη0 : 0 < η := by
    have := kap_pos hc
    positivity
  by_contra hne
  let x : E → ℝ := fun p => t p + s p
  let y : E → ℝ := fun p => t p - s p
  have hx : Measurable x := ht.add hs
  have hy : Measurable y := ht.sub hs
  have hx0 : ∀ᵐ p ∂ν, 0 ≤ x p := by
    filter_upwards [hcone] with p hp
    have := (abs_le.1 hp).1
    simp only [x]
    linarith
  have hy0 : ∀ᵐ p ∂ν, 0 ≤ y p := by
    filter_upwards [hcone] with p hp
    have := (abs_le.1 hp).2
    simp only [y]
    linarith
  let F : ℝ → ℂ → ℂ := fun R w => ∫ p, wave R (x p) (y p) w ∂ν
  let M : ℝ := ν.real univ
  have hM0 : 0 ≤ M := measureReal_nonneg
  have hFM : ∀ R, 0 ≤ R → ∀ w ∈ closedBall (0 : ℂ) 1, ‖F R w‖ ≤ M := by
    intro R hR w hw
    have h := norm_integral_le_of_norm_le_const (μ := ν) (f := fun p => wave R (x p) (y p) w)
      (C := 1) (by
        filter_upwards [hx0, hy0] with p h1 h2
        exact wave_norm hR h1 h2 hw)
    simpa [M] using h
  let m : ℝ := ν.real {p | t p < η}
  have hm : 0 < m := ENNReal.toReal_pos hne (measure_ne_top _ _)
  have hlow : ∀ R, 0 ≤ R → m * Real.exp (-(R * η)) ≤ ‖F R 0‖ := by
    intro R hR
    have h1 : F R 0 = ((∫ p, Real.exp (-(R * t p)) ∂ν : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only [wave, x, y]
      push_cast
      congr 1
      simp
      ring
    have hi : Integrable (fun p => Real.exp (-(R * t p))) ν := by
      refine Integrable.of_bound (by fun_prop) 1 ?_
      filter_upwards [hcone] with p hp
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
      have := mul_nonneg hR ((abs_nonneg _).trans hp)
      linarith
    have h2 := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun p => Real.exp_nonneg (-(R * t p))) hi
      (Real.exp (-(R * η)))
    rw [h1, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun p => Real.exp_nonneg _)]
    refine le_trans ?_ h2
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
    refine measureReal_mono ?_
    intro p hp
    have hp' : t p < η := hp
    change Real.exp (-(R * η)) ≤ Real.exp (-(R * t p))
    apply Real.exp_le_exp.2
    have := mul_le_mul_of_nonneg_left hp'.le hR
    linarith
  have hedge : ∀ θ : ℝ, circleMap 0 1 θ ∈ sphere (0 : ℂ) 1 \ {1, -1} → ∃ A : ℝ, ∀ R, 0 ≤ R →
      ‖F R (circleMap 0 1 θ)‖ ≤ A * Real.exp (-(kap c θ * R)) := by
    intro θ hw
    by_cases hkap : |bp θ| ≤ 3 / 4
    swap
    · refine ⟨M, fun R hR => ?_⟩
      rw [kap, if_neg hkap, zero_mul, neg_zero, Real.exp_zero, mul_one]
      exact hFM R hR _ (sphere_subset_closedBall hw.1)
    rw [kap, if_pos hkap]
    unfold bp at hkap
    generalize circleMap 0 1 θ = w at hw hkap
    have hw1 : Complex.normSq w = 1 := by
      rw [Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.1 hw.1]
      norm_num
    obtain ⟨n1, n2⟩ := ne_of_mem_disk ⟨sphere_subset_closedBall hw.1, hw.2⟩
    let α : ℝ := ((1 + w) / (1 - w)).im
    have hα : (1 + w) / (1 - w) = α * Complex.I := by
      apply Complex.ext
      · rw [cayley_re, hw1]
        simp
      · simp [α]
    have hα0 : α ≠ 0 := by
      intro h
      rw [h] at hα
      simp only [Complex.ofReal_zero, zero_mul, div_eq_zero_iff] at hα
      tauto
    have hβ : (1 - w) / (1 + w) = -((α⁻¹ : ℝ) : ℂ) * Complex.I := by
      rw [← inv_div, hα, mul_inv, Complex.inv_I]
      push_cast
      ring
    obtain ⟨A, hA⟩ := hdec (-(α - α⁻¹) / 2) (-(α + α⁻¹) / 2) (by field_simp; ring) hkap
    refine ⟨A, fun R hR => ?_⟩
    have he : F R w = ∫ p, Complex.exp (((R * (-(α - α⁻¹) / 2 * t p +
        -(α + α⁻¹) / 2 * s p) : ℝ) : ℂ) * Complex.I) ∂ν := by
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only [wave, x, y, hα, hβ]
      congr 1
      push_cast
      ring
    rw [he]
    exact hA R hR
  -- the averaged boundary logarithm
  let G : ℕ → ℝ → ℝ := fun n θ =>
    (((n : ℝ) + 1))⁻¹ * Real.posLog (‖F ((n : ℝ) + 1) (circleMap 0 1 θ)‖ *
      Real.exp (kap c θ * ((n : ℝ) + 1)))
  have hn0 : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  have hbad : ∀ᵐ θ : ℝ, circleMap 0 1 θ ∈ sphere (0 : ℂ) 1 \ {1, -1} := by
    have hcount : ({θ : ℝ | circleMap 0 1 θ ∈ ({1, -1} : Set ℂ)}).Countable := by
      refine (Set.countable_range fun n : ℤ => (n : ℝ) * π).mono ?_
      intro θ hθ
      have hs : Real.sin θ = 0 := by
        have him := congrArg Complex.im (show circleMap 0 1 θ = Complex.exp (θ * Complex.I) by
          simp [circleMap])
        rw [Complex.exp_ofReal_mul_I_im] at him
        rw [← him]
        rcases hθ with h | h
        · rw [h]; simp
        · rw [h]; simp
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hs
      exact ⟨n, hn⟩
    filter_upwards [hcount.ae_notMem volume] with θ hθ
    exact ⟨by simp [circleMap], hθ⟩
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hFm : ∀ n : ℕ, AEStronglyMeasurable (fun θ => ‖F ((n : ℝ) + 1) (circleMap 0 1 θ)‖) volume := by
    intro n
    have hcont : ContinuousOn (fun θ => ‖F ((n : ℝ) + 1) (circleMap 0 1 θ)‖)
        {θ : ℝ | circleMap 0 1 θ ∈ sphere (0 : ℂ) 1 \ {1, -1}} := by
      refine ((wave_int_cont hx hy hx0 hy0 (hn0 n).le).comp
        (continuous_circleMap 0 1).continuousOn fun θ hθ => ?_).norm
      exact ⟨sphere_subset_closedBall hθ.1, hθ.2⟩
    have hopen : MeasurableSet {θ : ℝ | circleMap 0 1 θ ∈ sphere (0 : ℂ) 1 \ {1, -1}} :=
      (continuous_circleMap 0 1).measurable
        (isClosed_sphere.measurableSet.diff (Set.toFinite _).measurableSet)
    have := hcont.aestronglyMeasurable (μ := volume) hopen
    have hall : volume.restrict {θ : ℝ | circleMap 0 1 θ ∈ sphere (0 : ℂ) 1 \ {1, -1}} =
        volume := Measure.restrict_eq_self_of_ae_mem hbad
    rwa [hall] at this
  have hGm : ∀ n : ℕ, AEStronglyMeasurable (G n) volume := fun n =>
    (Real.continuous_posLog.comp_aestronglyMeasurable ((hFm n).mul
      (Real.measurable_exp.comp ((kap_meas c).mul_const _)).aestronglyMeasurable)).const_mul _
  have hGb : ∀ (n : ℕ) (θ : ℝ), ‖G n θ‖ ≤ Real.posLog M + c := by
    intro n θ
    have hb : Real.posLog (‖F ((n : ℝ) + 1) (circleMap 0 1 θ)‖ * Real.exp (kap c θ * ((n : ℝ) + 1))) ≤
        Real.posLog M + c * ((n : ℝ) + 1) := by
      refine Real.posLog_mul.trans (add_le_add ?_ ?_)
      · exact Real.posLog_le_posLog (norm_nonneg _)
          (hFM _ (hn0 n).le _ (by simp [circleMap]))
      · change max 0 (Real.log (Real.exp (kap c θ * ((n : ℝ) + 1)))) ≤ _
        rw [Real.log_exp]
        exact max_le (by have := hn0 n; positivity) (mul_le_mul_of_nonneg_right (kap_bd hc θ).2 (hn0 n).le)
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 (hn0 n).le) Real.posLog_nonneg)]
    calc _ ≤ ((n : ℝ) + 1)⁻¹ * (Real.posLog M + c * ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hb (inv_nonneg.2 (hn0 n).le)
      _ = ((n : ℝ) + 1)⁻¹ * Real.posLog M + c := by
          have := (hn0 n).ne'
          field_simp
      _ ≤ Real.posLog M + c := by
          have h1 : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
            have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
            linarith)
          have := mul_le_mul_of_nonneg_right h1 (Real.posLog_nonneg (x := M))
          linarith
  have hGi : ∀ n : ℕ, IntervalIntegrable (G n) volume 0 (2 * π) := fun n =>
    (intervalIntegrable_const (c := Real.posLog M + c)).mono_fun (hGm n).restrict (Eventually.of_forall fun θ =>
      (hGb n θ).trans (le_abs_self _))
  have hGlim : Tendsto (fun n => ∫ θ in (0 : ℝ)..2 * π, G n θ) atTop (𝓝 0) := by
    suffices h : Tendsto (fun n => ∫ θ in (0 : ℝ)..2 * π, G n θ) atTop
        (𝓝 (∫ θ in (0 : ℝ)..2 * π, (0 : ℝ))) by simpa using h
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => Real.posLog M + c) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun n => (hGm n).restrict
    · exact Eventually.of_forall fun n => Eventually.of_forall fun θ _ => hGb n θ
    · exact intervalIntegrable_const
    · filter_upwards [hbad] with θ hθ _
      obtain ⟨A, hA⟩ := hedge θ hθ
      refine squeeze_zero (g := fun n : ℕ => ((n : ℝ) + 1)⁻¹ * Real.posLog A)
        (fun n => mul_nonneg (inv_nonneg.2 (hn0 n).le) Real.posLog_nonneg) (fun n => ?_) ?_
      · refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (hn0 n).le)
        refine Real.posLog_le_posLog (by positivity) ?_
        calc _ ≤ A * Real.exp (-(kap c θ * ((n : ℝ) + 1))) * Real.exp (kap c θ * ((n : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right (hA _ (hn0 n).le) (Real.exp_nonneg _)
          _ = A := by
              rw [mul_assoc, ← Real.exp_add]
              simp
      · simpa using hinv.mul_const (Real.posLog A)
  have hmain : ∀ n : ℕ, ((n : ℝ) + 1)⁻¹ * Real.log m + (c - η) ≤
      (2 * π)⁻¹ * ((∫ θ in (0 : ℝ)..2 * π, G n θ) + ∫ θ in (0 : ℝ)..2 * π, (c - kap c θ)) := by
    intro n
    let R : ℝ := (n : ℝ) + 1
    have hR : 0 < R := hn0 n
    let e : ℂ := ((Real.exp (c * R) : ℝ) : ℂ)
    have he : ∀ z : ℂ, ‖z * e‖ = ‖z‖ * Real.exp (c * R) := fun z => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hpos : 0 < ‖F R 0‖ := lt_of_lt_of_le (by positivity) (hlow R hR.le)
    have hj := jensen_boundary (F := fun w => F R w * e) (M := M * Real.exp (c * R))
      ((wave_int_diff hx hy hx0 hy0 hR.le).mul_const e)
      ((wave_int_cont hx hy hx0 hy0 hR.le).mul continuousOn_const)
      (fun w hw => by
        rw [he]
        exact mul_le_mul_of_nonneg_right (hFM R hR.le w hw) (Real.exp_nonneg _))
      (by
        rw [← norm_pos_iff, he]
        positivity)
    simp only [he] at hj
    have hl : Real.log m - R * η + c * R ≤ Real.log (‖F R 0‖ * Real.exp (c * R)) := by
      rw [Real.log_mul hpos.ne' (Real.exp_ne_zero _), Real.log_exp]
      have := Real.log_le_log (by positivity) (hlow R hR.le)
      rw [Real.log_mul hm.ne' (Real.exp_ne_zero _), Real.log_exp] at this
      linarith
    have hG : R⁻¹ * (∫ θ in (0 : ℝ)..2 * π, Real.posLog (‖F R (circleMap 0 1 θ)‖ * Real.exp (c * R))) ≤
        (∫ θ in (0 : ℝ)..2 * π, G n θ) + ∫ θ in (0 : ℝ)..2 * π, (c - kap c θ) := by
      have i2 : IntervalIntegrable (fun θ => c - kap c θ) volume 0 (2 * π) := intervalIntegrable_const.sub (kap_int hc _ _)
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (hGi n) i2]
      refine intervalIntegral.integral_mono_on (by positivity) ?_ ((hGi n).add i2) fun θ _ => ?_
      · refine (intervalIntegrable_const (c := R⁻¹ * (Real.posLog M + c * R))).mono_fun
          (((Real.continuous_posLog.comp_aestronglyMeasurable
            ((hFm n).mul aestronglyMeasurable_const)).const_mul _).restrict) (Eventually.of_forall fun θ => ?_)
        have hb : Real.posLog (‖F R (circleMap 0 1 θ)‖ * Real.exp (c * R)) ≤ Real.posLog M + c * R := by
          refine Real.posLog_mul.trans (add_le_add ?_ ?_)
          · exact Real.posLog_le_posLog (norm_nonneg _) (hFM _ hR.le _ (by simp [circleMap]))
          · change max 0 (Real.log (Real.exp (c * R))) ≤ _
            rw [Real.log_exp]
            exact max_le (by positivity) le_rfl
        have hp := Real.posLog_nonneg (x := ‖F R (circleMap 0 1 θ)‖ * Real.exp (c * R))
        change ‖R⁻¹ * Real.posLog (‖F R (circleMap 0 1 θ)‖ * Real.exp (c * R))‖ ≤ _
        rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 hR.le) hp),
          Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 hR.le) (hp.trans hb))]
        exact mul_le_mul_of_nonneg_left hb (inv_nonneg.2 hR.le)
      · have e1 : ‖F R (circleMap 0 1 θ)‖ * Real.exp (c * R) =
            ‖F R (circleMap 0 1 θ)‖ * Real.exp (kap c θ * R) * Real.exp ((c - kap c θ) * R) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        have e2 : Real.posLog (Real.exp ((c - kap c θ) * R)) = (c - kap c θ) * R := by
          change max 0 (Real.log _) = _
          rw [Real.log_exp]
          exact max_eq_right (mul_nonneg (by linarith [(kap_bd hc θ).2]) hR.le)
        have e3 := Real.posLog_mul (x := ‖F R (circleMap 0 1 θ)‖ * Real.exp (kap c θ * R)) (y := Real.exp ((c - kap c θ) * R))
        rw [← e1, e2] at e3
        calc _ ≤ R⁻¹ * (Real.posLog (‖F R (circleMap 0 1 θ)‖ * Real.exp (kap c θ * R)) + (c - kap c θ) * R) :=
              mul_le_mul_of_nonneg_left e3 (inv_nonneg.2 hR.le)
          _ = G n θ + (c - kap c θ) := by
              simp only [G, R]; field_simp
    have h3 := mul_le_mul_of_nonneg_left (hl.trans hj) (inv_nonneg.2 hR.le)
    calc _ = R⁻¹ * (Real.log m - R * η + c * R) := by
          have := hR.ne'
          change R⁻¹ * Real.log m + (c - η) = _
          field_simp
          ring
      _ ≤ _ := h3
      _ = (2 * π)⁻¹ * (R⁻¹ * (∫ θ in (0 : ℝ)..2 * π, Real.posLog (‖F R (circleMap 0 1 θ)‖ * Real.exp (c * R)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hG (by positivity)
  have hleft : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ * Real.log m + (c - η)) atTop
      (𝓝 (0 * Real.log m + (c - η))) := (hinv.mul_const _).add_const _
  have := le_of_tendsto_of_tendsto' hleft ((hGlim.add_const _).const_mul (2 * π)⁻¹) hmain
  rw [intervalIntegral.integral_sub intervalIntegrable_const (kap_int hc _ _), intervalIntegral.integral_const] at this
  have e5 : (2 * π)⁻¹ * (0 + ((2 * π - 0) • c - ∫ θ in (0 : ℝ)..2 * π, kap c θ)) = c - 2 * η := by
    rw [hη, smul_eq_mul]; field_simp; ring
  rw [e5] at this
  linarith

end

end Arc


section Compact

/-- Compactly supported tests. -/
def cpt : Submodule ℂ YangMills.TestFunction where
  carrier := {f | HasCompactSupport (f : Spacetime → ℂ)}
  add_mem' := fun {f g} hf hg => HasCompactSupport.add hf hg
  zero_mem' := HasCompactSupport.zero
  smul_mem' := fun c f hf => HasCompactSupport.smul_left (f := fun _ => c) hf

lemma cpt_tr (a : Spacetime) (g : YangMills.TestFunction) (hg : HasCompactSupport (g : Spacetime → ℂ)) :
    HasCompactSupport (SchwartzMap.compSubConstCLM ℂ a g : Spacetime → ℂ) := by
  have h1 := hg.comp_homeomorph (Homeomorph.addRight (-a))
  have e : (SchwartzMap.compSubConstCLM ℂ a g : Spacetime → ℂ) = g ∘ (Homeomorph.addRight (-a)) :=
    funext fun x => by simp [sub_eq_add_neg]
  rw [e]; exact h1

/-- Compactly supported tests are dense. -/
theorem cpt_dense : Dense (cpt : Set YangMills.TestFunction) := by
  refine mollify _ fun δ hδ => ?_
  let b : ContDiffBump (0 : Spacetime) := ⟨δ / 2, δ, by positivity, by linarith⟩
  have hs : HasCompactSupport fun x => (b.normed volume x : ℂ) :=
    b.hasCompactSupport_normed.comp_left Complex.ofReal_zero
  let φ : YangMills.TestFunction := hs.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff_normed)
  have e : ∀ x, φ x = (b.normed volume x : ℂ) := fun _ => rfl
  refine ⟨φ, ?_, ?_, fun v hv => ?_, fun v => cpt_tr v φ hs⟩
  · simp only [e]
    rw [integral_complex_ofReal, b.integral_normed, Complex.ofReal_one]
  · simp only [e, Complex.norm_real, Real.norm_of_nonneg (b.nonneg_normed _)]
    exact b.integral_normed
  · have h1 : v ∈ Function.support (b.normed volume) := fun h => hv (by rw [e, h, Complex.ofReal_zero])
    rw [b.support_normed_eq] at h1
    simpa using h1

end Compact


section Spectral
lemma inner_of_norm {H : HilbertSpace} (U : H.Operator) (hU : ∀ v, ‖U v‖ = ‖v‖)
    (v w : H.carrier) : inner ℂ (U v) (U w) = inner ℂ v w :=
  LinearIsometry.inner_map_map (⟨U.toLinearMap, hU⟩ : H.carrier →ₗᵢ[ℂ] H.carrier) v w

lemma spatial_sq (x : Spacetime) : ‖spatial x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

lemma cone_axis {x : Spacetime} (h : x ∈ forwardCone) : |x 0| ≤ x 3 := by
  have h1 : ‖spatial x‖ ≤ x 3 := h
  refine le_trans ?_ h1
  refine abs_le_of_sq_le_sq (by rw [spatial_sq]; nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)])
    (norm_nonneg _)

lemma vacuum_diagonal {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)
    (hT : T.Axioms) :
    T.energyMomentum.diagonal T.fields.vacuum.1 = Measure.dirac 0 := by
  apply Measure.ext_of_charFun
  ext x
  rw [hT.w0.spectralRepresentation, charFun_dirac, ← T.translationCompatibility,
    hT.w2.vacuumInvariant, inner_self_eq_norm_sq_to_K, hT.w1.domain.normalizedVacuum]
  simp

lemma projection_zero {H : HilbertSpace} (P : EnergyMomentumMeasure H) {S : Set Spacetime}
    (hS : MeasurableSet S) {u : H.carrier} (h : P.diagonal u S = 0) : P.projection S u = 0 := by
  have h1 := P.diagonalIdentity hS u
  rw [Measure.real, h] at h1
  have h2 : inner ℂ (P.projection S u) (P.projection S u) = (0 : ℂ) := by
    rw [← ContinuousLinearMap.adjoint_inner_right, P.selfAdjoint hS]
    have h3 := DFunLike.congr_fun (P.intersection hS hS) u
    rw [Set.inter_self] at h3
    change P.projection S (P.projection S u) = P.projection S u at h3
    rw [h3, ← h1]
    simp
  exact inner_self_eq_zero.1 h2

variable {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)

lemma ae_cone (hT : T.Axioms) (v : H.carrier) :
    ∀ᵐ p ∂(T.energyMomentum.diagonal v), p ∈ forwardCone := by
  have hconeMeas : MeasurableSet forwardCone := by
    have : (forwardCone : Set Spacetime) = {x | ‖spatial x‖ ≤ time x} := rfl
    rw [this]
    refine measurableSet_le ?_ ?_
    · refine Measurable.norm ?_
      unfold spatial
      fun_prop
    · unfold time
      fun_prop
  have h1 := T.energyMomentum.diagonalIdentity hconeMeas.compl v
  rw [hT.w0.positiveEnergy] at h1
  have h2 : (T.energyMomentum.diagonal v).real forwardConeᶜ = 0 := by
    have : ((T.energyMomentum.diagonal v).real forwardConeᶜ : ℂ) = 0 := by
      rw [h1]
      simp
    exact_mod_cast this
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 h2)] with p hp
  exact not_not.1 hp

lemma cone_zero {p : Spacetime} (hp : p ∈ forwardCone) (h : p 3 ≤ 0) : p = 0 := by
  have h1 : ‖spatial p‖ ≤ p 3 := hp
  have h2 : ‖spatial p‖ = 0 := le_antisymm (h1.trans h) (norm_nonneg _)
  have h3 : p 3 = 0 := le_antisymm h ((norm_nonneg _).trans h1)
  have h4 := spatial_sq p
  rw [h2] at h4
  ext i
  fin_cases i
  · change p 0 = 0
    nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]
  · change p 1 = 0
    nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]
  · change p 2 = 0
    nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]
  · exact h3

lemma diag_univ (hT : T.Axioms) (v : H.carrier) :
    (((T.energyMomentum.diagonal v).real univ : ℝ) : ℂ) = inner ℂ v v := by
  rw [T.energyMomentum.diagonalIdentity MeasurableSet.univ, T.energyMomentum.univ]
  rfl

lemma diag_univ' (hT : T.Axioms) (v : H.carrier) :
    (T.energyMomentum.diagonal v).real univ = ‖v‖ ^ 2 := by
  have h := congrArg Complex.re (diag_univ T hT v)
  rw [Complex.ofReal_re] at h
  rw [h]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) v

/-- A phase that is almost surely one is an invariance. -/
lemma invariant_of_phase (hT : T.Axioms) {v : H.carrier} {x : Spacetime}
    (h : ∀ᵐ p ∂(T.energyMomentum.diagonal v), inner ℝ p x = 0) :
    T.translations.operator x v = v := by
  have h1 : inner ℂ v (T.translations.operator x v) = inner ℂ v v := by
    rw [← hT.w0.spectralRepresentation, charFun_apply, ← diag_univ T hT]
    rw [integral_congr_ae (g := fun _ => (1 : ℂ))]
    · simp
    · filter_upwards [h] with p hp
      rw [hp]
      simp
  have h2 : inner ℂ (T.translations.operator x v) v = inner ℂ v v := by
    rw [← inner_conj_symm, h1, inner_conj_symm]
  have h3 := inner_of_norm _ (T.translations.unitary x) v v
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ), inner_sub_left, inner_sub_right,
    inner_sub_right, h1, h2, h3]
  ring

lemma vac_unit (hT : T.Axioms) :
    inner ℂ T.fields.vacuum.1 T.fields.vacuum.1 = (1 : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K, hT.w1.domain.normalizedVacuum]
  simp

lemma vac_trans (hT : T.Axioms) (x : Spacetime) :
    T.translations.operator x T.fields.vacuum.1 = T.fields.vacuum.1 := by
  rw [← T.translationCompatibility]
  exact hT.w2.vacuumInvariant _

lemma vec_eq_vac (hT : T.Axioms) {v : H.carrier}
    (h : ∀ᵐ p ∂(T.energyMomentum.diagonal v), p = 0) (h0 : inner ℂ T.fields.vacuum.1 v = 0) :
    v = 0 := by
  obtain ⟨s, hs⟩ := hT.w0.uniqueVacuum v fun x => invariant_of_phase T hT (by
    filter_upwards [h] with p hp
    rw [hp, inner_zero_left])
  rw [← hs, inner_smul_right, vac_unit T hT, mul_one] at h0
  rw [← hs, h0, zero_smul]

/-- The part of `v` with spectrum in `S` has its spectral measure on `S`. -/
lemma ae_projection {S : Set Spacetime} (hS : MeasurableSet S) (v : H.carrier) :
    ∀ᵐ p ∂(T.energyMomentum.diagonal (T.energyMomentum.projection S v)), p ∈ S := by
  have h1 := T.energyMomentum.diagonalIdentity hS.compl (T.energyMomentum.projection S v)
  have h3 := DFunLike.congr_fun (T.energyMomentum.intersection hS.compl hS) v
  change T.energyMomentum.projection Sᶜ (T.energyMomentum.projection S v) = _ at h3
  rw [h3, Set.compl_inter_self, T.energyMomentum.empty] at h1
  have h2 : (T.energyMomentum.diagonal (T.energyMomentum.projection S v)).real Sᶜ = 0 := by
    have : ((T.energyMomentum.diagonal (T.energyMomentum.projection S v)).real Sᶜ : ℂ) = 0 := by
      rw [h1]
      simp
    exact_mod_cast this
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 h2)] with p hp
  exact not_not.1 hp

lemma projection_symm {S : Set Spacetime} (hS : MeasurableSet S) (v w : H.carrier) :
    inner ℂ v (T.energyMomentum.projection S w) = inner ℂ (T.energyMomentum.projection S v) w := by
  conv_lhs => rw [← T.energyMomentum.selfAdjoint hS]
  exact ContinuousLinearMap.adjoint_inner_right _ _ _

lemma projection_vac (hT : T.Axioms) {S : Set Spacetime} (hS : MeasurableSet S)
    (h0 : (0 : Spacetime) ∈ S) :
    T.energyMomentum.projection S T.fields.vacuum.1 = T.fields.vacuum.1 := by
  have hc : T.energyMomentum.projection Sᶜ T.fields.vacuum.1 = 0 := by
    refine projection_zero _ hS.compl ?_
    rw [vacuum_diagonal T hT, Measure.dirac_apply' _ hS.compl]
    simp [h0]
  have h1 := T.energyMomentum.countablyAdditive (fun i => if i = 0 then S else if i = 1 then Sᶜ else ∅)
    (fun i => by
      split_ifs
      · exact hS
      · exact hS.compl
      · exact MeasurableSet.empty)
    (by
      intro i j hij
      simp only [Function.onFun]
      split_ifs <;> first
        | (simp; done)
        | exact disjoint_compl_right
        | exact disjoint_compl_left
        | omega)
    T.fields.vacuum.1
  have h2 : (⋃ i : ℕ, if i = 0 then S else if i = 1 then Sᶜ else ∅) = univ := by
    rw [eq_univ_iff_forall]
    intro x
    by_cases hx : x ∈ S
    · exact mem_iUnion.2 ⟨0, by simpa using hx⟩
    · exact mem_iUnion.2 ⟨1, by simpa using hx⟩
  rw [h2, T.energyMomentum.univ] at h1
  have h3 := hasSum_single (f := fun i : ℕ => T.energyMomentum.projection
    (if i = 0 then S else if i = 1 then Sᶜ else ∅) T.fields.vacuum.1) 0 (by
      intro i hi
      by_cases h1 : i = 1
      · simp [h1, hc]
      · simp [hi, h1, T.energyMomentum.empty])
  have h4 := h1.unique h3
  simpa using h4.symm

/-- With a gap and no vacuum part, all the energy is at least `b`. -/
lemma ae_gap (hT : T.Axioms) {b : ℝ} {v : H.carrier}
    (hgap : T.energyMomentum.projection {p | 0 < time p ∧ time p < b} v = 0)
    (h0 : inner ℂ T.fields.vacuum.1 v = 0) :
    ∀ᵐ p ∂(T.energyMomentum.diagonal v), b ≤ p 3 := by
  have hmt : Measurable (time : Spacetime → ℝ) := by
    unfold time
    fun_prop
  have hS : MeasurableSet {p : Spacetime | 0 < time p ∧ time p < b} :=
    (measurableSet_lt measurable_const hmt).inter (measurableSet_lt hmt measurable_const)
  have hz : T.energyMomentum.projection {0} v = 0 := by
    refine vec_eq_vac T hT (ae_projection T (measurableSet_singleton 0) v) ?_
    rw [projection_symm T (measurableSet_singleton 0), projection_vac T hT
      (measurableSet_singleton 0) rfl, h0]
  have hnull : ∀ {S : Set Spacetime}, MeasurableSet S → T.energyMomentum.projection S v = 0 →
      ∀ᵐ p ∂(T.energyMomentum.diagonal v), p ∉ S := by
    intro S hS h
    have h1 := T.energyMomentum.diagonalIdentity hS v
    rw [h, inner_zero_right] at h1
    exact measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 (by exact_mod_cast h1))
  filter_upwards [hnull hS hgap, hnull (measurableSet_singleton 0) hz, ae_cone T hT v]
    with p h1 h2 h3
  by_contra hb
  refine h1 ⟨?_, not_le.1 hb⟩
  by_contra h4
  exact h2 (cone_zero h3 (not_lt.1 h4))

/-- Subtract the vacuum part. -/
def conn (v : H.carrier) : H.carrier := v - inner ℂ T.fields.vacuum.1 v • T.fields.vacuum.1

lemma conn_vac (hT : T.Axioms) (v : H.carrier) :
    inner ℂ T.fields.vacuum.1 (conn T v) = 0 := by
  rw [conn, inner_sub_right, inner_smul_right, vac_unit T hT]
  ring

lemma conn_gap (hT : T.Axioms) {b : ℝ} {v : H.carrier}
    (hgap : T.energyMomentum.projection {p | 0 < time p ∧ time p < b} v = 0) :
    ∀ᵐ p ∂(T.energyMomentum.diagonal (conn T v)), b ≤ p 3 := by
  have hmt : Measurable (time : Spacetime → ℝ) := by
    unfold time
    fun_prop
  have hS : MeasurableSet {p : Spacetime | 0 < time p ∧ time p < b} :=
    (measurableSet_lt measurable_const hmt).inter (measurableSet_lt hmt measurable_const)
  refine ae_gap T hT ?_ (conn_vac T hT v)
  have hΩ : T.energyMomentum.projection {p | 0 < time p ∧ time p < b} T.fields.vacuum.1 = 0 := by
    refine projection_zero _ hS ?_
    rw [vacuum_diagonal T hT, Measure.dirac_apply' _ hS]
    have : (0 : Spacetime) ∉ {p : Spacetime | 0 < time p ∧ time p < b} :=
      fun h => lt_irrefl (0 : ℝ) h.1
    simp [this]
  rw [conn, map_sub, map_smul, hgap, hΩ]
  simp

/-- Translation of a test function. -/
abbrev sh (x : Spacetime) : YangMills.TestFunction →L[ℂ] YangMills.TestFunction :=
  SchwartzMap.compSubConstCLM ℂ x

lemma sh_apply (x : Spacetime) (f : YangMills.TestFunction) (y : Spacetime) :
    sh x f y = f (y - x) := rfl

lemma conj_apply (f : YangMills.TestFunction) (y : Spacetime) :
    conjugateTest f y = (starRingEnd ℂ) (f y) := rfl

lemma conj_tsupport (f : YangMills.TestFunction) :
    tsupport (conjugateTest f : Spacetime → ℂ) = tsupport (f : Spacetime → ℂ) := by
  unfold tsupport
  congr 1
  ext y
  simp [Function.mem_support, conj_apply]

lemma sh_tsupport {x : Spacetime} {f : YangMills.TestFunction} {y : Spacetime}
    (h : y ∈ tsupport (sh x f : Spacetime → ℂ)) : y - x ∈ tsupport (f : Spacetime → ℂ) := by
  have h1 : (sh x f : Spacetime → ℂ) = (f : Spacetime → ℂ) ∘ fun y => y - x := rfl
  rw [h1] at h
  exact tsupport_comp_subset_preimage (f : Spacetime → ℂ) (f := fun y => y - x) (by fun_prop) h

lemma flip_adj (hT : T.Axioms) (l : L.carrier) (f : YangMills.TestFunction)
    (a b : T.fields.domain) :
    inner ℂ a.1 (T.fields.field l f b).1 =
      inner ℂ (T.fields.field (T.adjointLabel l) (conjugateTest f) a).1 b.1 := by
  rw [← inner_conj_symm, hT.w1.adjoint, inner_conj_symm]


end Spectral


section Core
variable {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)

lemma mv_field (hT : T.Axioms) (x : Spacetime) (l : L.carrier) (f : YangMills.TestFunction) (ψ φ : T.fields.domain)
    (h : T.translations.operator x ψ.1 = φ.1) : T.translations.operator x (T.fields.field l f ψ).1 =
      (T.fields.field (T.poincare.onLabels (T.poincare.pureTranslation x) l) (sh x f) φ).1 := by
  have h1 := hT.w2.fieldCovariance (T.poincare.pureTranslation x) l f ψ
  have h2 : T.poincare.onTests (T.poincare.pureTranslation x) f = sh x f := by
    ext y
    rw [T.poincare.pullback, (T.poincare.translationCoordinates x).1, (T.poincare.translationCoordinates x).2]
    simp [sh_apply]
  have h3 : (⟨T.poincare.onStates (T.poincare.pureTranslation x) ψ.1,
      hT.w2.domainInvariant (T.poincare.pureTranslation x) ψ.2⟩ : T.fields.domain) = φ := by
    apply Subtype.ext
    change T.poincare.onStates (T.poincare.pureTranslation x) ψ.1 = φ.1
    rw [T.translationCompatibility, h]
  rw [h3, h2, T.translationCompatibility] at h1
  exact h1

lemma conj_conj (f : YangMills.TestFunction) : conjugateTest (conjugateTest f) = f := by
  ext y
  rw [conj_apply, conj_apply, Complex.conj_conj]

/-- A field commutes past its adjoint at spacelike distance. -/
lemma swap_adj (hT : T.Axioms) (l : L.carrier) (g : YangMills.TestFunction) (x : Spacetime)
    (hs : FieldSystem.SpacelikeSeparated (conjugateTest g) (sh x g)) :
    inner ℂ (T.fields.field (T.adjointLabel l) g T.fields.vacuum).1
      (T.translations.operator x (T.fields.field (T.adjointLabel l) g T.fields.vacuum).1) =
    inner ℂ (T.fields.field l (conjugateTest g) T.fields.vacuum).1
      (T.translations.operator (-x) (T.fields.field l (conjugateTest g) T.fields.vacuum).1) := by
  let u := T.fields.field l (conjugateTest g) T.fields.vacuum
  have hm : T.translations.operator (-x) u.1 ∈ T.fields.domain := by
    rw [← T.translationCompatibility]
    exact hT.w2.domainInvariant _ u.2
  let ψ : T.fields.domain := ⟨T.translations.operator (-x) u.1, hm⟩
  have h1 : T.translations.operator x ψ.1 = u.1 := by
    have := DFunLike.congr_fun (T.translations.add x (-x)) u.1
    rw [add_neg_cancel, T.translations.identity] at this
    exact this
  rw [mv_field T hT x _ g T.fields.vacuum T.fields.vacuum (vac_trans T hT x)]
  have h2 := flip_adj T hT l (conjugateTest g) T.fields.vacuum (T.fields.field
    (T.poincare.onLabels (T.poincare.pureTranslation x) (T.adjointLabel l)) (sh x g) T.fields.vacuum)
  rw [conj_conj] at h2
  rw [← h2, hT.w3.locality _ _ _ _ hs, ← mv_field T hT x _ g ψ u h1]
  have h3 := inner_of_norm _ (T.translations.unitary x) T.fields.vacuum.1 (T.fields.field (T.adjointLabel l) g ψ).1
  rw [vac_trans T hT] at h3
  rw [h3]
  have h4 := hT.w1.adjoint l (conjugateTest g) T.fields.vacuum ψ
  rw [conj_conj] at h4
  exact h4.symm

lemma conn_char (hT : T.Axioms) (v : H.carrier) (x : Spacetime) :
    charFun (T.energyMomentum.diagonal (conn T v)) x =
      inner ℂ v (T.translations.operator x v) - inner ℂ v T.fields.vacuum.1 * inner ℂ T.fields.vacuum.1 v := by
  have hΩT : ∀ w, inner ℂ T.fields.vacuum.1 (T.translations.operator x w) = inner ℂ T.fields.vacuum.1 w := fun w => by
    have := inner_of_norm _ (T.translations.unitary x) T.fields.vacuum.1 w
    rwa [vac_trans T hT] at this
  rw [hT.w0.spectralRepresentation]
  simp only [conn, map_sub, map_smul, vac_trans T hT, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, hΩT, vac_unit T hT, inner_conj_symm]
  ring

lemma char_eq (hT : T.Axioms) (l : L.carrier) (g : YangMills.TestFunction) (x : Spacetime)
    (hs : FieldSystem.SpacelikeSeparated (conjugateTest g) (sh x g)) :
    charFun (T.energyMomentum.diagonal (conn T (T.fields.field (T.adjointLabel l) g T.fields.vacuum).1)) x =
      charFun (T.energyMomentum.diagonal (conn T (T.fields.field l (conjugateTest g) T.fields.vacuum).1)) (-x) := by
  have h := hT.w1.adjoint l (conjugateTest g) T.fields.vacuum T.fields.vacuum
  rw [conj_conj] at h
  rw [conn_char T hT, conn_char T hT, swap_adj T hT l g x hs, ← h]
  congr 1
  rw [← inner_conj_symm, ← h, inner_conj_symm, mul_comm]

/-- The point at distance `R` along the boosted axis and time `t` in the boosted frame. -/
def bpt (a b R t : ℝ) : Spacetime :=
  EuclideanSpace.single (3 : Axis) (R * a + t * b) + EuclideanSpace.single (0 : Axis) (R * b + t * a)

lemma bpt_inner (a b R t : ℝ) (p : Spacetime) :
    inner ℝ p (bpt a b R t) = R * (a * p 3 + b * p 0) + t * (b * p 3 + a * p 0) := by
  simp [bpt, inner_add_right, EuclideanSpace.inner_single_right]; ring

lemma bpt3 (a b R t : ℝ) : bpt a b R t 3 = R * a + t * b := by simp [bpt]
lemma bpt0 (a b R t : ℝ) : bpt a b R t 0 = R * b + t * a := by simp [bpt]

lemma bpt_sep {g : YangMills.TestFunction} {r a b R t : ℝ} (hg : ∀ y ∈ tsupport (g : Spacetime → ℂ), ‖y‖ ≤ r)
    (h1 : 1 / 2 ≤ b - a) (h2 : 1 / 2 ≤ b + a) (ht : 8 * r < R - |t|) :
    FieldSystem.SpacelikeSeparated (conjugateTest g) (sh (bpt a b R t) g) := by
  intro y hy y' hy'
  rw [conj_tsupport] at hy
  have k1 := hg y hy
  have k2 := hg _ (sh_tsupport hy')
  set k : Spacetime := y - (y' - bpt a b R t) with hk
  have k3 : ‖k‖ ≤ 2 * r := (norm_sub_le _ _).trans (by linarith)
  have kc : ∀ i, |k i| ≤ 2 * r := fun i => by
    have := PiLp.norm_apply_le (p := 2) k i
    rw [Real.norm_eq_abs] at this
    exact this.trans k3
  have e : y - y' = k - bpt a b R t := by rw [hk]; abel
  have hr : 0 ≤ r := (norm_nonneg _).trans k1
  change minkowskiSquare (y - y') < 0
  unfold minkowskiSquare
  rw [spatial_sq]
  change (y - y') 3 ^ 2 - _ < 0
  have e3 : (y - y') 3 = k 3 - (R * a + t * b) := by rw [e, PiLp.sub_apply, bpt3]
  have e0 : (y - y') 0 = k 0 - (R * b + t * a) := by rw [e, PiLp.sub_apply, bpt0]
  rw [e3, e0]
  have q3 := abs_le.1 (kc 3)
  have q0 := abs_le.1 (kc 0)
  have t1 := le_abs_self t
  have t2 := neg_abs_le t
  have m1 : (R - |t|) / 2 ≤ (R - t) * (b - a) := by nlinarith [abs_nonneg t]
  have m2 : (R - |t|) / 2 ≤ (R + t) * (b + a) := by nlinarith [abs_nonneg t]
  have w1 : 0 < (R * b + t * a - k 0) - (R * a + t * b - k 3) := by nlinarith
  have w2 : 0 < (R * b + t * a - k 0) + (R * a + t * b - k 3) := by nlinarith
  nlinarith [mul_pos w1 w2, sq_nonneg ((y - y') 1), sq_nonneg ((y - y') 2)]

lemma phase_norm (q : ℝ) : ‖Complex.exp ((q : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I q

/-- The adjoint field has connected correlations decaying along moderately boosted axes. -/
lemma adj_decay (hT : T.Axioms) (l : L.carrier) {c : ℝ} (hc : 0 < c)
    (hgap : ∀ f, T.energyMomentum.projection {p | 0 < time p ∧ time p < c} (T.fields.field l f T.fields.vacuum).1 = 0)
    (g : YangMills.TestFunction) (hg : HasCompactSupport (g : Spacetime → ℂ)) {a b : ℝ} (hb : 0 < b)
    (hab : b ^ 2 - a ^ 2 = 1) (ha : |a| ≤ 3 / 4) : ∃ A : ℝ, ∀ R : ℝ, 0 ≤ R →
      ‖∫ p, Complex.exp (((R * (a * p 3 + b * p 0) : ℝ) : ℂ) * Complex.I)
        ∂(T.energyMomentum.diagonal (conn T (T.fields.field (T.adjointLabel l) g T.fields.vacuum).1))‖ ≤
        A * Real.exp (-(c / 16 * R)) := by
  set μ' := T.energyMomentum.diagonal (conn T (T.fields.field (T.adjointLabel l) g T.fields.vacuum).1) with hμ'
  set μ := T.energyMomentum.diagonal (conn T (T.fields.field l (conjugateTest g) T.fields.vacuum).1) with hμ
  obtain ⟨r, hr⟩ := hg.isBounded.exists_norm_le
  have ha' := abs_le.1 ha
  have hb2 : b ≤ 5 / 4 := by nlinarith
  have d1 : 1 / 2 ≤ b - a := by nlinarith
  have d2 : 1 / 2 ≤ b + a := by nlinarith
  let s : Spacetime → ℝ := fun p => b * p 3 + a * p 0
  have hs : Measurable s := by simp only [s]; fun_prop
  have hlow : ∀ p : Spacetime, |p 0| ≤ p 3 → p 3 / 2 ≤ s p := fun p hp => by
    have := abs_le.1 hp
    simp only [s]
    nlinarith
  have s1 : ∀ᵐ p ∂μ', 0 ≤ s p := by
    filter_upwards [ae_cone T hT (conn T (T.fields.field (T.adjointLabel l) g T.fields.vacuum).1)] with p hp
    have h1 := cone_axis hp
    exact le_trans (by linarith [abs_nonneg (p 0)]) (hlow p h1)
  have s2 : ∀ᵐ p ∂μ, c / 2 ≤ s p := by
    filter_upwards [ae_cone T hT (conn T (T.fields.field l (conjugateTest g) T.fields.vacuum).1),
      conn_gap T hT (hgap (conjugateTest g))] with p hp hp'
    exact le_trans (by linarith) (hlow p (cone_axis hp))
  let M := μ'.real univ + μ.real univ
  have hM1 : μ'.real univ ≤ M := le_add_of_nonneg_right measureReal_nonneg
  have hM2 : μ.real univ ≤ M := le_add_of_nonneg_left measureReal_nonneg
  have hM : 0 ≤ M := measureReal_nonneg.trans hM1
  let C := 8 * |r| + 1
  refine ⟨M * Real.exp (c / 16 * C), fun R _ => ?_⟩
  let h1 : Spacetime → ℂ := fun p => Complex.exp (((R * (a * p 3 + b * p 0) : ℝ) : ℂ) * Complex.I)
  let h2 : Spacetime → ℂ := fun p => Complex.exp (((-(R * (a * p 3 + b * p 0)) : ℝ) : ℂ) * Complex.I)
  have m1 : Measurable h1 := by simp only [h1]; fun_prop
  have m2 : Measurable h2 := by simp only [h2]; fun_prop
  have n1 : ∀ p, ‖h1 p‖ ≤ 1 := fun p => (phase_norm _).le
  have n2 : ∀ p, ‖h2 p‖ ≤ 1 := fun p => (phase_norm _).le
  let F1 : ℂ → ℂ := fun z => ∫ p, h1 p * ee (s p) z ∂μ'
  let F2 : ℂ → ℂ := fun z => ∫ p, h2 p * ee (s p) (-z) ∂μ
  have e0 : F1 0 = ∫ p, h1 p ∂μ' := by
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp [ee]
  have b1 : ∀ z : ℂ, 0 ≤ z.im → ‖F1 z‖ ≤ M := fun z hz => by
    have := EE_bd (ν := μ') n1 (m := 0) s1 hz
    rw [zero_mul, neg_zero, Real.exp_zero, mul_one] at this
    exact this.trans hM1
  change ‖∫ p, h1 p ∂μ'‖ ≤ _
  rw [← e0, mul_assoc, ← Real.exp_add]
  rcases le_or_gt R C with hR | hR
  · refine (b1 0 (by simp)).trans (le_mul_of_one_le_right hM (Real.one_le_exp ?_))
    nlinarith
  have hR' : 0 < R - C := sub_pos.2 hR
  have key := wedge (F1 := F1) (F2 := F2) (Θ1 := fun z => ∫ p, h1 p * gg (s p) z ∂μ')
    (Θ2 := fun z => -∫ p, h2 p * gg (s p) (-z) ∂μ) (c := c / 2) (ρ := R - C) (M := M) (by linarith) hR' hM
    (fun z hz => PP_deriv hs s1 m1 n1 hz) (fun z hz => ?_) b1 (fun z hz => ?_) (fun t ht => ?_)
  · refine key.trans (le_of_eq ?_)
    congr 2; ring
  · have hz' : 0 ≤ (-z).im := by simpa using hz
    have q1 := PP_deriv (ν := μ) hs (s2.mono fun p hp => le_trans (by linarith) hp) m2 n2 hz'
    have q2 : HasDerivWithinAt (fun w : ℂ => -w) (-1) {w : ℂ | w.im ≤ 0} z := (hasDerivAt_neg z).hasDerivWithinAt
    have q3 := (q1.scomp z q2 (fun w hw => by
      have : w.im ≤ 0 := hw
      change 0 ≤ (-w).im
      simpa using this)).neg
    refine q3.congr_deriv ?_
    rw [neg_smul, one_smul, neg_neg]
  · have hz' : 0 ≤ (-z).im := by simpa using hz
    refine (EE_bd (ν := μ) n2 s2 hz').trans ?_
    have : -(c / 2 * (-z).im) = c / 2 * z.im := by rw [Complex.neg_im]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hM2 (Real.exp_nonneg _)
  · have hsep : FieldSystem.SpacelikeSeparated (conjugateTest g) (sh (bpt a b R t) g) :=
      bpt_sep (r := |r|) (fun y hy => (hr y hy).trans (le_abs_self r)) d1 d2 (by simp only [C] at ht; linarith)
    have h3 := char_eq T hT l g _ hsep
    rw [← hμ', ← hμ, charFun_apply, charFun_apply] at h3
    have f1 : F1 t = ∫ p, Complex.exp ((inner ℝ p (bpt a b R t) : ℝ) * Complex.I) ∂μ' := by
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only [h1, ee, s]
      rw [← Complex.exp_add, bpt_inner]
      congr 1; push_cast; ring
    have f2 : F2 t = ∫ p, Complex.exp ((inner ℝ p (-bpt a b R t) : ℝ) * Complex.I) ∂μ := by
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only [h2, ee, s]
      rw [← Complex.exp_add, inner_neg_right, bpt_inner]
      congr 1; push_cast; ring
    rw [f1, f2]
    exact h3

/-- The energy gap of a field passes to its adjoint. -/
theorem adj_gap (hT : T.Axioms) (l : L.carrier)
    (h : ∃ k : ℕ, ∀ f, T.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / (k + 1 : ℝ)}
      (T.fields.field l f T.fields.vacuum).1 = 0) :
    ∃ k : ℕ, ∀ f, T.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / (k + 1 : ℝ)}
      (T.fields.field (T.adjointLabel l) f T.fields.vacuum).1 = 0 := by
  obtain ⟨k0, hk0⟩ := h
  let c : ℝ := 1 / (k0 + 1 : ℝ)
  have hc : 0 < c := by positivity
  have hc' : 0 < c / 16 := by positivity
  let η : ℝ := (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..2 * Real.pi, kap (c / 16) θ) / 2
  have hη : 0 < η := by
    have := kap_pos hc'
    have := Real.pi_pos
    positivity
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hη
  refine ⟨k, fun f => ?_⟩
  have hmt : Measurable (time : Spacetime → ℝ) := by
    unfold time
    fun_prop
  let S : Set Spacetime := {p | 0 < time p ∧ time p < 1 / (k + 1 : ℝ)}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const hmt).inter (measurableSet_lt hmt measurable_const)
  have hcl : IsClosed {f | T.energyMomentum.projection S (T.fields.field (T.adjointLabel l) f T.fields.vacuum).1 = 0} :=
    isClosed_eq ((T.energyMomentum.projection S).continuous.comp (hT.w1.domain.tempered _ _)) continuous_const
  refine hcl.closure_subset_iff.2 (fun g hg => ?_) (cpt_dense f)
  let u := (T.fields.field (T.adjointLabel l) g T.fields.vacuum).1
  have hmain := low_arc (ν := T.energyMomentum.diagonal (conn T u)) (t := fun p => p 3) (s := fun p => p 0)
    (by fun_prop) (by fun_prop) ((ae_cone T hT (conn T u)).mono fun p hp => cone_axis hp) hc' (by
      intro a b hab ha
      have hb0 : b ≠ 0 := by
        rintro rfl
        nlinarith [sq_nonneg a]
      rcases lt_or_gt_of_ne hb0 with hb | hb
      · obtain ⟨A, hA⟩ := adj_decay T hT l hc hk0 g hg (a := -a) (b := -b) (by linarith)
          (by linarith [neg_sq a, neg_sq b]) (by rwa [abs_neg])
        refine ⟨A, fun R hR => le_of_eq_of_le ?_ (hA R hR)⟩
        rw [← Complex.norm_conj, ← integral_conj]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        simp only [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
        congr 1; push_cast; ring
      · exact adj_decay T hT l hc hk0 g hg hb hab ha)
  have hv : T.energyMomentum.projection S (conn T u) = 0 :=
    projection_zero _ hS (measure_mono_null (fun p hp => hp.2.trans hk) hmain)
  have hΩ0 : T.energyMomentum.projection S T.fields.vacuum.1 = 0 := by
    refine projection_zero _ hS ?_
    rw [vacuum_diagonal T hT, Measure.dirac_apply' _ hS]
    have : (0 : Spacetime) ∉ S := fun h => lt_irrefl (0 : ℝ) h.1
    simp [this]
  have hu : u = conn T u + inner ℂ T.fields.vacuum.1 u • T.fields.vacuum.1 := by simp [conn]
  change T.energyMomentum.projection S u = 0
  rw [hu, map_add, map_smul, hv, hΩ0]
  simp

end Core


end

end OMA.YMAdjointGap

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1.H2 :=
  fun _ _ T hT _ _ l h => OMA.YMAdjointGap.adj_gap T hT l h
