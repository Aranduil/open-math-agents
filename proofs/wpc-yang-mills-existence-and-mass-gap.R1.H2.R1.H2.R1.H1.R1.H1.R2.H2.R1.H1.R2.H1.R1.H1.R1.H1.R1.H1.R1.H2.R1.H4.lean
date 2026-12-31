import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

-- Step wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H4: hypothesis H4 of reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1
-- Credit: @vince-gonzalez

/-!
# A support condition passes from products of tests to all tests

Translations act continuously on Schwartz space (`tr_cont`) and their seminorms grow at most like a
power (`tr_semi`), so a tempered distribution does as well (`dist_growth`). Hence the integral in the
condition is a continuous functional of the test. It vanishes on a dense space (`transfer`).
-/

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Metric SchwartzMap
open scoped Topology ContDiff

noncomputable section

namespace OMA.YMTransfer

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

section Transfer

/-- The common translation of the factors from `k` on. -/
def grp {n : ℕ} (k : Fin n) (a : Spacetime) : Points n := WithLp.toLp 2 fun i => if k ≤ i then a else 0

lemma grp_cont {n : ℕ} (k : Fin n) : Continuous (grp k) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  split_ifs
  · exact continuous_id
  · exact continuous_const

lemma grp_norm {n : ℕ} (k : Fin n) (a : Spacetime) : ‖grp k a‖ ≤ n * ‖a‖ := by
  have h1 : grp k a = ∑ i, PiLp.single 2 i (if k ≤ i then a else 0) := by
    ext j : 1
    simp [grp, PiLp.single_apply]
  rw [h1]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ ‖a‖ fun i _ => ?_).trans ?_)
  · rw [PiLp.norm_single]
    split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg a
  · simp

lemma weight_int (h : YangMills.TestFunction) (c : ℝ) (hc : 0 ≤ c) (K : ℕ) :
    Integrable fun a => ‖h a‖ * (1 + c * ‖a‖) ^ K := by
  have h1 := (h.integrable.norm.const_mul ((1 + c) ^ K)).add
    ((h.integrable_pow_mul volume K).const_mul ((1 + c) ^ K))
  refine h1.mono' ?_ (Eventually.of_forall fun a => ?_)
  · have := h.continuous
    exact (by fun_prop : Continuous fun a => ‖h a‖ * (1 + c * ‖a‖) ^ K).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity)]
    have h2 : (1 + c * ‖a‖) ^ K ≤ (1 + c) ^ K * (1 + ‖a‖ ^ K) := by
      have h3 : 1 + c * ‖a‖ ≤ (1 + c) * max 1 ‖a‖ := by
        have := le_max_left 1 ‖a‖
        have := le_max_right 1 ‖a‖
        nlinarith
      refine (pow_le_pow_left₀ (by positivity) h3 K).trans ?_
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rcases max_choice 1 ‖a‖ with h | h
      · rw [h, one_pow]; linarith [pow_nonneg (norm_nonneg a) K]
      · rw [h]; linarith
    have h4 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (h a))
    simp only [Pi.add_apply]
    linarith

/-- A condition of the form `∫ h(a) Λ(F translated by a) = 0` passes from a dense space to all tests. -/
theorem transfer {n : ℕ} (Λ : 𝓢(Points n, ℂ) →L[ℂ] ℂ) (k : Fin n) (h : YangMills.TestFunction)
    {D : Set 𝓢(Points n, ℂ)} (hD : Dense (Submodule.span ℂ D : Set 𝓢(Points n, ℂ)))
    (h0 : ∀ F ∈ D, ∫ a, h a * Λ (SchwartzMap.compSubConstCLM ℂ (grp k a) F) = 0)
    (F : 𝓢(Points n, ℂ)) : ∫ a, h a * Λ (SchwartzMap.compSubConstCLM ℂ (grp k a) F) = 0 := by
  obtain ⟨K, q, hq, hb⟩ := dist_growth Λ
  let w : Spacetime → ℝ := fun a => ‖h a‖ * (1 + n * ‖a‖) ^ K
  have hw : Integrable w := weight_int h n n.cast_nonneg K
  have hle : ∀ F a, ‖h a * Λ (SchwartzMap.compSubConstCLM ℂ (grp k a) F)‖ ≤ w a * q F := by
    intro F a
    rw [norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hb _ F).trans ?_) (norm_nonneg _)
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ K) (apply_nonneg _ _)
    linarith [grp_norm k a]
  have hi : ∀ F, Integrable fun a => h a * Λ (SchwartzMap.compSubConstCLM ℂ (grp k a) F) := fun F =>
    (hw.mul_const (q F)).mono' (h.continuous.mul (Λ.continuous.comp
      ((tr_cont F).comp (grp_cont k)))).aestronglyMeasurable (Eventually.of_forall (hle F))
  let Φ : 𝓢(Points n, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun F => ∫ a, h a * Λ (SchwartzMap.compSubConstCLM ℂ (grp k a) F)
      map_add' := fun F G => by
        rw [← integral_add (hi F) (hi G)]
        exact integral_congr_ae (Eventually.of_forall fun a => by
          dsimp only
          rw [map_add, map_add, mul_add])
      map_smul' := fun c F => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun a => by
          dsimp only
          rw [map_smul, map_smul, smul_eq_mul]
          ring) }
  have hs : Submodule.span ℂ D ≤ LinearMap.ker Φ :=
    Submodule.span_le.2 fun F hF => LinearMap.mem_ker.2 (h0 F hF)
  have hB : ∀ F, ‖Φ F‖ ≤ (∫ a, w a) * q F := by
    intro F
    rw [← integral_mul_const]
    exact norm_integral_le_of_norm_le (hw.mul_const _) (Eventually.of_forall (hle F))
  change Φ F = 0
  rw [← norm_le_zero_iff]
  have hc : Continuous fun G => (∫ a, w a) * q (F - G) :=
    continuous_const.mul (hq.comp (continuous_const.sub continuous_id))
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have ho : IsOpen {G | (∫ a, w a) * q (F - G) < ε} := isOpen_lt hc continuous_const
  obtain ⟨G, hG, hG1⟩ := hD.exists_mem_open ho ⟨F, by simpa using hε⟩
  have h2 : Φ F = Φ (F - G) := by rw [map_sub, LinearMap.mem_ker.1 (hs hG), sub_zero]
  rw [h2, zero_add]
  exact (hB _).trans (le_of_lt hG1)

lemma tensor_shift {n : ℕ} (k : Fin n) (a : Spacetime) (f : Fin n → YangMills.TestFunction) (x : Points n) :
    Hierarchy.tensorTest f (x - grp k a) =
      Hierarchy.tensorTest (fun i => if k ≤ i then SchwartzMap.compSubConstCLM ℂ a (f i) else f i) x := by
  unfold Hierarchy.tensorTest
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : k ≤ i
  · simp only [h, if_true]
    change f i (x.ofLp i - if k ≤ i then a else 0) = f i (x.ofLp i - a)
    rw [if_pos h]
  · simp only [h, if_false]
    change f i (x.ofLp i - if k ≤ i then a else 0) = f i (x.ofLp i)
    rw [if_neg h, sub_zero]

end Transfer

end OMA.YMTransfer

end

open OMA.YMTransfer in
theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro n B Λ hD hΛ hs k h U hU hUc h0 F
  refine transfer Λ k h hD (fun F hF => ?_) F
  obtain ⟨f, hf⟩ := hF
  rw [← hs k h U hU hUc h0 f]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  dsimp only
  obtain ⟨F', hF', hF1⟩ := hΛ fun i => if k ≤ i then SchwartzMap.compSubConstCLM ℂ a (f i) else f i
  rw [← hF1]
  congr 2
  ext x
  rw [hF', ← tensor_shift, SchwartzMap.compSubConstCLM_apply]
  exact hf _
